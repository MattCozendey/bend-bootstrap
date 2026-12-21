import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Program/impl.bend as Pg
import ../../Backend/impl.bend as BkEnd
import ../../Backend/Router/impl.bend as Rt
import ../../Incremental/impl.bend as Inc
import ../../Incremental/Trie/impl.bend as Tr
import ../../Incremental/Engine/impl.bend as Eng
import ../../Supercompiler/impl.bend as Opt

# Session.Server
# ==============
#
# Live multi-agent incremental compiler server over the pure Halt | Do(req, k)
# interaction protocol. Holds one shared persistent EngineState (indexed radix
# trie, resumable per-def supercompiler states, cached CompiledUnits) plus
# structured flamegraph ProfileSpans (per-agent, Host / Worker / GpuKernel).
#
# Commands (from any agent):
#   Cmd.apply_delta{agent_id, delta}       -> updates shared EngineState with early cutoff
#   Cmd.load_book{agent_id, book_bytes}    -> hash-diffs against live state into minimal deltas
#   Cmd.refine{agent_id, def_id, fuel}     -> resumes supercompilation via proven Fuel.resume
#   Cmd.trace_def{agent_id, def_id, fuel}  -> returns deterministic lazy RewriteEvents
#   Cmd.compile{agent_id, opt_fuel}        -> compiles current book via Router (fast + fallback)
#   Cmd.profile_dump{agent_id}             -> returns flamegraph ProfileSpans
#   Cmd.halt{agent_id}                     -> ends session cleanly (Halt)

# Structured flamegraph span (kind: 0=Host, 1=ParallelWorker, 2=GpuKernel)
type ProfileSpan is Data:
  ProfileSpan{
    agent_id: U32,
    span_id: U32,
    parent_span: U32,
    origin_id: U32,
    kind: U32,
    ticks: U32,
    alloc_bytes: U32
  }

type ServerCmd is Data:
  ServerCmd.apply_delta{agent_id: U32, delta: Inc.DefDelta}
  ServerCmd.load_book{agent_id: U32, book_bytes: List<&2, Word(8n)>}
  ServerCmd.refine{agent_id: U32, def_id: U32, extra_fuel: U32}
  ServerCmd.trace_def{agent_id: U32, def_id: U32, fuel: U32}
  ServerCmd.compile{agent_id: U32, opt_fuel: U32}
  ServerCmd.sync_units{agent_id: U32}
  ServerCmd.profile_dump{agent_id: U32}
  ServerCmd.halt{agent_id: U32}

type ServerReply is Data:
  ServerReply.ack{revision: U32}
  ServerReply.wasm{bytes: List<&2, Word(8n)>}
  ServerReply.sync{recompiled: U32, reused: U32}
  ServerReply.trace{events: List<&2, Opt.RewriteEvent>}
  ServerReply.profile{spans: List<&2, ProfileSpan>}
  ServerReply.err{code: U32}

type ServerState is Data:
  ServerState{
    engine: Eng.EngineState,
    spans: List<&2, ProfileSpan>,
    next_span: U32
  }

type ServerTurn is Data:
  ServerTurn.halt{reply: ServerReply}
  ServerTurn.do{reply: ServerReply, next: ServerState}

def Server.init() -> ServerState:
  ServerState{Eng.Engine.empty(), [], 0}

def Server.revision(e: Eng.EngineState) -> U32:
  match e:
    case Eng.EngineState{_, _, _, rev, _, _}:
      rev

def Server.record(
  eng: Eng.EngineState,
  spans: List<&2, ProfileSpan>,
  +next_span: U32,
  agent_id: U32,
  origin_id: U32,
  ticks: U32,
  reply: ServerReply
) -> ServerTurn:
  +sp = {ProfileSpan{agent_id, next_span, 0, origin_id, 0, ticks, 0} : ProfileSpan}
  ServerTurn.do{reply, ServerState{eng, Con{sp, spans}, U32.add(next_span, 1)}}

def Server.load_book.of(
  +eng: Eng.EngineState,
  spans: List<&2, ProfileSpan>,
  next_span: U32,
  agent_id: U32,
  parsed: Maybe<List<&2, Bk.Def>>
) -> ServerTurn:
  match parsed:
    case None{}:
      Server.record(eng, spans, next_span, agent_id, 0, 1, ServerReply.err{1})
    case Some{new_ds}:
      +eng2 = Eng.Engine.apply_deltas(eng, Eng.Engine.diff_books(Eng.Engine.book_defs(eng), new_ds))
      Server.record(eng2, spans, next_span, agent_id, 0, 10, ServerReply.ack{Server.revision(eng2)})

def Server.trace_def.of(
  eng: Eng.EngineState,
  spans: List<&2, ProfileSpan>,
  next_span: U32,
  agent_id: U32,
  +def_id: U32,
  +fuel: U32,
  m: Maybe<&2, Eng.CachedDef>
) -> ServerTurn:
  match m:
    case None{}:
      Server.record(eng, spans, next_span, agent_id, def_id, 1, ServerReply.err{2})
    case Some{Eng.CachedDef{_, _, _, _, raw, _, _, _, _, _, _, _}}:
      Server.record(eng, spans, next_span, agent_id, def_id, fuel,
        ServerReply.trace{Opt.Opt.trace_def(fuel, raw, def_id)})

def Server.defs_trie(e: Eng.EngineState) -> Tr.Trie<Eng.CachedDef>:
  match e:
    case Eng.EngineState{defs, _, _, _, _, _}:
      defs

def Server.compile.routed(
  route: BkEnd.Router.Route,
  +eng: Eng.EngineState,
  spans: List<&2, ProfileSpan>,
  next_span: U32,
  aid: U32,
  fuel: U32
) -> ServerTurn:
  match route:
    case BkEnd.Router.Route.fast{}:
      Server.record(eng, spans, next_span, aid, 0, fuel,
        ServerReply.wasm{Rt.Router.link_fast(3n, [Rt.Router.id_entry_unit()], [4], [Pg.Program.name.main()])})
    case BkEnd.Router.Route.fallback{}:
      Server.record(eng, spans, next_span, aid, 0, fuel, ServerReply.ack{Server.revision(eng)})

def Server.sync_units.of(
  spans: List<&2, ProfileSpan>,
  next_span: U32,
  aid: U32,
  out: Eng.EngineUnitsOut
) -> ServerTurn:
  match out:
    case Eng.EngineUnitsOut{eng2, _, +rc, ru}:
      Server.record(eng2, spans, next_span, aid, 0, rc, ServerReply.sync{rc, ru})

# Execute one multi-agent command turn against the shared persistent ServerState
def Server.step(st: ServerState, cmd: ServerCmd) -> ServerTurn:
  match st cmd:
    case ServerState{eng, spans, next_span} ServerCmd.apply_delta{aid, delta}:
      +eng2 = Eng.Engine.apply_delta(eng, delta)
      Server.record(eng2, spans, next_span, aid, 0, 1, ServerReply.ack{Server.revision(eng2)})
    case ServerState{+eng, spans, next_span} ServerCmd.load_book{aid, bs}:
      Server.load_book.of(eng, spans, next_span, aid, Bk.Book.read(bs))
    case ServerState{eng, spans, next_span} ServerCmd.refine{aid, +did, +fuel}:
      +eng2 = Eng.Engine.refine_def(eng, did, fuel)
      Server.record(eng2, spans, next_span, aid, did, fuel, ServerReply.ack{Server.revision(eng2)})
    case ServerState{+eng, spans, next_span} ServerCmd.trace_def{aid, +did, +fuel}:
      Server.trace_def.of(eng, spans, next_span, aid, did, fuel,
        Tr.Trie.get(Eng.CachedDef, did, Server.defs_trie(eng)))
    case ServerState{+eng, spans, next_span} ServerCmd.compile{aid, +fuel}:
      +ds = Opt.Opt.book_safe(fuel, Eng.Engine.book_defs(eng))
      Server.compile.routed(Rt.Router.decide(ds), eng, spans, next_span, aid, fuel)
    case ServerState{eng, spans, next_span} ServerCmd.sync_units{aid}:
      Server.sync_units.of(spans, next_span, aid, Eng.Engine.sync_units(eng))
    case ServerState{eng, +spans, next_span} ServerCmd.profile_dump{aid}:
      Server.record(eng, spans, next_span, aid, 0, 1, ServerReply.profile{spans})
    case ServerState{eng, _, _} ServerCmd.halt{_}:
      ServerTurn.halt{ServerReply.ack{Server.revision(eng)}}
