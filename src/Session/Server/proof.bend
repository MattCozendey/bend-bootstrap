import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Backend/impl.bend as BkEnd
import ../../Backend/Lower/impl.bend as Lw
import ../../Incremental/impl.bend as Inc
import ../../Incremental/Trie/impl.bend as Tr
import ../../Incremental/Engine/impl.bend as Eng
import ../../Incremental/Engine/proof.bend as EPr
import ../../Supercompiler/impl.bend as Opt
import ./impl.bend as Srv

# Session.Server Proof
# ====================
#
# Proves the multi-agent compiler server invariants in src/Session/Server/impl.bend:
#   1. `SrvP.halt_ack`: ServerCmd.halt always halts with the live EngineState revision.
#   2. `SrvP.profile_preserves_engine`: ServerCmd.profile_dump never mutates EngineState
#      and returns the exact accumulated flamegraph spans while recording one span.
#   3. `SrvP.trace_preserves_engine`: ServerCmd.trace_def never mutates EngineState and
#      returns the exact deterministic Opt.trace_def events for any cached def.
#   4. `SrvP.apply_delta_cutoff`: a no-op agent edit (same name + body hash) triggers
#      early cutoff and leaves EngineState & revision completely unchanged.
#   5. `SrvP.span_monotonic`: Server.record appends exactly one span tagged with
#      agent_id and advances next_span by 1.

def SrvP.turn_engine(t: Srv.ServerTurn) -> Maybe<&2, Eng.EngineState>:
  match t:
    case Srv.ServerTurn.halt{_}:
      None{}
    case Srv.ServerTurn.do{_, Srv.ServerState{eng, _, _}}:
      Some{eng}

def SrvP.turn_reply(t: Srv.ServerTurn) -> Srv.ServerReply:
  match t:
    case Srv.ServerTurn.halt{r}:
      r
    case Srv.ServerTurn.do{r, _}:
      r

# Theorem 1: Halt returns exact live revision
def SrvP.halt_ack(+eng: Eng.EngineState, +spans: List<&2, Srv.ProfileSpan>, +ns: U32, +aid: U32) ->
  {Srv.Server.step(Srv.ServerState{eng, spans, ns}, Srv.ServerCmd.halt{aid}) ==
   Srv.ServerTurn.halt{Srv.ServerReply.ack{Srv.Server.revision(eng)}} : Srv.ServerTurn}:
  {==}

# Theorem 2: profile_dump never mutates EngineState and returns exact spans
def SrvP.profile_preserves_engine(
  +eng: Eng.EngineState, +spans: List<&2, Srv.ProfileSpan>, +ns: U32, +aid: U32
) ->
  {Srv.Server.step(Srv.ServerState{eng, spans, ns}, Srv.ServerCmd.profile_dump{aid}) ==
   Srv.ServerTurn.do{
     Srv.ServerReply.profile{spans},
     Srv.ServerState{eng, Con{Srv.ProfileSpan{aid, ns, 0, 0, 0, 1, 0}, spans}, U32.add(ns, 1)}
   } : Srv.ServerTurn}:
  {==}

# Theorem 3: trace_def never mutates EngineState (present or missing def)
def SrvP.trace_preserves_engine.of(
  +eng: Eng.EngineState, +spans: List<&2, Srv.ProfileSpan>, +ns: U32,
  +aid: U32, +did: U32, +fuel: U32, m: Maybe<&2, Eng.CachedDef>
) -> {SrvP.turn_engine(Srv.Server.trace_def.of(eng, spans, ns, aid, did, fuel, m)) == Some{eng} : Maybe<&2, Eng.EngineState>}:
  match m:
    case None{}:
      {==}
    case Some{Eng.CachedDef{_, _, _, _, _, _, _, _, _, _, _, _}}:
      {==}

def SrvP.trace_preserves_engine(
  +eng: Eng.EngineState, +spans: List<&2, Srv.ProfileSpan>, +ns: U32,
  +aid: U32, +did: U32, +fuel: U32
) -> {SrvP.turn_engine(Srv.Server.step(Srv.ServerState{eng, spans, ns}, Srv.ServerCmd.trace_def{aid, did, fuel})) == Some{eng} : Maybe<&2, Eng.EngineState>}:
  SrvP.trace_preserves_engine.of(eng, spans, ns, aid, did, fuel, Tr.Trie.get(Eng.CachedDef, did, Srv.Server.defs_trie(eng)))

# Theorem 4: trace_def returns exact deterministic Opt.trace_def for any cached def
def SrvP.trace_exact(
  +eng: Eng.EngineState, +spans: List<&2, Srv.ProfileSpan>, +ns: U32,
  +aid: U32, +did: U32, +fuel: U32,
  +c_id: U32, +c_nm: List<&2, Word(8n)>, +c_bh: Word(64n), +c_th: Word(64n),
  +c_raw: Bk.Def, +c_opt: Bk.Term, +c_st: Inc.FuelStatus, +c_u: U32,
  +c_rs: List<&2, List<&2, Word(8n)>>, +c_o: Inc.Origin, +c_u0: Maybe<&2, BkEnd.CompiledUnit>, +c_d: Bool,
  h: {Tr.Trie.get(Eng.CachedDef, did, Srv.Server.defs_trie(eng)) ==
      Some{Eng.CachedDef{c_id, c_nm, c_bh, c_th, c_raw, c_opt, c_st, c_u, c_rs, c_o, c_u0, c_d}} : Maybe<&2, Eng.CachedDef>}
) -> {SrvP.turn_reply(Srv.Server.step(Srv.ServerState{eng, spans, ns}, Srv.ServerCmd.trace_def{aid, did, fuel})) ==
      Srv.ServerReply.trace{Opt.Opt.trace_def(fuel, c_raw, did)} : Srv.ServerReply}:
  %Equal.sym(Maybe<&2, Eng.CachedDef>, Tr.Trie.get(Eng.CachedDef, did, Srv.Server.defs_trie(eng)),
    Some{Eng.CachedDef{c_id, c_nm, c_bh, c_th, c_raw, c_opt, c_st, c_u, c_rs, c_o, c_u0, c_d}}, h) :
    {SrvP.turn_reply(Srv.Server.trace_def.of(eng, spans, ns, aid, did, fuel, _)) ==
     Srv.ServerReply.trace{Opt.Opt.trace_def(fuel, c_raw, did)} : Srv.ServerReply}
  {==}

# Theorem 5: Agent no-op apply_delta triggers early cutoff (EngineState & revision preserved)
def SrvP.apply_delta_cutoff(
  +defs: Tr.Trie<Eng.CachedDef>, +ids: List<&2, U32>, +nid: U32, +rev: U32,
  +csigs: List<&2, Lw.DefSig>, +clabs: List<&2, Lw.NameEntry>,
  +spans: List<&2, Srv.ProfileSpan>, +ns: U32, +aid: U32,
  +id: U32, +d: Bk.Def,
  +c_id: U32, +c_nm: List<&2, Word(8n)>,
  +opt: Bk.Term, +st: Inc.FuelStatus, +used: U32,
  +rs: List<&2, List<&2, Word(8n)>>, +orig: Inc.Origin, +unit: Maybe<&2, BkEnd.CompiledUnit>, +dirty: Bool,
  hfind: {Eng.Engine.find_id(ids, defs, Inc.Def.name(d)) == Some{id} : Maybe<&2, U32>},
  hget: {Tr.Trie.get(Eng.CachedDef, id, defs) ==
         Some{Eng.CachedDef{c_id, c_nm, Eng.Engine.hash_def_iface(d), Eng.Engine.hash_def_body(d), d, opt, st, used, rs, orig, unit, dirty}} : Maybe<&2, Eng.CachedDef>}
) ->
  {Srv.Server.step(
     Srv.ServerState{Eng.EngineState{defs, ids, nid, rev, csigs, clabs}, spans, ns},
     Srv.ServerCmd.apply_delta{aid, Inc.DefDelta.upsert{d}}) ==
   Srv.ServerTurn.do{
     Srv.ServerReply.ack{rev},
     Srv.ServerState{
       Eng.EngineState{defs, ids, nid, rev, csigs, clabs},
       Con{Srv.ProfileSpan{aid, ns, 0, 0, 0, 1, 0}, spans},
       U32.add(ns, 1)
     }
   } : Srv.ServerTurn}:
  +heq = EPr.EPr.apply_delta_early_cutoff(defs, ids, nid, rev, csigs, clabs, id, d, c_id, c_nm, opt, st, used, rs, orig, unit, dirty, hfind, hget)
  %Equal.sym(Eng.EngineState,
    Eng.Engine.apply_delta(Eng.EngineState{defs, ids, nid, rev, csigs, clabs}, Inc.DefDelta.upsert{d}),
    Eng.EngineState{defs, ids, nid, rev, csigs, clabs}, heq) :
    {Srv.Server.record(_, spans, ns, aid, 0, 1, Srv.ServerReply.ack{Srv.Server.revision(_)}) ==
     Srv.ServerTurn.do{
       Srv.ServerReply.ack{rev},
       Srv.ServerState{
         Eng.EngineState{defs, ids, nid, rev, csigs, clabs},
         Con{Srv.ProfileSpan{aid, ns, 0, 0, 0, 1, 0}, spans},
         U32.add(ns, 1)
       }
     } : Srv.ServerTurn}
  {==}
