# The SPIR-V compile server: what the shared proofs ask of it
# ============================================================

import Base
import ../../../Shared/queue.bend as Qu
import ../../../Compiler/Build/impl.bend as Bd
import ../../../Incremental/Engine/core.bend as Ec
import ../../../Incremental/Engine/spirv.bend as Es
import ../../../Targets/Spirv/Link/impl.bend as Lk
import ../../../Targets/Spirv/Link/edit.bend as Ed
import ../../../Targets/Spirv/edits.bend as E
import ../../../Targets/Spirv/spec.bend as Sp
import ../core.bend as Sc
import ../contract.bend as G
import ../spirv.bend as Ss
import ./transcript.bend as T
import ./finish.bend as F
import ./drain.bend as D

def Compiled.patches(c: Es.Compiled()) -> List<&2, Ed.Packet>:
  match c:
    case Ec.Compiled{qs, _, _}: Ed.Packets.of(qs)

def Compiled.engine(c: Es.Compiled()) -> Es.Engine():
  match c:
    case Ec.Compiled{_, st, _}: st

def Engine.patches(st: Es.Engine()) -> List<&2, Ed.Packet>:
  Compiled.patches(Es.Engine.compile(st))

def Engine.after(st: Es.Engine()) -> Es.Engine():
  Compiled.engine(Es.Engine.compile(st))

def compiled.is(c: Es.Compiled(), +ps: Qu.Queue<Ed.Packet>, +rev: U32) ->
  {Ss.Server.compiled(c, ps, rev) ==
    Sc.Server.compiled(~Es.Engine(), ~Ed.Packet, ~Sc.Made, ~Ed.Packet.room, ~Ed.Packet.put, Compiled.patches(c), Compiled.engine(c), ps, rev) : Ss.Turn()}:
  match c:
    case Ec.Compiled{_, _, _}: {==}

def steps(m: Nat, +st: Es.Engine(), +rev: U32, +ps: Qu.Queue<Ed.Packet>) -> F.Steps(~Es.Engine(), ~Ed.Packet, ~Sc.Made, ~Ss.Server.step, ~Ed.Packet.room, ~Ed.Packet.put, m, st, rev, ps):
  match m:
    case 0n:
      Unit{}
    case 1n+k:
      ({==}, steps(k, st, rev, D.Cut.rest(Ed.Packet, Sc.Patches.cut(~Ed.Packet, ~Ed.Packet.room, ps, Sc.Reply.room(), Nil{}))))

def same() -> F.Same(~Es.Engine(), ~Ed.Packet, ~Sc.Made, ~Ss.Server.step, ~Ed.Packet.room, ~Ed.Packet.put, ~Engine.patches, ~Engine.after):
  +st => +rev => +ps => compiled.is(Es.Engine.compile(st), ps, rev)

def compiled.on(c: Es.Compiled(), +ps: Qu.Queue<Ed.Packet>, +rev: U32) ->
  F.Yes(T.Goes.on(Es.Engine(), Ed.Packet, Sc.Made, Ss.Server.compiled(c, ps, rev))):
  match c:
    case Ec.Compiled{+qs, +st, _}:
      F.cut.on(~Es.Engine(), ~Ed.Packet, ~Sc.Made, ~Ed.Packet.put,
        Sc.Patches.cut(~Ed.Packet, ~Ed.Packet.room, Sc.Patches.enqueue(~Ed.Packet, ps, Ed.Packets.of(qs)), Sc.Reply.room(), Nil{}), st, rev)

# FACT: only a halt ends the session
def step.on(sv: Ss.Server(), c: Sc.Cmd, no: {G.Cmd.is_halt(c) == False{} : Bool}) ->
  F.Yes(T.Goes.on(Es.Engine(), Ed.Packet, Sc.Made, Ss.Server.step(sv, c))):
  F.step.on(~Es.Engine(), ~Ed.Packet, ~Sc.Made, ~Es.Engine.load, ~Es.Engine.edit, ~Ss.Compile.turn, ~Es.Engine.log,
    ~(st => Ss.Engine.made(st)), ~Ed.Packet.room, ~Ed.Packet.put,
    st => +ps => +rev => compiled.on(Es.Engine.compile(st), ps, rev), sv, c, no)

def Open(o: Bd.Own, n: Nat) -> Ss.Server():
  Ss.Server.open(Lk.Box{}, o, n)

def replies.is(qs: T.List.of(), +t: Nat, +o: Bd.Own, +n: Nat) ->
  {T.Answers(~Es.Engine(), ~Ed.Packet, ~Sc.Made, ~Sc.Made.put, ~Ss.Server.step, qs, t, Open(o, n)) == G.Server.replies(~E.Live, t, o, n, qs) : T.List.of()}:
  match qs:
    case Nil{}: {==}
    case Con{_, _}: {==}

# FACT: a compile of a SPIR-V server has a last part
def Sp.a_module_has_a_last_part():
  F.finishes(~Es.Engine(), ~Ed.Packet, ~Sc.Made, ~Sc.Made.put, ~Ss.Server.step, ~Ed.Packet.room, ~Ed.Packet.put, ~step.on,
    ~Engine.patches, ~Engine.after, ~Open, ~E.Live, +m => +st => +rev => +ps => steps(m, st, rev, ps), same(), +qs => +t => +o => +n => replies.is(qs, t, o, n))
