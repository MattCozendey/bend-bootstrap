# leg_test.bend, for the run that notes the frames that it makes (Compiler/Native/proofs/logged.bend). Made by handover/inside/noted.py

import Base
import ../../../../../Compiler/Native/proofs/logged.bend as Lg
import ./proofs_leg_run.bend as Lr0
import ../../../../../Compiler/Native/proofs/leg.bend as Leg
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/own/sim_env.bend as SeQ
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Select/proofs/own/sim_end.bend as SnQ
import ../../../../../Compiler/Select/proofs/sim_run.bend as Sr

def stuck.run(+own9: Ow.Own, +n: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>) -> {Lg.run(n, Sl.Ins.stuck(), ls, SsQ.Here.state(own9, h), fs) == Leg.done(Nt.Status.none(), SsQ.Here.state(own9, h)) : Nt.Res}:
  Lr0.run.ret(n, Nt.Exp.imm{Nt.Status.none()}, ls, SsQ.Here.state(own9, h), fs, Nt.Status.none(), SeQ.exp.imm(own9, h, Nt.Status.none(), ls))

def run.one(+own9: Ow.Own, +n: Nat, +b: Bool, +o: Nt.Test, +e: Nt.Exp, +i: Nt.Ins, +j: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, g: {Nt.State.exp(SsQ.Here.state(own9, h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>},
  t: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}) ->
  {Lg.run(n, Nt.Ins.if{o, e, Sl.Exp.any(), i, j}, ls, SsQ.Here.state(own9, h), fs) == Lg.run(n, Sr.Pick(b, i, j), ls, SsQ.Here.state(own9, h), fs) : Nt.Res}:
  Lr0.run.if(n, b, o, e, Sl.Exp.any(), i, j, ls, SsQ.Here.state(own9, h), fs, SnQ.test.one(own9, h, o, e, ls, w, b, g, t))
