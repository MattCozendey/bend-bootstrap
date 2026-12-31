# leg_test.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ./plain_leg_run.bend as Lr0
import ./own_sim_env.bend as SeQ0
import ../../../../../Compiler/Native/proofs/leg.bend as Leg
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ./own_sim_end.bend as SnQ0
import ../../../../../Compiler/Select/proofs/sim_run.bend as Sr

def stuck.run(+own9: Ow.Own, +n: Nat, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>) -> {Gv9.Leg.run(own9, n, Sl.Ins.stuck(), ls, SsQ.Here.state(own9, h), fs) == Leg.done(Nt.Status.none(), SsQ.Here.state(own9, h)) : Nt.Res}:
  Lr0.run.ret(own9, n, Nt.Exp.imm{Nt.Status.none()}, ls, SsQ.Here.state(own9, h), fs, Nt.Status.none(), SeQ0.exp.imm(own9, h, Nt.Status.none(), ls))

def run.one(+own9: Ow.Own, +n: Nat, +b: Bool, +o: Nt.Test, +e: Nt.Exp, +i: Nt.Ins, +j: Nt.Ins, +ls: List<&2, Nt.Wd>, +h: Ss.Here, +fs: List<&2, Nt.Fun>, +w: Nt.Wd, g: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>},
  t: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>}) ->
  {Gv9.Leg.run(own9, n, Nt.Ins.if{o, e, Sl.Exp.any(), i, j}, ls, SsQ.Here.state(own9, h), fs) == Gv9.Leg.run(own9, n, Sr.Pick(b, i, j), ls, SsQ.Here.state(own9, h), fs) : Nt.Res}:
  Lr0.run.if(own9, n, b, o, e, Sl.Exp.any(), i, j, ls, SsQ.Here.state(own9, h), fs, SnQ0.test.one(own9, h, o, e, ls, w, b, g, t))
