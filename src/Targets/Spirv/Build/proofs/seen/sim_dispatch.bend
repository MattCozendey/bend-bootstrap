# sim_dispatch.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_dispatch.bend as Own9
import ../lane/sim_round.bend as Rd9Q
import ../../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ./leg_test.bend as LtQ0
import ./own_sim_env.bend as SeQ0
import ../lane/sim_rkit.bend as Rk9Q
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Select/proofs/sim_run.bend as Sr

def Runs(+own9: Ow.Own, +gs: Cl.Funs(), r: Own9.Run, c: Nt.Ins) -> Data:
  match r:
    case Own9.Run{+x, +n, call, ls, +h}:
      Rd9Q.Round(own9, gs, h, x, Sn.Code.steps(x), 1n, n, call, Gv9.Leg.run(own9, n, c, ls, SsQ.Here.state(own9, h), gs))

def choose(+own9: Ow.Own, +gs: Cl.Funs(), +r: Own9.Run, +i: Nat, +w: Nt.Wd, +b: Bool, +o: Nt.Test, +yes: Nt.Ins, +no: Nt.Ins,
    g: Own9.At(r, i, w), t: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>},
    next: Runs(own9, gs, r, Sr.Pick(b, yes, no))) -> Runs(own9, gs, r, Rt.If1(o, Rt.L(i), yes, no)):
  match r:
    case Own9.Run{+x, +n, +call, +ls, +h}:
      Rk9Q.same(own9, gs, h, x, n, call,
        Gv9.Leg.run(own9, n, Rt.If1(o, Rt.L(i), yes, no), ls, SsQ.Here.state(own9, h), gs),
        Gv9.Leg.run(own9, n, Sr.Pick(b, yes, no), ls, SsQ.Here.state(own9, h), gs),
        LtQ0.run.one(own9, n, b, o, Rt.L(i), yes, no, ls, h, gs, w, SeQ0.exp.loc(own9, h, i, ls, w, g), t), next)
