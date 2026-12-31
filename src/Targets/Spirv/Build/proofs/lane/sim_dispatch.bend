# sim_dispatch.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./sim_round.bend as Rd9Q
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Select/proofs/sim_end.bend as Sn
import ../../../../../Compiler/Select/proofs/sim_dispatch.bend as Own9
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ./sim_rkit.bend as Rk9Q
import ../../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ../../../../../Compiler/Select/proofs/sim_env.bend as Se
import ../../../../../Compiler/Select/proofs/sim_test.bend as St
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Select/proofs/own/sim_env.bend as SeQ
import ../../../../../Compiler/Select/proofs/own/sim_test.bend as StQ
import ../../../../../Compiler/Select/proofs/own/sim_end.bend as SnQ

def Runs(+own9: Ow.Own, +gs: Cl.Funs(), r: Own9.Run, c: Nt.Ins) -> Data:
  match r:
    case Own9.Run{+x, +n, call, ls, h}:
      Rd9Q.Round(own9, gs, x, Sn.Code.steps(x), 1n, n, call, Nt.Ins.run(n, c, ls, Ss.Here.state(h), gs))

def choose(+own9: Ow.Own, +gs: Cl.Funs(), +r: Own9.Run, +i: Nat, +w: Nt.Wd, +b: Bool, +o: Nt.Test, +yes: Nt.Ins, +no: Nt.Ins,
    g: Own9.At(r, i, w), t: {Nt.Test.run(o, w, Nt.Wd.none{}) == Some{b} : Maybe<&2, Bool>},
    next: Runs(own9, gs, r, Sr.Pick(b, yes, no))) -> Runs(own9, gs, r, Rt.If1(o, Rt.L(i), yes, no)):
  match r:
    case Own9.Run{+x, +n, +call, +ls, +h}:
      Rk9Q.same(own9, gs, x, n, call,
        Nt.Ins.run(n, Rt.If1(o, Rt.L(i), yes, no), ls, Ss.Here.state(h), gs),
        Nt.Ins.run(n, Sr.Pick(b, yes, no), ls, Ss.Here.state(h), gs),
        St.run.one(n, b, o, Rt.L(i), yes, no, ls, h, gs, w, Se.exp.loc(h, i, ls, w, g), t), next)
