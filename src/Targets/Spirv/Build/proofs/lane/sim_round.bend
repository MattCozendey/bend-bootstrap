# sim_round.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./sim_spec.bend as Ss9Q
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Select/proofs/sim_then.bend as Th
import ../../../../../Compiler/Flow/spec.bend as Fs
import ../../../../../Compiler/Select/proofs/sim_round.bend as Own9
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ

def Round.next(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +k: Nat, +n: Nat, +t: Fl.Step, +r: Nt.Res) -> Data:
  Hp.Ex(Nat, i => Hp.Ex(Fl.State, s => Hp.Ex(Ss.Call, d => Hp.Ex(Nat, p => Gc.And(Ss.Path(i, Ss.Fix.bs(x), t, s),
    Gc.And({Fl.State.step(Ss.Fix.bs(x), s) == Ss.Call.step(Ss.Fix.bs(x), d) : Fl.Step}, Gc.And(Th.Ends.in(s, d), Gc.And(Gc.Le(Own9.Call.words(d), 2n+Fs.State.words(s)),
      Gc.And(Own9.Fuel(n, k, p), Ss9Q.Is.call(own9, gs, x, d, p, r))))))))))

def Round.pass(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +k: Nat, +n: Nat, +c: Ss.Call, +r: Nt.Res) -> Data:
  Hp.Ex(Ss.Call, d => Hp.Ex(Nat, p => Gc.And({Ss.Call.step(Ss.Fix.bs(x), c) == Ss.Call.step(Ss.Fix.bs(x), d) : Fl.Step}, Gc.And(Th.Goes.over(c, d), Gc.And(Gc.Lt(Own9.Call.rank(d), Own9.Call.rank(c)),
    Gc.And(Gc.Le(Own9.Call.words(d), Nat.add(17n, Own9.Call.words(c))), Gc.And(Own9.Fuel(n, k, p), Ss9Q.Is.call(own9, gs, x, d, p, r))))))))

def Round(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +b: Nat, +k: Nat, +n: Nat, +c: Ss.Call, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.wrong(x, Ss.Call.step(Ss.Fix.bs(x), c)), Gc.Alt(Ss.Ends.stuck(x, Ss.Call.step(Ss.Fix.bs(x), c), r), Gc.Alt(Ss.Ends.more(b, n, r),
    Gc.Alt(Ss.Ends.memory(x, Ss.Call.step(Ss.Fix.bs(x), c), r), Gc.Alt(Round.next(own9, gs, x, k, n, Ss.Call.step(Ss.Fix.bs(x), c), r), Round.pass(own9, gs, x, k, n, c, r))))))
