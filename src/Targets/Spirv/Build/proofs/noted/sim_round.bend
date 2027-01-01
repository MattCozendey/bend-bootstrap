# sim_round.bend, for the run that notes the frames that it makes (Compiler/Native/proofs/logged.bend). Made by handover/inside/noted.py

import Base
import ../wrong_near.bend as Wn
import ./sim_spec.bend as Ss9Q0
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Flow/spec.bend as Fs
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_round.bend as Own9
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/sim_then.bend as Th
import ../lane/sim_spec.bend as Ss9Q
import ./sim_end.bend as Sn9Q0
import ../lane/since.bend as NwQ
import ../../../../../Compiler/Select/proofs/sim_below.bend as Be

def Round.next(+own9: Ow.Own, +gs: Cl.Funs(), +h0: Ss.Here, +x: Ss.Fix, +k: Nat, +n: Nat, +l: Be.Fms(), +t: Fl.Step, +r: Nt.Res) -> Data:
  Hp.Ex(Nat, i => Hp.Ex(Fl.State, s => Hp.Ex(Ss.Call, d => Hp.Ex(Nat, p => Gc.And(Ss.Path(i, Ss.Fix.bs(x), t, s),
    Gc.And({Fl.State.step(Ss.Fix.bs(x), s) == Ss.Call.step(Ss.Fix.bs(x), d) : Fl.Step}, Gc.And(Th.Ends.in(s, d), Gc.And(Gc.Le(Own9.Call.words(d), 2n+Fs.State.words(s)),
      Gc.And(Own9.Fuel(n, k, p), Ss9Q0.Is.call(own9, gs, h0, x, l, d, p, r))))))))))

def Round.pass(+own9: Ow.Own, +gs: Cl.Funs(), +h0: Ss.Here, +x: Ss.Fix, +k: Nat, +n: Nat, +c: Ss.Call, +r: Nt.Res) -> Data:
  Hp.Ex(Ss.Call, d => Hp.Ex(Nat, p => Gc.And({Ss.Call.step(Ss.Fix.bs(x), c) == Ss.Call.step(Ss.Fix.bs(x), d) : Fl.Step}, Gc.And(Th.Goes.over(c, d), Gc.And(Gc.Lt(Own9.Call.rank(d), Own9.Call.rank(c)),
    Gc.And(Gc.Le(Own9.Call.words(d), Nat.add(17n, Own9.Call.words(c))), Gc.And(Own9.Fuel(n, k, p), Ss9Q0.Is.call(own9, gs, h0, x, Be.Call.below(c), d, p, r))))))))

def Round(+own9: Ow.Own, +gs: Cl.Funs(), +h0: Ss.Here, +x: Ss.Fix, +b: Nat, +k: Nat, +n: Nat, +c: Ss.Call, +r: Nt.Res) -> Data:
  Gc.Alt(Wn.Block(x, c), Gc.Alt(Ss9Q.Ends.stuck(gs, x, Ss.Call.step(Ss.Fix.bs(x), c), r), Gc.Alt(Ss.Ends.more(b, n, r),
    Gc.Alt(Ss9Q0.Ends.memory(own9, gs, x, Ss.Call.step(Ss.Fix.bs(x), c), r), Gc.Alt(Gc.And(Be.Keeps(Ss.Fix.bs(x), c), Round.next(own9, gs, h0, x, k, n, Be.Call.below(c), Ss.Call.step(Ss.Fix.bs(x), c), r)), Round.pass(own9, gs, h0, x, k, n, c, r))))))

def since(+own9: Ow.Own, +gs: Cl.Funs(), +h: Ss.Here, +i: Ss.Here, +x: Ss.Fix, -b: Nat, -k: Nat, -n: Nat, +c: Ss.Call, +r: Nt.Res, +s: NwQ.Since(own9, x, h, i), e: Round(own9, gs, i, x, b, k, n, c, r)) -> Round(own9, gs, h, x, b, k, n, c, r):
  match e:
    case Inl{g}:
      Inl{g}
    case Inr{Inl{g}}:
      Inr{Inl{g}}
    case Inr{Inr{Inl{g}}}:
      Inr{Inr{Inl{g}}}
    case Inr{Inr{Inr{Inl{g}}}}:
      Inr{Inr{Inr{Inl{g}}}}
    case Inr{Inr{Inr{Inr{Inl{(ke, (+j, (+u, (+d, (+p, (e1, (e2, (e3, (e4, (l, g))))))))))}}}}}:
      Inr{Inr{Inr{Inr{Inl{(ke, (j, (u, (d, (p, (e1, (e2, (e3, (e4, (l, Sn9Q0.call.since(own9, gs, h, i, x, Be.Call.below(c), d, p, r, s, g)))))))))))}}}}}
    case Inr{Inr{Inr{Inr{Inr{(+d, (+p, (e1, (e2, (e3, (e4, (l, g)))))))}}}}}:
      Inr{Inr{Inr{Inr{Inr{(d, (p, (e1, (e2, (e3, (e4, (l, Sn9Q0.call.since(own9, gs, h, i, x, Be.Call.below(c), d, p, r, s, g))))))))}}}}}
