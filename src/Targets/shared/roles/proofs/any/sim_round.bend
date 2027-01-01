# sim_round.bend of Compiler/Select/proofs, for each list gs of functions that has those of fine.bend. Made by a script

import Base
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Flow/spec.bend as Fs
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/sim_then.bend as Th
import ./sim_spec.bend as Ss9
import ./sim_end.bend as Sn9
import ../../../../../Compiler/Select/proofs/sim_round.bend as Own9
import ./since.bend as Nw
import ../closed.bend as Cl

def Round.next(+gs: Cl.Funs(), +h0: Ss.Here, +x: Ss.Fix, +k: Nat, +n: Nat, +t: Fl.Step, +r: Nt.Res) -> Data:
  Hp.Ex(Nat, i => Hp.Ex(Fl.State, s => Hp.Ex(Ss.Call, d => Hp.Ex(Nat, p => Gc.And(Ss.Path(i, Ss.Fix.bs(x), t, s),
    Gc.And({Fl.State.step(Ss.Fix.bs(x), s) == Ss.Call.step(Ss.Fix.bs(x), d) : Fl.Step}, Gc.And(Th.Ends.in(s, d), Gc.And(Gc.Le(Own9.Call.words(d), 2n+Fs.State.words(s)),
      Gc.And(Own9.Fuel(n, k, p), Ss9.Is.call(gs, h0, x, d, p, r))))))))))

def Round.pass(+gs: Cl.Funs(), +h0: Ss.Here, +x: Ss.Fix, +k: Nat, +n: Nat, +c: Ss.Call, +r: Nt.Res) -> Data:
  Hp.Ex(Ss.Call, d => Hp.Ex(Nat, p => Gc.And({Ss.Call.step(Ss.Fix.bs(x), c) == Ss.Call.step(Ss.Fix.bs(x), d) : Fl.Step}, Gc.And(Th.Goes.over(c, d), Gc.And(Gc.Lt(Own9.Call.rank(d), Own9.Call.rank(c)),
    Gc.And(Gc.Le(Own9.Call.words(d), Nat.add(17n, Own9.Call.words(c))), Gc.And(Own9.Fuel(n, k, p), Ss9.Is.call(gs, h0, x, d, p, r))))))))

def Round(+gs: Cl.Funs(), +h0: Ss.Here, +x: Ss.Fix, +b: Nat, +k: Nat, +n: Nat, +c: Ss.Call, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.wrong(x, Ss.Call.step(Ss.Fix.bs(x), c)), Gc.Alt(Ss.Ends.stuck(x, Ss.Call.step(Ss.Fix.bs(x), c), r), Gc.Alt(Ss.Ends.more(b, n, r),
    Gc.Alt(Ss.Ends.memory(x, Ss.Call.step(Ss.Fix.bs(x), c), r), Gc.Alt(Round.next(gs, h0, x, k, n, Ss.Call.step(Ss.Fix.bs(x), c), r), Round.pass(gs, h0, x, k, n, c, r))))))

def since(+gs: Cl.Funs(), +h: Ss.Here, +i: Ss.Here, +x: Ss.Fix, -b: Nat, -k: Nat, -n: Nat, -c: Ss.Call, -r: Nt.Res, s: Nw.Since(x, h, i), e: Round(gs, i, x, b, k, n, c, r)) -> Round(gs, h, x, b, k, n, c, r):
  match e:
    case Inl{g}:
      Inl{g}
    case Inr{Inl{g}}:
      Inr{Inl{g}}
    case Inr{Inr{Inl{g}}}:
      Inr{Inr{Inl{g}}}
    case Inr{Inr{Inr{Inl{g}}}}:
      Inr{Inr{Inr{Inl{g}}}}
    case Inr{Inr{Inr{Inr{Inl{(+j, (+u, (+d, (+p, (e1, (e2, (e3, (e4, (l, g)))))))))}}}}}:
      Inr{Inr{Inr{Inr{Inl{(j, (u, (d, (p, (e1, (e2, (e3, (e4, (l, Sn9.call.since(gs, h, i, x, d, p, r, s, g))))))))))}}}}}
    case Inr{Inr{Inr{Inr{Inr{(+d, (+p, (e1, (e2, (e3, (e4, (l, g)))))))}}}}}:
      Inr{Inr{Inr{Inr{Inr{(d, (p, (e1, (e2, (e3, (e4, (l, Sn9.call.since(gs, h, i, x, d, p, r, s, g))))))))}}}}}
