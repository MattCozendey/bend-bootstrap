# done_spec.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own_done.py

import Base
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Native/impl.bend as Nt
import ../sim_spec.bend as Ss
import ../../../Runtime/proofs/own_heap.bend as Ow
import ./deep.bend as Dp
import ../rel.bend as Re
import ../../../Flow/impl.bend as Fl
import ./sim_spec.bend as SsQ
import ../done_spec.bend as Me9
import ../sim_val.bend as Sv
import ../../../Runtime/impl.bend as Rt

def Here.keeps(+own9: Dp.Deep(), h: Ss.Here, +m: List<&2, Nt.Wd>, +a: Nat, +k: Nat) -> Data:
  match h:
    case Ss.Here{+m0, _, +g, +new, +old}:
      Gc.And(Ow.Keeps(Dp.own(own9), m0, new, old, m, new, old), Gc.And({Hp.Mem.words(k, m, a) == Hp.Mem.words(k, m0, a) : List<&2, Nt.Wd>}, Ow.Flats(Dp.own(own9), m, Hp.Eng.max(g))))

def Here.fields(+own9: Dp.Deep(), h: Ss.Here, v: Fl.Val, +m: List<&2, Nt.Wd>, a: Nat) -> Data:
  match h v:
    case Ss.Here{_, _, _, +new, +old} Fl.Val.ctor{_, vs}:
      Ow.Holds.list(Dp.own(own9), Re.Val.tree(vs, True{}), m, new, old, a)
    case _ _:
      Unit

law strict:
  for +own9: Dp.Deep()
  for +x: Ss.Fix
  for +fine: Ss.Fix.fine(x)
  for +h: Ss.Here
  for +live: SsQ.Here.live(Dp.own(own9), x, h)
  for +spare: Me9.Here.spare(x, h)
  for +v: Fl.Val
  for +term: Ss.T(Fl.Val.is_term(v))
  for +good: Ss.T(Re.Val.is_good(v, Re.Place.value{}))
  for +other: {Maybe.is_some(&2, Fl.View, Fl.Val.view(v)) == False{} : Bool}
  for +w: Nt.Wd
  for +holds: SsQ.Here.holds(Dp.own(own9), h, Re.Tree.of(v), w)
  for +a: Nat
  for +past: Me9.Here.past(h, a)
  for +k: Nat
  for +n: Nat
  Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, SsQ.Helper.run(Dp.own(own9), x, n, Rt.Rt.strict(), [w], h)),
    Hp.Ex(List<&2, Nt.Wd>, m => Gc.And({SsQ.Helper.run(Dp.own(own9), x, n, Rt.Rt.strict(), [w], h) == Nt.Res.ret{Sv.Val.cell(Me9.Val.strict(v), Rt.Strict.fields(), False{}), SsQ.Here.state(Dp.own(own9), Me9.Here.with(h, m))} : Nt.Res},
      Gc.And(Here.keeps(own9, h, m, a, k), Here.fields(own9, h, Me9.Val.strict(v), m, Rt.Strict.fields())))))

law byte:
  for +own9: Dp.Deep()
  for +x: Ss.Fix
  for +fine: Ss.Fix.fine(x)
  for +h: Ss.Here
  for +live: SsQ.Here.live(Dp.own(own9), x, h)
  for +spare: Me9.Here.spare(x, h)
  for +v: Fl.Val
  for +term: Ss.T(Fl.Val.is_term(v))
  for +good: Ss.T(Re.Val.is_good(v, Re.Place.value{}))
  for +w: Nt.Wd
  for +holds: SsQ.Here.holds(Dp.own(own9), h, Re.Tree.of(v), w)
  for +a: Nat
  for +past: Me9.Here.past(h, a)
  for +k: Nat
  for +n: Nat
  Gc.Alt(Ss.Ends.more(Me9.Byte.steps(x), n, SsQ.Helper.run(Dp.own(own9), x, n, Rt.Rt.byte(), [w], h)),
    Hp.Ex(List<&2, Nt.Wd>, m => Gc.And({SsQ.Helper.run(Dp.own(own9), x, n, Rt.Rt.byte(), [w], h) == Nt.Res.ret{Me9.Byte.word(Me9.Val.byte(v)), SsQ.Here.state(Dp.own(own9), Me9.Here.with(h, m))} : Nt.Res}, Here.keeps(own9, h, m, a, k))))
