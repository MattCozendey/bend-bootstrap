# own_done_spec.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen_done.py

import Base
import ../seen/own_sim_spec.bend as SsQ0
import ../../../../../Compiler/Select/proofs/own/own_done_spec.bend as Me0
import ../../../../../Compiler/Select/proofs/own/deep.bend as Dp9
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Select/proofs/done_spec.bend as Me9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Select/proofs/sim_val.bend as Sv
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow

law strict:
  for +own9: Dp9.Deep()
  for +x: Ss.Fix
  for +fine: SsQ.Fix.fine(Dp9.own(own9), x)
  for +h: Ss.Here
  for +live: SsQ.Here.live(Dp9.own(own9), x, h)
  for +spare: Me9.Here.spare(x, h)
  for +v: Fl.Val
  for +term: Ss.T(Fl.Val.is_term(v))
  for +good: Ss.T(Re.Val.is_good(v, Re.Place.value{}))
  for +other: {Maybe.is_some(&2, Fl.View, Fl.Val.view(v)) == False{} : Bool}
  for +w: Nt.Wd
  for +holds: SsQ.Here.holds(Dp9.own(own9), h, Re.Tree.of(v), w)
  for +a: Nat
  for +past: Me9.Here.past(h, a)
  for +k: Nat
  for +n: Nat
  Gc.Alt(Ss.Ends.more(Ss.Helper.steps(x), n, SsQ0.Helper.run(Dp9.own(own9), x, n, Rt.Rt.strict(), [w], h)),
    Hp.Ex(List<&2, Nt.Wd>, m => Gc.And({SsQ0.Helper.run(Dp9.own(own9), x, n, Rt.Rt.strict(), [w], h) == Nt.Res.ret{Sv.Val.cell(Me9.Val.strict(v), Rt.Strict.fields(), False{}), SsQ.Here.state(Dp9.own(own9), Me9.Here.with(h, m))} : Nt.Res},
      Gc.And(Me0.Here.keeps(own9, h, m, a, k), Me0.Here.fields(own9, h, Me9.Val.strict(v), m, Rt.Strict.fields())))))

law byte:
  for +own9: Dp9.Deep()
  for +x: Ss.Fix
  for +fine: SsQ.Fix.fine(Dp9.own(own9), x)
  for +h: Ss.Here
  for +live: SsQ.Here.live(Dp9.own(own9), x, h)
  for +spare: Me9.Here.spare(x, h)
  for +v: Fl.Val
  for +term: Ss.T(Fl.Val.is_term(v))
  for +good: Ss.T(Re.Val.is_good(v, Re.Place.value{}))
  for +w: Nt.Wd
  for +holds: SsQ.Here.holds(Dp9.own(own9), h, Re.Tree.of(v), w)
  for +a: Nat
  for +past: Me9.Here.past(h, a)
  for +k: Nat
  for +n: Nat
  Gc.Alt(Ss.Ends.more(Me9.Byte.steps(x), n, SsQ0.Helper.run(Dp9.own(own9), x, n, Rt.Rt.byte(), [w], h)),
    Hp.Ex(List<&2, Nt.Wd>, m => Gc.And({SsQ0.Helper.run(Dp9.own(own9), x, n, Rt.Rt.byte(), [w], h) == Nt.Res.ret{Me9.Byte.word(Me9.Val.byte(v)), SsQ.Here.state(Dp9.own(own9), Me9.Here.with(h, m))} : Nt.Res}, Me0.Here.keeps(own9, h, m, a, k))))
