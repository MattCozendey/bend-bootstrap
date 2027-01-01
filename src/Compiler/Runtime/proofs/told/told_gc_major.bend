# gc_major.bend, for an engine that may refuse. Made by handover/inside/told.py

import Base
import ./told_gc_reach.bend as Re0
import ../gc_heap.bend as Hp
import ../gc_room.bend as Rm
import ../../impl.bend as Rt
import ../gc_spec.bend as Sp
import ../gc_major.bend as Me0
import ../../../../Shared/proofs/kit.bend as K

def Low.bound(+y: Rt.Layout, +lq: Sp.Lim, +g: Hp.Eng, +a: Nat, +b: Nat, +u: Nat, +full: Nat, +end: Nat) -> Data:
  Sp.And(Re0.Bound(y, lq, g, full), Rm.Asks(y, lq, a, Nat.add(u, b), full, end))

def bound.later(+y: Rt.Layout, lq: Sp.Lim, +g: Hp.Eng, +full: Nat, +a: Nat, +t: Nat, +b: Nat, +u: Nat, +end: Nat, bd: Re0.Bound(y, lq, g, full), lt: Me0.Later(y, lq, b, a, t, end), no: {Nat.is_eq(b, Rt.Layout.old(y)) == False{} : Bool}, +ub: Sp.Le(Nat.add(u, b), t)) ->
  Low.bound(y, lq, g, a, b, u, full, end):
  match lq bd lt:
    case Sp.Lim.none{} _ _:
      (Unit{}, Unit{})
    case Sp.Lim.most{+l, +a0} d Inl{e}:
      K.ft(Low.bound(y, Sp.Lim.most{l, a0}, g, a, b, u, full, end), Equal.trans(Bool, True{}, Nat.is_eq(b, Rt.Layout.old(y)), False{}, (%e : {True{} == Nat.is_eq(b, _) : Bool}; Equal.sym(Bool, Nat.is_eq(b, b), True{}, K.eq.refl(b))), no))
    case Sp.Lim.most{_, _} d Inr{r}:
      (d, Inr{Rm.ready.le(y, Nat.add(a, Nat.add(u, b)), Nat.add(a, t), end, end, r, K.le.mono(a, Nat.add(u, b), t, ub), K.le.refl(end))})
