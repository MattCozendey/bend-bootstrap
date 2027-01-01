# gc_room.bend, for an engine that may refuse. Made by handover/inside/told.py

import Base
import ./told_gc_reach.bend as Re0
import ../gc_room.bend as Me0
import ../gc_heap.bend as Hp
import ../gc_need.bend as Nd
import ../../../Native/impl.bend as Nt
import ../../../../Shared/proofs/nums.bend as Nu
import ../../impl.bend as Rt
import ../gc_spec.bend as Sp
import ../../../../Shared/proofs/kit.bend as K
import ../gc_lin.bend as L

def roomy(+y: Rt.Layout, lq: Sp.Lim, +g: Hp.Eng, +a: Nat, +top: Nat, +full: Nat, +end: Nat, pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +ot: Sp.Le(Rt.Layout.old(y), top), b: Re0.Bound(y, lq, g, full), k: Me0.Asks(y, lq, a, top, full, end)) ->
  Re0.Roomy(y, lq, g, Nat.add(Rt.Layout.spare(y), Nat.add(a, top))):
  match lq pg b k:
    case Sp.Lim.none{} _ _ _:
      Unit{}
    case Sp.Lim.most{+l, +a0} _ Tuple{e, f} Inl{Tuple{fa, ft}}:
      Inr{(e, Nd.need.room(l, a0, Rt.Layout.old(y), Rt.Layout.spare(y), Rt.Layout.slack(y), Rt.Layout.nursery(y), Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), Nt.Nat.half(Nat.add(Nu.n40(), l)), Sp.Need.words(y, l, a0), full, f, top, a, ft, fa))}
    case Sp.Lim.most{_, _} p _ Inr{h}:
      Inl{(%p : Sp.Le(Nat.add(Rt.Layout.spare(y), Nat.add(a, top)), _); Me0.ready.room(Rt.Layout.nursery(y), Rt.Layout.spare(y), Rt.Layout.old(y), a, top, end, h, ot) : Sp.Le(Nat.add(Rt.Layout.spare(y), Nat.add(a, top)), Nat.mul(Hp.Eng.pages(g), Nt.Page.words())))}

def bounds(+y: Rt.Layout, lq: Sp.Lim, +g: Hp.Eng, +a: Nat, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +end2: Nat, +next: Nt.Wd, b: Re0.Bound(y, lq, g, full), +k: Me0.Asks(y, lq, a, top, full, end), +up: Sp.Le(end, end2),
  +le: Sp.Le(lim, Nat.add(a, top))) -> Sp.Lim.bounds(y, lq, Sp.Regs{hp, lim, from, to, top, full, end2, next}):
  match lq b k:
    case Sp.Lim.none{} _ _:
      Unit{}
    case Sp.Lim.most{+l, +a0} Tuple{_, Tuple{f1, _}} Inl{Tuple{fa, ft}}:
      (f1, Inl{(K.le.trans(top, full, Nat.add(a0, full), ft, L.le.up(a0, full)), K.le.trans(lim, Nat.add(a, top), Nat.add(a0, full), le, L.le.both(a, a0, top, full, fa, ft)))})
    case Sp.Lim.most{+l, +a0} Tuple{_, Tuple{f1, _}} Inr{h}:
      (f1, Inr{(Me0.ready.le(y, top, Nat.add(a, top), end, end2, h, L.le.up(a, top), up), Me0.ready.le(y, lim, Nat.add(a, top), end, end2, h, le, up))})
