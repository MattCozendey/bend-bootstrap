# gc_reserve.bend, for an engine that may refuse. Made by handover/inside/told.py

import Base
import ./told_gc_reach.bend as Re0
import ../gc_reserve.bend as Me0
import ../gc_core.bend as Cr
import ../gc_gather.bend as Ga
import ../gc_heap.bend as Hp
import ../gc_need.bend as Nd
import ../../../Native/impl.bend as Nt
import ../../../../Shared/proofs/nums.bend as Nu
import ../../impl.bend as Rt
import ../gc_spec.bend as Sp

def roomy.reserve(+y: Rt.Layout, lq: Sp.Lim, +g: Hp.Eng, +n: Nat, +r: Nat, +hp: Nat, +full: Nat, +end: Nat, pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, b: Re0.Bound(y, lq, g, full), k: Ga.Rooted(y, lq, Nat.sub(hp, Rt.Layout.start(y)), r, full, end), few: Cr.Few(lq, n),
  +fu: Sp.Le(Nat.sub(hp, Rt.Layout.start(y)), Rt.Layout.nursery(y)), +or: Sp.Le(Rt.Layout.old(y), r)) -> Re0.Roomy(y, lq, g, Ga.Gather.arg(y, hp, n, r)):
  match lq pg b k few:
    case Sp.Lim.none{} _ _ _ _:
      Unit{}
    case Sp.Lim.most{+l, +a0} _ Tuple{e, f} Inl{fr} few:
      Inr{(e, Nd.need.reserve(l, a0, Rt.Layout.old(y), Rt.Layout.spare(y), Rt.Layout.slack(y), Rt.Layout.nursery(y), Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), Nt.Nat.half(Nat.add(Nu.n40(), l)), Sp.Need.words(y, l, a0), full, f, r,
        Nat.sub(hp, Rt.Layout.start(y)), n, fr, fu, few))}
    case Sp.Lim.most{_, _} p _ Inr{h} few:
      +used = Nat.sub(hp, Rt.Layout.start(y))
      Inl{(%p : Sp.Le(Nat.add(used, Nat.add(n, r)), _); Me0.both.reserve(used, r, Rt.Layout.old(y), end, n, h, few, or) : Sp.Le(Nat.add(used, Nat.add(n, r)), Nat.mul(Hp.Eng.pages(g), Nt.Page.words())))}
