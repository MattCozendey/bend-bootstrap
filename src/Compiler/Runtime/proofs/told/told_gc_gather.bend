# gc_gather.bend, for an engine that may refuse. Made by handover/inside/told.py

import Base
import ./told_gc_reach.bend as Re0
import ../gc_gather.bend as Me0
import ../gc_core.bend as Cr
import ../gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ../gc_lin.bend as L
import ../gc_major.bend as Mj
import ../gc_need.bend as Nd
import ../../../Native/impl.bend as Nt
import ../../../../Shared/proofs/nums.bend as Nu
import ../../impl.bend as Rt
import ../gc_spec.bend as Sp

def roomy.major(+y: Rt.Layout, lq: Sp.Lim, +g: Hp.Eng, +n: Nat, +r: Nat, +used: Nat, +top: Nat, +full: Nat, +end: Nat, pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, b: Re0.Bound(y, lq, g, full), k: Me0.Rooted(y, lq, used, r, full, end),
  few: Cr.Few(lq, n), +fu: Sp.Le(used, Rt.Layout.nursery(y)), +ft: Sp.Le(top, Nat.add(used, Nat.add(n, r))), +ot: Sp.Le(Rt.Layout.old(y), top)) -> Re0.Roomy(y, lq, g, Mj.Major.arg(n, top, Rt.Layout.old(y))):
  match lq pg b k few:
    case Sp.Lim.none{} _ _ _ _:
      Unit{}
    case Sp.Lim.most{+l, +a0} _ Tuple{e, f} Inl{fr} few:
      Inr{(e, Nd.need.major(l, a0, Rt.Layout.old(y), Rt.Layout.spare(y), Rt.Layout.slack(y), Rt.Layout.nursery(y), Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), Nt.Nat.half(Nat.add(Nu.n40(), l)), Sp.Need.words(y, l, a0), full, f, r, used, n, top,
        Nat.sub(top, Rt.Layout.old(y)), fr, fu, few, ft, L.le.eq(Nat.add(Rt.Layout.old(y), Nat.sub(top, Rt.Layout.old(y))), top, K.le.sub(Rt.Layout.old(y), top, ot))))}
    case Sp.Lim.most{_, _} p _ Inr{h} few:
      +d = Nat.sub(top, Rt.Layout.old(y))
      Inl{(%p : Sp.Le(Nat.add(d, Nat.add(n, top)), _); Me0.both.major(used, r, Rt.Layout.old(y), end, n, top, d, h, few, ft, L.le.eq(Nat.add(Rt.Layout.old(y), d), top, K.le.sub(Rt.Layout.old(y), top, ot)))
        : Sp.Le(Nat.add(d, Nat.add(n, top)), Nat.mul(Hp.Eng.pages(g), Nt.Page.words())))}

def roomy.young(+y: Rt.Layout, lq: Sp.Lim, +g: Hp.Eng, +n: Nat, +a: Nat, +b: Nat, +top: Nat, +end: Nat, pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +h: Sp.Le(Me0.Late.arg(y, a, top), end), few: Cr.Few(lq, n),
  +lb: Sp.Le(Rt.Layout.old(y), b), +bt: Sp.Le(b, top)) -> Re0.Roomy(y, lq, g, Mj.Major.arg(n, top, b)):
  match lq few:
    case Sp.Lim.none{} _:
      Unit{}
    case Sp.Lim.most{_, _} few:
      Inl{(%pg : Sp.Le(Mj.Major.arg(n, top, b), _); Me0.young.sum(Rt.Layout.nursery(y), Rt.Layout.spare(y), a, Nat.sub(top, Rt.Layout.old(y)), top, Nat.sub(top, b), n, end, h, few, Me0.sub.less(top, Rt.Layout.old(y), b, lb, bt))
        : Sp.Le(Mj.Major.arg(n, top, b), Nat.mul(Hp.Eng.pages(g), Nt.Page.words())))}
