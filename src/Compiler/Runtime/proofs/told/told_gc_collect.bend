# gc_collect.bend, for an engine that may refuse. Made by handover/inside/told.py

import Base
import ./told_gc_spec.bend as Sp0
import ./told_gc_reach.bend as Re0
import ../gc_free.bend as Fe
import ../gc_heap.bend as Hp
import ../../../Native/impl.bend as Nt
import ../../../../Shared/proofs/nums.bend as Nu
import ../gc_reserve.bend as Rs
import ../../impl.bend as Rt
import ../gc_spec.bend as Sp
import ../gc_ensure.bend as En

def bound.of(+y: Rt.Layout, lq: Sp.Lim, +m: List<&2, Nt.Wd>, r: Sp.Regs, +g: Hp.Eng, fits: Sp0.Lim.fits(y, lq, Hp.State.of(m, r, g), r)) -> Re0.Bound(y, lq, g, Rs.Regs.full(r)):
  match lq r fits:
    case Sp.Lim.none{} _ _:
      Unit{}
    case Sp.Lim.most{+l, +a0} Sp.Regs{_, _, _, _, _, _, _, _} Tuple{Tuple{e, need}, Tuple{f, _}}:
      (e, (f, (Fe.half.le(Nat.add(Nu.n40(), l)), need)))

def grants.later(+y: Rt.Layout, lq: Sp.Lim, +g: Hp.Eng, +h: Hp.Eng, +gr: En.Grown(g, h), a: Sp0.Lim.grants(y, lq, Hp.Eng.max(g), Hp.Eng.oks(g))) -> Sp0.Lim.grants(y, lq, Hp.Eng.max(h), Hp.Eng.oks(h)):
  match lq a:
    case Sp.Lim.none{} _:
      Unit{}
    case Sp.Lim.most{+l, +a0} Tuple{e, need}:
      ({==}, need)
