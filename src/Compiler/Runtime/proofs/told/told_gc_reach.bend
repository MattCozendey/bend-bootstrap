# gc_reach.bend, for an engine that may refuse. Made by handover/inside/told.py

import Base
import ../gc_heap.bend as Hp
import ../../../Native/impl.bend as Nt
import ../../impl.bend as Rt
import ../gc_spec.bend as Sp
import ../../../../Shared/proofs/kit.bend as K
import ../gc_lin.bend as L
import ../gc_need.bend as Nd
import ../../../../Shared/proofs/nums.bend as Nu
import ../gc_reach.bend as Me0
import ../gc_ensure.bend as En

def Roomy(+y: Rt.Layout, lq: Sp.Lim, +g: Hp.Eng, +e: Nat) -> Data:
  match lq:
    case Sp.Lim.none{}:
      Unit
    case Sp.Lim.most{+l, +a0}:
      Sp.Alt(Sp.Le(e, Nat.mul(Hp.Eng.pages(g), Nt.Page.words())),
        Sp.And({Hp.Eng.oks(g) == Hp.Eng.oks(g) : List<&2, Bool>}, Sp.Le(Nat.add(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), e), Sp.Need.words(y, l, a0))))

def Bound(+y: Rt.Layout, lq: Sp.Lim, +g: Hp.Eng, +full: Nat) -> Data:
  match lq:
    case Sp.Lim.none{}:
      Unit
    case Sp.Lim.most{+l, +a0}:
      Sp.And({Hp.Eng.oks(g) == Hp.Eng.oks(g) : List<&2, Bool>}, Nd.Few(l, a0, Rt.Layout.old(y), Rt.Layout.spare(y), Rt.Layout.slack(y), Rt.Layout.nursery(y), Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), Nt.Nat.half(Nat.add(Nu.n40(), l)),
        Sp.Need.words(y, l, a0), full))

def Gave(+y: Rt.Layout, lq: Sp.Lim, +h: Hp.Eng) -> Data:
  match lq:
    case Sp.Lim.none{}:
      Unit
    case Sp.Lim.most{+l, +a0}:
      Sp.Le(Nat.mul(Nat.add(Rt.Layout.grow(y), Hp.Eng.pages(h)), Nt.Page.words()), Sp.Need.words(y, l, a0))

def gave.of(+y: Rt.Layout, +l: Nat, +a0: Nat, +h: Hp.Eng, +e: Nat, +end: Nat, pg: {end == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, +lt: Sp.Le(1n+end, e), +rm: Sp.Le(Nat.add(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), e), Sp.Need.words(y, l, a0))) -> Gave(y, Sp.Lim.most{l, a0}, h):
  +n = Sp.Need.words(y, l, a0)
  +gw = Nat.mul(Rt.Layout.grow(y), Nt.Page.words())
  %Equal.sym(Nat, Nat.mul(Nat.add(Rt.Layout.grow(y), Hp.Eng.pages(h)), Nt.Page.words()), Nat.add(gw, Nat.mul(Hp.Eng.pages(h), Nt.Page.words())), L.mul.add(Rt.Layout.grow(y), Hp.Eng.pages(h), Nt.Page.words())) : Sp.Le(_, n)
  %pg : Sp.Le(Nat.add(gw, _), n)
  K.le.trans(Nat.add(gw, end), Nat.add(gw, e), n, K.le.mono(gw, end, e, K.le.trans(end, 1n+end, e, K.le.succ(end, end, K.le.refl(end)), lt)), rm)

def bound.later(+y: Rt.Layout, lq: Sp.Lim, +g: Hp.Eng, +h: Hp.Eng, +full: Nat, +gr: En.Grown(g, h), b: Bound(y, lq, g, full)) -> Bound(y, lq, h, full):
  match lq b:
    case Sp.Lim.none{} _:
      Unit{}
    case Sp.Lim.most{+l, +a0} Tuple{e, f}:
      ({==}, f)
