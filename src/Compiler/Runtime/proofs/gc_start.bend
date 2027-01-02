# collector: the state before the first turn
# ==========================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_fits.bend as Ft
import ./gc_layout.bend as Y
import ../../../Shared/proofs/lin.bend as Slin

# a - b is at most a
def sub.le(a: Nat, b: Nat) -> Sp.Le(Nat.sub(a, b), a):
  match a b:
    case 0n _:
      {==}
    case 1n+(+p) 0n:
      K.le.refl(p)
    case 1n+(+p) 1n+(+q):
      K.le.succ(Nat.sub(p, q), p, sub.le(p, q))

# the old space of the start is in the bounds of each Lim
def bounds(+y: Rt.Layout, q: Sp.Lim) -> Sp.Lim.bounds(y, q, Sp.Start.regs(y)):
  match q:
    case Sp.Lim.none{}:
      Unit{}
    case Sp.Lim.most{+l, +m}:
      +old = Rt.Layout.old(y)
      +slack = Rt.Layout.slack(y)
      +x = Nat.add(Sp.Roots.most(), l)
      +top = K.le.trans(old, Nat.add(slack, old), Nat.add(m, Nat.add(slack, old)), Slin.le.up(slack, old), Slin.le.up(m, Nat.add(slack, old)))
      ((%K.add.comm(old, slack) : K.Yes(Nat.is_le(_, Nat.add(old, Nat.add(x, Nat.add(Nt.Nat.half(x), slack))))); K.le.mono(old, slack, Nat.add(x, Nat.add(Nt.Nat.half(x), slack)), K.le.trans(slack, Nat.add(Nt.Nat.half(x), slack), Nat.add(x, Nat.add(Nt.Nat.half(x), slack)), Slin.le.up(Nt.Nat.half(x), slack), Slin.le.up(x, Nat.add(Nt.Nat.half(x), slack))))),
        Inl{(top, K.le.trans(Rt.Layout.lim(y), old, Nat.add(m, Nat.add(slack, old)), sub.le(old, Rt.Layout.spare(y)), top))})

def Sp.start(y, fine, max, oks, few, most, q, grants):
  (_, (_, (_, (+big, _)))) = fine
  +a = Rt.Layout.start(y)
  +old = Rt.Layout.old(y)
  (({==}, (Inl{({==}, (K.le.refl(a), (K.le.add(a, Rt.Layout.nursery(y)), (({==}, ({==}, ({==}, K.le.refl(old)))), big))))}, ({==}, (few, Ft.upto.of(max, Sp.Pages.most(), most))))), (grants, bounds(y, q)))
