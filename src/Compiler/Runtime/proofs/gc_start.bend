# collector: the state before the first turn
# ==========================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_fits.bend as Ft
import ./gc_layout.bend as Y

def fst(-A: Data, -B: Data, p: Sp.And(A, B)) -> A:
  (a, _) = p
  a

def snd(-A: Data, -B: Data, p: Sp.And(A, B)) -> B:
  (_, b) = p
  b

# a - b is at most a
def sub.le(a: Nat, b: Nat) -> Sp.Le(Nat.sub(a, b), a):
  match a b:
    case 0n _:
      {==}
    case 1n+(+p) 0n:
      K.le.refl(p)
    case 1n+(+p) 1n+(+q):
      K.le.succ(Nat.sub(p, q), p, sub.le(p, q))

def full.le(+old: Nat, +slack: Nat, +x: Nat, +h: Nat) -> Sp.Le(Nat.add(slack, old), Nat.add(old, Nat.add(x, Nat.add(h, slack)))):
  %K.add.comm(old, slack) : {Nat.is_le(_, Nat.add(old, Nat.add(x, Nat.add(h, slack)))) == True{} : Bool}
  K.le.mono(old, slack, Nat.add(x, Nat.add(h, slack)),
    K.le.trans(slack, Nat.add(h, slack), Nat.add(x, Nat.add(h, slack)), Y.le.up(h, slack), Y.le.up(x, Nat.add(h, slack))))

# the old space of the start is in the bounds of each Lim
def bounds(+y: Rt.Layout, q: Sp.Lim) -> Sp.Lim.bounds(y, q, Sp.Start.regs(y)):
  match q:
    case Sp.Lim.none{}:
      Unit{}
    case Sp.Lim.most{+l, +m}:
      +old = Rt.Layout.old(y)
      +slack = Rt.Layout.slack(y)
      +x = Nat.add(Sp.Roots.most(), l)
      +top = K.le.trans(old, Nat.add(slack, old), Nat.add(m, Nat.add(slack, old)), Y.le.up(slack, old), Y.le.up(m, Nat.add(slack, old)))
      (full.le(old, slack, x, Nt.Nat.half(x)),
        Inl{(top, K.le.trans(Rt.Layout.lim(y), old, Nat.add(m, Nat.add(slack, old)), sub.le(old, Rt.Layout.spare(y)), top))})

def Sp.start(y, fine, max, oks, few, most, q, grants):
  (_, (_, (_, (+big, _)))) = fine
  +a = Rt.Layout.start(y)
  +old = Rt.Layout.old(y)
  (({==}, (Inl{({==}, (K.le.refl(a), (K.le.add(a, Rt.Layout.nursery(y)), (({==}, ({==}, ({==}, K.le.refl(old)))), big))))}, ({==}, (few, Ft.upto.of(max, Sp.Pages.most(), most))))), (grants, bounds(y, q)))
