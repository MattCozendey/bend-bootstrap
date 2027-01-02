# flat: how many names a table has
# ================================
#
# A table has each name once. So when all its names are in the list xs, it has no more of
# them than xs has entries. The proof counts the entries of xs that the table has (hits):
# a new name makes the table one larger, and it hits an entry more.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as K
import ../../Names/proof.bend as Np
import ../../../Shared/proofs/lin.bend as L
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Shared/proofs/divide.bend as Dv

def Key() -> Data:
  List<&2, Word(8n)>

def Keys() -> Data:
  List<&2, List<&2, Word(8n)>>

# Names in a list
# ---------------

def In(xs: Keys(), +k: Key()) -> Data:
  K.Yes(Sd.Names.has(xs, k))

# each name of ys is in xs
def Sub(ys: Keys(), +xs: Keys()) -> Data:
  match ys:
    case Nil{}:
      Unit
    case Con{+y, rest}:
      K.P2(In(xs, y), Sub(rest, xs))

def in.first(+x: Key(), -xs: Keys()) -> In(Con{x, xs}, x):
  %Equal.sym(Bool, Sd.Name.is_eq(x, x), True{}, Np.name.refl(x)) : K.Yes(Bool.or(_, Sd.Names.has(xs, x)))
  {==}

def sub.more(ys: Keys(), +x: Key(), +xs: Keys(), h: Sub(ys, xs)) -> Sub(ys, Con{x, xs}):
  match ys:
    case Nil{}:
      Unit{}
    case Con{+y, +rest}:
      (a, b) = h
      (Bo.or.r(Sd.Name.is_eq(x, y), Sd.Names.has(xs, y), a), sub.more(rest, x, xs, b))

def sub.refl(xs: Keys()) -> Sub(xs, xs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      (in.first(x, rest), sub.more(rest, x, rest, sub.refl(rest)))

# Entries that a table has
# ------------------------

def one.most(b: Bool) -> K.Yes(Nat.is_le(Dv.one(b), 1n)):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def later(+a: Nat, +a2: Nat, +b: Nat, +b2: Nat, h: K.Yes(Nat.is_le(a, a2)), g: K.Yes(Nat.is_le(1n+b, b2))) -> K.Yes(Nat.is_le(1n+Nat.add(a, b), Nat.add(a2, b2))):
  L.le([a, a2, b, b2], [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.C{1n}, L.V{2n}}, L.V{3n}}], L.p.C12(), L.P{L.V{1n}, L.V{3n}}, (h, (g, {==})))
