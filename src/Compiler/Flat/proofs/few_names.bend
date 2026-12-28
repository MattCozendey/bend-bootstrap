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
import ../../Runtime/proofs/gc_lin.bend as L

def Key() -> Data:
  List<&2, Word(8n)>

def Keys() -> Data:
  List<&2, List<&2, Word(8n)>>

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

# Names in a list
# ---------------

def has(xs: Keys(), +k: Key()) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{x, rest}:
      Bool.or(Sd.Name.is_eq(x, k), has(rest, k))

def In(xs: Keys(), +k: Key()) -> Data:
  {has(xs, k) == True{} : Bool}

# each name of ys is in xs
def Sub(ys: Keys(), +xs: Keys()) -> Data:
  match ys:
    case Nil{}:
      Unit
    case Con{+y, rest}:
      K.P2(In(xs, y), Sub(rest, xs))

def or.r(a: Bool, -b: Bool, h: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def in.more(+x: Key(), +xs: Keys(), +k: Key(), h: In(xs, k)) -> In(Con{x, xs}, k):
  or.r(Sd.Name.is_eq(x, k), has(xs, k), h)

def in.first(+x: Key(), -xs: Keys()) -> In(Con{x, xs}, x):
  %Equal.sym(Bool, Sd.Name.is_eq(x, x), True{}, Np.name.refl(x)) : {Bool.or(_, has(xs, x)) == True{} : Bool}
  {==}

def sub.more(ys: Keys(), +x: Key(), +xs: Keys(), h: Sub(ys, xs)) -> Sub(ys, Con{x, xs}):
  match ys:
    case Nil{}:
      Unit{}
    case Con{+y, +rest}:
      (a, b) = h
      (in.more(x, xs, y, a), sub.more(rest, x, xs, b))

def sub.refl(xs: Keys()) -> Sub(xs, xs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      (in.first(x, rest), sub.more(rest, x, rest, sub.refl(rest)))

# Entries that a table has
# ------------------------

def One(b: Bool) -> Nat:
  match b:
    case True{}:
      1n
    case False{}:
      0n

def one.most(b: Bool) -> {Nat.is_le(One(b), 1n) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def one.true(b: Bool, -c: Bool, e: {c == True{} : Bool}) -> {Nat.is_le(One(b), One(c)) == True{} : Bool}:
  %Equal.sym(Bool, c, True{}, e) : {Nat.is_le(One(b), One(_)) == True{} : Bool}
  one.most(b)

def later(+a: Nat, +a2: Nat, +b: Nat, +b2: Nat, h: {Nat.is_le(a, a2) == True{} : Bool}, g: {Nat.is_le(1n+b, b2) == True{} : Bool}) -> {Nat.is_le(1n+Nat.add(a, b), Nat.add(a2, b2)) == True{} : Bool}:
  L.lin([a, a2, b, b2], L.P{L.C{1n}, L.P{L.V{0n}, L.V{2n}}}, L.P{L.V{1n}, L.V{3n}}, [L.F{L.V{0n}, L.V{1n}}, L.F{L.P{L.C{1n}, L.V{2n}}, L.V{3n}}], (h, (g, Unit{})), {==})

def size.lo(+a: Nat, +a2: Nat, +b: Nat, h: {Nat.is_le(a2, 1n+a) == True{} : Bool}) -> {Nat.is_le(1n+Nat.add(a2, b), 2n+Nat.add(a, b)) == True{} : Bool}:
  L.lin([a, a2, b], L.P{L.C{1n}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.C{2n}, L.P{L.V{0n}, L.V{2n}}}, [L.F{L.V{1n}, L.P{L.C{1n}, L.V{0n}}}], (h, Unit{}), {==})

def size.hi(+a: Nat, +b: Nat, +b2: Nat, h: {Nat.is_le(b2, 1n+b) == True{} : Bool}) -> {Nat.is_le(1n+Nat.add(a, b2), 2n+Nat.add(a, b)) == True{} : Bool}:
  L.lin([a, b, b2], L.P{L.C{1n}, L.P{L.V{0n}, L.V{2n}}}, L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, [L.F{L.V{2n}, L.P{L.C{1n}, L.V{1n}}}], (h, Unit{}), {==})
