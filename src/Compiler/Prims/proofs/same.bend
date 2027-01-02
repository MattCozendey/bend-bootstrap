# Prims: the comparison of a body
# ===============================

import Base
import ../impl.bend as Pm
import ./kit.bend as K

def all.l(a: Bool, -b: Unit -> Bool, h: {Pm.Bool.all(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def all.r(a: Bool, -b: Unit -> Bool, h: {Pm.Bool.all(a, b) == True{} : Bool}) -> {b(Unit{}) == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      K.ff({b(Unit{}) == True{} : Bool}, h)

def nat.eq(a: Nat, b: Nat, +h: {Nat.is_eq(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n++q:
      K.ff({0n == 1n+q : Nat}, h)
    case 1n++p 0n:
      K.ff({1n+p == 0n : Nat}, h)
    case 1n++p 1n++q:
      Equal.cong(Nat, Nat, z => 1n+z, p, q, nat.eq(p, q, h))
