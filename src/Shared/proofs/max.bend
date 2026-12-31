# Bounds for minima and maxima
# ============================

import Base
import ./kit.bend as K
import ./num.bend as N
import ./numop.bend as Q
import ./nums.bend as Nu

def min.r(a: Nat, b: Nat) -> {Nat.is_le(Nat.min(a, b), b) == True{} : Bool}:
  match a b:
    case 0n +c:
      K.le.of_zero(c)
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      min.r(p, q)

def min.l(a: Nat, b: Nat) -> {Nat.is_le(Nat.min(a, b), a) == True{} : Bool}:
  match a b:
    case 0n _:
      {==}
    case 1n+(+p) 0n:
      {==}
    case 1n+p 1n+q:
      min.l(p, q)

def max.or(-P: Nat -> Data, a: Nat, b: Nat, h: P(a), g: P(b)) -> P(Nat.max(a, b)):
  match a b:
    case 0n _:
      g
    case 1n+_ 0n:
      h
    case 1n+(+p) 1n+(+q):
      max.or(x => P(1n+x), p, q, h, g)

def max.l(a: Nat, b: Nat) -> {Nat.is_le(a, Nat.max(a, b)) == True{} : Bool}:
  match a b:
    case 0n +c: K.le.of_zero(c)
    case 1n++p 0n: K.le.refl(1n+p)
    case 1n+p 1n+q: max.l(p, q)

def max.r(a: Nat, b: Nat) -> {Nat.is_le(b, Nat.max(a, b)) == True{} : Bool}:
  match a b:
    case 0n +c: K.le.refl(c)
    case 1n+_ 0n: {==}
    case 1n+p 1n+q: max.r(p, q)

def max.le(a: Nat, b: Nat, +x: Nat, h: {Nat.is_le(a, x) == True{} : Bool}, g: {Nat.is_le(b, x) == True{} : Bool}) -> {Nat.is_le(Nat.max(a, b), x) == True{} : Bool}:
  max.or(i => {Nat.is_le(i, x) == True{} : Bool}, a, b, h, g)

def max.less(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.max(a, b) == b : Nat}:
  match a b:
    case 0n _:
      {==}
    case 1n+(+p) 0n:
      K.ff({Nat.max(1n+p, 0n) == 0n : Nat}, h)
    case 1n+(+p) 1n+(+q):
      Equal.cong(Nat, Nat, x => 1n+x, Nat.max(p, q), q, max.less(p, q, h))

def max.more(a: Nat, b: Nat, h: {Nat.is_le(b, a) == True{} : Bool}) -> {Nat.max(a, b) == a : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+(+q):
      K.ff({Nat.max(0n, 1n+q) == 0n : Nat}, h)
    case 1n+_ 0n:
      {==}
    case 1n+(+p) 1n+(+q):
      Equal.cong(Nat, Nat, x => 1n+x, Nat.max(p, q), p, max.more(p, q, h))

def max.zero(+a: Nat) -> {Nat.max(a, 0n) == a : Nat}:
  max.more(a, 0n, K.le.of_zero(a))

def max.lt(+x: Nat, +y: Nat, e: {Nat.is_lt(x, y) == True{} : Bool}) -> {y == Nat.max(x, y) : Nat}:
  Equal.sym(Nat, Nat.max(x, y), y, max.less(x, y, K.lt.weak(x, y, e)))

def max.ge(+x: Nat, +y: Nat, e: {Nat.is_lt(x, y) == False{} : Bool}) -> {x == Nat.max(x, y) : Nat}:
  Equal.sym(Nat, Nat.max(x, y), x, max.more(x, y, K.lt.not(x, y, e)))

def max.assoc(a: Nat, b: Nat, c: Nat) -> {Nat.max(a, Nat.max(b, c)) == Nat.max(Nat.max(a, b), c) : Nat}:
  match a b c:
    case 0n _ _:
      {==}
    case 1n+_ 0n _:
      {==}
    case 1n+_ 1n+_ 0n:
      {==}
    case 1n+(+p) 1n+(+q) 1n+(+r):
      Equal.cong(Nat, Nat, x => 1n+x, Nat.max(p, Nat.max(q, r)), Nat.max(Nat.max(p, q), r), max.assoc(p, q, r))

# The U32 maximum agrees with Nat.max when both inputs fit.
def pick.max(b: Bool, +x: Nat, +y: Nat, e: {Nat.is_lt(x, y) == b : Bool}) -> {Bool.pick(U32, b, U32{N.from(Nu.n32(), y)}, U32{N.from(Nu.n32(), x)}) == U32{N.from(Nu.n32(), Nat.max(x, y))} : U32}:
  match b:
    case True{}: Equal.cong(Nat, U32, n => U32{N.from(Nu.n32(), n)}, y, Nat.max(x, y), max.lt(x, y, e))
    case False{}: Equal.cong(Nat, U32, n => U32{N.from(Nu.n32(), n)}, x, Nat.max(x, y), max.ge(x, y, e))

def max(+x: Nat, +y: Nat, +hx: {N.fits(Nu.n32(), x) == True{} : Bool}, +hy: {N.fits(Nu.n32(), y) == True{} : Bool}) -> {U32.max(U32.from_nat(x), U32.from_nat(y)) == U32.from_nat(Nat.max(x, y)) : U32}:
  %Equal.sym(U32, U32.from_nat(x), U32{N.from(Nu.n32(), x)}, N.u32.from(x)) : {U32.max(_, U32.from_nat(y)) == U32.from_nat(Nat.max(x, y)) : U32}
  %Equal.sym(U32, U32.from_nat(y), U32{N.from(Nu.n32(), y)}, N.u32.from(y)) : {U32.max(U32{N.from(Nu.n32(), x)}, _) == U32.from_nat(Nat.max(x, y)) : U32}
  %Equal.sym(U32, U32.from_nat(Nat.max(x, y)), U32{N.from(Nu.n32(), Nat.max(x, y))}, N.u32.from(Nat.max(x, y))) : {U32.max(U32{N.from(Nu.n32(), x)}, U32{N.from(Nu.n32(), y)}) == _ : U32}
  %Equal.sym(Cmp, Word.cmp(Nu.n32(), N.from(Nu.n32(), x), N.from(Nu.n32(), y)), Nat.cmp(x, y), Q.cmp(Nu.n32(), x, y, hx, hy)) :
    {Bool.pick(U32, Cmp.is_lt(_), U32{N.from(Nu.n32(), y)}, U32{N.from(Nu.n32(), x)}) == U32{N.from(Nu.n32(), Nat.max(x, y))} : U32}
  pick.max(Nat.is_lt(x, y), x, y, {==})
