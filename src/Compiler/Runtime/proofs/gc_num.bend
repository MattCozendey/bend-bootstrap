# collector: numbers
# ==================
#
# A literal is a U32 here, so that nothing counts up to it.

import Base
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/half.bend as H
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/numop.bend as Q
import ../../shared/wasm/sums.bend as S
import ./gc_spec.bend as Sp

def lit.cmp(a: U32, b: U32) -> {U32.cmp(a, b) == Nat.cmp(U32.to_nat(a), U32.to_nat(b)) : Cmp}:
  match a b:
    case U32{+x} U32{+y}:
      Q.cmp.to(32n, x, y)

def lit.le(+a: U32, +b: U32, h: {U32.is_le(a, b) == True{} : Bool}) -> Sp.Le(U32.to_nat(a), U32.to_nat(b)):
  %lit.cmp(a, b) : {Cmp.is_le(_) == True{} : Bool}
  h

def lit.lt(+a: U32, +b: U32, h: {U32.is_lt(a, b) == True{} : Bool}) -> Sp.Lt(U32.to_nat(a), U32.to_nat(b)):
  %lit.cmp(a, b) : {Cmp.is_lt(_) == True{} : Bool}
  h

def lit.fits(a: U32) -> {N.fits(32n, U32.to_nat(a)) == True{} : Bool}:
  match a:
    case U32{+x}:
      N.eq.fits(32n, N.to(32n, x), Equal.cong(Word(32n), Nat, w => N.to(32n, w), N.from(32n, N.to(32n, x)), x, Q.inc.to(32n, x)))

def lit.from(a: U32) -> {U32.from_nat(U32.to_nat(a)) == a : U32}:
  match a:
    case U32{+x}:
      Equal.trans(U32, U32.from_nat(N.to(32n, x)), U32{N.from(32n, N.to(32n, x))}, U32{x}, N.u32.from(N.to(32n, x)),
        Equal.cong(Word(32n), U32, w => U32{w}, N.from(32n, N.to(32n, x)), x, Q.inc.to(32n, x)))

# the number of a sum of 32 bits, when it fits
def from.to(+n: Nat, h: {N.fits(32n, n) == True{} : Bool}) -> {U32.to_nat(U32.from_nat(n)) == n : Nat}:
  %Equal.sym(U32, U32.from_nat(n), U32{N.from(32n, n)}, N.u32.from(n)) : {U32.to_nat(_) == n : Nat}
  N.fits.eq(32n, n, h)

def not.false(b: Bool, h: {False{} == Bool.not(b) : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      h

def lit.add(+a: U32, +b: U32, +h: {H.carry(a, b) == False{} : Bool}) -> {Nat.add(U32.to_nat(a), U32.to_nat(b)) == U32.to_nat(U32.add(a, b)) : Nat}:
  +x = U32.to_nat(a)
  +y = U32.to_nat(b)
  +fits = not.false(N.fits(32n, Nat.add(x, y)),
    (%h : {_ == Bool.not(N.fits(32n, Nat.add(x, y))) : Bool};
     %lit.from(a) : {H.carry(_, b) == Bool.not(N.fits(32n, Nat.add(x, y))) : Bool};
     %lit.from(b) : {H.carry(U32.from_nat(x), _) == Bool.not(N.fits(32n, Nat.add(x, y))) : Bool};
     S.carry(x, y, lit.fits(a), lit.fits(b)) : {False{} == Bool.not(N.fits(32n, Nat.add(x, y))) : Bool}))
  %from.to(Nat.add(x, y), fits) : {_ == U32.to_nat(U32.add(a, b)) : Nat}
  %S.add(x, y) : {U32.to_nat(_) == U32.to_nat(U32.add(a, b)) : Nat}
  %Equal.sym(U32, U32.from_nat(x), a, lit.from(a)) : {U32.to_nat(U32.add(_, U32.from_nat(y))) == U32.to_nat(U32.add(a, b)) : Nat}
  %Equal.sym(U32, U32.from_nat(y), b, lit.from(b)) : {U32.to_nat(U32.add(a, _)) == U32.to_nat(U32.add(a, b)) : Nat}
  {==}

# n times a, and whether it has 32 bits
def Times(n: Nat, +a: U32) -> U32:
  match n:
    case 0n:
      0
    case 1n+p:
      U32.add(a, Times(p, a))

def Times.fits(n: Nat, +a: U32) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+(+p):
      Bool.not(H.carry(a, Times(p, a))) && Times.fits(p, a)

def lit.mul(n: Nat, +a: U32, +h: {Times.fits(n, a) == True{} : Bool}) -> {Nat.mul(n, U32.to_nat(a)) == U32.to_nat(Times(n, a)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      +c = Bool.not(H.carry(a, Times(p, a)))
      %Equal.sym(Nat, Nat.mul(p, U32.to_nat(a)), U32.to_nat(Times(p, a)), lit.mul(p, a, K.and.r(c, Times.fits(p, a), h))) :
        {Nat.add(U32.to_nat(a), _) == U32.to_nat(U32.add(a, Times(p, a))) : Nat}
      lit.add(a, Times(p, a), K.not.t(H.carry(a, Times(p, a)), K.and.l(c, Times.fits(p, a), h)))
