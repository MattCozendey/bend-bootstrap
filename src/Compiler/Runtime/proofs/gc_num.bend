# collector: numbers
# ==================
#
# A literal is a U32 here, so that nothing counts up to it.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/lin.bend as L
import ../../../Shared/proofs/half.bend as H
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/sums.bend as S
import ../../Native/impl.bend as Nt
import ./gc_spec.bend as Sp

def lit.cmp(a: U32, b: U32) -> {U32.cmp(a, b) == Nat.cmp(U32.to_nat(a), U32.to_nat(b)) : Cmp}:
  match a b:
    case U32{+x} U32{+y}:
      Q.cmp.to(32n, x, y)

def lit.le(+a: U32, +b: U32, h: {U32.is_le(a, b) == True{} : Bool}) -> Sp.Le(U32.to_nat(a), U32.to_nat(b)):
  %lit.cmp(a, b) : {Cmp.is_le(_) == True{} : Bool}
  h

# the lemmas of Shared with the type folded as Sp.Le: `bend -o` writes out a great number in a type that is not
def le.trans(+a: Nat, +b: Nat, +c: Nat, h: Sp.Le(a, b), g: Sp.Le(b, c)) -> Sp.Le(a, c):
  K.le.trans(a, b, c, h, g)

def le.mul(+a: Nat, +b: Nat, +c: Nat, h: Sp.Le(a, b)) -> Sp.Le(Nat.mul(a, c), Nat.mul(b, c)):
  L.le.mul(a, b, c, h)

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

# Doubles
# -------

def add.double(a: Nat, +b: Nat) -> {Nat.add(Nat.double(a), Nat.double(b)) == Nat.double(Nat.add(a, b)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, n => 2n+n, Nat.add(Nat.double(p), Nat.double(b)), Nat.double(Nat.add(p, b)), add.double(p, b))

def double.add(n: Nat) -> {Nat.double(n) == Nat.add(n, n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      %Equal.sym(Nat, Nat.add(p, 1n+p), 1n+Nat.add(p, p), K.add.succ(p, p)) : {2n+Nat.double(p) == 1n+_ : Nat}
      Equal.cong(Nat, Nat, n => 2n+n, Nat.double(p), Nat.add(p, p), double.add(p))

def mul.double(n: Nat, +b: Nat) -> {Nat.mul(n, Nat.double(b)) == Nat.double(Nat.mul(n, b)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      %Equal.sym(Nat, Nat.mul(p, Nat.double(b)), Nat.double(Nat.mul(p, b)), mul.double(p, b)) :
        {Nat.add(Nat.double(b), _) == Nat.double(Nat.add(b, Nat.mul(p, b))) : Nat}
      add.double(b, Nat.mul(p, b))

def mul.one(n: Nat) -> {Nat.mul(n, 1n) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, n => 1n+n, Nat.mul(p, 1n), p, mul.one(p))

# n doubled k times
def Nat.twice(k: Nat, n: Nat) -> Nat:
  match k:
    case 0n:
      n
    case 1n+p:
      Nat.twice(p, Nat.double(n))

def mul.twice(k: Nat, +n: Nat, +b: Nat) -> {Nat.twice(k, Nat.mul(n, b)) == Nat.mul(n, Nat.twice(k, b)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      %mul.double(n, b) : {Nat.twice(p, _) == Nat.mul(n, Nat.twice(p, Nat.double(b))) : Nat}
      mul.twice(p, n, Nat.double(b))

# a page has 2^13 words
def page.twice() -> {Nat.twice(13n, 1n) == Nt.Page.words() : Nat}:
  {==}

def pages.twice(+n: Nat) -> {Nat.twice(13n, n) == Nat.mul(n, Nt.Page.words()) : Nat}:
  %page.twice() : {Nat.twice(13n, n) == Nat.mul(n, _) : Nat}
  Equal.trans(Nat, Nat.twice(13n, n), Nat.twice(13n, Nat.mul(n, 1n)), Nat.mul(n, Nat.twice(13n, 1n)),
    Equal.cong(Nat, Nat, x => Nat.twice(13n, x), n, Nat.mul(n, 1n), Equal.sym(Nat, Nat.mul(n, 1n), n, mul.one(n))), mul.twice(13n, n, 1n))

# a doubled k times, and whether it has 32 bits
def Twice(k: Nat, +a: U32) -> U32:
  match k:
    case 0n:
      a
    case 1n+p:
      Twice(p, U32.add(a, a))

def Twice.fits(k: Nat, +a: U32) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n+p:
      Bool.not(H.carry(a, a)) && Twice.fits(p, U32.add(a, a))

def lit.twice(k: Nat, +a: U32, +h: {Twice.fits(k, a) == True{} : Bool}) -> {U32.to_nat(Twice(k, a)) == Nat.twice(k, U32.to_nat(a)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +c = Bool.not(H.carry(a, a))
      +t = Twice.fits(p, U32.add(a, a))
      +x = U32.to_nat(a)
      %Equal.sym(Nat, Nat.double(x), U32.to_nat(U32.add(a, a)), Equal.trans(Nat, Nat.double(x), Nat.add(x, x), U32.to_nat(U32.add(a, a)), double.add(x),
        lit.add(a, a, K.not.t(H.carry(a, a), K.and.l(c, t, h))))) : {U32.to_nat(Twice(p, U32.add(a, a))) == Nat.twice(p, _) : Nat}
      lit.twice(p, U32.add(a, a), K.and.r(c, t, h))
