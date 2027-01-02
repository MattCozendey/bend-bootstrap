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
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/nat.bend as Znat
import ../../../Shared/proofs/u32.bend as U3
import ../../../Shared/proofs/double.bend as Dou
import ../../../Solver/Core/proofs/terms.bend as Te

def lit.le(+a: U32, +b: U32, h: K.Yes(U32.is_le(a, b))) -> Sp.Le(U32.to_nat(a), U32.to_nat(b)):
  %Znat.cmp.to(a, b) : K.Yes(Cmp.is_le(_))
  h

# the lemmas of Shared with the type folded as Sp.Le: `bend -o` writes out a great number in a type that is not
def le.trans(+a: Nat, +b: Nat, +c: Nat, h: Sp.Le(a, b), g: Sp.Le(b, c)) -> Sp.Le(a, c):
  K.le.trans(a, b, c, h, g)

def lit.lt(+a: U32, +b: U32, h: K.Yes(U32.is_lt(a, b))) -> Sp.Lt(U32.to_nat(a), U32.to_nat(b)):
  %Znat.cmp.to(a, b) : K.Yes(Cmp.is_lt(_))
  h

def lit.add(+a: U32, +b: U32, +h: K.No(H.carry(a, b))) -> {Te.add.of2(a, b) == U32.to_nat(U32.add(a, b)) : Nat}:
  -t2 = U32.to_nat(U32.add(a, b))
  +x = U32.to_nat(a)
  +y = U32.to_nat(b)
  -t1 = Bool.not(N.fits(32n, Nat.add(x, y)))
  +fits = By.bool(N.fits(32n, Nat.add(x, y)), b2 => @h2: {False{} == Bool.not(b2) : Bool} -> K.Yes(b2), h2 => {==}, h2 => h2)((%h : {_ == t1 : Bool}; %U3.back(a) : {H.carry(_, b) == t1 : Bool}; %U3.back(b) : {H.carry(U32.from_nat(x), _) == t1 : Bool}; S.carry(x, y, Dou.fits.u32(a), Dou.fits.u32(b)) : {False{} == t1 : Bool}))
  %U3.to.from(Nat.add(x, y), fits) : {_ == t2 : Nat}
  %S.add(x, y) : {U32.to_nat(_) == t2 : Nat}
  %Equal.sym(U32, U32.from_nat(x), a, U3.back(a)) : {U32.to_nat(U32.add(_, U32.from_nat(y))) == t2 : Nat}
  %Equal.sym(U32, U32.from_nat(y), b, U3.back(b)) : {U32.to_nat(U32.add(a, _)) == t2 : Nat}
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

def lit.mul(n: Nat, +a: U32, +h: K.Yes(Times.fits(n, a))) -> {Nat.mul(n, U32.to_nat(a)) == U32.to_nat(Times(n, a)) : Nat}:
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

def pages.twice(+n: Nat) -> {Q.times2(13n, n) == Nat.mul(n, Nt.Page.words()) : Nat}:
  %{{==} : {Q.times2(13n, 1n) == Nt.Page.words() : Nat}} : {Q.times2(13n, n) == Nat.mul(n, _) : Nat}
  %Equal.sym(Nat, Nat.mul(n, Q.times2(13n, 1n)), Q.times2(13n, Nat.mul(n, 1n)), Dou.mul.times2.r(13n, n, 1n)) : {Q.times2(13n, n) == _ : Nat}
  %Equal.sym(Nat, Nat.mul(n, 1n), n, L.mul.one(n)) : {Q.times2(13n, n) == Q.times2(13n, _) : Nat}
  {==}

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

def lit.twice(k: Nat, +a: U32, +h: K.Yes(Twice.fits(k, a))) -> {U32.to_nat(Twice(k, a)) == Q.times2(k, U32.to_nat(a)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +c = Bool.not(H.carry(a, a))
      +t = Twice.fits(p, U32.add(a, a))
      +x = U32.to_nat(a)
      %Equal.sym(Nat, Nat.double(x), U32.to_nat(U32.add(a, a)), (%lit.add(a, a, K.not.t(H.carry(a, a), K.and.l(c, t, h))) : {Nat.double(x) == _ : Nat}; Q.twice(x))) : {U32.to_nat(Twice(p, U32.add(a, a))) == Q.times2(p, _) : Nat}
      lit.twice(p, U32.add(a, a), K.and.r(c, t, h))

# n doubled k times
def Nat.twice(k: Nat, n: Nat) -> Nat:
  match k:
    case 0n:
      n
    case 1n+p:
      Nat.twice(p, Nat.double(n))
