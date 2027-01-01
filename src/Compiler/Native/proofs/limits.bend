# Facts about Native: the limits of Native
# ========================================
#
# Nt.Nat.fits and Nt.Nat.fits8 are fits of num.bend in 32 bits.

import Base
import ../impl.bend as Nt
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/double.bend as Dou
import ../../../Shared/proofs/bits.bend as B
import ../../../Shared/proofs/nums.bend as Nu

def fits.eq(+n: Nat) -> {Nt.Nat.fits(n) == N.fits(Nu.n32(), n) : Bool}:
  %Equal.sym(U32, U32.from_nat(n), U32{N.from(Nu.n32(), n)}, N.u32.from(n)) : {Nat.is_eq(U32.to_nat(_), n) == N.fits(Nu.n32(), n) : Bool}
  {==}

def fits(+n: Nat, h: {Nt.Nat.fits(n) == True{} : Bool}) -> {N.fits(Nu.n32(), n) == True{} : Bool}:
  %fits.eq(n) : {_ == True{} : Bool}
  h

def fits.back(+n: Nat, h: {N.fits(Nu.n32(), n) == True{} : Bool}) -> {Nt.Nat.fits(n) == True{} : Bool}:
  %Equal.sym(Bool, Nt.Nat.fits(n), N.fits(Nu.n32(), n), fits.eq(n)) : {_ == True{} : Bool}
  h

# the number of any U32 fits
def fits.u32(+u: U32) -> {Nt.Nat.fits(U32.to_nat(u)) == True{} : Bool}:
  fits.back(U32.to_nat(u), Dou.fits.u32(u))

# a smaller number fits too
def fits.le(+a: Nat, +b: Nat, e: {Nat.is_le(a, b) == True{} : Bool}, h: {Nt.Nat.fits(b) == True{} : Bool}) -> {Nt.Nat.fits(a) == True{} : Bool}:
  fits.back(a, N.fits.le(Nu.n32(), a, b, e, fits(b, h)))

# 8 times n
def fits8(+n: Nat, h: {Nt.Nat.fits8(n) == True{} : Bool}) -> {N.fits(Nu.n32(), Q.times2(3n, n)) == True{} : Bool}:
  fits(Q.times2(3n, n), h)

def fits8.back(+n: Nat, h: {N.fits(Nu.n32(), Q.times2(3n, n)) == True{} : Bool}) -> {Nt.Nat.fits8(n) == True{} : Bool}:
  fits.back(Q.times2(3n, n), h)

def top.if(a: Bool, -b: Bool, h: {a == True{} : Bool}) -> {Bool.and(a, Bool.not(b)) == Bool.not(b) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      K.ff({Bool.and(False{}, Bool.not(b)) == Bool.not(b) : Bool}, h)

# a number that fits is the largest one when the next one does not
def top(+n: Nat, h: {Nt.Nat.fits(n) == True{} : Bool}) -> {Nt.Nat.is_top(n) == Bool.not(Nt.Nat.fits(1n+n)) : Bool}:
  top.if(Nt.Nat.fits(n), Nt.Nat.fits(1n+n), h)

# a count is at most 32
def count.fits(c: Nt.Count, +u: U32) -> {Nt.Nat.fits(Nt.Count.get(c, u)) == True{} : Bool}:
  match c:
    case Nt.Count.ones{}:
      fits.back(U32.popcount(u), B.small(Nu.n32(), U32.popcount(u), B.popcount.le(u)))
    case Nt.Count.zeros{}:
      fits.back(U32.ctz(u), B.small(Nu.n32(), U32.ctz(u), B.ctz.le(u)))
    case Nt.Count.log{}:
      fits.back(U32.log2(u), B.small(Nu.n32(), U32.log2(u), K.le.trans(U32.log2(u), Nu.n31(), Nu.n32(), B.log2.le(u), {==})))
