# Facts about Wasm: the limits of Native
# ======================================
#
# Nt.Nat.fits and Nt.Nat.fits8 are fits of num.bend in 32 bits.

import Base
import ../../Compiler/Native/impl.bend as Nt
import ./kit.bend as K
import ./num.bend as N
import ./numop.bend as Q
import ./double.bend as Dou
import ./split.bend as By

def fits.eq(+n: Nat) -> {Nt.Nat.fits(n) == N.fits(32n, n) : Bool}:
  %Equal.sym(U32, U32.from_nat(n), U32{N.from(32n, n)}, N.u32.from(n)) : {Nat.is_eq(U32.to_nat(_), n) == N.fits(32n, n) : Bool}
  {==}

def fits(+n: Nat, h: K.Yes(Nt.Nat.fits(n))) -> K.Yes(N.fits(32n, n)):
  %fits.eq(n) : K.Yes(_)
  h

def fits.back(+n: Nat, h: K.Yes(N.fits(32n, n))) -> K.Yes(Nt.Nat.fits(n)):
  %Equal.sym(Bool, Nt.Nat.fits(n), N.fits(32n, n), fits.eq(n)) : K.Yes(_)
  h

# the number of any U32 fits
def fits.u32(+u: U32) -> K.Yes(Nt.Nat.fits(U32.to_nat(u))):
  fits.back(U32.to_nat(u), Dou.fits.u32(u))

# a smaller number fits too
def fits.le(+a: Nat, +b: Nat, e: K.Yes(Nat.is_le(a, b)), h: K.Yes(Nt.Nat.fits(b))) -> K.Yes(Nt.Nat.fits(a)):
  fits.back(a, N.fits.le(32n, a, b, e, fits(b, h)))

# 8 times n
def fits8(+n: Nat, h: K.Yes(Nt.Nat.fits8(n))) -> Q.Yes.fits(n):
  fits(Q.times2(3n, n), h)

def fits8.back(+n: Nat, h: Q.Yes.fits(n)) -> K.Yes(Nt.Nat.fits8(n)):
  fits.back(Q.times2(3n, n), h)
