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

def fits(+n: Nat, h: {Nt.Nat.fits(n) == True{} : Bool}) -> {N.fits(32n, n) == True{} : Bool}:
  %fits.eq(n) : {_ == True{} : Bool}
  h

def fits.back(+n: Nat, h: {N.fits(32n, n) == True{} : Bool}) -> {Nt.Nat.fits(n) == True{} : Bool}:
  %Equal.sym(Bool, Nt.Nat.fits(n), N.fits(32n, n), fits.eq(n)) : {_ == True{} : Bool}
  h

# the number of any U32 fits
def fits.u32(+u: U32) -> {Nt.Nat.fits(U32.to_nat(u)) == True{} : Bool}:
  fits.back(U32.to_nat(u), Dou.fits.u32(u))

# a smaller number fits too
def fits.le(+a: Nat, +b: Nat, e: {Nat.is_le(a, b) == True{} : Bool}, h: {Nt.Nat.fits(b) == True{} : Bool}) -> {Nt.Nat.fits(a) == True{} : Bool}:
  fits.back(a, N.fits.le(32n, a, b, e, fits(b, h)))

# 8 times n
def fits8(+n: Nat, h: {Nt.Nat.fits8(n) == True{} : Bool}) -> {N.fits(32n, Q.times2(3n, n)) == True{} : Bool}:
  fits(Q.times2(3n, n), h)

def fits8.back(+n: Nat, h: {N.fits(32n, Q.times2(3n, n)) == True{} : Bool}) -> {Nt.Nat.fits8(n) == True{} : Bool}:
  fits.back(Q.times2(3n, n), h)

# a number that fits is the largest one when the next one does not
def top(+n: Nat, h: {Nt.Nat.fits(n) == True{} : Bool}) -> {Nt.Nat.is_top(n) == Bool.not(Nt.Nat.fits(1n+n)) : Bool}:
  By.bool(Nt.Nat.fits(n), a => @h2: {a == True{} : Bool} -> {Bool.and(a, Bool.not(Nt.Nat.fits(1n+n))) == Bool.not(Nt.Nat.fits(1n+n)) : Bool}, h2 => {==}, h2 => K.ff({Bool.and(False{}, Bool.not(Nt.Nat.fits(1n+n))) == Bool.not(Nt.Nat.fits(1n+n)) : Bool}, h2))(h)
