# Compiler: what the module computes for a Count
# ==============================================
#
# A U32 u is (2192, u) and a Nat below 2^32 is (2064, n) (Emit's Kind). Emit's
# Count.put turns the one into the other with popcnt, ctz and clz.

import Base
import ../num/int.bend as In
import ../../Compiler/Native/impl.bend as Nt
import ./kit.bend as K
import ./half.bend as H
import ./limits.bend as L
import ./bits.bend as B
import ./logic.bend as Lo
import ./num.bend as Num
import ./word.bend as Wor
import ./u32.bend as U322
import ./numop.bend as Num2

# a count is at most 32
def fits(c: Nt.Count, +u: U32) -> K.Yes(Nt.Nat.fits(Nt.Count.get(c, u))):
  match c:
    case Nt.Count.ones{}:
      L.fits.back(U32.popcount(u), B.small(32n, U32.popcount(u), (%Equal.sym(Nat, U32.popcount(u), B.Ones(32n, H.bits(u)), B.popcount.is_ones(u)) : K.Yes(Nat.is_le(_, 32n)); B.ones.le(32n, H.bits(u)))))
    case Nt.Count.zeros{}:
      L.fits.back(U32.ctz(u), B.small(32n, U32.ctz(u), (%Equal.sym(Nat, U32.ctz(u), B.Tz(32n, H.bits(u)), B.ctz.is_tz(u)) : K.Yes(Nat.is_le(_, 32n)); B.tz.le(32n, H.bits(u)))))
    case Nt.Count.log{}:
      L.fits.back(U32.log2(u), B.small(32n, U32.log2(u), K.le.trans(U32.log2(u), 31n, 32n, B.log2.le(u), {==})))

# w with the kind Nat
def Nat.of(+w: Word(64n), +n: U32) -> Data:
  K.P2({U32.or(H.hi(w), 2064) == 2064 : U32}, {U32.or(H.lo(w), 0) == n : U32})

def nat.of(+n: U32) -> Nat.of(H.W64(0, n), n):
  (Equal.cong(U32, U32, h => U32.or(h, 2064), H.hi(H.W64(0, n)), 0, H.hi.of(0, n)),
    (%H.lo.of(0, n) : {U32.or(H.lo(H.W64(0, n)), 0) == _ : U32}; H.u32.or.zero(H.lo(H.W64(0, n)))))

# the same with 63 - n
def Log.of(+w: Word(64n), +n: U32) -> Data:
  K.P2({U32.xor(H.hi(w), 2064) == 2064 : U32}, {U32.xor(H.lo(w), 63) == n : U32})
