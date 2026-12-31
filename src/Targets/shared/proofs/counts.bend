# Targets: what the module computes for a Count
# =============================================
#
# A U32 u is (2192, u) and a Nat below 2^32 is (2064, n) (Emit's Kind). Emit's
# Count.put turns the one into the other with popcnt, ctz and clz.

import Base
import ../../../Shared/num/int.bend as In
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Native/proofs/limits.bend as L
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/half.bend as H
import ../../../Shared/proofs/bits.bend as B
import ../../../Shared/proofs/word.bend as W
import ../../../Shared/proofs/nums.bend as Nu

# a count is at most 32
def fits(c: Nt.Count, +u: U32) -> {Nt.Nat.fits(Nt.Count.get(c, u)) == True{} : Bool}:
  L.count.fits(c, u)

# w with the kind Nat
def Nat.of(+w: Word(Nu.n64()), +n: U32) -> Data:
  K.P2({U32.or(H.hi(w), 2064) == 2064 : U32}, {U32.or(H.lo(w), 0) == n : U32})

def nat.of(+n: U32) -> Nat.of(H.W64(0, n), n):
  (Equal.cong(U32, U32, h => U32.or(h, 2064), H.hi(H.W64(0, n)), 0, H.hi.of(0, n)),
    Equal.trans(U32, U32.or(H.lo(H.W64(0, n)), 0), H.lo(H.W64(0, n)), n, H.u32.or.zero(H.lo(H.W64(0, n))), H.lo.of(0, n)))

def ones(+u: U32) -> Nat.of(In.Int.popcnt(Nu.n64(), H.W64(0, U32.xor(u, 0))), U32.from_nat(U32.popcount(u))):
  +n = U32.from_nat(U32.popcount(u))
  %Equal.sym(U32, U32.xor(u, 0), u, W.xor.zero(u)) : Nat.of(In.Int.popcnt(Nu.n64(), H.W64(0, _)), n)
  %Equal.sym(Word(Nu.n64()), In.Int.popcnt(Nu.n64(), H.W64(0, u)), H.W64(0, n), B.popcount(u)) : Nat.of(_, n)
  nat.of(n)

def zeros(+u: U32) -> Nat.of(In.Int.ctz(Nu.n64(), H.W64(1, U32.xor(u, 0))), U32.from_nat(U32.ctz(u))):
  +n = U32.from_nat(U32.ctz(u))
  %Equal.sym(U32, U32.xor(u, 0), u, W.xor.zero(u)) : Nat.of(In.Int.ctz(Nu.n64(), H.W64(1, _)), n)
  %Equal.sym(Word(Nu.n64()), In.Int.ctz(Nu.n64(), H.W64(1, u)), H.W64(0, n), B.ctz(u)) : Nat.of(_, n)
  nat.of(n)

# the same with 63 - n
def Log.of(+w: Word(Nu.n64()), +n: U32) -> Data:
  K.P2({U32.xor(H.hi(w), 2064) == 2064 : U32}, {U32.xor(H.lo(w), 63) == n : U32})

def log(+u: U32) -> Log.of(In.Int.clz(Nu.n64(), H.W64(0, U32.or(U32.xor(u, 0), 1))), U32.from_nat(U32.log2(u))):
  +n = U32.from_nat(U32.log2(u))
  +m = U32.xor(63, n)
  %Equal.sym(U32, U32.xor(u, 0), u, W.xor.zero(u)) : Log.of(In.Int.clz(Nu.n64(), H.W64(0, U32.or(_, 1))), n)
  %Equal.sym(Word(Nu.n64()), In.Int.clz(Nu.n64(), H.W64(0, U32.or(u, 1))), H.W64(0, m), B.log2(u)) : Log.of(_, n)
  (Equal.cong(U32, U32, h => U32.xor(h, 2064), H.hi(H.W64(0, m)), 0, H.hi.of(0, m)),
    Equal.trans(U32, U32.xor(H.lo(H.W64(0, m)), 63), U32.xor(m, 63), n, Equal.cong(U32, U32, l => U32.xor(l, 63), H.lo(H.W64(0, m)), m, H.lo.of(0, m)), W.xor.back(63, n)))
