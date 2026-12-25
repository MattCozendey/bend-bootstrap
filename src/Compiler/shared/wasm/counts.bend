# Compiler: what the module computes for a Count
# ==============================================
#
# A U32 u is (1104, u) and a Nat below 2^32 is (1040, n) (Emit's Kind). Emit's
# Count.put turns the one into the other with popcnt, ctz and clz.

import Base
import ../../../Wasm/shared/shared/num/int.bend as In
import ../../Native/impl.bend as Nt
import ./kit.bend as K
import ./half.bend as H
import ./limits.bend as L
import ./bits.bend as B

def w.xor.zero(n: Nat, a: Word(n)) -> {Word.xor(n, a, Word.zero(n)) == a : Word(n)}:
  match n a:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +r}:
      Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.xor(p, r, Word.zero(p)), r, w.xor.zero(p, r))
    case 1n++p WCon{True{}, +r}:
      Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w}, Word.xor(p, r, Word.zero(p)), r, w.xor.zero(p, r))

def xor.zero(a: U32) -> {U32.xor(a, 0) == a : U32}:
  match a:
    case U32{+x}:
      Equal.cong(Word(32n), U32, w => U32{w}, Word.xor(32n, x, Word.zero(32n)), x, w.xor.zero(32n, x))

def w.xor.back(n: Nat, a: Word(n), b: Word(n)) -> {Word.xor(n, Word.xor(n, a, b), a) == b : Word(n)}:
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n++p WCon{False{}, +r} WCon{False{}, +s}:
      Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.xor(p, Word.xor(p, r, s), r), s, w.xor.back(p, r, s))
    case 1n++p WCon{False{}, +r} WCon{True{}, +s}:
      Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w}, Word.xor(p, Word.xor(p, r, s), r), s, w.xor.back(p, r, s))
    case 1n++p WCon{True{}, +r} WCon{False{}, +s}:
      Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.xor(p, Word.xor(p, r, s), r), s, w.xor.back(p, r, s))
    case 1n++p WCon{True{}, +r} WCon{True{}, +s}:
      Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w}, Word.xor(p, Word.xor(p, r, s), r), s, w.xor.back(p, r, s))

def xor.back(a: U32, b: U32) -> {U32.xor(U32.xor(a, b), a) == b : U32}:
  match a b:
    case U32{+x} U32{+y}:
      Equal.cong(Word(32n), U32, w => U32{w}, Word.xor(32n, Word.xor(32n, x, y), x), y, w.xor.back(32n, x, y))

# a count is at most 32
def fits(c: Nt.Count, +u: U32) -> {Nt.Nat.fits(Nt.Count.get(c, u)) == True{} : Bool}:
  match c:
    case Nt.Count.ones{}:
      L.fits.back(U32.popcount(u), B.small(32n, U32.popcount(u), B.popcount.le(u)))
    case Nt.Count.zeros{}:
      L.fits.back(U32.ctz(u), B.small(32n, U32.ctz(u), B.ctz.le(u)))
    case Nt.Count.log{}:
      L.fits.back(U32.log2(u), B.small(32n, U32.log2(u), K.le.trans(U32.log2(u), 31n, 32n, B.log2.le(u), {==})))

# w with the kind Nat
def Nat.of(+w: Word(64n), +n: U32) -> Data:
  K.P2({U32.or(H.hi(w), 1040) == 1040 : U32}, {U32.or(H.lo(w), 0) == n : U32})

def nat.of(+n: U32) -> Nat.of(H.W64(0, n), n):
  (Equal.cong(U32, U32, h => U32.or(h, 1040), H.hi(H.W64(0, n)), 0, H.hi.of(0, n)),
    Equal.trans(U32, U32.or(H.lo(H.W64(0, n)), 0), H.lo(H.W64(0, n)), n, H.u32.or.zero(H.lo(H.W64(0, n))), H.lo.of(0, n)))

def ones(+u: U32) -> Nat.of(In.Int.popcnt(64n, H.W64(0, U32.xor(u, 0))), U32.from_nat(U32.popcount(u))):
  +n = U32.from_nat(U32.popcount(u))
  %Equal.sym(U32, U32.xor(u, 0), u, xor.zero(u)) : Nat.of(In.Int.popcnt(64n, H.W64(0, _)), n)
  %Equal.sym(Word(64n), In.Int.popcnt(64n, H.W64(0, u)), H.W64(0, n), B.popcount(u)) : Nat.of(_, n)
  nat.of(n)

def zeros(+u: U32) -> Nat.of(In.Int.ctz(64n, H.W64(1, U32.xor(u, 0))), U32.from_nat(U32.ctz(u))):
  +n = U32.from_nat(U32.ctz(u))
  %Equal.sym(U32, U32.xor(u, 0), u, xor.zero(u)) : Nat.of(In.Int.ctz(64n, H.W64(1, _)), n)
  %Equal.sym(Word(64n), In.Int.ctz(64n, H.W64(1, u)), H.W64(0, n), B.ctz(u)) : Nat.of(_, n)
  nat.of(n)

# the same with 63 - n
def Log.of(+w: Word(64n), +n: U32) -> Data:
  K.P2({U32.xor(H.hi(w), 1040) == 1040 : U32}, {U32.xor(H.lo(w), 63) == n : U32})

def log(+u: U32) -> Log.of(In.Int.clz(64n, H.W64(0, U32.or(U32.xor(u, 0), 1))), U32.from_nat(U32.log2(u))):
  +n = U32.from_nat(U32.log2(u))
  +m = U32.xor(63, n)
  %Equal.sym(U32, U32.xor(u, 0), u, xor.zero(u)) : Log.of(In.Int.clz(64n, H.W64(0, U32.or(_, 1))), n)
  %Equal.sym(Word(64n), In.Int.clz(64n, H.W64(0, U32.or(u, 1))), H.W64(0, m), B.log2(u)) : Log.of(_, n)
  (Equal.cong(U32, U32, h => U32.xor(h, 1040), H.hi(H.W64(0, m)), 0, H.hi.of(0, m)),
    Equal.trans(U32, U32.xor(H.lo(H.W64(0, m)), 63), U32.xor(m, 63), n, Equal.cong(U32, U32, l => U32.xor(l, 63), H.lo(H.W64(0, m)), m, H.lo.of(0, m)), xor.back(63, n)))
