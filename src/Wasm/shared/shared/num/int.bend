import Base
import ../../../../Shared/shared.bend as Sd

# Integers
# ========
#
# The integer operators of WebAssembly (spec 4.3.2), on iN as Word(n), its
# lowest bit first. Where an operator is Base's (iadd is Word.add, isub
# Word.sub, imul Word.mul, inot Word.not, iand Word.and, ior Word.or, ixor
# Word.xor) or Shared's (ieqz_N is Word.is_zero, wrap_M,N Word.low,
# extend_s_M,N and extend_u_M,N Word.extend), this module has no def of its
# own. A signed value (spec 4.3.2, signed_N) is read from the bits: its sign
# is the top bit (Word.msb). A predicate gives a Bool, which the executor
# turns into 1 or 0 (spec 4.3.2, bool). An operator that is not defined on
# some inputs gives None on them: the instruction traps.

# Bits
# ----

def Int.mod_width.step(+n: Nat, +v: Nat) -> Nat:
  Bool.pick(Nat, Nat.is_ge(v, n), Nat.sub(v, n), v)

def Int.mod_width.go(+n: Nat, m: Nat, w: Word(m)) -> Nat:
  match m w:
    case 0n WNil{}:
      0n
    case 1n+p WCon{False{}, t}:
      Int.mod_width.step(n, Nat.double(Int.mod_width.go(n, p, t)))
    case 1n+p WCon{True{}, t}:
      Int.mod_width.step(n, 1n+Nat.double(Int.mod_width.go(n, p, t)))

# the value of w mod n, the count of a shift or rotation (spec 4.3.2, ishl):
# Word.to_nat(n, w), reduced mod n after each bit so the number stays below 2n
def Int.mod_width(+n: Nat, w: Word(n)) -> Nat:
  Int.mod_width.go(n, n, w)

# Tests and comparisons
# ---------------------

# ieq_N (spec 4.3.2)
def Int.is_eq(n: Nat, a: Word(n), b: Word(n)) -> Bool:
  Cmp.is_eq(Word.cmp(n, a, b))

# ine_N (spec 4.3.2)
def Int.is_ne(n: Nat, a: Word(n), b: Word(n)) -> Bool:
  Bool.not(Cmp.is_eq(Word.cmp(n, a, b)))

# iltu_N (spec 4.3.2)
def Int.is_lt_u(n: Nat, a: Word(n), b: Word(n)) -> Bool:
  Cmp.is_lt(Word.cmp(n, a, b))

# igtu_N (spec 4.3.2)
def Int.is_gt_u(n: Nat, a: Word(n), b: Word(n)) -> Bool:
  Cmp.is_gt(Word.cmp(n, a, b))

# ileu_N (spec 4.3.2)
def Int.is_le_u(n: Nat, a: Word(n), b: Word(n)) -> Bool:
  Cmp.is_le(Word.cmp(n, a, b))

# igeu_N (spec 4.3.2)
def Int.is_ge_u(n: Nat, a: Word(n), b: Word(n)) -> Bool:
  Cmp.is_ge(Word.cmp(n, a, b))

# signed_N(a) against signed_N(b): signed_N(i) + 2^(N-1) is i with its top
# bit flipped, and adding the same number to both keeps their order
def Int.cmp_s(+n: Nat, a: Word(n), b: Word(n)) -> Cmp:
  Word.cmp(n, Word.xor(n, a, Sd.Word.top(n)), Word.xor(n, b, Sd.Word.top(n)))

# ilts_N (spec 4.3.2)
def Int.is_lt_s(+n: Nat, a: Word(n), b: Word(n)) -> Bool:
  Cmp.is_lt(Int.cmp_s(n, a, b))

# igts_N (spec 4.3.2)
def Int.is_gt_s(+n: Nat, a: Word(n), b: Word(n)) -> Bool:
  Cmp.is_gt(Int.cmp_s(n, a, b))

# iles_N (spec 4.3.2)
def Int.is_le_s(+n: Nat, a: Word(n), b: Word(n)) -> Bool:
  Cmp.is_le(Int.cmp_s(n, a, b))

# iges_N (spec 4.3.2)
def Int.is_ge_s(+n: Nat, a: Word(n), b: Word(n)) -> Bool:
  Cmp.is_ge(Int.cmp_s(n, a, b))

# Arithmetic
# ----------

# ineg_N(i) (spec 4.3.2): (2^N - i) mod 2^N
def Int.neg(+n: Nat, w: Word(n)) -> Word(n):
  Word.sub(n, Word.zero(n), w)

# iabs_N(i) (spec 4.3.2): i when signed_N(i) >= 0, else -signed_N(i) mod
# 2^N, which is 2^N - i
def Int.abs(+n: Nat, +w: Word(n)) -> Word(n):
  Bool.pick(Word(n), Sd.Word.msb(n, w), Int.neg(n, w), w)

# iandnot_N (spec 4.3.2): iand_N(a, inot_N(b))
def Int.andnot(+n: Nat, a: Word(n), b: Word(n)) -> Word(n):
  Word.and(n, a, Word.not(n, b))

# ibitselect_N(a, b, c) (spec 4.3.2): ior_N(iand_N(a, c), iand_N(b, inot_N(c)))
def Int.bitselect(+n: Nat, a: Word(n), b: Word(n), +c: Word(n)) -> Word(n):
  Word.or(n, Word.and(n, a, c), Word.and(n, b, Word.not(n, c)))

# iminu_N (spec 4.3.2)
def Int.min_u(+n: Nat, +a: Word(n), +b: Word(n)) -> Word(n):
  Bool.pick(Word(n), Int.is_lt_u(n, a, b), a, b)

# imins_N (spec 4.3.2)
def Int.min_s(+n: Nat, +a: Word(n), +b: Word(n)) -> Word(n):
  Bool.pick(Word(n), Int.is_lt_s(n, a, b), a, b)

# imaxu_N (spec 4.3.2)
def Int.max_u(+n: Nat, +a: Word(n), +b: Word(n)) -> Word(n):
  Bool.pick(Word(n), Int.is_gt_u(n, a, b), a, b)

# imaxs_N (spec 4.3.2)
def Int.max_s(+n: Nat, +a: Word(n), +b: Word(n)) -> Word(n):
  Bool.pick(Word(n), Int.is_gt_s(n, a, b), a, b)

# Division
# --------

def Int.div_u.if(+n: Nat, z: Bool, a: Word(n), b: Word(n)) -> Maybe<&2, Word(n)>:
  match z:
    case True{}:
      None{}
    case False{}:
      Some{Pair.fst(Word(n), Word(n), Sd.Word.divmod(n, n, a, b))}

# idivu_N(a, b) (spec 4.3.2): truncz(a / b); none when b = 0
def Int.div_u(+n: Nat, a: Word(n), +b: Word(n)) -> Maybe<&2, Word(n)>:
  Int.div_u.if(n, Sd.Word.is_zero(n, b), a, b)

def Int.rem_u.if(+n: Nat, z: Bool, a: Word(n), b: Word(n)) -> Maybe<&2, Word(n)>:
  match z:
    case True{}:
      None{}
    case False{}:
      Some{Pair.snd(Word(n), Word(n), Sd.Word.divmod(n, n, a, b))}

# iremu_N(a, b) (spec 4.3.2): a - b * truncz(a / b); none when b = 0
def Int.rem_u(+n: Nat, a: Word(n), +b: Word(n)) -> Maybe<&2, Word(n)>:
  Int.rem_u.if(n, Sd.Word.is_zero(n, b), a, b)

# the quotient q of |j1| / |j2|, signed: -q when the signs differ; else q,
# which does not fit when it is 2^(N-1), as (-2^(N-1)) / (-1) is
def Int.div_s.of(+n: Nat, differ: Bool, +q: Word(n)) -> Maybe<&2, Word(n)>:
  match differ:
    case True{}:
      Some{Int.neg(n, q)}
    case False{}:
      Bool.pick(Maybe<&2, Word(n)>, Sd.Word.msb(n, q), None{}, Some{q})

def Int.div_s.if(+n: Nat, z: Bool, differ: Bool, a: Word(n), b: Word(n)) ->
  Maybe<&2, Word(n)>:
  match z:
    case True{}:
      None{}
    case False{}:
      Int.div_s.of(n, differ, Pair.fst(Word(n), Word(n), Sd.Word.divmod(n, n, a, b)))

# idivs_N(a, b) (spec 4.3.2): truncz(j1 / j2) of j1 = signed_N(a) and
# j2 = signed_N(b), from |j1| / |j2| (iabs_N, read unsigned); none when
# j2 = 0 or the quotient is 2^(N-1)
def Int.div_s(+n: Nat, +a: Word(n), +b: Word(n)) -> Maybe<&2, Word(n)>:
  Int.div_s.if(n, Sd.Word.is_zero(n, b), Bool.xor(Sd.Word.msb(n, a), Sd.Word.msb(n, b)),
    Int.abs(n, a), Int.abs(n, b))

def Int.rem_s.if(+n: Nat, z: Bool, neg: Bool, a: Word(n), b: Word(n)) ->
  Maybe<&2, Word(n)>:
  match z:
    case True{}:
      None{}
    case False{}:
      +r = Pair.snd(Word(n), Word(n), Sd.Word.divmod(n, n, a, b))
      Some{Bool.pick(Word(n), neg, Int.neg(n, r), r)}

# irems_N(a, b) (spec 4.3.2): j1 - j2 * truncz(j1 / j2) of j1 = signed_N(a)
# and j2 = signed_N(b): |j1| mod |j2|, with the sign of j1; none when b = 0
def Int.rem_s(+n: Nat, +a: Word(n), +b: Word(n)) -> Maybe<&2, Word(n)>:
  Int.rem_s.if(n, Sd.Word.is_zero(n, b), Sd.Word.msb(n, a), Int.abs(n, a), Int.abs(n, b))

# Shifts and rotations
# --------------------

# ishl_N(a, b) (spec 4.3.2): a shifted left by k = b mod N bits
def Int.shl(+n: Nat, a: Word(n), b: Word(n)) -> Word(n):
  Sd.Word.shl_by(n, Int.mod_width(n, b), a)

# ishru_N(a, b) (spec 4.3.2): a shifted right by k = b mod N bits, with 0 bits
def Int.shr_u(+n: Nat, a: Word(n), b: Word(n)) -> Word(n):
  Sd.Word.shr_by(n, Int.mod_width(n, b), a)

def Int.shr_s.of(n: Nat, s: Bool, w: Word(n)) -> Word(n):
  match n w:
    case 0n WNil{}:
      WNil{}
    case 1n+p WCon{b, t}:
      Sd.Word.push(p, s, t)

def Int.shr_s.go(+n: Nat, k: Nat, +w: Word(n)) -> Word(n):
  match k:
    case 0n:
      w
    case 1n+p:
      Int.shr_s.go(n, p, Int.shr_s.of(n, Sd.Word.msb(n, w), w))

# ishrs_N(a, b) (spec 4.3.2): a shifted right by k = b mod N bits, with copies
# of its top bit
def Int.shr_s(+n: Nat, a: Word(n), b: Word(n)) -> Word(n):
  Int.shr_s.go(n, Int.mod_width(n, b), a)

# irotl_N(a, b) (spec 4.3.2): of the bits d1^k d2^(N-k) of a, top first, with
# k = b mod N, the bits d2^(N-k) d1^k
def Int.rotl(+n: Nat, +a: Word(n), b: Word(n)) -> Word(n):
  +k = Int.mod_width(n, b)
  Word.or(n, Sd.Word.shl_by(n, k, a), Sd.Word.shr_by(n, Nat.sub(n, k), a))

# irotr_N(a, b) (spec 4.3.2): of the bits d1^(N-k) d2^k of a, top first, with
# k = b mod N, the bits d2^k d1^(N-k)
def Int.rotr(+n: Nat, +a: Word(n), b: Word(n)) -> Word(n):
  +k = Int.mod_width(n, b)
  Word.or(n, Sd.Word.shr_by(n, k, a), Sd.Word.shl_by(n, Nat.sub(n, k), a))

# Bit counts
# ----------

# irev_N (spec 4.3.2): the bits of w in reverse order
def Int.rev(+n: Nat, w: Word(n)) -> Word(n):
  match n w:
    case 0n WNil{}:
      WNil{}
    case 1n+p WCon{b, t}:
      Sd.Word.push(p, b, Int.rev(p, t))

def Int.ctz.if(+p: Nat, b: Bool, c: Word(p)) -> Word(1n+p):
  match b:
    case True{}:
      Word.zero(1n+p)
    case False{}:
      Word.inc(1n+p, Word.shr.pad(p, c))

# ictz_N (spec 4.3.2): the count of the 0 bits below the lowest 1 bit; N when
# w = 0
def Int.ctz(+n: Nat, w: Word(n)) -> Word(n):
  match n w:
    case 0n WNil{}:
      WNil{}
    case 1n+p WCon{b, t}:
      Int.ctz.if(p, b, Int.ctz(p, t))

# iclz_N (spec 4.3.2): the count of the 0 bits above the highest 1 bit; N
# when w = 0. They are the trailing 0 bits of irev_N(w)
def Int.clz(+n: Nat, w: Word(n)) -> Word(n):
  Int.ctz(n, Int.rev(n, w))

def Int.popcnt.if(+p: Nat, b: Bool, c: Word(p)) -> Word(1n+p):
  match b:
    case True{}:
      Word.inc(1n+p, Word.shr.pad(p, c))
    case False{}:
      Word.shr.pad(p, c)

# ipopcnt_N (spec 4.3.2): the count of the 1 bits
def Int.popcnt(+n: Nat, w: Word(n)) -> Word(n):
  match n w:
    case 0n WNil{}:
      WNil{}
    case 1n+p WCon{b, t}:
      Int.popcnt.if(p, b, Int.popcnt(p, t))

# Conversions and saturation
# --------------------------

# iextendM_s_N(w) (spec 4.3.2) of M = m and N = m + k:
# extend_s_M,N(wrap_N,M(w))
def Int.extend_low_s(+m: Nat, +k: Nat, w: Word(Nat.add(m, k))) -> Word(Nat.add(m, k)):
  Sd.Word.extend(m, k, True{}, Sd.Word.low(m, k, w))

def Int.sat.pick(-n: Nat, below: Bool, above: Bool, lo: Word(n), hi: Word(n), w: Word(n)) ->
  Word(n):
  match below:
    case True{}:
      lo
    case False{}:
      Bool.pick(Word(n), above, hi, w)

# sat_s_N(i) (spec 4.3, saturation) of N = n, of i = signed_(n+k)(w):
# -2^(N-1) below it, 2^(N-1) - 1 above it, else i
def Int.sat_s(+n: Nat, +k: Nat, +w: Word(Nat.add(n, k))) -> Word(n):
  Int.sat.pick(n,
    Int.is_lt_s(Nat.add(n, k), w, Sd.Word.extend(n, k, True{}, Sd.Word.top(n))),
    Int.is_gt_s(Nat.add(n, k), w, Sd.Word.extend(n, k, True{}, Word.not(n, Sd.Word.top(n)))),
    Sd.Word.top(n), Word.not(n, Sd.Word.top(n)), Sd.Word.low(n, k, w))

# sat_u_N(i) (spec 4.3, saturation) of N = n, of i = signed_(n+k)(w): 0 below
# it, 2^N - 1 above it, else i. Past the first test i >= 0, where the order of
# the bits is that of the numbers
def Int.sat_u(+n: Nat, +k: Nat, +w: Word(Nat.add(n, k))) -> Word(n):
  Int.sat.pick(n,
    Sd.Word.msb(Nat.add(n, k), w),
    Int.is_gt_u(Nat.add(n, k), w, Sd.Word.pad(n, k, Word.not(n, Word.zero(n)))),
    Word.zero(n), Word.not(n, Word.zero(n)), Sd.Word.low(n, k, w))

# narrow^sx_M,N(w) (spec 4.3.4) of M = n + k and N = n: sat_s_N(signed_M(w))
# when s, else sat_u_N(signed_M(w))
def Int.narrow(+n: Nat, +k: Nat, s: Bool, +w: Word(Nat.add(n, k))) -> Word(n):
  match s:
    case True{}:
      Int.sat_s(n, k, w)
    case False{}:
      Int.sat_u(n, k, w)

# iadd_sat_u_N(a, b) (spec 4.3.2): sat_u_N(a + b); the sum takes N + 2 bits
# as a signed number
def Int.add_sat_u(+n: Nat, a: Word(n), b: Word(n)) -> Word(n):
  Int.sat_u(n, 2n, Word.add(Nat.add(n, 2n), Sd.Word.pad(n, 2n, a), Sd.Word.pad(n, 2n, b)))

# iadd_sat_s_N(a, b) (spec 4.3.2): sat_s_N(signed_N(a) + signed_N(b)), whose
# sum fits N + 1 bits
def Int.add_sat_s(+n: Nat, a: Word(n), b: Word(n)) -> Word(n):
  Int.sat_s(n, 1n, Word.add(Nat.add(n, 1n), Sd.Word.extend(n, 1n, True{}, a), Sd.Word.extend(n, 1n, True{}, b)))

# isub_sat_u_N(a, b) (spec 4.3.2): sat_u_N(a - b), whose difference fits N + 1
# bits
def Int.sub_sat_u(+n: Nat, a: Word(n), b: Word(n)) -> Word(n):
  Int.sat_u(n, 1n, Word.sub(Nat.add(n, 1n), Sd.Word.pad(n, 1n, a), Sd.Word.pad(n, 1n, b)))

# isub_sat_s_N(a, b) (spec 4.3.2): sat_s_N(signed_N(a) - signed_N(b)), whose
# difference fits N + 1 bits
def Int.sub_sat_s(+n: Nat, a: Word(n), b: Word(n)) -> Word(n):
  Int.sat_s(n, 1n, Word.sub(Nat.add(n, 1n), Sd.Word.extend(n, 1n, True{}, a), Sd.Word.extend(n, 1n, True{}, b)))

# iavgr_u_N(a, b) (spec 4.3.2): truncz((a + b + 1) / 2), whose sum fits N + 1
# bits
def Int.avgr_u(+n: Nat, a: Word(n), b: Word(n)) -> Word(n):
  +m = Nat.add(n, 1n)
  Sd.Word.low(n, 1n, Word.shr(m, Word.add(m,
    Word.add(m, Sd.Word.pad(n, 1n, a), Sd.Word.pad(n, 1n, b)), Word.inc(m, Word.zero(m)))))

# iq15mulr_sat_s_N(a, b) (spec 4.3.2): sat_s_N((j1 * j2 + 2^14) >> 15) of
# j1 = signed_N(a) and j2 = signed_N(b), with >> as ishr_s; for N = 16 the
# product and the sum fit 2N bits
def Int.q15mulr_sat_s(+n: Nat, a: Word(n), b: Word(n)) -> Word(n):
  +m = Nat.add(n, n)
  Int.sat_s(n, n, Int.shr_s.go(m, 15n, Word.add(m,
    Word.mul(m, Sd.Word.extend(n, n, True{}, a), Sd.Word.extend(n, n, True{}, b)),
    Sd.Word.shl_by(m, 14n, Word.inc(m, Word.zero(m))))))
