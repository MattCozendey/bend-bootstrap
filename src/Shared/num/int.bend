import Base
import ../ctrl.bend as Ct
import ../shared.bend as Sd

# Integers
# ========
#
# Fixed-width two's-complement integer operators on Word(n), lowest bit first.
# Where an operator is already in Base (Word.{add,sub,mul,not,and,or,xor}) or
# Shared (Word.{is_zero,low,extend}), this module has no def of its own.
# A signed value's sign is its top bit (Word.msb). Partial operators return
# None on undefined inputs (such as division by zero or signed overflow).

# Bits
# ----

def Int.mod_width.step(+n: Nat, +v: Nat) -> Nat:
  Ct.If(~Nat, Nat.is_ge(v, n), u => Nat.sub(v, n), u => v)

def Int.mod_width.go(+n: Nat, m: Nat, w: Word(m)) -> Nat:
  match m w:
    case 0n WNil{}:
      0n
    case 1n+p WCon{False{}, t}:
      Int.mod_width.step(n, Nat.double(Int.mod_width.go(n, p, t)))
    case 1n+p WCon{True{}, t}:
      Int.mod_width.step(n, 1n+Nat.double(Int.mod_width.go(n, p, t)))

# the value of w mod n, the count of a shift or rotation:
# Word.to_nat(n, w), reduced mod n after each bit so the number stays below 2n
def Int.mod_width(+n: Nat, w: Word(n)) -> Nat:
  Int.mod_width.go(n, n, w)

# Tests and comparisons
# ---------------------

def Int.is_eq(n: Nat, a: Word(n), b: Word(n)) -> Bool:
  Cmp.is_eq(Word.cmp(n, a, b))

def Int.is_ne(n: Nat, a: Word(n), b: Word(n)) -> Bool:
  Bool.not(Cmp.is_eq(Word.cmp(n, a, b)))

def Int.is_lt_u(n: Nat, a: Word(n), b: Word(n)) -> Bool:
  Cmp.is_lt(Word.cmp(n, a, b))

def Int.is_gt_u(n: Nat, a: Word(n), b: Word(n)) -> Bool:
  Cmp.is_gt(Word.cmp(n, a, b))

def Int.is_le_u(n: Nat, a: Word(n), b: Word(n)) -> Bool:
  Cmp.is_le(Word.cmp(n, a, b))

def Int.is_ge_u(n: Nat, a: Word(n), b: Word(n)) -> Bool:
  Cmp.is_ge(Word.cmp(n, a, b))

# signed_N(a) against signed_N(b): flipping the top bit maps signed order to unsigned order
def Int.cmp_s(+n: Nat, a: Word(n), b: Word(n)) -> Cmp:
  +t = Sd.Word.top(n)
  Word.cmp(n, Word.xor(n, a, t), Word.xor(n, b, t))

def Int.is_lt_s(+n: Nat, a: Word(n), b: Word(n)) -> Bool:
  Cmp.is_lt(Int.cmp_s(n, a, b))

def Int.is_gt_s(+n: Nat, a: Word(n), b: Word(n)) -> Bool:
  Cmp.is_gt(Int.cmp_s(n, a, b))

def Int.is_le_s(+n: Nat, a: Word(n), b: Word(n)) -> Bool:
  Cmp.is_le(Int.cmp_s(n, a, b))

def Int.is_ge_s(+n: Nat, a: Word(n), b: Word(n)) -> Bool:
  Cmp.is_ge(Int.cmp_s(n, a, b))

# Arithmetic
# ----------

# (2^N - i) mod 2^N
def Int.neg(+n: Nat, w: Word(n)) -> Word(n):
  Word.sub(n, Word.zero(n), w)

# i when signed_N(i) >= 0, else -signed_N(i) mod 2^N
def Int.abs(+n: Nat, +w: Word(n)) -> Word(n):
  Ct.Pick.lazy(Word(n), Sd.Word.msb(n, w), u => Int.neg(n, w), u => w)

# a & ~b
def Int.andnot(+n: Nat, a: Word(n), b: Word(n)) -> Word(n):
  Word.and(n, a, Word.not(n, b))

# (a & c) | (b & ~c)
def Int.bitselect(+n: Nat, a: Word(n), b: Word(n), +c: Word(n)) -> Word(n):
  Word.or(n, Word.and(n, a, c), Word.and(n, b, Word.not(n, c)))

def Int.min_u(+n: Nat, +a: Word(n), +b: Word(n)) -> Word(n):
  Bool.pick(Word(n), Int.is_lt_u(n, a, b), a, b)

def Int.min_s(+n: Nat, +a: Word(n), +b: Word(n)) -> Word(n):
  Bool.pick(Word(n), Int.is_lt_s(n, a, b), a, b)

def Int.max_u(+n: Nat, +a: Word(n), +b: Word(n)) -> Word(n):
  Bool.pick(Word(n), Int.is_gt_u(n, a, b), a, b)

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

# truncz(a / b); none when b = 0
def Int.div_u(+n: Nat, a: Word(n), +b: Word(n)) -> Maybe<&2, Word(n)>:
  Int.div_u.if(n, Sd.Word.is_zero(n, b), a, b)

def Int.rem_u.if(+n: Nat, z: Bool, a: Word(n), b: Word(n)) -> Maybe<&2, Word(n)>:
  match z:
    case True{}:
      None{}
    case False{}:
      Some{Pair.snd(Word(n), Word(n), Sd.Word.divmod(n, n, a, b))}

# a - b * truncz(a / b); none when b = 0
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

# truncz(j1 / j2) of j1 = signed_N(a) and j2 = signed_N(b); none when
# j2 = 0 or the quotient is 2^(N-1)
def Int.div_s(+n: Nat, +a: Word(n), +b: Word(n)) -> Maybe<&2, Word(n)>:
  Ct.Pick.lazy(Maybe<&2, Word(n)>, Sd.Word.is_zero(n, b), u => None{}, u =>
    Int.div_s.of(n, Bool.xor(Sd.Word.msb(n, a), Sd.Word.msb(n, b)),
      Pair.fst(Word(n), Word(n), Sd.Word.divmod(n, n, Int.abs(n, a), Int.abs(n, b)))))

# j1 - j2 * truncz(j1 / j2): |j1| mod |j2| with the sign of j1; none when b = 0
def Int.rem_s(+n: Nat, +a: Word(n), +b: Word(n)) -> Maybe<&2, Word(n)>:
  Ct.Pick.lazy(Maybe<&2, Word(n)>, Sd.Word.is_zero(n, b), u => None{}, u =>
    +r = Pair.snd(Word(n), Word(n), Sd.Word.divmod(n, n, Int.abs(n, a), Int.abs(n, b)))
    Some{Ct.Pick.lazy(Word(n), Sd.Word.msb(n, a), u2 => Int.neg(n, r), u2 => r)})

# Shifts and rotations
# --------------------

# a shifted left by k = b mod N bits
def Int.shl(+n: Nat, a: Word(n), b: Word(n)) -> Word(n):
  Sd.Word.shl_by(n, Int.mod_width(n, b), a)

# a shifted right by k = b mod N bits, with 0 bits
def Int.shr_u(+n: Nat, a: Word(n), b: Word(n)) -> Word(n):
  Sd.Word.shr_by(n, Int.mod_width(n, b), a)

def Int.shr_s.of(n: Nat, s: Bool, w: Word(n)) -> Word(n):
  match n w:
    case 0n WNil{}:
      WNil{}
    case 1n+p WCon{_, t}:
      Sd.Word.push(p, s, t)

def Int.shr_s.loop(+n: Nat, k: Nat, +s: Bool, w: Word(n)) -> Word(n):
  match k:
    case 0n:
      w
    case 1n+p:
      Int.shr_s.loop(n, p, s, Int.shr_s.of(n, s, w))

def Int.shr_s.go(+n: Nat, k: Nat, +w: Word(n)) -> Word(n):
  Int.shr_s.loop(n, k, Sd.Word.msb(n, w), w)

# a shifted right by k = b mod N bits, with copies of its top bit
def Int.shr_s(+n: Nat, a: Word(n), b: Word(n)) -> Word(n):
  Int.shr_s.go(n, Int.mod_width(n, b), a)

# rotate left by k = b mod N bits
def Int.rotl(+n: Nat, +a: Word(n), b: Word(n)) -> Word(n):
  +k = Int.mod_width(n, b)
  Word.or(n, Sd.Word.shl_by(n, k, a), Sd.Word.shr_by(n, Nat.sub(n, k), a))

# rotate right by k = b mod N bits
def Int.rotr(+n: Nat, +a: Word(n), b: Word(n)) -> Word(n):
  +k = Int.mod_width(n, b)
  Word.or(n, Sd.Word.shr_by(n, k, a), Sd.Word.shl_by(n, Nat.sub(n, k), a))

# Bit counts
# ----------

# the bits of w in reverse order
def Int.rev(+n: Nat, w: Word(n)) -> Word(n):
  match n w:
    case 0n WNil{}:
      WNil{}
    case 1n+p WCon{b, t}:
      Sd.Word.push(p, b, Int.rev(p, t))

# count of 0 bits below the lowest 1 bit; N when w = 0
def Int.ctz(+n: Nat, w: Word(n)) -> Word(n):
  match n w:
    case 0n WNil{}:
      WNil{}
    case 1n+p WCon{True{}, _}:
      Word.zero(1n+p)
    case 1n+p WCon{False{}, t}:
      Word.inc(1n+p, Word.shr.pad(p, Int.ctz(p, t)))

# count of 0 bits above the highest 1 bit; N when w = 0
def Int.clz(+n: Nat, w: Word(n)) -> Word(n):
  Int.ctz(n, Int.rev(n, w))

def Int.popcnt.if(+p: Nat, b: Bool, c: Word(p)) -> Word(1n+p):
  match b:
    case True{}:
      Word.inc(1n+p, Word.shr.pad(p, c))
    case False{}:
      Word.shr.pad(p, c)

# count of 1 bits
def Int.popcnt(+n: Nat, w: Word(n)) -> Word(n):
  match n w:
    case 0n WNil{}:
      WNil{}
    case 1n+p WCon{b, t}:
      Int.popcnt.if(p, b, Int.popcnt(p, t))

# Conversions and saturation
# --------------------------

# sign-extend the low m bits of an (m + k)-bit word back to m + k bits
def Int.extend_low_s(+m: Nat, +k: Nat, w: Word(Nat.add(m, k))) -> Word(Nat.add(m, k)):
  Sd.Word.extend(m, k, True{}, Sd.Word.low(m, k, w))

# saturate signed_(n+k)(w) to [-2^(n-1), 2^(n-1) - 1]
def Int.sat_s(+n: Nat, +k: Nat, +w: Word(Nat.add(n, k))) -> Word(n):
  +lo = Sd.Word.top(n)
  +m = Nat.add(n, k)
  Ct.Pick.lazy(Word(n), Int.is_lt_s(m, w, Sd.Word.extend(n, k, True{}, lo)), u => lo, u =>
    +hi = Word.not(n, lo)
    Ct.Pick.lazy(Word(n), Int.is_gt_s(m, w, Sd.Word.extend(n, k, True{}, hi)), u2 => hi, u2 =>
      Sd.Word.low(n, k, w)))

# saturate signed_(n+k)(w) to [0, 2^n - 1]
def Int.sat_u(+n: Nat, +k: Nat, +w: Word(Nat.add(n, k))) -> Word(n):
  +m = Nat.add(n, k)
  Ct.Pick.lazy(Word(n), Sd.Word.msb(m, w), u => Word.zero(n), u =>
    +hi = Word.not(n, Word.zero(n))
    Ct.Pick.lazy(Word(n), Int.is_gt_u(m, w, Sd.Word.pad(n, k, hi)), u2 => hi, u2 =>
      Sd.Word.low(n, k, w)))

# narrow (n + k)-bit signed word to n bits, signed when s else unsigned
def Int.narrow(+n: Nat, +k: Nat, s: Bool, +w: Word(Nat.add(n, k))) -> Word(n):
  match s:
    case True{}:
      Int.sat_s(n, k, w)
    case False{}:
      Int.sat_u(n, k, w)

# saturating unsigned add
def Int.add_sat_u(+n: Nat, a: Word(n), b: Word(n)) -> Word(n):
  Int.sat_u(n, 2n, Word.add(Nat.add(n, 2n), Sd.Word.pad(n, 2n, a), Sd.Word.pad(n, 2n, b)))

# saturating signed add
def Int.add_sat_s(+n: Nat, a: Word(n), b: Word(n)) -> Word(n):
  Int.sat_s(n, 1n, Word.add(Nat.add(n, 1n), Sd.Word.extend(n, 1n, True{}, a), Sd.Word.extend(n, 1n, True{}, b)))

# saturating unsigned sub
def Int.sub_sat_u(+n: Nat, a: Word(n), b: Word(n)) -> Word(n):
  Int.sat_u(n, 1n, Word.sub(Nat.add(n, 1n), Sd.Word.pad(n, 1n, a), Sd.Word.pad(n, 1n, b)))

# saturating signed sub
def Int.sub_sat_s(+n: Nat, a: Word(n), b: Word(n)) -> Word(n):
  Int.sat_s(n, 1n, Word.sub(Nat.add(n, 1n), Sd.Word.extend(n, 1n, True{}, a), Sd.Word.extend(n, 1n, True{}, b)))

# rounding unsigned average: truncz((a + b + 1) / 2)
def Int.avgr_u(+n: Nat, a: Word(n), b: Word(n)) -> Word(n):
  +m = Nat.add(n, 1n)
  Sd.Word.low(n, 1n, Word.shr(m, Word.add(m,
    Word.add(m, Sd.Word.pad(n, 1n, a), Sd.Word.pad(n, 1n, b)), Word.inc(m, Word.zero(m)))))

# saturating rounding Q15 multiply: sat_s_N((signed(a) * signed(b) + 2^14) >> 15)
def Int.q15mulr_sat_s(+n: Nat, a: Word(n), b: Word(n)) -> Word(n):
  +m = Nat.add(n, n)
  Int.sat_s(n, n, Int.shr_s.go(m, 15n, Word.add(m,
    Word.mul(m, Sd.Word.extend(n, n, True{}, a), Sd.Word.extend(n, n, True{}, b)),
    Sd.Word.shl_by(m, 14n, Word.inc(m, Word.zero(m))))))
