import Base
import ../../Shared/shared.bend as Sd
import ../../Shared/f32.bend as F
import ../../Wasm/shared/shared/num/float.bend as Fl

# F32 in Bend
# ===========
#
# What a module has in place of Base's operations of F32 (README 5.3), as ./impl.bend has it for IO: a def Host.k takes the
# place of Base's k. They work on the bits, by the functions that define the operations of WebAssembly (23n and 8n: how many
# bits of a binary32 are its fraction and its exponent). An operation of Base that is not here has no def in Bend, and a
# program that uses it is refused (../Emit/laws.bend).

def F32.of_bits(x: U32) -> F32:
  match x:
    case U32{w}:
      F32{w}

def Host.F32.add(a: F32, b: F32) -> F32:
  match a b:
    case F32{x} F32{y}:
      F32{F.Float32.add(x, y)}

def Host.F32.sub(a: F32, b: F32) -> F32:
  match a b:
    case F32{x} F32{y}:
      F32{F.Float32.sub(x, y)}

def Host.F32.mul(a: F32, b: F32) -> F32:
  match a b:
    case F32{x} F32{y}:
      F32{F.Float32.mul(x, y)}

def Host.F32.div(a: F32, b: F32) -> F32:
  match a b:
    case F32{x} F32{y}:
      F32{F.Float32.div(x, y)}

def Host.F32.sqrt(a: F32) -> F32:
  match a:
    case F32{x}:
      F32{F.Float32.sqrt(x)}

def Host.F32.floor(a: F32) -> F32:
  match a:
    case F32{x}:
      F32{F.Float32.floor(x)}

def Host.F32.ceil(a: F32) -> F32:
  match a:
    case F32{x}:
      F32{F.Float32.ceil(x)}

def Host.F32.trunc(a: F32) -> F32:
  match a:
    case F32{x}:
      F32{F.Float32.trunc(x)}

def Host.F32.bits(a: F32) -> U32:
  match a:
    case F32{x}:
      U32{x}

# neg and abs change the sign bit alone, also of a NaN
def Host.F32.neg(a: F32) -> F32:
  match a:
    case F32{x}:
      F32.of_bits(U32.xor(U32{x}, 2147483648))

def Host.F32.abs(a: F32) -> F32:
  match a:
    case F32{x}:
      F32.of_bits(U32.and(U32{x}, 2147483647))

# Comparisons
# -----------
#
# The two zeros are equal, and a NaN is not equal to anything, less than it or greater.

# whether a float of the bits x is a number: without its sign, a NaN is past the infinity
def F32.is_number(x: U32) -> Bool:
  U32.is_lt(U32.and(x, 2147483647), 2139095041)

def F32.key.if(x: U32, is_plus: Bool) -> U32:
  match is_plus:
    case True{}:
      U32.xor(x, 2147483648)
    case False{}:
      U32.sub(0, x)

# a number that grows with the float of the bits x, and is the same for the two zeros
def F32.key(+x: U32) -> U32:
  F32.key.if(x, U32.is_lt(x, 2147483648))

def F32.are_numbers(x: U32, y: U32) -> Bool:
  Bool.and(F32.is_number(x), F32.is_number(y))

def F32.eq(+x: U32, +y: U32) -> Bool:
  Bool.and(F32.are_numbers(x, y), U32.is_eq(F32.key(x), F32.key(y)))

def F32.lt(+x: U32, +y: U32) -> Bool:
  Bool.and(F32.are_numbers(x, y), U32.is_lt(F32.key(x), F32.key(y)))

def F32.le(+x: U32, +y: U32) -> Bool:
  Bool.and(F32.are_numbers(x, y), U32.is_le(F32.key(x), F32.key(y)))

def Host.F32.is_eq(a: F32, b: F32) -> Bool:
  F32.eq(Host.F32.bits(a), Host.F32.bits(b))

def Host.F32.is_ne(a: F32, b: F32) -> Bool:
  Bool.not(F32.eq(Host.F32.bits(a), Host.F32.bits(b)))

def Host.F32.is_lt(a: F32, b: F32) -> Bool:
  F32.lt(Host.F32.bits(a), Host.F32.bits(b))

def Host.F32.is_le(a: F32, b: F32) -> Bool:
  F32.le(Host.F32.bits(a), Host.F32.bits(b))

def Host.F32.is_gt(a: F32, b: F32) -> Bool:
  F32.lt(Host.F32.bits(b), Host.F32.bits(a))

def Host.F32.is_ge(a: F32, b: F32) -> Bool:
  F32.le(Host.F32.bits(b), Host.F32.bits(a))

# Conversions
# -----------

def Host.U32.to_f32(a: U32) -> F32:
  match a:
    case U32{x}:
      F32{F.Float32.convert(x)}

def F32.to_u32.shift(m: U32, +e: U32, is_whole: Bool) -> U32:
  match is_whole:
    case True{}:
      U32.shln(m, U32.to_nat(U32.sub(e, 150)))
    case False{}:
      U32.shrn(m, U32.to_nat(U32.sub(150, e)))

def F32.to_u32.if(+x: U32, +e: U32, is_in: Bool) -> U32:
  match is_in:
    case True{}:
      F32.to_u32.shift(U32.or(U32.and(x, 8388607), 8388608), e, U32.is_ge(e, 150))
    case False{}:
      0

# the bits x of a float: its fraction with a 1 before it, times 2^(e - 150), toward 0. e: its sign and its exponent field.
# A float below 1 has an e below 127, and one of 2^32 or more, a negative one and a NaN have an e above 158
def F32.to_u32.go(+x: U32, +e: U32) -> U32:
  F32.to_u32.if(x, e, Bool.and(U32.is_ge(e, 127), U32.is_le(e, 158)))

# toward 0. A NaN, and an a whose integer is no U32, give 0: Base's F32.to_nat counts on it
def Host.F32.to_u32(a: F32) -> U32:
  match a:
    case F32{+x}:
      F32.to_u32.go(U32{x}, U32.shrn(U32{x}, 23n))

# whether n is a U32
def F32.nat.fits(+n: Nat) -> Bool:
  Nat.is_eq(U32.to_nat(U32.from_nat(n)), n)

# the float nearest to z * 2^k, where z is x, or some number between x and x + 1 if low; q: the exponent 2^(k - 1) of the
# bit low, as a Fl.Float.Real has it
def F32.nat.round(x: U32, low: Bool, q: U32) -> F32:
  match x:
    case U32{w}:
      F32{Fl.Float.round(23n, 8n, 33n, Fl.Float.Real{False{}, WCon{low, w}, q})}

# the same for the Nat n in the place of x, which is halved at most f times
def F32.nat.go(f: Nat, +n: Nat, +low: Bool, +q: U32, fits: Bool) -> F32:
  match f fits:
    case _ True{}:
      F32.nat.round(U32.from_nat(n), low, q)
    case 0n False{}:
      F32{Fl.Float.inf(23n, 8n, False{})}
    case 1n+p False{}:
      +h = Nat.div(n, 2n)
      F32.nat.go(p, h, Bool.or(low, Nat.is_eq(Nat.mod(n, 2n), 1n)), U32.add(q, 1), F32.nat.fits(h))

# any Nat of 2^128 or more is past the largest float, and 96 halvings do not make it a U32
def Host.F32.from_nat(+n: Nat) -> F32:
  F32.nat.go(96n, n, False{}, U32.sub(Fl.Float.offset(), 1), F32.nat.fits(n))

# The remainder
# -------------
#
# a - b * trunc(a / b), with the sign of a: it is always a float. This is fmod of C, and not the remainder of IEEE 754,
# whose quotient goes to the nearest integer.

def F32.mod.fin(-m: Nat, s: Bool, qr: Word(m) & Word(48n), q: U32) -> Fl.Float.Out<32n>:
  (_, r) = qr
  Fl.Float.Out.val{Fl.Float.round(23n, 8n, 48n, Fl.Float.Real{s, r, q})}

# x mod y of the sign s, for x = ga * 2^qa and y = gb * 2^qb: the bits of ga and as many zeros as qa is above qb, by gb.
# When qb is above qa it is by gb * 2^(qb - qa), which is past ga from 24 on
def F32.mod.num(s: Bool, ga: Word(24n), +qa: U32, gb: Word(24n), +qb: U32) -> Fl.Float.Out<32n>:
  +d = U32.to_nat(U32.sub(U32.max(qa, qb), qb))
  k = U32.to_nat(U32.min(U32.sub(U32.max(qa, qb), qa), 24))
  F32.mod.fin(Nat.add(d, 24n), s, Sd.Word.divmod(48n, Nat.add(d, 24n), Sd.Word.cat(d, 24n, Word.zero(d), ga),
    Sd.Word.shl_by(48n, k, Sd.Word.resize(24n, 48n, gb))), U32.min(qa, qb))

# x: the float of the class a
def F32.mod.of(x: Word(32n), a: Fl.Float.Class<24n>, b: Fl.Float.Class<24n>) -> Fl.Float.Out<32n>:
  match a b:
    case Fl.Float.Class.nan{_} _:
      Fl.Float.Out.nan{False{}}
    case _ Fl.Float.Class.nan{_}:
      Fl.Float.Out.nan{False{}}
    case Fl.Float.Class.inf{_} _:
      Fl.Float.Out.nan{False{}}
    case _ Fl.Float.Class.zero{_}:
      Fl.Float.Out.nan{False{}}
    case Fl.Float.Class.zero{_} _:
      Fl.Float.Out.val{x}
    case Fl.Float.Class.num{_} Fl.Float.Class.inf{_}:
      Fl.Float.Out.val{x}
    case Fl.Float.Class.num{Fl.Float.Real{s, ga, qa}} Fl.Float.Class.num{Fl.Float.Real{_, gb, qb}}:
      F32.mod.num(s, ga, qa, gb, qb)

def Host.F32.mod(a: F32, b: F32) -> F32:
  match a b:
    case F32{+x} F32{y}:
      F32{F.Float32.out(F32.mod.of(x, Fl.Float.classify(23n, 8n, x), Fl.Float.classify(23n, 8n, y)))}

# Arrays
# ------
#
# The one operation of Array.atomic on floats. ./impl.bend has the others.

def Atomic.fadd(i: U32, v: F32, r: Array<F32> & F32) -> Array<F32> & F32:
  (a, +x) = r
  (Array.set(F32, a, i, Host.F32.add(x, v)), x)

def Host.Array.atomic.fadd(a: Array<F32>, +i: U32, +v: F32) -> Array<F32> & F32:
  Atomic.fadd(i, v, Array.get(F32, a, i))
