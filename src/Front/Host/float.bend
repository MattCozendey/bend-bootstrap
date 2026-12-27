import Base
import ../../Shared/shared.bend as Sd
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

# the NaN of each operation that gives one: 0x7fc00000
def F32.nan() -> F32:
  F32.of_bits(2143289344)

def F32.of_out(r: Fl.Float.Out<32n>) -> F32:
  match r:
    case Fl.Float.Out.val{w}:
      F32{w}
    case Fl.Float.Out.nan{_}:
      F32.nan()

def Host.F32.add(a: F32, b: F32) -> F32:
  match a b:
    case F32{x} F32{y}:
      F32.of_out(Fl.Float.add(23n, 8n, x, y))

def Host.F32.sub(a: F32, b: F32) -> F32:
  match a b:
    case F32{x} F32{y}:
      F32.of_out(Fl.Float.sub(23n, 8n, x, y))

def Host.F32.mul(a: F32, b: F32) -> F32:
  match a b:
    case F32{x} F32{y}:
      F32.of_out(Fl.Float.mul(23n, 8n, x, y))

def Host.F32.div(a: F32, b: F32) -> F32:
  match a b:
    case F32{x} F32{y}:
      F32.of_out(Fl.Float.div(23n, 8n, x, y))

def Host.F32.sqrt(a: F32) -> F32:
  match a:
    case F32{x}:
      F32.of_out(Fl.Float.sqrt(23n, 8n, x))

def Host.F32.floor(a: F32) -> F32:
  match a:
    case F32{x}:
      F32.of_out(Fl.Float.integral(Fl.Float.Dir.floor{}, 23n, 8n, x))

def Host.F32.ceil(a: F32) -> F32:
  match a:
    case F32{x}:
      F32.of_out(Fl.Float.integral(Fl.Float.Dir.ceil{}, 23n, 8n, x))

def Host.F32.trunc(a: F32) -> F32:
  match a:
    case F32{x}:
      F32.of_out(Fl.Float.integral(Fl.Float.Dir.trunc{}, 23n, 8n, x))

# neg and abs change the sign bit alone, also of a NaN
def Host.F32.neg(a: F32) -> F32:
  match a:
    case F32{x}:
      F32{Fl.Float.neg(23n, 8n, x)}

def Host.F32.abs(a: F32) -> F32:
  match a:
    case F32{x}:
      F32{Fl.Float.abs(23n, 8n, x)}

# Comparisons
# -----------
#
# The two zeros are equal, and a NaN is not equal to anything, less than it or greater.

def Host.F32.is_eq(a: F32, b: F32) -> Bool:
  match a b:
    case F32{x} F32{y}:
      Fl.Float.eq(23n, 8n, x, y)

def Host.F32.is_ne(a: F32, b: F32) -> Bool:
  match a b:
    case F32{x} F32{y}:
      Fl.Float.ne(23n, 8n, x, y)

def Host.F32.is_lt(a: F32, b: F32) -> Bool:
  match a b:
    case F32{x} F32{y}:
      Fl.Float.lt(23n, 8n, x, y)

def Host.F32.is_le(a: F32, b: F32) -> Bool:
  match a b:
    case F32{x} F32{y}:
      Fl.Float.le(23n, 8n, x, y)

def Host.F32.is_gt(a: F32, b: F32) -> Bool:
  match a b:
    case F32{x} F32{y}:
      Fl.Float.gt(23n, 8n, x, y)

def Host.F32.is_ge(a: F32, b: F32) -> Bool:
  match a b:
    case F32{x} F32{y}:
      Fl.Float.ge(23n, 8n, x, y)

# Conversions
# -----------

def Host.F32.bits(a: F32) -> U32:
  match a:
    case F32{x}:
      U32{x}

def Host.U32.to_f32(a: U32) -> F32:
  match a:
    case U32{x}:
      F32{Fl.Float.convert_u(23n, 8n, 32n, x)}

def F32.to_u32.of(m: Maybe<&2, Word(32n)>) -> U32:
  match m:
    case Some{w}:
      U32{w}
    case None{}:
      0

# toward 0. A NaN, and an a whose integer is no U32, give 0: Base's F32.to_nat counts on it
def Host.F32.to_u32(a: F32) -> U32:
  match a:
    case F32{x}:
      F32.to_u32.of(Fl.Float.trunc_u(23n, 8n, 32n, x))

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
      F32.of_out(F32.mod.of(x, Fl.Float.classify(23n, 8n, x), Fl.Float.classify(23n, 8n, y)))
