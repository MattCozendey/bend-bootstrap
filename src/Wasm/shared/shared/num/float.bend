import Base
import ../../../../Shared/shared.bend as Sd

# Float
# =====
#
# The floating-point operators of WebAssembly 3.0 (spec 4.3.3, 4.3.4), as
# pure functions on bits. A float of m fraction bits and e exponent bits is
# a Word(Float.width(m, e)), lowest bit first: its fraction, its exponent
# field, then its sign (spec 4.3.1: fbits). f32 is m = 23n, e = 8n; f64 is
# m = 52n, e = 11n. Every operator rounds to nearest, ties to even (spec
# 4.3.3: ieee).
#
# A result that is a NaN is Float.Out.nan: the spec leaves its sign open,
# and its payload too when an input's payload is not canonical (spec 4.3.3:
# nans), so the executor picks them. fneg, fabs and fcopysign act on the
# bits and give them.

# Types
# -----

# the result of an operator: the bits of a value that is not a NaN, or a
# NaN of either sign whose payload is canonical (arithmetic False) or any
# arithmetic one (arithmetic True)
type Float.Out<-n: Nat> is Data:
  Float.Out.val{bits: Word(n)}
  Float.Out.nan{arithmetic: Bool}

# the number (-1)^sign * sig * 2^(q - Float.offset()). An inexact one is
# jammed: sig is odd, and the exact number lies strictly between sig - 1
# and sig + 1 times 2^(q - Float.offset())
type Float.Real<-w: Nat> is Data:
  Float.Real{sign: Bool, sig: Word(w), q: U32}

# a float as the spec reads it (spec 4.3.1): a NaN, canonical when its
# payload is; an infinity or a zero of its sign; or a number (one of sig 0,
# from an exact result 0, is the zero of its sign)
type Float.Class<-w: Nat> is Data:
  Float.Class.nan{canonical: Bool}
  Float.Class.inf{sign: Bool}
  Float.Class.zero{sign: Bool}
  Float.Class.num{x: Float.Real<w>}

# trunc(z) (spec 4.3.4) against n bits: z a NaN; z an infinity, or
# |trunc(z)| at least 2^n; or trunc(z) = (-1)^sign * mag
type Float.Int<-n: Nat> is Data:
  Float.Int.nan{}
  Float.Int.over{sign: Bool}
  Float.Int.of{sign: Bool, mag: Word(n)}

# where a number goes when it is rounded: to the nearest of the two
# neighbors (ties to even), toward 0, up or down
type Float.Dir is Data:
  Float.Dir.nearest{}
  Float.Dir.trunc{}
  Float.Dir.ceil{}
  Float.Dir.floor{}

# Words
# -----

# the bits of a float of m fraction bits and e exponent bits
def Float.width(m: Nat, e: Nat) -> Nat:
  Nat.add(m, Nat.add(e, 1n))

# the lowest bit of w
def Float.lsb(n: Nat, w: Word(n)) -> Bool:
  match n w:
    case 0n WNil{}:
      False{}
    case 1n+p WCon{b, t}:
      b

# w with inexact or'ed into its lowest bit
def Float.jam(n: Nat, w: Word(n), inexact: Bool) -> Word(n):
  match n w:
    case 0n WNil{}:
      WNil{}
    case 1n+p WCon{b, t}:
      WCon{Bool.or(b, inexact), t}

def Float.shr_jam.step(+n: Nat, w: Word(n)) -> Word(n):
  match n w:
    case 0n WNil{}:
      WNil{}
    case 1n+p WCon{b, t}:
      Float.jam(1n+p, Word.shr.pad(p, t), b)

# w shifted right k bits, jammed: each bit shifted out is or'ed into the
# lowest bit
def Float.shr_jam(k: Nat, +n: Nat, w: Word(n)) -> Word(n):
  match k:
    case 0n:
      w
    case 1n+p:
      Float.shr_jam(p, n, Float.shr_jam.step(n, w))

# Constants
# ---------

# the offset of the exponent q of a Float.Real: it keeps every exponent of
# the operators above 0 (an f64 number is a multiple of 2^-1074 below 2^1024)
def Float.offset() -> U32:
  65536

# bias = 2^(e-1) - 1 (spec 4.3.1: fbias)
def Float.bias(e: Nat) -> U32:
  U32.sub(U32.shln(1, Nat.sub(e, 1n)), 1)

# emin = 1 - bias, the exponent of the smallest normal number, plus the
# offset
def Float.emin(e: Nat) -> U32:
  (Float.offset() + 1 - Float.bias(e) : U32)

# the exponent field of the infinities and NaNs, 2^e - 1
def Float.inf_field(e: Nat) -> U32:
  U32.sub(U32.shln(1, e), 1)

# Bits
# ----

def Float.unpack.sign(m: Nat, -e: Nat, f: Word(m), xs: Word(e) & Word(1n)) -> Bool & Word(Nat.add(m, e)):
  (x, sw) = xs
  WCon{s, n} = sw
  (s, Sd.Word.cat(m, e, f, x))

def Float.unpack.of(+m: Nat, +e: Nat, fr: Word(m) & Word(Nat.add(e, 1n))) -> Bool & Word(Nat.add(m, e)):
  (f, r) = fr
  Float.unpack.sign(m, e, f, Sd.Word.split(e, 1n, r))

# the sign of a float, and its magnitude: its exponent field above its
# fraction (spec 4.3.1: fbits)
def Float.unpack(+m: Nat, +e: Nat, w: Word(Float.width(m, e))) -> Bool & Word(Nat.add(m, e)):
  Float.unpack.of(m, e, Sd.Word.split(m, Nat.add(e, 1n), w))

def Float.pack.of(m: Nat, +e: Nat, s: Bool, fx: Word(m) & Word(e)) -> Word(Float.width(m, e)):
  (f, x) = fx
  Sd.Word.cat(m, Nat.add(e, 1n), f, Sd.Word.cat(e, 1n, x, WCon{s, WNil{}}))

# the float of sign s and magnitude mag
def Float.pack(+m: Nat, +e: Nat, s: Bool, mag: Word(Nat.add(m, e))) -> Word(Float.width(m, e)):
  Float.pack.of(m, e, s, Sd.Word.split(m, e, mag))

def Float.zero(+m: Nat, +e: Nat, s: Bool) -> Word(Float.width(m, e)):
  Float.pack(m, e, s, Word.zero(Nat.add(m, e)))

def Float.inf(+m: Nat, +e: Nat, s: Bool) -> Word(Float.width(m, e)):
  Float.pack(m, e, s, Sd.Word.cat(m, e, Word.zero(m), Word.not(e, Word.zero(e))))

# Classes
# -------

def Float.classify.of(
  +m: Nat, +e: Nat, ones: Bool, zero: Bool, none: Bool, s: Bool, +f: Word(m), x: Word(e)
) -> Float.Class<Nat.add(m, 1n)>:
  match ones zero none:
    case True{} _ True{}:
      Float.Class.inf{s}
    case True{} _ False{}:
      Float.Class.nan{Cmp.is_eq(Word.cmp(m, f, Sd.Word.top(m)))}
    case False{} True{} True{}:
      Float.Class.zero{s}
    case False{} True{} False{}:
      Float.Class.num{Float.Real{s, Sd.Word.cat(m, 1n, f, WCon{False{}, WNil{}}),
        (Float.emin(e) - U32.from_nat(m) : U32)}}
    case False{} False{} _:
      Float.Class.num{Float.Real{s, Sd.Word.cat(m, 1n, f, WCon{True{}, WNil{}}),
        (Float.emin(e) - U32.from_nat(m) + U32{Sd.Word.resize(e, 32n, x)} - 1 : U32)}}

def Float.classify.mag(+m: Nat, +e: Nat, s: Bool, fx: Word(m) & Word(e)) -> Float.Class<Nat.add(m, 1n)>:
  (+f, +x) = fx
  Float.classify.of(m, e, Sd.Word.is_ones(e, x), Sd.Word.is_zero(e, x), Sd.Word.is_zero(m, f), s, f, x)

def Float.classify.sign(+m: Nat, +e: Nat, sm: Bool & Word(Nat.add(m, e))) -> Float.Class<Nat.add(m, 1n)>:
  (s, mag) = sm
  Float.classify.mag(m, e, s, Sd.Word.split(m, e, mag))

# the class of a float (spec 4.3.1: fbits): the exponent field 2^e - 1 is
# an infinity (fraction 0) or a NaN (payload the fraction, canonical when it
# is 2^(m-1)); the field 0 is (0 + f * 2^-m) * 2^emin; any other field x is
# (1 + f * 2^-m) * 2^(x - bias)
def Float.classify(+m: Nat, +e: Nat, w: Word(Float.width(m, e))) -> Float.Class<Nat.add(m, 1n)>:
  Float.classify.sign(m, e, Float.unpack(m, e, w))

# whether c is a NaN whose payload is not canonical (spec 4.3.3: nans)
def Float.Class.is_arithmetic(-w: Nat, c: Float.Class<w>) -> Bool:
  match c:
    case Float.Class.nan{canonical}:
      Bool.not(canonical)
    case _:
      False{}

def Float.Class.sign(-w: Nat, c: Float.Class<w>) -> Bool:
  match c:
    case Float.Class.nan{_}:
      False{}
    case Float.Class.inf{s}:
      s
    case Float.Class.zero{s}:
      s
    case Float.Class.num{Float.Real{s, _, _}}:
      s

def Float.Real.resize(a: Nat, x: Float.Real<a>, +b: Nat) -> Float.Real<b>:
  match x:
    case Float.Real{s, g, q}:
      Float.Real{s, Sd.Word.resize(a, b, g), q}

def Float.Class.resize(+a: Nat, c: Float.Class<a>, +b: Nat) -> Float.Class<b>:
  match c:
    case Float.Class.nan{k}:
      Float.Class.nan{k}
    case Float.Class.inf{s}:
      Float.Class.inf{s}
    case Float.Class.zero{s}:
      Float.Class.zero{s}
    case Float.Class.num{x}:
      Float.Class.num{Float.Real.resize(a, x, b)}

# Rounding
# --------

# whether a number rounds up in magnitude, by the direction d and its sign
# s, from the bit below its last kept bit (half), the bits below that
# (rest) and its last kept bit (odd)
def Float.Dir.is_up(d: Float.Dir, s: Bool, +rest: Bool, +half: Bool, odd: Bool) -> Bool:
  match d:
    case Float.Dir.nearest{}:
      half && (rest || odd)
    case Float.Dir.trunc{}:
      False{}
    case Float.Dir.ceil{}:
      Bool.not(s) && (rest || half)
    case Float.Dir.floor{}:
      s && (rest || half)

def Float.normalize.if(-n: Nat, top: Bool, x: Float.Real<n>, more: Unit -> Float.Real<n>) -> Float.Real<n>:
  match top:
    case True{}:
      x
    case False{}:
      more(Unit{})

# the number s * g * 2^q with g shifted left until its highest bit is 1, in
# at most k steps
def Float.normalize(k: Nat, +n: Nat, +s: Bool, +g: Word(n), +q: U32) -> Float.Real<n>:
  match k:
    case 0n:
      Float.Real{s, g, q}
    case 1n+p:
      Float.normalize.if(n, Sd.Word.msb(n, g), Float.Real{s, g, q},
        u => Float.normalize(p, n, s, Word.shl(n, g), U32.sub(q, 1)))

def Float.round.field(+m: Nat, +e: Nat, s: Bool, over: Bool, f: Word(m), x: U32) -> Word(Float.width(m, e)):
  match over x:
    case True{} _:
      Float.inf(m, e, s)
    case False{} U32{w}:
      Float.pack(m, e, s, Sd.Word.cat(m, e, f, Sd.Word.resize(32n, e, w)))

def Float.round.bits(+m: Nat, +e: Nat, s: Bool, fh: Word(m) & Word(2n), base: U32) -> Word(Float.width(m, e)):
  (f, h) = fh
  +x = U32.add(base, U32{Sd.Word.resize(2n, 32n, h)})
  Float.round.field(m, e, s, U32.is_ge(x, Float.inf_field(e)), f, x)

def Float.round.up(+m: Nat, +e: Nat, +s: Bool, t: Word(3n+m), base: U32) -> Word(Float.width(m, e)):
  match t:
    case WCon{rest, WCon{half, WCon{+odd, r}}}:
      +g = Sd.Word.resize(1n+m, Nat.add(m, 2n), WCon{odd, r})
      +up = Float.Dir.is_up(Float.Dir.nearest{}, s, rest, half, odd)
      Float.round.bits(m, e, s,
        Sd.Word.split(m, 2n, Bool.pick(Word(Nat.add(m, 2n)), up, Word.inc(Nat.add(m, 2n), g), g)), base)

# s * g * 2^q, g of m + 3 bits with the highest 1, rounded: its leading bit
# has the exponent x = q + m + 2; at x >= emin, m + 1 bits stay; below,
# emin - x fewer (a subnormal). The kept bits after rounding hold up to
# 2^(m+1), which carries into the exponent field, up to the infinity
def Float.round.final(+m: Nat, +e: Nat, s: Bool, g: Word(3n+m), q: U32) -> Word(Float.width(m, e)):
  +x = (q + U32.from_nat(m) + 2 : U32)
  +emin = Float.emin(e)
  +xe = U32.max(x, emin)
  Float.round.up(m, e, s,
    Float.shr_jam(U32.to_nat(U32.min(U32.sub(xe, x), (U32.from_nat(m) + 3 : U32))), 3n+m, g),
    U32.sub(xe, emin))

def Float.round.wide(+m: Nat, +e: Nat, +w: Nat, x: Float.Real<Nat.add(w, Nat.add(m, 3n))>) -> Word(Float.width(m, e)):
  match x:
    case Float.Real{s, g, q}:
      Float.round.final(m, e, s,
        Sd.Word.resize(Nat.add(w, Nat.add(m, 3n)), 3n+m, Float.shr_jam(w, Nat.add(w, Nat.add(m, 3n)), g)),
        U32.add(q, U32.from_nat(w)))

def Float.round.if(-m: Nat, -e: Nat, zero: Bool, z: Word(Float.width(m, e)), more: Unit -> Word(Float.width(m, e))) -> Word(Float.width(m, e)):
  match zero:
    case True{}:
      z
    case False{}:
      more(Unit{})

# the float nearest x, ties to even (spec 4.3.3: ieee), past the largest
# float the infinity; x of sig 0 is the zero of its sign. A jammed x has
# m + 3 bits or more. The sig of x moves to the top of w + m + 3 bits, and
# its top m + 3 bits, jammed, go to round.final
def Float.round(+m: Nat, +e: Nat, +w: Nat, x: Float.Real<w>) -> Word(Float.width(m, e)):
  match x:
    case Float.Real{+s, +g, q}:
      Float.round.if(m, e, Sd.Word.is_zero(w, g), Float.zero(m, e, s), u =>
        Float.round.wide(m, e, w,
          Float.normalize(Nat.add(w, Nat.add(m, 3n)), Nat.add(w, Nat.add(m, 3n)), s,
            Sd.Word.resize(w, Nat.add(w, Nat.add(m, 3n)), g), q)))

# the result of an operator whose exact result is c
def Float.Class.round(+m: Nat, +e: Nat, +w: Nat, c: Float.Class<w>) -> Float.Out<Float.width(m, e)>:
  match c:
    case Float.Class.nan{canonical}:
      Float.Out.nan{Bool.not(canonical)}
    case Float.Class.inf{s}:
      Float.Out.val{Float.inf(m, e, s)}
    case Float.Class.zero{s}:
      Float.Out.val{Float.zero(m, e, s)}
    case Float.Class.num{x}:
      Float.Out.val{Float.round(m, e, w, x)}

# Arithmetic
# ----------

def Float.sum.diff(+n: Nat, c: Cmp, sa: Bool, sb: Bool, +a: Word(1n+n), +b: Word(1n+n), q: U32) -> Float.Real<1n+n>:
  match c:
    case GT{}:
      Float.Real{sa, Word.sub(1n+n, a, b), q}
    case LT{}:
      Float.Real{sb, Word.sub(1n+n, b, a), q}
    case EQ{}:
      Float.Real{False{}, Word.zero(1n+n), q}

def Float.sum.signed(+n: Nat, diff: Bool, +sa: Bool, sb: Bool, +a: Word(1n+n), +b: Word(1n+n), q: U32) -> Float.Real<1n+n>:
  match diff:
    case False{}:
      Float.Real{sa, Word.add(1n+n, a, b), q}
    case True{}:
      Float.sum.diff(n, Word.cmp(1n+n, a, b), sa, sb, a, b, q)

# a + b, b's exponent qb at most a's: b shifted right qa - qb bits, jammed
def Float.sum.align(+n: Nat, +sa: Bool, ga: Word(n), +qa: U32, +sb: Bool, gb: Word(n), qb: U32) -> Float.Real<1n+n>:
  Float.sum.signed(n, Bool.xor(sa, sb), sa, sb, Sd.Word.resize(n, 1n+n, ga),
    Float.shr_jam(U32.to_nat(U32.min(U32.sub(qa, qb), U32.from_nat(1n+n))), 1n+n, Sd.Word.resize(n, 1n+n, gb)),
    qa)

def Float.sum.of(+n: Nat, x: Float.Real<n>, y: Float.Real<n>) -> Float.Real<1n+n>:
  match x y:
    case Float.Real{+sa, +ga, +qa} Float.Real{+sb, +gb, +qb}:
      Bool.pick(Float.Real<1n+n>, U32.is_ge(qa, qb),
        Float.sum.align(n, sa, ga, qa, sb, gb, qb), Float.sum.align(n, sb, gb, qb, sa, ga, qa))

# x + y, for sigs other than 0 of fewer than n bits, n at least m + 4: both
# sigs move to the top of n bits, so a sum that drops bits keeps n - 1 bits
# or more, and one that cancels bits drops none
def Float.sum(+n: Nat, x: Float.Real<n>, y: Float.Real<n>) -> Float.Real<1n+n>:
  match x y:
    case Float.Real{sa, ga, qa} Float.Real{sb, gb, qb}:
      Float.sum.of(n, Float.normalize(n, n, sa, ga, qa), Float.normalize(n, n, sb, gb, qb))

# the exact sum of a and b, by the rules of fadd_N (spec 4.3.3)
def Float.add.class(+w: Nat, a: Float.Class<w>, b: Float.Class<w>) -> Float.Class<1n+Nat.add(w, 3n)>:
  match a b:
    case Float.Class.nan{x} Float.Class.nan{y}:
      Float.Class.nan{x && y}
    case Float.Class.nan{x} _:
      Float.Class.nan{x}
    case _ Float.Class.nan{y}:
      Float.Class.nan{y}
    case Float.Class.inf{+sa} Float.Class.inf{sb}:
      Bool.pick(Float.Class<1n+Nat.add(w, 3n)>, Bool.xor(sa, sb), Float.Class.nan{True{}}, Float.Class.inf{sa})
    case Float.Class.inf{sa} _:
      Float.Class.inf{sa}
    case _ Float.Class.inf{sb}:
      Float.Class.inf{sb}
    case Float.Class.zero{sa} Float.Class.zero{sb}:
      Float.Class.zero{sa && sb}
    case Float.Class.zero{_} Float.Class.num{y}:
      Float.Class.num{Float.Real.resize(w, y, 1n+Nat.add(w, 3n))}
    case Float.Class.num{x} Float.Class.zero{_}:
      Float.Class.num{Float.Real.resize(w, x, 1n+Nat.add(w, 3n))}
    case Float.Class.num{x} Float.Class.num{y}:
      Float.Class.num{Float.sum(Nat.add(w, 3n),
        Float.Real.resize(w, x, Nat.add(w, 3n)), Float.Real.resize(w, y, Nat.add(w, 3n)))}

# fadd_N (spec 4.3.3)
def Float.add(+m: Nat, +e: Nat, a: Word(Float.width(m, e)), b: Word(Float.width(m, e))) -> Float.Out<Float.width(m, e)>:
  Float.Class.round(m, e, 1n+Nat.add(Nat.add(m, 1n), 3n),
    Float.add.class(Nat.add(m, 1n), Float.classify(m, e, a), Float.classify(m, e, b)))

def Float.with_sign(+m: Nat, +e: Nat, a: Bool & Word(Nat.add(m, e)), s: Bool) -> Word(Float.width(m, e)):
  (old, mag) = a
  Float.pack(m, e, s, mag)

# fcopysign_N (spec 4.3.3): a with the sign of b, NaNs too
def Float.copysign(+m: Nat, +e: Nat, a: Word(Float.width(m, e)), b: Word(Float.width(m, e))) -> Word(Float.width(m, e)):
  Float.with_sign(m, e, Float.unpack(m, e, a), Sd.Word.msb(Float.width(m, e), b))

# fneg_N (spec 4.3.3): the sign flipped, NaNs too
def Float.neg(+m: Nat, +e: Nat, +a: Word(Float.width(m, e))) -> Word(Float.width(m, e)):
  Float.with_sign(m, e, Float.unpack(m, e, a), Bool.not(Sd.Word.msb(Float.width(m, e), a)))

# fabs_N (spec 4.3.3): the sign cleared, NaNs too
def Float.abs(+m: Nat, +e: Nat, a: Word(Float.width(m, e))) -> Word(Float.width(m, e)):
  Float.with_sign(m, e, Float.unpack(m, e, a), False{})

# fsub_N (spec 4.3.3): its rules are those of fadd_N(a, fneg_N(b)), NaNs
# included
def Float.sub(+m: Nat, +e: Nat, a: Word(Float.width(m, e)), b: Word(Float.width(m, e))) -> Float.Out<Float.width(m, e)>:
  Float.add(m, e, a, Float.neg(m, e, b))

def Float.Real.mul(+w: Nat, s: Bool, x: Float.Real<w>, y: Float.Real<w>) -> Float.Real<Nat.double(w)>:
  match x y:
    case Float.Real{_, gx, qx} Float.Real{_, gy, qy}:
      Float.Real{s, Word.mul(Nat.double(w), Sd.Word.resize(w, Nat.double(w), gx), Sd.Word.resize(w, Nat.double(w), gy)),
        (qx + qy - Float.offset() : U32)}

def Float.mul.of(+w: Nat, +s: Bool, a: Float.Class<w>, b: Float.Class<w>) -> Float.Class<Nat.double(w)>:
  match a b:
    case Float.Class.nan{x} Float.Class.nan{y}:
      Float.Class.nan{x && y}
    case Float.Class.nan{x} _:
      Float.Class.nan{x}
    case _ Float.Class.nan{y}:
      Float.Class.nan{y}
    case Float.Class.inf{_} Float.Class.zero{_}:
      Float.Class.nan{True{}}
    case Float.Class.zero{_} Float.Class.inf{_}:
      Float.Class.nan{True{}}
    case Float.Class.inf{_} _:
      Float.Class.inf{s}
    case _ Float.Class.inf{_}:
      Float.Class.inf{s}
    case Float.Class.zero{_} _:
      Float.Class.zero{s}
    case _ Float.Class.zero{_}:
      Float.Class.zero{s}
    case Float.Class.num{x} Float.Class.num{y}:
      Float.Class.num{Float.Real.mul(w, s, x, y)}

# the exact product of a and b, by the rules of fmul_N (spec 4.3.3)
def Float.mul.class(+w: Nat, +a: Float.Class<w>, +b: Float.Class<w>) -> Float.Class<Nat.double(w)>:
  Float.mul.of(w, Bool.xor(Float.Class.sign(w, a), Float.Class.sign(w, b)), a, b)

# fmul_N (spec 4.3.3)
def Float.mul(+m: Nat, +e: Nat, a: Word(Float.width(m, e)), b: Word(Float.width(m, e))) -> Float.Out<Float.width(m, e)>:
  Float.Class.round(m, e, Nat.double(Nat.add(m, 1n)),
    Float.mul.class(Nat.add(m, 1n), Float.classify(m, e, a), Float.classify(m, e, b)))

# fma_N (spec 4.3.3): a * b + c, rounded once, as fusedMultiplyAdd of IEEE
# 754 (section 5.4.1): the exact product, then the rules of fadd_N. They
# give the spec's cases, and an exact product 0 plus a zero c has the sign
# that IEEE 754 (section 6.3) gives a sum of zeros
def Float.fma(
  +m: Nat, +e: Nat, a: Word(Float.width(m, e)), b: Word(Float.width(m, e)), c: Word(Float.width(m, e))
) -> Float.Out<Float.width(m, e)>:
  Float.Class.round(m, e, 1n+Nat.add(Nat.double(Nat.add(m, 1n)), 3n),
    Float.add.class(Nat.double(Nat.add(m, 1n)),
      Float.mul.class(Nat.add(m, 1n), Float.classify(m, e, a), Float.classify(m, e, b)),
      Float.Class.resize(Nat.add(m, 1n), Float.classify(m, e, c), Nat.double(Nat.add(m, 1n)))))

def Float.Real.div.of(k: Nat, +w: Nat, s: Bool, qr: Word(k) & Word(w), q: U32) -> Float.Real<k>:
  (d, r) = qr
  Float.Real{s, Float.jam(k, d, Bool.not(Sd.Word.is_zero(w, r))), q}

# x / y, its quotient of m + 3 bits or more: x's sig of w bits is shifted
# left k = w + m + 2 bits, and y's sig is below 2^w
def Float.Real.div(+m: Nat, +w: Nat, s: Bool, x: Float.Real<w>, y: Float.Real<w>) -> Float.Real<Nat.add(Nat.add(w, Nat.add(m, 2n)), w)>:
  match x y:
    case Float.Real{_, gx, qx} Float.Real{_, gy, qy}:
      Float.Real.div.of(Nat.add(Nat.add(w, Nat.add(m, 2n)), w), w, s,
        Sd.Word.divmod(w, Nat.add(Nat.add(w, Nat.add(m, 2n)), w), Sd.Word.cat(Nat.add(w, Nat.add(m, 2n)), w, Word.zero(Nat.add(w, Nat.add(m, 2n))), gx), gy),
        (qx - qy - U32.from_nat(Nat.add(w, Nat.add(m, 2n))) + Float.offset() : U32))

def Float.div.of(
  +m: Nat, +w: Nat, +s: Bool, a: Float.Class<w>, b: Float.Class<w>
) -> Float.Class<Nat.add(Nat.add(w, Nat.add(m, 2n)), w)>:
  match a b:
    case Float.Class.nan{x} Float.Class.nan{y}:
      Float.Class.nan{x && y}
    case Float.Class.nan{x} _:
      Float.Class.nan{x}
    case _ Float.Class.nan{y}:
      Float.Class.nan{y}
    case Float.Class.inf{_} Float.Class.inf{_}:
      Float.Class.nan{True{}}
    case Float.Class.zero{_} Float.Class.zero{_}:
      Float.Class.nan{True{}}
    case Float.Class.inf{_} _:
      Float.Class.inf{s}
    case _ Float.Class.inf{_}:
      Float.Class.zero{s}
    case Float.Class.zero{_} _:
      Float.Class.zero{s}
    case _ Float.Class.zero{_}:
      Float.Class.inf{s}
    case Float.Class.num{x} Float.Class.num{y}:
      Float.Class.num{Float.Real.div(m, w, s, x, y)}

# the exact quotient of a by b, by the rules of fdiv_N (spec 4.3.3)
def Float.div.class(+m: Nat, +w: Nat, +a: Float.Class<w>, +b: Float.Class<w>) -> Float.Class<Nat.add(Nat.add(w, Nat.add(m, 2n)), w)>:
  Float.div.of(m, w, Bool.xor(Float.Class.sign(w, a), Float.Class.sign(w, b)), a, b)

# fdiv_N (spec 4.3.3)
def Float.div(+m: Nat, +e: Nat, a: Word(Float.width(m, e)), b: Word(Float.width(m, e))) -> Float.Out<Float.width(m, e)>:
  Float.Class.round(m, e, Nat.add(Nat.add(Nat.add(m, 1n), Nat.add(m, 2n)), Nat.add(m, 1n)),
    Float.div.class(m, Nat.add(m, 1n), Float.classify(m, e, a), Float.classify(m, e, b)))

def Float.isqrt.step(+n: Nat, b0: Bool, b1: Bool, rt: Word(n) & Word(n)) -> Word(n) & Word(n):
  (+r, t) = rt
  +v = Word.shl.put(n, b0, Word.shl.put(n, b1, t))
  +c = Word.shl.put(n, True{}, Word.shl(n, r))
  +ge = Cmp.is_ge(Word.cmp(n, v, c))
  (Word.shl.put(n, ge, r), Bool.pick(Word(n), ge, Word.sub(n, v, c), v))

# the root r of x, the largest with r^2 <= x, and the rest x - r^2, in n
# bits, two bits of x at a time from the highest: r of 4x + d is 2r or
# 2r + 1
def Float.isqrt(k: Nat, +n: Nat, x: Word(Nat.double(k))) -> Word(n) & Word(n):
  match k x:
    case 0n WNil{}:
      (Word.zero(n), Word.zero(n))
    case 1n+p WCon{b0, WCon{b1, hi}}:
      Float.isqrt.step(n, b0, b1, Float.isqrt(p, n, hi))

def Float.Real.sqrt.of(+n: Nat, rt: Word(n) & Word(n), q: U32) -> Float.Real<n>:
  (r, t) = rt
  Float.Real{False{}, Float.jam(n, r, Bool.not(Sd.Word.is_zero(n, t))), q}

# the root of g * 2^q, of m + 3 bits or more: g of w bits is shifted left
# k = w + m + 3 bits, and one more when that leaves an odd exponent
def Float.Real.sqrt(+m: Nat, +w: Nat, g: Word(w), q: U32) -> Float.Real<Nat.add(Nat.add(w, Nat.add(m, 3n)), 2n)>:
  +k = Nat.add(w, Nat.add(m, 3n))
  +e = U32.sub(q, U32.from_nat(k))
  +odd = U32.is_ne(U32.and(e, 1), 0)
  +x = Sd.Word.resize(Nat.add(k, w), Nat.double(k), Sd.Word.cat(k, w, Word.zero(k), g))
  Float.Real.sqrt.of(Nat.add(k, 2n),
    Float.isqrt(k, Nat.add(k, 2n), Bool.pick(Word(Nat.double(k)), odd, Word.shl(Nat.double(k), x), x)),
    U32.shr((e - Bool.to_u32(odd) + Float.offset() : U32)))

def Float.sqrt.num(+m: Nat, +w: Nat, s: Bool, g: Word(w), q: U32) -> Float.Class<Nat.add(Nat.add(w, Nat.add(m, 3n)), 2n)>:
  match s:
    case True{}:
      Float.Class.nan{True{}}
    case False{}:
      Float.Class.num{Float.Real.sqrt(m, w, g, q)}

# the exact root of a, by the rules of fsqrt_N (spec 4.3.3)
def Float.sqrt.class(+m: Nat, +w: Nat, a: Float.Class<w>) -> Float.Class<Nat.add(Nat.add(w, Nat.add(m, 3n)), 2n)>:
  match a:
    case Float.Class.nan{x}:
      Float.Class.nan{x}
    case Float.Class.inf{True{}}:
      Float.Class.nan{True{}}
    case Float.Class.inf{False{}}:
      Float.Class.inf{False{}}
    case Float.Class.zero{s}:
      Float.Class.zero{s}
    case Float.Class.num{Float.Real{s, g, q}}:
      Float.sqrt.num(m, w, s, g, q)

# fsqrt_N (spec 4.3.3)
def Float.sqrt(+m: Nat, +e: Nat, a: Word(Float.width(m, e))) -> Float.Out<Float.width(m, e)>:
  Float.Class.round(m, e, Nat.add(Nat.add(Nat.add(m, 1n), Nat.add(m, 3n)), 2n),
    Float.sqrt.class(m, Nat.add(m, 1n), Float.classify(m, e, a)))

# Integers
# --------

def Float.Real.integral.of(d: Float.Dir, +w: Nat, +s: Bool, t: Word(2n+w)) -> Float.Real<w>:
  match t:
    case WCon{rest, WCon{half, +i}}:
      Float.Real{s, Bool.pick(Word(w), Float.Dir.is_up(d, s, rest, half, Float.lsb(w, i)), Word.inc(w, i), i),
        Float.offset()}

# x rounded to an integer in the direction d: a fraction below 2^-(w+1)
# rounds as one of 2^-(w+1)
def Float.Real.integral(d: Float.Dir, +w: Nat, x: Float.Real<w>) -> Float.Real<w>:
  match x:
    case Float.Real{+s, +g, +q}:
      Bool.pick(Float.Real<w>, U32.is_ge(q, Float.offset()), Float.Real{s, g, q},
        Float.Real.integral.of(d, w, s,
          Float.shr_jam(U32.to_nat(U32.min(U32.sub(Float.offset(), q), U32.from_nat(2n+w))), 2n+w,
            WCon{False{}, WCon{False{}, g}})))

def Float.integral.class(d: Float.Dir, +w: Nat, a: Float.Class<w>) -> Float.Class<w>:
  match a:
    case Float.Class.num{x}:
      Float.Class.num{Float.Real.integral(d, w, x)}
    case c:
      c

# fnearest_N, ftrunc_N, fceil_N and ffloor_N (spec 4.3.3), by d: the
# integer of a, of a's sign when it is 0
def Float.integral(d: Float.Dir, +m: Nat, +e: Nat, a: Word(Float.width(m, e))) -> Float.Out<Float.width(m, e)>:
  Float.Class.round(m, e, Nat.add(m, 1n), Float.integral.class(d, Nat.add(m, 1n), Float.classify(m, e, a)))

# Comparisons
# -----------

def Float.order.of(+m: Nat, +e: Nat, a: Bool & Word(Nat.add(m, e)), b: Bool & Word(Nat.add(m, e))) -> Cmp:
  match a b:
    case Tuple{False{}, ma} Tuple{False{}, mb}:
      Word.cmp(Nat.add(m, e), ma, mb)
    case Tuple{True{}, ma} Tuple{True{}, mb}:
      Word.cmp(Nat.add(m, e), mb, ma)
    case Tuple{False{}, ma} Tuple{True{}, mb}:
      Bool.pick(Cmp, Sd.Word.is_zero(Nat.add(m, e), ma) && Sd.Word.is_zero(Nat.add(m, e), mb), EQ{}, GT{})
    case Tuple{True{}, ma} Tuple{False{}, mb}:
      Bool.pick(Cmp, Sd.Word.is_zero(Nat.add(m, e), ma) && Sd.Word.is_zero(Nat.add(m, e), mb), EQ{}, LT{})

def Float.Class.is_nan(-w: Nat, c: Float.Class<w>) -> Bool:
  match c:
    case Float.Class.nan{_}:
      True{}
    case _:
      False{}

# how a compares with b as numbers, the infinities at the ends and the two
# zeros equal (spec 4.3.3: feq_N to fge_N); none when one is a NaN
def Float.order(+m: Nat, +e: Nat, +a: Word(Float.width(m, e)), +b: Word(Float.width(m, e))) -> Maybe<&2, Cmp>:
  Bool.pick(Maybe<&2, Cmp>,
    Float.Class.is_nan(Nat.add(m, 1n), Float.classify(m, e, a)) || Float.Class.is_nan(Nat.add(m, 1n), Float.classify(m, e, b)),
    None{}, Some{Float.order.of(m, e, Float.unpack(m, e, a), Float.unpack(m, e, b))})

def Float.order.is(o: Maybe<&2, Cmp>, lt: Bool, eq: Bool, gt: Bool) -> Bool:
  match o:
    case None{}:
      False{}
    case Some{LT{}}:
      lt
    case Some{EQ{}}:
      eq
    case Some{GT{}}:
      gt

# feq_N (spec 4.3.3)
def Float.eq(+m: Nat, +e: Nat, a: Word(Float.width(m, e)), b: Word(Float.width(m, e))) -> Bool:
  Float.order.is(Float.order(m, e, a, b), False{}, True{}, False{})

# fne_N (spec 4.3.3)
def Float.ne(+m: Nat, +e: Nat, a: Word(Float.width(m, e)), b: Word(Float.width(m, e))) -> Bool:
  Bool.not(Float.order.is(Float.order(m, e, a, b), False{}, True{}, False{}))

# flt_N (spec 4.3.3)
def Float.lt(+m: Nat, +e: Nat, a: Word(Float.width(m, e)), b: Word(Float.width(m, e))) -> Bool:
  Float.order.is(Float.order(m, e, a, b), True{}, False{}, False{})

# fgt_N (spec 4.3.3)
def Float.gt(+m: Nat, +e: Nat, a: Word(Float.width(m, e)), b: Word(Float.width(m, e))) -> Bool:
  Float.order.is(Float.order(m, e, a, b), False{}, False{}, True{})

# fle_N (spec 4.3.3)
def Float.le(+m: Nat, +e: Nat, a: Word(Float.width(m, e)), b: Word(Float.width(m, e))) -> Bool:
  Float.order.is(Float.order(m, e, a, b), True{}, True{}, False{})

# fge_N (spec 4.3.3)
def Float.ge(+m: Nat, +e: Nat, a: Word(Float.width(m, e)), b: Word(Float.width(m, e))) -> Bool:
  Float.order.is(Float.order(m, e, a, b), False{}, True{}, True{})

# fmin_N or, when max holds, fmax_N (spec 4.3.3), by the order o of a and
# b: of two zeros, the negative one (the positive one)
def Float.minmax(
  +m: Nat, +e: Nat, max: Bool, o: Maybe<&2, Cmp>, +a: Word(Float.width(m, e)), +b: Word(Float.width(m, e))
) -> Float.Out<Float.width(m, e)>:
  match o:
    case None{}:
      Float.Out.nan{Float.Class.is_arithmetic(Nat.add(m, 1n), Float.classify(m, e, a))
        || Float.Class.is_arithmetic(Nat.add(m, 1n), Float.classify(m, e, b))}
    case Some{LT{}}:
      Float.Out.val{Bool.pick(Word(Float.width(m, e)), max, b, a)}
    case Some{GT{}}:
      Float.Out.val{Bool.pick(Word(Float.width(m, e)), max, a, b)}
    case Some{EQ{}}:
      Float.Out.val{Bool.pick(Word(Float.width(m, e)), Bool.xor(max, Sd.Word.msb(Float.width(m, e), a)), a, b)}

# fmin_N (spec 4.3.3)
def Float.min(+m: Nat, +e: Nat, +a: Word(Float.width(m, e)), +b: Word(Float.width(m, e))) -> Float.Out<Float.width(m, e)>:
  Float.minmax(m, e, False{}, Float.order(m, e, a, b), a, b)

# fmax_N (spec 4.3.3)
def Float.max(+m: Nat, +e: Nat, +a: Word(Float.width(m, e)), +b: Word(Float.width(m, e))) -> Float.Out<Float.width(m, e)>:
  Float.minmax(m, e, True{}, Float.order(m, e, a, b), a, b)

# fpmin_N (spec 4.3.3): b when b < a, else a, NaNs too
def Float.pmin(+m: Nat, +e: Nat, +a: Word(Float.width(m, e)), +b: Word(Float.width(m, e))) -> Word(Float.width(m, e)):
  Bool.pick(Word(Float.width(m, e)), Float.lt(m, e, b, a), b, a)

# fpmax_N (spec 4.3.3): b when a < b, else a, NaNs too
def Float.pmax(+m: Nat, +e: Nat, +a: Word(Float.width(m, e)), +b: Word(Float.width(m, e))) -> Word(Float.width(m, e)):
  Bool.pick(Word(Float.width(m, e)), Float.lt(m, e, a, b), b, a)

# Conversions
# -----------

def Float.to_int.fit(-n: Nat, +w: Nat, +s: Bool, lh: Word(n) & Word(w)) -> Float.Int<n>:
  (l, h) = lh
  Bool.pick(Float.Int<n>, Sd.Word.is_zero(w, h), Float.Int.of{s, l}, Float.Int.over{s})

# trunc(s * g * 2^q) against n bits, in n + w bits: g shifted left q bits,
# at most n (which leaves it at 2^n or more), or right -q bits
def Float.to_int.num(+n: Nat, +w: Nat, s: Bool, +g: Word(w), +q: U32) -> Float.Int<n>:
  Float.to_int.fit(n, w, s, Sd.Word.split(n, w, Bool.pick(Word(Nat.add(n, w)), U32.is_ge(q, Float.offset()),
      Sd.Word.shl_by(Nat.add(n, w), U32.to_nat(U32.min(U32.sub(q, Float.offset()), U32.from_nat(n))), Sd.Word.resize(w, Nat.add(n, w), g)),
      Sd.Word.resize(w, Nat.add(n, w), Sd.Word.shr_by(w, U32.to_nat(U32.min(U32.sub(Float.offset(), q), U32.from_nat(w))), g)))))

def Float.to_int.of(+n: Nat, +w: Nat, c: Float.Class<w>) -> Float.Int<n>:
  match c:
    case Float.Class.nan{_}:
      Float.Int.nan{}
    case Float.Class.inf{s}:
      Float.Int.over{s}
    case Float.Class.zero{s}:
      Float.Int.of{s, Word.zero(n)}
    case Float.Class.num{Float.Real{s, g, q}}:
      Float.to_int.num(n, w, s, g, q)

# trunc(a) (spec 4.3.4) against n bits
def Float.to_int(+m: Nat, +e: Nat, +n: Nat, a: Word(Float.width(m, e))) -> Float.Int<n>:
  Float.to_int.of(n, Nat.add(m, 1n), Float.classify(m, e, a))

def Float.trunc_u.of(+n: Nat, r: Float.Int<n>) -> Maybe<&2, Word(n)>:
  match r:
    case Float.Int.of{s, +mag}:
      Bool.pick(Maybe<&2, Word(n)>, s && Bool.not(Sd.Word.is_zero(n, mag)), None{}, Some{mag})
    case _:
      None{}

# trunc_u_{M,N} (spec 4.3.4): none (a trap) for a NaN, an infinity, or
# trunc(a) outside 0 to 2^n - 1
def Float.trunc_u(+m: Nat, +e: Nat, +n: Nat, a: Word(Float.width(m, e))) -> Maybe<&2, Word(n)>:
  Float.trunc_u.of(n, Float.to_int(m, e, n, a))

def Float.trunc_s.of(+n: Nat, r: Float.Int<n>) -> Maybe<&2, Word(n)>:
  match r:
    case Float.Int.of{False{}, +mag}:
      Bool.pick(Maybe<&2, Word(n)>, Sd.Word.msb(n, mag), None{}, Some{mag})
    case Float.Int.of{True{}, +mag}:
      Bool.pick(Maybe<&2, Word(n)>, Cmp.is_le(Word.cmp(n, mag, Sd.Word.top(n))),
        Some{Word.sub(n, Word.zero(n), mag)}, None{})
    case _:
      None{}

# trunc_s_{M,N} (spec 4.3.4): none (a trap) for a NaN, an infinity, or
# trunc(a) outside -2^(n-1) to 2^(n-1) - 1
def Float.trunc_s(+m: Nat, +e: Nat, +n: Nat, a: Word(Float.width(m, e))) -> Maybe<&2, Word(n)>:
  Float.trunc_s.of(n, Float.to_int(m, e, n, a))

def Float.trunc_sat_u.of(+n: Nat, r: Float.Int<n>) -> Word(n):
  match r:
    case Float.Int.nan{}:
      Word.zero(n)
    case Float.Int.over{s}:
      Bool.pick(Word(n), s, Word.zero(n), Word.not(n, Word.zero(n)))
    case Float.Int.of{s, mag}:
      Bool.pick(Word(n), s, Word.zero(n), mag)

# trunc_sat_u_{M,N} (spec 4.3.4): trunc(a) saturated to 0 to 2^n - 1; a
# NaN is 0
def Float.trunc_sat_u(+m: Nat, +e: Nat, +n: Nat, a: Word(Float.width(m, e))) -> Word(n):
  Float.trunc_sat_u.of(n, Float.to_int(m, e, n, a))

def Float.trunc_sat_s.of(+n: Nat, r: Float.Int<n>) -> Word(n):
  match r:
    case Float.Int.nan{}:
      Word.zero(n)
    case Float.Int.over{s}:
      Bool.pick(Word(n), s, Sd.Word.top(n), Word.not(n, Sd.Word.top(n)))
    case Float.Int.of{False{}, +mag}:
      Bool.pick(Word(n), Sd.Word.msb(n, mag), Word.not(n, Sd.Word.top(n)), mag)
    case Float.Int.of{True{}, +mag}:
      Bool.pick(Word(n), Cmp.is_le(Word.cmp(n, mag, Sd.Word.top(n))), Word.sub(n, Word.zero(n), mag), Sd.Word.top(n))

# trunc_sat_s_{M,N} (spec 4.3.4): trunc(a) saturated to -2^(n-1) to
# 2^(n-1) - 1; a NaN is 0
def Float.trunc_sat_s(+m: Nat, +e: Nat, +n: Nat, a: Word(Float.width(m, e))) -> Word(n):
  Float.trunc_sat_s.of(n, Float.to_int(m, e, n, a))

# convert_u_{M,N} (spec 4.3.4): ieee(i)
def Float.convert_u(+m: Nat, +e: Nat, +n: Nat, i: Word(n)) -> Word(Float.width(m, e)):
  Float.round(m, e, n, Float.Real{False{}, i, Float.offset()})

# convert_s_{M,N} (spec 4.3.4): ieee(signed(i))
def Float.convert_s(+m: Nat, +e: Nat, +n: Nat, +i: Word(n)) -> Word(Float.width(m, e)):
  Float.round(m, e, n, Float.Real{Sd.Word.msb(n, i),
    Bool.pick(Word(n), Sd.Word.msb(n, i), Word.sub(n, Word.zero(n), i), i), Float.offset()})

# promote_{M,N} and demote_{M,N} (spec 4.3.4), from the format m, e to
# m2, e2: the two have the same rules. A canonical NaN gives nans{} (a
# canonical NaN), another NaN any arithmetic NaN, and a number ieee of it
def Float.to_format(+m: Nat, +e: Nat, +m2: Nat, +e2: Nat, a: Word(Float.width(m, e))) -> Float.Out<Float.width(m2, e2)>:
  Float.Class.round(m2, e2, Nat.add(m, 1n), Float.classify(m, e, a))
