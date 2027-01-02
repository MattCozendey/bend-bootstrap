# Words of n bits as the low bits of longer ones
# ==============================================
#
# What a function on words gives for n bits are the low n bits of what it gives for more
# bits. So the instructions on 32 bits compute it.

import Base
import ../shared.bend as Sd
import ./kit.bend as K
import ./word.bend as W
import ./numop.bend as Q
import ./arith.bend as A

# Sizes
# -----

def cut.zero(m: Nat, n: Nat, h: K.Yes(Nat.is_le(n, m))) -> {Sd.Word.resize(m, n, Word.zero(m)) == Word.zero(n) : Word(n)}:
  match m n:
    case _ 0n:
      {==}
    case 0n 1n+(+p):
      K.ff({Sd.Word.resize(0n, 1n+p, Word.zero(0n)) == Word.zero(1n+p) : Word(1n+p)}, h)
    case 1n++q 1n++p:
      W.con.eq(p, False{}, Sd.Word.resize(q, p, Word.zero(q)), Word.zero(p), cut.zero(q, p, h))

# n bits as m bits, then k <= m of these
def cut.to(m: Nat, n: Nat, k: Nat, w: Word(n), h: K.Yes(Nat.is_le(k, m))) -> {Sd.Word.resize(m, k, Sd.Word.resize(n, m, w)) == Sd.Word.resize(n, k, w) : Word(k)}:
  match m n k w:
    case _ 0n 0n WNil{}:
      {==}
    case _ 1n+_ 0n WCon{_, _}:
      {==}
    case 0n +n0 1n+(+j) +w0:
      K.ff({Sd.Word.resize(0n, 1n+j, Sd.Word.resize(n0, 0n, w0)) == Sd.Word.resize(n0, 1n+j, w0) : Word(1n+j)}, h)
    case 1n++q 0n 1n++j WNil{}:
      cut.zero(1n+q, 1n+j, h)
    case 1n++q 1n++p 1n++j WCon{+b, +t}:
      W.con.eq(j, b, Sd.Word.resize(q, j, Sd.Word.resize(p, q, t)), Sd.Word.resize(p, j, t), cut.to(q, p, j, t, h))

def same(n: Nat, w: Word(n)) -> {Sd.Word.resize(n, n, w) == w : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+b, +t}:
      W.con.eq(p, b, Sd.Word.resize(p, p, t), t, same(p, t))

# n bits as m bits have these low bits
def back(+m: Nat, +n: Nat, +w: Word(n), h: K.Yes(Nat.is_le(n, m))) -> {Sd.Word.resize(m, n, Sd.Word.resize(n, m, w)) == w : Word(n)}:
  %same(n, w) : {Sd.Word.resize(m, n, Sd.Word.resize(n, m, w)) == _ : Word(n)}
  cut.to(m, n, n, w, h)

# Bits
# ----

def and(m: Nat, n: Nat, x: Word(m), y: Word(m), h: K.Yes(Nat.is_le(n, m))) -> {Sd.Word.resize(m, n, Word.and(m, x, y)) == Word.and(n, Sd.Word.resize(m, n, x), Sd.Word.resize(m, n, y)) : Word(n)}:
  match m n x y:
    case _ 0n _ _:
      {==}
    case 0n 1n+(+p) +x0 +y0:
      K.ff({Sd.Word.resize(0n, 1n+p, Word.and(0n, x0, y0)) == Word.and(1n+p, Sd.Word.resize(0n, 1n+p, x0), Sd.Word.resize(0n, 1n+p, y0)) : Word(1n+p)}, h)
    case 1n++q 1n++p WCon{+a, +s} WCon{+b, +t}:
      W.con.eq(p, Bool.and(a, b), Sd.Word.resize(q, p, Word.and(q, s, t)), Word.and(p, Sd.Word.resize(q, p, s), Sd.Word.resize(q, p, t)), and(q, p, s, t, h))

def or(m: Nat, n: Nat, x: Word(m), y: Word(m), h: K.Yes(Nat.is_le(n, m))) -> {Sd.Word.resize(m, n, Word.or(m, x, y)) == Word.or(n, Sd.Word.resize(m, n, x), Sd.Word.resize(m, n, y)) : Word(n)}:
  match m n x y:
    case _ 0n _ _:
      {==}
    case 0n 1n+(+p) +x0 +y0:
      K.ff({Sd.Word.resize(0n, 1n+p, Word.or(0n, x0, y0)) == Word.or(1n+p, Sd.Word.resize(0n, 1n+p, x0), Sd.Word.resize(0n, 1n+p, y0)) : Word(1n+p)}, h)
    case 1n++q 1n++p WCon{+a, +s} WCon{+b, +t}:
      W.con.eq(p, Bool.or(a, b), Sd.Word.resize(q, p, Word.or(q, s, t)), Word.or(p, Sd.Word.resize(q, p, s), Sd.Word.resize(q, p, t)), or(q, p, s, t, h))

def xor(m: Nat, n: Nat, x: Word(m), y: Word(m), h: K.Yes(Nat.is_le(n, m))) -> {Sd.Word.resize(m, n, Word.xor(m, x, y)) == Word.xor(n, Sd.Word.resize(m, n, x), Sd.Word.resize(m, n, y)) : Word(n)}:
  match m n x y:
    case _ 0n _ _:
      {==}
    case 0n 1n+(+p) +x0 +y0:
      K.ff({Sd.Word.resize(0n, 1n+p, Word.xor(0n, x0, y0)) == Word.xor(1n+p, Sd.Word.resize(0n, 1n+p, x0), Sd.Word.resize(0n, 1n+p, y0)) : Word(1n+p)}, h)
    case 1n++q 1n++p WCon{+a, +s} WCon{+b, +t}:
      W.con.eq(p, Bool.xor(a, b), Sd.Word.resize(q, p, Word.xor(q, s, t)), Word.xor(p, Sd.Word.resize(q, p, s), Sd.Word.resize(q, p, t)), xor(q, p, s, t, h))

def not(m: Nat, n: Nat, x: Word(m), h: K.Yes(Nat.is_le(n, m))) -> {Sd.Word.resize(m, n, Word.not(m, x)) == Word.not(n, Sd.Word.resize(m, n, x)) : Word(n)}:
  match m n x:
    case _ 0n _:
      {==}
    case 0n 1n+(+p) +x0:
      K.ff({Sd.Word.resize(0n, 1n+p, Word.not(0n, x0)) == Word.not(1n+p, Sd.Word.resize(0n, 1n+p, x0)) : Word(1n+p)}, h)
    case 1n++q 1n++p WCon{+a, +s}:
      W.con.eq(p, Bool.not(a), Sd.Word.resize(q, p, Word.not(q, s)), Word.not(p, Sd.Word.resize(q, p, s)), not(q, p, s, h))

def inc(m: Nat, n: Nat, x: Word(m), h: K.Yes(Nat.is_le(n, m))) -> {Sd.Word.resize(m, n, Word.inc(m, x)) == Word.inc(n, Sd.Word.resize(m, n, x)) : Word(n)}:
  match m n x:
    case _ 0n _:
      {==}
    case 0n 1n+(+p) +x0:
      K.ff({Sd.Word.resize(0n, 1n+p, Word.inc(0n, x0)) == Word.inc(1n+p, Sd.Word.resize(0n, 1n+p, x0)) : Word(1n+p)}, h)
    case 1n+_ 1n+_ WCon{False{}, _}:
      {==}
    case 1n++q 1n++p WCon{True{}, +s}:
      W.con.eq(p, False{}, Sd.Word.resize(q, p, Word.inc(q, s)), Word.inc(p, Sd.Word.resize(q, p, s)), inc(q, p, s, h))

def put(m: Nat, n: Nat, -c: Bool, x: Word(m), h: K.Yes(Nat.is_le(n, m))) -> {Sd.Word.resize(m, n, Word.shl.put(m, c, x)) == Word.shl.put(n, c, Sd.Word.resize(m, n, x)) : Word(n)}:
  match m n x:
    case _ 0n _:
      {==}
    case 0n 1n+(+p) +x0:
      K.ff({Sd.Word.resize(0n, 1n+p, Word.shl.put(0n, c, x0)) == Word.shl.put(1n+p, c, Sd.Word.resize(0n, 1n+p, x0)) : Word(1n+p)}, h)
    case 1n++q 1n++p WCon{+a, +s}:
      W.con.eq(p, c, Sd.Word.resize(q, p, Word.shl.put(q, a, s)), Word.shl.put(p, a, Sd.Word.resize(q, p, s)), put(q, p, a, s, h))

def shl(m: Nat, n: Nat, x: Word(m), h: K.Yes(Nat.is_le(n, m))) -> {Sd.Word.resize(m, n, Word.shl(m, x)) == Word.shl(n, Sd.Word.resize(m, n, x)) : Word(n)}:
  match m n x:
    case _ 0n _:
      {==}
    case 0n 1n+(+p) +x0:
      K.ff({Sd.Word.resize(0n, 1n+p, Word.shl(0n, x0)) == Word.shl(1n+p, Sd.Word.resize(0n, 1n+p, x0)) : Word(1n+p)}, h)
    case 1n++q 1n++p WCon{+a, +s}:
      W.con.eq(p, False{}, Sd.Word.resize(q, p, Word.shl.put(q, a, s)), Word.shl.put(p, a, Sd.Word.resize(q, p, s)), put(q, p, a, s, h))

# one bit more at the top: of a word that has 0 bits there
def shr.pad(q: Nat, p: Nat, x: Word(p), h: K.Yes(Nat.is_le(p, q))) -> {Sd.Word.resize(1n+q, 1n+p, Word.shr.pad(q, Sd.Word.resize(p, q, x))) == Word.shr.pad(p, x) : Word(1n+p)}:
  match q p x:
    case 0n 0n WNil{}:
      {==}
    case 1n++q0 0n WNil{}:
      %Equal.sym(Word(1n+q0), Word.shr.pad(q0, Word.zero(q0)), Word.zero(1n+q0), Q.pad1.zero(q0)) : {Sd.Word.resize(2n+q0, 1n, WCon{False{}, _}) == Word.shr.pad(0n, x) : Word(1n)}
      {==}
    case 0n 1n+(+p0) +x0:
      K.ff({Sd.Word.resize(1n, 2n+p0, Word.shr.pad(0n, Sd.Word.resize(1n+p0, 0n, x0))) == Word.shr.pad(1n+p0, x0) : Word(2n+p0)}, h)
    case 1n++q0 1n++p0 WCon{+a, +s}:
      W.con.eq(1n+p0, a, Sd.Word.resize(1n+q0, 1n+p0, Word.shr.pad(q0, Sd.Word.resize(p0, q0, s))), Word.shr.pad(p0, s), shr.pad(q0, p0, s, h))

def shr(m: Nat, n: Nat, x: Word(n), h: K.Yes(Nat.is_le(n, m))) -> {Sd.Word.resize(m, n, Word.shr(m, Sd.Word.resize(n, m, x))) == Word.shr(n, x) : Word(n)}:
  match m n x:
    case _ 0n _:
      {==}
    case 0n 1n+(+p) +x0:
      K.ff({Sd.Word.resize(0n, 1n+p, Word.shr(0n, Sd.Word.resize(1n+p, 0n, x0))) == Word.shr(1n+p, x0) : Word(1n+p)}, h)
    case 1n++q 1n++p WCon{_, +s}:
      shr.pad(q, p, s, h)

# Sums
# ----

def adc.con(-q: Nat, -p: Nat, -x: Word(q), -y: Word(q), -u: Word(p), -v: Word(p), -f: Bool, r: Bool & Bool, h: @+k: Bool -> {Sd.Word.resize(q, p, Word.adc(q, x, y, f, k)) == Word.adc(p, u, v, f, k) : Word(p)}) ->
  {Sd.Word.resize(1n+q, 1n+p, Word.adc.con(q, x, y, f, r)) == Word.adc.con(p, u, v, f, r) : Word(1n+p)}:
  match r:
    case (+s, +k):
      W.con.eq(p, s, Sd.Word.resize(q, p, Word.adc(q, x, y, f, k)), Word.adc(p, u, v, f, k), h(k))

def adc(m: Nat, n: Nat, x: Word(m), y: Word(m), f: Bool, c: Bool, h: K.Yes(Nat.is_le(n, m))) -> {Sd.Word.resize(m, n, Word.adc(m, x, y, f, c)) == Word.adc(n, Sd.Word.resize(m, n, x), Sd.Word.resize(m, n, y), f, c) : Word(n)}:
  match m n x y f:
    case _ 0n _ _ _:
      {==}
    case 0n 1n+(+p) +x0 +y0 +f0:
      K.ff({Sd.Word.resize(0n, 1n+p, Word.adc(0n, x0, y0, f0, c)) == Word.adc(1n+p, Sd.Word.resize(0n, 1n+p, x0), Sd.Word.resize(0n, 1n+p, y0), f0, c) : Word(1n+p)}, h)
    case 1n++q 1n++p WCon{+a, +s} WCon{+b, +t} False{}:
      adc.con(q, p, s, t, Sd.Word.resize(q, p, s), Sd.Word.resize(q, p, t), f, Bool.full_add(a, b, c), k => adc(q, p, s, t, f, k, h))
    case 1n++q 1n++p WCon{+a, +s} WCon{+b, +t} True{}:
      adc.con(q, p, s, t, Sd.Word.resize(q, p, s), Sd.Word.resize(q, p, t), f, Bool.full_add(a, Bool.not(b), c), k => adc(q, p, s, t, f, k, h))

# Products
# --------

# the n bits of a product need the low n bits of b and of the sum c only
def mul.cut(+m: Nat, +n: Nat, k: Nat, a: Word(k), +b: Word(m), +c: Word(m), +h: K.Yes(Nat.is_le(n, m))) ->
  {Sd.Word.resize(m, n, Word.mul.go(m, k, a, b, c)) == Word.mul.go(n, k, a, Sd.Word.resize(m, n, b), Sd.Word.resize(m, n, c)) : Word(n)}:
  match k a:
    case 0n _:
      {==}
    case 1n++j WCon{False{}, +s}:
      %shl(m, n, b, h) : {Sd.Word.resize(m, n, Word.mul.go(m, j, s, Word.shl(m, b), c)) == Word.mul.go(n, j, s, _, Sd.Word.resize(m, n, c)) : Word(n)}
      mul.cut(m, n, j, s, Word.shl(m, b), c, h)
    case 1n++j WCon{True{}, +s}:
      -t1 = Sd.Word.resize(m, n, Word.mul.go(m, j, s, Word.shl(m, b), Word.add(m, c, b)))
      %shl(m, n, b, h) : {t1 == Word.mul.go(n, j, s, _, Word.add(n, Sd.Word.resize(m, n, c), Sd.Word.resize(m, n, b))) : Word(n)}
      %adc(m, n, c, b, False{}, False{}, h) : {t1 == Word.mul.go(n, j, s, Sd.Word.resize(m, n, Word.shl(m, b)), _) : Word(n)}
      mul.cut(m, n, j, s, Word.shl(m, b), Word.add(m, c, b), h)

def mul.zero(-n: Nat, m: Nat, -b: Word(n), -c: Word(n)) -> {Word.mul.go(n, m, Word.zero(m), b, c) == c : Word(n)}:
  match m:
    case 0n:
      {==}
    case 1n++q:
      mul.zero(n, q, Word.shl(n, b), c)

# 0 bits at the top of a add nothing
def mul.pad(-n: Nat, m: Nat, k: Nat, a: Word(k), -b: Word(n), -c: Word(n), h: K.Yes(Nat.is_le(k, m))) -> {Word.mul.go(n, m, Sd.Word.resize(k, m, a), b, c) == Word.mul.go(n, k, a, b, c) : Word(n)}:
  match m k a:
    case 0n 0n WNil{}:
      {==}
    case 1n++q 0n WNil{}:
      mul.zero(n, 1n+q, b, c)
    case 0n 1n+(+j) +a0:
      K.ff({Word.mul.go(n, 0n, Sd.Word.resize(1n+j, 0n, a0), b, c) == Word.mul.go(n, 1n+j, a0, b, c) : Word(n)}, h)
    case 1n++q 1n++j WCon{False{}, +s}:
      mul.pad(n, q, j, s, Word.shl(n, b), c, h)
    case 1n++q 1n++j WCon{True{}, +s}:
      mul.pad(n, q, j, s, Word.shl(n, b), Word.add(n, c, b), h)

# With n bits to start from
# -------------------------
# a function f on m bits that keeps the low n bits, as g does
def of1(+m: Nat, +n: Nat, -f: Word(m) -> Word(m), -g: Word(n) -> Word(n), +v: Word(n), +h: K.Yes(Nat.is_le(n, m)),
  e: {Sd.Word.resize(m, n, f(Sd.Word.resize(n, m, v))) == g(Sd.Word.resize(m, n, Sd.Word.resize(n, m, v))) : Word(n)}) -> {Sd.Word.resize(m, n, f(Sd.Word.resize(n, m, v))) == g(v) : Word(n)}:
  %back(m, n, v, h) : {Sd.Word.resize(m, n, f(Sd.Word.resize(n, m, v))) == g(_) : Word(n)}
  e

def of2(+m: Nat, +n: Nat, -f: Word(m) -> Word(m) -> Word(m), -g: Word(n) -> Word(n) -> Word(n), +v: Word(n), +w: Word(n), +h: K.Yes(Nat.is_le(n, m)),
  e: {Sd.Word.resize(m, n, f(Sd.Word.resize(n, m, v))(Sd.Word.resize(n, m, w))) == g(Sd.Word.resize(m, n, Sd.Word.resize(n, m, v)))(Sd.Word.resize(m, n, Sd.Word.resize(n, m, w))) : Word(n)}) ->
  {Sd.Word.resize(m, n, f(Sd.Word.resize(n, m, v))(Sd.Word.resize(n, m, w))) == g(v)(w) : Word(n)}:
  -t1 = Sd.Word.resize(m, n, f(Sd.Word.resize(n, m, v))(Sd.Word.resize(n, m, w)))
  %back(m, n, v, h) : {t1 == g(_)(w) : Word(n)}
  %back(m, n, w, h) : {t1 == g(Sd.Word.resize(m, n, Sd.Word.resize(n, m, v)))(_) : Word(n)}
  e

def add.of(+m: Nat, +n: Nat, +v: Word(n), +w: Word(n), +h: K.Yes(Nat.is_le(n, m))) -> {Sd.Word.resize(m, n, Word.add(m, Sd.Word.resize(n, m, v), Sd.Word.resize(n, m, w))) == Word.add(n, v, w) : Word(n)}:
  of2(m, n, x => y => Word.add(m, x, y), x => y => Word.add(n, x, y), v, w, h, adc(m, n, Sd.Word.resize(n, m, v), Sd.Word.resize(n, m, w), False{}, False{}, h))

def sub.of(+m: Nat, +n: Nat, +v: Word(n), +w: Word(n), +h: K.Yes(Nat.is_le(n, m))) -> {Sd.Word.resize(m, n, Word.sub(m, Sd.Word.resize(n, m, v), Sd.Word.resize(n, m, w))) == Word.sub(n, v, w) : Word(n)}:
  of2(m, n, x => y => Word.sub(m, x, y), x => y => Word.sub(n, x, y), v, w, h, adc(m, n, Sd.Word.resize(n, m, v), Sd.Word.resize(n, m, w), True{}, True{}, h))

def mul.of(+m: Nat, +n: Nat, +v: Word(n), +w: Word(n), +h: K.Yes(Nat.is_le(n, m))) -> {Sd.Word.resize(m, n, Word.mul(m, Sd.Word.resize(n, m, v), Sd.Word.resize(n, m, w))) == Word.mul(n, v, w) : Word(n)}:
  +t2 = Sd.Word.resize(n, m, w)
  -t1 = Sd.Word.resize(m, n, Word.mul(m, Sd.Word.resize(n, m, v), t2))
  %back(m, n, w, h) : {t1 == Word.mul.go(n, n, v, _, Word.zero(n)) : Word(n)}
  %cut.zero(m, n, h) : {t1 == Word.mul.go(n, n, v, Sd.Word.resize(m, n, t2), _) : Word(n)}
  %mul.pad(n, m, n, v, Sd.Word.resize(m, n, t2), Sd.Word.resize(m, n, Word.zero(m)), h) : {t1 == _ : Word(n)}
  mul.cut(m, n, m, Sd.Word.resize(n, m, v), t2, Word.zero(m), h)
