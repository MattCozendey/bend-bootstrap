# Facts about Wasm: sums and products of numbers
# ==============================================
#
# Numbers of 32 bits, in 32 bits and in 64: when their sum or product has more
# than 32 bits, and how the high half shows it.

import Base
import ../../../Shared/shared.bend as Sd
import ./kit.bend as K
import ./word.bend as W
import ./half.bend as H
import ./num.bend as N
import ./numop.bend as Q
import ./access.bend as A

# the number n in 32 bits
def U(n: Nat) -> U32:
  U32.from_nat(n)

# The high half
# -------------

def zero.eq(x: U32, h: {U32.is_zero(x) == True{} : Bool}) -> {x == 0 : U32}:
  match x:
    case U32{+w}:
      Equal.cong(Word(32n), U32, v => U32{v}, w, Word.zero(32n), W.eq.word(32n, w, Word.zero(32n), W.is_eq.cmp(Word.cmp(32n, w, Word.zero(32n)), h)))

# a number of 64 bits whose high half is 0 has 32 bits
def hi.zero.fits(+n: Nat, +h: {N.fits(64n, n) == True{} : Bool}, e: {H.hi(N.from(64n, n)) == 0 : U32}) -> {N.fits(32n, n) == True{} : Bool}:
  +w = N.from(64n, n)
  N.eq.fits(32n, n,
    (%N.low(n, 32n, 32n) : {N.to(32n, _) == n : Nat};
     %N.to.pad(32n, 32n, H.bits(H.lo(w))) : {_ == n : Nat};
     %Equal.sym(Word(64n), Sd.Word.pad(32n, 32n, H.bits(H.lo(w))), H.W64(0, H.lo(w)), H.extend_u(H.lo(w))) : {N.to(64n, _) == n : Nat};
     %e : {N.to(64n, H.W64(_, H.lo(w))) == n : Nat};
     %Equal.sym(Word(64n), H.W64(H.hi(w), H.lo(w)), w, H.eta(w)) : {N.to(64n, _) == n : Nat};
     N.fits.eq(64n, n, h)
     : {N.to(32n, N.from(32n, n)) == n : Nat}))

def hi.zero.no(+n: Nat, +h: {N.fits(64n, n) == True{} : Bool}, +g: {N.fits(32n, n) == False{} : Bool}, c: Bool, e: {U32.is_zero(H.hi(N.from(64n, n))) == c : Bool}) -> {c == False{} : Bool}:
  match c:
    case False{}:
      {==}
    case True{}:
      K.ft({True{} == False{} : Bool}, Equal.trans(Bool, True{}, N.fits(32n, n), False{}, Equal.sym(Bool, N.fits(32n, n), True{}, hi.zero.fits(n, h, zero.eq(H.hi(N.from(64n, n)), e))), g))

def hi.zero.of(+n: Nat, +h: {N.fits(64n, n) == True{} : Bool}, b: Bool, +e: {N.fits(32n, n) == b : Bool}) -> {U32.is_zero(H.hi(N.from(64n, n))) == b : Bool}:
  match b:
    case True{}:
      %Q.wide(n, e) : {U32.is_zero(H.hi(_)) == True{} : Bool}
      %Equal.sym(U32, H.hi(H.W64(0, U(n))), 0, H.hi.of(0, U(n))) : {U32.is_zero(_) == True{} : Bool}
      {==}
    case False{}:
      hi.zero.no(n, h, e, U32.is_zero(H.hi(N.from(64n, n))), {==})

# whether a number of 64 bits has 32: its high half is 0
def hi.zero(+n: Nat, +h: {N.fits(64n, n) == True{} : Bool}) -> {U32.is_zero(H.hi(N.from(64n, n))) == N.fits(32n, n) : Bool}:
  hi.zero.of(n, h, N.fits(32n, n), {==})

# Sums
# ----

def fits.sum.of(+a: Nat, +b: Nat, +w: Nat, +ha: {N.fits(w, a) == True{} : Bool}, +hb: {N.fits(w, b) == True{} : Bool}, c: Bool, +e: {Nat.is_lt(a, b) == c : Bool}) -> {N.fits(1n+w, Nat.add(a, b)) == True{} : Bool}:
  match c:
    case True{}:
      N.fits.le(1n+w, Nat.add(a, b), Nat.double(b),
        (%Equal.sym(Nat, Nat.double(b), Nat.add(b, b), Q.twice(b)) : {Nat.is_le(Nat.add(a, b), _) == True{} : Bool};
         %K.add.comm(b, a) : {Nat.is_le(_, Nat.add(b, b)) == True{} : Bool};
         K.le.mono(b, a, b, K.le.trans(a, 1n+a, b, K.le.succ(a, a, K.le.refl(a)), K.lt.le(a, b, e)))
         : {Nat.is_le(Nat.add(a, b), Nat.double(b)) == True{} : Bool}),
        Q.fits.double(b, w, hb))
    case False{}:
      N.fits.le(1n+w, Nat.add(a, b), Nat.double(a),
        (%Equal.sym(Nat, Nat.double(a), Nat.add(a, a), Q.twice(a)) : {Nat.is_le(Nat.add(a, b), _) == True{} : Bool};
         K.le.mono(a, b, a, K.lt.not(a, b, e))
         : {Nat.is_le(Nat.add(a, b), Nat.double(a)) == True{} : Bool}),
        Q.fits.double(a, w, ha))

# a sum has one bit more
def fits.sum(+a: Nat, +b: Nat, +w: Nat, +ha: {N.fits(w, a) == True{} : Bool}, +hb: {N.fits(w, b) == True{} : Bool}) -> {N.fits(1n+w, Nat.add(a, b)) == True{} : Bool}:
  fits.sum.of(a, b, w, ha, hb, Nat.is_lt(a, b), {==})

def fits.sum64(+a: Nat, +b: Nat, +ha: {N.fits(32n, a) == True{} : Bool}, +hb: {N.fits(32n, b) == True{} : Bool}) -> {N.fits(64n, Nat.add(a, b)) == True{} : Bool}:
  N.fits.more(33n, 31n, Nat.add(a, b), fits.sum(a, b, 32n, ha, hb))

# in 64 bits
def sum64(+a: Nat, +b: Nat, +ha: {N.fits(32n, a) == True{} : Bool}, +hb: {N.fits(32n, b) == True{} : Bool}) ->
  {H.W64(H.plus(0, 0, H.carry(U(a), U(b))), U32.add(U(a), U(b))) == N.from(64n, Nat.add(a, b)) : Word(64n)}:
  %H.add(0, U(a), 0, U(b)) : {_ == N.from(64n, Nat.add(a, b)) : Word(64n)}
  %Equal.sym(Word(64n), H.W64(0, U(a)), N.from(64n, a), Q.wide(a, ha)) : {Word.add(64n, _, H.W64(0, U(b))) == N.from(64n, Nat.add(a, b)) : Word(64n)}
  %Equal.sym(Word(64n), H.W64(0, U(b)), N.from(64n, b), Q.wide(b, hb)) : {Word.add(64n, N.from(64n, a), _) == N.from(64n, Nat.add(a, b)) : Word(64n)}
  N.add(a, b, 64n)

def carry.hi(c: Bool) -> {U32.is_zero(H.plus(0, 0, c)) == Bool.not(c) : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def not.not(a: Bool) -> {Bool.not(Bool.not(a)) == a : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

# a sum carries when it has more than 32 bits
def carry(+a: Nat, +b: Nat, +ha: {N.fits(32n, a) == True{} : Bool}, +hb: {N.fits(32n, b) == True{} : Bool}) -> {H.carry(U(a), U(b)) == Bool.not(N.fits(32n, Nat.add(a, b))) : Bool}:
  +c = H.carry(U(a), U(b))
  %hi.zero(Nat.add(a, b), fits.sum64(a, b, ha, hb)) : {c == Bool.not(_) : Bool}
  %sum64(a, b, ha, hb) : {c == Bool.not(U32.is_zero(H.hi(_))) : Bool}
  %Equal.sym(U32, H.hi(H.W64(H.plus(0, 0, c), U32.add(U(a), U(b)))), H.plus(0, 0, c), H.hi.of(H.plus(0, 0, c), U32.add(U(a), U(b)))) : {c == Bool.not(U32.is_zero(_)) : Bool}
  %Equal.sym(Bool, U32.is_zero(H.plus(0, 0, c)), Bool.not(c), carry.hi(c)) : {c == Bool.not(_) : Bool}
  Equal.sym(Bool, Bool.not(Bool.not(c)), c, not.not(c))

# the sum of two numbers in 32 bits, without what passes them
def add(+a: Nat, +b: Nat) -> {U32.add(U(a), U(b)) == U(Nat.add(a, b)) : U32}:
  %Equal.sym(U32, U(a), U32{N.from(32n, a)}, N.u32.from(a)) : {U32.add(_, U(b)) == U(Nat.add(a, b)) : U32}
  %Equal.sym(U32, U(b), U32{N.from(32n, b)}, N.u32.from(b)) : {U32.add(U32{N.from(32n, a)}, _) == U(Nat.add(a, b)) : U32}
  %Equal.sym(U32, U(Nat.add(a, b)), U32{N.from(32n, Nat.add(a, b))}, N.u32.from(Nat.add(a, b))) : {U32.add(U32{N.from(32n, a)}, U32{N.from(32n, b)}) == _ : U32}
  Equal.cong(Word(32n), U32, w => U32{w}, Word.add(32n, N.from(32n, a), N.from(32n, b)), N.from(32n, Nat.add(a, b)), N.add(a, b, 32n))

def sub(+a: Nat, +b: Nat, +h: {Nat.is_le(b, a) == True{} : Bool}) -> {U32.sub(U(a), U(b)) == U(Nat.sub(a, b)) : U32}:
  %Equal.sym(U32, U(a), U32{N.from(32n, a)}, N.u32.from(a)) : {U32.sub(_, U(b)) == U(Nat.sub(a, b)) : U32}
  %Equal.sym(U32, U(b), U32{N.from(32n, b)}, N.u32.from(b)) : {U32.sub(U32{N.from(32n, a)}, _) == U(Nat.sub(a, b)) : U32}
  %Equal.sym(U32, U(Nat.sub(a, b)), U32{N.from(32n, Nat.sub(a, b))}, N.u32.from(Nat.sub(a, b))) : {U32.sub(U32{N.from(32n, a)}, U32{N.from(32n, b)}) == _ : U32}
  Equal.cong(Word(32n), U32, w => U32{w}, Word.sub(32n, N.from(32n, a), N.from(32n, b)), N.from(32n, Nat.sub(a, b)), N.sub.le(a, b, 32n, h))

def cmp(+a: Nat, +b: Nat, +ha: {N.fits(32n, a) == True{} : Bool}, +hb: {N.fits(32n, b) == True{} : Bool}) -> {U32.cmp(U(a), U(b)) == Nat.cmp(a, b) : Cmp}:
  %Equal.sym(U32, U(a), U32{N.from(32n, a)}, N.u32.from(a)) : {U32.cmp(_, U(b)) == Nat.cmp(a, b) : Cmp}
  %Equal.sym(U32, U(b), U32{N.from(32n, b)}, N.u32.from(b)) : {U32.cmp(U32{N.from(32n, a)}, _) == Nat.cmp(a, b) : Cmp}
  Q.cmp(32n, a, b, ha, hb)

# Overflow
# --------

# a + b + c, less b: it borrows when the sum did not carry
def back(w: Nat, a: Word(w), b: Word(w), c: Bool) -> {W.out(w, Word.adc(w, a, b, False{}, c), b, True{}, Bool.not(c)) == Bool.not(W.out(w, a, b, False{}, c)) : Bool}:
  match w a b c:
    case 0n WNil{} WNil{} _:
      {==}
    case 1n+p WCon{False{}, t} WCon{False{}, u} False{}:
      back(p, t, u, False{})
    case 1n+p WCon{False{}, t} WCon{False{}, u} True{}:
      back(p, t, u, False{})
    case 1n+p WCon{False{}, t} WCon{True{}, u} False{}:
      back(p, t, u, False{})
    case 1n+p WCon{False{}, t} WCon{True{}, u} True{}:
      back(p, t, u, True{})
    case 1n+p WCon{True{}, t} WCon{False{}, u} False{}:
      back(p, t, u, False{})
    case 1n+p WCon{True{}, t} WCon{False{}, u} True{}:
      back(p, t, u, True{})
    case 1n+p WCon{True{}, t} WCon{True{}, u} False{}:
      back(p, t, u, True{})
    case 1n+p WCon{True{}, t} WCon{True{}, u} True{}:
      back(p, t, u, True{})

# a sum that is less than b did carry
def over(a: U32, b: U32) -> {U32.is_ge(U32.add(a, b), b) == Bool.not(H.carry(a, b)) : Bool}:
  match a b:
    case U32{+x} U32{+y}:
      %H.no_borrow(U32{Word.add(32n, x, y)}, U32{y}) : {_ == Bool.not(H.carry(U32{x}, U32{y})) : Bool}
      back(32n, x, y, False{})

# Products
# --------

def mul.even(p: Nat, +x: Nat) -> {Nat.mul(Nat.double(p), x) == Nat.double(Nat.mul(p, x)) : Nat}:
  match p:
    case 0n:
      {==}
    case 1n++q:
      %Equal.sym(Nat, Nat.double(Nat.add(x, Nat.mul(q, x))), Nat.add(Nat.double(x), Nat.double(Nat.mul(q, x))), A.double.add(x, Nat.mul(q, x))) : {Nat.add(x, Nat.add(x, Nat.mul(Nat.double(q), x))) == _ : Nat}
      %Equal.sym(Nat, Nat.double(x), Nat.add(x, x), Q.twice(x)) : {Nat.add(x, Nat.add(x, Nat.mul(Nat.double(q), x))) == Nat.add(_, Nat.double(Nat.mul(q, x))) : Nat}
      %mul.even(q, x) : {Nat.add(x, Nat.add(x, Nat.mul(Nat.double(q), x))) == Nat.add(Nat.add(x, x), _) : Nat}
      Equal.sym(Nat, Nat.add(Nat.add(x, x), Nat.mul(Nat.double(q), x)), Nat.add(x, Nat.add(x, Nat.mul(Nat.double(q), x))), K.add.assoc(x, x, Nat.mul(Nat.double(q), x)))

# a bit of the first number moves to the second
def mul.move(+p: Nat, +x: Nat) -> {Nat.mul(p, Nat.double(x)) == Nat.mul(Nat.double(p), x) : Nat}:
  Equal.trans(Nat, Nat.mul(p, Nat.double(x)), Nat.double(Nat.mul(p, x)), Nat.mul(Nat.double(p), x), A.mul.double(p, x), Equal.sym(Nat, Nat.mul(Nat.double(p), x), Nat.double(Nat.mul(p, x)), mul.even(p, x)))

def mul.sum(+y: Nat, +a: Nat, +s: Nat) -> {Nat.add(Nat.add(y, a), s) == Nat.add(a, Nat.add(s, y)) : Nat}:
  %K.add.comm(a, y) : {Nat.add(_, s) == Nat.add(a, Nat.add(s, y)) : Nat}
  %K.add.comm(y, s) : {Nat.add(Nat.add(a, y), s) == Nat.add(a, _) : Nat}
  K.add.assoc(a, y, s)

def mul.go(m: Nat, a: Word(m), +w: Nat, +y: Nat, +s: Nat) -> {Word.mul.go(w, m, a, N.from(w, y), N.from(w, s)) == N.from(w, Nat.add(Nat.mul(N.to(m, a), y), s)) : Word(w)}:
  match m a:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      %Equal.sym(Word(w), Word.shl(w, N.from(w, y)), N.from(w, Nat.double(y)), Q.shl.one(w, y)) : {Word.mul.go(w, p, t, _, N.from(w, s)) == N.from(w, Nat.add(Nat.mul(Nat.double(N.to(p, t)), y), s)) : Word(w)}
      %mul.move(N.to(p, t), y) : {Word.mul.go(w, p, t, N.from(w, Nat.double(y)), N.from(w, s)) == N.from(w, Nat.add(_, s)) : Word(w)}
      mul.go(p, t, w, Nat.double(y), s)
    case 1n++p WCon{True{}, +t}:
      %Equal.sym(Word(w), Word.shl(w, N.from(w, y)), N.from(w, Nat.double(y)), Q.shl.one(w, y)) :
        {Word.mul.go(w, p, t, _, Word.add(w, N.from(w, s), N.from(w, y))) == N.from(w, Nat.add(Nat.add(y, Nat.mul(Nat.double(N.to(p, t)), y)), s)) : Word(w)}
      %Equal.sym(Word(w), Word.add(w, N.from(w, s), N.from(w, y)), N.from(w, Nat.add(s, y)), N.add(s, y, w)) :
        {Word.mul.go(w, p, t, N.from(w, Nat.double(y)), _) == N.from(w, Nat.add(Nat.add(y, Nat.mul(Nat.double(N.to(p, t)), y)), s)) : Word(w)}
      %mul.move(N.to(p, t), y) :
        {Word.mul.go(w, p, t, N.from(w, Nat.double(y)), N.from(w, Nat.add(s, y))) == N.from(w, Nat.add(Nat.add(y, _), s)) : Word(w)}
      %Equal.sym(Nat, Nat.add(Nat.add(y, Nat.mul(N.to(p, t), Nat.double(y))), s), Nat.add(Nat.mul(N.to(p, t), Nat.double(y)), Nat.add(s, y)), mul.sum(y, Nat.mul(N.to(p, t), Nat.double(y)), s)) :
        {Word.mul.go(w, p, t, N.from(w, Nat.double(y)), N.from(w, Nat.add(s, y))) == N.from(w, _) : Word(w)}
      mul.go(p, t, w, Nat.double(y), Nat.add(s, y))

# the product of two numbers in w bits, without what passes them
def mul(+w: Nat, +x: Nat, +y: Nat, +h: {N.fits(w, x) == True{} : Bool}) -> {Word.mul(w, N.from(w, x), N.from(w, y)) == N.from(w, Nat.mul(x, y)) : Word(w)}:
  Equal.trans(Word(w), Word.mul(w, N.from(w, x), N.from(w, y)), N.from(w, Nat.add(Nat.mul(N.to(w, N.from(w, x)), y), 0n)), N.from(w, Nat.mul(x, y)),
    mul.go(w, N.from(w, x), w, y, 0n),
    (%Equal.sym(Nat, Nat.add(Nat.mul(N.to(w, N.from(w, x)), y), 0n), Nat.mul(N.to(w, N.from(w, x)), y), K.add.zero(Nat.mul(N.to(w, N.from(w, x)), y))) : {N.from(w, _) == N.from(w, Nat.mul(x, y)) : Word(w)};
     %Equal.sym(Nat, N.to(w, N.from(w, x)), x, N.fits.eq(w, x, h)) : {N.from(w, Nat.mul(_, y)) == N.from(w, Nat.mul(x, y)) : Word(w)};
     {==}
     : {N.from(w, Nat.add(Nat.mul(N.to(w, N.from(w, x)), y), 0n)) == N.from(w, Nat.mul(x, y)) : Word(w)}))

def mul.up(b: Bool, +h: Nat, +y: Nat) -> {Nat.is_le(Nat.mul(1n+Q.bit(b, h), y), Nat.double(Nat.mul(1n+h, y))) == True{} : Bool}:
  match b:
    case True{}:
      %mul.even(1n+h, y) : {Nat.is_le(Nat.mul(2n+Nat.double(h), y), _) == True{} : Bool}
      K.le.refl(Nat.mul(2n+Nat.double(h), y))
    case False{}:
      %mul.even(1n+h, y) : {Nat.is_le(Nat.mul(1n+Nat.double(h), y), _) == True{} : Bool}
      %K.add.comm(Nat.mul(1n+Nat.double(h), y), y) : {Nat.is_le(Nat.mul(1n+Nat.double(h), y), _) == True{} : Bool}
      K.le.add(Nat.mul(1n+Nat.double(h), y), y)

# x has a bits: (x + 1) y is at most 2^a y
def mul.le(a: Nat, +x: Nat, +y: Nat, +h: {N.fits(a, x) == True{} : Bool}) -> {Nat.is_le(Nat.mul(1n+x, y), Q.times2(a, y)) == True{} : Bool}:
  match a:
    case 0n:
      %N.fits.eq(0n, x, h) : {Nat.is_le(Nat.mul(1n+_, y), y) == True{} : Bool}
      %Equal.sym(Nat, Nat.add(y, 0n), y, K.add.zero(y)) : {Nat.is_le(_, y) == True{} : Bool}
      K.le.refl(y)
    case 1n++p:
      %Q.halves(x) : {Nat.is_le(Nat.mul(1n+_, y), Q.times2(1n+p, y)) == True{} : Bool}
      %Q.times2.out(p, y) : {Nat.is_le(Nat.mul(1n+Q.bit(Q.odd(x), Q.half(x)), y), _) == True{} : Bool}
      K.le.trans(Nat.mul(1n+Q.bit(Q.odd(x), Q.half(x)), y), Nat.double(Nat.mul(1n+Q.half(x), y)), Nat.double(Q.times2(p, y)),
        mul.up(Q.odd(x), Q.half(x), y), A.times2.le(1n, Nat.mul(1n+Q.half(x), y), Q.times2(p, y), mul.le(p, Q.half(x), y, Q.fits.half(x, p, h))))

# a product has as many bits as both numbers
def fits.mul(+a: Nat, +b: Nat, +x: Nat, +y: Nat, +hx: {N.fits(a, x) == True{} : Bool}, +hy: {N.fits(b, y) == True{} : Bool}) -> {N.fits(Nat.add(a, b), Nat.mul(x, y)) == True{} : Bool}:
  N.fits.part(y, Nat.add(a, b), Nat.mul(x, y), N.fits.le(Nat.add(a, b), Nat.mul(1n+x, y), Q.times2(a, y), mul.le(a, x, y, hx), A.fits.times2(a, b, y, hy)))

# of two numbers of 32 bits, in 64 bits
def mul64(+a: Nat, +b: Nat, +ha: {N.fits(32n, a) == True{} : Bool}, +hb: {N.fits(32n, b) == True{} : Bool}) ->
  {Word.mul(64n, H.W64(0, U(a)), H.W64(0, U(b))) == N.from(64n, Nat.mul(a, b)) : Word(64n)}:
  %Equal.sym(Word(64n), H.W64(0, U(a)), N.from(64n, a), Q.wide(a, ha)) : {Word.mul(64n, _, H.W64(0, U(b))) == N.from(64n, Nat.mul(a, b)) : Word(64n)}
  %Equal.sym(Word(64n), H.W64(0, U(b)), N.from(64n, b), Q.wide(b, hb)) : {Word.mul(64n, N.from(64n, a), _) == N.from(64n, Nat.mul(a, b)) : Word(64n)}
  mul(64n, a, b, N.fits.more(32n, 32n, a, ha))
