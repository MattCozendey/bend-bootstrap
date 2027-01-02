# Facts about Wasm: sums and products of numbers
# ==============================================
#
# Numbers of 32 bits, in 32 bits and in 64: when their sum or product has more
# than 32 bits, and how the high half shows it.

import Base
import ../shared.bend as Sd
import ./kit.bend as K
import ./word.bend as W
import ./half.bend as H
import ./num.bend as N
import ./numop.bend as Q
import ./double.bend as Dou
import ./split.bend as By
import ./lin.bend as L
import ../../Compiler/Wasm/Link/impl.bend as Im

# the number n in 32 bits
def U(n: Nat) -> U32:
  U32.from_nat(n)

def leaf.funcs(n: Nat, t: Im.Pages, a: Nat, y: Im.Layout, deep: Nat) -> Im.Pages:
  Im.Pages.leaf(n, Im.Pages.funcs(t), U(a), y, deep)


# The high half
# -------------

# whether a number of 64 bits has 32: its high half is 0
def hi.zero(+n: Nat, +h: K.Yes(N.fits(64n, n))) -> {U32.is_zero(H.hi(N.from(64n, n))) == N.fits(32n, n) : Bool}:
  By.bool.of(N.fits(32n, n), b => {U32.is_zero(H.hi(N.from(64n, n))) == b : Bool}, +e => (%Q.wide(n, e) : K.Yes(U32.is_zero(H.hi(_))); %Equal.sym(U32, H.hi(H.W64(0, U(n))), 0, H.hi.of(0, U(n))) : K.Yes(U32.is_zero(_)); {==}), e => By.bool.of(U32.is_zero(H.hi(N.from(64n, n))), c => K.No(c), e2 => K.ft(K.No(True{}), (%e : {True{} == _ : Bool}; Equal.sym(Bool, N.fits(32n, n), True{}, (+w = N.from(64n, n); N.eq.fits(32n, n, (%N.low(n, 32n, 32n) : {N.to(32n, _) == n : Nat}; %N.to.pad(32n, 32n, H.bits(H.lo(w))) : {_ == n : Nat}; %Equal.sym(Word(64n), Sd.Word.pad(32n, 32n, H.bits(H.lo(w))), H.W64(0, H.lo(w)), H.extend_u(H.lo(w))) : {N.to(64n, _) == n : Nat}; %Q.eq.of(H.hi(N.from(64n, n)), 0, e2) : {N.to(64n, H.W64(_, H.lo(w))) == n : Nat}; %Equal.sym(Word(64n), H.W64(H.hi(w), H.lo(w)), w, H.eta(w)) : {N.to(64n, _) == n : Nat}; N.fits.eq(64n, n, h) : {N.to(32n, N.from(32n, n)) == n : Nat})))))), e2 => {==}))

# a sum has one bit more
def fits.sum(+a: Nat, +b: Nat, +w: Nat, +ha: K.Yes(N.fits(w, a)), +hb: K.Yes(N.fits(w, b))) -> K.Yes(N.fits(1n+w, Nat.add(a, b))):
  By.bool.of(Nat.is_lt(a, b), c => K.Yes(N.fits(1n+w, Nat.add(a, b))), +e => N.fits.le(1n+w, Nat.add(a, b), Nat.double(b), (%Equal.sym(Nat, Nat.double(b), Nat.add(b, b), Q.twice(b)) : K.Yes(Nat.is_le(Nat.add(a, b), _)); %K.add.comm(b, a) : K.Yes(Nat.is_le(_, Nat.add(b, b))); K.le.mono(b, a, b, K.le.trans(a, 1n+a, b, K.le.succ(a, a, K.le.refl(a)), K.lt.le(a, b, e))) : K.Yes(Nat.is_le(Nat.add(a, b), Nat.double(b)))), Q.fits.double(b, w, hb)), e => N.fits.le(1n+w, Nat.add(a, b), Nat.double(a), (%Equal.sym(Nat, Nat.double(a), Nat.add(a, a), Q.twice(a)) : K.Yes(Nat.is_le(Nat.add(a, b), _)); K.le.mono(a, b, a, K.lt.not(a, b, e)) : K.Yes(Nat.is_le(Nat.add(a, b), Nat.double(a)))), Q.fits.double(a, w, ha)))

def fits.sum64(+a: Nat, +b: Nat, +ha: K.Yes(N.fits(32n, a)), +hb: K.Yes(N.fits(32n, b))) -> K.Yes(N.fits(64n, Nat.add(a, b))):
  N.fits.more(33n, 31n, Nat.add(a, b), fits.sum(a, b, 32n, ha, hb))

# in 64 bits
def sum64(+a: Nat, +b: Nat, +ha: K.Yes(N.fits(32n, a)), +hb: K.Yes(N.fits(32n, b))) ->
  {H.W64(H.plus(0, 0, H.carry(U(a), U(b))), U32.add(U(a), U(b))) == N.from(64n, Nat.add(a, b)) : Word(64n)}:
  -t1 = N.from(64n, Nat.add(a, b))
  %H.add(0, U(a), 0, U(b)) : {_ == t1 : Word(64n)}
  %Equal.sym(Word(64n), H.W64(0, U(a)), N.from(64n, a), Q.wide(a, ha)) : {Word.add(64n, _, H.W64(0, U(b))) == t1 : Word(64n)}
  %Equal.sym(Word(64n), H.W64(0, U(b)), N.from(64n, b), Q.wide(b, hb)) : {Word.add(64n, N.from(64n, a), _) == t1 : Word(64n)}
  N.add(a, b, 64n)

def not.not(a: Bool) -> {Bool.not(Bool.not(a)) == a : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

# a sum carries when it has more than 32 bits
def carry(+a: Nat, +b: Nat, +ha: K.Yes(N.fits(32n, a)), +hb: K.Yes(N.fits(32n, b))) -> {H.carry(U(a), U(b)) == Bool.not(N.fits(32n, Nat.add(a, b))) : Bool}:
  +c = H.carry(U(a), U(b))
  +t1 = H.plus(0, 0, c)
  %hi.zero(Nat.add(a, b), fits.sum64(a, b, ha, hb)) : {c == Bool.not(_) : Bool}
  %sum64(a, b, ha, hb) : {c == Bool.not(U32.is_zero(H.hi(_))) : Bool}
  %Equal.sym(U32, H.hi(H.W64(t1, U32.add(U(a), U(b)))), t1, H.hi.of(t1, U32.add(U(a), U(b)))) : {c == Bool.not(U32.is_zero(_)) : Bool}
  %Equal.sym(Bool, U32.is_zero(t1), Bool.not(c), By.bool(c, c2 => {U32.is_zero(H.plus(0, 0, c2)) == Bool.not(c2) : Bool}, {==}, {==})) : {c == Bool.not(_) : Bool}
  Equal.sym(Bool, Bool.not(Bool.not(c)), c, not.not(c))

# the sum of two numbers in 32 bits, without what passes them
def add(+a: Nat, +b: Nat) -> {U32.add(U(a), U(b)) == U(Nat.add(a, b)) : U32}:
  %Equal.sym(U32, U(a), U32{N.from(32n, a)}, N.u32.from(a)) : {U32.add(_, U(b)) == U(Nat.add(a, b)) : U32}
  %Equal.sym(U32, U(b), U32{N.from(32n, b)}, N.u32.from(b)) : {U32.add(U32{N.from(32n, a)}, _) == U(Nat.add(a, b)) : U32}
  %Equal.sym(U32, U(Nat.add(a, b)), U32{N.from(32n, Nat.add(a, b))}, N.u32.from(Nat.add(a, b))) : {U32.add(U32{N.from(32n, a)}, U32{N.from(32n, b)}) == _ : U32}
  %N.add(a, b, 32n) : {U32{Word.add(32n, N.from(32n, a), N.from(32n, b))} == U32{_} : U32}
  {==}

def sub(+a: Nat, +b: Nat, +h: K.Yes(Nat.is_le(b, a))) -> {U32.sub(U(a), U(b)) == U(Nat.sub(a, b)) : U32}:
  %Equal.sym(U32, U(a), U32{N.from(32n, a)}, N.u32.from(a)) : {U32.sub(_, U(b)) == U(Nat.sub(a, b)) : U32}
  %Equal.sym(U32, U(b), U32{N.from(32n, b)}, N.u32.from(b)) : {U32.sub(U32{N.from(32n, a)}, _) == U(Nat.sub(a, b)) : U32}
  %Equal.sym(U32, U(Nat.sub(a, b)), U32{N.from(32n, Nat.sub(a, b))}, N.u32.from(Nat.sub(a, b))) : {U32.sub(U32{N.from(32n, a)}, U32{N.from(32n, b)}) == _ : U32}
  %N.sub.le(a, b, 32n, h) : {U32{Word.sub(32n, N.from(32n, a), N.from(32n, b))} == U32{_} : U32}
  {==}

def cmp(+a: Nat, +b: Nat, +ha: K.Yes(N.fits(32n, a)), +hb: K.Yes(N.fits(32n, b))) -> {U32.cmp(U(a), U(b)) == Nat.cmp(a, b) : Cmp}:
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
      back(p, t, u, c)
    case 1n+p WCon{False{}, t} WCon{False{}, u} True{}:
      back(p, t, u, False{})
    case 1n+p WCon{False{}, t} WCon{True{}, u} False{}:
      back(p, t, u, c)
    case 1n+p WCon{False{}, t} WCon{True{}, u} True{}:
      back(p, t, u, c)
    case 1n+p WCon{True{}, t} WCon{False{}, u} False{}:
      back(p, t, u, c)
    case 1n+p WCon{True{}, t} WCon{False{}, u} True{}:
      back(p, t, u, c)
    case 1n+p WCon{True{}, t} WCon{True{}, u} False{}:
      back(p, t, u, True{})
    case 1n+p WCon{True{}, t} WCon{True{}, u} True{}:
      back(p, t, u, c)

# a sum that is less than b did carry
def over(a: U32, b: U32) -> {U32.is_ge(U32.add(a, b), b) == Bool.not(H.carry(a, b)) : Bool}:
  match a b:
    case U32{+x} U32{+y}:
      %H.no_borrow(U32{Word.add(32n, x, y)}, b) : {_ == Bool.not(H.carry(a, b)) : Bool}
      back(32n, x, y, False{})

# Products
# --------

# a bit of the first number moves to the second
def mul.move(+p: Nat, +x: Nat) -> {Nat.mul(p, Nat.double(x)) == Nat.mul(Nat.double(p), x) : Nat}:
  %Equal.sym(Nat, Nat.mul(Nat.double(p), x), Nat.double(Nat.mul(p, x)), Dou.mul.even(p, x)) : {Nat.mul(p, Nat.double(x)) == _ : Nat}
  Dou.mul.double(p, x)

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
      -t3 = N.from(w, Nat.double(y))
      -t2 = N.from(w, Nat.add(Nat.add(y, Nat.mul(Nat.double(N.to(p, t)), y)), s))
      -t1 = Word.mul.go(w, p, t, t3, N.from(w, Nat.add(s, y)))
      %Equal.sym(Word(w), Word.shl(w, N.from(w, y)), t3, Q.shl.one(w, y)) :
        {Word.mul.go(w, p, t, _, Word.add(w, N.from(w, s), N.from(w, y))) == t2 : Word(w)}
      %Equal.sym(Word(w), Word.add(w, N.from(w, s), N.from(w, y)), N.from(w, Nat.add(s, y)), N.add(s, y, w)) :
        {Word.mul.go(w, p, t, t3, _) == t2 : Word(w)}
      %mul.move(N.to(p, t), y) :
        {t1 == N.from(w, Nat.add(Nat.add(y, _), s)) : Word(w)}
      %Equal.sym(Nat, Nat.add(Nat.add(y, Nat.mul(N.to(p, t), Nat.double(y))), s), Nat.add(Nat.mul(N.to(p, t), Nat.double(y)), Nat.add(s, y)), mul.sum(y, Nat.mul(N.to(p, t), Nat.double(y)), s)) :
        {t1 == N.from(w, _) : Word(w)}
      mul.go(p, t, w, Nat.double(y), Nat.add(s, y))

# the product of two numbers in w bits, without what passes them
def mul(+w: Nat, +x: Nat, +y: Nat, +h: K.Yes(N.fits(w, x))) -> {Word.mul(w, N.from(w, x), N.from(w, y)) == N.from(w, Nat.mul(x, y)) : Word(w)}:
  -t2 = N.from(w, Nat.mul(x, y))
  -t1 = Nat.add(Nat.mul(N.to(w, N.from(w, x)), y), 0n)
  Equal.trans(Word(w), Word.mul(w, N.from(w, x), N.from(w, y)), N.from(w, t1), t2,
    mul.go(w, N.from(w, x), w, y, 0n),
    (%Equal.sym(Nat, t1, Nat.mul(N.to(w, N.from(w, x)), y), K.add.zero(Nat.mul(N.to(w, N.from(w, x)), y))) : {N.from(w, _) == t2 : Word(w)};
     %Equal.sym(Nat, N.to(w, N.from(w, x)), x, N.fits.eq(w, x, h)) : {N.from(w, Nat.mul(_, y)) == t2 : Word(w)};
     {==}
     : {N.from(w, t1) == t2 : Word(w)}))

# x has a bits: (x + 1) y is at most 2^a y
def mul.le(a: Nat, +x: Nat, +y: Nat, +h: K.Yes(N.fits(a, x))) -> K.Yes(Nat.is_le(Nat.mul(1n+x, y), Q.times2(a, y))):
  match a:
    case 0n:
      %N.fits.eq(0n, x, h) : K.Yes(Nat.is_le(Nat.mul(1n+_, y), y))
      %Equal.sym(Nat, Nat.add(y, 0n), y, K.add.zero(y)) : K.Yes(Nat.is_le(_, y))
      K.le.refl(y)
    case 1n++p:
      %Q.halves(x) : K.Yes(Nat.is_le(Nat.mul(1n+_, y), Q.times2(1n+p, y)))
      %Q.times2.out(p, y) : K.Yes(Nat.is_le(Nat.mul(1n+Q.bit(Q.odd(x), Q.half(x)), y), _))
      K.le.trans(Nat.mul(1n+Q.bit(Q.odd(x), Q.half(x)), y), Nat.double(Nat.mul(1n+Q.half(x), y)), Nat.double(Q.times2(p, y)),
        By.bool(Q.odd(x), b => K.Yes(Nat.is_le(Nat.mul(1n+Q.bit(b, Q.half(x)), y), Nat.double(Nat.mul(1n+Q.half(x), y)))), (%Dou.mul.even(1n+Q.half(x), y) : K.Yes(Nat.is_le(Nat.mul(2n+Nat.double(Q.half(x)), y), _)); K.le.refl(Nat.mul(2n+Nat.double(Q.half(x)), y))), (%Dou.mul.even(1n+Q.half(x), y) : K.Yes(Nat.is_le(Nat.mul(1n+Nat.double(Q.half(x)), y), _)); %K.add.comm(Nat.mul(1n+Nat.double(Q.half(x)), y), y) : K.Yes(Nat.is_le(Nat.mul(1n+Nat.double(Q.half(x)), y), _)); K.le.add(Nat.mul(1n+Nat.double(Q.half(x)), y), y))), Dou.times2.le(1n, Nat.mul(1n+Q.half(x), y), Q.times2(p, y), mul.le(p, Q.half(x), y, Q.fits.half(x, p, h))))

# a product has as many bits as both numbers
def fits.mul(+a: Nat, +b: Nat, +x: Nat, +y: Nat, +hx: K.Yes(N.fits(a, x)), +hy: K.Yes(N.fits(b, y))) -> K.Yes(N.fits(Nat.add(a, b), Nat.mul(x, y))):
  N.fits.part(y, Nat.add(a, b), Nat.mul(x, y), N.fits.le(Nat.add(a, b), Nat.mul(1n+x, y), Q.times2(a, y), mul.le(a, x, y, hx), Dou.fits.times2(a, b, y, hy)))

# of two numbers of 32 bits, in 64 bits
def mul64(+a: Nat, +b: Nat, +ha: K.Yes(N.fits(32n, a)), +hb: K.Yes(N.fits(32n, b))) ->
  {Word.mul(64n, H.W64(0, U(a)), H.W64(0, U(b))) == N.from(64n, Nat.mul(a, b)) : Word(64n)}:
  %Equal.sym(Word(64n), H.W64(0, U(a)), N.from(64n, a), Q.wide(a, ha)) : {Word.mul(64n, _, H.W64(0, U(b))) == N.from(64n, Nat.mul(a, b)) : Word(64n)}
  %Equal.sym(Word(64n), H.W64(0, U(b)), N.from(64n, b), Q.wide(b, hb)) : {Word.mul(64n, N.from(64n, a), _) == N.from(64n, Nat.mul(a, b)) : Word(64n)}
  mul(64n, a, b, N.fits.more(32n, 32n, a, ha))
