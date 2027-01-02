# Facts about numbers of 32 bits
# ==============================

import Base
import ./word.bend as W
import ./half.bend as H
import ../shared.bend as Sd
import ./kit.bend as K
import ./shift.bend as Sh
import ./num.bend as N
import ./numop.bend as Q
import ./sums.bend as U
import ./double.bend as Dou
import ./split.bend as By
import ./order.bend as O

# the sign of a number, as the linker computes it

def ge.zero(n: Nat, w: Word(n)) -> K.Yes(Cmp.is_ge(Word.cmp(n, w, Word.zero(n)))):
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+x, +t}:
      {\{LT: _ => h2 => h2; \{EQ: \{False: h2 => {==}; \{True: h2 => {==}; \{}}}; \{GT: _ => h2 => {==}; \{}}}} : @c2: Cmp -> @x2: Bool -> @h2: K.Yes(Cmp.is_ge(c2)) -> K.Yes(Cmp.is_ge(Word.cmp.fin(x2, False{}, c2)))}(Word.cmp(p, t, Word.zero(p)), x, ge.zero(p, t))

def sign.ge.cat(+a: Word(31n), x: Bool) -> {x == U32.is_ge(U32{W.cat(31n, 1n, a, WCon{x, WNil{}})}, 2147483648) : Bool}:
  -t1 = Word.cmp(31n, a, Word.zero(31n))
  +y = {x : Bool}
  %Equal.sym(Cmp, Word.cmp(32n, W.cat(31n, 1n, a, WCon{y, WNil{}}), W.cat(31n, 1n, Word.zero(31n), WCon{True{}, WNil{}})), W.seq(Word.cmp(1n, WCon{y, WNil{}}, WCon{True{}, WNil{}}), t1),
    W.cmp.cat(31n, 1n, a, Word.zero(31n), WCon{y, WNil{}}, WCon{True{}, WNil{}})) : {y == Cmp.is_ge(_) : Bool}
  By.bool(y, x2 => {x2 == Cmp.is_ge(W.seq(Bool.cmp(x2, True{}), t1)) : Bool}, Equal.sym(Bool, Cmp.is_ge(t1), True{}, ge.zero(31n, a)), {==})

def sign.ge(hi: U32) -> {H.sign(hi) == U32.is_ge(hi, 2147483648) : Bool}:
  match hi:
    case U32{WCon{+h0, WCon{+h1, WCon{+h2, WCon{+h3, WCon{+h4, WCon{+h5, WCon{+h6, WCon{+h7, WCon{+h8, WCon{+h9, WCon{+h10, WCon{+h11, WCon{+h12, WCon{+h13, WCon{+h14, WCon{+h15, WCon{+h16, WCon{+h17, WCon{+h18, WCon{+h19, WCon{+h20, WCon{+h21, WCon{+h22, WCon{+h23, WCon{+h24, WCon{+h25, WCon{+h26, WCon{+h27, WCon{+h28, WCon{+h29, WCon{+h30, WCon{+h31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      sign.ge.cat(WCon{h0, WCon{h1, WCon{h2, WCon{h3, WCon{h4, WCon{h5, WCon{h6, WCon{h7, WCon{h8, WCon{h9, WCon{h10, WCon{h11, WCon{h12, WCon{h13, WCon{h14, WCon{h15, WCon{h16, WCon{h17, WCon{h18, WCon{h19, WCon{h20, WCon{h21, WCon{h22, WCon{h23, WCon{h24, WCon{h25, WCon{h26, WCon{h27, WCon{h28, WCon{h29, WCon{h30, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}, h31)

def Lt(+h1: U32, l1: U32, +h2: U32, l2: U32) -> Bool:
  Bool.or(U32.is_lt(h1, h2), Bool.and(U32.is_eq(h1, h2), U32.is_lt(l1, l2)))

# the first bit of a number
def Bit(x: U32) -> Bool:
  match x:
    case U32{WCon{b, _}}:
      b

def and.one(x: U32) -> {U32.and(x, 1) == Bool.to_u32(Bit(x)) : U32}:
  match x:
    case U32{WCon{True{}, +t}}:
      %W.and.zero(31n, t) : {U32{WCon{True{}, Word.and(31n, t, Word.zero(31n))}} == U32{WCon{True{}, _}} : U32}
      {==}
    case U32{WCon{False{}, +t}}:
      %W.and.zero(31n, t) : {U32{WCon{False{}, Word.and(31n, t, Word.zero(31n))}} == U32{WCon{False{}, _}} : U32}
      {==}

# In bounds
# ---------
#
# The host asks whether the n bytes from a on are inside p pages, on numbers of
# 32 bits; a + n may be 2^32.

def shr.half(+n: Nat, +h: K.Yes(N.fits(32n, n))) -> {U32.shr(U.U(n)) == U.U(Q.half(n)) : U32}:
  %Equal.sym(U32, U.U(n), U32{N.from(32n, n)}, N.u32.from(n)) : {U32.shr(_) == U.U(Q.half(n)) : U32}
  %Equal.sym(U32, U.U(Q.half(n)), U32{N.from(32n, Q.half(n))}, N.u32.from(Q.half(n))) : {U32.shr(U32{N.from(32n, n)}) == _ : U32}
  %Q.shr.one(n, 31n, h) : {U32{Word.shr(32n, N.from(32n, n))} == U32{_} : U32}
  {==}

# a number shifted right by k bits
def shrn(k: Nat, +n: Nat, +h: K.Yes(N.fits(32n, n))) -> {U32.shrn(U.U(n), k) == U.U(Q.halved(k, n)) : U32}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      %Sh.shrn.shr(p, U.U(n)) : {_ == U.U(Q.halved(p, Q.half(n))) : U32}
      %Equal.sym(U32, U32.shr(U.U(n)), U.U(Q.half(n)), shr.half(n, h)) : {U32.shrn(_, p) == U.U(Q.halved(p, Q.half(n))) : U32}
      shrn(p, Q.half(n), Q.half.fits(n, 31n, h))

# x < 2^k p
def halved.lt(k: Nat, +x: Nat, +p: Nat, +h: K.Yes(Nat.is_lt(x, Q.times2(k, p)))) -> K.Yes(Nat.is_lt(Q.halved(k, x), p)):
  match k:
    case 0n:
      h
    case 1n++j:
      -t1 = Nat.double(Q.times2(j, p))
      halved.lt(j, Q.half(x), p, Dou.lt.unbit(Q.odd(x), Q.half(x), Q.times2(j, p),
        (%Equal.sym(Nat, Q.bit(Q.odd(x), Q.half(x)), x, Q.halves(x)) : K.Yes(Nat.is_lt(_, t1));
         %Equal.sym(Nat, t1, Q.times2(1n+j, p), Q.times2.out(j, p)) : K.Yes(Nat.is_lt(x, _));
         h
         : K.Yes(Nat.is_lt(Q.bit(Q.odd(x), Q.half(x)), t1)))))

def lt.nat(+a: Nat, +b: Nat, +ha: K.Yes(N.fits(32n, a)), +hb: K.Yes(N.fits(32n, b))) -> {U32.is_lt(U.U(a), U.U(b)) == Nat.is_lt(a, b) : Bool}:
  %U.cmp(a, b, ha, hb) : {Cmp.is_lt(U32.cmp(U.U(a), U.U(b))) == Cmp.is_lt(_) : Bool}
  {==}

# a count that is not 0
def succ.zero(+k: Nat, h: K.Yes(N.fits(32n, 1n+k))) -> K.No(U32.is_zero(U32.from_nat(1n+k))):
  %Equal.sym(U32, U32.from_nat(1n+k), U32{N.from(32n, 1n+k)}, N.u32.from(1n+k)) : K.No(U32.is_zero(_))
  %Q.cmp(32n, 1n+k, 0n, h, {==}) : {Cmp.is_eq(Word.cmp(32n, N.from(32n, 1n+k), N.from(32n, 0n))) == Cmp.is_eq(_) : Bool}
  {==}

# one less
def succ.pred(+k: Nat) -> {U32.sub(U32.from_nat(1n+k), 1) == U32.from_nat(k) : U32}:
  %Equal.sym(U32, U32.from_nat(1n+k), U32{N.from(32n, 1n+k)}, N.u32.from(1n+k)) : {U32.sub(_, 1) == U32.from_nat(k) : U32}
  %Equal.sym(U32, U32.from_nat(k), U32{N.from(32n, k)}, N.u32.from(k)) : {U32.sub(U32{N.from(32n, 1n+k)}, 1) == _ : U32}
  %K.add.comm(k, 1n) : {U32.sub(U32{N.from(32n, _)}, 1) == U32{N.from(32n, k)} : U32}
  %N.sub(k, 1n, 32n) : {U32{Word.sub(32n, N.from(32n, Nat.add(k, 1n)), N.from(32n, 1n))} == U32{_} : U32}
  {==}

def to.from(+k: Nat, +h: K.Yes(N.fits(32n, k))) -> {U32.to_nat(U32.from_nat(k)) == k : Nat}:
  %Equal.sym(U32, U32.from_nat(k), U32{N.from(32n, k)}, N.u32.from(k)) : {U32.to_nat(_) == k : Nat}
  N.fits.eq(32n, k, h)

# Items by index
# --------------

def back(u: U32) -> {U32.from_nat(U32.to_nat(u)) == u : U32}:
  match u:
    case U32{+x}:
      %Q.inc.to(32n, x) : {U32.from_nat(N.to(32n, x)) == U32{_} : U32}
      N.u32.from(N.to(32n, x))

# Laws of sums and of the order
# -----------------------------

def add.assoc(+a: U32, +b: U32, +c: U32) -> {U32.add(U32.add(a, b), c) == U32.add(a, U32.add(b, c)) : U32}:
  +x = U32.to_nat(a)
  +y = U32.to_nat(b)
  +z = U32.to_nat(c)
  -t1 = U32.add(U.U(Nat.add(x, y)), U.U(z))
  %back(a) : {U32.add(U32.add(_, b), c) == U32.add(_, U32.add(b, c)) : U32}
  %back(b) : {U32.add(U32.add(U.U(x), _), c) == U32.add(U.U(x), U32.add(_, c)) : U32}
  %back(c) : {U32.add(U32.add(U.U(x), U.U(y)), _) == U32.add(U.U(x), U32.add(U.U(y), _)) : U32}
  %Equal.sym(U32, U32.add(U.U(x), U.U(y)), U.U(Nat.add(x, y)), U.add(x, y)) : {U32.add(_, U.U(z)) == U32.add(U.U(x), U32.add(U.U(y), U.U(z))) : U32}
  %Equal.sym(U32, U32.add(U.U(y), U.U(z)), U.U(Nat.add(y, z)), U.add(y, z)) : {t1 == U32.add(U.U(x), _) : U32}
  %Equal.sym(U32, U32.add(U.U(x), U.U(Nat.add(y, z))), U.U(Nat.add(x, Nat.add(y, z))), U.add(x, Nat.add(y, z))) : {t1 == _ : U32}
  %K.add.assoc(x, y, z) : {t1 == U.U(_) : U32}
  U.add(Nat.add(x, y), z)

def add.sub(a: U32, b: U32) -> {U32.sub(U32.add(a, b), b) == a : U32}:
  match a b:
    case U32{+x} U32{+y}:
      %N.add.sub(32n, x, y, False{}) : {U32{Word.sub(32n, Word.add(32n, x, y), y)} == U32{_} : U32}
      {==}

def add.one(+u: U32) -> {U32.add(u, 1) == U32.inc(u) : U32}:
  +x = U32.to_nat(u)
  %back(u) : {U32.add(_, 1) == U32.inc(_) : U32}
  %K.add.comm(x, 1n) : {U32.add(U.U(x), 1) == U.U(_) : U32}
  U.add(x, 1n)

def inc(-n: Nat) -> {U32.inc(U.U(n)) == U.U(1n+n) : U32}:
  {==}

def shl(+n: Nat) -> {U32.shl(U.U(n)) == U.U(Nat.double(n)) : U32}:
  Q.u32.shl(1n, n)

def le.same(+a: U32) -> K.Yes(U32.is_le(a, a)):
  %Equal.sym(Cmp, U32.cmp(a, a), EQ{}, O.u32.refl(a)) : K.Yes(Cmp.is_le(_))
  {==}

def lt.none(x: U32) -> K.No(U32.is_lt(x, 0)):
  match x:
    case U32{w}:
      W.lt.zero(32n, w)

def max.is(a: U32, b: U32) -> {U32.max(a, b) == Bool.pick(U32, U32.is_lt(a, b), b, a) : U32}:
  match a b:
    case U32{_} U32{_}:
      {==}

def u32.eq(a: U32, b: U32, h: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  match a b:
    case U32{+x} U32{+y}:
      Equal.cong(Word(32n), U32, w => U32{w}, x, y, W.eq.word(32n, x, y, W.is_eq.cmp(Word.cmp(32n, x, y), h)))
