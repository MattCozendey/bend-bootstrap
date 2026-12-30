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

# Sign bit as unsigned comparison against 2^31
def sign.ge.of(c: Cmp, x: Bool, g: {Cmp.is_ge(c) == True{} : Bool}) -> {x == Cmp.is_ge(W.seq(Bool.cmp(x, True{}), c)) : Bool}:
  match x:
    case True{}:
      Equal.sym(Bool, Cmp.is_ge(c), True{}, g)
    case False{}:
      {==}

def ge.zero.bit(c: Cmp, x: Bool, h: {Cmp.is_ge(c) == True{} : Bool}) -> {Cmp.is_ge(Word.cmp.fin(x, False{}, c)) == True{} : Bool}:
  match c x:
    case LT{} _:
      h
    case EQ{} False{}:
      {==}
    case EQ{} True{}:
      {==}
    case GT{} _:
      {==}

def ge.zero(n: Nat, w: Word(n)) -> {Cmp.is_ge(Word.cmp(n, w, Word.zero(n))) == True{} : Bool}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+x, +t}:
      ge.zero.bit(Word.cmp(p, t, Word.zero(p)), x, ge.zero(p, t))

def sign.ge.cat(+a: Word(31n), x: Bool) -> {x == U32.is_ge(U32{W.cat(31n, 1n, a, WCon{x, WNil{}})}, 2147483648) : Bool}:
  +y = {x : Bool}
  %Equal.sym(Cmp, Word.cmp(32n, W.cat(31n, 1n, a, WCon{y, WNil{}}), W.cat(31n, 1n, Word.zero(31n), WCon{True{}, WNil{}})), W.seq(Word.cmp(1n, WCon{y, WNil{}}, WCon{True{}, WNil{}}), Word.cmp(31n, a, Word.zero(31n))),
    W.cmp.cat(31n, 1n, a, Word.zero(31n), WCon{y, WNil{}}, WCon{True{}, WNil{}})) : {y == Cmp.is_ge(_) : Bool}
  sign.ge.of(Word.cmp(31n, a, Word.zero(31n)), y, ge.zero(31n, a))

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
      Equal.cong(Word(31n), U32, w => U32{WCon{True{}, w}}, Word.and(31n, t, Word.zero(31n)), Word.zero(31n), W.and.zero(31n, t))
    case U32{WCon{False{}, +t}}:
      Equal.cong(Word(31n), U32, w => U32{WCon{False{}, w}}, Word.and(31n, t, Word.zero(31n)), Word.zero(31n), W.and.zero(31n, t))

def u32.eq(a: U32, b: U32, h: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  Q.eq.of(a, b, h)

# Bounds and shifts
# -----------------

def lt.no(a: Nat, b: Nat, h: {Nat.is_le(b, a) == True{} : Bool}) -> {Nat.is_lt(a, b) == False{} : Bool}:
  Q.nle(b, a, h)

def shr.half(+n: Nat, +h: {N.fits(32n, n) == True{} : Bool}) -> {U32.shr(U.U(n)) == U.U(Q.half(n)) : U32}:
  %Equal.sym(U32, U.U(n), U32{N.from(32n, n)}, N.u32.from(n)) : {U32.shr(_) == U.U(Q.half(n)) : U32}
  %Equal.sym(U32, U.U(Q.half(n)), U32{N.from(32n, Q.half(n))}, N.u32.from(Q.half(n))) : {U32.shr(U32{N.from(32n, n)}) == _ : U32}
  Equal.cong(Word(32n), U32, w => U32{w}, Word.shr(32n, N.from(32n, n)), N.from(32n, Q.half(n)), Q.shr.one(n, 31n, h))

# a number shifted right by k bits
def shrn(k: Nat, +n: Nat, +h: {N.fits(32n, n) == True{} : Bool}) -> {U32.shrn(U.U(n), k) == U.U(Q.halved(k, n)) : U32}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      %Sh.shrn.shr(p, U.U(n)) : {_ == U.U(Q.halved(p, Q.half(n))) : U32}
      %Equal.sym(U32, U32.shr(U.U(n)), U.U(Q.half(n)), shr.half(n, h)) : {U32.shrn(_, p) == U.U(Q.halved(p, Q.half(n))) : U32}
      shrn(p, Q.half(n), Q.half.fits(n, 31n, h))

# x < 2^k p
def halved.lt(k: Nat, +x: Nat, +p: Nat, +h: {Nat.is_lt(x, Q.times2(k, p)) == True{} : Bool}) -> {Nat.is_lt(Q.halved(k, x), p) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n++j:
      halved.lt(j, Q.half(x), p, Dou.lt.unbit(Q.odd(x), Q.half(x), Q.times2(j, p),
        (%Equal.sym(Nat, Q.bit(Q.odd(x), Q.half(x)), x, Q.halves(x)) : {Nat.is_lt(_, Nat.double(Q.times2(j, p))) == True{} : Bool};
         %Equal.sym(Nat, Nat.double(Q.times2(j, p)), Q.times2(1n+j, p), Q.times2.out(j, p)) : {Nat.is_lt(x, _) == True{} : Bool};
         h
         : {Nat.is_lt(Q.bit(Q.odd(x), Q.half(x)), Nat.double(Q.times2(j, p))) == True{} : Bool})))

def lt.nat(+a: Nat, +b: Nat, +ha: {N.fits(32n, a) == True{} : Bool}, +hb: {N.fits(32n, b) == True{} : Bool}) -> {U32.is_lt(U.U(a), U.U(b)) == Nat.is_lt(a, b) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), U32.cmp(U.U(a), U.U(b)), Nat.cmp(a, b), U.cmp(a, b, ha, hb))

def zero.fits() -> {N.fits(32n, 0n) == True{} : Bool}:
  {==}

# a count that is not 0
def succ.zero(+k: Nat, h: {N.fits(32n, 1n+k) == True{} : Bool}) -> {U32.is_zero(U32.from_nat(1n+k)) == False{} : Bool}:
  %Equal.sym(U32, U32.from_nat(1n+k), U32{N.from(32n, 1n+k)}, N.u32.from(1n+k)) : {U32.is_zero(_) == False{} : Bool}
  Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Word.cmp(32n, N.from(32n, 1n+k), N.from(32n, 0n)), GT{}, Q.cmp(32n, 1n+k, 0n, h, zero.fits()))

# one less
def succ.pred(+k: Nat) -> {U32.sub(U32.from_nat(1n+k), 1) == U32.from_nat(k) : U32}:
  %Equal.sym(U32, U32.from_nat(1n+k), U32{N.from(32n, 1n+k)}, N.u32.from(1n+k)) : {U32.sub(_, 1) == U32.from_nat(k) : U32}
  %Equal.sym(U32, U32.from_nat(k), U32{N.from(32n, k)}, N.u32.from(k)) : {U32.sub(U32{N.from(32n, 1n+k)}, 1) == _ : U32}
  %K.add.comm(k, 1n) : {U32.sub(U32{N.from(32n, _)}, 1) == U32{N.from(32n, k)} : U32}
  Equal.cong(Word(32n), U32, w => U32{w}, Word.sub(32n, N.from(32n, Nat.add(k, 1n)), N.from(32n, 1n)), N.from(32n, k), N.sub(k, 1n, 32n))

def to.from(+k: Nat, +h: {N.fits(32n, k) == True{} : Bool}) -> {U32.to_nat(U32.from_nat(k)) == k : Nat}:
  %Equal.sym(U32, U32.from_nat(k), U32{N.from(32n, k)}, N.u32.from(k)) : {U32.to_nat(_) == k : Nat}
  N.fits.eq(32n, k, h)

# the byte b, then r
def Put(b: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Con{Sd.Byte.from_u32(b), r}

def back(u: U32) -> {U32.from_nat(U32.to_nat(u)) == u : U32}:
  match u:
    case U32{+x}:
      %Equal.sym(U32, U32.from_nat(N.to(32n, x)), U32{N.from(32n, N.to(32n, x))}, N.u32.from(N.to(32n, x))) : {_ == U32{x} : U32}
      Equal.cong(Word(32n), U32, y => U32{y}, N.from(32n, N.to(32n, x)), x, Q.inc.to(32n, x))

def fits.le(+a: Nat, +b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}, f: {N.fits(32n, b) == True{} : Bool}) -> {N.fits(32n, a) == True{} : Bool}:
  N.fits.le(32n, a, b, h, f)

def fits.p(+a: Nat, f: {N.fits(32n, 1n+a) == True{} : Bool}) -> {N.fits(32n, a) == True{} : Bool}:
  N.fits.le(32n, a, 1n+a, K.le.succ(a, a, K.le.refl(a)), f)

def fits.a(+a: Nat, +b: Nat, f: {N.fits(32n, Nat.add(a, b)) == True{} : Bool}) -> {N.fits(32n, a) == True{} : Bool}:
  N.fits.le(32n, a, Nat.add(a, b), K.le.add(a, b), f)

def u32.eq.nat(+a: Nat, +b: Nat, +ha: {N.fits(32n, a) == True{} : Bool}, +hb: {N.fits(32n, b) == True{} : Bool}) -> {U32.is_eq(U.U(a), U.U(b)) == Nat.is_eq(a, b) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), U32.cmp(U.U(a), U.U(b)), Nat.cmp(a, b), U.cmp(a, b, ha, hb))

def cmp.lt.ne(c: Cmp, h: {Cmp.is_lt(c) == True{} : Bool}) -> {Cmp.is_eq(c) == False{} : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: K.ff({True{} == False{} : Bool}, h)
    case GT{}: {==}

def cmp.gt.ne(c: Cmp, h: {Cmp.is_gt(c) == True{} : Bool}) -> {Cmp.is_eq(c) == False{} : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: K.ff({True{} == False{} : Bool}, h)
    case GT{}: {==}

def u32.ne.of.lt(+a: U32, +b: U32, h: {U32.is_lt(a, b) == True{} : Bool}) -> {U32.is_eq(a, b) == False{} : Bool}:
  cmp.lt.ne(U32.cmp(a, b), h)

def u32.ne.of.gt(+a: U32, +b: U32, h: {U32.is_gt(a, b) == True{} : Bool}) -> {U32.is_eq(a, b) == False{} : Bool}:
  cmp.gt.ne(U32.cmp(a, b), h)
