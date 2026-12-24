# Link: the kind of a flat array
# ==============================
#
# Its bits from 23 on are those of 3 * 2^24, which is more than the number of any label.

import Base
import ../../../Shared/shared.bend as Sd
import ../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/word.bend as W
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/numop.bend as Q
import ../../shared/wasm/leb.bend as L
import ../../shared/wasm/sums.bend as U
import ./tag.bend as Tg

# x is the code of a flat array
def Fits(x: U32) -> Data:
  {U32.is_lt(x, 8388608) == True{} : Bool}

# 3 * 2^24, in the bits from 23 on
def Top() -> Word(9n):
  WCon{False{}, WCon{True{}, WCon{True{}, Word.zero(6n)}}}

def Of(a: Word(23n)) -> U32:
  U32{W.cat(23n, 9n, a, Word.zero(9n))}

def High(a: Word(23n)) -> U32:
  U32{W.cat(23n, 9n, a, Top())}

def of(x: U32, h: Fits(x)) -> Sigma<&2, &2, Word(23n), a => {x == Of(a) : U32}>:
  match x:
    case U32{+w}:
      +a = Sd.Word.low(23n, 9n, w)
      +b = Sd.Word.high(23n, 9n, w)
      +e = {Equal.sym(Word(32n), W.cat(23n, 9n, a, b), w, W.cat.eta(23n, 9n, w)) : {w == W.cat(23n, 9n, a, b) : Word(32n)}}
      (a, (%Tg.above(23n, 8n, a, b, (%e : {Cmp.is_lt(Word.cmp(32n, _, W.cat(23n, 9n, Word.zero(23n), L.one(9n)))) == True{} : Bool}; h : {Cmp.is_lt(Word.cmp(32n, W.cat(23n, 9n, a, b), W.cat(23n, 9n, Word.zero(23n), L.one(9n)))) == True{} : Bool})) :
          {U32{w} == U32{W.cat(23n, 9n, a, _)} : U32};
        Equal.cong(Word(32n), U32, v => U32{v}, w, W.cat(23n, 9n, a, b), e) : {U32{w} == Of(a) : U32}))

def bits(+a: Word(23n)) -> {U32.or(50331648, Of(a)) == High(a) : U32}:
  Equal.cong(Word(32n), U32, x => U32{x}, Word.or(32n, W.cat(23n, 9n, Word.zero(23n), Top()), W.cat(23n, 9n, a, Word.zero(9n))), W.cat(23n, 9n, a, Top()),
    Equal.trans(Word(32n), Word.or(32n, W.cat(23n, 9n, Word.zero(23n), Top()), W.cat(23n, 9n, a, Word.zero(9n))), W.cat(23n, 9n, Word.or(23n, Word.zero(23n), a), Word.or(9n, Top(), Word.zero(9n))), W.cat(23n, 9n, a, Top()),
      W.or.cat(23n, 9n, Word.zero(23n), a, Top(), Word.zero(9n)),
      (%Equal.sym(Word(23n), Word.or(23n, Word.zero(23n), a), a, W.zero.or(23n, a)) : {W.cat(23n, 9n, _, Top()) == W.cat(23n, 9n, a, Top()) : Word(32n)}; {==})))

# what holds of each such kind
def any.of(-G: U32 -> Data, +x: U32, p: Sigma<&2, &2, Word(23n), a => {x == Of(a) : U32}>, h: @+a: Word(23n) -> G(High(a))) -> G(U32.or(50331648, x)):
  (+a, e) = p
  %Equal.sym(U32, x, Of(a), e) : G(U32.or(50331648, _))
  %Equal.sym(U32, U32.or(50331648, Of(a)), High(a), bits(a)) : G(_)
  h(a)

def any(-G: U32 -> Data, +x: U32, f: Fits(x), h: @+a: Word(23n) -> G(High(a))) -> G(U32.or(50331648, x)):
  any.of(G, x, of(x, f), h)

def arr.few(+a: Word(23n)) -> Tg.Few(High(a)):
  %Equal.sym(Cmp, Word.cmp(32n, W.cat(23n, 9n, a, Top()), W.cat(23n, 9n, Word.zero(23n), WCon{False{}, WCon{False{}, WCon{False{}, L.one(6n)}}})), W.seq(Word.cmp(9n, Top(), WCon{False{}, WCon{False{}, WCon{False{}, L.one(6n)}}}), Word.cmp(23n, a, Word.zero(23n))),
      W.cmp.cat(23n, 9n, a, Word.zero(23n), Top(), WCon{False{}, WCon{False{}, WCon{False{}, L.one(6n)}}})) : {Cmp.is_lt(_) == True{} : Bool}
  {==}

# it is not the kind of none{}
def arr.some(+a: Word(23n)) -> {U32.is_lt(High(a), 67108863) == True{} : Bool}:
  %Equal.sym(Cmp, Word.cmp(32n, W.cat(23n, 9n, a, Top()), W.cat(23n, 9n, W.ones(23n), WCon{True{}, WCon{True{}, WCon{True{}, Word.zero(6n)}}})), W.seq(Word.cmp(9n, Top(), WCon{True{}, WCon{True{}, WCon{True{}, Word.zero(6n)}}}), Word.cmp(23n, a, W.ones(23n))),
      W.cmp.cat(23n, 9n, a, W.ones(23n), Top(), WCon{True{}, WCon{True{}, WCon{True{}, Word.zero(6n)}}})) : {Cmp.is_lt(_) == True{} : Bool}
  {==}

def ge.le(a: Cmp, h: {Cmp.is_ge(a) == True{} : Bool}) -> {Cmp.is_lt(a) == False{} : Bool}:
  match a:
    case LT{}:
      K.ff({Cmp.is_lt(LT{}) == False{} : Bool}, h)
    case EQ{}:
      {==}
    case GT{}:
      {==}

def arr.high(+a: Word(23n)) -> {U32.is_lt(High(a), 50331648) == False{} : Bool}:
  %Equal.sym(Cmp, Word.cmp(32n, W.cat(23n, 9n, a, Top()), W.cat(23n, 9n, Word.zero(23n), Top())), W.seq(Word.cmp(9n, Top(), Top()), Word.cmp(23n, a, Word.zero(23n))),
      W.cmp.cat(23n, 9n, a, Word.zero(23n), Top(), Top())) : {Cmp.is_lt(_) == False{} : Bool}
  ge.le(Word.cmp(23n, a, Word.zero(23n)), L.ge.zero(23n, a))

# Of a word
# ---------

def fits(+s: Nat, +k: Nat, +h: {Nt.Flat.fits(s, k) == True{} : Bool}) -> Fits(U32.from_nat(Nt.Flat.code(s, k))):
  +a = Nat.is_le(k, Nt.Flat.depth())
  +b = Nt.Flat.is_at(k, s)
  +x = U32.is_lt(U32.from_nat(Nt.Flat.code(s, k)), 8388608)
  +z = Nt.Nat.fits(Nt.Flat.code(s, k))
  K.and.r(a && b, x, K.and.l((a && b) && x, z, h))

def few(+s: Nat, +k: Nat, h: {Nt.Flat.fits(s, k) == True{} : Bool}) -> Tg.Few(Em.Flat.kind(s, k)):
  any(x => Tg.Few(x), U32.from_nat(Nt.Flat.code(s, k)), fits(s, k, h), a => arr.few(a))

def some(+s: Nat, +k: Nat, h: {Nt.Flat.fits(s, k) == True{} : Bool}) -> {U32.is_lt(Em.Flat.kind(s, k), 67108863) == True{} : Bool}:
  any(x => {U32.is_lt(x, 67108863) == True{} : Bool}, U32.from_nat(Nt.Flat.code(s, k)), fits(s, k, h), a => arr.some(a))

def not.lt(a: U32, b: U32, h: {U32.is_lt(a, b) == False{} : Bool}) -> {U32.is_le(b, a) == True{} : Bool}:
  match a b:
    case U32{+x} U32{+y}:
      %Equal.sym(Cmp, Word.cmp(32n, y, x), Nat.cmp(N.to(32n, y), N.to(32n, x)), Q.cmp.to(32n, y, x)) : {Cmp.is_le(_) == True{} : Bool}
      K.lt.not(N.to(32n, x), N.to(32n, y), (%Q.cmp.to(32n, x, y) : {Cmp.is_lt(_) == False{} : Bool}; h : {Nat.is_lt(N.to(32n, x), N.to(32n, y)) == False{} : Bool}))

def past(+j: U32, +s: Nat, +k: Nat, h: {Nt.Flat.fits(s, k) == True{} : Bool}, hj: {U32.is_lt(j, 50331648) == True{} : Bool}) -> {U32.is_lt(j, Em.Flat.kind(s, k)) == True{} : Bool}:
  Q.lt.le.trans(j, 50331648, Em.Flat.kind(s, k), hj, not.lt(Em.Flat.kind(s, k), 50331648, any(x => {U32.is_lt(x, 50331648) == False{} : Bool}, U32.from_nat(Nt.Flat.code(s, k)), fits(s, k, h), a => arr.high(a))))

# it is no number below that
def ne(+s: Nat, +k: Nat, +j: U32, h: {Nt.Flat.fits(s, k) == True{} : Bool}, hj: {U32.is_lt(j, 50331648) == True{} : Bool}) -> {U32.is_eq(Em.Flat.kind(s, k), j) == False{} : Bool}:
  Q.eq.sym(j, Em.Flat.kind(s, k), False{}, Q.lt.ne(j, Em.Flat.kind(s, k), past(j, s, k, h, hj)))

# The test of an array: the three highest bits of the kind
# ---------------------------------------------------------

def Has(k: U32) -> Bool:
  U32.is_eq(U32.shrn(k, 23n), 6)

def shr(a: Word(23n), b: Word(9n)) -> {U32.shrn(U32{W.cat(23n, 9n, a, b)}, 23n) == U32{W.cat(9n, 23n, b, Word.zero(23n))} : U32}:
  match a b:
    case WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, WCon{+a7, WCon{+a8, WCon{+a9, WCon{+a10, WCon{+a11, WCon{+a12, WCon{+a13, WCon{+a14, WCon{+a15, WCon{+a16, WCon{+a17, WCon{+a18, WCon{+a19, WCon{+a20, WCon{+a21, WCon{+a22, WNil{}}}}}}}}}}}}}}}}}}}}}}}} WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WNil{}}}}}}}}}}:
      {==}

def has(+s: Nat, +k: Nat, h: {Nt.Flat.fits(s, k) == True{} : Bool}) -> {Has(Em.Flat.kind(s, k)) == True{} : Bool}:
  any(x => {Has(x) == True{} : Bool}, U32.from_nat(Nt.Flat.code(s, k)), fits(s, k, h), a =>
    (%Equal.sym(U32, U32.shrn(High(a), 23n), U32{W.cat(9n, 23n, Top(), Word.zero(23n))}, shr(a, Top())) : {U32.is_eq(_, 6) == True{} : Bool}; {==}))

def bits.low(x: U32) -> Word(9n):
  match x:
    case U32{+w}:
      Sd.Word.low(9n, 23n, w)

def has.no.of(c: Bool, +a: Word(23n), +b: Word(9n), +h: {U32.is_lt(U32{W.cat(23n, 9n, a, b)}, 50331648) == True{} : Bool}, e: {U32.is_eq(U32{W.cat(9n, 23n, b, Word.zero(23n))}, 6) == c : Bool}) -> {c == False{} : Bool}:
  match c:
    case False{}:
      {==}
    case True{}:
      +g = {Equal.trans(Word(9n), b, Sd.Word.low(9n, 23n, W.cat(9n, 23n, b, Word.zero(23n))), Top(), Equal.sym(Word(9n), Sd.Word.low(9n, 23n, W.cat(9n, 23n, b, Word.zero(23n))), b, W.low.cat(9n, 23n, b, Word.zero(23n))),
        Equal.cong(U32, Word(9n), x => bits.low(x), U32{W.cat(9n, 23n, b, Word.zero(23n))}, 6, Q.eq.of(U32{W.cat(9n, 23n, b, Word.zero(23n))}, 6, e))) : {b == Top() : Word(9n)}}
      Equal.trans(Bool, True{}, U32.is_lt(High(a), 50331648), False{}, (%g : {True{} == U32.is_lt(U32{W.cat(23n, 9n, a, _)}, 50331648) : Bool}; Equal.sym(Bool, U32.is_lt(U32{W.cat(23n, 9n, a, b)}, 50331648), True{}, h)), arr.high(a))

# a kind below that of every array is not one
def has.no(x: U32, h: {U32.is_lt(x, 50331648) == True{} : Bool}) -> {Has(x) == False{} : Bool}:
  match x:
    case U32{+w}:
      +a = Sd.Word.low(23n, 9n, w)
      +b = Sd.Word.high(23n, 9n, w)
      +e = {Equal.sym(Word(32n), W.cat(23n, 9n, a, b), w, W.cat.eta(23n, 9n, w)) : {w == W.cat(23n, 9n, a, b) : Word(32n)}}
      %Equal.sym(Word(32n), w, W.cat(23n, 9n, a, b), e) : {Has(U32{_}) == False{} : Bool}
      %Equal.sym(U32, U32.shrn(U32{W.cat(23n, 9n, a, b)}, 23n), U32{W.cat(9n, 23n, b, Word.zero(23n))}, shr(a, b)) : {U32.is_eq(_, 6) == False{} : Bool}
      has.no.of(U32.is_eq(U32{W.cat(9n, 23n, b, Word.zero(23n))}, 6), a, b, (%e : {U32.is_lt(U32{_}, 50331648) == True{} : Bool}; h), {==})
