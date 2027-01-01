# Link: the kind of a flat array
# ==============================
#
# Its bits from 24 on are those of 2^24, which is more than the number of any label.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../shared/proofs/leb.bend as L
import ../../../../Shared/proofs/sums.bend as U
import ./tag.bend as Tg
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/nums.bend as Nu

# x is the code of a flat array
def Fits(x: U32) -> Data:
  {U32.is_lt(x, 16777216) == True{} : Bool}

# 2^24, in the bits from 24 on
def Top() -> Word(8n):
  WCon{True{}, Word.zero(7n)}

def Of(a: Word(Nu.n24())) -> U32:
  U32{W.cat(Nu.n24(), 8n, a, Word.zero(8n))}

def High(a: Word(Nu.n24())) -> U32:
  U32{W.cat(Nu.n24(), 8n, a, Top())}

def of(x: U32, h: Fits(x)) -> Sigma<&2, &2, Word(Nu.n24()), a => {x == Of(a) : U32}>:
  match x:
    case U32{+w}:
      +a = Sd.Word.low(Nu.n24(), 8n, w)
      +b = Sd.Word.high(Nu.n24(), 8n, w)
      +e = {Equal.sym(Word(Nu.n32()), W.cat(Nu.n24(), 8n, a, b), w, W.cat.eta(Nu.n24(), 8n, w)) : {w == W.cat(Nu.n24(), 8n, a, b) : Word(Nu.n32())}}
      (a, (%Tg.above(Nu.n24(), 7n, a, b, (%e : {Cmp.is_lt(Word.cmp(Nu.n32(), _, W.cat(Nu.n24(), 8n, Word.zero(Nu.n24()), L.one(8n)))) == True{} : Bool}; h : {Cmp.is_lt(Word.cmp(Nu.n32(), W.cat(Nu.n24(), 8n, a, b), W.cat(Nu.n24(), 8n, Word.zero(Nu.n24()), L.one(8n)))) == True{} : Bool})) :
          {U32{w} == U32{W.cat(Nu.n24(), 8n, a, _)} : U32};
        Equal.cong(Word(Nu.n32()), U32, v => U32{v}, w, W.cat(Nu.n24(), 8n, a, b), e) : {U32{w} == Of(a) : U32}))

def bits(+a: Word(Nu.n24())) -> {U32.or(16777216, Of(a)) == High(a) : U32}:
  Equal.cong(Word(Nu.n32()), U32, x => U32{x}, Word.or(Nu.n32(), W.cat(Nu.n24(), 8n, Word.zero(Nu.n24()), Top()), W.cat(Nu.n24(), 8n, a, Word.zero(8n))), W.cat(Nu.n24(), 8n, a, Top()),
    Equal.trans(Word(Nu.n32()), Word.or(Nu.n32(), W.cat(Nu.n24(), 8n, Word.zero(Nu.n24()), Top()), W.cat(Nu.n24(), 8n, a, Word.zero(8n))), W.cat(Nu.n24(), 8n, Word.or(Nu.n24(), Word.zero(Nu.n24()), a), Word.or(8n, Top(), Word.zero(8n))), W.cat(Nu.n24(), 8n, a, Top()),
      W.or.cat(Nu.n24(), 8n, Word.zero(Nu.n24()), a, Top(), Word.zero(8n)),
      (%Equal.sym(Word(Nu.n24()), Word.or(Nu.n24(), Word.zero(Nu.n24()), a), a, W.zero.or(Nu.n24(), a)) : {W.cat(Nu.n24(), 8n, _, Top()) == W.cat(Nu.n24(), 8n, a, Top()) : Word(Nu.n32())}; {==})))

# what holds of each such kind
def any.of(-G: U32 -> Data, +x: U32, p: Sigma<&2, &2, Word(Nu.n24()), a => {x == Of(a) : U32}>, h: @+a: Word(Nu.n24()) -> G(High(a))) -> G(U32.or(16777216, x)):
  (+a, e) = p
  %Equal.sym(U32, x, Of(a), e) : G(U32.or(16777216, _))
  %Equal.sym(U32, U32.or(16777216, Of(a)), High(a), bits(a)) : G(_)
  h(a)

def any(-G: U32 -> Data, +x: U32, f: Fits(x), h: @+a: Word(Nu.n24()) -> G(High(a))) -> G(U32.or(16777216, x)):
  any.of(G, x, of(x, f), h)

def arr.few(+a: Word(Nu.n24())) -> Tg.Few(High(a)):
  %Equal.sym(Cmp, Word.cmp(Nu.n32(), W.cat(Nu.n24(), 8n, a, Top()), W.cat(Nu.n24(), 8n, Word.zero(Nu.n24()), WCon{False{}, L.one(7n)})), W.seq(Word.cmp(8n, Top(), WCon{False{}, L.one(7n)}), Word.cmp(Nu.n24(), a, Word.zero(Nu.n24()))),
      W.cmp.cat(Nu.n24(), 8n, a, Word.zero(Nu.n24()), Top(), WCon{False{}, L.one(7n)})) : {Cmp.is_lt(_) == True{} : Bool}
  {==}

def ge.le(a: Cmp, h: {Cmp.is_ge(a) == True{} : Bool}) -> {Cmp.is_lt(a) == False{} : Bool}:
  match a:
    case LT{}:
      K.ff({Cmp.is_lt(LT{}) == False{} : Bool}, h)
    case EQ{}:
      {==}
    case GT{}:
      {==}

def arr.high(+a: Word(Nu.n24())) -> {U32.is_lt(High(a), 16777216) == False{} : Bool}:
  %Equal.sym(Cmp, Word.cmp(Nu.n32(), W.cat(Nu.n24(), 8n, a, Top()), W.cat(Nu.n24(), 8n, Word.zero(Nu.n24()), Top())), W.seq(Word.cmp(8n, Top(), Top()), Word.cmp(Nu.n24(), a, Word.zero(Nu.n24()))),
      W.cmp.cat(Nu.n24(), 8n, a, Word.zero(Nu.n24()), Top(), Top())) : {Cmp.is_lt(_) == False{} : Bool}
  ge.le(Word.cmp(Nu.n24(), a, Word.zero(Nu.n24())), U321.ge.zero(Nu.n24(), a))

# Of a word
# ---------

def fits(+s: Nat, +k: Nat, +h: {Nt.Flat.fits(s, k) == True{} : Bool}) -> Fits(U32.from_nat(Nt.Flat.code(s, k))):
  +a = Nat.is_le(k, Nt.Flat.depth())
  +b = Nt.Flat.is_at(k, s)
  +x = U32.is_lt(U32.from_nat(Nt.Flat.code(s, k)), 16777216)
  +z = Nt.Nat.fits(Nt.Flat.code(s, k))
  K.and.r(a && b, x, K.and.l((a && b) && x, z, h))

def few(+s: Nat, +k: Nat, h: {Nt.Flat.fits(s, k) == True{} : Bool}) -> Tg.Few(Em.Flat.kind(s, k)):
  any(x => Tg.Few(x), U32.from_nat(Nt.Flat.code(s, k)), fits(s, k, h), a => arr.few(a))

def not.lt(a: U32, b: U32, h: {U32.is_lt(a, b) == False{} : Bool}) -> {U32.is_le(b, a) == True{} : Bool}:
  match a b:
    case U32{+x} U32{+y}:
      %Equal.sym(Cmp, Word.cmp(Nu.n32(), y, x), Nat.cmp(N.to(Nu.n32(), y), N.to(Nu.n32(), x)), Q.cmp.to(Nu.n32(), y, x)) : {Cmp.is_le(_) == True{} : Bool}
      K.lt.not(N.to(Nu.n32(), x), N.to(Nu.n32(), y), (%Q.cmp.to(Nu.n32(), x, y) : {Cmp.is_lt(_) == False{} : Bool}; h : {Nat.is_lt(N.to(Nu.n32(), x), N.to(Nu.n32(), y)) == False{} : Bool}))

def past(+j: U32, +s: Nat, +k: Nat, h: {Nt.Flat.fits(s, k) == True{} : Bool}, hj: {U32.is_lt(j, 16777216) == True{} : Bool}) -> {U32.is_lt(j, Em.Flat.kind(s, k)) == True{} : Bool}:
  Q.lt.le.trans(j, 16777216, Em.Flat.kind(s, k), hj, not.lt(Em.Flat.kind(s, k), 16777216, any(x => {U32.is_lt(x, 16777216) == False{} : Bool}, U32.from_nat(Nt.Flat.code(s, k)), fits(s, k, h), a => arr.high(a))))

# it is no number below that
def ne(+s: Nat, +k: Nat, +j: U32, h: {Nt.Flat.fits(s, k) == True{} : Bool}, hj: {U32.is_lt(j, 16777216) == True{} : Bool}) -> {U32.is_eq(Em.Flat.kind(s, k), j) == False{} : Bool}:
  Q.eq.sym(j, Em.Flat.kind(s, k), False{}, Q.lt.ne(j, Em.Flat.kind(s, k), past(j, s, k, h, hj)))

# The test of an array: the highest bit of the kind
# --------------------------------------------------

def Has(k: U32) -> Bool:
  U32.is_eq(U32.shrn(k, Nu.n24()), 1)

def shr(a: Word(Nu.n24()), b: Word(8n)) -> {U32.shrn(U32{W.cat(Nu.n24(), 8n, a, b)}, Nu.n24()) == U32{W.cat(8n, Nu.n24(), b, Word.zero(Nu.n24()))} : U32}:
  match a b:
    case WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, WCon{+a7, WCon{+a8, WCon{+a9, WCon{+a10, WCon{+a11, WCon{+a12, WCon{+a13, WCon{+a14, WCon{+a15, WCon{+a16, WCon{+a17, WCon{+a18, WCon{+a19, WCon{+a20, WCon{+a21, WCon{+a22, WCon{+a23, WNil{}}}}}}}}}}}}}}}}}}}}}}}}} WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WNil{}}}}}}}}}:
      {==}

def has(+s: Nat, +k: Nat, h: {Nt.Flat.fits(s, k) == True{} : Bool}) -> {Has(Em.Flat.kind(s, k)) == True{} : Bool}:
  any(x => {Has(x) == True{} : Bool}, U32.from_nat(Nt.Flat.code(s, k)), fits(s, k, h), a =>
    (%Equal.sym(U32, U32.shrn(High(a), Nu.n24()), U32{W.cat(8n, Nu.n24(), Top(), Word.zero(Nu.n24()))}, shr(a, Top())) : {U32.is_eq(_, 1) == True{} : Bool}; {==}))

def bits.low(x: U32) -> Word(8n):
  match x:
    case U32{+w}:
      Sd.Word.low(8n, Nu.n24(), w)

def has.no.of(c: Bool, +a: Word(Nu.n24()), +b: Word(8n), +h: {U32.is_lt(U32{W.cat(Nu.n24(), 8n, a, b)}, 16777216) == True{} : Bool}, e: {U32.is_eq(U32{W.cat(8n, Nu.n24(), b, Word.zero(Nu.n24()))}, 1) == c : Bool}) -> {c == False{} : Bool}:
  match c:
    case False{}:
      {==}
    case True{}:
      +g = {Equal.trans(Word(8n), b, Sd.Word.low(8n, Nu.n24(), W.cat(8n, Nu.n24(), b, Word.zero(Nu.n24()))), Top(), Equal.sym(Word(8n), Sd.Word.low(8n, Nu.n24(), W.cat(8n, Nu.n24(), b, Word.zero(Nu.n24()))), b, W.low.cat(8n, Nu.n24(), b, Word.zero(Nu.n24()))),
        Equal.cong(U32, Word(8n), x => bits.low(x), U32{W.cat(8n, Nu.n24(), b, Word.zero(Nu.n24()))}, 1, Q.eq.of(U32{W.cat(8n, Nu.n24(), b, Word.zero(Nu.n24()))}, 1, e))) : {b == Top() : Word(8n)}}
      Equal.trans(Bool, True{}, U32.is_lt(High(a), 16777216), False{}, (%g : {True{} == U32.is_lt(U32{W.cat(Nu.n24(), 8n, a, _)}, 16777216) : Bool}; Equal.sym(Bool, U32.is_lt(U32{W.cat(Nu.n24(), 8n, a, b)}, 16777216), True{}, h)), arr.high(a))

# a kind below that of every array is not one
def has.no(x: U32, h: {U32.is_lt(x, 16777216) == True{} : Bool}) -> {Has(x) == False{} : Bool}:
  match x:
    case U32{+w}:
      +a = Sd.Word.low(Nu.n24(), 8n, w)
      +b = Sd.Word.high(Nu.n24(), 8n, w)
      +e = {Equal.sym(Word(Nu.n32()), W.cat(Nu.n24(), 8n, a, b), w, W.cat.eta(Nu.n24(), 8n, w)) : {w == W.cat(Nu.n24(), 8n, a, b) : Word(Nu.n32())}}
      %Equal.sym(Word(Nu.n32()), w, W.cat(Nu.n24(), 8n, a, b), e) : {Has(U32{_}) == False{} : Bool}
      %Equal.sym(U32, U32.shrn(U32{W.cat(Nu.n24(), 8n, a, b)}, Nu.n24()), U32{W.cat(8n, Nu.n24(), b, Word.zero(Nu.n24()))}, shr(a, b)) : {U32.is_eq(_, 1) == False{} : Bool}
      has.no.of(U32.is_eq(U32{W.cat(8n, Nu.n24(), b, Word.zero(Nu.n24()))}, 1), a, b, (%e : {U32.is_lt(U32{_}, 16777216) == True{} : Bool}; h), {==})
