# Link: the kind of a flat array
# ==============================
#
# Its bits from 24 on are those of 2^24, which is more than the number of any label.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../shared/proofs/leb.bend as L
import ../../../../Shared/proofs/sums.bend as U
import ./tag.bend as Tg
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/split.bend as By
import ../../../Spirv/Link/proofs/terms.bend as Te

# x is the code of a flat array
def Fits(x: U32) -> Data:
  K.Yes(U32.is_lt(x, 16777216))

# 2^24, in the bits from 24 on
def Top() -> Word(8n):
  WCon{True{}, Word.zero(7n)}

def Of(a: Word(24n)) -> U32:
  U32{W.cat.of3(a)}

def High(a: Word(24n)) -> U32:
  U32{W.cat(24n, 8n, a, Top())}

def of(x: U32, h: Fits(x)) -> Sigma<&2, &2, Word(24n), a => {x == Of(a) : U32}>:
  match x:
    case U32{+w}:
      +a = Sd.Word.low(24n, 8n, w)
      +b = Sd.Word.high(24n, 8n, w)
      +e = {Equal.sym(Word(32n), W.cat(24n, 8n, a, b), w, W.cat.eta(24n, 8n, w)) : {w == W.cat(24n, 8n, a, b) : Word(32n)}}
      (a, (%Tg.above(24n, 7n, a, b, (%e : K.Yes(Cmp.is_lt(Word.cmp(32n, _, W.cat(24n, 8n, Word.zero(24n), L.one(8n))))); h : K.Yes(Cmp.is_lt(Word.cmp(32n, W.cat(24n, 8n, a, b), W.cat(24n, 8n, Word.zero(24n), L.one(8n))))))) :
          {x == U32{W.cat(24n, 8n, a, _)} : U32};
        (%e : {U32{w} == U32{_} : U32}; {==}) : {x == Of(a) : U32}))

def bits(+a: Word(24n)) -> {U32.or(16777216, Of(a)) == High(a) : U32}:
  -t1 = Word.or(32n, W.cat(24n, 8n, Word.zero(24n), Top()), W.cat.of3(a))
  %Equal.trans(Word(32n), t1, W.cat(24n, 8n, Word.or(24n, Word.zero(24n), a), Word.or(8n, Top(), Word.zero(8n))), W.cat(24n, 8n, a, Top()),
      W.or.cat(24n, 8n, Word.zero(24n), a, Top(), Word.zero(8n)),
      (%Equal.sym(Word(24n), Word.or(24n, Word.zero(24n), a), a, W.zero.or(24n, a)) : {W.cat(24n, 8n, _, Top()) == W.cat(24n, 8n, a, Top()) : Word(32n)}; {==})) : {U32{t1} == U32{_} : U32}
  {==}

def any(-G: U32 -> Data, +x: U32, f: Fits(x), h: @+a: Word(24n) -> G(High(a))) -> G(U32.or(16777216, x)):
  {\{Tuple: +a2 => e => (%Equal.sym(U32, x, Of(a2), e) : G(U32.or(16777216, _)); %Equal.sym(U32, U32.or(16777216, Of(a2)), High(a2), bits(a2)) : G(_); h(a2)); \{}} : @p2: Sigma<&2, &2, Word(24n), a3 => {x == Of(a3) : U32}> -> G(U32.or(16777216, x))}(of(x, f))

def arr.high(+a: Word(24n)) -> K.No(U32.is_lt(High(a), 16777216)):
  %Equal.sym(Cmp, Word.cmp(32n, W.cat(24n, 8n, a, Top()), W.cat(24n, 8n, Word.zero(24n), Top())), W.seq(Word.cmp(8n, Top(), Top()), Te.cmp.of2(a)),
      W.cmp.cat(24n, 8n, a, Word.zero(24n), Top(), Top())) : K.No(Cmp.is_lt(_))
  By.cmp(Te.cmp.of2(a), a2 => @h: K.Yes(Cmp.is_ge(a2)) -> K.No(Cmp.is_lt(a2)), h => K.ff(K.No(Cmp.is_lt(LT{})), h), h => {==}, h => {==})(U321.ge.zero(24n, a))

# Of a word
# ---------

def fits(+s: Nat, +k: Nat, +h: K.Yes(Nt.Flat.fits(s, k))) -> Fits(Te.from_nat.of4(s, k)):
  +a = Nat.is_le(k, Nt.Flat.depth())
  +b = Nt.Flat.is_at(k, s)
  +x = Te.is_lt.of3(s, k)
  +z = Nt.Nat.fits(Nt.Flat.code(s, k))
  K.and.r(a && b, x, K.and.l((a && b) && x, z, h))

def few(+s: Nat, +k: Nat, h: K.Yes(Nt.Flat.fits(s, k))) -> Tg.Few(Em.Flat.kind(s, k)):
  any(x => Tg.Few(x), Te.from_nat.of4(s, k), fits(s, k, h), +a => (%Equal.sym(Cmp, Word.cmp(32n, W.cat(24n, 8n, a, Top()), W.cat(24n, 8n, Word.zero(24n), WCon{False{}, L.one(7n)})), W.seq(Word.cmp(8n, Top(), WCon{False{}, L.one(7n)}), Te.cmp.of2(a)), W.cmp.cat(24n, 8n, a, Word.zero(24n), Top(), WCon{False{}, L.one(7n)})) : K.Yes(Cmp.is_lt(_)); {==}))

def not.lt(a: U32, b: U32, h: K.No(U32.is_lt(a, b))) -> K.Yes(U32.is_le(b, a)):
  match a b:
    case U32{+x} U32{+y}:
      %Equal.sym(Cmp, Word.cmp(32n, y, x), Nat.cmp(N.to(32n, y), N.to(32n, x)), Q.cmp.to(32n, y, x)) : K.Yes(Cmp.is_le(_))
      K.lt.not(N.to(32n, x), N.to(32n, y), (%Q.cmp.to(32n, x, y) : K.No(Cmp.is_lt(_)); h : K.No(Nat.is_lt(N.to(32n, x), N.to(32n, y)))))

def past(+j: U32, +s: Nat, +k: Nat, h: K.Yes(Nt.Flat.fits(s, k)), hj: K.Yes(U32.is_lt(j, 16777216))) -> K.Yes(U32.is_lt(j, Em.Flat.kind(s, k))):
  Q.lt.le.trans(j, 16777216, Em.Flat.kind(s, k), hj, not.lt(Em.Flat.kind(s, k), 16777216, any(x => K.No(U32.is_lt(x, 16777216)), Te.from_nat.of4(s, k), fits(s, k, h), a => arr.high(a))))

# it is no number below that
def ne(+s: Nat, +k: Nat, +j: U32, h: K.Yes(Nt.Flat.fits(s, k)), hj: K.Yes(U32.is_lt(j, 16777216))) -> K.No(U32.is_eq(Em.Flat.kind(s, k), j)):
  Q.eq.sym(j, Em.Flat.kind(s, k), False{}, Q.lt.ne(j, Em.Flat.kind(s, k), past(j, s, k, h, hj)))

# The test of an array: the highest bit of the kind
# --------------------------------------------------

def Has(k: U32) -> Bool:
  U32.is_eq(U32.shrn(k, 24n), 1)

def shr(a: Word(24n), b: Word(8n)) -> {U32.shrn(U32{W.cat(24n, 8n, a, b)}, 24n) == U32{W.cat.of5(b)} : U32}:
  match a b:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

# a kind below that of every array is not one
def has.no(x: U32, h: K.Yes(U32.is_lt(x, 16777216))) -> K.No(Has(x)):
  match x:
    case U32{+w}:
      +a = Sd.Word.low(24n, 8n, w)
      +b = Sd.Word.high(24n, 8n, w)
      -t1 = W.cat(24n, 8n, a, b)
      +e = {Equal.sym(Word(32n), t1, w, W.cat.eta(24n, 8n, w)) : {w == t1 : Word(32n)}}
      %Equal.sym(Word(32n), w, t1, e) : K.No(Has(U32{_}))
      %Equal.sym(U32, U32.shrn(U32{t1}, 24n), U32{W.cat.of5(b)}, shr(a, b)) : K.No(U32.is_eq(_, 1))
      By.bool.of(U32.is_eq(U32{W.cat.of5(b)}, 1), c => K.No(c), e2 => (+g = {Equal.trans(Word(8n), b, Sd.Word.low(8n, 24n, W.cat.of5(b)), Top(), Equal.sym(Word(8n), Sd.Word.low(8n, 24n, W.cat.of5(b)), b, W.low.cat(8n, 24n, b, Word.zero(24n))), Equal.cong(U32, Word(8n), x2 => {\{U32: w2 => Sd.Word.low(8n, 24n, w2); \{}} : @x3: U32 -> Word(8n)}(x2), U32{W.cat.of5(b)}, 1, Q.eq.of(U32{W.cat.of5(b)}, 1, e2))) : {b == Top() : Word(8n)}}; (%arr.high(a) : {True{} == _ : Bool}; (%g : {True{} == U32.is_lt(U32{W.cat(24n, 8n, a, _)}, 16777216) : Bool}; Equal.sym(Bool, U32.is_lt(U32{t1}, 16777216), True{}, (%e : K.Yes(U32.is_lt(U32{_}, 16777216)); h))))), e2 => {==})
