# Link: the numbers of labels
# ===========================
#
# A label that is the first one with its 22 bits c has the number 2^22 + c. The other ones
# have 2^23 and their place, and there are fewer than 2^23 of them. So the first ones are less
# than 2^23, the other ones are not, and all of them are less than 2^24, the least kind of a
# flat array.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/word.bend as W
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/u32.bend as U321
import ../label.bend as Lb
import ../../../Shared/proofs/nums.bend as Nu

# The first one
# -------------

# the number that is lo in its lowest 22 bits, and hi in the other 10
def Two(lo: Word(Nu.n22()), hi: Word(10n)) -> U32:
  U32{W.cat(Nu.n22(), 10n, lo, hi)}

# 2^22 in the bits from 22 on
def Mark() -> Word(10n):
  WCon{True{}, Word.zero(9n)}

def low(h: U32) -> Word(Nu.n22()):
  match h:
    case U32{w}:
      Sd.Word.low(Nu.n22(), 10n, w)

def cell.word(+w: Word(Nu.n32())) -> {Word.and(Nu.n32(), w, W.cat(Nu.n22(), 10n, W.ones(Nu.n22()), Word.zero(10n))) == W.cat(Nu.n22(), 10n, Sd.Word.low(Nu.n22(), 10n, w), Word.zero(10n)) : Word(Nu.n32())}:
  +a = Sd.Word.low(Nu.n22(), 10n, w)
  +b = Sd.Word.high(Nu.n22(), 10n, w)
  %W.cat.eta(Nu.n22(), 10n, w) : {Word.and(Nu.n32(), _, W.cat(Nu.n22(), 10n, W.ones(Nu.n22()), Word.zero(10n))) == W.cat(Nu.n22(), 10n, Sd.Word.low(Nu.n22(), 10n, _), Word.zero(10n)) : Word(Nu.n32())}
  %Equal.sym(Word(Nu.n22()), Sd.Word.low(Nu.n22(), 10n, W.cat(Nu.n22(), 10n, a, b)), a, W.low.cat(Nu.n22(), 10n, a, b)) : {Word.and(Nu.n32(), W.cat(Nu.n22(), 10n, a, b), W.cat(Nu.n22(), 10n, W.ones(Nu.n22()), Word.zero(10n))) == W.cat(Nu.n22(), 10n, _, Word.zero(10n)) : Word(Nu.n32())}
  %Equal.sym(Word(Nu.n32()), Word.and(Nu.n32(), W.cat(Nu.n22(), 10n, a, b), W.cat(Nu.n22(), 10n, W.ones(Nu.n22()), Word.zero(10n))), W.cat(Nu.n22(), 10n, Word.and(Nu.n22(), a, W.ones(Nu.n22())), Word.and(10n, b, Word.zero(10n))),
    W.and.cat(Nu.n22(), 10n, a, W.ones(Nu.n22()), b, Word.zero(10n))) : {_ == W.cat(Nu.n22(), 10n, a, Word.zero(10n)) : Word(Nu.n32())}
  %Equal.sym(Word(Nu.n22()), Word.and(Nu.n22(), a, W.ones(Nu.n22())), a, W.and.ones(Nu.n22(), a)) : {W.cat(Nu.n22(), 10n, _, Word.and(10n, b, Word.zero(10n))) == W.cat(Nu.n22(), 10n, a, Word.zero(10n)) : Word(Nu.n32())}
  %Equal.sym(Word(10n), Word.and(10n, b, Word.zero(10n)), Word.zero(10n), W.and.zero(10n, b)) : {W.cat(Nu.n22(), 10n, a, _) == W.cat(Nu.n22(), 10n, a, Word.zero(10n)) : Word(Nu.n32())}
  {==}

# the bits that a label asks for
def cell.is(h: U32) -> {Lb.Label.cell(h) == Two(low(h), Word.zero(10n)) : U32}:
  match h:
    case U32{+w}:
      Equal.cong(Word(Nu.n32()), U32, x => U32{x}, Word.and(Nu.n32(), w, W.cat(Nu.n22(), 10n, W.ones(Nu.n22()), Word.zero(10n))), W.cat(Nu.n22(), 10n, Sd.Word.low(Nu.n22(), 10n, w), Word.zero(10n)), cell.word(w))

# the number of the first one with these bits
def First(h: U32) -> U32:
  U32.or(4194304, Lb.Label.cell(h))

def first.is(+h: U32) -> {First(h) == Two(low(h), Mark()) : U32}:
  %Equal.sym(U32, Lb.Label.cell(h), Two(low(h), Word.zero(10n)), cell.is(h)) : {U32.or(4194304, _) == Two(low(h), Mark()) : U32}
  %Equal.sym(Word(Nu.n32()), Word.or(Nu.n32(), W.cat(Nu.n22(), 10n, Word.zero(Nu.n22()), Mark()), W.cat(Nu.n22(), 10n, low(h), Word.zero(10n))),
    W.cat(Nu.n22(), 10n, Word.or(Nu.n22(), Word.zero(Nu.n22()), low(h)), Word.or(10n, Mark(), Word.zero(10n))),
    W.or.cat(Nu.n22(), 10n, Word.zero(Nu.n22()), low(h), Mark(), Word.zero(10n))) : {U32{_} == Two(low(h), Mark()) : U32}
  %Equal.sym(Word(Nu.n22()), Word.or(Nu.n22(), Word.zero(Nu.n22()), low(h)), low(h), W.zero.or(Nu.n22(), low(h))) : {U32{W.cat(Nu.n22(), 10n, _, Mark())} == Two(low(h), Mark()) : U32}
  {==}

# FACT: it is less than 2^23, which no other one is
def first.low(+h: U32) -> {U32.is_lt(First(h), 8388608) == True{} : Bool}:
  %Equal.sym(U32, First(h), Two(low(h), Mark()), first.is(h)) : {U32.is_lt(_, 8388608) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(Nu.n32(), W.cat(Nu.n22(), 10n, low(h), Mark()), W.cat(Nu.n22(), 10n, Word.zero(Nu.n22()), WCon{False{}, WCon{True{}, Word.zero(8n)}})),
    W.seq(Word.cmp(10n, Mark(), WCon{False{}, WCon{True{}, Word.zero(8n)}}), Word.cmp(Nu.n22(), low(h), Word.zero(Nu.n22()))),
    W.cmp.cat(Nu.n22(), 10n, low(h), Word.zero(Nu.n22()), Mark(), WCon{False{}, WCon{True{}, Word.zero(8n)}})) : {Cmp.is_lt(_) == True{} : Bool}
  {==}

# FACT: it is less than 2^24
def first.flat(+h: U32) -> {U32.is_lt(First(h), 16777216) == True{} : Bool}:
  Q.lt.trans(First(h), 8388608, 16777216, first.low(h), {==})

# FACT: it is less than 2^25 - 1
def first.small(+h: U32) -> {U32.is_lt(First(h), 33554431) == True{} : Bool}:
  Q.lt.trans(First(h), 8388608, 33554431, first.low(h), {==})

# FACT: it is not one of the first 66, which a target can give away itself
def first.big(+h: U32) -> {U32.is_le(66, First(h)) == True{} : Bool}:
  %Equal.sym(U32, First(h), Two(low(h), Mark()), first.is(h)) : {U32.is_le(66, _) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(Nu.n32(), W.cat(Nu.n22(), 10n, low(66), Word.zero(10n)), W.cat(Nu.n22(), 10n, low(h), Mark())), W.seq(Word.cmp(10n, Word.zero(10n), Mark()), Word.cmp(Nu.n22(), low(66), low(h))), W.cmp.cat(Nu.n22(), 10n, low(66), low(h), Word.zero(10n), Mark())) : {Cmp.is_le(_) == True{} : Bool}
  {==}

# FACT: it says the bits
def first.inj(+g: U32, +h: U32, e: {First(g) == First(h) : U32}) -> {Lb.Label.cell(g) == Lb.Label.cell(h) : U32}:
  %Equal.sym(U32, Lb.Label.cell(g), Two(low(g), Word.zero(10n)), cell.is(g)) : {_ == Lb.Label.cell(h) : U32}
  %Equal.sym(U32, Lb.Label.cell(h), Two(low(h), Word.zero(10n)), cell.is(h)) : {Two(low(g), Word.zero(10n)) == _ : U32}
  +el : {low(g) == low(h) : Word(Nu.n22())} =
    (%W.low.cat(Nu.n22(), 10n, low(g), Mark()) : {_ == low(h) : Word(Nu.n22())};
     %W.low.cat(Nu.n22(), 10n, low(h), Mark()) : {low(Two(low(g), Mark())) == _ : Word(Nu.n22())};
     %first.is(g) : {low(_) == low(Two(low(h), Mark())) : Word(Nu.n22())};
     %first.is(h) : {low(First(g)) == low(_) : Word(Nu.n22())};
     Equal.cong(U32, Word(Nu.n22()), x => low(x), First(g), First(h), e))
  Equal.cong(Word(Nu.n22()), U32, a => Two(a, Word.zero(10n)), low(g), low(h), el)

def ge.not_lt(c: Cmp, h: {Cmp.is_ge(c) == True{} : Bool}) -> {Cmp.is_lt(c) == False{} : Bool}:
  match c h:
    case LT{} h0:
      K.ff({True{} == False{} : Bool}, h0)
    case EQ{} _:
      {==}
    case GT{} _:
      {==}

# nothing is less than 0
def not.zero(+n: Nat, +x: Word(n)) -> {Cmp.is_lt(Word.cmp(n, x, Word.zero(n))) == False{} : Bool}:
  ge.not_lt(Word.cmp(n, x, Word.zero(n)), U321.ge.zero(n, x))

# The other ones
# --------------

# the number of the one at the place j
def Second(j: Nat) -> U32:
  U32.or(8388608, U32.from_nat(j))

# the number that is lo in its lowest 23 bits, and hi in the other 9
def Four(lo: Word(Nu.n23()), hi: Word(9n)) -> U32:
  U32{W.cat(Nu.n23(), 9n, lo, hi)}

# 2^23 in the bits from 23 on
def High() -> Word(9n):
  WCon{True{}, Word.zero(8n)}

# its bits: the 23 of j, then those of 2^23
def second.is(+j: Nat, +h: {N.fits(Nu.n23(), j) == True{} : Bool}) -> {Second(j) == Four(N.from(Nu.n23(), j), High()) : U32}:
  +a = N.from(Nu.n23(), j)
  %Equal.sym(U32, U32.from_nat(j), U32{N.from(Nu.n32(), j)}, N.u32.from(j)) : {U32.or(8388608, _) == Four(a, High()) : U32}
  %N.pad(j, Nu.n23(), 9n, h) : {U32.or(8388608, U32{_}) == Four(a, High()) : U32}
  %Equal.sym(Word(Nu.n32()), Sd.Word.pad(Nu.n23(), 9n, a), W.cat(Nu.n23(), 9n, a, Word.zero(9n)), W.pad.cat(Nu.n23(), 9n, a)) : {U32.or(8388608, U32{_}) == Four(a, High()) : U32}
  %Equal.sym(Word(Nu.n32()), Word.or(Nu.n32(), W.cat(Nu.n23(), 9n, Word.zero(Nu.n23()), High()), W.cat(Nu.n23(), 9n, a, Word.zero(9n))),
    W.cat(Nu.n23(), 9n, Word.or(Nu.n23(), Word.zero(Nu.n23()), a), Word.or(9n, High(), Word.zero(9n))),
    W.or.cat(Nu.n23(), 9n, Word.zero(Nu.n23()), a, High(), Word.zero(9n))) : {U32{_} == Four(a, High()) : U32}
  %Equal.sym(Word(Nu.n23()), Word.or(Nu.n23(), Word.zero(Nu.n23()), a), a, W.zero.or(Nu.n23(), a)) : {U32{W.cat(Nu.n23(), 9n, _, High())} == Four(a, High()) : U32}
  {==}

# FACT: it is 2^23 or more
def second.high(+j: Nat, +h: {N.fits(Nu.n23(), j) == True{} : Bool}) -> {U32.is_lt(Second(j), 8388608) == False{} : Bool}:
  +a = N.from(Nu.n23(), j)
  %Equal.sym(U32, Second(j), Four(a, High()), second.is(j, h)) : {U32.is_lt(_, 8388608) == False{} : Bool}
  %Equal.sym(Cmp, Word.cmp(Nu.n32(), W.cat(Nu.n23(), 9n, a, High()), W.cat(Nu.n23(), 9n, Word.zero(Nu.n23()), High())), W.seq(Word.cmp(9n, High(), High()), Word.cmp(Nu.n23(), a, Word.zero(Nu.n23()))), W.cmp.cat(Nu.n23(), 9n, a, Word.zero(Nu.n23()), High(), High())) : {Cmp.is_lt(_) == False{} : Bool}
  not.zero(Nu.n23(), a)

# FACT: it is less than the least kind of a flat array
def second.flat(+j: Nat, +h: {N.fits(Nu.n23(), j) == True{} : Bool}) -> {U32.is_lt(Second(j), 16777216) == True{} : Bool}:
  +a = N.from(Nu.n23(), j)
  %Equal.sym(U32, Second(j), Four(a, High()), second.is(j, h)) : {U32.is_lt(_, 16777216) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(Nu.n32(), W.cat(Nu.n23(), 9n, a, High()), W.cat(Nu.n23(), 9n, Word.zero(Nu.n23()), WCon{False{}, WCon{True{}, Word.zero(7n)}})), W.seq(Word.cmp(9n, High(), WCon{False{}, WCon{True{}, Word.zero(7n)}}), Word.cmp(Nu.n23(), a, Word.zero(Nu.n23()))),
    W.cmp.cat(Nu.n23(), 9n, a, Word.zero(Nu.n23()), High(), WCon{False{}, WCon{True{}, Word.zero(7n)}})) : {Cmp.is_lt(_) == True{} : Bool}
  {==}

# FACT: it is less than 2^25 - 1
def second.small(+j: Nat, +h: {N.fits(Nu.n23(), j) == True{} : Bool}) -> {U32.is_lt(Second(j), 33554431) == True{} : Bool}:
  Q.lt.trans(Second(j), 16777216, 33554431, second.flat(j, h), {==})

# FACT: it is not one of the first 66, which a target can give away itself
def second.big(+j: Nat, h: {N.fits(Nu.n23(), j) == True{} : Bool}) -> {U32.is_le(66, Second(j)) == True{} : Bool}:
  +a = N.from(Nu.n23(), j)
  %Equal.sym(U32, Second(j), Four(a, High()), second.is(j, h)) : {U32.is_le(66, _) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(Nu.n32(), W.cat(Nu.n23(), 9n, N.from(Nu.n23(), Nu.n66()), Word.zero(9n)), W.cat(Nu.n23(), 9n, a, High())),
    W.seq(Word.cmp(9n, Word.zero(9n), High()), Word.cmp(Nu.n23(), N.from(Nu.n23(), Nu.n66()), a)),
    W.cmp.cat(Nu.n23(), 9n, N.from(Nu.n23(), Nu.n66()), a, Word.zero(9n), High())) : {Cmp.is_le(_) == True{} : Bool}
  {==}

def low23(h: U32) -> Word(Nu.n23()):
  match h:
    case U32{w}:
      Sd.Word.low(Nu.n23(), 9n, w)

# FACT: it says the place
def second.inj(+i: Nat, +j: Nat, +hi: {N.fits(Nu.n23(), i) == True{} : Bool}, +hj: {N.fits(Nu.n23(), j) == True{} : Bool}, e: {Second(i) == Second(j) : U32}) -> {i == j : Nat}:
  +a = N.from(Nu.n23(), i)
  +b = N.from(Nu.n23(), j)
  %N.fits.eq(Nu.n23(), i, hi) : {_ == j : Nat}
  %N.fits.eq(Nu.n23(), j, hj) : {N.to(Nu.n23(), a) == _ : Nat}
  +ab : {a == b : Word(Nu.n23())} =
    (%W.low.cat(Nu.n23(), 9n, a, High()) : {_ == b : Word(Nu.n23())};
     %W.low.cat(Nu.n23(), 9n, b, High()) : {low23(Four(a, High())) == _ : Word(Nu.n23())};
     %second.is(i, hi) : {low23(_) == low23(Four(b, High())) : Word(Nu.n23())};
     %second.is(j, hj) : {low23(Second(i)) == low23(_) : Word(Nu.n23())};
     Equal.cong(U32, Word(Nu.n23()), x => low23(x), Second(i), Second(j), e))
  Equal.cong(Word(Nu.n23()), Nat, x => N.to(Nu.n23(), x), a, b, ab)

# FACT: it is not the number of a first one
def second.first(-G: Type, +j: Nat, +h: U32, hj: {N.fits(Nu.n23(), j) == True{} : Bool}, e: {Second(j) == First(h) : U32}) -> G:
  K.ft(G, (%first.low(h) : {_ == False{} : Bool}; (%e : {U32.is_lt(_, 8388608) == False{} : Bool}; second.high(j, hj))))
