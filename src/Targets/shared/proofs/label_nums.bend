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
import ../../../Shared/proofs/sums.bend as U
import ../label.bend as Lb
import ./label_names.bend as O

# The first one
# -------------

# the number that is lo in its lowest 22 bits, and hi in the other 10
def Two(lo: Word(22n), hi: Word(10n)) -> U32:
  U32{W.cat(22n, 10n, lo, hi)}

# 2^22 in the bits from 22 on
def Mark() -> Word(10n):
  WCon{True{}, Word.zero(9n)}

def low(h: U32) -> Word(22n):
  match h:
    case U32{w}:
      Sd.Word.low(22n, 10n, w)

def cell.word(+w: Word(32n)) -> {Word.and(32n, w, W.cat(22n, 10n, W.ones(22n), Word.zero(10n))) == W.cat(22n, 10n, Sd.Word.low(22n, 10n, w), Word.zero(10n)) : Word(32n)}:
  +a = Sd.Word.low(22n, 10n, w)
  +b = Sd.Word.high(22n, 10n, w)
  %W.cat.eta(22n, 10n, w) : {Word.and(32n, _, W.cat(22n, 10n, W.ones(22n), Word.zero(10n))) == W.cat(22n, 10n, Sd.Word.low(22n, 10n, _), Word.zero(10n)) : Word(32n)}
  %Equal.sym(Word(22n), Sd.Word.low(22n, 10n, W.cat(22n, 10n, a, b)), a, W.low.cat(22n, 10n, a, b)) : {Word.and(32n, W.cat(22n, 10n, a, b), W.cat(22n, 10n, W.ones(22n), Word.zero(10n))) == W.cat(22n, 10n, _, Word.zero(10n)) : Word(32n)}
  Equal.trans(Word(32n), Word.and(32n, W.cat(22n, 10n, a, b), W.cat(22n, 10n, W.ones(22n), Word.zero(10n))), W.cat(22n, 10n, Word.and(22n, a, W.ones(22n)), Word.and(10n, b, Word.zero(10n))), W.cat(22n, 10n, a, Word.zero(10n)),
    W.and.cat(22n, 10n, a, W.ones(22n), b, Word.zero(10n)),
    (%Equal.sym(Word(22n), Word.and(22n, a, W.ones(22n)), a, W.and.ones(22n, a)) : {W.cat(22n, 10n, _, Word.and(10n, b, Word.zero(10n))) == W.cat(22n, 10n, a, Word.zero(10n)) : Word(32n)};
      (%Equal.sym(Word(10n), Word.and(10n, b, Word.zero(10n)), Word.zero(10n), W.and.zero(10n, b)) : {W.cat(22n, 10n, a, _) == W.cat(22n, 10n, a, Word.zero(10n)) : Word(32n)}; {==})))

# the bits that a label asks for
def cell.is(h: U32) -> {Lb.Label.cell(h) == Two(low(h), Word.zero(10n)) : U32}:
  match h:
    case U32{+w}:
      Equal.cong(Word(32n), U32, x => U32{x}, Word.and(32n, w, W.cat(22n, 10n, W.ones(22n), Word.zero(10n))), W.cat(22n, 10n, Sd.Word.low(22n, 10n, w), Word.zero(10n)), cell.word(w))

# the number of the first one with these bits
def First(h: U32) -> U32:
  U32.or(4194304, Lb.Label.cell(h))

def mark.word(+a: Word(22n)) -> {Word.or(32n, W.cat(22n, 10n, Word.zero(22n), Mark()), W.cat(22n, 10n, a, Word.zero(10n))) == W.cat(22n, 10n, a, Mark()) : Word(32n)}:
  Equal.trans(Word(32n), Word.or(32n, W.cat(22n, 10n, Word.zero(22n), Mark()), W.cat(22n, 10n, a, Word.zero(10n))), W.cat(22n, 10n, Word.or(22n, Word.zero(22n), a), Word.or(10n, Mark(), Word.zero(10n))), W.cat(22n, 10n, a, Mark()),
    W.or.cat(22n, 10n, Word.zero(22n), a, Mark(), Word.zero(10n)),
    (%Equal.sym(Word(22n), Word.or(22n, Word.zero(22n), a), a, W.zero.or(22n, a)) : {W.cat(22n, 10n, _, Mark()) == W.cat(22n, 10n, a, Mark()) : Word(32n)}; {==}))

def first.is(+h: U32) -> {First(h) == Two(low(h), Mark()) : U32}:
  %Equal.sym(U32, Lb.Label.cell(h), Two(low(h), Word.zero(10n)), cell.is(h)) : {U32.or(4194304, _) == Two(low(h), Mark()) : U32}
  Equal.cong(Word(32n), U32, x => U32{x}, Word.or(32n, W.cat(22n, 10n, Word.zero(22n), Mark()), W.cat(22n, 10n, low(h), Word.zero(10n))), W.cat(22n, 10n, low(h), Mark()), mark.word(low(h)))

# FACT: it is less than 2^25 - 1
def first.small(+h: U32) -> {U32.is_lt(First(h), 33554431) == True{} : Bool}:
  %Equal.sym(U32, First(h), Two(low(h), Mark()), first.is(h)) : {U32.is_lt(_, 33554431) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(32n, W.cat(22n, 10n, low(h), Mark()), W.cat(22n, 10n, W.ones(22n), WCon{True{}, WCon{True{}, WCon{True{}, Word.zero(7n)}}})), W.seq(Word.cmp(10n, Mark(), WCon{True{}, WCon{True{}, WCon{True{}, Word.zero(7n)}}}), Word.cmp(22n, low(h), W.ones(22n))),
      W.cmp.cat(22n, 10n, low(h), W.ones(22n), Mark(), WCon{True{}, WCon{True{}, WCon{True{}, Word.zero(7n)}}})) : {Cmp.is_lt(_) == True{} : Bool}
  {==}

# FACT: it is less than 2^24
def first.flat(+h: U32) -> {U32.is_lt(First(h), 16777216) == True{} : Bool}:
  %Equal.sym(U32, First(h), Two(low(h), Mark()), first.is(h)) : {U32.is_lt(_, 16777216) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(32n, W.cat(22n, 10n, low(h), Mark()), W.cat(22n, 10n, Word.zero(22n), WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(7n)}}})), W.seq(Word.cmp(10n, Mark(), WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(7n)}}}), Word.cmp(22n, low(h), Word.zero(22n))),
      W.cmp.cat(22n, 10n, low(h), Word.zero(22n), Mark(), WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(7n)}}})) : {Cmp.is_lt(_) == True{} : Bool}
  {==}

# FACT: it is less than 2^23, which no other one is
def first.low(+h: U32) -> {U32.is_lt(First(h), 8388608) == True{} : Bool}:
  %Equal.sym(U32, First(h), Two(low(h), Mark()), first.is(h)) : {U32.is_lt(_, 8388608) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(32n, W.cat(22n, 10n, low(h), Mark()), W.cat(22n, 10n, Word.zero(22n), WCon{False{}, WCon{True{}, Word.zero(8n)}})), W.seq(Word.cmp(10n, Mark(), WCon{False{}, WCon{True{}, Word.zero(8n)}}), Word.cmp(22n, low(h), Word.zero(22n))),
      W.cmp.cat(22n, 10n, low(h), Word.zero(22n), Mark(), WCon{False{}, WCon{True{}, Word.zero(8n)}})) : {Cmp.is_lt(_) == True{} : Bool}
  {==}

# FACT: it is not one of the first 66, which a target can give away itself
def first.big(+h: U32) -> {U32.is_le(66, First(h)) == True{} : Bool}:
  %Equal.sym(U32, First(h), Two(low(h), Mark()), first.is(h)) : {U32.is_le(66, _) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(32n, W.cat(22n, 10n, low(66), Word.zero(10n)), W.cat(22n, 10n, low(h), Mark())), W.seq(Word.cmp(10n, Word.zero(10n), Mark()), Word.cmp(22n, low(66), low(h))), W.cmp.cat(22n, 10n, low(66), low(h), Word.zero(10n), Mark())) : {Cmp.is_le(_) == True{} : Bool}
  {==}

def lows.eq(+g: U32, +h: U32, e: {First(g) == First(h) : U32}) -> {low(g) == low(h) : Word(22n)}:
  Equal.trans(Word(22n), low(g), low(Two(low(g), Mark())), low(h), Equal.sym(Word(22n), low(Two(low(g), Mark())), low(g), W.low.cat(22n, 10n, low(g), Mark())),
    Equal.trans(Word(22n), low(Two(low(g), Mark())), low(Two(low(h), Mark())), low(h), Equal.cong(U32, Word(22n), x => low(x), Two(low(g), Mark()), Two(low(h), Mark()),
      Equal.trans(U32, Two(low(g), Mark()), First(g), Two(low(h), Mark()), Equal.sym(U32, First(g), Two(low(g), Mark()), first.is(g)), Equal.trans(U32, First(g), First(h), Two(low(h), Mark()), e, first.is(h)))),
    W.low.cat(22n, 10n, low(h), Mark())))

# FACT: it says the bits
def first.inj(+g: U32, +h: U32, e: {First(g) == First(h) : U32}) -> {Lb.Label.cell(g) == Lb.Label.cell(h) : U32}:
  Equal.trans(U32, Lb.Label.cell(g), Two(low(g), Word.zero(10n)), Lb.Label.cell(h), cell.is(g), Equal.trans(U32, Two(low(g), Word.zero(10n)), Two(low(h), Word.zero(10n)), Lb.Label.cell(h),
    Equal.cong(Word(22n), U32, a => Two(a, Word.zero(10n)), low(g), low(h), lows.eq(g, h, e)), Equal.sym(U32, Lb.Label.cell(h), Two(low(h), Word.zero(10n)), cell.is(h))))

def fin.zero(b: Bool, c: Cmp, h: {Cmp.is_lt(c) == False{} : Bool}) -> {Cmp.is_lt(Word.cmp.fin(b, False{}, c)) == False{} : Bool}:
  match b c:
    case _ LT{}:
      h
    case False{} EQ{}:
      {==}
    case True{} EQ{}:
      {==}
    case _ GT{}:
      {==}

# nothing is less than 0
def not.zero(n: Nat, x: Word(n)) -> {Cmp.is_lt(Word.cmp(n, x, Word.zero(n))) == False{} : Bool}:
  match n x:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{b, +t}:
      fin.zero(b, Word.cmp(p, t, Word.zero(p)), not.zero(p, t))

# The other ones
# --------------

# the number of the one at the place j
def Second(j: Nat) -> U32:
  U32.or(8388608, U32.from_nat(j))

# the number that is lo in its lowest 23 bits, and hi in the other 9
def Four(lo: Word(23n), hi: Word(9n)) -> U32:
  U32{W.cat(23n, 9n, lo, hi)}

# 2^23 in the bits from 23 on
def High() -> Word(9n):
  WCon{True{}, Word.zero(8n)}

def high.word(+a: Word(23n)) -> {Word.or(32n, W.cat(23n, 9n, Word.zero(23n), High()), W.cat(23n, 9n, a, Word.zero(9n))) == W.cat(23n, 9n, a, High()) : Word(32n)}:
  Equal.trans(Word(32n), Word.or(32n, W.cat(23n, 9n, Word.zero(23n), High()), W.cat(23n, 9n, a, Word.zero(9n))), W.cat(23n, 9n, Word.or(23n, Word.zero(23n), a), Word.or(9n, High(), Word.zero(9n))), W.cat(23n, 9n, a, High()),
    W.or.cat(23n, 9n, Word.zero(23n), a, High(), Word.zero(9n)),
    (%Equal.sym(Word(23n), Word.or(23n, Word.zero(23n), a), a, W.zero.or(23n, a)) : {W.cat(23n, 9n, _, High()) == W.cat(23n, 9n, a, High()) : Word(32n)}; {==}))

# its bits: the 23 of j, then those of 2^23
def second.is(+j: Nat, +h: {N.fits(23n, j) == True{} : Bool}) -> {Second(j) == Four(N.from(23n, j), High()) : U32}:
  +e = {Equal.trans(U32, U32.from_nat(j), U32{N.from(32n, j)}, U32{W.cat(23n, 9n, N.from(23n, j), Word.zero(9n))}, N.u32.from(j),
    Equal.cong(Word(32n), U32, x => U32{x}, N.from(32n, j), W.cat(23n, 9n, N.from(23n, j), Word.zero(9n)),
      Equal.trans(Word(32n), N.from(32n, j), Sd.Word.pad(23n, 9n, N.from(23n, j)), W.cat(23n, 9n, N.from(23n, j), Word.zero(9n)),
        Equal.sym(Word(32n), Sd.Word.pad(23n, 9n, N.from(23n, j)), N.from(32n, j), N.pad(j, 23n, 9n, h)), W.pad.cat(23n, 9n, N.from(23n, j))))) : {U32.from_nat(j) == U32{W.cat(23n, 9n, N.from(23n, j), Word.zero(9n))} : U32}}
  %Equal.sym(U32, U32.from_nat(j), U32{W.cat(23n, 9n, N.from(23n, j), Word.zero(9n))}, e) : {U32.or(8388608, _) == Four(N.from(23n, j), High()) : U32}
  Equal.cong(Word(32n), U32, x => U32{x}, Word.or(32n, W.cat(23n, 9n, Word.zero(23n), High()), W.cat(23n, 9n, N.from(23n, j), Word.zero(9n))), W.cat(23n, 9n, N.from(23n, j), High()), high.word(N.from(23n, j)))

# FACT: it is 2^23 or more
def second.high(+j: Nat, +h: {N.fits(23n, j) == True{} : Bool}) -> {U32.is_lt(Second(j), 8388608) == False{} : Bool}:
  +a = N.from(23n, j)
  %Equal.sym(U32, Second(j), Four(a, High()), second.is(j, h)) : {U32.is_lt(_, 8388608) == False{} : Bool}
  %Equal.sym(Cmp, Word.cmp(32n, W.cat(23n, 9n, a, High()), W.cat(23n, 9n, Word.zero(23n), High())), W.seq(Word.cmp(9n, High(), High()), Word.cmp(23n, a, Word.zero(23n))), W.cmp.cat(23n, 9n, a, Word.zero(23n), High(), High())) : {Cmp.is_lt(_) == False{} : Bool}
  not.zero(23n, a)

# FACT: it is less than the least kind of a flat array
def second.flat(+j: Nat, +h: {N.fits(23n, j) == True{} : Bool}) -> {U32.is_lt(Second(j), 16777216) == True{} : Bool}:
  +a = N.from(23n, j)
  %Equal.sym(U32, Second(j), Four(a, High()), second.is(j, h)) : {U32.is_lt(_, 16777216) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(32n, W.cat(23n, 9n, a, High()), W.cat(23n, 9n, Word.zero(23n), WCon{False{}, WCon{True{}, Word.zero(7n)}})), W.seq(Word.cmp(9n, High(), WCon{False{}, WCon{True{}, Word.zero(7n)}}), Word.cmp(23n, a, Word.zero(23n))),
      W.cmp.cat(23n, 9n, a, Word.zero(23n), High(), WCon{False{}, WCon{True{}, Word.zero(7n)}})) : {Cmp.is_lt(_) == True{} : Bool}
  {==}

# FACT: it is less than 2^25 - 1
def second.small(+j: Nat, +h: {N.fits(23n, j) == True{} : Bool}) -> {U32.is_lt(Second(j), 33554431) == True{} : Bool}:
  Q.lt.trans(Second(j), 16777216, 33554431, second.flat(j, h), {==})

# FACT: it is not one of the first 66, which a target can give away itself
def second.big(+j: Nat, h: {N.fits(23n, j) == True{} : Bool}) -> {U32.is_le(66, Second(j)) == True{} : Bool}:
  +a = N.from(23n, j)
  %Equal.sym(U32, Second(j), Four(a, High()), second.is(j, h)) : {U32.is_le(66, _) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(32n, W.cat(23n, 9n, Sd.Word.low(23n, 9n, W.cat(23n, 9n, N.from(23n, 66n), Word.zero(9n))), Word.zero(9n)), W.cat(23n, 9n, a, High())),
      W.seq(Word.cmp(9n, Word.zero(9n), High()), Word.cmp(23n, Sd.Word.low(23n, 9n, W.cat(23n, 9n, N.from(23n, 66n), Word.zero(9n))), a)),
      W.cmp.cat(23n, 9n, Sd.Word.low(23n, 9n, W.cat(23n, 9n, N.from(23n, 66n), Word.zero(9n))), a, Word.zero(9n), High())) : {Cmp.is_le(_) == True{} : Bool}
  {==}

def low23(h: U32) -> Word(23n):
  match h:
    case U32{w}:
      Sd.Word.low(23n, 9n, w)

# FACT: it says the place
def second.inj(+i: Nat, +j: Nat, +hi: {N.fits(23n, i) == True{} : Bool}, +hj: {N.fits(23n, j) == True{} : Bool}, e: {Second(i) == Second(j) : U32}) -> {i == j : Nat}:
  +a = N.from(23n, i)
  +b = N.from(23n, j)
  +la = {Equal.trans(Word(23n), low23(Second(i)), low23(Four(a, High())), a, Equal.cong(U32, Word(23n), x => low23(x), Second(i), Four(a, High()), second.is(i, hi)), W.low.cat(23n, 9n, a, High())) : {low23(Second(i)) == a : Word(23n)}}
  +lb = {Equal.trans(Word(23n), low23(Second(j)), low23(Four(b, High())), b, Equal.cong(U32, Word(23n), x => low23(x), Second(j), Four(b, High()), second.is(j, hj)), W.low.cat(23n, 9n, b, High())) : {low23(Second(j)) == b : Word(23n)}}
  +ab = {Equal.trans(Word(23n), a, low23(Second(i)), b, Equal.sym(Word(23n), low23(Second(i)), a, la), Equal.trans(Word(23n), low23(Second(i)), low23(Second(j)), b, Equal.cong(U32, Word(23n), x => low23(x), Second(i), Second(j), e), lb)) : {a == b : Word(23n)}}
  Equal.trans(Nat, i, N.to(23n, a), j, Equal.sym(Nat, N.to(23n, a), i, N.fits.eq(23n, i, hi)),
    Equal.trans(Nat, N.to(23n, a), N.to(23n, b), j, Equal.cong(Word(23n), Nat, x => N.to(23n, x), a, b, ab), N.fits.eq(23n, j, hj)))

# FACT: it is not the number of a first one
def second.first(-G: Type, +j: Nat, +h: U32, hj: {N.fits(23n, j) == True{} : Bool}, e: {Second(j) == First(h) : U32}) -> G:
  K.ft(G, Equal.trans(Bool, True{}, U32.is_lt(First(h), 8388608), False{}, Equal.sym(Bool, U32.is_lt(First(h), 8388608), True{}, first.low(h)), (%e : {U32.is_lt(_, 8388608) == False{} : Bool}; second.high(j, hj))))
