# Link: the numbers of labels
# ===========================
#
# A label that is the first one with its 23 bits c has the number 2^23 + c. The other ones
# have 2^24 and their place, and there are fewer than 2^24 of them. So the first ones are less
# than 2^24, the other ones are not, and all of them are less than 2^25, the least kind of a
# flat array.

import Base
import ../../../Shared/shared.bend as Sd
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/word.bend as W
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/numop.bend as Q
import ../../shared/wasm/sums.bend as U
import ../impl.bend as Lk
import ./num_order.bend as O

# The first one
# -------------

# the number that is lo in its lowest 23 bits, and hi in the other 9
def Two(lo: Word(23n), hi: Word(9n)) -> U32:
  U32{W.cat(23n, 9n, lo, hi)}

# 2^23 in the bits from 23 on
def Mark() -> Word(9n):
  WCon{True{}, Word.zero(8n)}

def low(h: U32) -> Word(23n):
  match h:
    case U32{w}:
      Sd.Word.low(23n, 9n, w)

def cell.word(+w: Word(32n)) -> {Word.and(32n, w, W.cat(23n, 9n, W.ones(23n), Word.zero(9n))) == W.cat(23n, 9n, Sd.Word.low(23n, 9n, w), Word.zero(9n)) : Word(32n)}:
  +a = Sd.Word.low(23n, 9n, w)
  +b = Sd.Word.high(23n, 9n, w)
  %W.cat.eta(23n, 9n, w) : {Word.and(32n, _, W.cat(23n, 9n, W.ones(23n), Word.zero(9n))) == W.cat(23n, 9n, Sd.Word.low(23n, 9n, _), Word.zero(9n)) : Word(32n)}
  %Equal.sym(Word(23n), Sd.Word.low(23n, 9n, W.cat(23n, 9n, a, b)), a, W.low.cat(23n, 9n, a, b)) : {Word.and(32n, W.cat(23n, 9n, a, b), W.cat(23n, 9n, W.ones(23n), Word.zero(9n))) == W.cat(23n, 9n, _, Word.zero(9n)) : Word(32n)}
  Equal.trans(Word(32n), Word.and(32n, W.cat(23n, 9n, a, b), W.cat(23n, 9n, W.ones(23n), Word.zero(9n))), W.cat(23n, 9n, Word.and(23n, a, W.ones(23n)), Word.and(9n, b, Word.zero(9n))), W.cat(23n, 9n, a, Word.zero(9n)),
    W.and.cat(23n, 9n, a, W.ones(23n), b, Word.zero(9n)),
    (%Equal.sym(Word(23n), Word.and(23n, a, W.ones(23n)), a, W.and.ones(23n, a)) : {W.cat(23n, 9n, _, Word.and(9n, b, Word.zero(9n))) == W.cat(23n, 9n, a, Word.zero(9n)) : Word(32n)};
      (%Equal.sym(Word(9n), Word.and(9n, b, Word.zero(9n)), Word.zero(9n), W.and.zero(9n, b)) : {W.cat(23n, 9n, a, _) == W.cat(23n, 9n, a, Word.zero(9n)) : Word(32n)}; {==})))

# the bits that a label asks for
def cell.is(h: U32) -> {Lk.Label.cell(h) == Two(low(h), Word.zero(9n)) : U32}:
  match h:
    case U32{+w}:
      Equal.cong(Word(32n), U32, x => U32{x}, Word.and(32n, w, W.cat(23n, 9n, W.ones(23n), Word.zero(9n))), W.cat(23n, 9n, Sd.Word.low(23n, 9n, w), Word.zero(9n)), cell.word(w))

# the number of the first one with these bits
def First(h: U32) -> U32:
  U32.or(8388608, Lk.Label.cell(h))

def mark.word(+a: Word(23n)) -> {Word.or(32n, W.cat(23n, 9n, Word.zero(23n), Mark()), W.cat(23n, 9n, a, Word.zero(9n))) == W.cat(23n, 9n, a, Mark()) : Word(32n)}:
  Equal.trans(Word(32n), Word.or(32n, W.cat(23n, 9n, Word.zero(23n), Mark()), W.cat(23n, 9n, a, Word.zero(9n))), W.cat(23n, 9n, Word.or(23n, Word.zero(23n), a), Word.or(9n, Mark(), Word.zero(9n))), W.cat(23n, 9n, a, Mark()),
    W.or.cat(23n, 9n, Word.zero(23n), a, Mark(), Word.zero(9n)),
    (%Equal.sym(Word(23n), Word.or(23n, Word.zero(23n), a), a, W.zero.or(23n, a)) : {W.cat(23n, 9n, _, Mark()) == W.cat(23n, 9n, a, Mark()) : Word(32n)}; {==}))

def first.is(+h: U32) -> {First(h) == Two(low(h), Mark()) : U32}:
  %Equal.sym(U32, Lk.Label.cell(h), Two(low(h), Word.zero(9n)), cell.is(h)) : {U32.or(8388608, _) == Two(low(h), Mark()) : U32}
  Equal.cong(Word(32n), U32, x => U32{x}, Word.or(32n, W.cat(23n, 9n, Word.zero(23n), Mark()), W.cat(23n, 9n, low(h), Word.zero(9n))), W.cat(23n, 9n, low(h), Mark()), mark.word(low(h)))

# FACT: it is less than 2^26 - 1
def first.small(+h: U32) -> {U32.is_lt(First(h), 67108863) == True{} : Bool}:
  %Equal.sym(U32, First(h), Two(low(h), Mark()), first.is(h)) : {U32.is_lt(_, 67108863) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(32n, W.cat(23n, 9n, low(h), Mark()), W.cat(23n, 9n, W.ones(23n), WCon{True{}, WCon{True{}, WCon{True{}, Word.zero(6n)}}})), W.seq(Word.cmp(9n, Mark(), WCon{True{}, WCon{True{}, WCon{True{}, Word.zero(6n)}}}), Word.cmp(23n, low(h), W.ones(23n))),
      W.cmp.cat(23n, 9n, low(h), W.ones(23n), Mark(), WCon{True{}, WCon{True{}, WCon{True{}, Word.zero(6n)}}})) : {Cmp.is_lt(_) == True{} : Bool}
  {==}

# FACT: it is less than 2^25, the least kind of a flat array
def first.flat(+h: U32) -> {U32.is_lt(First(h), 33554432) == True{} : Bool}:
  %Equal.sym(U32, First(h), Two(low(h), Mark()), first.is(h)) : {U32.is_lt(_, 33554432) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(32n, W.cat(23n, 9n, low(h), Mark()), W.cat(23n, 9n, Word.zero(23n), WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(6n)}}})), W.seq(Word.cmp(9n, Mark(), WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(6n)}}}), Word.cmp(23n, low(h), Word.zero(23n))),
      W.cmp.cat(23n, 9n, low(h), Word.zero(23n), Mark(), WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(6n)}}})) : {Cmp.is_lt(_) == True{} : Bool}
  {==}

# FACT: it is less than 2^24, which no other one is
def first.low(+h: U32) -> {U32.is_lt(First(h), 16777216) == True{} : Bool}:
  %Equal.sym(U32, First(h), Two(low(h), Mark()), first.is(h)) : {U32.is_lt(_, 16777216) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(32n, W.cat(23n, 9n, low(h), Mark()), W.cat(23n, 9n, Word.zero(23n), WCon{False{}, WCon{True{}, Word.zero(7n)}})), W.seq(Word.cmp(9n, Mark(), WCon{False{}, WCon{True{}, Word.zero(7n)}}), Word.cmp(23n, low(h), Word.zero(23n))),
      W.cmp.cat(23n, 9n, low(h), Word.zero(23n), Mark(), WCon{False{}, WCon{True{}, Word.zero(7n)}})) : {Cmp.is_lt(_) == True{} : Bool}
  {==}

# FACT: it is not one of the 64 of the runtime
def first.big(+h: U32) -> {U32.is_le(64, First(h)) == True{} : Bool}:
  %Equal.sym(U32, First(h), Two(low(h), Mark()), first.is(h)) : {U32.is_le(64, _) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(32n, W.cat(23n, 9n, low(64), Word.zero(9n)), W.cat(23n, 9n, low(h), Mark())), W.seq(Word.cmp(9n, Word.zero(9n), Mark()), Word.cmp(23n, low(64), low(h))), W.cmp.cat(23n, 9n, low(64), low(h), Word.zero(9n), Mark())) : {Cmp.is_le(_) == True{} : Bool}
  {==}

def lows.eq(+g: U32, +h: U32, e: {First(g) == First(h) : U32}) -> {low(g) == low(h) : Word(23n)}:
  Equal.trans(Word(23n), low(g), low(Two(low(g), Mark())), low(h), Equal.sym(Word(23n), low(Two(low(g), Mark())), low(g), W.low.cat(23n, 9n, low(g), Mark())),
    Equal.trans(Word(23n), low(Two(low(g), Mark())), low(Two(low(h), Mark())), low(h), Equal.cong(U32, Word(23n), x => low(x), Two(low(g), Mark()), Two(low(h), Mark()),
      Equal.trans(U32, Two(low(g), Mark()), First(g), Two(low(h), Mark()), Equal.sym(U32, First(g), Two(low(g), Mark()), first.is(g)), Equal.trans(U32, First(g), First(h), Two(low(h), Mark()), e, first.is(h)))),
    W.low.cat(23n, 9n, low(h), Mark())))

# FACT: it says the bits
def first.inj(+g: U32, +h: U32, e: {First(g) == First(h) : U32}) -> {Lk.Label.cell(g) == Lk.Label.cell(h) : U32}:
  Equal.trans(U32, Lk.Label.cell(g), Two(low(g), Word.zero(9n)), Lk.Label.cell(h), cell.is(g), Equal.trans(U32, Two(low(g), Word.zero(9n)), Two(low(h), Word.zero(9n)), Lk.Label.cell(h),
    Equal.cong(Word(23n), U32, a => Two(a, Word.zero(9n)), low(g), low(h), lows.eq(g, h, e)), Equal.sym(U32, Lk.Label.cell(h), Two(low(h), Word.zero(9n)), cell.is(h))))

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
  U32.or(16777216, U32.from_nat(j))

# the number that is lo in its lowest 24 bits, and hi in the other 8
def Four(lo: Word(24n), hi: Word(8n)) -> U32:
  U32{W.cat(24n, 8n, lo, hi)}

# 2^24 in the bits from 24 on
def High() -> Word(8n):
  WCon{True{}, Word.zero(7n)}

def high.word(+a: Word(24n)) -> {Word.or(32n, W.cat(24n, 8n, Word.zero(24n), High()), W.cat(24n, 8n, a, Word.zero(8n))) == W.cat(24n, 8n, a, High()) : Word(32n)}:
  Equal.trans(Word(32n), Word.or(32n, W.cat(24n, 8n, Word.zero(24n), High()), W.cat(24n, 8n, a, Word.zero(8n))), W.cat(24n, 8n, Word.or(24n, Word.zero(24n), a), Word.or(8n, High(), Word.zero(8n))), W.cat(24n, 8n, a, High()),
    W.or.cat(24n, 8n, Word.zero(24n), a, High(), Word.zero(8n)),
    (%Equal.sym(Word(24n), Word.or(24n, Word.zero(24n), a), a, W.zero.or(24n, a)) : {W.cat(24n, 8n, _, High()) == W.cat(24n, 8n, a, High()) : Word(32n)}; {==}))

# its bits: the 24 of j, then those of 2^24
def second.is(+j: Nat, +h: {N.fits(24n, j) == True{} : Bool}) -> {Second(j) == Four(N.from(24n, j), High()) : U32}:
  +e = {Equal.trans(U32, U32.from_nat(j), U32{N.from(32n, j)}, U32{W.cat(24n, 8n, N.from(24n, j), Word.zero(8n))}, N.u32.from(j),
    Equal.cong(Word(32n), U32, x => U32{x}, N.from(32n, j), W.cat(24n, 8n, N.from(24n, j), Word.zero(8n)),
      Equal.trans(Word(32n), N.from(32n, j), Sd.Word.pad(24n, 8n, N.from(24n, j)), W.cat(24n, 8n, N.from(24n, j), Word.zero(8n)),
        Equal.sym(Word(32n), Sd.Word.pad(24n, 8n, N.from(24n, j)), N.from(32n, j), N.pad(j, 24n, 8n, h)), W.pad.cat(24n, 8n, N.from(24n, j))))) : {U32.from_nat(j) == U32{W.cat(24n, 8n, N.from(24n, j), Word.zero(8n))} : U32}}
  %Equal.sym(U32, U32.from_nat(j), U32{W.cat(24n, 8n, N.from(24n, j), Word.zero(8n))}, e) : {U32.or(16777216, _) == Four(N.from(24n, j), High()) : U32}
  Equal.cong(Word(32n), U32, x => U32{x}, Word.or(32n, W.cat(24n, 8n, Word.zero(24n), High()), W.cat(24n, 8n, N.from(24n, j), Word.zero(8n))), W.cat(24n, 8n, N.from(24n, j), High()), high.word(N.from(24n, j)))

# FACT: it is 2^24 or more
def second.high(+j: Nat, +h: {N.fits(24n, j) == True{} : Bool}) -> {U32.is_lt(Second(j), 16777216) == False{} : Bool}:
  +a = N.from(24n, j)
  %Equal.sym(U32, Second(j), Four(a, High()), second.is(j, h)) : {U32.is_lt(_, 16777216) == False{} : Bool}
  %Equal.sym(Cmp, Word.cmp(32n, W.cat(24n, 8n, a, High()), W.cat(24n, 8n, Word.zero(24n), High())), W.seq(Word.cmp(8n, High(), High()), Word.cmp(24n, a, Word.zero(24n))), W.cmp.cat(24n, 8n, a, Word.zero(24n), High(), High())) : {Cmp.is_lt(_) == False{} : Bool}
  not.zero(24n, a)

# FACT: it is less than the least kind of a flat array
def second.flat(+j: Nat, +h: {N.fits(24n, j) == True{} : Bool}) -> {U32.is_lt(Second(j), 33554432) == True{} : Bool}:
  +a = N.from(24n, j)
  %Equal.sym(U32, Second(j), Four(a, High()), second.is(j, h)) : {U32.is_lt(_, 33554432) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(32n, W.cat(24n, 8n, a, High()), W.cat(24n, 8n, Word.zero(24n), WCon{False{}, WCon{True{}, Word.zero(6n)}})), W.seq(Word.cmp(8n, High(), WCon{False{}, WCon{True{}, Word.zero(6n)}}), Word.cmp(24n, a, Word.zero(24n))),
      W.cmp.cat(24n, 8n, a, Word.zero(24n), High(), WCon{False{}, WCon{True{}, Word.zero(6n)}})) : {Cmp.is_lt(_) == True{} : Bool}
  {==}

# FACT: it is less than 2^26 - 1
def second.small(+j: Nat, +h: {N.fits(24n, j) == True{} : Bool}) -> {U32.is_lt(Second(j), 67108863) == True{} : Bool}:
  Q.lt.trans(Second(j), 33554432, 67108863, second.flat(j, h), {==})

# FACT: it is not one of the 64 of the runtime
def second.big(+j: Nat, h: {N.fits(24n, j) == True{} : Bool}) -> {U32.is_le(64, Second(j)) == True{} : Bool}:
  +a = N.from(24n, j)
  %Equal.sym(U32, Second(j), Four(a, High()), second.is(j, h)) : {U32.is_le(64, _) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(32n, W.cat(24n, 8n, Sd.Word.low(24n, 8n, W.cat(24n, 8n, N.from(24n, 64n), Word.zero(8n))), Word.zero(8n)), W.cat(24n, 8n, a, High())),
      W.seq(Word.cmp(8n, Word.zero(8n), High()), Word.cmp(24n, Sd.Word.low(24n, 8n, W.cat(24n, 8n, N.from(24n, 64n), Word.zero(8n))), a)),
      W.cmp.cat(24n, 8n, Sd.Word.low(24n, 8n, W.cat(24n, 8n, N.from(24n, 64n), Word.zero(8n))), a, Word.zero(8n), High())) : {Cmp.is_le(_) == True{} : Bool}
  {==}

def low24(h: U32) -> Word(24n):
  match h:
    case U32{w}:
      Sd.Word.low(24n, 8n, w)

# FACT: it says the place
def second.inj(+i: Nat, +j: Nat, +hi: {N.fits(24n, i) == True{} : Bool}, +hj: {N.fits(24n, j) == True{} : Bool}, e: {Second(i) == Second(j) : U32}) -> {i == j : Nat}:
  +a = N.from(24n, i)
  +b = N.from(24n, j)
  +la = {Equal.trans(Word(24n), low24(Second(i)), low24(Four(a, High())), a, Equal.cong(U32, Word(24n), x => low24(x), Second(i), Four(a, High()), second.is(i, hi)), W.low.cat(24n, 8n, a, High())) : {low24(Second(i)) == a : Word(24n)}}
  +lb = {Equal.trans(Word(24n), low24(Second(j)), low24(Four(b, High())), b, Equal.cong(U32, Word(24n), x => low24(x), Second(j), Four(b, High()), second.is(j, hj)), W.low.cat(24n, 8n, b, High())) : {low24(Second(j)) == b : Word(24n)}}
  +ab = {Equal.trans(Word(24n), a, low24(Second(i)), b, Equal.sym(Word(24n), low24(Second(i)), a, la), Equal.trans(Word(24n), low24(Second(i)), low24(Second(j)), b, Equal.cong(U32, Word(24n), x => low24(x), Second(i), Second(j), e), lb)) : {a == b : Word(24n)}}
  Equal.trans(Nat, i, N.to(24n, a), j, Equal.sym(Nat, N.to(24n, a), i, N.fits.eq(24n, i, hi)),
    Equal.trans(Nat, N.to(24n, a), N.to(24n, b), j, Equal.cong(Word(24n), Nat, x => N.to(24n, x), a, b, ab), N.fits.eq(24n, j, hj)))

# FACT: it is not the number of a first one
def second.first(-G: Type, +j: Nat, +h: U32, hj: {N.fits(24n, j) == True{} : Bool}, e: {Second(j) == First(h) : U32}) -> G:
  K.ft(G, Equal.trans(Bool, True{}, U32.is_lt(First(h), 16777216), False{}, Equal.sym(Bool, U32.is_lt(First(h), 16777216), True{}, first.low(h)), (%e : {U32.is_lt(_, 16777216) == False{} : Bool}; second.high(j, hj))))
