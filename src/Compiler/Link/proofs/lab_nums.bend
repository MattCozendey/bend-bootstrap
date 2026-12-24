# Link: the numbers of labels
# ===========================
#
# A label that is the first one with its 24 bits c has the number 2^25 + c. The other ones
# are counted from 64 on, and there are fewer than 2^24 of them. So these numbers are less
# than 2^25, and all of them are less than 2^26 - 1.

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

# the number that is lo in its lowest 24 bits, and hi in the other 8
def Two(lo: Word(24n), hi: Word(8n)) -> U32:
  U32{W.cat(24n, 8n, lo, hi)}

# 2^25 in the bits from 24 on
def Mark() -> Word(8n):
  WCon{False{}, WCon{True{}, Word.zero(6n)}}

def low(h: U32) -> Word(24n):
  match h:
    case U32{w}:
      Sd.Word.low(24n, 8n, w)

def cell.word(+w: Word(32n)) -> {Word.and(32n, w, W.cat(24n, 8n, W.ones(24n), Word.zero(8n))) == W.cat(24n, 8n, Sd.Word.low(24n, 8n, w), Word.zero(8n)) : Word(32n)}:
  +a = Sd.Word.low(24n, 8n, w)
  +b = Sd.Word.high(24n, 8n, w)
  %W.cat.eta(24n, 8n, w) : {Word.and(32n, _, W.cat(24n, 8n, W.ones(24n), Word.zero(8n))) == W.cat(24n, 8n, Sd.Word.low(24n, 8n, _), Word.zero(8n)) : Word(32n)}
  %Equal.sym(Word(24n), Sd.Word.low(24n, 8n, W.cat(24n, 8n, a, b)), a, W.low.cat(24n, 8n, a, b)) : {Word.and(32n, W.cat(24n, 8n, a, b), W.cat(24n, 8n, W.ones(24n), Word.zero(8n))) == W.cat(24n, 8n, _, Word.zero(8n)) : Word(32n)}
  Equal.trans(Word(32n), Word.and(32n, W.cat(24n, 8n, a, b), W.cat(24n, 8n, W.ones(24n), Word.zero(8n))), W.cat(24n, 8n, Word.and(24n, a, W.ones(24n)), Word.and(8n, b, Word.zero(8n))), W.cat(24n, 8n, a, Word.zero(8n)),
    W.and.cat(24n, 8n, a, W.ones(24n), b, Word.zero(8n)),
    (%Equal.sym(Word(24n), Word.and(24n, a, W.ones(24n)), a, W.and.ones(24n, a)) : {W.cat(24n, 8n, _, Word.and(8n, b, Word.zero(8n))) == W.cat(24n, 8n, a, Word.zero(8n)) : Word(32n)};
      (%Equal.sym(Word(8n), Word.and(8n, b, Word.zero(8n)), Word.zero(8n), W.and.zero(8n, b)) : {W.cat(24n, 8n, a, _) == W.cat(24n, 8n, a, Word.zero(8n)) : Word(32n)}; {==})))

# the bits that a label asks for
def cell.is(h: U32) -> {Lk.Label.cell(h) == Two(low(h), Word.zero(8n)) : U32}:
  match h:
    case U32{+w}:
      Equal.cong(Word(32n), U32, x => U32{x}, Word.and(32n, w, W.cat(24n, 8n, W.ones(24n), Word.zero(8n))), W.cat(24n, 8n, Sd.Word.low(24n, 8n, w), Word.zero(8n)), cell.word(w))

# the number of the first one with these bits
def First(h: U32) -> U32:
  U32.or(33554432, Lk.Label.cell(h))

def mark.word(+a: Word(24n)) -> {Word.or(32n, W.cat(24n, 8n, Word.zero(24n), Mark()), W.cat(24n, 8n, a, Word.zero(8n))) == W.cat(24n, 8n, a, Mark()) : Word(32n)}:
  Equal.trans(Word(32n), Word.or(32n, W.cat(24n, 8n, Word.zero(24n), Mark()), W.cat(24n, 8n, a, Word.zero(8n))), W.cat(24n, 8n, Word.or(24n, Word.zero(24n), a), Word.or(8n, Mark(), Word.zero(8n))), W.cat(24n, 8n, a, Mark()),
    W.or.cat(24n, 8n, Word.zero(24n), a, Mark(), Word.zero(8n)),
    (%Equal.sym(Word(24n), Word.or(24n, Word.zero(24n), a), a, W.zero.or(24n, a)) : {W.cat(24n, 8n, _, Mark()) == W.cat(24n, 8n, a, Mark()) : Word(32n)}; {==}))

def first.is(+h: U32) -> {First(h) == Two(low(h), Mark()) : U32}:
  %Equal.sym(U32, Lk.Label.cell(h), Two(low(h), Word.zero(8n)), cell.is(h)) : {U32.or(33554432, _) == Two(low(h), Mark()) : U32}
  Equal.cong(Word(32n), U32, x => U32{x}, Word.or(32n, W.cat(24n, 8n, Word.zero(24n), Mark()), W.cat(24n, 8n, low(h), Word.zero(8n))), W.cat(24n, 8n, low(h), Mark()), mark.word(low(h)))

# FACT: it is less than 2^26 - 1
def first.small(+h: U32) -> {U32.is_lt(First(h), 67108863) == True{} : Bool}:
  %Equal.sym(U32, First(h), Two(low(h), Mark()), first.is(h)) : {U32.is_lt(_, 67108863) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(32n, W.cat(24n, 8n, low(h), Mark()), W.cat(24n, 8n, W.ones(24n), WCon{True{}, WCon{True{}, Word.zero(6n)}})), W.seq(Word.cmp(8n, Mark(), WCon{True{}, WCon{True{}, Word.zero(6n)}}), Word.cmp(24n, low(h), W.ones(24n))),
      W.cmp.cat(24n, 8n, low(h), W.ones(24n), Mark(), WCon{True{}, WCon{True{}, Word.zero(6n)}})) : {Cmp.is_lt(_) == True{} : Bool}
  {==}

# FACT: it is less than 3 * 2^24, the least kind of a flat array
def first.flat(+h: U32) -> {U32.is_lt(First(h), 50331648) == True{} : Bool}:
  %Equal.sym(U32, First(h), Two(low(h), Mark()), first.is(h)) : {U32.is_lt(_, 50331648) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(32n, W.cat(24n, 8n, low(h), Mark()), W.cat(24n, 8n, Word.zero(24n), WCon{True{}, WCon{True{}, Word.zero(6n)}})), W.seq(Word.cmp(8n, Mark(), WCon{True{}, WCon{True{}, Word.zero(6n)}}), Word.cmp(24n, low(h), Word.zero(24n))),
      W.cmp.cat(24n, 8n, low(h), Word.zero(24n), Mark(), WCon{True{}, WCon{True{}, Word.zero(6n)}})) : {Cmp.is_lt(_) == True{} : Bool}
  {==}

# FACT: it is not one of the 64 of the runtime
def first.big(+h: U32) -> {U32.is_le(64, First(h)) == True{} : Bool}:
  %Equal.sym(U32, First(h), Two(low(h), Mark()), first.is(h)) : {U32.is_le(64, _) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(32n, W.cat(24n, 8n, low(64), Word.zero(8n)), W.cat(24n, 8n, low(h), Mark())), W.seq(Word.cmp(8n, Word.zero(8n), Mark()), Word.cmp(24n, low(64), low(h))), W.cmp.cat(24n, 8n, low(64), low(h), Word.zero(8n), Mark())) : {Cmp.is_le(_) == True{} : Bool}
  {==}

def lows.eq(+g: U32, +h: U32, e: {First(g) == First(h) : U32}) -> {low(g) == low(h) : Word(24n)}:
  Equal.trans(Word(24n), low(g), low(Two(low(g), Mark())), low(h), Equal.sym(Word(24n), low(Two(low(g), Mark())), low(g), W.low.cat(24n, 8n, low(g), Mark())),
    Equal.trans(Word(24n), low(Two(low(g), Mark())), low(Two(low(h), Mark())), low(h), Equal.cong(U32, Word(24n), x => low(x), Two(low(g), Mark()), Two(low(h), Mark()),
      Equal.trans(U32, Two(low(g), Mark()), First(g), Two(low(h), Mark()), Equal.sym(U32, First(g), Two(low(g), Mark()), first.is(g)), Equal.trans(U32, First(g), First(h), Two(low(h), Mark()), e, first.is(h)))),
    W.low.cat(24n, 8n, low(h), Mark())))

# FACT: it says the bits
def first.inj(+g: U32, +h: U32, e: {First(g) == First(h) : U32}) -> {Lk.Label.cell(g) == Lk.Label.cell(h) : U32}:
  Equal.trans(U32, Lk.Label.cell(g), Two(low(g), Word.zero(8n)), Lk.Label.cell(h), cell.is(g), Equal.trans(U32, Two(low(g), Word.zero(8n)), Two(low(h), Word.zero(8n)), Lk.Label.cell(h),
    Equal.cong(Word(24n), U32, a => Two(a, Word.zero(8n)), low(g), low(h), lows.eq(g, h, e)), Equal.sym(U32, Lk.Label.cell(h), Two(low(h), Word.zero(8n)), cell.is(h))))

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

# FACT: it is 2^25 or more
def first.high(+h: U32) -> {U32.is_lt(First(h), 33554432) == False{} : Bool}:
  %Equal.sym(U32, First(h), Two(low(h), Mark()), first.is(h)) : {U32.is_lt(_, 33554432) == False{} : Bool}
  %Equal.sym(Cmp, Word.cmp(32n, W.cat(24n, 8n, low(h), Mark()), W.cat(24n, 8n, Word.zero(24n), Mark())), W.seq(Word.cmp(8n, Mark(), Mark()), Word.cmp(24n, low(h), Word.zero(24n))), W.cmp.cat(24n, 8n, low(h), Word.zero(24n), Mark(), Mark())) : {Cmp.is_lt(_) == False{} : Bool}
  not.zero(24n, low(h))

# The other ones
# --------------

# the number of the one at the place j
def Second(j: Nat) -> U32:
  U32.from_nat(64n+j)

def not.le(a: Nat, b: Nat, h: {Nat.is_le(a, b) == False{} : Bool}) -> {Nat.is_le(b, a) == True{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      K.ft({Nat.is_le(1n+q, 0n) == True{} : Bool}, h)
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      not.le(p, q, h)

def sum.if(b: Bool, +j: Nat, +h: {N.fits(24n, j) == True{} : Bool}, e: {Nat.is_le(64n, j) == b : Bool}) -> {N.fits(25n, 64n+j) == True{} : Bool}:
  match b:
    case True{}:
      N.fits.le(25n, 64n+j, Nat.double(j), (%Equal.sym(Nat, Nat.double(j), Nat.add(j, j), Q.twice(j)) : {Nat.is_le(64n+j, _) == True{} : Bool};
          (%K.add.comm(j, 64n) : {Nat.is_le(_, Nat.add(j, j)) == True{} : Bool}; K.le.mono(j, 64n, j, e))), Q.fits.double(j, 24n, h))
    case False{}:
      N.fits.le(25n, 64n+j, 128n, K.le.mono(64n, j, 64n, not.le(64n, j, e)), {==})

# 64 + j is less than 2^25 when j is less than 2^24
def second.fits(+j: Nat, h: {N.fits(24n, j) == True{} : Bool}) -> {N.fits(25n, 64n+j) == True{} : Bool}:
  sum.if(Nat.is_le(64n, j), j, h, {==})

# its bits: 25 of them, then 7 that are 0
def second.is(+j: Nat, +h: {N.fits(24n, j) == True{} : Bool}) -> {Second(j) == U32{W.cat(25n, 7n, N.from(25n, 64n+j), Word.zero(7n))} : U32}:
  Equal.trans(U32, Second(j), U32{N.from(32n, 64n+j)}, U32{W.cat(25n, 7n, N.from(25n, 64n+j), Word.zero(7n))}, N.u32.from(64n+j),
    Equal.cong(Word(32n), U32, x => U32{x}, N.from(32n, 64n+j), W.cat(25n, 7n, N.from(25n, 64n+j), Word.zero(7n)),
      Equal.trans(Word(32n), N.from(32n, 64n+j), Sd.Word.pad(25n, 7n, N.from(25n, 64n+j)), W.cat(25n, 7n, N.from(25n, 64n+j), Word.zero(7n)),
        Equal.sym(Word(32n), Sd.Word.pad(25n, 7n, N.from(25n, 64n+j)), N.from(32n, 64n+j), N.pad(64n+j, 25n, 7n, second.fits(j, h))), W.pad.cat(25n, 7n, N.from(25n, 64n+j)))))

# FACT: it is less than 2^25
def second.low(+j: Nat, +h: {N.fits(24n, j) == True{} : Bool}) -> {U32.is_lt(Second(j), 33554432) == True{} : Bool}:
  +a = N.from(25n, 64n+j)
  %Equal.sym(U32, Second(j), U32{W.cat(25n, 7n, a, Word.zero(7n))}, second.is(j, h)) : {U32.is_lt(_, 33554432) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(32n, W.cat(25n, 7n, a, Word.zero(7n)), W.cat(25n, 7n, Word.zero(25n), WCon{True{}, Word.zero(6n)})), W.seq(Word.cmp(7n, Word.zero(7n), WCon{True{}, Word.zero(6n)}), Word.cmp(25n, a, Word.zero(25n))),
      W.cmp.cat(25n, 7n, a, Word.zero(25n), Word.zero(7n), WCon{True{}, Word.zero(6n)})) : {Cmp.is_lt(_) == True{} : Bool}
  {==}

# FACT: it is less than the least kind of a flat array
def second.flat(+j: Nat, h: {N.fits(24n, j) == True{} : Bool}) -> {U32.is_lt(Second(j), 50331648) == True{} : Bool}:
  Q.lt.trans(Second(j), 33554432, 50331648, second.low(j, h), {==})

# FACT: it is less than 2^26 - 1
def second.small(+j: Nat, +h: {N.fits(24n, j) == True{} : Bool}) -> {U32.is_lt(Second(j), 67108863) == True{} : Bool}:
  +a = N.from(25n, 64n+j)
  %Equal.sym(U32, Second(j), U32{W.cat(25n, 7n, a, Word.zero(7n))}, second.is(j, h)) : {U32.is_lt(_, 67108863) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(32n, W.cat(25n, 7n, a, Word.zero(7n)), W.cat(25n, 7n, W.ones(25n), WCon{True{}, Word.zero(6n)})), W.seq(Word.cmp(7n, Word.zero(7n), WCon{True{}, Word.zero(6n)}), Word.cmp(25n, a, W.ones(25n))),
      W.cmp.cat(25n, 7n, a, W.ones(25n), Word.zero(7n), WCon{True{}, Word.zero(6n)})) : {Cmp.is_lt(_) == True{} : Bool}
  {==}

def second.wide(+j: Nat, h: {N.fits(24n, j) == True{} : Bool}) -> {N.fits(32n, 64n+j) == True{} : Bool}:
  N.fits.more(25n, 7n, 64n+j, second.fits(j, h))

# FACT: it is not one of the 64 of the runtime
def second.big(+j: Nat, h: {N.fits(24n, j) == True{} : Bool}) -> {U32.is_le(64, Second(j)) == True{} : Bool}:
  %Equal.sym(Cmp, U32.cmp(U.U(64n), U.U(64n+j)), Nat.cmp(64n, 64n+j), U.cmp(64n, 64n+j, {==}, second.wide(j, h))) : {Cmp.is_le(_) == True{} : Bool}
  K.le.of_zero(j)

# FACT: it says the place
def second.inj(+i: Nat, +j: Nat, +hi: {N.fits(24n, i) == True{} : Bool}, +hj: {N.fits(24n, j) == True{} : Bool}, e: {Second(i) == Second(j) : U32}) -> {i == j : Nat}:
  K.eq.nat(i, j, (%U.cmp(64n+i, 64n+j, second.wide(i, hi), second.wide(j, hj)) : {Cmp.is_eq(_) == True{} : Bool};
    (%e : {Cmp.is_eq(U32.cmp(Second(i), _)) == True{} : Bool}; Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), U32.cmp(Second(i), Second(i)), EQ{}, O.u32.refl(Second(i)))) : {Nat.is_eq(64n+i, 64n+j) == True{} : Bool}))

# FACT: it is not the number of a first one
def second.first(-G: Type, +j: Nat, +h: U32, hj: {N.fits(24n, j) == True{} : Bool}, e: {Second(j) == First(h) : U32}) -> G:
  K.ft(G, Equal.trans(Bool, True{}, U32.is_lt(First(h), 33554432), False{}, (%e : {True{} == U32.is_lt(_, 33554432) : Bool}; Equal.sym(Bool, U32.is_lt(Second(j), 33554432), True{}, second.low(j, hj))), first.high(h)))
