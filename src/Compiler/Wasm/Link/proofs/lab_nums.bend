# Link: the numbers of labels
# ===========================
#
# A label that is the first one with its 22 bits c has the number 2^22 + c. The other ones
# have 2^23 and their place, and there are fewer than 2^23 of them. So the first ones are less
# than 2^23, the other ones are not, and all of them are less than 2^24, the least kind of a
# flat array.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ../impl.bend as Lk
import ./num_order.bend as O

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

# the bits that a label asks for
def cell.is(h: U32) -> {Lk.Label.cell(h) == Two(low(h), Word.zero(10n)) : U32}:
  match h:
    case U32{+w}:
      -t1 = Word.zero(10n)
      -t2 = W.cat(22n, 10n, W.ones(22n), t1)
      Equal.cong(Word(32n), U32, x => U32{x}, Word.and(32n, w, t2), W.cat(22n, 10n, Sd.Word.low(22n, 10n, w), t1), (+a = Sd.Word.low(22n, 10n, w); -t3 = W.cat(22n, 10n, a, t1); +b = Sd.Word.high(22n, 10n, w); -t4 = W.cat(22n, 10n, a, b); %W.cat.eta(22n, 10n, w) : {Word.and(32n, _, t2) == W.cat(22n, 10n, Sd.Word.low(22n, 10n, _), t1) : Word(32n)}; %Equal.sym(Word(22n), Sd.Word.low(22n, 10n, t4), a, W.low.cat(22n, 10n, a, b)) : {Word.and(32n, t4, t2) == W.cat(22n, 10n, _, t1) : Word(32n)}; Equal.trans(Word(32n), Word.and(32n, t4, t2), W.cat(22n, 10n, Word.and(22n, a, W.ones(22n)), Word.and(10n, b, t1)), t3, W.and.cat(22n, 10n, a, W.ones(22n), b, t1), (%Equal.sym(Word(22n), Word.and(22n, a, W.ones(22n)), a, W.and.ones(22n, a)) : {W.cat(22n, 10n, _, Word.and(10n, b, t1)) == t3 : Word(32n)}; (%Equal.sym(Word(10n), Word.and(10n, b, t1), t1, W.and.zero(10n, b)) : {W.cat(22n, 10n, a, _) == t3 : Word(32n)}; {==})))))

# the number of the first one with these bits
def First(h: U32) -> U32:
  U32.or(4194304, Lk.Label.cell(h))

def first.is(+h: U32) -> {First(h) == Two(low(h), Mark()) : U32}:
  -t1 = Word.or(32n, W.cat(22n, 10n, Word.zero(22n), Mark()), W.cat(22n, 10n, low(h), Word.zero(10n)))
  %Equal.sym(U32, Lk.Label.cell(h), Two(low(h), Word.zero(10n)), cell.is(h)) : {U32.or(4194304, _) == Two(low(h), Mark()) : U32}
  %Equal.trans(Word(32n), t1, W.cat(22n, 10n, Word.or(22n, Word.zero(22n), low(h)), Word.or(10n, Mark(), Word.zero(10n))), W.cat(22n, 10n, low(h), Mark()), W.or.cat(22n, 10n, Word.zero(22n), low(h), Mark(), Word.zero(10n)), (%Equal.sym(Word(22n), Word.or(22n, Word.zero(22n), low(h)), low(h), W.zero.or(22n, low(h))) : {W.cat(22n, 10n, _, Mark()) == W.cat(22n, 10n, low(h), Mark()) : Word(32n)}; {==})) : {U32{t1} == U32{_} : U32}
  {==}

# FACT: it is less than 2^25 - 1
def first.small(+h: U32) -> K.Yes(U32.is_lt(First(h), 33554431)):
  %Equal.sym(U32, First(h), Two(low(h), Mark()), first.is(h)) : K.Yes(U32.is_lt(_, 33554431))
  %Equal.sym(Cmp, Word.cmp(32n, W.cat(22n, 10n, low(h), Mark()), W.cat(22n, 10n, W.ones(22n), WCon{True{}, WCon{True{}, WCon{True{}, Word.zero(7n)}}})), W.seq(Word.cmp(10n, Mark(), WCon{True{}, WCon{True{}, WCon{True{}, Word.zero(7n)}}}), Word.cmp(22n, low(h), W.ones(22n))),
      W.cmp.cat(22n, 10n, low(h), W.ones(22n), Mark(), WCon{True{}, WCon{True{}, WCon{True{}, Word.zero(7n)}}})) : K.Yes(Cmp.is_lt(_))
  {==}

# FACT: it is less than 2^24, the least kind of a flat array
def first.flat(+h: U32) -> K.Yes(U32.is_lt(First(h), 16777216)):
  %Equal.sym(U32, First(h), Two(low(h), Mark()), first.is(h)) : K.Yes(U32.is_lt(_, 16777216))
  %Equal.sym(Cmp, Word.cmp(32n, W.cat(22n, 10n, low(h), Mark()), W.cat(22n, 10n, Word.zero(22n), WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(7n)}}})), W.seq(Word.cmp(10n, Mark(), WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(7n)}}}), Word.cmp(22n, low(h), Word.zero(22n))),
      W.cmp.cat(22n, 10n, low(h), Word.zero(22n), Mark(), WCon{False{}, WCon{False{}, WCon{True{}, Word.zero(7n)}}})) : K.Yes(Cmp.is_lt(_))
  {==}

# FACT: it is not one of the 64 of the runtime
def first.big(+h: U32) -> K.Yes(U32.is_le(64, First(h))):
  %Equal.sym(U32, First(h), Two(low(h), Mark()), first.is(h)) : K.Yes(U32.is_le(64, _))
  %Equal.sym(Cmp, Word.cmp(32n, W.cat(22n, 10n, low(64), Word.zero(10n)), W.cat(22n, 10n, low(h), Mark())), W.seq(Word.cmp(10n, Word.zero(10n), Mark()), Word.cmp(22n, low(64), low(h))), W.cmp.cat(22n, 10n, low(64), low(h), Word.zero(10n), Mark())) : K.Yes(Cmp.is_le(_))
  {==}

# FACT: it says the bits
def first.inj(+g: U32, +h: U32, e: {First(g) == First(h) : U32}) -> {Lk.Label.cell(g) == Lk.Label.cell(h) : U32}:
  -t2 = Word.zero(10n)
  -t1 = Lk.Label.cell(g)
  %Equal.sym(U32, Lk.Label.cell(h), Two(low(h), t2), cell.is(h)) : {t1 == _ : U32}
  %W.low.cat(22n, 10n, low(h), Mark()) : {t1 == Two(_, t2) : U32}
  %Equal.trans(U32, First(g), First(h), Two(low(h), Mark()), e, first.is(h)) : {t1 == Two(low(_), t2) : U32}
  %Equal.sym(U32, First(g), Two(low(g), Mark()), first.is(g)) : {t1 == Two(low(_), t2) : U32}
  %Equal.sym(Word(22n), low(Two(low(g), Mark())), low(g), W.low.cat(22n, 10n, low(g), Mark())) : {t1 == Two(_, t2) : U32}
  cell.is(g)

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

# its bits: the 23 of j, then those of 2^23
def second.is(+j: Nat, +h: K.Yes(N.fits(23n, j))) -> {Second(j) == Four(N.from(23n, j), High()) : U32}:
  -t2 = Word.or(32n, W.cat(23n, 9n, Word.zero(23n), High()), N.cat.from(j))
  +t1 = N.from(23n, j)
  +e = {Equal.trans(U32, U32.from_nat(j), U32{N.from(32n, j)}, U32{N.cat.from(j)}, N.u32.from(j),
    (%W.pad.cat(23n, 9n, t1) : {U32{N.from(32n, j)} == U32{_} : U32}; %Equal.sym(Word(32n), Sd.Word.pad(23n, 9n, t1), N.from(32n, j), N.pad(j, 23n, 9n, h)) : {U32{N.from(32n, j)} == U32{_} : U32}; {==})) : {U32.from_nat(j) == U32{N.cat.from(j)} : U32}}
  %Equal.sym(U32, U32.from_nat(j), U32{N.cat.from(j)}, e) : {U32.or(8388608, _) == Four(t1, High()) : U32}
  %Equal.trans(Word(32n), t2, W.cat(23n, 9n, Word.or(23n, Word.zero(23n), t1), Word.or(9n, High(), Word.zero(9n))), W.cat(23n, 9n, t1, High()), W.or.cat(23n, 9n, Word.zero(23n), t1, High(), Word.zero(9n)), (%Equal.sym(Word(23n), Word.or(23n, Word.zero(23n), t1), t1, W.zero.or(23n, t1)) : {W.cat(23n, 9n, _, High()) == W.cat(23n, 9n, t1, High()) : Word(32n)}; {==})) : {U32{t2} == U32{_} : U32}
  {==}

# FACT: it is less than the least kind of a flat array
def second.flat(+j: Nat, +h: K.Yes(N.fits(23n, j))) -> K.Yes(U32.is_lt(Second(j), 16777216)):
  +a = N.from(23n, j)
  %Equal.sym(U32, Second(j), Four(a, High()), second.is(j, h)) : K.Yes(U32.is_lt(_, 16777216))
  %Equal.sym(Cmp, Word.cmp(32n, W.cat(23n, 9n, a, High()), W.cat(23n, 9n, Word.zero(23n), WCon{False{}, WCon{True{}, Word.zero(7n)}})), W.seq(Word.cmp(9n, High(), WCon{False{}, WCon{True{}, Word.zero(7n)}}), Word.cmp(23n, a, Word.zero(23n))),
      W.cmp.cat(23n, 9n, a, Word.zero(23n), High(), WCon{False{}, WCon{True{}, Word.zero(7n)}})) : K.Yes(Cmp.is_lt(_))
  {==}

def low23(h: U32) -> Word(23n):
  match h:
    case U32{w}:
      Sd.Word.low(23n, 9n, w)

# FACT: it says the place
def second.inj(+i: Nat, +j: Nat, +hi: K.Yes(N.fits(23n, i)), +hj: K.Yes(N.fits(23n, j)), e: {Second(i) == Second(j) : U32}) -> {i == j : Nat}:
  -t1 = low23(Second(i))
  +a = N.from(23n, i)
  +b = N.from(23n, j)
  +la = {Equal.trans(Word(23n), t1, low23(Four(a, High())), a, (%second.is(i, hi) : {t1 == low23(_) : Word(23n)}; {==}), W.low.cat(23n, 9n, a, High())) : {t1 == a : Word(23n)}}
  +lb = {Equal.trans(Word(23n), low23(Second(j)), low23(Four(b, High())), b, (%second.is(j, hj) : {low23(Second(j)) == low23(_) : Word(23n)}; {==}), W.low.cat(23n, 9n, b, High())) : {low23(Second(j)) == b : Word(23n)}}
  +ab = {Equal.trans(Word(23n), a, t1, b, Equal.sym(Word(23n), t1, a, la), (%lb : {t1 == _ : Word(23n)}; %e : {t1 == low23(_) : Word(23n)}; {==})) : {a == b : Word(23n)}}
  %N.fits.eq(23n, i, hi) : {_ == j : Nat}
  %N.fits.eq(23n, j, hj) : {N.to(23n, a) == _ : Nat}
  %ab : {N.to(23n, a) == N.to(23n, _) : Nat}
  {==}

# FACT: it is not the number of a first one
def second.first(-G: Type, +j: Nat, +h: U32, hj: K.Yes(N.fits(23n, j)), e: {Second(j) == First(h) : U32}) -> G:
  K.ft(G, Equal.trans(Bool, True{}, U32.is_lt(First(h), 8388608), False{}, Equal.sym(Bool, U32.is_lt(First(h), 8388608), True{}, (%Equal.sym(U32, First(h), Two(low(h), Mark()), first.is(h)) : K.Yes(U32.is_lt(_, 8388608)); %Equal.sym(Cmp, Word.cmp(32n, W.cat(22n, 10n, low(h), Mark()), W.cat(22n, 10n, Word.zero(22n), WCon{False{}, WCon{True{}, Word.zero(8n)}})), W.seq(Word.cmp(10n, Mark(), WCon{False{}, WCon{True{}, Word.zero(8n)}}), Word.cmp(22n, low(h), Word.zero(22n))), W.cmp.cat(22n, 10n, low(h), Word.zero(22n), Mark(), WCon{False{}, WCon{True{}, Word.zero(8n)}})) : K.Yes(Cmp.is_lt(_)); {==})), (%e : K.No(U32.is_lt(_, 8388608)); (+a = N.from(23n, j); %Equal.sym(U32, Second(j), Four(a, High()), second.is(j, hj)) : K.No(U32.is_lt(_, 8388608)); %Equal.sym(Cmp, Word.cmp(32n, W.cat(23n, 9n, a, High()), W.cat(23n, 9n, Word.zero(23n), High())), W.seq(Word.cmp(9n, High(), High()), Word.cmp(23n, a, Word.zero(23n))), W.cmp.cat(23n, 9n, a, Word.zero(23n), High(), High())) : K.No(Cmp.is_lt(_)); W.lt.zero(23n, a)))))
