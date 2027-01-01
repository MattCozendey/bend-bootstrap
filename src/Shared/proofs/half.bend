# 64-bit words as two 32-bit halves
# =================================
#
# W64(hi, lo) is the word of 64 bits whose halves are the numbers hi and lo.
# These facts say what 64-bit operations do with the halves.

import Base
import ../shared.bend as Sd
import ../num/int.bend as In
import ./kit.bend as K
import ./word.bend as W
import ./nums.bend as Nu

# Halves
# ------

def bits(u: U32) -> Word(32n):
  match u:
    case U32{w}:
      w

def bits.eta(u: U32) -> {U32{bits(u)} == u : U32}:
  match u:
    case U32{_}:
      {==}

def W64(hi: U32, lo: U32) -> Word(64n):
  Sd.Word.cat(32n, 32n, bits(lo), bits(hi))

def lo(w: Word(64n)) -> U32:
  U32{Sd.Word.low(32n, 32n, w)}

def hi(w: Word(64n)) -> U32:
  U32{Sd.Word.high(32n, 32n, w)}

def lo.of(h: U32, l: U32) -> {lo(W64(h, l)) == l : U32}:
  match h l:
    case U32{+a} U32{+b}:
      Equal.cong(Word(Nu.n32()), U32, w => U32{w}, Sd.Word.low(Nu.n32(), Nu.n32(), W.cat(Nu.n32(), Nu.n32(), b, a)), b, W.low.cat(Nu.n32(), Nu.n32(), b, a))

def hi.of(h: U32, l: U32) -> {hi(W64(h, l)) == h : U32}:
  match h l:
    case U32{+a} U32{+b}:
      Equal.cong(Word(32n), U32, w => U32{w}, Sd.Word.high(32n, 32n, W.cat(32n, 32n, b, a)), a, W.high.cat(32n, 32n, b, a))

# each word has two halves
def eta(+w: Word(64n)) -> {W64(hi(w), lo(w)) == w : Word(64n)}:
  W.cat.eta(32n, 32n, w)

# the same halves, the same word
def inj(+h1: U32, +l1: U32, +h2: U32, +l2: U32, +e: {W64(h1, l1) == W64(h2, l2) : Word(Nu.n64())}) -> K.P2({h1 == h2 : U32}, {l1 == l2 : U32}):
  ((%hi.of(h1, l1) : {_ == h2 : U32}; %hi.of(h2, l2) : {hi(W64(h1, l1)) == _ : U32}; Equal.cong(Word(Nu.n64()), U32, w => hi(w), W64(h1, l1), W64(h2, l2), e) : {h1 == h2 : U32}),
   (%lo.of(h1, l1) : {_ == l2 : U32}; %lo.of(h2, l2) : {lo(W64(h1, l1)) == _ : U32}; Equal.cong(Word(Nu.n64()), U32, w => lo(w), W64(h1, l1), W64(h2, l2), e) : {l1 == l2 : U32}))

# And, or, xor
# ------------

def and(h1: U32, l1: U32, h2: U32, l2: U32) -> {Word.and(Nu.n64(), W64(h1, l1), W64(h2, l2)) == W64(U32.and(h1, h2), U32.and(l1, l2)) : Word(Nu.n64())}:
  match h1 l1 h2 l2:
    case U32{+a} U32{+b} U32{+c} U32{+d}:
      W.and.cat(Nu.n32(), Nu.n32(), b, d, a, c)

def or(h1: U32, l1: U32, h2: U32, l2: U32) -> {Word.or(Nu.n64(), W64(h1, l1), W64(h2, l2)) == W64(U32.or(h1, h2), U32.or(l1, l2)) : Word(Nu.n64())}:
  match h1 l1 h2 l2:
    case U32{+a} U32{+b} U32{+c} U32{+d}:
      W.or.cat(Nu.n32(), Nu.n32(), b, d, a, c)

def xor(h1: U32, l1: U32, h2: U32, l2: U32) -> {Word.xor(Nu.n64(), W64(h1, l1), W64(h2, l2)) == W64(U32.xor(h1, h2), U32.xor(l1, l2)) : Word(Nu.n64())}:
  match h1 l1 h2 l2:
    case U32{+a} U32{+b} U32{+c} U32{+d}:
      W.xor.cat(Nu.n32(), Nu.n32(), b, d, a, c)

def u32.and.ones(a: U32) -> {U32.and(a, 4294967295) == a : U32}:
  match a:
    case U32{+w}:
      Equal.cong(Word(Nu.n32()), U32, x => U32{x}, Word.and(Nu.n32(), w, W.ones(Nu.n32())), w, W.and.ones(Nu.n32(), w))

def u32.and.zero(a: U32) -> {U32.and(a, 0) == 0 : U32}:
  match a:
    case U32{+w}:
      Equal.cong(Word(Nu.n32()), U32, x => U32{x}, Word.and(Nu.n32(), w, Word.zero(Nu.n32())), Word.zero(Nu.n32()), W.and.zero(Nu.n32(), w))

def u32.or.zero(a: U32) -> {U32.or(a, 0) == a : U32}:
  match a:
    case U32{+w}:
      Equal.cong(Word(Nu.n32()), U32, x => U32{x}, Word.or(Nu.n32(), w, Word.zero(Nu.n32())), w, W.or.zero(Nu.n32(), w))

def u32.zero.or(a: U32) -> {U32.or(0, a) == a : U32}:
  match a:
    case U32{+w}:
      Equal.cong(Word(Nu.n32()), U32, x => U32{x}, Word.or(Nu.n32(), Word.zero(Nu.n32()), w), w, W.zero.or(Nu.n32(), w))

# Sums and differences
# --------------------

# whether a + b passes 2^32
def carry(a: U32, b: U32) -> Bool:
  W.out(32n, bits(a), bits(b), False{}, False{})

# a + b, and 1 more with k
def plus(a: U32, b: U32, k: Bool) -> U32:
  U32{Word.adc(32n, bits(a), bits(b), False{}, k)}

# a - b, and 1 less without k
def minus(a: U32, b: U32, k: Bool) -> U32:
  U32{Word.adc(Nu.n32(), bits(a), bits(b), True{}, k)}

def add(h1: U32, l1: U32, h2: U32, l2: U32) ->
  {Word.add(64n, W64(h1, l1), W64(h2, l2)) == W64(plus(h1, h2, carry(l1, l2)), U32.add(l1, l2)) : Word(64n)}:
  match h1 l1 h2 l2:
    case U32{+a} U32{+b} U32{+c} U32{+d}:
      W.adc.cat(32n, 32n, b, d, a, c, False{}, False{})

def plus.f(a: U32, b: U32) -> {plus(a, b, False{}) == U32.add(a, b) : U32}:
  match a b:
    case U32{_} U32{_}:
      {==}

def u32.add.zero(a: U32) -> {U32.add(a, 0) == a : U32}:
  match a:
    case U32{+w}:
      Equal.cong(Word(Nu.n32()), U32, x => U32{x}, Word.adc(Nu.n32(), w, Word.zero(Nu.n32()), False{}, False{}), w, W.adc.zero(Nu.n32(), w))

def u32.sub.zero(a: U32) -> {U32.sub(a, 0) == a : U32}:
  match a:
    case U32{+w}:
      Equal.cong(Word(Nu.n32()), U32, x => U32{x}, Word.adc(Nu.n32(), w, Word.zero(Nu.n32()), True{}, True{}), w, W.sbc.zero(Nu.n32(), w))

def carry.zero(a: U32) -> {carry(a, 0) == False{} : Bool}:
  match a:
    case U32{+w}:
      W.out.zero(Nu.n32(), w)

def over.ge(c: Cmp) -> {W.over(c, True{}) == Cmp.is_ge(c) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def sub.of(h1: U32, l1: U32, h2: U32, l2: U32) ->
  {Word.sub(Nu.n64(), W64(h1, l1), W64(h2, l2)) == W64(minus(h1, h2, W.out(Nu.n32(), bits(l1), bits(l2), True{}, True{})), U32.sub(l1, l2)) : Word(Nu.n64())}:
  match h1 l1 h2 l2:
    case U32{+a} U32{+b} U32{+c} U32{+d}:
      W.adc.cat(Nu.n32(), Nu.n32(), b, d, a, c, True{}, True{})

def no_borrow(a: U32, b: U32) -> {W.out(Nu.n32(), bits(a), bits(b), True{}, True{}) == U32.is_ge(a, b) : Bool}:
  match a b:
    case U32{+x} U32{+y}:
      Equal.trans(Bool, W.out(Nu.n32(), x, y, True{}, True{}), W.over(Word.cmp(Nu.n32(), x, y), True{}), Cmp.is_ge(Word.cmp(Nu.n32(), x, y)),
        W.out.cmp(Nu.n32(), x, y, True{}), over.ge(Word.cmp(Nu.n32(), x, y)))

def sub(+h1: U32, +l1: U32, +h2: U32, +l2: U32) ->
  {Word.sub(Nu.n64(), W64(h1, l1), W64(h2, l2)) == W64(minus(h1, h2, U32.is_ge(l1, l2)), U32.sub(l1, l2)) : Word(Nu.n64())}:
  %no_borrow(l1, l2) : {Word.sub(Nu.n64(), W64(h1, l1), W64(h2, l2)) == W64(minus(h1, h2, _), U32.sub(l1, l2)) : Word(Nu.n64())}
  sub.of(h1, l1, h2, l2)

def minus.t(a: U32, b: U32) -> {minus(a, b, True{}) == U32.sub(a, b) : U32}:
  match a b:
    case U32{_} U32{_}:
      {==}

def ge.zero(a: U32) -> {U32.is_ge(a, 0) == True{} : Bool}:
  match a:
    case U32{+w}:
      Equal.trans(Bool, Cmp.is_ge(Word.cmp(Nu.n32(), w, Word.zero(Nu.n32()))), W.out(Nu.n32(), w, Word.zero(Nu.n32()), True{}, True{}), True{},
        Equal.sym(Bool, W.out(Nu.n32(), w, Word.zero(Nu.n32()), True{}, True{}), Cmp.is_ge(Word.cmp(Nu.n32(), w, Word.zero(Nu.n32()))), no_borrow(U32{w}, 0)), W.bout.zero(Nu.n32(), w))

# Order
# -----

def cmp(h1: U32, l1: U32, h2: U32, l2: U32) -> {Word.cmp(Nu.n64(), W64(h1, l1), W64(h2, l2)) == W.seq(U32.cmp(h1, h2), U32.cmp(l1, l2)) : Cmp}:
  match h1 l1 h2 l2:
    case U32{+a} U32{+b} U32{+c} U32{+d}:
      W.cmp.cat(Nu.n32(), Nu.n32(), b, d, a, c)

def seq.eq(a: Cmp, -b: Cmp) -> {Cmp.is_eq(W.seq(a, b)) == Bool.and(Cmp.is_eq(a), Cmp.is_eq(b)) : Bool}:
  match a:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def seq.lt(a: Cmp, -b: Cmp) -> {Cmp.is_lt(W.seq(a, b)) == Bool.or(Cmp.is_lt(a), Bool.and(Cmp.is_eq(a), Cmp.is_lt(b))) : Bool}:
  match a:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def is_eq(+h1: U32, +l1: U32, +h2: U32, +l2: U32) -> {In.Int.is_eq(Nu.n64(), W64(h1, l1), W64(h2, l2)) == Bool.and(U32.is_eq(h1, h2), U32.is_eq(l1, l2)) : Bool}:
  Equal.trans(Bool, Cmp.is_eq(Word.cmp(Nu.n64(), W64(h1, l1), W64(h2, l2))), Cmp.is_eq(W.seq(U32.cmp(h1, h2), U32.cmp(l1, l2))), Bool.and(U32.is_eq(h1, h2), U32.is_eq(l1, l2)),
    Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Word.cmp(Nu.n64(), W64(h1, l1), W64(h2, l2)), W.seq(U32.cmp(h1, h2), U32.cmp(l1, l2)), cmp(h1, l1, h2, l2)),
    seq.eq(U32.cmp(h1, h2), U32.cmp(l1, l2)))

def is_lt(+h1: U32, +l1: U32, +h2: U32, +l2: U32) ->
  {In.Int.is_lt_u(Nu.n64(), W64(h1, l1), W64(h2, l2)) == Bool.or(U32.is_lt(h1, h2), Bool.and(U32.is_eq(h1, h2), U32.is_lt(l1, l2))) : Bool}:
  Equal.trans(Bool, Cmp.is_lt(Word.cmp(Nu.n64(), W64(h1, l1), W64(h2, l2))), Cmp.is_lt(W.seq(U32.cmp(h1, h2), U32.cmp(l1, l2))), Bool.or(U32.is_lt(h1, h2), Bool.and(U32.is_eq(h1, h2), U32.is_lt(l1, l2))),
    Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Word.cmp(Nu.n64(), W64(h1, l1), W64(h2, l2)), W.seq(U32.cmp(h1, h2), U32.cmp(l1, l2)), cmp(h1, l1, h2, l2)),
    seq.lt(U32.cmp(h1, h2), U32.cmp(l1, l2)))

# with no low half on the right, the high halves decide
def ge.hi.of(c: Cmp, d: Cmp, h: {Cmp.is_ge(d) == True{} : Bool}) -> {Cmp.is_ge(W.seq(c, d)) == Cmp.is_ge(c) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      h
    case GT{}:
      {==}

def is_ge.hi(+h: U32, +l: U32, +k: U32) -> {In.Int.is_ge_u(Nu.n64(), W64(h, l), W64(k, 0)) == U32.is_ge(h, k) : Bool}:
  Equal.trans(Bool, Cmp.is_ge(Word.cmp(Nu.n64(), W64(h, l), W64(k, 0))), Cmp.is_ge(W.seq(U32.cmp(h, k), U32.cmp(l, 0))), U32.is_ge(h, k),
    Equal.cong(Cmp, Bool, c => Cmp.is_ge(c), Word.cmp(Nu.n64(), W64(h, l), W64(k, 0)), W.seq(U32.cmp(h, k), U32.cmp(l, 0)), cmp(h, l, k, 0)),
    ge.hi.of(U32.cmp(h, k), U32.cmp(l, 0), ge.zero(l)))

def lt.ge(c: Cmp) -> {Cmp.is_lt(c) == Bool.not(Cmp.is_ge(c)) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def is_lt.hi(+h: U32, +l: U32, +k: U32) -> {In.Int.is_lt_u(Nu.n64(), W64(h, l), W64(k, 0)) == U32.is_lt(h, k) : Bool}:
  %Equal.sym(Bool, U32.is_lt(h, k), Bool.not(U32.is_ge(h, k)), lt.ge(U32.cmp(h, k))) : {In.Int.is_lt_u(Nu.n64(), W64(h, l), W64(k, 0)) == _ : Bool}
  %is_ge.hi(h, l, k) : {In.Int.is_lt_u(Nu.n64(), W64(h, l), W64(k, 0)) == Bool.not(_) : Bool}
  lt.ge(Word.cmp(Nu.n64(), W64(h, l), W64(k, 0)))

def is_zero(+h: U32, +l: U32) -> {Sd.Word.is_zero(Nu.n64(), W64(h, l)) == Bool.and(U32.is_zero(h), U32.is_zero(l)) : Bool}:
  is_eq(h, l, 0, 0)

# Between 32 and 64 bits
# ----------------------

def extend_u(u: U32) -> {Sd.Word.pad(32n, 32n, bits(u)) == W64(0, u) : Word(64n)}:
  match u:
    case U32{+w}:
      W.pad.cat(32n, 32n, w)

# the sign of a number of 32 bits
def sign(u: U32) -> Bool:
  Sd.Word.msb(Nu.n32(), bits(u))

def extend_s.of(s: Bool, -w: Word(Nu.n32())) -> {Sd.Word.cat(Nu.n32(), Nu.n32(), w, Sd.Word.fill(Nu.n32(), s)) == W64(Bool.pick(U32, s, 4294967295, 0), U32{w}) : Word(Nu.n64())}:
  match s:
    case True{}:
      {==}
    case False{}:
      {==}

def extend_s(u: U32) -> {Sd.Word.extend(Nu.n32(), Nu.n32(), True{}, bits(u)) == W64(Bool.pick(U32, sign(u), 4294967295, 0), u) : Word(Nu.n64())}:
  match u:
    case U32{+w}:
      extend_s.of(Sd.Word.msb(Nu.n32(), w), w)

# Quotients and remainders
# ------------------------

def Quot(h1: U32, l1: U32, h2: U32, l2: U32) -> Word(Nu.n64()):
  Pair.fst(Word(Nu.n64()), Word(Nu.n64()), Sd.Word.divmod(Nu.n64(), Nu.n64(), W64(h1, l1), W64(h2, l2)))

def Rest(h1: U32, l1: U32, h2: U32, l2: U32) -> Word(Nu.n64()):
  Pair.snd(Word(Nu.n64()), Word(Nu.n64()), Sd.Word.divmod(Nu.n64(), Nu.n64(), W64(h1, l1), W64(h2, l2)))
