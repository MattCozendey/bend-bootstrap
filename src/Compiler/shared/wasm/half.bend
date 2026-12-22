# Facts about Wasm: 64 bits in two halves
# =======================================
#
# W64(hi, lo) is the word of 64 bits whose halves are the numbers hi and lo.
# These facts say what the instructions on 64 bits do with the halves.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Wasm/shared/shared/num/int.bend as In
import ./kit.bend as K
import ./word.bend as W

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
      Equal.cong(Word(32n), U32, w => U32{w}, Sd.Word.low(32n, 32n, W.cat(32n, 32n, b, a)), b, W.low.cat(32n, 32n, b, a))

def hi.of(h: U32, l: U32) -> {hi(W64(h, l)) == h : U32}:
  match h l:
    case U32{+a} U32{+b}:
      Equal.cong(Word(32n), U32, w => U32{w}, Sd.Word.high(32n, 32n, W.cat(32n, 32n, b, a)), a, W.high.cat(32n, 32n, b, a))

# each word has two halves
def eta(+w: Word(64n)) -> {W64(hi(w), lo(w)) == w : Word(64n)}:
  W.cat.eta(32n, 32n, w)

# the same halves, the same word
def inj(+h1: U32, +l1: U32, +h2: U32, +l2: U32, +e: {W64(h1, l1) == W64(h2, l2) : Word(64n)}) -> K.P2({h1 == h2 : U32}, {l1 == l2 : U32}):
  ((%hi.of(h1, l1) : {_ == h2 : U32}; %hi.of(h2, l2) : {hi(W64(h1, l1)) == _ : U32}; Equal.cong(Word(64n), U32, w => hi(w), W64(h1, l1), W64(h2, l2), e) : {h1 == h2 : U32}),
   (%lo.of(h1, l1) : {_ == l2 : U32}; %lo.of(h2, l2) : {lo(W64(h1, l1)) == _ : U32}; Equal.cong(Word(64n), U32, w => lo(w), W64(h1, l1), W64(h2, l2), e) : {l1 == l2 : U32}))

# And, or, xor
# ------------

def and(h1: U32, l1: U32, h2: U32, l2: U32) -> {Word.and(64n, W64(h1, l1), W64(h2, l2)) == W64(U32.and(h1, h2), U32.and(l1, l2)) : Word(64n)}:
  match h1 l1 h2 l2:
    case U32{+a} U32{+b} U32{+c} U32{+d}:
      W.and.cat(32n, 32n, b, d, a, c)

def or(h1: U32, l1: U32, h2: U32, l2: U32) -> {Word.or(64n, W64(h1, l1), W64(h2, l2)) == W64(U32.or(h1, h2), U32.or(l1, l2)) : Word(64n)}:
  match h1 l1 h2 l2:
    case U32{+a} U32{+b} U32{+c} U32{+d}:
      W.or.cat(32n, 32n, b, d, a, c)

def xor(h1: U32, l1: U32, h2: U32, l2: U32) -> {Word.xor(64n, W64(h1, l1), W64(h2, l2)) == W64(U32.xor(h1, h2), U32.xor(l1, l2)) : Word(64n)}:
  match h1 l1 h2 l2:
    case U32{+a} U32{+b} U32{+c} U32{+d}:
      W.xor.cat(32n, 32n, b, d, a, c)

def u32.and.ones(a: U32) -> {U32.and(a, 4294967295) == a : U32}:
  match a:
    case U32{+w}:
      Equal.cong(Word(32n), U32, x => U32{x}, Word.and(32n, w, W.ones(32n)), w, W.and.ones(32n, w))

def u32.and.zero(a: U32) -> {U32.and(a, 0) == 0 : U32}:
  match a:
    case U32{+w}:
      Equal.cong(Word(32n), U32, x => U32{x}, Word.and(32n, w, Word.zero(32n)), Word.zero(32n), W.and.zero(32n, w))

def u32.or.zero(a: U32) -> {U32.or(a, 0) == a : U32}:
  match a:
    case U32{+w}:
      Equal.cong(Word(32n), U32, x => U32{x}, Word.or(32n, w, Word.zero(32n)), w, W.or.zero(32n, w))

def u32.zero.or(a: U32) -> {U32.or(0, a) == a : U32}:
  match a:
    case U32{+w}:
      Equal.cong(Word(32n), U32, x => U32{x}, Word.or(32n, Word.zero(32n), w), w, W.zero.or(32n, w))

# the low half alone, and the high one
def low(+h: U32, +l: U32) -> {Word.and(64n, W64(h, l), W64(0, 4294967295)) == W64(0, l) : Word(64n)}:
  %u32.and.zero(h) : {Word.and(64n, W64(h, l), W64(0, 4294967295)) == W64(_, l) : Word(64n)}
  %u32.and.ones(l) : {Word.and(64n, W64(h, l), W64(0, 4294967295)) == W64(U32.and(h, 0), _) : Word(64n)}
  and(h, l, 0, 4294967295)

def high(+h: U32, +l: U32) -> {Word.and(64n, W64(h, l), W64(4294967295, 0)) == W64(h, 0) : Word(64n)}:
  %u32.and.ones(h) : {Word.and(64n, W64(h, l), W64(4294967295, 0)) == W64(_, 0) : Word(64n)}
  %u32.and.zero(l) : {Word.and(64n, W64(h, l), W64(4294967295, 0)) == W64(U32.and(h, 4294967295), _) : Word(64n)}
  and(h, l, 4294967295, 0)

# a word with no low half, or'ed with one with no high half
def join(+h: U32, +l: U32) -> {Word.or(64n, W64(h, 0), W64(0, l)) == W64(h, l) : Word(64n)}:
  %u32.or.zero(h) : {Word.or(64n, W64(h, 0), W64(0, l)) == W64(_, l) : Word(64n)}
  %u32.zero.or(l) : {Word.or(64n, W64(h, 0), W64(0, l)) == W64(U32.or(h, 0), _) : Word(64n)}
  or(h, 0, 0, l)

# more bits in the high half
def or.hi(+h: U32, +l: U32, +k: U32) -> {Word.or(64n, W64(h, l), W64(k, 0)) == W64(U32.or(h, k), l) : Word(64n)}:
  %u32.or.zero(l) : {Word.or(64n, W64(h, l), W64(k, 0)) == W64(U32.or(h, k), _) : Word(64n)}
  or(h, l, k, 0)

def and.hi(+h: U32, +l: U32, +k: U32) -> {Word.and(64n, W64(h, l), W64(k, 4294967295)) == W64(U32.and(h, k), l) : Word(64n)}:
  %u32.and.ones(l) : {Word.and(64n, W64(h, l), W64(k, 4294967295)) == W64(U32.and(h, k), _) : Word(64n)}
  and(h, l, k, 4294967295)

def and.lo(+h: U32, +l: U32, +k: U32) -> {Word.and(64n, W64(h, l), W64(0, k)) == W64(0, U32.and(l, k)) : Word(64n)}:
  %u32.and.zero(h) : {Word.and(64n, W64(h, l), W64(0, k)) == W64(_, U32.and(l, k)) : Word(64n)}
  and(h, l, 0, k)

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
  U32{Word.adc(32n, bits(a), bits(b), True{}, k)}

def add(h1: U32, l1: U32, h2: U32, l2: U32) ->
  {Word.add(64n, W64(h1, l1), W64(h2, l2)) == W64(plus(h1, h2, carry(l1, l2)), U32.add(l1, l2)) : Word(64n)}:
  match h1 l1 h2 l2:
    case U32{+a} U32{+b} U32{+c} U32{+d}:
      W.adc.cat(32n, 32n, b, d, a, c, False{}, False{})

def plus.f(a: U32, b: U32) -> {plus(a, b, False{}) == U32.add(a, b) : U32}:
  match a b:
    case U32{_} U32{_}:
      {==}

# a sum with no carry
def add.nc(+h1: U32, +l1: U32, +h2: U32, +l2: U32, +e: {carry(l1, l2) == False{} : Bool}) ->
  {Word.add(64n, W64(h1, l1), W64(h2, l2)) == W64(U32.add(h1, h2), U32.add(l1, l2)) : Word(64n)}:
  %plus.f(h1, h2) : {Word.add(64n, W64(h1, l1), W64(h2, l2)) == W64(_, U32.add(l1, l2)) : Word(64n)}
  %e : {Word.add(64n, W64(h1, l1), W64(h2, l2)) == W64(plus(h1, h2, _), U32.add(l1, l2)) : Word(64n)}
  add(h1, l1, h2, l2)

def u32.add.zero(a: U32) -> {U32.add(a, 0) == a : U32}:
  match a:
    case U32{+w}:
      Equal.cong(Word(32n), U32, x => U32{x}, Word.adc(32n, w, Word.zero(32n), False{}, False{}), w, W.adc.zero(32n, w))

def u32.sub.zero(a: U32) -> {U32.sub(a, 0) == a : U32}:
  match a:
    case U32{+w}:
      Equal.cong(Word(32n), U32, x => U32{x}, Word.adc(32n, w, Word.zero(32n), True{}, True{}), w, W.sbc.zero(32n, w))

def carry.zero(a: U32) -> {carry(a, 0) == False{} : Bool}:
  match a:
    case U32{+w}:
      W.out.zero(32n, w)

# more in the high half; more in the low half
def add.hi(+h: U32, +l: U32, +k: U32) -> {Word.add(64n, W64(h, l), W64(k, 0)) == W64(U32.add(h, k), l) : Word(64n)}:
  %u32.add.zero(l) : {Word.add(64n, W64(h, l), W64(k, 0)) == W64(U32.add(h, k), _) : Word(64n)}
  add.nc(h, l, k, 0, carry.zero(l))

def add.lo(+h: U32, +l: U32, +k: U32, e: {carry(l, k) == False{} : Bool}) -> {Word.add(64n, W64(h, l), W64(0, k)) == W64(h, U32.add(l, k)) : Word(64n)}:
  %u32.add.zero(h) : {Word.add(64n, W64(h, l), W64(0, k)) == W64(_, U32.add(l, k)) : Word(64n)}
  add.nc(h, l, 0, k, e)

def over.ge(c: Cmp) -> {W.over(c, True{}) == Cmp.is_ge(c) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def sub.of(h1: U32, l1: U32, h2: U32, l2: U32) ->
  {Word.sub(64n, W64(h1, l1), W64(h2, l2)) == W64(minus(h1, h2, W.out(32n, bits(l1), bits(l2), True{}, True{})), U32.sub(l1, l2)) : Word(64n)}:
  match h1 l1 h2 l2:
    case U32{+a} U32{+b} U32{+c} U32{+d}:
      W.adc.cat(32n, 32n, b, d, a, c, True{}, True{})

def no_borrow(a: U32, b: U32) -> {W.out(32n, bits(a), bits(b), True{}, True{}) == U32.is_ge(a, b) : Bool}:
  match a b:
    case U32{+x} U32{+y}:
      Equal.trans(Bool, W.out(32n, x, y, True{}, True{}), W.over(Word.cmp(32n, x, y), True{}), Cmp.is_ge(Word.cmp(32n, x, y)),
        W.out.cmp(32n, x, y, True{}), over.ge(Word.cmp(32n, x, y)))

def sub(+h1: U32, +l1: U32, +h2: U32, +l2: U32) ->
  {Word.sub(64n, W64(h1, l1), W64(h2, l2)) == W64(minus(h1, h2, U32.is_ge(l1, l2)), U32.sub(l1, l2)) : Word(64n)}:
  %no_borrow(l1, l2) : {Word.sub(64n, W64(h1, l1), W64(h2, l2)) == W64(minus(h1, h2, _), U32.sub(l1, l2)) : Word(64n)}
  sub.of(h1, l1, h2, l2)

def minus.t(a: U32, b: U32) -> {minus(a, b, True{}) == U32.sub(a, b) : U32}:
  match a b:
    case U32{_} U32{_}:
      {==}

# a difference with no borrow
def sub.nb(+h1: U32, +l1: U32, +h2: U32, +l2: U32, +e: {U32.is_ge(l1, l2) == True{} : Bool}) ->
  {Word.sub(64n, W64(h1, l1), W64(h2, l2)) == W64(U32.sub(h1, h2), U32.sub(l1, l2)) : Word(64n)}:
  %minus.t(h1, h2) : {Word.sub(64n, W64(h1, l1), W64(h2, l2)) == W64(_, U32.sub(l1, l2)) : Word(64n)}
  %e : {Word.sub(64n, W64(h1, l1), W64(h2, l2)) == W64(minus(h1, h2, _), U32.sub(l1, l2)) : Word(64n)}
  sub(h1, l1, h2, l2)

def ge.zero(a: U32) -> {U32.is_ge(a, 0) == True{} : Bool}:
  match a:
    case U32{+w}:
      Equal.trans(Bool, Cmp.is_ge(Word.cmp(32n, w, Word.zero(32n))), W.out(32n, w, Word.zero(32n), True{}, True{}), True{},
        Equal.sym(Bool, W.out(32n, w, Word.zero(32n), True{}, True{}), Cmp.is_ge(Word.cmp(32n, w, Word.zero(32n))), no_borrow(U32{w}, 0)), W.bout.zero(32n, w))

# less in the high half
def sub.hi(+h: U32, +l: U32, +k: U32) -> {Word.sub(64n, W64(h, l), W64(k, 0)) == W64(U32.sub(h, k), l) : Word(64n)}:
  %u32.sub.zero(l) : {Word.sub(64n, W64(h, l), W64(k, 0)) == W64(U32.sub(h, k), _) : Word(64n)}
  sub.nb(h, l, k, 0, ge.zero(l))

# Order
# -----

def cmp(h1: U32, l1: U32, h2: U32, l2: U32) -> {Word.cmp(64n, W64(h1, l1), W64(h2, l2)) == W.seq(U32.cmp(h1, h2), U32.cmp(l1, l2)) : Cmp}:
  match h1 l1 h2 l2:
    case U32{+a} U32{+b} U32{+c} U32{+d}:
      W.cmp.cat(32n, 32n, b, d, a, c)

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

def is_eq(+h1: U32, +l1: U32, +h2: U32, +l2: U32) -> {In.Int.is_eq(64n, W64(h1, l1), W64(h2, l2)) == Bool.and(U32.is_eq(h1, h2), U32.is_eq(l1, l2)) : Bool}:
  Equal.trans(Bool, Cmp.is_eq(Word.cmp(64n, W64(h1, l1), W64(h2, l2))), Cmp.is_eq(W.seq(U32.cmp(h1, h2), U32.cmp(l1, l2))), Bool.and(U32.is_eq(h1, h2), U32.is_eq(l1, l2)),
    Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Word.cmp(64n, W64(h1, l1), W64(h2, l2)), W.seq(U32.cmp(h1, h2), U32.cmp(l1, l2)), cmp(h1, l1, h2, l2)),
    seq.eq(U32.cmp(h1, h2), U32.cmp(l1, l2)))

def is_lt(+h1: U32, +l1: U32, +h2: U32, +l2: U32) ->
  {In.Int.is_lt_u(64n, W64(h1, l1), W64(h2, l2)) == Bool.or(U32.is_lt(h1, h2), Bool.and(U32.is_eq(h1, h2), U32.is_lt(l1, l2))) : Bool}:
  Equal.trans(Bool, Cmp.is_lt(Word.cmp(64n, W64(h1, l1), W64(h2, l2))), Cmp.is_lt(W.seq(U32.cmp(h1, h2), U32.cmp(l1, l2))), Bool.or(U32.is_lt(h1, h2), Bool.and(U32.is_eq(h1, h2), U32.is_lt(l1, l2))),
    Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Word.cmp(64n, W64(h1, l1), W64(h2, l2)), W.seq(U32.cmp(h1, h2), U32.cmp(l1, l2)), cmp(h1, l1, h2, l2)),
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

def is_ge.hi(+h: U32, +l: U32, +k: U32) -> {In.Int.is_ge_u(64n, W64(h, l), W64(k, 0)) == U32.is_ge(h, k) : Bool}:
  Equal.trans(Bool, Cmp.is_ge(Word.cmp(64n, W64(h, l), W64(k, 0))), Cmp.is_ge(W.seq(U32.cmp(h, k), U32.cmp(l, 0))), U32.is_ge(h, k),
    Equal.cong(Cmp, Bool, c => Cmp.is_ge(c), Word.cmp(64n, W64(h, l), W64(k, 0)), W.seq(U32.cmp(h, k), U32.cmp(l, 0)), cmp(h, l, k, 0)),
    ge.hi.of(U32.cmp(h, k), U32.cmp(l, 0), ge.zero(l)))

def lt.ge(c: Cmp) -> {Cmp.is_lt(c) == Bool.not(Cmp.is_ge(c)) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def is_lt.hi(+h: U32, +l: U32, +k: U32) -> {In.Int.is_lt_u(64n, W64(h, l), W64(k, 0)) == U32.is_lt(h, k) : Bool}:
  %Equal.sym(Bool, U32.is_lt(h, k), Bool.not(U32.is_ge(h, k)), lt.ge(U32.cmp(h, k))) : {In.Int.is_lt_u(64n, W64(h, l), W64(k, 0)) == _ : Bool}
  %is_ge.hi(h, l, k) : {In.Int.is_lt_u(64n, W64(h, l), W64(k, 0)) == Bool.not(_) : Bool}
  lt.ge(Word.cmp(64n, W64(h, l), W64(k, 0)))

def is_zero(+h: U32, +l: U32) -> {Sd.Word.is_zero(64n, W64(h, l)) == Bool.and(U32.is_zero(h), U32.is_zero(l)) : Bool}:
  is_eq(h, l, 0, 0)

# Between 32 and 64 bits
# ----------------------

def extend_u(u: U32) -> {Sd.Word.pad(32n, 32n, bits(u)) == W64(0, u) : Word(64n)}:
  match u:
    case U32{+w}:
      W.pad.cat(32n, 32n, w)

# the sign of a number of 32 bits
def sign(u: U32) -> Bool:
  Sd.Word.msb(32n, bits(u))

def extend_s.of(s: Bool, -w: Word(32n)) -> {Sd.Word.cat(32n, 32n, w, Sd.Word.fill(32n, s)) == W64(Bool.pick(U32, s, 4294967295, 0), U32{w}) : Word(64n)}:
  match s:
    case True{}:
      {==}
    case False{}:
      {==}

def extend_s(u: U32) -> {Sd.Word.extend(32n, 32n, True{}, bits(u)) == W64(Bool.pick(U32, sign(u), 4294967295, 0), u) : Word(64n)}:
  match u:
    case U32{+w}:
      extend_s.of(Sd.Word.msb(32n, w), w)
