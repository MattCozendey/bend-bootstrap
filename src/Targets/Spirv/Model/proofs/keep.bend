# What a write leaves of the memory
# =================================
#
# A word is protected when the guard of the pair does not let a write of it pass (Spirv.outside): one of its bytes is not safe to write, or it is in the window of
# the input. A write that passes the guard leaves each protected word as it was, and the size of the buffer.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/numop.bend as Q
import ../../../Pair/Model/host.bend as H
import ../../../Pair/proofs/parts.bend as Pt
import ../host.bend as Sh
import ../shared/memory.bend as Mm
import ../shared/shared/tree.bend as Tr
import ../shared/shared/proofs/tree.bend as T
import ../shared/proofs/alone.bend as Al

def MB() -> Data:
  Maybe<&2, Mm.Buffer>

# What holds of a result, if there is one
# ---------------------------------------

def Each(-A: Data, P: A -> Type, m: Maybe<&2, A>) -> Type:
  match m:
    case None{}:
      Unit
    case Some{x}:
      P(x)

def each.bind(-A: Data, -B: Data, -P: A -> Type, -R: B -> Type, m: Maybe<&2, A>, -f: A -> Maybe<&2, B>, h: Each(A, P, m), g: @+x: A -> P(x) -> Each(B, R, f(x))) -> Each(B, R, Maybe.bind(&2, A, B, m, f)):
  match m:
    case None{}:
      Unit{}
    case Some{+x}:
      g(x)(h)

def each.map(-A: Data, -B: Data, -P: A -> Type, -R: B -> Type, m: Maybe<&2, A>, -f: A -> B, h: Each(A, P, m), g: @+x: A -> P(x) -> R(f(x))) -> Each(B, R, Maybe.map(&2, A, B, f, m)):
  match m:
    case None{}:
      Unit{}
    case Some{+x}:
      g(x)(h)

def each.pick(-A: Data, -P: A -> Type, b: Bool, -m: Maybe<&2, A>, h: {b == True{} : Bool} -> Each(A, P, m)) -> Each(A, P, Bool.pick(Maybe<&2, A>, b, m, None{})):
  match b:
    case True{}:
      h({==})
    case False{}:
      Unit{}

# the result is this one
def Is(-A: Data, -m: Maybe<&2, A>, x: A) -> Type:
  {m == Some{x} : Maybe<&2, A>}

def each.is(-A: Data, m: Maybe<&2, A>) -> Each(A, Is(A, m), m):
  match m:
    case None{}:
      Unit{}
    case Some{_}:
      {==}

def each.any(-A: Data, m: Maybe<&2, A>) -> Each(A, _ => Unit, m):
  match m:
    case None{}:
      Unit{}
    case Some{_}:
      Unit{}

# Protected words
# ---------------

def Shut(-live: H.Live, -lo: Nat, -hi: Nat, -w: U32) -> Data:
  {Sh.Spirv.outside(live, lo, hi, U32.to_nat(w), 1n) == False{} : Bool}

def Open(-live: H.Live, -lo: Nat, -hi: Nat, -at: Nat, -n: Nat) -> Data:
  {Sh.Spirv.outside(live, lo, hi, at, n) == True{} : Bool}

def four.add(+a: Nat, +i: Nat) -> {Nat.mul(4n, Nat.add(a, i)) == Nat.add(Nat.mul(4n, a), Nat.mul(4n, i)) : Nat}:
  Li.mul.add.r(4n, a, i)

def four.le(+a: Nat, +b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(Nat.mul(4n, a), Nat.mul(4n, b)) == True{} : Bool}:
  Li.le.of(Nat.mul(4n, a), Nat.mul(4n, b), Li.d.mul.l(4n, a, b, Li.d.of(a, b, h)))

# m words from the word at + i on are as open as the n words that hold them
def open.part(+live: H.Live, +lo: Nat, +hi: Nat, +at: Nat, +n: Nat, +i: Nat, +m: Nat, +le: {Nat.is_le(Nat.add(i, m), n) == True{} : Bool}, h: Open(live, lo, hi, at, n)) -> Open(live, lo, hi, Nat.add(at, i), m):
  Pt.and.i(H.Live.safe(live, Nat.mul(4n, at), Nat.mul(4n, n)), Bool.or(Nat.is_le(Nat.add(at, n), lo), Nat.is_le(hi, at)),
    H.Live.safe(live, Nat.mul(4n, Nat.add(at, i)), Nat.mul(4n, m)), Bool.or(Nat.is_le(Nat.add(Nat.add(at, i), m), lo), Nat.is_le(hi, Nat.add(at, i))),
    e => (%Equal.sym(Nat, Nat.mul(4n, Nat.add(at, i)), Nat.add(Nat.mul(4n, at), Nat.mul(4n, i)), four.add(at, i)) : {H.Live.safe(live, _, Nat.mul(4n, m)) == True{} : Bool};
      Pt.part(live, Nat.mul(4n, at), Nat.mul(4n, n), Nat.mul(4n, i), Nat.mul(4n, m),
        (%four.add(i, m) : {Nat.is_le(_, Nat.mul(4n, n)) == True{} : Bool}; four.le(Nat.add(i, m), n, le)), e)),
    e => Pt.or.i(Nat.is_le(Nat.add(at, n), lo), Nat.is_le(hi, at), Nat.is_le(Nat.add(Nat.add(at, i), m), lo), Nat.is_le(hi, Nat.add(at, i)),
      g => K.le.trans(Nat.add(Nat.add(at, i), m), Nat.add(at, n), lo,
        (%Equal.sym(Nat, Nat.add(Nat.add(at, i), m), Nat.add(at, Nat.add(i, m)), K.add.assoc(at, i, m)) : {Nat.is_le(_, Nat.add(at, n)) == True{} : Bool}; K.le.mono(at, Nat.add(i, m), n, le)), g),
      g => K.le.trans(hi, at, Nat.add(at, i), g, K.le.add(at, i)), e), h)

# the first of 1 + n words, and the rest
def open.first(+live: H.Live, +lo: Nat, +hi: Nat, +at: Nat, +n: Nat, h: Open(live, lo, hi, at, 1n+n)) -> Open(live, lo, hi, at, 1n):
  %K.add.zero(at) : Open(live, lo, hi, _, 1n)
  open.part(live, lo, hi, at, 1n+n, 0n, 1n, K.le.of_zero(n), h)

def add.one(+at: Nat) -> {Nat.add(at, 1n) == 1n+at : Nat}:
  Equal.trans(Nat, Nat.add(at, 1n), 1n+Nat.add(at, 0n), 1n+at, K.add.succ(at, 0n), Equal.cong(Nat, Nat, z => 1n+z, Nat.add(at, 0n), at, K.add.zero(at)))

def open.rest(+live: H.Live, +lo: Nat, +hi: Nat, +at: Nat, +n: Nat, h: Open(live, lo, hi, at, 1n+n)) -> Open(live, lo, hi, 1n+at, n):
  %add.one(at) : Open(live, lo, hi, _, n)
  open.part(live, lo, hi, at, 1n+n, 1n, n, K.le.refl(n), h)

# a word with a byte that is not safe is protected, for each window
def shut.byte.of(b: Bool, +live: H.Live, +lo: Nat, +hi: Nat, +w: U32, +i: Nat, +hi4: {Nat.is_lt(i, 4n) == True{} : Bool}, +no: {H.Live.safe(live, Nat.add(Nat.mul(4n, U32.to_nat(w)), i), 1n) == False{} : Bool},
  +e: {Sh.Spirv.outside(live, lo, hi, U32.to_nat(w), 1n) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      +at = Nat.mul(4n, U32.to_nat(w))
      Equal.trans(Bool, True{}, H.Live.safe(live, Nat.add(at, i), 1n), False{},
        Equal.sym(Bool, H.Live.safe(live, Nat.add(at, i), 1n), True{},
          Pt.part(live, at, 4n, i, 1n, (%Equal.sym(Nat, Nat.add(i, 1n), 1n+i, add.one(i)) : {Nat.is_le(_, 4n) == True{} : Bool}; K.lt.le(i, 4n, hi4)),
            K.and.l(H.Live.safe(live, at, 4n), Bool.or(Nat.is_le(Nat.add(U32.to_nat(w), 1n), lo), Nat.is_le(hi, U32.to_nat(w))), e))), no)

def shut.byte(+live: H.Live, +lo: Nat, +hi: Nat, +w: U32, +i: Nat, +hi4: {Nat.is_lt(i, 4n) == True{} : Bool}, +no: {H.Live.safe(live, Nat.add(Nat.mul(4n, U32.to_nat(w)), i), 1n) == False{} : Bool}) -> Shut(live, lo, hi, w):
  shut.byte.of(Sh.Spirv.outside(live, lo, hi, U32.to_nat(w), 1n), live, lo, hi, w, i, hi4, no, {==})

# Two buffers
# -----------

def Same(-live: H.Live, -lo: Nat, -hi: Nat, -b: Mm.Buffer, -b2: Mm.Buffer) -> Type:
  @+w: U32 -> @+no: Shut(live, lo, hi, w) -> {Mm.Buffer.word(b2, w) == Mm.Buffer.word(b, w) : Word(32n)}

# b2 is b after some writes to words that are not protected
def Stay(-live: H.Live, -lo: Nat, -hi: Nat, -b: Mm.Buffer, -b2: Mm.Buffer) -> Type:
  {Mm.Buffer.size(b2) == Mm.Buffer.size(b) : U32} & Same(live, lo, hi, b, b2)

def stay.refl(-live: H.Live, -lo: Nat, -hi: Nat, -b: Mm.Buffer) -> Stay(live, lo, hi, b, b):
  ({==}, w => no => {==})

def stay.trans(-live: H.Live, -lo: Nat, -hi: Nat, +a: Mm.Buffer, +b: Mm.Buffer, +c: Mm.Buffer, f: Stay(live, lo, hi, a, b), g: Stay(live, lo, hi, b, c)) -> Stay(live, lo, hi, a, c):
  (e, h) = f
  (d, k) = g
  (Equal.trans(U32, Mm.Buffer.size(c), Mm.Buffer.size(b), Mm.Buffer.size(a), d, e),
    +w => +no => Equal.trans(Word(32n), Mm.Buffer.word(c, w), Mm.Buffer.word(b, w), Mm.Buffer.word(a, w), k(w)(no), h(w)(no)))

# only the marks of a buffer changed
def Quiet(-b: Mm.Buffer, -b2: Mm.Buffer) -> Data:
  {Mm.Buffer.settle(b2) == Mm.Buffer.settle(b) : Mm.Buffer}

def quiet.stay(-live: H.Live, -lo: Nat, -hi: Nat, +b: Mm.Buffer, +b2: Mm.Buffer, +e: Quiet(b, b2)) -> Stay(live, lo, hi, b, b2):
  (Equal.trans(U32, Mm.Buffer.size(b2), Mm.Buffer.size(Mm.Buffer.settle(b)), Mm.Buffer.size(b),
     (%e : {Mm.Buffer.size(b2) == Mm.Buffer.size(_) : U32}; Equal.sym(U32, Mm.Buffer.size(Mm.Buffer.settle(b2)), Mm.Buffer.size(b2), Al.size.settle(b2))), Al.size.settle(b)),
    +w => no => Equal.trans(Word(32n), Mm.Buffer.word(b2, w), Mm.Buffer.word(Mm.Buffer.settle(b), w), Mm.Buffer.word(b, w),
      (%e : {Mm.Buffer.word(b2, w) == Mm.Buffer.word(_, w) : Word(32n)}; Equal.sym(Word(32n), Mm.Buffer.word(Mm.Buffer.settle(b2), w), Mm.Buffer.word(b2, w), Al.word.settle(b2, w))), Al.word.settle(b, w)))

# A write of one word
# -------------------

def word.other(b: Mm.Buffer, +w0: U32, +x: Word(32n), +w: U32, h: {U32.is_eq(w, w0) == False{} : Bool}) -> {Mm.Buffer.word(Mm.Buffer.with_word(b, w0, x), w) == Mm.Buffer.word(b, w) : Word(32n)}:
  match b:
    case Mm.Buffer{_, +ws, _}:
      Equal.cong(Maybe<&2, Word(32n)>, Word(32n), m => Maybe.default(&2, Word(32n), m, Word.zero(32n)), Tr.Tree.get(Word(32n), Tr.Tree.set(Word(32n), ws, w0, x), w), Tr.Tree.get(Word(32n), ws, w), T.other(Word(32n), w, w0, x, ws, h))

def size.word(b: Mm.Buffer, -w: U32, -x: Word(32n)) -> {Mm.Buffer.size(Mm.Buffer.with_word(b, w, x)) == Mm.Buffer.size(b) : U32}:
  match b:
    case Mm.Buffer{_, _, _}:
      {==}

def put.word(s: Bool, +live: H.Live, +lo: Nat, +hi: Nat, +b: Mm.Buffer, +w0: U32, +x: Word(32n), +w: U32, +e: {U32.is_eq(w, w0) == s : Bool}, +hs: Open(live, lo, hi, U32.to_nat(w0), 1n), +no: Shut(live, lo, hi, w)) ->
  {Mm.Buffer.word(Mm.Buffer.with_word(b, w0, x), w) == Mm.Buffer.word(b, w) : Word(32n)}:
  match s:
    case False{}:
      word.other(b, w0, x, w, e)
    case True{}:
      K.ft({Mm.Buffer.word(Mm.Buffer.with_word(b, w0, x), w) == Mm.Buffer.word(b, w) : Word(32n)},
        Equal.trans(Bool, True{}, Sh.Spirv.outside(live, lo, hi, U32.to_nat(w0), 1n), False{}, Equal.sym(Bool, Sh.Spirv.outside(live, lo, hi, U32.to_nat(w0), 1n), True{}, hs),
          (%Q.eq.of(w, w0, e) : Shut(live, lo, hi, _); no)))

# LEMMA: a write of a word that passes the guard
def put(+live: H.Live, +lo: Nat, +hi: Nat, +b: Mm.Buffer, +w0: U32, +x: Word(32n), +hs: Open(live, lo, hi, U32.to_nat(w0), 1n)) -> Stay(live, lo, hi, b, Mm.Buffer.with_word(b, w0, x)):
  (size.word(b, w0, x), +w => +no => put.word(U32.is_eq(w, w0), live, lo, hi, b, w0, x, w, {==}, hs, no))

def each.imp(-A: Data, -P: A -> Type, -R: A -> Type, m: Maybe<&2, A>, h: Each(A, P, m), g: @+x: A -> P(x) -> R(x)) -> Each(A, R, m):
  match m:
    case None{}:
      Unit{}
    case Some{+x}:
      g(x)(h)

# The buffer 1 of two lists of buffers
# ------------------------------------

def Stays(-live: H.Live, -lo: Nat, -hi: Nat, m: MB(), m2: MB()) -> Type:
  match m m2:
    case None{} None{}:
      Unit
    case Some{b} Some{b2}:
      Stay(live, lo, hi, b, b2)
    case _ _:
      Empty

def stays.refl(-live: H.Live, -lo: Nat, -hi: Nat, m: MB()) -> Stays(live, lo, hi, m, m):
  match m:
    case None{}:
      Unit{}
    case Some{b}:
      stay.refl(live, lo, hi, b)

def stays.eq(-live: H.Live, -lo: Nat, -hi: Nat, +m: MB(), +m2: MB(), e: {m2 == m : MB()}) -> Stays(live, lo, hi, m, m2):
  %Equal.sym(MB(), m2, m, e) : Stays(live, lo, hi, m, _)
  stays.refl(live, lo, hi, m)

def stays.trans(-live: H.Live, -lo: Nat, -hi: Nat, a: MB(), b: MB(), c: MB(), f: Stays(live, lo, hi, a, b), g: Stays(live, lo, hi, b, c)) -> Stays(live, lo, hi, a, c):
  match a b c:
    case None{} None{} None{}:
      Unit{}
    case None{} None{} Some{_}:
      g
    case None{} Some{_} None{}:
      Unit{}
    case None{} Some{_} Some{_}:
      f
    case Some{_} None{} None{}:
      f
    case Some{x} None{} Some{z}:
      Empty.absurd(Stay(live, lo, hi, x, z), f)
    case Some{_} Some{_} None{}:
      g
    case Some{+x} Some{+y} Some{+z}:
      stay.trans(live, lo, hi, x, y, z, f, g)

def at.with(bs: Mm.Buffers, +i: U32, +d: Mm.Buffer) -> {Mm.Buffers.at(Mm.Buffers.with(bs, i, d), i) == Some{d} : MB()}:
  match bs:
    case Mm.Buffers{+t}:
      T.set(Mm.Buffer, i, d, t)

def at.other(bs: Mm.Buffers, +i: U32, +j: U32, +d: Mm.Buffer, h: {U32.is_eq(i, j) == False{} : Bool}) -> {Mm.Buffers.at(Mm.Buffers.with(bs, j, d), i) == Mm.Buffers.at(bs, i) : MB()}:
  match bs:
    case Mm.Buffers{+t}:
      T.other(Mm.Buffer, i, j, d, t, h)

def with.if(s: Bool, +live: H.Live, +lo: Nat, +hi: Nat, +bs: Mm.Buffers, +i: U32, +c: Mm.Buffer, +d: Mm.Buffer, +s1: {U32.is_eq(i, 1) == s : Bool}, +e: {Mm.Buffers.at(bs, i) == Some{c} : MB()},
  f: {U32.is_eq(i, 1) == True{} : Bool} -> Stay(live, lo, hi, c, d)) -> Stays(live, lo, hi, Mm.Buffers.at(bs, 1), Mm.Buffers.at(Mm.Buffers.with(bs, i, d), 1)):
  match s:
    case False{}:
      stays.eq(live, lo, hi, Mm.Buffers.at(bs, 1), Mm.Buffers.at(Mm.Buffers.with(bs, i, d), 1), at.other(bs, 1, i, d, Q.eq.sym(i, 1, False{}, s1)))
    case True{}:
      %Q.eq.of(i, 1, s1) : Stays(live, lo, hi, Mm.Buffers.at(bs, _), Mm.Buffers.at(Mm.Buffers.with(bs, i, d), _))
      %Equal.sym(MB(), Mm.Buffers.at(bs, i), Some{c}, e) : Stays(live, lo, hi, _, Mm.Buffers.at(Mm.Buffers.with(bs, i, d), i))
      %Equal.sym(MB(), Mm.Buffers.at(Mm.Buffers.with(bs, i, d), i), Some{d}, at.with(bs, i, d)) : Stays(live, lo, hi, Some{c}, _)
      f(s1)

# LEMMA: the buffer i becomes d. When it is the memory, d must be the memory after good writes
def with(+live: H.Live, +lo: Nat, +hi: Nat, +bs: Mm.Buffers, +i: U32, +c: Mm.Buffer, +d: Mm.Buffer, +e: {Mm.Buffers.at(bs, i) == Some{c} : MB()}, f: {U32.is_eq(i, 1) == True{} : Bool} -> Stay(live, lo, hi, c, d)) ->
  Stays(live, lo, hi, Mm.Buffers.at(bs, 1), Mm.Buffers.at(Mm.Buffers.with(bs, i, d), 1)):
  with.if(U32.is_eq(i, 1), live, lo, hi, bs, i, c, d, {==}, e, f)
