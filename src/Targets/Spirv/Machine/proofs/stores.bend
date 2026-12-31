import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as No
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ./writes.bend as W

# Code on buffers of which some words are known
# =============================================
#
# The buffers are bs, which nobody knows, and over them the words that a code wrote, the last one first. So a run that writes registers is a computation, and what it did
# not write is as it was.

type Store is Data:
  Store{b: U32, i: U32, x: U32}

def Stores() -> Data:
  List<&2, Store>

# bs with the word x at i of the buffer b, when that has it
def Do(+bs: Mm.Buffers, +b: U32, +i: U32, +x: U32) -> Mm.Buffers:
  Maybe.default(&2, Mm.Buffers, Me.Write(bs, b, i, x), bs)

def After(cs: Stores(), bs: Mm.Buffers) -> Mm.Buffers:
  match cs:
    case Nil{}:
      bs
    case Con{Store{b, i, x}, rest}:
      Do(After(rest, bs), b, i, x)

def Same(+c: U32, +j: U32, +b: U32, +i: U32) -> Bool:
  Bool.and(U32.is_eq(c, b), U32.is_eq(j, i))

# the word i of the buffer b
def Get(cs: Stores(), +bs: Mm.Buffers, +b: U32, +i: U32) -> Maybe<&2, U32>:
  match cs:
    case Nil{}:
      Me.Read(bs, b, i)
    case Con{Store{c, j, x}, rest}:
      Bool.pick(Maybe<&2, U32>, Same(c, j, b, i), Some{x}, Get(rest, bs, b, i))

# the buffers have all these places
def There(cs: Stores(), +bs: Mm.Buffers) -> Data:
  match cs:
    case Nil{}:
      Unit
    case Con{Store{b, i, _}, rest}:
      K.P2(W.In(bs, b, i), There(rest, bs))

# One write
# ---------

def do.is.of(+bs: Mm.Buffers, +b: U32, +i: U32, +x: U32, h: W.Can(bs, b, i, x)) -> {Me.Write(bs, b, i, x) == Some{Do(bs, b, i, x)} : Maybe<&2, Mm.Buffers>}:
  (+d, +e) = h
  %Equal.sym(Maybe<&2, Mm.Buffers>, Me.Write(bs, b, i, x), Some{d}, e) : {_ == Some{Maybe.default(&2, Mm.Buffers, _, bs)} : Maybe<&2, Mm.Buffers>}
  {==}

def do.is(+bs: Mm.Buffers, +b: U32, +i: U32, +x: U32, h: W.In(bs, b, i)) -> {Me.Write(bs, b, i, x) == Some{Do(bs, b, i, x)} : Maybe<&2, Mm.Buffers>}:
  do.is.of(bs, b, i, x, W.can(bs, b, i, x, h))

def do.size(+bs: Mm.Buffers, +b: U32, +i: U32, +x: U32, +c: U32, h: W.In(bs, b, i)) -> {W.Size(Do(bs, b, i, x), c) == W.Size(bs, c) : Maybe<&2, U32>}:
  W.size(bs, b, i, x, Do(bs, b, i, x), c, do.is(bs, b, i, x, h))

def after.size(cs: Stores(), +bs: Mm.Buffers, +c: U32, h: There(cs, bs)) -> {W.Size(After(cs, bs), c) == W.Size(bs, c) : Maybe<&2, U32>}:
  match cs h:
    case Nil{} _:
      {==}
    case Con{Store{+b, +i, +x}, +rest} Tuple{a, +t}:
      Equal.trans(Maybe<&2, U32>, W.Size(Do(After(rest, bs), b, i, x), c), W.Size(After(rest, bs), c), W.Size(bs, c),
        do.size(After(rest, bs), b, i, x, c, W.in.move(bs, After(rest, bs), b, i, after.size(rest, bs, b, t), a)), after.size(rest, bs, c, t))

# the places stay there
def after.in(+cs: Stores(), +bs: Mm.Buffers, +b: U32, +i: U32, t: There(cs, bs), h: W.In(bs, b, i)) -> W.In(After(cs, bs), b, i):
  W.in.move(bs, After(cs, bs), b, i, after.size(cs, bs, b, t), h)

# Reading
# -------

def apart.word(+c: U32, +j: U32, +b: U32, +i: U32, f: {U32.is_eq(j, i) == False{} : Bool}) -> {W.Apart(c, j, b, i) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(i, j), False{}, No.eq.sym(j, i, False{}, f)) : {Bool.or(Bool.not(U32.is_eq(b, c)), Bool.not(_)) == True{} : Bool}
  K.or.t(Bool.not(U32.is_eq(b, c)))

def apart.buf(+c: U32, +j: U32, +b: U32, +i: U32, e: {U32.is_eq(c, b) == False{} : Bool}) -> {W.Apart(c, j, b, i) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(b, c), False{}, No.eq.sym(c, b, False{}, e)) : {Bool.or(Bool.not(_), Bool.not(U32.is_eq(i, j))) == True{} : Bool}
  {==}

def get.if(s: Bool, r: Bool, +bs: Mm.Buffers, +c: U32, +j: U32, +x: U32, +b: U32, +i: U32, +h: W.In(bs, c, j), +e: {U32.is_eq(c, b) == s : Bool}, +f: {U32.is_eq(j, i) == r : Bool}) ->
    {Me.Read(Do(bs, c, j, x), b, i) == Bool.pick(Maybe<&2, U32>, Bool.and(s, r), Some{x}, Me.Read(bs, b, i)) : Maybe<&2, U32>}:
  match s r:
    case True{} True{}:
      %No.eq.of(c, b, e) : {Me.Read(Do(bs, c, j, x), _, i) == Some{x} : Maybe<&2, U32>}
      %No.eq.of(j, i, f) : {Me.Read(Do(bs, c, j, x), c, _) == Some{x} : Maybe<&2, U32>}
      W.there(bs, c, j, x, Do(bs, c, j, x), do.is(bs, c, j, x, h))
    case True{} False{}:
      W.other(bs, c, j, x, Do(bs, c, j, x), b, i, do.is(bs, c, j, x, h), apart.word(c, j, b, i, f))
    case False{} r0:
      W.other(bs, c, j, x, Do(bs, c, j, x), b, i, do.is(bs, c, j, x, h), apart.buf(c, j, b, i, e))

def get.do(+bs: Mm.Buffers, +c: U32, +j: U32, +x: U32, +b: U32, +i: U32, h: W.In(bs, c, j)) -> {Me.Read(Do(bs, c, j, x), b, i) == Bool.pick(Maybe<&2, U32>, Same(c, j, b, i), Some{x}, Me.Read(bs, b, i)) : Maybe<&2, U32>}:
  get.if(U32.is_eq(c, b), U32.is_eq(j, i), bs, c, j, x, b, i, h, {==}, {==})

# LEMMA: what a code reads after its writes
def get(cs: Stores(), +bs: Mm.Buffers, +b: U32, +i: U32, h: There(cs, bs)) -> {Me.Read(After(cs, bs), b, i) == Get(cs, bs, b, i) : Maybe<&2, U32>}:
  match cs h:
    case Nil{} _:
      {==}
    case Con{Store{+c, +j, +x}, +rest} Tuple{a, +t}:
      Equal.trans(Maybe<&2, U32>, Me.Read(Do(After(rest, bs), c, j, x), b, i), Bool.pick(Maybe<&2, U32>, Same(c, j, b, i), Some{x}, Me.Read(After(rest, bs), b, i)), Bool.pick(Maybe<&2, U32>, Same(c, j, b, i), Some{x}, Get(rest, bs, b, i)),
        get.do(After(rest, bs), c, j, x, b, i, after.in(rest, bs, c, j, t, a)),
        Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, m => Bool.pick(Maybe<&2, U32>, Same(c, j, b, i), Some{x}, m), Me.Read(After(rest, bs), b, i), Get(rest, bs, b, i), get(rest, bs, b, i, t)))

# a write goes on top
def write(+cs: Stores(), +bs: Mm.Buffers, +b: U32, +i: U32, +x: U32, t: There(cs, bs), h: W.In(bs, b, i)) -> {Me.Write(After(cs, bs), b, i, x) == Some{After(Con{Store{b, i, x}, cs}, bs)} : Maybe<&2, Mm.Buffers>}:
  do.is(After(cs, bs), b, i, x, after.in(cs, bs, b, i, t, h))

# What is as it was
# -----------------

# none of the writes is to the word i of the buffer b
def Not(cs: Stores(), +b: U32, +i: U32) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{Store{c, j, _}, rest}:
      Bool.and(Bool.not(Same(c, j, b, i)), Not(rest, b, i))

def not.false(b: Bool, h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Equal.sym(Bool, False{}, True{}, h)
    case False{}:
      {==}

def get.not(cs: Stores(), +bs: Mm.Buffers, +b: U32, +i: U32, +h: {Not(cs, b, i) == True{} : Bool}) -> {Get(cs, bs, b, i) == Me.Read(bs, b, i) : Maybe<&2, U32>}:
  match cs:
    case Nil{}:
      {==}
    case Con{Store{+c, +j, +x}, +rest}:
      %Equal.sym(Bool, Same(c, j, b, i), False{}, not.false(Same(c, j, b, i), K.and.l(Bool.not(Same(c, j, b, i)), Not(rest, b, i), h))) : {Bool.pick(Maybe<&2, U32>, _, Some{x}, Get(rest, bs, b, i)) == Me.Read(bs, b, i) : Maybe<&2, U32>}
      get.not(rest, bs, b, i, K.and.r(Bool.not(Same(c, j, b, i)), Not(rest, b, i), h))

# LEMMA: a word that no write is to stays
def kept(+cs: Stores(), +bs: Mm.Buffers, +b: U32, +i: U32, t: There(cs, bs), h: {Not(cs, b, i) == True{} : Bool}) -> {Me.Read(After(cs, bs), b, i) == Me.Read(bs, b, i) : Maybe<&2, U32>}:
  Equal.trans(Maybe<&2, U32>, Me.Read(After(cs, bs), b, i), Get(cs, bs, b, i), Me.Read(bs, b, i), get(cs, bs, b, i, t), get.not(cs, bs, b, i, h))

