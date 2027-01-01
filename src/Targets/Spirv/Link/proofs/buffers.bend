import Base
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Tr
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/low.bend as Lo
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/kit.bend as K

# Untouched buffers
# =================

def Same(+m: Mm.Buffers, +m2: Mm.Buffers, +t: U32) -> Data:
  {Mm.Buffers.at(m2, t) == Mm.Buffers.at(m, t) : Maybe<&2, Mm.Buffer>}

def trans(+t: U32, +m2: Mm.Buffers, +m1: Mm.Buffers, +m: Mm.Buffers,
  a: Same(m1, m2, t), b: Same(m, m1, t)) -> Same(m, m2, t):
  Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m2, t), Mm.Buffers.at(m1, t), Mm.Buffers.at(m, t), a, b)

def read(+m: Mm.Buffers, +m2: Mm.Buffers, +i: U32, +t: U32, same: Same(m, m2, t)) ->
  {Me.Read(m2, t, i) == Me.Read(m, t, i) : Maybe<&2, U32>}:
  Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, d => W.Read.at(d, i),
    Mm.Buffers.at(m2, t), Mm.Buffers.at(m, t), same)

def write.of(+m: Mm.Buffers, +b: U32, +j: U32, +v: U32, +m2: Mm.Buffers, +t: U32,
  h: W.Changed(m, b, j, v, m2), hne: {U32.is_eq(t, b) == False{} : Bool}) -> Same(m, m2, t):
  (+d, (_, (_, em))) = h
  %em : Same(m, _, t)
  W.with.other(m, b, Mm.Buffer.with_word(d, j, Me.Word.of(v)), t, hne)

def write(+m: Mm.Buffers, +b: U32, +j: U32, +v: U32, +m2: Mm.Buffers, +t: U32,
  w: {Me.Write(m, b, j, v) == Some{m2} : Maybe<&2, Mm.Buffers>}, hne: {U32.is_eq(t, b) == False{} : Bool}) -> Same(m, m2, t):
  write.of(m, b, j, v, m2, t, W.changed(m, b, j, v, m2, w), hne)

def put.of(+m: Mm.Buffers, +b: U32, +j: U32, +l0: U32, +h0: U32, +m2: Mm.Buffers, +t: U32,
  h: W.First(m, b, j, l0, h0, m2), +hne: {U32.is_eq(t, b) == False{} : Bool}) -> Same(m, m2, t):
  (+c, (w1, w2)) = h
  trans(t, m2, c, m, write(c, b, U32.add(j, 1), h0, m2, t, w2, hne), write(m, b, j, l0, c, t, w1, hne))

def put(+m: Mm.Buffers, +b: U32, +j: U32, +l0: U32, +h0: U32, +m2: Mm.Buffers, +t: U32,
  p: W.Put(m, b, j, l0, h0, m2), +hne: {U32.is_eq(t, b) == False{} : Bool}) -> Same(m, m2, t):
  put.of(m, b, j, l0, h0, m2, t, W.first(m, b, j, l0, h0, m2, p), hne)

def low(vs: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, +t: U32, +hne: {U32.is_eq(t, 0) == False{} : Bool},
  l: Lo.Lows(vs, m, m2)) -> Same(m, m2, t):
  match vs l:
    case Nil{} e:
      %e : Same(m, _, t)
      {==}
    case Con{Lo.Low{+i, +x}, rest} Tuple{+m1, Tuple{_, Tuple{w, more}}}:
      trans(t, m2, m1, m, low(rest, m1, m2, t, hne, more), write(m, 0, i, x, m1, t, w, hne))

# Resizing the array buffer preserves its words but can change its size.
# ---------------------------------------------------------------------

def Buf.words(buf: Mm.Buffer) -> Tr.Tree<Word(Nu.n32())>:
  match buf:
    case Mm.Buffer{_, ws, _}:
      ws

def BufWords(m: Mm.Buffers, b: U32) -> Maybe<&2, Tr.Tree<Word(Nu.n32())>>:
  Maybe.map(&2, Mm.Buffer, Tr.Tree<Word(Nu.n32())>, buf => Buf.words(buf), Mm.Buffers.at(m, b))

# the buffer k has the same words, but may have another size
def SameWords(+m: Mm.Buffers, +m2: Mm.Buffers, +k: U32) -> Data:
  {BufWords(m2, k) == BufWords(m, k) : Maybe<&2, Tr.Tree<Word(Nu.n32())>>}

# that holds for the buffers 2 and 1
def SameBuf2(+m: Mm.Buffers, +m2: Mm.Buffers) -> Data:
  K.P2(SameWords(m, m2, 2), SameWords(m, m2, 1))

def same2.bytes(-m: Mm.Buffers, -m2: Mm.Buffers, h: SameBuf2(m, m2)) -> SameWords(m, m2, 2):
  (a, _) = h
  a

def same2.cells(-m: Mm.Buffers, -m2: Mm.Buffers, h: SameBuf2(m, m2)) -> SameWords(m, m2, 1):
  (_, b) = h
  b

def same2.trans(+m: Mm.Buffers, +m1: Mm.Buffers, +m2: Mm.Buffers,
  h1: SameBuf2(m, m1), h2: SameBuf2(m1, m2)) -> SameBuf2(m, m2):
  (a1, b1) = h1
  (a2, b2) = h2
  (Equal.trans(Maybe<&2, Tr.Tree<Word(Nu.n32())>>, BufWords(m2, 2), BufWords(m1, 2), BufWords(m, 2), a2, a1),
    Equal.trans(Maybe<&2, Tr.Tree<Word(Nu.n32())>>, BufWords(m2, 1), BufWords(m1, 1), BufWords(m, 1), b2, b1))

def words.of.at(+m: Mm.Buffers, +m2: Mm.Buffers, +k: U32, e: Same(m, m2, k)) -> SameWords(m, m2, k):
  Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, Tr.Tree<Word(Nu.n32())>>,
    mb => Maybe.map(&2, Mm.Buffer, Tr.Tree<Word(Nu.n32())>, buf => Buf.words(buf), mb),
    Mm.Buffers.at(m2, k), Mm.Buffers.at(m, k), e)

# a write to the buffer 0
def same2.put(+m: Mm.Buffers, +b: U32, +j: U32, +l0: U32, +h0: U32, +m2: Mm.Buffers,
  +p: W.Put(m, b, j, l0, h0, m2), +zero: {b == 0 : U32}) -> SameBuf2(m, m2):
  +q = {(%zero : W.Put(m, _, j, l0, h0, m2); p) : W.Put(m, 0, j, l0, h0, m2)}
  (words.of.at(m, m2, 2, put(m, 0, j, l0, h0, m2, 2, q, {==})), words.of.at(m, m2, 1, put(m, 0, j, l0, h0, m2, 1, q, {==})))

def same2.low(+vs: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, +l: Lo.Lows(vs, m, m2)) -> SameBuf2(m, m2):
  (words.of.at(m, m2, 2, low(vs, m, m2, 2, {==}, l)), words.of.at(m, m2, 1, low(vs, m, m2, 1, {==}, l)))