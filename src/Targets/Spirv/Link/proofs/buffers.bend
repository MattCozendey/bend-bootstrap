import Base
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Tr
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/host/low.bend as Lo
import ../../../../Shared/proofs/nums.bend as Nu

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

def SameBuf2(+m: Mm.Buffers, +m2: Mm.Buffers) -> Data:
  {BufWords(m2, 2) == BufWords(m, 2) : Maybe<&2, Tr.Tree<Word(Nu.n32())>>}

def same2.trans(+m: Mm.Buffers, +m1: Mm.Buffers, +m2: Mm.Buffers,
  h1: SameBuf2(m, m1), h2: SameBuf2(m1, m2)) -> SameBuf2(m, m2):
  Equal.trans(Maybe<&2, Tr.Tree<Word(Nu.n32())>>, BufWords(m2, 2), BufWords(m1, 2), BufWords(m, 2), h2, h1)

def same2.of.at(+m: Mm.Buffers, +m2: Mm.Buffers,
  e: Same(m, m2, 2)) -> SameBuf2(m, m2):
  Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, Tr.Tree<Word(Nu.n32())>>,
    mb => Maybe.map(&2, Mm.Buffer, Tr.Tree<Word(Nu.n32())>, buf => Buf.words(buf), mb),
    Mm.Buffers.at(m2, 2), Mm.Buffers.at(m, 2), e)

def same2.put(+m: Mm.Buffers, +b: U32, +j: U32, +l0: U32, +h0: U32, +m2: Mm.Buffers,
  p: W.Put(m, b, j, l0, h0, m2), +hne: {U32.is_eq(2, b) == False{} : Bool}) -> SameBuf2(m, m2):
  same2.of.at(m, m2, put(m, b, j, l0, h0, m2, 2, p, hne))

def same2.low(vs: List<&2, Lo.Low>, +m: Mm.Buffers, +m2: Mm.Buffers, l: Lo.Lows(vs, m, m2)) -> SameBuf2(m, m2):
  same2.of.at(m, m2, low(vs, m, m2, 2, {==}, l))
