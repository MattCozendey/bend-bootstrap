import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./writes.bend as W
import ./slice.bend as Sc
import ../../Link/proofs/frames.bend as Fr

# Each slice has a view
# =====================
#
# So ./slice.bend can speak of each lane whose words are in control. It does not go the other way: a code that ends on the slice may have no
# meaning on the view, as it may read a word of another slice.

# the word that control has at i, or 0
def Word.of(+bs: Mm.Buffers, +i: U32) -> U32:
  Maybe.default(&2, U32, Me.Read(bs, 0, i), 0)

def Cut(n: Nat, +bs: Mm.Buffers, +start: U32) -> Tr.Tree<Word(Nu.n32())>:
  match n:
    case 0n:
      Tr.Tree.none{}
    case 1n++p:
      Tr.Tree.set(Word(Nu.n32()), Cut(p, bs, start), Gr.U(p), Me.Word.of(Word.of(bs, U32.add(start, Gr.U(p)))))

def Cut.buffer(+bs: Mm.Buffers, +start: U32, +size: Nat) -> Mm.Buffer:
  Mm.Buffer{Gr.U(size), Cut(size, bs, start), Tr.Tree.none{}}

def Of(+bs: Mm.Buffers, +start: U32, +size: Nat) -> Mm.Buffers:
  Mm.Buffers.with(bs, 0, Cut.buffer(bs, start, size))

# control has the first n words of the slice
def Words.there(n: Nat, +bs: Mm.Buffers, +start: U32) -> Data:
  match n:
    case 0n:
      Unit
    case 1n++p:
      K.P2(Sigma<&2, &2, U32, x => {Me.Read(bs, 0, U32.add(start, Gr.U(p))) == Some{x} : Maybe<&2, U32>}>, Words.there(p, bs, start))

def u.ne.if(b: Bool, +i: Nat, +p: Nat, +fi: Sc.Yes(N.fits(Nu.n32(), i)), +fp: Sc.Yes(N.fits(Nu.n32(), p)), h: {Nat.is_lt(i, p) == True{} : Bool}, e: {U32.is_eq(Gr.U(i), Gr.U(p)) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      Sc.no(Nat.is_eq(i, p), {True{} == False{} : Bool},
        (%Equal.trans(Nat, i, U32.to_nat(Gr.U(p)), p, Equal.trans(Nat, i, U32.to_nat(Gr.U(i)), U32.to_nat(Gr.U(p)), Equal.sym(Nat, U32.to_nat(Gr.U(i)), i, N.fits.eq(Nu.n32(), i, fi)), Equal.cong(U32, Nat, x => U32.to_nat(x), Gr.U(i), Gr.U(p), Q.eq.of(Gr.U(i), Gr.U(p), e))), N.fits.eq(Nu.n32(), p, fp)) :
          {Nat.is_eq(i, _) == True{} : Bool}; K.eq.refl(i)), K.lt.ne(i, p, h))

def cut.at.if(b: Bool, +p: Nat, +i: Nat, +bs: Mm.Buffers, +start: U32, +fi: Sc.Yes(N.fits(Nu.n32(), i)), +fp: Sc.Yes(N.fits(Nu.n32(), p)), +e: {Nat.is_eq(i, p) == b : Bool}, +h: {Nat.is_lt(i, 1n+p) == True{} : Bool},
  r: {Nat.is_lt(i, p) == True{} : Bool} -> {Tr.Tree.get(Word(Nu.n32()), Cut(p, bs, start), Gr.U(i)) == Some{Me.Word.of(Word.of(bs, U32.add(start, Gr.U(i))))} : Maybe<&2, Word(Nu.n32())>}) ->
  {Tr.Tree.get(Word(Nu.n32()), Cut(1n+p, bs, start), Gr.U(i)) == Some{Me.Word.of(Word.of(bs, U32.add(start, Gr.U(i))))} : Maybe<&2, Word(Nu.n32())>}:
  match b:
    case True{}:
      %Equal.sym(Nat, i, p, K.eq.nat(i, p, e)) : {Tr.Tree.get(Word(Nu.n32()), Cut(1n+p, bs, start), Gr.U(_)) == Some{Me.Word.of(Word.of(bs, U32.add(start, Gr.U(_))))} : Maybe<&2, Word(Nu.n32())>}
      Tp.set(Word(Nu.n32()), Gr.U(p), Me.Word.of(Word.of(bs, U32.add(start, Gr.U(p)))), Cut(p, bs, start))
    case False{}:
      +l = K.lt.before(i, p, h, e)
      Equal.trans(Maybe<&2, Word(Nu.n32())>, Tr.Tree.get(Word(Nu.n32()), Cut(1n+p, bs, start), Gr.U(i)), Tr.Tree.get(Word(Nu.n32()), Cut(p, bs, start), Gr.U(i)), Some{Me.Word.of(Word.of(bs, U32.add(start, Gr.U(i))))},
        Tp.other(Word(Nu.n32()), Gr.U(i), Gr.U(p), Me.Word.of(Word.of(bs, U32.add(start, Gr.U(p)))), Cut(p, bs, start), u.ne.if(U32.is_eq(Gr.U(i), Gr.U(p)), i, p, fi, fp, l, {==})), r(l))

def cut.at(n: Nat, +i: Nat, +bs: Mm.Buffers, +start: U32, +fi: Sc.Yes(N.fits(Nu.n32(), i)), +fn: Sc.Yes(N.fits(Nu.n32(), n)), +h: {Nat.is_lt(i, n) == True{} : Bool}) ->
  {Tr.Tree.get(Word(Nu.n32()), Cut(n, bs, start), Gr.U(i)) == Some{Me.Word.of(Word.of(bs, U32.add(start, Gr.U(i))))} : Maybe<&2, Word(Nu.n32())>}:
  match n:
    case 0n:
      K.lt.zero({Tr.Tree.get(Word(Nu.n32()), Cut(0n, bs, start), Gr.U(i)) == Some{Me.Word.of(Word.of(bs, U32.add(start, Gr.U(i))))} : Maybe<&2, Word(Nu.n32())>}, i, h)
    case 1n++p:
      cut.at.if(Nat.is_eq(i, p), p, i, bs, start, fi, N.fits.pred(Nu.n32(), p, fn), {==}, h, g => cut.at(p, i, bs, start, fi, N.fits.pred(Nu.n32(), p, fn), g))

def u.lt(+i: Nat, +n: Nat, +fi: Sc.Yes(N.fits(Nu.n32(), i)), +fn: Sc.Yes(N.fits(Nu.n32(), n)), h: {Nat.is_lt(i, n) == True{} : Bool}) -> {U32.is_lt(Gr.U(i), Gr.U(n)) == True{} : Bool}:
  Equal.trans(Bool, U32.is_lt(Gr.U(i), Gr.U(n)), Nat.is_lt(i, n), True{},
    Equal.trans(Bool, U32.is_lt(Gr.U(i), Gr.U(n)), Cmp.is_lt(Nat.cmp(i, n)), Nat.is_lt(i, n), Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), U32.cmp(Gr.U(i), Gr.U(n)), Nat.cmp(i, n), Q.cmp(Nu.n32(), i, n, fi, fn)), K.lt.cmp(i, n)), h)

# the word i of the buffer that was cut
def cut.read(+i: Nat, +bs: Mm.Buffers, +start: U32, +size: Nat, +fi: Sc.Yes(N.fits(Nu.n32(), i)), +fits: Sc.Yes(N.fits(Nu.n32(), size)), +small: Sc.Yes(U32.is_lt(Gr.U(i), 1073741824)), +h: {Nat.is_lt(i, size) == True{} : Bool}, x: Sigma<&2, &2, U32, x => {Me.Read(bs, 0, U32.add(start, Gr.U(i))) == Some{x} : Maybe<&2, U32>}>) ->
  {Me.Read.of(Cut.buffer(bs, start, size), Gr.U(i)) == Me.Read(bs, 0, U32.add(start, Gr.U(i))) : Maybe<&2, U32>}:
  (+y, +e) = x
  %Equal.sym(Bool, Me.Has(Cut.buffer(bs, start, size), Gr.U(i)), True{}, K.and.i(U32.is_lt(Gr.U(i), 1073741824), U32.is_lt(Gr.U(i), Gr.U(size)), small, u.lt(i, size, fi, fits, h))) :
    {Bool.pick(Maybe<&2, U32>, _, Some{U32{Maybe.default(&2, Word(Nu.n32()), Tr.Tree.get(Word(Nu.n32()), Cut(size, bs, start), Gr.U(i)), Word.zero(Nu.n32()))}}, None{}) == Me.Read(bs, 0, U32.add(start, Gr.U(i))) : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, Word(Nu.n32())>, Tr.Tree.get(Word(Nu.n32()), Cut(size, bs, start), Gr.U(i)), Some{Me.Word.of(Word.of(bs, U32.add(start, Gr.U(i))))}, cut.at(size, i, bs, start, fi, fits, h)) :
    {Some{U32{Maybe.default(&2, Word(Nu.n32()), _, Word.zero(Nu.n32()))}} == Me.Read(bs, 0, U32.add(start, Gr.U(i))) : Maybe<&2, U32>}
  %Equal.sym(Maybe<&2, U32>, Me.Read(bs, 0, U32.add(start, Gr.U(i))), Some{y}, e) : {Some{U32{Me.Word.of(Maybe.default(&2, U32, _, 0))}} == _ : Maybe<&2, U32>}
  Equal.cong(U32, Maybe<&2, U32>, z => Some{z}, U32{Me.Word.of(y)}, y, W.of(y))

def cut.words(n: Nat, +bs: Mm.Buffers, +start: U32, +size: Nat, +fits: Sc.Yes(N.fits(Nu.n32(), size)), +small: Sc.Yes(N.fits(Nu.n30(), size)), +le: {Nat.is_le(n, size) == True{} : Bool}, w: Words.there(n, bs, start)) -> Sc.Words.same(n, Of(bs, start, size), bs, start):
  match n:
    case 0n:
      Unit{}
    case 1n++p:
      (x, rest) = w
      +l = K.le.lt(p, size, le)
      +fp = N.fits.le(Nu.n32(), p, size, K.lt.weak(p, size, l), fits)
      ((%Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(Of(bs, start, size), 0), Some{Cut.buffer(bs, start, size)}, W.with.same(bs, 0, Cut.buffer(bs, start, size))) :
          {Maybe.bind(&2, Mm.Buffer, U32, _, c => Me.Read.of(c, Gr.U(p))) == Me.Read(bs, 0, U32.add(start, Gr.U(p))) : Maybe<&2, U32>};
        cut.read(p, bs, start, size, fp, fits, Fr.lt.pow30(p, N.fits.le(Nu.n30(), p, size, K.lt.weak(p, size, l), small)), l, x)), cut.words(p, bs, start, size, fits, small, K.lt.weak(p, size, l), rest))

# LEMMA: when all the words of a slice are in control, it has a view
def view(+bs: Mm.Buffers, +start: U32, +size: Nat, +fits: Sc.Yes(N.fits(Nu.n32(), size)), +small: Sc.Yes(N.fits(Nu.n30(), size)), w: Words.there(size, bs, start)) -> Sc.View(Of(bs, start, size), bs, start, size):
  +d = Cut.buffer(bs, start, size)
  (cut.words(size, bs, start, size, fits, small, K.le.refl(size), w), (
    (%Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(Of(bs, start, size), 0), Some{d}, W.with.same(bs, 0, d)) : {W.Size.of(_) == Some{Gr.U(size)} : Maybe<&2, U32>}; {==}),
    (W.with.other(bs, 0, d, 1, {==}), (W.with.other(bs, 0, d, 2, {==}), W.with.other(bs, 0, d, 3, {==})))))
