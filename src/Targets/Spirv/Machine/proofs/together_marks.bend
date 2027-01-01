import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bools.bend as Bo
import ../../../../Shared/proofs/u32.bend as U
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/proofs/alone.bend as Al
import ../../Shader/proofs/meaning.bend as Me
import ./together.bend as T
import ./together_writes.bend as Wr

# What a lane sees of the others
# ==============================
#
# A lane that touches only the words ts sees the buffers rs of the dispatch as if it was alone: its own buffers bs have the same
# words there, and no mark of another lane stops it.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# Sizes
# -----

def Sizes.go(t: Tr.Tree<Mm.Buffer>) -> Tr.Tree<U32>:
  match t:
    case Tr.Tree.none{}:
      Tr.Tree.none{}
    case Tr.Tree.leaf{b}:
      Tr.Tree.leaf{Mm.Buffer.size(b)}
    case Tr.Tree.node{a, b}:
      Tr.Tree.node{Sizes.go(a), Sizes.go(b)}

def Sizes(bs: Mm.Buffers) -> Tr.Tree<U32>:
  match bs:
    case Mm.Buffers{t}:
      Sizes.go(t)

def Size(q: Maybe<&2, Mm.Buffer>) -> Maybe<&2, U32>:
  Maybe.map(&2, Mm.Buffer, U32, d => Mm.Buffer.size(d), q)

def size.get(d: Nat, w: Word(d), t: Tr.Tree<Mm.Buffer>) -> {Tr.Tree.get.go(U32, d, w, Sizes.go(t)) == Size(Tr.Tree.get.go(Mm.Buffer, d, w, t)) : Maybe<&2, U32>}:
  match d w t:
    case 0n WNil{} Tr.Tree.none{}:
      {==}
    case 0n WNil{} Tr.Tree.leaf{_}:
      {==}
    case 0n WNil{} Tr.Tree.node{_, _}:
      {==}
    case 1n++p WCon{False{}, +r} Tr.Tree.node{a, _}:
      size.get(p, r, a)
    case 1n++p WCon{True{}, +r} Tr.Tree.node{_, b}:
      size.get(p, r, b)
    case 1n+_ WCon{False{}, _} Tr.Tree.none{}:
      {==}
    case 1n+_ WCon{True{}, _} Tr.Tree.none{}:
      {==}
    case 1n+_ WCon{False{}, _} Tr.Tree.leaf{_}:
      {==}
    case 1n+_ WCon{True{}, _} Tr.Tree.leaf{_}:
      {==}

def size.at(bs: Mm.Buffers, b: U32) -> {Tr.Tree.get(U32, Sizes(bs), b) == Size(Mm.Buffers.at(bs, b)) : Maybe<&2, U32>}:
  match bs b:
    case Mm.Buffers{t} U32{w}:
      size.get(32n, w, t)

# a buffer of the same size in the place of one
def size.set(d: Nat, w: Word(d), t: Tr.Tree<Mm.Buffer>, +c: Mm.Buffer, +o: Mm.Buffer, h: {Tr.Tree.get.go(Mm.Buffer, d, w, t) == Some{o} : Maybe<&2, Mm.Buffer>},
  +e: {Mm.Buffer.size(c) == Mm.Buffer.size(o) : U32}) -> {Sizes.go(Tr.Tree.set.go(Mm.Buffer, d, w, c, t)) == Sizes.go(t) : Tr.Tree<U32>}:
  match d w t:
    case 0n WNil{} Tr.Tree.none{}:
      Tp.none.some({Tr.Tree.leaf{Mm.Buffer.size(c)} == Tr.Tree.none{} : Tr.Tree<U32>}, Mm.Buffer, o, h)
    case 0n WNil{} Tr.Tree.leaf{+x}:
      Equal.cong(U32, Tr.Tree<U32>, z => Tr.Tree.leaf{z}, Mm.Buffer.size(c), Mm.Buffer.size(x),
        (%Equal.sym(Mm.Buffer, x, o, Tp.some.inj(Mm.Buffer, x, o, h)) : {Mm.Buffer.size(c) == Mm.Buffer.size(_) : U32}; e))
    case 0n WNil{} Tr.Tree.node{+x, +y}:
      Tp.none.some({Tr.Tree.leaf{Mm.Buffer.size(c)} == Tr.Tree.node{Sizes.go(x), Sizes.go(y)} : Tr.Tree<U32>}, Mm.Buffer, o, h)
    case 1n++p WCon{False{}, +r} Tr.Tree.node{+x, +y}:
      Al.node.lo(U32, Sizes.go(Tr.Tree.set.go(Mm.Buffer, p, r, c, x)), Sizes.go(x), Sizes.go(y), size.set(p, r, x, c, o, h, e))
    case 1n++p WCon{True{}, +r} Tr.Tree.node{+x, +y}:
      Al.node.hi(U32, Sizes.go(Tr.Tree.set.go(Mm.Buffer, p, r, c, y)), Sizes.go(y), Sizes.go(x), size.set(p, r, y, c, o, h, e))
    case 1n++p WCon{False{}, +r} Tr.Tree.none{}:
      Tp.none.some({Sizes.go(Tr.Tree.set.go(Mm.Buffer, 1n+p, WCon{False{}, r}, c, Tr.Tree.none{})) == Tr.Tree.none{} : Tr.Tree<U32>}, Mm.Buffer, o, h)
    case 1n++p WCon{True{}, +r} Tr.Tree.none{}:
      Tp.none.some({Sizes.go(Tr.Tree.set.go(Mm.Buffer, 1n+p, WCon{True{}, r}, c, Tr.Tree.none{})) == Tr.Tree.none{} : Tr.Tree<U32>}, Mm.Buffer, o, h)
    case 1n++p WCon{False{}, +r} Tr.Tree.leaf{+x}:
      Tp.none.some({Sizes.go(Tr.Tree.set.go(Mm.Buffer, 1n+p, WCon{False{}, r}, c, Tr.Tree.leaf{x})) == Tr.Tree.leaf{Mm.Buffer.size(x)} : Tr.Tree<U32>}, Mm.Buffer, o, h)
    case 1n++p WCon{True{}, +r} Tr.Tree.leaf{+x}:
      Tp.none.some({Sizes.go(Tr.Tree.set.go(Mm.Buffer, 1n+p, WCon{True{}, r}, c, Tr.Tree.leaf{x})) == Tr.Tree.leaf{Mm.Buffer.size(x)} : Tr.Tree<U32>}, Mm.Buffer, o, h)

def size.with(bs: Mm.Buffers, b: U32, +c: Mm.Buffer, +o: Mm.Buffer, h: {Mm.Buffers.at(bs, b) == Some{o} : Maybe<&2, Mm.Buffer>}, +e: {Mm.Buffer.size(c) == Mm.Buffer.size(o) : U32}) ->
  {Sizes(Mm.Buffers.with(bs, b, c)) == Sizes(bs) : Tr.Tree<U32>}:
  match bs b:
    case Mm.Buffers{t} U32{w}:
      size.set(32n, w, t, c, o, h, e)

def size.read(d: Mm.Buffer, +i: U32, +me: Mm.Self) -> {Mm.Buffer.size(Al.Buffer.read_by(d, i, me)) == Mm.Buffer.size(d) : U32}:
  match d:
    case Mm.Buffer{_, _, _}:
      {==}

def size.write(d: Mm.Buffer, +i: U32, +x: Word(32n), +me: Mm.Self) -> {Mm.Buffer.size(Al.Buffer.written_by(d, i, x, me)) == Mm.Buffer.size(d) : U32}:
  match d:
    case Mm.Buffer{_, _, _}:
      {==}

def size.read.at(q: Maybe<&2, Mm.Buffer>, +bs: Mm.Buffers, +b: U32, +i: U32, +me: Mm.Self, e: {Mm.Buffers.at(bs, b) == q : Maybe<&2, Mm.Buffer>}) -> {Sizes(Wr.Read.at(q, bs, b, i, me)) == Sizes(bs) : Tr.Tree<U32>}:
  match q:
    case None{}:
      {==}
    case Some{+d}:
      size.with(bs, b, Al.Buffer.read_by(d, i, me), d, e, size.read(d, i, me))

def size.write.at(q: Maybe<&2, Mm.Buffer>, +bs: Mm.Buffers, +b: U32, +i: U32, +x: Word(32n), +me: Mm.Self, e: {Mm.Buffers.at(bs, b) == q : Maybe<&2, Mm.Buffer>}) ->
  {Sizes(Wr.Write.at(q, bs, b, i, x, me)) == Sizes(bs) : Tr.Tree<U32>}:
  match q:
    case None{}:
      {==}
    case Some{+d}:
      size.with(bs, b, Al.Buffer.written_by(d, i, x, me), d, e, size.write(d, i, x, me))

def size.act(e: Wr.Ev, +me: Mm.Self, +bs: Mm.Buffers) -> {Sizes(Wr.Act(e, me, bs)) == Sizes(bs) : Tr.Tree<U32>}:
  match e:
    case Wr.Ev.none{}:
      {==}
    case Wr.Ev.read{+b, +i}:
      size.read.at(Mm.Buffers.at(bs, b), bs, b, i, me, {==})
    case Wr.Ev.write{+b, +i, +x}:
      size.write.at(Mm.Buffers.at(bs, b), bs, b, i, x, me, {==})

# Words
# -----

def Same(+b: U32, +i: U32, c: U32, j: U32) -> Bool:
  U32.is_eq(b, c) && U32.is_eq(i, j)

# the word i of the buffer b after a step, when old was there
def New(e: Wr.Ev, +b: U32, +i: U32, +old: Maybe<&2, U32>) -> Maybe<&2, U32>:
  match e:
    case Wr.Ev.none{}:
      old
    case Wr.Ev.read{_, _}:
      old
    case Wr.Ev.write{c, j, +x}:
      Bool.pick(Maybe<&2, U32>, Same(b, i, c, j), Maybe.map(&2, U32, U32, _ => U32{x}, old), old)

def Reads(q: Maybe<&2, Mm.Buffer>, +i: U32) -> Maybe<&2, U32>:
  Maybe.bind(&2, Mm.Buffer, U32, q, c => Me.Read.of(c, i))

def reads.read(d: Mm.Buffer, +i: U32, +j: U32, +me: Mm.Self) -> {Me.Read.of(Al.Buffer.read_by(d, j, me), i) == Me.Read.of(d, i) : Maybe<&2, U32>}:
  match d:
    case Mm.Buffer{_, _, _}:
      {==}

def pick.map(h: Bool, -y: U32, -x: U32) -> {Bool.pick(Maybe<&2, U32>, h, Some{x}, None{}) == Maybe.map(&2, U32, U32, _ => x, Bool.pick(Maybe<&2, U32>, h, Some{y}, None{})) : Maybe<&2, U32>}:
  match h:
    case True{}:
      {==}
    case False{}:
      {==}

def reads.write(d: Mm.Buffer, +j: U32, +x: Word(32n), +me: Mm.Self) ->
  {Me.Read.of(Al.Buffer.written_by(d, j, x, me), j) == Maybe.map(&2, U32, U32, _ => U32{x}, Me.Read.of(d, j)) : Maybe<&2, U32>}:
  match d:
    case Mm.Buffer{+n, +ws, +cs}:
      %Equal.sym(Maybe<&2, Word(32n)>, Tr.Tree.get(Word(32n), Tr.Tree.set(Word(32n), ws, j, x), j), Some{x}, Tp.set(Word(32n), j, x, ws)) :
        {Bool.pick(Maybe<&2, U32>, U32.is_lt(j, 1073741824) && U32.is_lt(j, n), Some{U32{Maybe.default(&2, Word(32n), _, Word.zero(32n))}}, None{})
          == Maybe.map(&2, U32, U32, _ => U32{x}, Me.Read.of(Mm.Buffer{n, ws, cs}, j)) : Maybe<&2, U32>}
      pick.map(U32.is_lt(j, 1073741824) && U32.is_lt(j, n), U32{Mm.Buffer.word(Mm.Buffer{n, ws, cs}, j)}, U32{x})

def reads.other(d: Mm.Buffer, +i: U32, +j: U32, +x: Word(32n), +me: Mm.Self, h: {U32.is_eq(i, j) == False{} : Bool}) -> {Me.Read.of(Al.Buffer.written_by(d, j, x, me), i) == Me.Read.of(d, i) : Maybe<&2, U32>}:
  match d:
    case Mm.Buffer{+n, +ws, +cs}:
      Equal.cong(Maybe<&2, Word(32n)>, Maybe<&2, U32>, z => Bool.pick(Maybe<&2, U32>, U32.is_lt(i, 1073741824) && U32.is_lt(i, n), Some{U32{Maybe.default(&2, Word(32n), z, Word.zero(32n))}}, None{}),
        Tr.Tree.get(Word(32n), Tr.Tree.set(Word(32n), ws, j, x), i), Tr.Tree.get(Word(32n), ws, i), Tp.other(Word(32n), i, j, x, ws, h))

# in the buffer that the step touches, and in another one
def new.read(s: Bool, q: Maybe<&2, Mm.Buffer>, +bs: Mm.Buffers, +b: U32, +i: U32, +c: U32, +j: U32, +me: Mm.Self, +h: {U32.is_eq(b, c) == s : Bool},
  +e: {Mm.Buffers.at(bs, c) == q : Maybe<&2, Mm.Buffer>}) -> {Me.Read(Wr.Read.at(q, bs, c, j, me), b, i) == Me.Read(bs, b, i) : Maybe<&2, U32>}:
  match s q:
    case True{} None{}:
      {==}
    case False{} None{}:
      {==}
    case False{} Some{+d}:
      Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, z => Reads(z, i), Mm.Buffers.at(Mm.Buffers.with(bs, c, Al.Buffer.read_by(d, j, me)), b), Mm.Buffers.at(bs, b), Wr.at.other(bs, c, b, Al.Buffer.read_by(d, j, me), h))
    case True{} Some{+d}:
      %Equal.sym(U32, b, c, U.u32.eq(b, c, h)) : {Me.Read(Mm.Buffers.with(bs, c, Al.Buffer.read_by(d, j, me)), _, i) == Me.Read(bs, _, i) : Maybe<&2, U32>}
      K.trans3(Maybe<&2, U32>, Me.Read(Mm.Buffers.with(bs, c, Al.Buffer.read_by(d, j, me)), c, i), Me.Read.of(Al.Buffer.read_by(d, j, me), i), Me.Read.of(d, i), Me.Read(bs, c, i),
        Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, z => Reads(z, i), Mm.Buffers.at(Mm.Buffers.with(bs, c, Al.Buffer.read_by(d, j, me)), c), Some{Al.Buffer.read_by(d, j, me)}, Wr.at.new(bs, c, Al.Buffer.read_by(d, j, me))),
        reads.read(d, i, j, me),
        Equal.sym(Maybe<&2, U32>, Me.Read(bs, c, i), Me.Read.of(d, i), Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, z => Reads(z, i), Mm.Buffers.at(bs, c), Some{d}, e)))

def new.word(s: Bool, +d: Mm.Buffer, +i: U32, +j: U32, +x: Word(32n), +me: Mm.Self, +h: {U32.is_eq(i, j) == s : Bool}) ->
  {Me.Read.of(Al.Buffer.written_by(d, j, x, me), i) == Bool.pick(Maybe<&2, U32>, s, Maybe.map(&2, U32, U32, _ => U32{x}, Me.Read.of(d, i)), Me.Read.of(d, i)) : Maybe<&2, U32>}:
  match s:
    case False{}:
      reads.other(d, i, j, x, me, h)
    case True{}:
      %Equal.sym(U32, i, j, U.u32.eq(i, j, h)) : {Me.Read.of(Al.Buffer.written_by(d, j, x, me), _) == Maybe.map(&2, U32, U32, _ => U32{x}, Me.Read.of(d, _)) : Maybe<&2, U32>}
      reads.write(d, j, x, me)

def pick.none(s: Bool, -x: U32) -> {None{} == Bool.pick(Maybe<&2, U32>, s, Maybe.map(&2, U32, U32, _ => x, None{}), None{}) : Maybe<&2, U32>}:
  match s:
    case True{}:
      {==}
    case False{}:
      {==}

def new.write(s: Bool, q: Maybe<&2, Mm.Buffer>, +bs: Mm.Buffers, +b: U32, +i: U32, +c: U32, +j: U32, +x: Word(32n), +me: Mm.Self, +h: {U32.is_eq(b, c) == s : Bool},
  +e: {Mm.Buffers.at(bs, c) == q : Maybe<&2, Mm.Buffer>}) ->
  {Me.Read(Wr.Write.at(q, bs, c, j, x, me), b, i) == Bool.pick(Maybe<&2, U32>, s && U32.is_eq(i, j), Maybe.map(&2, U32, U32, _ => U32{x}, Me.Read(bs, b, i)), Me.Read(bs, b, i)) : Maybe<&2, U32>}:
  match s q:
    case False{} None{}:
      {==}
    case False{} Some{+d}:
      Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, z => Reads(z, i), Mm.Buffers.at(Mm.Buffers.with(bs, c, Al.Buffer.written_by(d, j, x, me)), b), Mm.Buffers.at(bs, b), Wr.at.other(bs, c, b, Al.Buffer.written_by(d, j, x, me), h))
    case True{} None{}:
      %Equal.sym(U32, b, c, U.u32.eq(b, c, h)) : {Me.Read(bs, _, i) == Bool.pick(Maybe<&2, U32>, U32.is_eq(i, j), Maybe.map(&2, U32, U32, _ => U32{x}, Me.Read(bs, _, i)), Me.Read(bs, _, i)) : Maybe<&2, U32>}
      %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(bs, c), None{}, e) :
        {Reads(_, i) == Bool.pick(Maybe<&2, U32>, U32.is_eq(i, j), Maybe.map(&2, U32, U32, _ => U32{x}, Reads(_, i)), Reads(_, i)) : Maybe<&2, U32>}
      pick.none(U32.is_eq(i, j), U32{x})
    case True{} Some{+d}:
      %Equal.sym(U32, b, c, U.u32.eq(b, c, h)) :
        {Me.Read(Mm.Buffers.with(bs, c, Al.Buffer.written_by(d, j, x, me)), _, i) == Bool.pick(Maybe<&2, U32>, U32.is_eq(i, j), Maybe.map(&2, U32, U32, _ => U32{x}, Me.Read(bs, _, i)), Me.Read(bs, _, i)) : Maybe<&2, U32>}
      %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(bs, c), Some{d}, e) :
        {Me.Read(Mm.Buffers.with(bs, c, Al.Buffer.written_by(d, j, x, me)), c, i) == Bool.pick(Maybe<&2, U32>, U32.is_eq(i, j), Maybe.map(&2, U32, U32, _ => U32{x}, Reads(_, i)), Reads(_, i)) : Maybe<&2, U32>}
      %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(Mm.Buffers.with(bs, c, Al.Buffer.written_by(d, j, x, me)), c), Some{Al.Buffer.written_by(d, j, x, me)}, Wr.at.new(bs, c, Al.Buffer.written_by(d, j, x, me))) :
        {Reads(_, i) == Bool.pick(Maybe<&2, U32>, U32.is_eq(i, j), Maybe.map(&2, U32, U32, _ => U32{x}, Me.Read.of(d, i)), Me.Read.of(d, i)) : Maybe<&2, U32>}
      new.word(U32.is_eq(i, j), d, i, j, x, me, {==})

# LAW: what each word is after a step
def new(e: Wr.Ev, +me: Mm.Self, +bs: Mm.Buffers, +b: U32, +i: U32) -> {Me.Read(Wr.Act(e, me, bs), b, i) == New(e, b, i, Me.Read(bs, b, i)) : Maybe<&2, U32>}:
  match e:
    case Wr.Ev.none{}:
      {==}
    case Wr.Ev.read{+c, +j}:
      new.read(U32.is_eq(b, c), Mm.Buffers.at(bs, c), bs, b, i, c, j, me, {==}, {==})
    case Wr.Ev.write{+c, +j, +x}:
      new.write(U32.is_eq(b, c), Mm.Buffers.at(bs, c), bs, b, i, c, j, x, me, {==}, {==})

# Marks
# -----

# whether no other lane's marks on the word stop the lane a. w: whether a writes the word at some time; else others may read it too
def Cell.fine(+a: U32, w: Bool, c: Mm.Cell) -> Bool:
  match c:
    case Mm.Cell{ws, rs, _, u, _, _}:
      Al.Stamps.own(a, ws) && ((Bool.not(w) || Al.Stamps.own(a, rs)) && Al.Use.strict(u))

def Mark(+a: U32, w: Bool, i: U32, q: Maybe<&2, Mm.Buffer>) -> Data:
  match q:
    case None{}:
      Unit
    case Some{d}:
      Yes(Cell.fine(a, w, Mm.Buffer.cell(d, i)))

def fine.new(+a: U32, w: Bool) -> Yes(Cell.fine(a, w, Mm.Cell.new())):
  match w:
    case True{}:
      {==}
    case False{}:
      {==}

def cell.other(d: Mm.Buffer, +i: U32, +j: U32, +c: Mm.Cell, h: {U32.is_eq(i, j) == False{} : Bool}) -> {Mm.Buffer.cell(Mm.Buffer.with_cell(d, j, c), i) == Mm.Buffer.cell(d, i) : Mm.Cell}:
  match d:
    case Mm.Buffer{+n, +ws, +cs}:
      Equal.cong(Maybe<&2, Mm.Cell>, Mm.Cell, z => Maybe.default(&2, Mm.Cell, z, Mm.Cell.new()), Tr.Tree.get(Mm.Cell, Tr.Tree.set(Mm.Cell, cs, j, c), i), Tr.Tree.get(Mm.Cell, cs, i), Tp.other(Mm.Cell, i, j, c, cs, h))

def cell.same(d: Mm.Buffer, +j: U32, +c: Mm.Cell) -> {Mm.Buffer.cell(Mm.Buffer.with_cell(d, j, c), j) == c : Mm.Cell}:
  match d:
    case Mm.Buffer{+n, +ws, +cs}:
      Equal.cong(Maybe<&2, Mm.Cell>, Mm.Cell, z => Maybe.default(&2, Mm.Cell, z, Mm.Cell.new()), Tr.Tree.get(Mm.Cell, Tr.Tree.set(Mm.Cell, cs, j, c), j), Some{c}, Tp.set(Mm.Cell, j, c, cs))

def cell.word(d: Mm.Buffer, +i: U32, +j: U32, +x: Word(32n)) -> {Mm.Buffer.cell(Mm.Buffer.with_word(d, j, x), i) == Mm.Buffer.cell(d, i) : Mm.Cell}:
  match d:
    case Mm.Buffer{_, _, _}:
      {==}

# whose step it is: of the lane a itself, or of a lane that touches x, which is apart from the word that a touches
def Whose(+a: U32, +me: Mm.Self, +t: T.Touch, x: Maybe<&2, T.Touch>) -> Data:
  Either<&2, &2, {Mm.Self.lane(me) == a : U32}, Wr.Are.apart(Some{t}, x)>

# the same word is apart from itself only when nobody writes it
def apart.same(+b: U32, +i: U32, -f: Bool, h: Yes(Bool.not(U32.is_eq(b, b)) || Bool.not(U32.is_eq(i, i)) || f)) -> Yes(f):
  %Al.u32.same(b) : Yes(Bool.not(_) || Bool.not(True{}) || f)
  %Al.u32.same(i) : Yes(Bool.not(U32.is_eq(b, b)) || Bool.not(_) || f)
  h

# a read of the word itself
def fine.read(c: Mm.Cell, w: Bool, +a: U32, me: Mm.Self, +b: U32, +i: U32, +h: Yes(Cell.fine(a, w, c)), g: Whose(a, me, T.Touch{w, b, i}, Some{T.Touch{False{}, b, i}})) ->
  Yes(Cell.fine(a, w, Al.Cell.read_by(c, me))):
  match c w me g:
    case Mm.Cell{+ws, +rs, +y, +u, +l1, +l2} False{} Mm.Self{_, _, _} _:
      h
    case Mm.Cell{+ws, +rs, +y, +u, +l1, +l2} True{} Mm.Self{+l, +n, +k} Inl{+e}:
      +o = Al.Stamps.own(a, ws)
      +r = Al.Stamps.own(a, rs)
      +s = Al.Use.strict(u)
      +q = K.and.r(o, r && s, h)
      +t = Mm.Self.stamp(rs, Mm.Self{l, n, k}, True{})
      K.and.i(o, Al.Stamps.own(a, Mm.Cell.reads.with(rs, t)) && s, K.and.l(o, r && s, h),
        K.and.i(Al.Stamps.own(a, Mm.Cell.reads.with(rs, t)), s, Al.reads.own(rs, a, t, K.and.l(r, s, q), (%e : Yes(U32.is_eq(_, Al.Stamp.lane(t))); Al.stamp.own(rs, l, n, k))), K.and.r(r, s, q)))
    case Mm.Cell{+ws, +rs, +y, +u, +l1, +l2} True{} Mm.Self{+l, +n, +k} Inr{e}:
      K.ff(Yes(Cell.fine(a, True{}, Al.Cell.read_by(Mm.Cell{ws, rs, y, u, l1, l2}, Mm.Self{l, n, k}))), apart.same(b, i, False{}, e))

def fine.write.own(c: Mm.Cell, w: Bool, +a: U32, me: Mm.Self, +h: Yes(Cell.fine(a, w, c)), +e: {Mm.Self.lane(me) == a : U32}) -> Yes(Cell.fine(a, w, Al.Cell.written_by(c, me))):
  match c w me:
    case Mm.Cell{+ws, +rs, +y, +u, +l1, +l2} False{} Mm.Self{+l, +n, +k}:
      +t = Mm.Self.stamp(List.append(&2, Mm.Stamp, ws, rs), Mm.Self{l, n, k}, True{})
      K.and.i(U32.is_eq(a, Al.Stamp.lane(t)) && True{}, Al.Use.strict(u),
        K.and.i(U32.is_eq(a, Al.Stamp.lane(t)), True{}, (%e : Yes(U32.is_eq(_, Al.Stamp.lane(t))); Al.stamp.own(List.append(&2, Mm.Stamp, ws, rs), l, n, k)), {==}),
        K.and.r(Al.Stamps.own(a, ws), Al.Use.strict(u), h))
    case Mm.Cell{+ws, +rs, +y, +u, +l1, +l2} True{} Mm.Self{+l, +n, +k}:
      +t = Mm.Self.stamp(List.append(&2, Mm.Stamp, ws, rs), Mm.Self{l, n, k}, True{})
      K.and.i(U32.is_eq(a, Al.Stamp.lane(t)) && True{}, Al.Use.strict(u),
        K.and.i(U32.is_eq(a, Al.Stamp.lane(t)), True{}, (%e : Yes(U32.is_eq(_, Al.Stamp.lane(t))); Al.stamp.own(List.append(&2, Mm.Stamp, ws, rs), l, n, k)), {==}),
        K.and.r(Al.Stamps.own(a, rs), Al.Use.strict(u), K.and.r(Al.Stamps.own(a, ws), Al.Stamps.own(a, rs) && Al.Use.strict(u), h)))

def fine.write(+c: Mm.Cell, w: Bool, +a: U32, +me: Mm.Self, +b: U32, +i: U32, +h: Yes(Cell.fine(a, w, c)), g: Whose(a, me, T.Touch{w, b, i}, Some{T.Touch{True{}, b, i}})) ->
  Yes(Cell.fine(a, w, Al.Cell.written_by(c, me))):
  match w g:
    case +w Inl{+e}:
      fine.write.own(c, w, a, me, h, e)
    case True{} Inr{e}:
      K.ff(Yes(Cell.fine(a, True{}, Al.Cell.written_by(c, me))), apart.same(b, i, False{}, e))
    case False{} Inr{e}:
      K.ff(Yes(Cell.fine(a, False{}, Al.Cell.written_by(c, me))), apart.same(b, i, False{}, e))

# the marks of a word in the buffer that a step touches
def mark.read.word(s: Bool, +d: Mm.Buffer, +w: Bool, +a: U32, +me: Mm.Self, +b: U32, +i: U32, +j: U32, +e: {U32.is_eq(i, j) == s : Bool}, +h: Yes(Cell.fine(a, w, Mm.Buffer.cell(d, i))),
  +g: Whose(a, me, T.Touch{w, b, i}, Some{T.Touch{False{}, b, j}})) -> Yes(Cell.fine(a, w, Mm.Buffer.cell(Al.Buffer.read_by(d, j, me), i))):
  match s:
    case False{}:
      %Equal.sym(Mm.Cell, Mm.Buffer.cell(Al.Buffer.read_by(d, j, me), i), Mm.Buffer.cell(d, i), cell.other(d, i, j, Al.Cell.read_by(Mm.Buffer.cell(d, j), me), e)) : Yes(Cell.fine(a, w, _))
      h
    case True{}:
      +q = U.u32.eq(i, j, e)
      %q : Yes(Cell.fine(a, w, Mm.Buffer.cell(Al.Buffer.read_by(d, _, me), i)))
      %Equal.sym(Mm.Cell, Mm.Buffer.cell(Al.Buffer.read_by(d, i, me), i), Al.Cell.read_by(Mm.Buffer.cell(d, i), me), cell.same(d, i, Al.Cell.read_by(Mm.Buffer.cell(d, i), me))) : Yes(Cell.fine(a, w, _))
      fine.read(Mm.Buffer.cell(d, i), w, a, me, b, i, h, (%Equal.sym(U32, i, j, q) : Whose(a, me, T.Touch{w, b, i}, Some{T.Touch{False{}, b, _}}); g))

def mark.write.word(s: Bool, +d: Mm.Buffer, +w: Bool, +a: U32, +me: Mm.Self, +b: U32, +i: U32, +j: U32, +x: Word(32n), +e: {U32.is_eq(i, j) == s : Bool}, +h: Yes(Cell.fine(a, w, Mm.Buffer.cell(d, i))),
  +g: Whose(a, me, T.Touch{w, b, i}, Some{T.Touch{True{}, b, j}})) -> Yes(Cell.fine(a, w, Mm.Buffer.cell(Al.Buffer.written_by(d, j, x, me), i))):
  match s:
    case False{}:
      %Equal.sym(Mm.Cell, Mm.Buffer.cell(Al.Buffer.written_by(d, j, x, me), i), Mm.Buffer.cell(Mm.Buffer.with_cell(d, j, Al.Cell.written_by(Mm.Buffer.cell(d, j), me)), i),
        cell.word(Mm.Buffer.with_cell(d, j, Al.Cell.written_by(Mm.Buffer.cell(d, j), me)), i, j, x)) : Yes(Cell.fine(a, w, _))
      %Equal.sym(Mm.Cell, Mm.Buffer.cell(Mm.Buffer.with_cell(d, j, Al.Cell.written_by(Mm.Buffer.cell(d, j), me)), i), Mm.Buffer.cell(d, i), cell.other(d, i, j, Al.Cell.written_by(Mm.Buffer.cell(d, j), me), e)) :
        Yes(Cell.fine(a, w, _))
      h
    case True{}:
      %Equal.sym(Mm.Cell, Mm.Buffer.cell(Al.Buffer.written_by(d, j, x, me), i), Mm.Buffer.cell(Mm.Buffer.with_cell(d, j, Al.Cell.written_by(Mm.Buffer.cell(d, j), me)), i),
        cell.word(Mm.Buffer.with_cell(d, j, Al.Cell.written_by(Mm.Buffer.cell(d, j), me)), i, j, x)) : Yes(Cell.fine(a, w, _))
      +q = U.u32.eq(i, j, e)
      %q : Yes(Cell.fine(a, w, Mm.Buffer.cell(Mm.Buffer.with_cell(d, _, Al.Cell.written_by(Mm.Buffer.cell(d, _), me)), i)))
      %Equal.sym(Mm.Cell, Mm.Buffer.cell(Mm.Buffer.with_cell(d, i, Al.Cell.written_by(Mm.Buffer.cell(d, i), me)), i), Al.Cell.written_by(Mm.Buffer.cell(d, i), me),
        cell.same(d, i, Al.Cell.written_by(Mm.Buffer.cell(d, i), me))) : Yes(Cell.fine(a, w, _))
      fine.write(Mm.Buffer.cell(d, i), w, a, me, b, i, h, (%Equal.sym(U32, i, j, q) : Whose(a, me, T.Touch{w, b, i}, Some{T.Touch{True{}, b, _}}); g))

def mark.read(s: Bool, q: Maybe<&2, Mm.Buffer>, +bs: Mm.Buffers, +w: Bool, +a: U32, +me: Mm.Self, +b: U32, +i: U32, +c: U32, +j: U32, +e: {U32.is_eq(b, c) == s : Bool},
  +o: {Mm.Buffers.at(bs, c) == q : Maybe<&2, Mm.Buffer>}, +h: Mark(a, w, i, Mm.Buffers.at(bs, b)), +g: Whose(a, me, T.Touch{w, b, i}, Some{T.Touch{False{}, c, j}})) ->
  Mark(a, w, i, Mm.Buffers.at(Wr.Read.at(q, bs, c, j, me), b)):
  match s q:
    case True{} None{}:
      h
    case False{} None{}:
      h
    case False{} Some{+d}:
      %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(Mm.Buffers.with(bs, c, Al.Buffer.read_by(d, j, me)), b), Mm.Buffers.at(bs, b), Wr.at.other(bs, c, b, Al.Buffer.read_by(d, j, me), e)) : Mark(a, w, i, _)
      h
    case True{} Some{+d}:
      +z = U.u32.eq(b, c, e)
      +o2 : {Mm.Buffers.at(bs, b) == Some{d} : Maybe<&2, Mm.Buffer>} = (%Equal.sym(U32, b, c, z) : {Mm.Buffers.at(bs, _) == Some{d} : Maybe<&2, Mm.Buffer>}; o)
      %z : Mark(a, w, i, Mm.Buffers.at(Mm.Buffers.with(bs, _, Al.Buffer.read_by(d, j, me)), b))
      %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(Mm.Buffers.with(bs, b, Al.Buffer.read_by(d, j, me)), b), Some{Al.Buffer.read_by(d, j, me)}, Wr.at.new(bs, b, Al.Buffer.read_by(d, j, me))) : Mark(a, w, i, _)
      mark.read.word(U32.is_eq(i, j), d, w, a, me, b, i, j, {==},
        (%o2 : Mark(a, w, i, _); h),
        (%Equal.sym(U32, b, c, z) : Whose(a, me, T.Touch{w, b, i}, Some{T.Touch{False{}, _, j}}); g))

def mark.write(s: Bool, q: Maybe<&2, Mm.Buffer>, +bs: Mm.Buffers, +w: Bool, +a: U32, +me: Mm.Self, +b: U32, +i: U32, +c: U32, +j: U32, +x: Word(32n), +e: {U32.is_eq(b, c) == s : Bool},
  +o: {Mm.Buffers.at(bs, c) == q : Maybe<&2, Mm.Buffer>}, +h: Mark(a, w, i, Mm.Buffers.at(bs, b)), +g: Whose(a, me, T.Touch{w, b, i}, Some{T.Touch{True{}, c, j}})) ->
  Mark(a, w, i, Mm.Buffers.at(Wr.Write.at(q, bs, c, j, x, me), b)):
  match s q:
    case True{} None{}:
      h
    case False{} None{}:
      h
    case False{} Some{+d}:
      %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(Mm.Buffers.with(bs, c, Al.Buffer.written_by(d, j, x, me)), b), Mm.Buffers.at(bs, b), Wr.at.other(bs, c, b, Al.Buffer.written_by(d, j, x, me), e)) : Mark(a, w, i, _)
      h
    case True{} Some{+d}:
      +z = U.u32.eq(b, c, e)
      +o2 : {Mm.Buffers.at(bs, b) == Some{d} : Maybe<&2, Mm.Buffer>} = (%Equal.sym(U32, b, c, z) : {Mm.Buffers.at(bs, _) == Some{d} : Maybe<&2, Mm.Buffer>}; o)
      %z : Mark(a, w, i, Mm.Buffers.at(Mm.Buffers.with(bs, _, Al.Buffer.written_by(d, j, x, me)), b))
      %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(Mm.Buffers.with(bs, b, Al.Buffer.written_by(d, j, x, me)), b), Some{Al.Buffer.written_by(d, j, x, me)}, Wr.at.new(bs, b, Al.Buffer.written_by(d, j, x, me))) :
        Mark(a, w, i, _)
      mark.write.word(U32.is_eq(i, j), d, w, a, me, b, i, j, x, {==},
        (%o2 : Mark(a, w, i, _); h),
        (%Equal.sym(U32, b, c, z) : Whose(a, me, T.Touch{w, b, i}, Some{T.Touch{True{}, _, j}}); g))

def mark.act(e: Wr.Ev, +bs: Mm.Buffers, +w: Bool, +a: U32, +me: Mm.Self, +b: U32, +i: U32, +h: Mark(a, w, i, Mm.Buffers.at(bs, b)), +g: Whose(a, me, T.Touch{w, b, i}, Wr.Ev.touch(e))) ->
  Mark(a, w, i, Mm.Buffers.at(Wr.Act(e, me, bs), b)):
  match e:
    case Wr.Ev.none{}:
      h
    case Wr.Ev.read{+c, +j}:
      mark.read(U32.is_eq(b, c), Mm.Buffers.at(bs, c), bs, w, a, me, b, i, c, j, {==}, {==}, h, g)
    case Wr.Ev.write{+c, +j, +x}:
      mark.write(U32.is_eq(b, c), Mm.Buffers.at(bs, c), bs, w, a, me, b, i, c, j, x, {==}, {==}, h, g)

# The view
# --------

def One(t: T.Touch, +a: U32, +bs: Mm.Buffers, +rs: Mm.Buffers) -> Data:
  match t:
    case T.Touch{w, +b, +i}:
      K.P2({Me.Read(bs, b, i) == Me.Read(rs, b, i) : Maybe<&2, U32>}, Mark(a, w, i, Mm.Buffers.at(rs, b)))

def All(ts: T.Touches(), +a: U32, +bs: Mm.Buffers, +rs: Mm.Buffers) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{t, rest}:
      K.P2(One(t, a, bs, rs), All(rest, a, bs, rs))

# the lane a, that touches only ts, sees rs as bs
def View(ts: T.Touches(), +a: U32, +bs: Mm.Buffers, +rs: Mm.Buffers) -> Data:
  K.P2({Sizes(bs) == Sizes(rs) : Tr.Tree<U32>}, All(ts, a, bs, rs))

# the lane itself takes a step
def one.own(t: T.Touch, +a: U32, +me: Mm.Self, +e: Wr.Ev, +bs: Mm.Buffers, +rs: Mm.Buffers, h: One(t, a, bs, rs), +o: {Mm.Self.lane(me) == a : U32}) -> One(t, a, Wr.Act(e, me, bs), Wr.Act(e, me, rs)):
  match t h:
    case T.Touch{+w, +b, +i} Tuple{x, y}:
      (K.trans3(Maybe<&2, U32>, Me.Read(Wr.Act(e, me, bs), b, i), New(e, b, i, Me.Read(bs, b, i)), New(e, b, i, Me.Read(rs, b, i)), Me.Read(Wr.Act(e, me, rs), b, i), new(e, me, bs, b, i),
          Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, z => New(e, b, i, z), Me.Read(bs, b, i), Me.Read(rs, b, i), x),
          Equal.sym(Maybe<&2, U32>, Me.Read(Wr.Act(e, me, rs), b, i), New(e, b, i, Me.Read(rs, b, i)), new(e, me, rs, b, i))),
        mark.act(e, rs, w, a, me, b, i, y, Inl{o}))

def all.own(ts: T.Touches(), +a: U32, +me: Mm.Self, +e: Wr.Ev, +bs: Mm.Buffers, +rs: Mm.Buffers, h: All(ts, a, bs, rs), +o: {Mm.Self.lane(me) == a : U32}) -> All(ts, a, Wr.Act(e, me, bs), Wr.Act(e, me, rs)):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{+t, rest} Tuple{x, y}:
      (one.own(t, a, me, e, bs, rs, x, o), all.own(rest, a, me, e, bs, rs, y, o))

# LAW: after a step of the lane, it still sees what it sees alone
def view.own(ts: T.Touches(), +a: U32, +me: Mm.Self, +e: Wr.Ev, +bs: Mm.Buffers, +rs: Mm.Buffers, h: View(ts, a, bs, rs), +o: {Mm.Self.lane(me) == a : U32}) -> View(ts, a, Wr.Act(e, me, bs), Wr.Act(e, me, rs)):
  match h:
    case (s, x):
      (K.trans3(Tr.Tree<U32>, Sizes(Wr.Act(e, me, bs)), Sizes(bs), Sizes(rs), Sizes(Wr.Act(e, me, rs)), size.act(e, me, bs), s, Equal.sym(Tr.Tree<U32>, Sizes(Wr.Act(e, me, rs)), Sizes(rs), size.act(e, me, rs))),
        all.own(ts, a, me, e, bs, rs, x, o))

# another lane takes one
def same.no(p: Bool, q: Bool, w: Bool, h: Yes(Bool.not(p) || Bool.not(q) || (Bool.not(w) && False{}))) -> {p && q == False{} : Bool}:
  match p q w:
    case False{} _ _:
      {==}
    case True{} False{} _:
      {==}
    case True{} True{} True{}:
      K.ff({True{} == False{} : Bool}, h)
    case True{} True{} False{}:
      K.ff({True{} == False{} : Bool}, h)

def new.same(e: Wr.Ev, +w: Bool, +b: U32, +i: U32, +old: Maybe<&2, U32>, h: Wr.Are.apart(Some{T.Touch{w, b, i}}, Wr.Ev.touch(e))) -> {New(e, b, i, old) == old : Maybe<&2, U32>}:
  match e:
    case Wr.Ev.none{}:
      {==}
    case Wr.Ev.read{_, _}:
      {==}
    case Wr.Ev.write{+c, +j, +x}:
      Equal.cong(Bool, Maybe<&2, U32>, z => Bool.pick(Maybe<&2, U32>, z, Maybe.map(&2, U32, U32, _ => U32{x}, old), old), Same(b, i, c, j), False{}, same.no(U32.is_eq(b, c), U32.is_eq(i, j), w, h))

def Aparts(ts: T.Touches(), +e: Wr.Ev) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{t, rest}:
      K.P2(Wr.Are.apart(Some{t}, Wr.Ev.touch(e)), Aparts(rest, e))

def one.other(t: T.Touch, +a: U32, +me: Mm.Self, +e: Wr.Ev, +bs: Mm.Buffers, +rs: Mm.Buffers, h: One(t, a, bs, rs), +g: Wr.Are.apart(Some{t}, Wr.Ev.touch(e))) -> One(t, a, bs, Wr.Act(e, me, rs)):
  match t h:
    case T.Touch{+w, +b, +i} Tuple{x, y}:
      (K.trans3(Maybe<&2, U32>, Me.Read(bs, b, i), Me.Read(rs, b, i), New(e, b, i, Me.Read(rs, b, i)), Me.Read(Wr.Act(e, me, rs), b, i), x,
          Equal.sym(Maybe<&2, U32>, New(e, b, i, Me.Read(rs, b, i)), Me.Read(rs, b, i), new.same(e, w, b, i, Me.Read(rs, b, i), g)),
          Equal.sym(Maybe<&2, U32>, Me.Read(Wr.Act(e, me, rs), b, i), New(e, b, i, Me.Read(rs, b, i)), new(e, me, rs, b, i))),
        mark.act(e, rs, w, a, me, b, i, y, Inr{g}))

def all.other(ts: T.Touches(), +a: U32, +me: Mm.Self, +e: Wr.Ev, +bs: Mm.Buffers, +rs: Mm.Buffers, h: All(ts, a, bs, rs), g: Aparts(ts, e)) -> All(ts, a, bs, Wr.Act(e, me, rs)):
  match ts h g:
    case Nil{} _ _:
      Unit{}
    case Con{+t, rest} Tuple{x, y} Tuple{p, q}:
      (one.other(t, a, me, e, bs, rs, x, p), all.other(rest, a, me, e, bs, rs, y, q))

# LAW: a step of another lane, that is apart from all that the lane a touches, changes nothing for a
def view.other(ts: T.Touches(), +a: U32, +me: Mm.Self, +e: Wr.Ev, +bs: Mm.Buffers, +rs: Mm.Buffers, h: View(ts, a, bs, rs), g: Aparts(ts, e)) -> View(ts, a, bs, Wr.Act(e, me, rs)):
  match h:
    case (s, x):
      (Equal.trans(Tr.Tree<U32>, Sizes(bs), Sizes(rs), Sizes(Wr.Act(e, me, rs)), s, Equal.sym(Tr.Tree<U32>, Sizes(Wr.Act(e, me, rs)), Sizes(rs), size.act(e, me, rs))),
        all.other(ts, a, me, e, bs, rs, x, g))
