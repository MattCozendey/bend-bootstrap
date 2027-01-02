import Base
import ../shared/tree.bend as Tr
import ../shared/proofs/tree.bend as T
import ../memory.bend as Mm
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Shared/proofs/word.bend as W

# A lane that is alone with the buffers
# =====================================
#
# When all touches of a word are of one lane, and none is an atomic that orders nothing, each access
# of that lane that is not private goes on. What it finds and leaves is what a memory with no marks
# (Buffers.settle) finds and leaves.


# Bools
# -----

# Marks
# -----

def sees.Self(l: U32, n: Nat, k: Mm.Clock, ts: List<&2, Mm.Stamp>) -> Bool:
  Mm.Self.sees(Mm.Self{l, n, k}, True{}, ts)

def Stamp.lane(t: Mm.Stamp) -> U32:
  match t:
    case Mm.Stamp{l, _, _}:
      l

# whether the lane l made them all
def Stamps.own(+l: U32, ts: List<&2, Mm.Stamp>) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case Con{t, rest}:
      U32.is_eq(l, Stamp.lane(t)) && Stamps.own(l, rest)

def Use.strict(u: Mm.Use) -> Bool:
  match u:
    case Mm.Use.relaxed{}:
      False{}
    case _:
      True{}

def Cell.own(+l: U32, c: Mm.Cell) -> Bool:
  match c:
    case Mm.Cell{w, rs, _, u, _, _}:
      Stamps.own(l, w) && Stamps.own(l, rs) && Use.strict(u)

def sees(+l: U32, +n: Nat, +k: Mm.Clock, ts: List<&2, Mm.Stamp>, h: K.Yes(Stamps.own(l, ts))) -> K.Yes(sees.Self(l, n, k, ts)):
  match ts:
    case Nil{}:
      {==}
    case Con{Mm.Stamp{+m, +q, +both}, +rest}:
      -t1 = Nat.is_lt(q, Mm.Clock.at(k, m))
      +g = h
      K.and.i(Bool.or(U32.is_eq(l, m), True{} && both && t1), sees.Self(l, n, k, rest), By.bool(U32.is_eq(l, m), a => @h2: K.Yes(a) -> K.Yes(Bool.or(a, True{} && both && t1)), h2 => {==}, h2 => K.ft(K.Yes(True{} && both && t1), Equal.sym(Bool, False{}, True{}, h2)))(K.and.l(U32.is_eq(l, m), Stamps.own(l, rest), g)), sees(l, n, k, rest, K.and.r(U32.is_eq(l, m), Stamps.own(l, rest), g)))

def stamp.lane(ts: List<&2, Mm.Stamp>, +l: U32, +n: Nat, +k: Mm.Clock, b: Bool) -> {Stamp.lane(Mm.Self.stamp(ts, Mm.Self{l, n, k}, b)) == l : U32}:
  match ts:
    case Nil{}:
      {==}
    case Con{head, tail}:
      match head:
        case Mm.Stamp{lane, _, shared}:
          stamp.lane(tail, l, n, k, Bool.and(b, Bool.or(shared, Bool.not(Cmp.is_eq(U32.cmp(l, lane))))))

def reads.own(ts: List<&2, Mm.Stamp>, +l: U32, +t: Mm.Stamp, h: K.Yes(Stamps.own(l, ts)), +g: K.Yes(U32.is_eq(l, Stamp.lane(t)))) ->
  K.Yes(Stamps.own(l, Mm.Cell.reads.with(ts, t))):
  match ts t:
    case Nil{} t:
      K.and.i(U32.is_eq(l, Stamp.lane(t)), True{}, g, {==})
    case Con{Mm.Stamp{+m, +q, +both}, +rest} Mm.Stamp{+m2, +q2, +b2}:
      +e = h
      +hr = K.and.r(U32.is_eq(l, m), Stamps.own(l, rest), e)
      By.bool(U32.is_eq(m, m2), b => K.Yes(Stamps.own(l, Bool.pick(List<&2, Mm.Stamp>, b, Con{t, rest}, Con{Mm.Stamp{m, q, both}, Mm.Cell.reads.with(rest, t)}))), K.and.i(U32.is_eq(l, m2), Stamps.own(l, rest), g, hr), K.and.i(U32.is_eq(l, m), Stamps.own(l, Mm.Cell.reads.with(rest, t)), K.and.l(U32.is_eq(l, m), Stamps.own(l, rest), e), reads.own(rest, l, t, hr, g)))

def stamp.own(+ts: List<&2, Mm.Stamp>, +l: U32, +n: Nat, +k: Mm.Clock) -> K.Yes(U32.is_eq(l, Stamp.lane(Mm.Self.stamp(ts, Mm.Self{l, n, k}, True{})))):
  %Equal.sym(U32, Stamp.lane(Mm.Self.stamp(ts, Mm.Self{l, n, k}, True{})), l, stamp.lane(ts, l, n, k, True{})) : K.Yes(U32.is_eq(l, _))
  Q.eq.same(l)

# A word
# ------

# the marks after a read, and after a write, that go on
def Cell.read_by(c: Mm.Cell, +s: Mm.Self) -> Mm.Cell:
  match c:
    case Mm.Cell{w, +rs, y, u, ws, ts}:
      Mm.Cell{w, Mm.Cell.reads.with(rs, Mm.Self.stamp(rs, s, True{})), y, u, ws, Mm.Lanes.with(ts, s)}

def Cell.written_by(c: Mm.Cell, +s: Mm.Self) -> Mm.Cell:
  match c:
    case Mm.Cell{w, rs, y, u, ws, ts}:
      Mm.Cell{[Mm.Self.stamp(List.append(&2, Mm.Stamp, w, rs), s, True{})], Nil{}, y, u, Mm.Lanes.with(ws, s), Mm.Lanes.with(ts, s)}

def cell.read(c: Mm.Cell, +l: U32, +n: Nat, +k: Mm.Clock, h: K.Yes(Cell.own(l, c))) ->
  {Mm.Cell.read(c, Mm.Self{l, n, k}, True{}) == Some{Cell.read_by(c, Mm.Self{l, n, k})} : Maybe<&2, Mm.Cell>}:
  match c:
    case Mm.Cell{+w, +rs, +y, u, +ws, +ts}:
      match u:
        case Mm.Use.none{}:
          Bo.pick.t(Maybe<&2, Mm.Cell>, sees.Self(l, n, k, w) && (True{} || Mm.Lanes.only(ws, Mm.Self{l, n, k})), Some{Cell.read_by(c, Mm.Self{l, n, k})}, None{}, K.and.i(sees.Self(l, n, k, w), True{}, sees(l, n, k, w, K.and.l(Stamps.own(l, w), Stamps.own(l, rs), K.and.l(Stamps.own(l, w) && Stamps.own(l, rs), True{}, h))), {==}))
        case Mm.Use.strict{}:
          Bo.pick.t(Maybe<&2, Mm.Cell>, sees.Self(l, n, k, w) && (True{} || Mm.Lanes.only(ws, Mm.Self{l, n, k})), Some{Cell.read_by(c, Mm.Self{l, n, k})}, None{}, K.and.i(sees.Self(l, n, k, w), True{}, sees(l, n, k, w, K.and.l(Stamps.own(l, w), Stamps.own(l, rs), K.and.l(Stamps.own(l, w) && Stamps.own(l, rs), True{}, h))), {==}))
        case Mm.Use.relaxed{}:
          K.ft({None{} == Some{Cell.read_by(c, Mm.Self{l, n, k})} : Maybe<&2, Mm.Cell>}, Equal.sym(Bool, False{}, True{}, K.and.r(Stamps.own(l, w) && Stamps.own(l, rs), False{}, h)))

def cell.write(c: Mm.Cell, +l: U32, +n: Nat, +k: Mm.Clock, +h: K.Yes(Cell.own(l, c))) ->
  {Mm.Cell.write(c, Mm.Self{l, n, k}, True{}) == Some{Cell.written_by(c, Mm.Self{l, n, k})} : Maybe<&2, Mm.Cell>}:
  match c:
    case Mm.Cell{+w, +rs, +y, u, +ws, +ts}:
      match u:
        case Mm.Use.none{}:
          +g = K.and.l(Stamps.own(l, w) && Stamps.own(l, rs), True{}, h)
          Bo.pick.t(Maybe<&2, Mm.Cell>, sees.Self(l, n, k, w) && sees.Self(l, n, k, rs) && True{}, Some{Cell.written_by(c, Mm.Self{l, n, k})}, None{}, K.and.i(sees.Self(l, n, k, w) && sees.Self(l, n, k, rs), True{}, K.and.i(sees.Self(l, n, k, w), sees.Self(l, n, k, rs), sees(l, n, k, w, K.and.l(Stamps.own(l, w), Stamps.own(l, rs), g)), sees(l, n, k, rs, K.and.r(Stamps.own(l, w), Stamps.own(l, rs), g))), {==}))
        case Mm.Use.strict{}:
          +g = K.and.l(Stamps.own(l, w) && Stamps.own(l, rs), True{}, h)
          Bo.pick.t(Maybe<&2, Mm.Cell>, sees.Self(l, n, k, w) && sees.Self(l, n, k, rs) && True{}, Some{Cell.written_by(c, Mm.Self{l, n, k})}, None{}, K.and.i(sees.Self(l, n, k, w) && sees.Self(l, n, k, rs), True{}, K.and.i(sees.Self(l, n, k, w), sees.Self(l, n, k, rs), sees(l, n, k, w, K.and.l(Stamps.own(l, w), Stamps.own(l, rs), g)), sees(l, n, k, rs, K.and.r(Stamps.own(l, w), Stamps.own(l, rs), g))), {==}))
        case Mm.Use.relaxed{}:
          K.ft({None{} == Some{Cell.written_by(c, Mm.Self{l, n, k})} : Maybe<&2, Mm.Cell>}, Equal.sym(Bool, False{}, True{}, K.and.r(Stamps.own(l, w) && Stamps.own(l, rs), False{}, h)))

# A buffer
# --------

# whether all marks of the buffer are of the lane l
def Cells.own(+l: U32, t: Tr.Tree<Mm.Cell>) -> Bool:
  match t:
    case Tr.Tree.none{}:
      True{}
    case Tr.Tree.leaf{c}:
      Cell.own(l, c)
    case Tr.Tree.node{a, b}:
      Cells.own(l, a) && Cells.own(l, b)

def Buffer.own(l: U32, b: Mm.Buffer) -> Bool:
  match b:
    case Mm.Buffer{_, _, cs}:
      Cells.own(l, cs)

def Cell.or_new(m: Maybe<&2, Mm.Cell>) -> Mm.Cell:
  Maybe.default(&2, Mm.Cell, m, Mm.Cell.new())

def cells.get(d: Nat, w: Word(d), t: Tr.Tree<Mm.Cell>, +l: U32, +h: K.Yes(Cells.own(l, t))) -> K.Yes(Cell.own(l, Cell.or_new(Tr.Tree.get.go(Mm.Cell, d, w, t)))):
  match d w t:
    case 0n WNil{} Tr.Tree.none{}:
      {==}
    case 0n WNil{} Tr.Tree.leaf{_}:
      h
    case 0n WNil{} Tr.Tree.node{_, _}:
      {==}
    case 1n++p WCon{False{}, +r} Tr.Tree.node{+a, +b}:
      cells.get(p, r, a, l, K.and.l(Cells.own(l, a), Cells.own(l, b), h))
    case 1n++p WCon{True{}, +r} Tr.Tree.node{+a, +b}:
      cells.get(p, r, b, l, K.and.r(Cells.own(l, a), Cells.own(l, b), h))
    case 1n++p WCon{False{}, _} Tr.Tree.none{}:
      {==}
    case 1n++p WCon{True{}, _} Tr.Tree.none{}:
      {==}
    case 1n++p WCon{False{}, _} Tr.Tree.leaf{_}:
      {==}
    case 1n++p WCon{True{}, _} Tr.Tree.leaf{_}:
      {==}

def cells.set(d: Nat, w: Word(d), t: Tr.Tree<Mm.Cell>, +l: U32, +c: Mm.Cell, +h: K.Yes(Cells.own(l, t)), +g: K.Yes(Cell.own(l, c))) ->
  K.Yes(Cells.own(l, Tr.Tree.set.go(Mm.Cell, d, w, c, t))):
  match d w t:
    case 0n WNil{} t:
      g
    case 1n++p WCon{False{}, +r} Tr.Tree.node{+a, +b}:
      K.and.i(Cells.own(l, Tr.Tree.set.go(Mm.Cell, p, r, c, a)), Cells.own(l, b), cells.set(p, r, a, l, c, K.and.l(Cells.own(l, a), Cells.own(l, b), h), g), K.and.r(Cells.own(l, a), Cells.own(l, b), h))
    case 1n++p WCon{True{}, +r} Tr.Tree.node{+a, +b}:
      K.and.i(Cells.own(l, a), Cells.own(l, Tr.Tree.set.go(Mm.Cell, p, r, c, b)), K.and.l(Cells.own(l, a), Cells.own(l, b), h), cells.set(p, r, b, l, c, K.and.r(Cells.own(l, a), Cells.own(l, b), h), g))
    case 1n++p WCon{False{}, +r} Tr.Tree.none{}:
      K.and.i(Cells.own(l, Tr.Tree.set.go(Mm.Cell, p, r, c, t)), True{}, cells.set(p, r, t, l, c, {==}, g), {==})
    case 1n++p WCon{True{}, +r} Tr.Tree.none{}:
      cells.set(p, r, t, l, c, {==}, g)
    case 1n++p WCon{False{}, +r} Tr.Tree.leaf{_}:
      K.and.i(Cells.own(l, Tr.Tree.set.go(Mm.Cell, p, r, c, Tr.Tree.none{})), True{}, cells.set(p, r, Tr.Tree.none{}, l, c, {==}, g), {==})
    case 1n++p WCon{True{}, +r} Tr.Tree.leaf{_}:
      cells.set(p, r, Tr.Tree.none{}, l, c, {==}, g)

# the buffer after the lane s read, or wrote, the word w
def Buffer.read_by(+b: Mm.Buffer, +w: U32, s: Mm.Self) -> Mm.Buffer:
  Mm.Buffer.with_cell(b, w, Cell.read_by(Mm.Buffer.cell(b, w), s))

def Buffer.written_by(+b: Mm.Buffer, +w: U32, x: Word(32n), s: Mm.Self) -> Mm.Buffer:
  Mm.Buffer.with_word(Mm.Buffer.with_cell(b, w, Cell.written_by(Mm.Buffer.cell(b, w), s)), w, x)

def buffer.cell(b: Mm.Buffer, +w: U32, +l: U32, h: K.Yes(Buffer.own(l, b))) -> K.Yes(Cell.own(l, Mm.Buffer.cell(b, w))):
  match b:
    case Mm.Buffer{_, _, +cs}:
      match w:
        case U32{x}:
          cells.get(32n, x, cs, l, h)

def bind.some(-A: Data, -B: Data, -m: Maybe<&2, A>, -a: A, -f: A -> Maybe<&2, B>, h: {m == Some{a} : Maybe<&2, A>}) -> {Maybe.bind(&2, A, B, m, f) == f(a) : Maybe<&2, B>}:
  Equal.cong(Maybe<&2, A>, Maybe<&2, B>, x => Maybe.bind(&2, A, B, x, f), m, Some{a}, h)

def buffer.with_cell(b: Mm.Buffer, +w: U32, +c: Mm.Cell, +l: U32, h: K.Yes(Buffer.own(l, b)), g: K.Yes(Cell.own(l, c))) -> K.Yes(Buffer.own(l, Mm.Buffer.with_cell(b, w, c))):
  match b:
    case Mm.Buffer{_, _, +cs}:
      match w:
        case U32{x}:
          cells.set(32n, x, cs, l, c, h, g)

# With no marks
# -------------

def settle.cell(b: Mm.Buffer, w: U32, c: Mm.Cell) -> {Mm.Buffer.settle(Mm.Buffer.with_cell(b, w, c)) == Mm.Buffer.settle(b) : Mm.Buffer}:
  match b:
    case Mm.Buffer{_, _, _}:
      {==}

def settle.word(b: Mm.Buffer, w: U32, x: Word(32n)) -> {Mm.Buffer.settle(Mm.Buffer.with_word(b, w, x)) == Mm.Buffer.with_word(Mm.Buffer.settle(b), w, x) : Mm.Buffer}:
  match b:
    case Mm.Buffer{_, _, _}:
      {==}

def word.settle(b: Mm.Buffer, w: U32) -> {Mm.Buffer.word(Mm.Buffer.settle(b), w) == Mm.Buffer.word(b, w) : Word(32n)}:
  match b:
    case Mm.Buffer{_, _, _}:
      {==}

def size.settle(b: Mm.Buffer) -> {Mm.Buffer.size(Mm.Buffer.settle(b)) == Mm.Buffer.size(b) : U32}:
  match b:
    case Mm.Buffer{_, _, _}:
      {==}

# All buffers
# -----------

def Tree.own(+l: U32, t: Tr.Tree<Mm.Buffer>) -> Bool:
  match t:
    case Tr.Tree.none{}:
      True{}
    case Tr.Tree.leaf{b}:
      Buffer.own(l, b)
    case Tr.Tree.node{a, b}:
      Tree.own(l, a) && Tree.own(l, b)

def Buffers.own(l: U32, bs: Mm.Buffers) -> Bool:
  match bs:
    case Mm.Buffers{t}:
      Tree.own(l, t)

def Settled(m: Maybe<&2, Mm.Buffer>) -> Maybe<&2, Mm.Buffer>:
  Maybe.map(&2, Mm.Buffer, Mm.Buffer, b => Mm.Buffer.settle(b), m)

def settle.get(d: Nat, w: Word(d), t: Tr.Tree<Mm.Buffer>) ->
  {Tr.Tree.get.go(Mm.Buffer, d, w, Mm.Buffers.settle.go(t)) == Settled(Tr.Tree.get.go(Mm.Buffer, d, w, t)) : Maybe<&2, Mm.Buffer>}:
  match d w t:
    case 0n WNil{} Tr.Tree.none{}:
      {==}
    case 0n WNil{} Tr.Tree.leaf{_}:
      {==}
    case 0n WNil{} Tr.Tree.node{_, _}:
      {==}
    case 1n++p WCon{False{}, +r} Tr.Tree.node{a, _}:
      settle.get(p, r, a)
    case 1n++p WCon{True{}, +r} Tr.Tree.node{_, b}:
      settle.get(p, r, b)
    case 1n++p WCon{False{}, _} Tr.Tree.none{}:
      {==}
    case 1n++p WCon{True{}, _} Tr.Tree.none{}:
      {==}
    case 1n++p WCon{False{}, _} Tr.Tree.leaf{_}:
      {==}
    case 1n++p WCon{True{}, _} Tr.Tree.leaf{_}:
      {==}

def node.lo(-V: Data, -a: Tr.Tree<V>, -c: Tr.Tree<V>, -b: Tr.Tree<V>, h: {a == c : Tr.Tree<V>}) -> {Tr.Tree.node{a, b} == Tr.Tree.node{c, b} : Tr.Tree<V>}:
  Equal.cong(Tr.Tree<V>, Tr.Tree<V>, x => Tr.Tree.node{x, b}, a, c, h)

def node.hi(-V: Data, -a: Tr.Tree<V>, -c: Tr.Tree<V>, -b: Tr.Tree<V>, h: {a == c : Tr.Tree<V>}) -> {Tr.Tree.node{b, a} == Tr.Tree.node{b, c} : Tr.Tree<V>}:
  Equal.cong(Tr.Tree<V>, Tr.Tree<V>, x => Tr.Tree.node{b, x}, a, c, h)

def settle.set(d: Nat, w: Word(d), t: Tr.Tree<Mm.Buffer>, +b: Mm.Buffer) ->
  {Mm.Buffers.settle.go(Tr.Tree.set.go(Mm.Buffer, d, w, b, t)) == Tr.Tree.set.go(Mm.Buffer, d, w, Mm.Buffer.settle(b), Mm.Buffers.settle.go(t)) : Tr.Tree<Mm.Buffer>}:
  match d w t:
    case 0n WNil{} _:
      {==}
    case 1n++p WCon{False{}, +r} Tr.Tree.node{+x, y}:
      node.lo(Mm.Buffer, Mm.Buffers.settle.go(Tr.Tree.set.go(Mm.Buffer, p, r, b, x)), Tr.Tree.set.go(Mm.Buffer, p, r, Mm.Buffer.settle(b), Mm.Buffers.settle.go(x)),
        Mm.Buffers.settle.go(y), settle.set(p, r, x, b))
    case 1n++p WCon{True{}, +r} Tr.Tree.node{x, +y}:
      node.hi(Mm.Buffer, Mm.Buffers.settle.go(Tr.Tree.set.go(Mm.Buffer, p, r, b, y)), Tr.Tree.set.go(Mm.Buffer, p, r, Mm.Buffer.settle(b), Mm.Buffers.settle.go(y)),
        Mm.Buffers.settle.go(x), settle.set(p, r, y, b))
    case 1n++p WCon{False{}, +r} Tr.Tree.none{}:
      node.lo(Mm.Buffer, Mm.Buffers.settle.go(Tr.Tree.set.go(Mm.Buffer, p, r, b, t)), Tr.Tree.set.go(Mm.Buffer, p, r, Mm.Buffer.settle(b), t),
        t, settle.set(p, r, t, b))
    case 1n++p WCon{True{}, +r} Tr.Tree.none{}:
      node.hi(Mm.Buffer, Mm.Buffers.settle.go(Tr.Tree.set.go(Mm.Buffer, p, r, b, t)), Tr.Tree.set.go(Mm.Buffer, p, r, Mm.Buffer.settle(b), t),
        t, settle.set(p, r, t, b))
    case 1n++p WCon{False{}, +r} Tr.Tree.leaf{_}:
      node.lo(Mm.Buffer, Mm.Buffers.settle.go(Tr.Tree.set.go(Mm.Buffer, p, r, b, Tr.Tree.none{})), Tr.Tree.set.go(Mm.Buffer, p, r, Mm.Buffer.settle(b), Tr.Tree.none{}),
        Tr.Tree.none{}, settle.set(p, r, Tr.Tree.none{}, b))
    case 1n++p WCon{True{}, +r} Tr.Tree.leaf{_}:
      node.hi(Mm.Buffer, Mm.Buffers.settle.go(Tr.Tree.set.go(Mm.Buffer, p, r, b, Tr.Tree.none{})), Tr.Tree.set.go(Mm.Buffer, p, r, Mm.Buffer.settle(b), Tr.Tree.none{}),
        Tr.Tree.none{}, settle.set(p, r, Tr.Tree.none{}, b))

def settle.at(bs: Mm.Buffers, i: U32) -> {Mm.Buffers.at(Mm.Buffers.settle(bs), i) == Settled(Mm.Buffers.at(bs, i)) : Maybe<&2, Mm.Buffer>}:
  match bs i:
    case Mm.Buffers{t} U32{w}:
      settle.get(32n, w, t)

def settle.with(bs: Mm.Buffers, i: U32, +b: Mm.Buffer) ->
  {Mm.Buffers.settle(Mm.Buffers.with(bs, i, b)) == Mm.Buffers.with(Mm.Buffers.settle(bs), i, Mm.Buffer.settle(b)) : Mm.Buffers}:
  match bs i:
    case Mm.Buffers{+t} U32{+w}:
      %settle.set(32n, w, t, b) : {Mm.Buffers{Mm.Buffers.settle.go(Tr.Tree.set.go(Mm.Buffer, 32n, w, b, t))} == Mm.Buffers{_} : Mm.Buffers}
      {==}

def tree.settled(t: Tr.Tree<Mm.Buffer>, +l: U32) -> K.Yes(Tree.own(l, Mm.Buffers.settle.go(t))):
  match t:
    case Tr.Tree.none{}:
      {==}
    case Tr.Tree.leaf{b}:
      match b:
        case Mm.Buffer{_, _, _}:
          {==}
    case Tr.Tree.node{+a, +b}:
      K.and.i(Tree.own(l, Mm.Buffers.settle.go(a)), Tree.own(l, Mm.Buffers.settle.go(b)), tree.settled(a, l), tree.settled(b, l))

# a dispatch starts with no marks
def settled(bs: Mm.Buffers, +l: U32) -> K.Yes(Buffers.own(l, Mm.Buffers.settle(bs))):
  match bs:
    case Mm.Buffers{t}:
      tree.settled(t, l)

def Own.at(+l: U32, m: Maybe<&2, Mm.Buffer>) -> Data:
  match m:
    case None{}:
      Unit
    case Some{b}:
      K.Yes(Buffer.own(l, b))

def own.get(d: Nat, w: Word(d), t: Tr.Tree<Mm.Buffer>, +l: U32, +h: K.Yes(Tree.own(l, t))) -> Own.at(l, Tr.Tree.get.go(Mm.Buffer, d, w, t)):
  match d w t:
    case 0n WNil{} Tr.Tree.none{}:
      Unit{}
    case 0n WNil{} Tr.Tree.leaf{_}:
      h
    case 0n WNil{} Tr.Tree.node{_, _}:
      Unit{}
    case 1n++p WCon{False{}, +r} Tr.Tree.node{+a, +b}:
      own.get(p, r, a, l, K.and.l(Tree.own(l, a), Tree.own(l, b), h))
    case 1n++p WCon{True{}, +r} Tr.Tree.node{+a, +b}:
      own.get(p, r, b, l, K.and.r(Tree.own(l, a), Tree.own(l, b), h))
    case 1n++p WCon{False{}, _} Tr.Tree.none{}:
      Unit{}
    case 1n++p WCon{True{}, _} Tr.Tree.none{}:
      Unit{}
    case 1n++p WCon{False{}, _} Tr.Tree.leaf{_}:
      Unit{}
    case 1n++p WCon{True{}, _} Tr.Tree.leaf{_}:
      Unit{}

def own.set(d: Nat, w: Word(d), t: Tr.Tree<Mm.Buffer>, +l: U32, +c: Mm.Buffer, +h: K.Yes(Tree.own(l, t)), +g: K.Yes(Buffer.own(l, c))) ->
  K.Yes(Tree.own(l, Tr.Tree.set.go(Mm.Buffer, d, w, c, t))):
  match d w t:
    case 0n WNil{} t:
      g
    case 1n++p WCon{False{}, +r} Tr.Tree.node{+a, +b}:
      K.and.i(Tree.own(l, Tr.Tree.set.go(Mm.Buffer, p, r, c, a)), Tree.own(l, b), own.set(p, r, a, l, c, K.and.l(Tree.own(l, a), Tree.own(l, b), h), g), K.and.r(Tree.own(l, a), Tree.own(l, b), h))
    case 1n++p WCon{True{}, +r} Tr.Tree.node{+a, +b}:
      K.and.i(Tree.own(l, a), Tree.own(l, Tr.Tree.set.go(Mm.Buffer, p, r, c, b)), K.and.l(Tree.own(l, a), Tree.own(l, b), h), own.set(p, r, b, l, c, K.and.r(Tree.own(l, a), Tree.own(l, b), h), g))
    case 1n++p WCon{False{}, +r} Tr.Tree.none{}:
      K.and.i(Tree.own(l, Tr.Tree.set.go(Mm.Buffer, p, r, c, t)), True{}, own.set(p, r, t, l, c, {==}, g), {==})
    case 1n++p WCon{True{}, +r} Tr.Tree.none{}:
      own.set(p, r, t, l, c, {==}, g)
    case 1n++p WCon{False{}, +r} Tr.Tree.leaf{_}:
      K.and.i(Tree.own(l, Tr.Tree.set.go(Mm.Buffer, p, r, c, Tr.Tree.none{})), True{}, own.set(p, r, Tr.Tree.none{}, l, c, {==}, g), {==})
    case 1n++p WCon{True{}, +r} Tr.Tree.leaf{_}:
      own.set(p, r, Tr.Tree.none{}, l, c, {==}, g)

def own.at(bs: Mm.Buffers, i: U32, +l: U32, h: K.Yes(Buffers.own(l, bs))) -> Own.at(l, Mm.Buffers.at(bs, i)):
  match bs i:
    case Mm.Buffers{t} U32{w}:
      own.get(32n, w, t, l, h)

def own.with(bs: Mm.Buffers, i: U32, +b: Mm.Buffer, +l: U32, h: K.Yes(Buffers.own(l, bs)), g: K.Yes(Buffer.own(l, b))) -> K.Yes(Buffers.own(l, Mm.Buffers.with(bs, i, b))):
  match bs i:
    case Mm.Buffers{t} U32{w}:
      own.set(32n, w, t, l, b, h, g)

def with.same(bs: Mm.Buffers, i: U32, +b: Mm.Buffer, h: {Mm.Buffers.at(bs, i) == Some{b} : Maybe<&2, Mm.Buffer>}) -> {Mm.Buffers.with(bs, i, b) == bs : Mm.Buffers}:
  match bs:
    case Mm.Buffers{+t}:
      %T.same(Mm.Buffer, i, b, t, h) : {Mm.Buffers{Tr.Tree.set(Mm.Buffer, t, i, b)} == Mm.Buffers{_} : Mm.Buffers}
      {==}

def settle.store(+b: Mm.Buffer, +w: U32, +x: Word(32n), +s: Mm.Self) ->
  {Mm.Buffer.settle(Buffer.written_by(b, w, x, s)) == Mm.Buffer.with_word(Mm.Buffer.settle(b), w, x) : Mm.Buffer}:
  Equal.trans(Mm.Buffer, Mm.Buffer.settle(Buffer.written_by(b, w, x, s)),
    Mm.Buffer.with_word(Mm.Buffer.settle(Mm.Buffer.with_cell(b, w, Cell.written_by(Mm.Buffer.cell(b, w), s))), w, x), Mm.Buffer.with_word(Mm.Buffer.settle(b), w, x),
    settle.word(Mm.Buffer.with_cell(b, w, Cell.written_by(Mm.Buffer.cell(b, w), s)), w, x),
    Equal.cong(Mm.Buffer, Mm.Buffer, y => Mm.Buffer.with_word(y, w, x), Mm.Buffer.settle(Mm.Buffer.with_cell(b, w, Cell.written_by(Mm.Buffer.cell(b, w), s))), Mm.Buffer.settle(b),
      settle.cell(b, w, Cell.written_by(Mm.Buffer.cell(b, w), s))))

def store.own(+b: Mm.Buffer, +w: U32, +x: Word(32n), +l: U32, +n: Nat, +k: Mm.Clock, +h: K.Yes(Buffer.own(l, b))) ->
  K.Yes(Buffer.own(l, Buffer.written_by(b, w, x, Mm.Self{l, n, k}))):
  {\{Mm.Buffer: _ => _ => _ => h3 => h3; \{}} : @b2: Mm.Buffer -> @h3: K.Yes(Buffer.own(l, b2)) -> K.Yes(Buffer.own(l, Mm.Buffer.with_word(b2, w, x)))}(Mm.Buffer.with_cell(b, w, Cell.written_by(Mm.Buffer.cell(b, w), Mm.Self{l, n, k})), buffer.with_cell(b, w, Cell.written_by(Mm.Buffer.cell(b, w), Mm.Self{l, n, k}), l, h, {\{Mm.Cell: +w2 => +rs => _ => +u => _ => _ => h2 => (+t = Mm.Self.stamp(List.append(&2, Mm.Stamp, w2, rs), Mm.Self{l, n, k}, True{}); K.and.i(U32.is_eq(l, Stamp.lane(t)) && True{} && True{}, Use.strict(u), K.and.i(U32.is_eq(l, Stamp.lane(t)) && True{}, True{}, K.and.i(U32.is_eq(l, Stamp.lane(t)), True{}, stamp.own(List.append(&2, Mm.Stamp, w2, rs), l, n, k), {==}), {==}), K.and.r(Stamps.own(l, w2) && Stamps.own(l, rs), Use.strict(u), h2))); \{}} : @c2: Mm.Cell -> @h2: K.Yes(Cell.own(l, c2)) -> K.Yes(Cell.own(l, Cell.written_by(c2, Mm.Self{l, n, k})))}(Mm.Buffer.cell(b, w), buffer.cell(b, w, l, h))))

def settle.load(+b: Mm.Buffer, +w: U32, +s: Mm.Self) -> {Mm.Buffer.settle(Buffer.read_by(b, w, s)) == Mm.Buffer.settle(b) : Mm.Buffer}:
  settle.cell(b, w, Cell.read_by(Mm.Buffer.cell(b, w), s))

def load.own(+b: Mm.Buffer, +w: U32, +l: U32, +n: Nat, +k: Mm.Clock, +h: K.Yes(Buffer.own(l, b))) -> K.Yes(Buffer.own(l, Buffer.read_by(b, w, Mm.Self{l, n, k}))):
  buffer.with_cell(b, w, Cell.read_by(Mm.Buffer.cell(b, w), Mm.Self{l, n, k}), l, h, {\{Mm.Cell: +w2 => +rs => _ => +u => _ => _ => +h2 => (+g = K.and.l(Stamps.own(l, w2) && Stamps.own(l, rs), Use.strict(u), h2); +t = Mm.Self.stamp(rs, Mm.Self{l, n, k}, True{}); K.and.i(Stamps.own(l, w2) && Stamps.own(l, Mm.Cell.reads.with(rs, t)), Use.strict(u), K.and.i(Stamps.own(l, w2), Stamps.own(l, Mm.Cell.reads.with(rs, t)), K.and.l(Stamps.own(l, w2), Stamps.own(l, rs), g), reads.own(rs, l, t, K.and.r(Stamps.own(l, w2), Stamps.own(l, rs), g), stamp.own(rs, l, n, k))), K.and.r(Stamps.own(l, w2) && Stamps.own(l, rs), Use.strict(u), h2))); \{}} : @c2: Mm.Cell -> @+h2: K.Yes(Cell.own(l, c2)) -> K.Yes(Cell.own(l, Cell.read_by(c2, Mm.Self{l, n, k})))}(Mm.Buffer.cell(b, w), buffer.cell(b, w, l, h)))
def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def and.r(a: Bool, b: Bool, h: Yes(Bool.and(a, b))) -> Yes(b):
  match a:
    case True{}:
      h
    case False{}:
      T.clash(Yes(b), Equal.sym(Bool, a, True{}, h))

# Bools
# -----

def and.l(a: Bool, b: Bool, h: Yes(Bool.and(a, b))) -> Yes(a):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def u32.same(a: U32) -> Yes(U32.is_eq(a, a)):
  match a:
    case U32{w}:
      Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Word.cmp(32n, w, w), EQ{}, W.cmp.same(32n, w))
