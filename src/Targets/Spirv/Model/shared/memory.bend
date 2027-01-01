import Base
import ./shared/syntax.bend as Sx
import ./shared/tree.bend as Tr

# Buffers
# =======
#
# The storage buffers, a word of 32 bits at a time, and which lanes touched each word in this dispatch. A touch that the
# contract calls a data race gives None (impl.bend, Lanes).
#
# Each lane counts its atomics. A clock says, for each lane, up to which of its counts all that it did is seen. An atomic
# joins the clock of its word and the clock of its lane, and both keep the result: so what a lane did before an atomic is seen
# by each lane that uses the word after it, and by those that see that lane later.

type Clock is Data:
  Clock{seen: Tr.Tree<Nat>}

# when a lane touched a word: its number, and its count; and whether all its touches so far were non-private: no other lane sees
# one that is private, whatever orders them
type Stamp is Data:
  Stamp{lane: U32, at: Nat, shared: Bool}

# how the lanes used atomics on a word in this dispatch: not at all, each one ordering memory, or none ordering memory
type Use is Data:
  Use.none{}
  Use.strict{}
  Use.relaxed{}

# the lanes that did something: none, one, or more
type Lanes is Data:
  Lanes.none{}
  Lanes.one{lane: U32}
  Lanes.more{}

# a word that a lane touched: the last write, by an atomic or not, if any; the last read of each lane, not by an atomic; the clock that
# its atomics left; which atomics these are; and all the lanes that wrote it, and that touched it: nothing orders a private
# access with what another lane did, however early
type Cell is Data:
  Cell{writes: List<&2, Stamp>, reads: List<&2, Stamp>, sync: Clock, use: Use, wrote: Lanes, touched: Lanes}

# a buffer: how many words it has, and those that something wrote: the others are 0
type Buffer is Data:
  Buffer{size: U32, words: Tr.Tree<Word(32n)>, cells: Tr.Tree<Cell>}

# what one lane knows: its number, its count, and its clock
type Self is Data:
  Self{lane: U32, at: Nat, clock: Clock}

type Buffers is Data:
  Buffers{bs: Tr.Tree<Buffer>}

def Self.is(s: Self, lane: U32) -> Bool:
  match s:
    case Self{l, _, _}:
      U32.is_eq(l, lane)

def Self.lane(s: Self) -> U32:
  match s:
    case Self{l, _, _}:
      l

def Self.clock(s: Self) -> Clock:
  match s:
    case Self{_, _, c}:
      c

def Self.stamp.of(s: Self, shared: Bool) -> Stamp:
  match s:
    case Self{l, n, _}:
      Stamp{l, n, shared}

# Clocks
# ------

def Nat.most(a: Nat, b: Nat) -> Nat:
  match a b:
    case 0n b:
      b
    case a 0n:
      a
    case 1n+p 1n+q:
      1n+Nat.most(p, q)

def Clock.join.go(a: Tr.Tree<Nat>, b: Tr.Tree<Nat>) -> Tr.Tree<Nat>:
  match a b:
    case Tr.Tree.none{} b:
      b
    case Tr.Tree.leaf{x} Tr.Tree.leaf{y}:
      Tr.Tree.leaf{Nat.most(x, y)}
    case Tr.Tree.node{a0, a1} Tr.Tree.node{b0, b1}:
      Tr.Tree.node{Clock.join.go(a0, b0), Clock.join.go(a1, b1)}
    case a _:
      a

def Clock.join(a: Clock, b: Clock) -> Clock:
  match a b:
    case Clock{x} Clock{y}:
      Clock{Clock.join.go(x, y)}

def Clock.new() -> Clock:
  Clock{Tr.Tree.none{}}

def Clock.at(c: Clock, lane: U32) -> Nat:
  match c:
    case Clock{t}:
      Maybe.default(&2, Nat, Tr.Tree.get(Nat, t, lane), 0n)

def Clock.with(c: Clock, lane: U32, n: Nat) -> Clock:
  match c:
    case Clock{t}:
      Clock{Tr.Tree.set(Nat, t, lane, n)}

# whether the lane, by a touch that is shared or not, sees all these: each is its own, or shared and before a count that its
# clock holds
def Self.sees(+s: Self, +shared: Bool, ts: List<&2, Stamp>) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case Con{Stamp{+m, n, both}, rest}:
      (Self.is(s, m) || (shared && both && Nat.is_lt(n, Clock.at(Self.clock(s), m)))) && Self.sees(s, shared, rest)

# the stamp of a touch now, after these
def Self.stamp(ts: List<&2, Stamp>, +s: Self, shared: Bool) -> Stamp:
  match ts:
    case Nil{}:
      Self.stamp.of(s, shared)
    case Con{Stamp{m, _, both}, rest}:
      Self.stamp(rest, s, shared && (both || Bool.not(Self.is(s, m))))

# Touches
# -------

# whether no other lane is among them
def Lanes.only(ls: Lanes, s: Self) -> Bool:
  match ls:
    case Lanes.none{}:
      True{}
    case Lanes.one{l}:
      Self.is(s, l)
    case Lanes.more{}:
      False{}

def Lanes.with(+ls: Lanes, +s: Self) -> Lanes:
  Bool.pick(Lanes, Lanes.only(ls, s), Lanes.one{Self.lane(s)}, Lanes.more{})

def Cell.new() -> Cell:
  Cell{Nil{}, Nil{}, Clock.new(), Use.none{}, Lanes.none{}, Lanes.none{}}

# the reads with t in place of the one of its lane
def Cell.reads.with(ts: List<&2, Stamp>, +t: Stamp) -> List<&2, Stamp>:
  match ts:
    case Nil{}:
      [t]
    case Con{Stamp{+l, n, b}, +rest}:
      match t:
        case Stamp{+m, +k, +c}:
          Bool.pick(List<&2, Stamp>, U32.is_eq(l, m), Con{Stamp{m, k, c}, rest},
            Con{Stamp{l, n, b}, Cell.reads.with(rest, Stamp{m, k, c})})

def Cell.read(c: Cell, +s: Self, +shared: Bool) -> Maybe<&2, Cell>:
  match c:
    case Cell{+w, +rs, y, u, +ws, +ts}:
      match u:
        case Use.relaxed{}:
          None{}
        case u:
          Bool.pick(Maybe<&2, Cell>, Self.sees(s, shared, w) && (shared || Lanes.only(ws, s)),
            Some{Cell{w, Cell.reads.with(rs, Self.stamp(rs, s, shared)), y, u, ws, Lanes.with(ts, s)}}, None{})

def Cell.write(c: Cell, +s: Self, +shared: Bool) -> Maybe<&2, Cell>:
  match c:
    case Cell{+w, +rs, y, u, +ws, +ts}:
      match u:
        case Use.relaxed{}:
          None{}
        case u:
          Bool.pick(Maybe<&2, Cell>, Self.sees(s, shared, w) && Self.sees(s, shared, rs) && (shared || Lanes.only(ts, s)),
            Some{Cell{[Self.stamp(List.append(&2, Stamp, w, rs), s, shared)], Nil{}, y, u, Lanes.with(ws, s), Lanes.with(ts, s)}}, None{})

type Atomic is Data:
  Atomic{c: Cell, s: Self}

def Self.next(s: Self) -> Self:
  match s:
    case Self{+l, +n, c}:
      Self{l, 1n+n, Clock.with(c, l, 1n+n)}

# an atomic that orders memory: the lane s sees what the atomics before it on this word saw, and starts its next count
def Cell.strict.of(+w: List<&2, Stamp>, +rs: List<&2, Stamp>, ws: Lanes, ts: Lanes, +s: Self) -> Maybe<&2, Atomic>:
  Bool.pick(Maybe<&2, Atomic>, Self.sees(s, True{}, w) && Self.sees(s, True{}, rs),
    Some{Atomic{Cell{[Self.stamp(List.append(&2, Stamp, w, rs), s, True{})], Nil{}, Self.clock(Self.next(s)), Use.strict{}, Lanes.with(ws, s), Lanes.with(ts, s)},
      Self.next(s)}}, None{})

def Cell.strict(c: Cell, s: Self) -> Maybe<&2, Atomic>:
  match c:
    case Cell{w, rs, y, u, ws, ts}:
      match u:
        case Use.relaxed{}:
          None{}
        case _:
          match s:
            case Self{l, n, k}:
              Cell.strict.of(w, rs, ws, ts, Self{l, n, Clock.join(y, k)})

# whether the lane made all these touches
def Self.made(+s: Self, ts: List<&2, Stamp>) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case Con{Stamp{l, _, _}, rest}:
      Self.is(s, l) && Self.made(s, rest)

# an atomic that orders nothing does not race with others of its kind. The model covers it on a word that nothing else touches in
# the dispatch, or that the lane alone touches: then it is a write that no other lane sees
def Cell.relaxed(c: Cell, +s: Self) -> Maybe<&2, Cell>:
  match c:
    case Cell{w, rs, y, u, ws, +ts}:
      match w rs u:
        case Nil{} Nil{} Use.strict{}:
          None{}
        case Nil{} Nil{} _:
          Some{Cell{Nil{}, Nil{}, y, Use.relaxed{}, ws, ts}}
        case +w +rs u:
          Bool.pick(Maybe<&2, Cell>, Self.made(s, w) && Self.made(s, rs) && Lanes.only(ts, s), Some{Cell{[Self.stamp.of(s, False{})], Nil{}, y, u, Lanes.with(ws, s), Lanes.with(ts, s)}}, None{})

# Words
# -----

def Buffers.at(bs: Buffers, binding: U32) -> Maybe<&2, Buffer>:
  match bs:
    case Buffers{t}:
      Tr.Tree.get(Buffer, t, binding)

def Buffers.with(bs: Buffers, binding: U32, b: Buffer) -> Buffers:
  match bs:
    case Buffers{t}:
      Buffers{Tr.Tree.set(Buffer, t, binding, b)}

def Buffer.cell(b: Buffer, w: U32) -> Cell:
  match b:
    case Buffer{_, _, cs}:
      Maybe.default(&2, Cell, Tr.Tree.get(Cell, cs, w), Cell.new())

def Buffer.word(b: Buffer, w: U32) -> Word(32n):
  match b:
    case Buffer{_, ws, _}:
      Maybe.default(&2, Word(32n), Tr.Tree.get(Word(32n), ws, w), Word.zero(32n))

def Buffer.size(b: Buffer) -> U32:
  match b:
    case Buffer{n, _, _}:
      n

def Buffer.with_cell(b: Buffer, w: U32, c: Cell) -> Buffer:
  match b:
    case Buffer{n, ws, cs}:
      Buffer{n, ws, Tr.Tree.set(Cell, cs, w, c)}

def Buffer.with_word(b: Buffer, w: U32, x: Word(32n)) -> Buffer:
  match b:
    case Buffer{n, ws, cs}:
      Buffer{n, Tr.Tree.set(Word(32n), ws, w, x), cs}

type Read is Data:
  Read{b: Buffer, x: Word(32n)}

# the word w, read by a lane: None when it is outside, or when the read races
def Buffer.load(+b: Buffer, +w: U32, s: Self, shared: Bool) -> Maybe<&2, Read>:
  Bool.pick(Maybe<&2, Read>, U32.is_lt(w, Buffer.size(b)),
    Maybe.bind(&2, Cell, Read, Cell.read(Buffer.cell(b, w), s, shared),
      c => Some{Read{Buffer.with_cell(b, w, c), Buffer.word(b, w)}}),
    None{})

def Buffer.store(+b: Buffer, +w: U32, x: Word(32n), s: Self, shared: Bool) -> Maybe<&2, Buffer>:
  Bool.pick(Maybe<&2, Buffer>, U32.is_lt(w, Buffer.size(b)),
    Maybe.bind(&2, Cell, Buffer, Cell.write(Buffer.cell(b, w), s, shared),
      c => Some{Buffer.with_word(Buffer.with_cell(b, w, c), w, x)}),
    None{})

# the buffer as the next dispatch finds it: all the lanes see all that is there
def Buffer.settle(b: Buffer) -> Buffer:
  match b:
    case Buffer{n, ws, _}:
      Buffer{n, ws, Tr.Tree.none{}}

def Buffers.settle.go(t: Tr.Tree<Buffer>) -> Tr.Tree<Buffer>:
  match t:
    case Tr.Tree.none{}:
      Tr.Tree.none{}
    case Tr.Tree.leaf{b}:
      Tr.Tree.leaf{Buffer.settle(b)}
    case Tr.Tree.node{a, b}:
      Tr.Tree.node{Buffers.settle.go(a), Buffers.settle.go(b)}

def Buffers.settle(bs: Buffers) -> Buffers:
  match bs:
    case Buffers{t}:
      Buffers{Buffers.settle.go(t)}
