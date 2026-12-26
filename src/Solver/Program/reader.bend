import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk

# The book, read as its pieces come, with equal parts joined
# ==========================================================
#
# Each different part of the book is made once, so the defs share all that is equal in them. Its law is Law.Reader
# (proofs/turns.bend). A part that came before costs a look in flat arrays, and no look at the part itself.
#
# What is always true. Let items(st) be the items that the table has at the numbers st.
#   1 the stack of Bk.Book.read after the same tokens is items(st), and then base
#   2 a row i with k above 0: the token k = 256 tag + b makes the item at i from the items at its parts a, b and c (the ones
#     that are not 0), whatever is below them. All other rows are zeros
#   3 the number tag + 1 of a token without parts has its item
# Each token does one of two things. It takes numbers off st and puts the number of the new part there; or, when this can not
# be, the numbers become items, and the step of Bk.Book.read is taken (Slow): for a def, for bytes that are no book, and for a new
# part when there is no room for one more. So nothing needs to be known of the finder: a part that it does not find is made again.

# Types
# -----

# the parts by their numbers, four ways at each step, the highest bits first: numbers that are close share their way
type Table is Data:
  Table.none{}
  Table.leaf{x: Bk.Item}
  Table.node{a: Table, b: Table, c: Table, d: Table}

# next: the row before it in its chain of the finder, or 0
type Row is Data:
  Row{k: U32, a: U32, b: U32, c: U32, next: U32}

# n: the number of the next new part. plain: the stack of Bk.Book.read itself, once it is None
type State is Type:
  State{rows: Array<Row>, heads: Array<U32>, n: U32, t: Table, st: List<&2, U32>, base: List<&2, Bk.Item>}
  State.plain{x: Maybe<List<&2, Bk.Item>>}

# new: no piece came yet, and the arrays will have 2^d places. They are made with the first piece. So nothing that only
# names the start counts up to their size. tag: the first byte of a token whose second byte did not come yet
type Reader is Type:
  Reader.new{d: Nat}
  Reader{s: State, tag: Maybe<&2, Word(8n)>}

def Token.key(tag: Word(8n), w: Word(8n)) -> U32:
  U32.or(U32.shln(Sd.Byte.to_u32(tag), 8n), Sd.Byte.to_u32(w))

# The table
# ---------

# 12 steps of 2 bits
def LEVELS() -> Nat:
  12n

def Table.way(+m: Nat, id: U32) -> Nat:
  U32.to_nat(U32.and(U32.shrn(id, Nat.add(m, m)), 3))

def Table.pick(way: Nat, t: Table) -> Table:
  match way t:
    case 0n Table.node{a, _, _, _}:
      a
    case 1n Table.node{_, b, _, _}:
      b
    case 2n Table.node{_, _, c, _}:
      c
    case _ Table.node{_, _, _, d}:
      d
    case _ _:
      Table.none{}

def Table.with(way: Nat, x: Table, t: Table) -> Table:
  match way t:
    case 0n Table.node{_, b, c, d}:
      Table.node{x, b, c, d}
    case 1n Table.node{a, _, c, d}:
      Table.node{a, x, c, d}
    case 2n Table.node{a, b, _, d}:
      Table.node{a, b, x, d}
    case _ Table.node{a, b, c, _}:
      Table.node{a, b, c, x}
    case 0n _:
      Table.node{x, Table.none{}, Table.none{}, Table.none{}}
    case 1n _:
      Table.node{Table.none{}, x, Table.none{}, Table.none{}}
    case 2n _:
      Table.node{Table.none{}, Table.none{}, x, Table.none{}}
    case _ _:
      Table.node{Table.none{}, Table.none{}, Table.none{}, x}

def Table.put(n: Nat, +id: U32, x: Bk.Item, +t: Table) -> Table:
  match n:
    case 0n:
      Table.leaf{x}
    case 1n+(+m):
      +way = Table.way(m, id)
      Table.with(way, Table.put(m, id, x, Table.pick(way, t)), t)

def Leaf.item(t: Table) -> Bk.Item:
  match t:
    case Table.leaf{x}:
      x
    case _:
      Bk.Item.nat{0n}

# the item at the number
def Table.get(n: Nat, +id: U32, t: Table) -> Bk.Item:
  match n:
    case 0n:
      Leaf.item(t)
    case 1n+(+m):
      Table.get(m, id, Table.pick(Table.way(m, id), t))

def Table.items(st: List<&2, U32>, +t: Table, base: List<&2, Bk.Item>) -> List<&2, Bk.Item>:
  match st:
    case Nil{}:
      base
    case Con{i, rest}:
      Con{Table.get(LEVELS(), i, t), Table.items(rest, t, base)}

# The step of Bk.Book.read
# ------------------------

def Slow.end(x: Maybe<List<&2, Bk.Item>>, rows: Array<Row>, heads: Array<U32>, n: U32, t: Table) -> State:
  match x:
    case Some{base}:
      State{rows, heads, n, t, Nil{}, base}
    case None{}:
      State.plain{None{}}

def Slow(tag: Word(8n), b: Word(8n), rows: Array<Row>, heads: Array<U32>, n: U32, +t: Table, st: List<&2, U32>, base: List<&2, Bk.Item>) -> State:
  Slow.end(Bk.Book.read.step(Some{Table.items(st, t, base)}, tag, b), rows, heads, n, t)

# A part
# ------

type Seek is Type:
  Seek{rows: Array<Row>, i: U32, end: Bool}

def Seek.at(r: Array<Row> & Row, i: U32, k: U32, a: U32, b: U32, c: U32) -> Seek:
  (rows, x) = r
  Row{k2, a2, b2, c2, +next} = x
  +hit = U32.is_zero(U32.or(U32.or(U32.xor(k, k2), U32.xor(a, a2)), U32.or(U32.xor(b, b2), U32.xor(c, c2))))
  Seek{rows, Bool.pick(U32, hit, i, next), Bool.or(hit, U32.is_zero(next))}

# the row of the chain from i on with these parts, or 0
def Seek.go(m: Nat, w: Seek, +k: U32, +a: U32, +b: U32, +c: U32) -> Seek:
  match m w:
    case 0n Seek{rows, _, _}:
      Seek{rows, 0, True{}}
    case 1n+_ Seek{rows, i, True{}}:
      Seek{rows, i, True{}}
    case 1n+m Seek{rows, +i, False{}}:
      Seek.go(m, Seek.at(Array.get(Row, rows, i), i, k, a, b, c), k, a, b, c)

def ROOM() -> U32:
  8388608

def Part.hash(k: U32, a: U32, b: U32, c: U32) -> U32:
  +x = U32.mul(U32.add(U32.mul(U32.add(U32.mul(U32.add(U32.mul(k, 2654435769), a), 2246822507), b), 3266489909), c), 668265263)
  U32.and(U32.xor(x, U32.shrn(x, 15n)), 8388607)

# x: what the token makes of its parts alone
def Part.new(x: Maybe<List<&2, Bk.Item>>, fits: Bool, tag: Word(8n), w: Word(8n), rows: Array<Row>, heads: Array<U32>, +n: U32, t: Table, h: U32, first: U32, k: U32, a: U32, b: U32, c: U32, +parts: List<&2, U32>, st: List<&2, U32>, base: List<&2, Bk.Item>) -> State:
  match x fits:
    case Some{Con{x, Nil{}}} True{}:
      State{Array.set(Row, rows, n, Row{k, a, b, c, first}), Array.set(U32, heads, h, n), U32.inc(n), Table.put(LEVELS(), n, x, t), Con{n, st}, base}
    case _ _:
      Slow(tag, w, rows, heads, n, t, List.append(&2, U32, parts, st), base)

def Part.found(new: Bool, i: U32, +tag: Word(8n), +w: Word(8n), rows: Array<Row>, heads: Array<U32>, +n: U32, +t: Table, h: U32, first: U32, k: U32, a: U32, b: U32, c: U32, +parts: List<&2, U32>, st: List<&2, U32>, base: List<&2, Bk.Item>) -> State:
  match new:
    case False{}:
      State{rows, heads, n, t, Con{i, st}, base}
    case True{}:
      Part.new(Bk.Book.read.step(Some{Table.items(parts, t, Nil{})}, tag, w), U32.is_lt(n, ROOM()), tag, w, rows, heads, n, t, h, first, k, a, b, c, parts, st, base)

def Part.sought(s: Seek, tag: Word(8n), w: Word(8n), heads: Array<U32>, n: U32, t: Table, h: U32, first: U32, k: U32, a: U32, b: U32, c: U32, parts: List<&2, U32>, st: List<&2, U32>, base: List<&2, Bk.Item>) -> State:
  match s:
    case Seek{rows, +i, _}:
      Part.found(U32.is_zero(i), i, tag, w, rows, heads, n, t, h, first, k, a, b, c, parts, st, base)

def Part.first(r: Array<U32> & U32, tag: Word(8n), w: Word(8n), rows: Array<Row>, +n: U32, t: Table, h: U32, +k: U32, +a: U32, +b: U32, +c: U32, parts: List<&2, U32>, st: List<&2, U32>, base: List<&2, Bk.Item>) -> State:
  (heads, +first) = r
  Part.sought(Seek.go(U32.to_nat(n), Seek{rows, first, U32.is_zero(first)}, k, a, b, c), tag, w, heads, n, t, h, first, k, a, b, c, parts, st, base)

# the part that the token k makes of the numbers parts, which are a, b and c
def Part.look(+k: U32, tag: Word(8n), w: Word(8n), rows: Array<Row>, heads: Array<U32>, n: U32, t: Table, +a: U32, +b: U32, +c: U32, parts: List<&2, U32>, st: List<&2, U32>, base: List<&2, Bk.Item>) -> State:
  +h = Part.hash(k, a, b, c)
  Part.first(Array.get(U32, heads, h), tag, w, rows, n, t, h, k, a, b, c, parts, st, base)

def Part.guessed(hit: Bool, i: U32, k: U32, tag: Word(8n), w: Word(8n), rows: Array<Row>, heads: Array<U32>, n: U32, t: Table, a: U32, b: U32, c: U32, parts: List<&2, U32>, st: List<&2, U32>, base: List<&2, Bk.Item>) -> State:
  match hit:
    case True{}:
      State{rows, heads, n, t, Con{i, st}, base}
    case False{}:
      Part.look(k, tag, w, rows, heads, n, t, a, b, c, parts, st, base)

def Row.is(x: Row, k: U32, a: U32, b: U32, c: U32) -> Bool:
  match x:
    case Row{k2, a2, b2, c2, _}:
      U32.is_zero(U32.or(U32.or(U32.xor(k, k2), U32.xor(a, a2)), U32.or(U32.xor(b, b2), U32.xor(c, c2))))

def Part.guess(r: Array<Row> & Row, i: U32, +k: U32, tag: Word(8n), w: Word(8n), heads: Array<U32>, n: U32, t: Table, +a: U32, +b: U32, +c: U32, parts: List<&2, U32>, st: List<&2, U32>, base: List<&2, Bk.Item>) -> State:
  (rows, x) = r
  Part.guessed(Row.is(x, k, a, b, c), i, k, tag, w, rows, heads, n, t, a, b, c, parts, st, base)

# the part that the token makes of the numbers parts, which are a, b and c. More than the half of all parts are the row after their
# last part, as they were first made one after the other: so this row is looked at first
def Part.make(last: U32, +tag: Word(8n), +w: Word(8n), rows: Array<Row>, heads: Array<U32>, n: U32, t: Table, a: U32, b: U32, c: U32, parts: List<&2, U32>, st: List<&2, U32>, base: List<&2, Bk.Item>) -> State:
  +i = U32.inc(last)
  Part.guess(Array.get(Row, rows, i), i, Token.key(tag, w), tag, w, heads, n, t, a, b, c, parts, st, base)

# Tokens
# ------

# the same for the tag 16 + n
def Tag.parts.high(n: Nat) -> Nat:
  match n:
    case 0n:
      2n
    case 1n:
      3n
    case 2n:
      1n
    case 3n:
      2n
    case 4n:
      3n
    case 5n:
      2n
    case 6n:
      3n
    case 7n:
      3n
    case 8n:
      3n
    case 9n:
      1n
    case 10n:
      1n
    case 11n:
      1n
    case 12n:
      3n
    case 13n:
      0n
    case 14n:
      3n
    case 15n:
      0n
    case 16n:
      3n
    case _:
      4n

# how many parts the token of the tag n has, and 4 for a step of Bk.Book.read: the three tokens of defs, and what is no token
def Tag.parts(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n:
      0n
    case 2n:
      0n
    case 3n:
      0n
    case 4n:
      1n
    case 5n:
      0n
    case 6n:
      1n
    case 7n:
      0n
    case 8n:
      2n
    case 9n:
      0n
    case 10n:
      0n
    case 11n:
      4n
    case 12n:
      4n
    case 13n:
      4n
    case 14n:
      1n
    case 15n:
      1n
    case 16n+m:
      Tag.parts.high(m)

def Token.of(parts: Nat, +tag: Word(8n), +w: Word(8n), rows: Array<Row>, heads: Array<U32>, n: U32, t: Table, st: List<&2, U32>, base: List<&2, Bk.Item>) -> State:
  match parts st:
    case 0n st:
      State{rows, heads, n, t, Con{U32.inc(Sd.Byte.to_u32(tag)), st}, base}
    case 1n Con{+a, st}:
      Part.make(a, tag, w, rows, heads, n, t, a, 0, 0, [a], st, base)
    case 2n Con{+b, Con{+a, st}}:
      Part.make(b, tag, w, rows, heads, n, t, a, b, 0, [b, a], st, base)
    case 3n Con{+c, Con{+b, Con{+a, st}}}:
      Part.make(c, tag, w, rows, heads, n, t, a, b, c, [c, b, a], st, base)
    case _ st:
      Slow(tag, w, rows, heads, n, t, st, base)

def State.step(s: State, +tag: Word(8n), w: Word(8n)) -> State:
  match s:
    case State{rows, heads, n, t, st, base}:
      Token.of(Tag.parts(Word.to_nat(8n, tag)), tag, w, rows, heads, n, t, st, base)
    case State.plain{x}:
      State.plain{Bk.Book.read.step(x, tag, w)}

# The start
# ---------

type Numbered is Data:
  Numbered{i: U32, x: Bk.Item}

def Table.first(xs: List<&2, Numbered>) -> Table:
  match xs:
    case Nil{}:
      Table.none{}
    case Con{Numbered{i, x}, rest}:
      Table.put(LEVELS(), i, x, Table.first(rest))

# the items of the tokens without parts, each one at its tag and 1
def Table.start() -> Table:
  Table.first([
    Numbered{1, Bk.Item.quan{Bk.Quan.Q0{}}}, Numbered{2, Bk.Item.quan{Bk.Quan.Q1{}}}, Numbered{3, Bk.Item.quan{Bk.Quan.Q2{}}},
    Numbered{4, Bk.Item.nat{0n}}, Numbered{6, Bk.Item.name{Nil{}}}, Numbered{8, Bk.Item.names{Nil{}}},
    Numbered{10, Bk.Item.bool{False{}}}, Numbered{11, Bk.Item.bool{True{}}},
    Numbered{30, Bk.Item.term{Bk.Term.Efq{}}}, Numbered{32, Bk.Item.term{Bk.Term.Rfl{}}}])

def State.start(+d: Nat) -> State:
  State{Array.new(Row, d, Row{0, 0, 0, 0, 0}), Array.new(U32, d, 0), 33, Table.start(), Nil{}, Nil{}}

# Pieces
# ------

# the arrays have ROOM places
def Reader.start() -> Reader:
  Reader.new{23n}

def Reader.go(bs: List<&2, Word(8n)>, s: State) -> Reader:
  match bs:
    case Nil{}:
      Reader{s, None{}}
    case Con{tag, Nil{}}:
      Reader{s, Some{tag}}
    case Con{tag, Con{w, rest}}:
      Reader.go(rest, State.step(s, tag, w))

# one more piece, which can begin and end in the middle of a token
def Reader.take(r: Reader, bs: List<&2, Word(8n)>) -> Reader:
  match r:
    case Reader.new{d}:
      Reader.go(bs, State.start(d))
    case Reader{s, None{}}:
      Reader.go(bs, s)
    case Reader{s, Some{tag}}:
      Reader.go(Con{tag, bs}, s)

def Reader.done(r: Reader) -> Maybe<List<&2, Bk.Def>>:
  match r:
    case Reader.new{_}:
      Bk.Book.read.done(Some{Nil{}})
    case Reader{State{_, _, _, t, st, base}, None{}}:
      Bk.Book.read.done(Some{Table.items(st, t, base)})
    case Reader{State.plain{x}, None{}}:
      Bk.Book.read.done(x)
    case Reader{_, _}:
      None{}
