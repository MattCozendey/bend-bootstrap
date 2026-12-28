import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../Core/impl.bend as C
import ./compact.bend as Cp

# The book, read as its compact bytes come
# ========================================
#
# The bytes are those of compact.bend. Each part is read once, and a number puts its item on the stack, so the defs share
# each part. Its law is Law.Reader (proofs/turns.bend), and proofs/reader.bend proves it.
#
# st is the stack of Bk.Book.read for the bytes of the innermost open part, from an empty stack, or for the whole book when
# no part is open; outer has the stacks of the places where the open parts began, the last one first. A part that ends
# has one item on st, which goes to the table and onto the stack of its place. When the bytes can no longer give a book,
# the reader is lost.

# Types
# -----

# the parts by their numbers, four ways at each step, the highest bits first: numbers that are close share their way
type Table is Data:
  Table.none{}
  Table.leaf{x: Bk.Item}
  Table.node{a: Table, b: Table, c: Table, d: Table}

# n: the number of parts that ended. m: what the next bytes are, as in compact.bend
type Reader is Data:
  Reader{t: Table, n: U32, st: List<&2, Bk.Item>, outer: List<&2, List<&2, Bk.Item>>, m: Cp.Mode}
  Reader.lost{}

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

# A byte
# ------

def Reader.room(ok: Bool, +x: Bk.Item, o: List<&2, Bk.Item>, outer: List<&2, List<&2, Bk.Item>>, t: Table, +n: U32) -> Reader:
  match ok:
    case True{}:
      Reader{Table.put(LEVELS(), n, x, t), U32.inc(n), Con{x, o}, outer, Cp.Mode.idle{}}
    case False{}:
      Reader.lost{}

# the part ends: it has one item, and there is room for it
def Reader.end(outer: List<&2, List<&2, Bk.Item>>, st: List<&2, Bk.Item>, t: Table, +n: U32) -> Reader:
  match outer st:
    case Con{o, rest} Con{x, Nil{}}:
      Reader.room(U32.is_lt(n, Cp.Unpack.ROOM()), x, o, rest, t, n)
    case _ _:
      Reader.lost{}

def Reader.token(r: Maybe<List<&2, Bk.Item>>, t: Table, n: U32, outer: List<&2, List<&2, Bk.Item>>) -> Reader:
  match r:
    case Some{st}:
      Reader{t, n, st, outer, Cp.Mode.idle{}}
    case None{}:
      Reader.lost{}

# b, e, r, l: whether x is 253, 254, 255 or 6
def Reader.idle(b: Bool, e: Bool, r: Bool, l: Bool, +x: Word(8n), t: Table, n: U32, st: List<&2, Bk.Item>, outer: List<&2, List<&2, Bk.Item>>) -> Reader:
  match b e r l:
    case True{} _ _ _:
      Reader{t, n, Nil{}, Con{st, outer}, Cp.Mode.idle{}}
    case False{} True{} _ _:
      Reader.end(outer, st, t, n)
    case False{} False{} True{} _:
      Reader{t, n, st, outer, Cp.Mode.ref{Nil{}}}
    case False{} False{} False{} True{}:
      Reader{t, n, st, outer, Cp.Mode.tag{x}}
    case False{} False{} False{} False{}:
      Reader.token(Bk.Book.read.step(Some{st}, x, Word.zero(8n)), t, n, outer)

def Reader.got(ok: Bool, +i: U32, +t: Table, n: U32, st: List<&2, Bk.Item>, outer: List<&2, List<&2, Bk.Item>>) -> Reader:
  match ok:
    case True{}:
      Reader{t, n, Con{Table.get(LEVELS(), i, t), st}, outer, Cp.Mode.idle{}}
    case False{}:
      Reader.lost{}

def Reader.ref(+i: U32, t: Table, +n: U32, st: List<&2, Bk.Item>, outer: List<&2, List<&2, Bk.Item>>) -> Reader:
  Reader.got(U32.is_lt(i, n), i, t, n, st, outer)

def Reader.next(r: Reader, +x: Word(8n)) -> Reader:
  match r:
    case Reader{t, n, st, outer, Cp.Mode.idle{}}:
      +u = Sd.Byte.to_u32(x)
      Reader.idle(U32.is_eq(u, 253), U32.is_eq(u, 254), U32.is_eq(u, 255), U32.is_eq(u, 6), x, t, n, st, outer)
    case Reader{t, n, st, outer, Cp.Mode.tag{tag}}:
      Reader.token(Bk.Book.read.step(Some{st}, tag, x), t, n, outer)
    case Reader{t, n, st, outer, Cp.Mode.ref{Con{a, Con{b, Nil{}}}}}:
      Reader.ref(Cp.Unpack.index(C.Num.next([Word.zero(8n), a, b, x])), t, n, st, outer)
    case Reader{t, n, st, outer, Cp.Mode.ref{bs}}:
      Reader{t, n, st, outer, Cp.Mode.ref{List.append(&2, Word(8n), bs, [x])}}
    case Reader.lost{}:
      Reader.lost{}

def Reader.go(xs: List<&2, Word(8n)>, r: Reader) -> Reader:
  match xs:
    case Nil{}:
      r
    case Con{x, rest}:
      Reader.go(rest, Reader.next(r, x))

# Pieces
# ------

def Reader.start() -> Reader:
  Reader{Table.none{}, 0, Nil{}, Nil{}, Cp.Mode.idle{}}

# one more piece, which can begin and end in the middle of an entry
def Reader.take(r: Reader, bs: List<&2, Word(8n)>) -> Reader:
  Reader.go(bs, r)

def Reader.done(r: Reader) -> Maybe<List<&2, Bk.Def>>:
  match r:
    case Reader{_, _, st, Nil{}, Cp.Mode.idle{}}:
      Bk.Book.read.done(Some{st})
    case _:
      None{}
