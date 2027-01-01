import Base
import ../../Shared/shared.bend as Sd
import ../../Shared/bittree.bend as Bt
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

# the parts by their numbers, backed by Shared/bittree.bend
def Table() -> Data:
  Bt.BitTree<Bk.Item>

# n: the number of parts that ended. m: what the next bytes are, as in compact.bend
type Reader is Data:
  Reader{t: Table(), n: U32, st: List<&2, Bk.Item>, outer: List<&2, List<&2, Bk.Item>>, m: Cp.Mode}
  Reader.lost{}

# The table
# ---------

def Table.put(id: U32, x: Bk.Item, t: Table()) -> Table():
  Bt.BitTree.set32(Bk.Item, t, id, x)

def Table.get(id: U32, t: Table()) -> Bk.Item:
  match id:
    case U32{w}:
      Bt.BitTree.get_or(~Bk.Item, ~Bk.Item.nat{0n}, 32n, w, t)

# A byte
# ------

def Reader.room(ok: Bool, +x: Bk.Item, o: List<&2, Bk.Item>, outer: List<&2, List<&2, Bk.Item>>, t: Table(), +n: U32) -> Reader:
  match ok:
    case True{}:
      Reader{Table.put(n, x, t), U32.inc(n), Con{x, o}, outer, Cp.Mode.idle{}}
    case False{}:
      Reader.lost{}

# the part ends: it has one item, and there is room for it
def Reader.end(outer: List<&2, List<&2, Bk.Item>>, st: List<&2, Bk.Item>, t: Table(), +n: U32) -> Reader:
  match outer st:
    case Con{o, rest} Con{x, Nil{}}:
      Reader.room(U32.is_lt(n, Cp.Unpack.ROOM()), x, o, rest, t, n)
    case _ _:
      Reader.lost{}

def Reader.token(r: Maybe<List<&2, Bk.Item>>, t: Table(), n: U32, outer: List<&2, List<&2, Bk.Item>>) -> Reader:
  match r:
    case Some{st}:
      Reader{t, n, st, outer, Cp.Mode.idle{}}
    case None{}:
      Reader.lost{}

# b, e, r, l: whether x is 253, 254, 255 or 6
def Reader.idle(b: Bool, e: Bool, r: Bool, l: Bool, +x: Word(8n), t: Table(), n: U32, st: List<&2, Bk.Item>, outer: List<&2, List<&2, Bk.Item>>) -> Reader:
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

def Reader.got(ok: Bool, +i: U32, +t: Table(), n: U32, st: List<&2, Bk.Item>, outer: List<&2, List<&2, Bk.Item>>) -> Reader:
  match ok:
    case True{}:
      Reader{t, n, Con{Table.get(i, t), st}, outer, Cp.Mode.idle{}}
    case False{}:
      Reader.lost{}

def Reader.ref(+i: U32, t: Table(), +n: U32, st: List<&2, Bk.Item>, outer: List<&2, List<&2, Bk.Item>>) -> Reader:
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
  Reader{Bt.BitTree.none{}, 0, Nil{}, Nil{}, Cp.Mode.idle{}}

# one more piece, which can begin and end in the middle of an entry
def Reader.take(r: Reader, bs: List<&2, Word(8n)>) -> Reader:
  Reader.go(bs, r)

def Reader.done(r: Reader) -> Maybe<List<&2, Bk.Def>>:
  match r:
    case Reader{_, _, st, Nil{}, Cp.Mode.idle{}}:
      Bk.Book.read.done(Some{st})
    case _:
      None{}
