import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../Core/impl.bend as C

# The compact form of a book
# ==========================
#
# What a host may send in place of the bytes of a book (Bk.Book.read): the same tokens, where a part of the book that came
# before can be named by its number. Byte by byte:
#
#   253          a part begins
#   254          the part that began last ends, and gets the next number, from 0 on
#   255 n        the bytes of the part n, a number of three bytes, the highest first
#   6 b          a token of Bk.Book.read with the tag 6 (a name's byte b)
#   tag          a token of Bk.Book.read with any other tag, and the argument 0
#
# The bytes of a part are those between its 253 and its 254, with the bytes of each part that it names. They are in the
# book where the part is, too. Refused: a part that Bk.Book.read does not read as one item from an empty stack, a part
# after the first 2^23, a number of no part that has ended, a 254 with no part, and, at the end, a part that has not
# ended or an entry that is cut.

# Types
# -----

def Bytes() -> Data:
  List<&2, Word(8n)>

# what the next bytes are: an entry, the byte of a token, or the bytes of a number so far
type Mode is Data:
  Mode.idle{}
  Mode.tag{t: Word(8n)}
  Mode.ref{bs: List<&2, Word(8n)>}

# what Bk.Book.read has after some bytes: its stack, and the tag of a token whose byte did not come yet
type Run is Type:
  Run{st: Maybe<List<&2, Bk.Item>>, tag: Maybe<&2, Word(8n)>}

# out: the bytes of the book so far. parts: those of each part that ended, and opens: those of each part that began and
# has not ended, the last one first
type Unpack is Data:
  Unpack{out: Bytes(), parts: List<&2, Bytes()>, opens: List<&2, Bytes()>, m: Mode}

# Constants
# ---------

def Unpack.ROOM() -> U32:
  8388608

# Functions
# ---------

# the bytes t come after each open part
def Unpack.add(os: List<&2, Bytes()>, +t: Bytes()) -> List<&2, Bytes()>:
  match os:
    case Nil{}:
      Nil{}
    case Con{o, rest}:
      Con{List.append(&2, Word(8n), o, t), Unpack.add(rest, t)}

# Bk.Book.read after the bytes xs
def Unpack.run(xs: Bytes(), r: Run) -> Run:
  match xs r:
    case Nil{} r:
      r
    case Con{x, rest} Run{st, None{}}:
      Unpack.run(rest, Run{st, Some{x}})
    case Con{x, rest} Run{st, Some{tag}}:
      Unpack.run(rest, Run{Bk.Book.read.step(st, tag, x), None{}})

def Unpack.empty() -> Run:
  Run{Some{Nil{}}, None{}}

# the bytes made one item, and no token is cut
def Unpack.one(r: Run) -> Bool:
  match r:
    case Run{Some{Con{_, Nil{}}}, None{}}:
      True{}
    case _:
      False{}

def Unpack.at(here: Bool, p: Bytes(), before: Maybe<&2, Bytes()>) -> Maybe<&2, Bytes()>:
  match here:
    case True{}:
      Some{p}
    case False{}:
      before

# the part i: the one with i parts before it
def Unpack.part(+i: Nat, ps: List<&2, Bytes()>) -> Maybe<&2, Bytes()>:
  match ps:
    case Nil{}:
      None{}
    case Con{p, +rest}:
      Unpack.at(Nat.is_eq(i, List.length(&2, Bytes(), rest)), p, Unpack.part(i, rest))

def Unpack.index(r: C.Num) -> U32:
  match r:
    case C.Num{i, _}:
      i

def Unpack.copy(p: Maybe<&2, Bytes()>, out: Bytes(), parts: List<&2, Bytes()>, opens: List<&2, Bytes()>) -> Maybe<&2, Unpack>:
  match p:
    case Some{+t}:
      Some{Unpack{List.append(&2, Word(8n), out, t), parts, Unpack.add(opens, t), Mode.idle{}}}
    case None{}:
      None{}

def Unpack.ended(ok: Bool, u: Unpack) -> Maybe<&2, Unpack>:
  match ok:
    case True{}:
      Some{u}
    case False{}:
      None{}

def Unpack.end(opens: List<&2, Bytes()>, out: Bytes(), +parts: List<&2, Bytes()>) -> Maybe<&2, Unpack>:
  match opens:
    case Con{+p, rest}:
      Unpack.ended(Bool.and(Unpack.one(Unpack.run(p, Unpack.empty())), U32.is_lt(U32.from_nat(List.length(&2, Bytes(), parts)), Unpack.ROOM())),
        Unpack{out, Con{p, parts}, rest, Mode.idle{}})
    case Nil{}:
      None{}

# b, e, r, l: whether x is 253, 254, 255 or 6
def Unpack.idle(b: Bool, e: Bool, r: Bool, l: Bool, +x: Word(8n), out: Bytes(), parts: List<&2, Bytes()>, opens: List<&2, Bytes()>) -> Maybe<&2, Unpack>:
  match b e r l:
    case True{} _ _ _:
      Some{Unpack{out, parts, Con{Nil{}, opens}, Mode.idle{}}}
    case False{} True{} _ _:
      Unpack.end(opens, out, parts)
    case False{} False{} True{} _:
      Some{Unpack{out, parts, opens, Mode.ref{Nil{}}}}
    case False{} False{} False{} True{}:
      Some{Unpack{out, parts, opens, Mode.tag{x}}}
    case False{} False{} False{} False{}:
      Some{Unpack{List.append(&2, Word(8n), out, [x, Word.zero(8n)]), parts, Unpack.add(opens, [x, Word.zero(8n)]), Mode.idle{}}}

def Unpack.next(u: Unpack, +x: Word(8n)) -> Maybe<&2, Unpack>:
  match u:
    case Unpack{out, parts, opens, Mode.idle{}}:
      Unpack.idle(U32.is_eq(Sd.Byte.to_u32(x), 253), U32.is_eq(Sd.Byte.to_u32(x), 254), U32.is_eq(Sd.Byte.to_u32(x), 255), U32.is_eq(Sd.Byte.to_u32(x), 6), x, out, parts, opens)
    case Unpack{out, parts, opens, Mode.tag{+t}}:
      Some{Unpack{List.append(&2, Word(8n), out, [t, x]), parts, Unpack.add(opens, [t, x]), Mode.idle{}}}
    case Unpack{out, +parts, opens, Mode.ref{Con{a, Con{b, Nil{}}}}}:
      Unpack.copy(Unpack.part(U32.to_nat(Unpack.index(C.Num.next([Word.zero(8n), a, b, x]))), parts), out, parts, opens)
    case Unpack{out, parts, opens, Mode.ref{bs}}:
      Some{Unpack{out, parts, opens, Mode.ref{List.append(&2, Word(8n), bs, [x])}}}

def Unpack.go(xs: Bytes(), z: Maybe<&2, Unpack>) -> Maybe<&2, Unpack>:
  match xs z:
    case Nil{} z:
      z
    case Con{x, rest} Some{u}:
      Unpack.go(rest, Unpack.next(u, x))
    case Con{_, _} None{}:
      None{}

def Unpack.start() -> Unpack:
  Unpack{Nil{}, Nil{}, Nil{}, Mode.idle{}}

def Unpack.text(z: Maybe<&2, Unpack>) -> Maybe<&2, Bytes()>:
  match z:
    case Some{Unpack{out, _, Nil{}, Mode.idle{}}}:
      Some{out}
    case _:
      None{}

# the bytes of the book that the compact bytes xs give
def Unpack.of(xs: Bytes()) -> Maybe<&2, Bytes()>:
  Unpack.text(Unpack.go(xs, Some{Unpack.start()}))

def Unpack.book(t: Maybe<&2, Bytes()>) -> Maybe<List<&2, Bk.Def>>:
  match t:
    case Some{t}:
      Bk.Book.read(t)
    case None{}:
      None{}

# the book of the compact bytes xs
def Unpack.read(xs: Bytes()) -> Maybe<List<&2, Bk.Def>>:
  Unpack.book(Unpack.of(xs))
