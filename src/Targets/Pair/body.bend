# What a block of a role means
# ============================
#
# A block is a row of words of 8 bytes: lo, then hi, both with the little end first. hi = tag + 256 * n. They are read once from first
# to last with a stack: a word pushes a value, or takes n of them and pushes one. At the end one is left. In each target the same bytes mean the same.

import Base
import ../../Shared/shared.bend as Sd
import ../shared/target.bend as T
import ../../Compiler/Native/impl.bend as Nt
import ../../Compiler/Flow/impl.bend as Fl
import ../../Compiler/Select/proofs/rel.bend as Re
import ../../Book/impl.bend as Bk
import ./partner.bend as Pa

# the numbers of the labels and of the functions of a program
type Label is Data:
  Label{n: U32, k: List<&2, Word(8n)>}

type Func is Data:
  Func{n: U32, f: Nt.Fn}

type Names is Data:
  Names{ls: List<&2, Label>, fs: List<&2, Func>}

def Labels.find(ls: List<&2, Label>, +n: U32) -> Maybe<&2, List<&2, Word(8n)>>:
  match ls:
    case Nil{}: None{}
    case Con{Label{m, k}, rest}: Bool.pick(Maybe<&2, List<&2, Word(8n)>>, U32.is_eq(m, n), Some{k}, Labels.find(rest, n))

def Funcs.find(fs: List<&2, Func>, +n: U32) -> Maybe<&2, Nt.Fn>:
  match fs:
    case Nil{}: None{}
    case Con{Func{m, f}, rest}: Bool.pick(Maybe<&2, Nt.Fn>, U32.is_eq(m, n), Some{f}, Funcs.find(rest, n))

def Names.label(ns: Names, n: U32) -> Maybe<&2, List<&2, Word(8n)>>:
  match ns:
    case Names{ls, _}: Labels.find(ls, n)

def Names.fn(ns: Names, n: U32) -> Maybe<&2, Nt.Fn>:
  match ns:
    case Names{_, fs}: Funcs.find(fs, n)

# Words
# -----

type Cell is Data:
  Cell{lo: U32, hi: U32}

def Cells() -> Data:
  List<&2, Cell>

def Bytes.word(a: Word(8n), b: Word(8n), c: Word(8n), d: Word(8n)) -> U32:
  U32.or(Sd.Byte.to_u32(a), U32.or(U32.shln(Sd.Byte.to_u32(b), 8n), U32.or(U32.shln(Sd.Byte.to_u32(c), 16n), U32.shln(Sd.Byte.to_u32(d), 24n))))

def Cells.of(bs: T.Bytes()) -> Maybe<&2, Cells()>:
  match bs:
    case Nil{}: Some{Nil{}}
    case Con{a, Con{b, Con{c, Con{d, Con{e, Con{f, Con{g, Con{h, rest}}}}}}}}:
      Maybe.map(&2, Cells(), Cells(), ws => Con{Cell{Bytes.word(a, b, c, d), Bytes.word(e, f, g, h)}, ws}, Cells.of(rest))
    case _: None{}

def Word.tag(hi: U32) -> Nat:
  U32.to_nat(U32.and(hi, 255))

def Word.count(hi: U32) -> Nat:
  U32.to_nat(U32.shrn(hi, 8n))

# Scalars: the values of one word
# -------------------------------

def Val.bits(+n: Nat, x: U32) -> Fl.Val:
  match x:
    case U32{w}: Fl.Val.word{n, Sd.Word.resize(32n, n, w)}

def Scalar.value(ns: Names, tag: Nat, n: Nat, lo: U32) -> Maybe<&2, Fl.Val>:
  match tag n:
    case 0n 0n: Maybe.map(&2, List<&2, Word(8n)>, Fl.Val, k => Fl.Val.lab{k}, Names.label(ns, lo))
    case 1n 0n: Some{Fl.Val.rfl{}}
    case 2n 0n: Some{Fl.Val.opq{}}
    case 6n 0n: Maybe.map(&2, List<&2, Word(8n)>, Fl.Val, k => Fl.Val.ctor{k, Fl.Val.nil{}}, Names.label(ns, lo))
    case 7n 0n: Some{Fl.Val.nat{U32.to_nat(lo)}}
    case 8n 0n: Some{Fl.Val.u32{lo}}
    case 9n +m: Bool.pick(Maybe<&2, Fl.Val>, Nat.is_le(m, 32n), Some{Val.bits(m, lo)}, None{})
    case 10n 0n: Maybe.map(&2, Nt.Fn, Fl.Val, f => Fl.Val.fun{f, Fl.Val.nil{}}, Names.fn(ns, lo))
    case 11n 0n: Maybe.map(&2, Nt.Fn, Fl.Val, f => Fl.Val.exp{f, Fl.Val.nil{}}, Names.fn(ns, lo))
    case 12n 0n: Some{Fl.Val.nil{}}
    case 14n 0n: Maybe.map(&2, List<&2, Word(8n)>, Fl.Val, k => Fl.Val.odd{k}, Names.label(ns, lo))
    case _ _: None{}

# Arrays
# ------
#
# 2^k elements: after the word with the tag 16 comes one word for each column with the hi that all its values have, or 2^32 - 1 when they differ. Then
# the columns: only the lo of each value, up to a full word, or whole words when they differ.

def Vals() -> Data:
  List<&2, Fl.Val>

def Cell.value(ns: Names, w: Cell) -> Maybe<&2, Fl.Val>:
  match w:
    case Cell{lo, +hi}: Scalar.value(ns, Word.tag(hi), Word.count(hi), lo)

def Cells.values(+ns: Names, ws: Cells()) -> Maybe<&2, Vals()>:
  match ws:
    case Nil{}: Some{Nil{}}
    case Con{w, rest}: Maybe.bind(&2, Fl.Val, Vals(), Cell.value(ns, w), v => Maybe.map(&2, Vals(), Vals(), vs => Con{v, vs}, Cells.values(ns, rest)))

def Cells.halves(ws: Cells(), +hi: U32) -> Cells():
  match ws:
    case Nil{}: Nil{}
    case Con{Cell{a, b}, rest}: Con{Cell{a, hi}, Con{Cell{b, hi}, Cells.halves(rest, hi)}}

type Cut is Data:
  Cut{xs: Cells(), rest: Cells()}

def Cut.add(w: Cell, c: Maybe<&2, Cut>) -> Maybe<&2, Cut>:
  match c:
    case Some{Cut{xs, rest}}: Some{Cut{Con{w, xs}, rest}}
    case None{}: None{}

# the first n words, and the others
def Cells.cut(n: Nat, ws: Cells()) -> Maybe<&2, Cut>:
  match n ws:
    case 0n rest: Some{Cut{Nil{}, rest}}
    case 1n+m Con{w, rest}: Cut.add(w, Cells.cut(m, rest))
    case _ Nil{}: None{}

type Columns is Data:
  Columns{cs: List<&2, Vals()>, rest: Cells()}

def Columns.add(vs: Maybe<&2, Vals()>, c: Maybe<&2, Columns>) -> Maybe<&2, Columns>:
  match vs c:
    case Some{v} Some{Columns{cs, rest}}: Some{Columns{Con{v, cs}, rest}}
    case _ _: None{}

def Columns.next(+ns: Names, whole: Bool, +hi: U32, +n: Nat, c: Maybe<&2, Cut>, more: Cells() -> Maybe<&2, Columns>) -> Maybe<&2, Columns>:
  match whole c:
    case True{} Some{Cut{xs, rest}}: Columns.add(Cells.values(ns, xs), more(rest))
    case False{} Some{Cut{xs, rest}}: Columns.add(Cells.values(ns, List.take(&2, Cell, Cells.halves(xs, hi), n)), more(rest))
    case _ None{}: None{}

# the columns of n values with the words hs in front of them
def Columns.of(+ns: Names, hs: Cells(), +n: Nat, ws: Cells()) -> Maybe<&2, Columns>:
  match hs:
    case Nil{}: Some{Columns{Nil{}, ws}}
    case Con{Cell{+hi, _}, more}:
      +whole = U32.is_eq(hi, 4294967295)
      Columns.next(ns, whole, hi, n, Cells.cut(Bool.pick(Nat, whole, n, Nat.div(1n+n, 2n)), ws), rest => Columns.of(ns, more, n, rest))

def Rows.none(n: Nat) -> Vals():
  match n:
    case 0n: Nil{}
    case 1n+m: Con{Fl.Val.nil{}, Rows.none(m)}

def Column.join(vs: Vals(), rows: Vals()) -> Vals():
  match vs rows:
    case Con{v, a} Con{r, b}: Con{Fl.Val.con{v, r}, Column.join(a, b)}
    case _ _: Nil{}

def Rows.of(cs: List<&2, Vals()>, +n: Nat) -> Vals():
  match cs:
    case Nil{}: Rows.none(n)
    case Con{c, rest}: Column.join(c, Rows.of(rest, n))

def Rows.ctor(+k: List<&2, Word(8n)>, rows: Vals()) -> Vals():
  match rows:
    case Nil{}: Nil{}
    case Con{r, rest}: Con{Fl.Val.ctor{k, r}, Rows.ctor(k, rest)}

type Part is Data:
  Part{v: Fl.Val, rest: Vals()}

def Part.node(a: Fl.Val, b: Maybe<&2, Part>) -> Maybe<&2, Part>:
  match b:
    case Some{Part{y, rest}}: Some{Part{Fl.Node.val(a, y), rest}}
    case None{}: None{}

def Part.next(a: Maybe<&2, Part>, more: Vals() -> Maybe<&2, Part>) -> Maybe<&2, Part>:
  match a:
    case Some{Part{x, rest}}: Part.node(x, more(rest))
    case None{}: None{}

# the array of the first 2^k elements, and the others
def Array.tree(k: Nat, es: Vals()) -> Maybe<&2, Part>:
  match k es:
    case 0n Con{x, rest}: Some{Part{Fl.Val.ctor{Fl.Name.leaf(), Fl.Val.con{x, Fl.Val.nil{}}}, rest}}
    case 0n Nil{}: None{}
    case 1n++p xs: Part.next(Array.tree(p, xs), rest => Array.tree(p, rest))

type Read is Data:
  Read{v: Fl.Val, rest: Cells()}

def Array.read(rest: Cells(), p: Maybe<&2, Part>) -> Maybe<&2, Read>:
  match p:
    case Some{Part{v, _}}: Some{Read{v, rest}}
    case None{}: None{}

# the elements from the columns: the values of the only one, or rows
def Array.made(ns: Names, k: Nat, r: Nat, name: U32, +n: Nat, c: Maybe<&2, Columns>) -> Maybe<&2, Read>:
  match r c:
    case 0n Some{Columns{Con{vs, Nil{}}, rest}}: Array.read(rest, Array.tree(k, vs))
    case 1n+_ Some{Columns{cs, rest}}:
      Maybe.bind(&2, List<&2, Word(8n)>, Read, Names.label(ns, name), s => Array.read(rest, Array.tree(k, Rows.ctor(s, Rows.of(cs, n)))))
    case _ _: None{}

def Array.cut(+ns: Names, k: Nat, r: Nat, name: U32, +n: Nat, c: Maybe<&2, Cut>) -> Maybe<&2, Read>:
  match c:
    case Some{Cut{hs, rest}}: Array.made(ns, k, r, name, n, Columns.of(ns, hs, n, rest))
    case None{}: None{}

# c = k + 32 * r
def Array.of(ns: Names, +c: Nat, name: U32, rest: Cells()) -> Maybe<&2, Read>:
  +k = Nat.mod(c, 32n)
  +r = Nat.div(c, 32n)
  Array.cut(ns, k, r, name, Nt.Flat.size(k), Cells.cut(Nat.max(r, 1n), rest))

# The stack
# ---------

type Item is Data:
  Item.val{v: Fl.Val}
  # stands in an offer for a value that does not go over
  Item.hole{}
  # a call with the values that it needs
  Item.call{t: Pa.Offer}

def Stack() -> Data:
  List<&2, Item>

type Took is Data:
  Took{vs: Fl.Val, hs: List<&2, Nat>, st: Stack()}

# the n things on top as a list. The one on top is the last one, at the level n. holes: whether there may be holes
def Stack.take(+n: Nat, st: Stack(), holes: Bool, vs: Fl.Val, hs: List<&2, Nat>) -> Maybe<&2, Took>:
  match n st holes:
    case 0n rest _: Some{Took{vs, hs, rest}}
    case 1n+m Con{Item.val{v}, rest} +h: Stack.take(m, rest, h, Fl.Val.con{v, vs}, hs)
    case 1n+(+m) Con{Item.hole{}, rest} True{}: Stack.take(m, rest, True{}, Fl.Val.con{Fl.Val.opq{}, vs}, Con{1n+m, hs})
    case _ _ _: None{}

type Got is Data:
  Got{st: Stack(), rest: Cells()}

def Got.val(st: Stack(), rest: Cells(), v: Maybe<&2, Fl.Val>) -> Maybe<&2, Got>:
  Maybe.map(&2, Fl.Val, Got, x => Got{Con{Item.val{x}, st}, rest}, v)

def Got.with(rest: Cells(), f: Fl.Val -> Maybe<&2, Fl.Val>, t: Maybe<&2, Took>) -> Maybe<&2, Got>:
  match t:
    case Some{Took{vs, _, st}}: Got.val(st, rest, f(vs))
    case None{}: None{}

def Got.array(st: Stack(), r: Maybe<&2, Read>) -> Maybe<&2, Got>:
  match r:
    case Some{Read{v, rest}}: Some{Got{Con{Item.val{v}, st}, rest}}
    case None{}: None{}

def Got.offer(f: Maybe<&2, Nt.Fn>, rest: Cells(), t: Maybe<&2, Took>) -> Maybe<&2, Got>:
  match f t:
    case Some{g} Some{Took{vs, hs, st}}: Some{Got{Con{Item.call{Pa.Offer{g, vs, Con{0n, hs}}}, st}, rest}}
    case _ _: None{}

def Pair.made(q: Bk.Quan, vs: Fl.Val) -> Maybe<&2, Fl.Val>:
  match vs:
    case Fl.Val.con{a, Fl.Val.con{b, _}}: Some{Fl.Val.tup{q, a, b}}
    case _: None{}

def List.made(vs: Fl.Val) -> Maybe<&2, Fl.Val>:
  match vs:
    case Fl.Val.con{a, Fl.Val.con{b, _}}: Some{Fl.Val.con{a, b}}
    case _: None{}

# one more word, with this tag and count. kids: the values of the blocks that this one refers to
def Word.read(+ns: Names, kids: Vals(), tag: Nat, n: Nat, +lo: U32, +st: Stack(), +rest: Cells()) -> Maybe<&2, Got>:
  match tag n:
    case 3n 0n: Got.with(rest, vs => Pair.made(Bk.Quan.Q0{}, vs), Stack.take(2n, st, False{}, Fl.Val.nil{}, Nil{}))
    case 4n 0n: Got.with(rest, vs => Pair.made(Bk.Quan.Q1{}, vs), Stack.take(2n, st, False{}, Fl.Val.nil{}, Nil{}))
    case 5n 0n: Got.with(rest, vs => Pair.made(Bk.Quan.Q2{}, vs), Stack.take(2n, st, False{}, Fl.Val.nil{}, Nil{}))
    case 6n 1n+m: Got.with(rest, vs => Maybe.map(&2, List<&2, Word(8n)>, Fl.Val, k => Fl.Val.ctor{k, vs}, Names.label(ns, lo)), Stack.take(1n+m, st, False{}, Fl.Val.nil{}, Nil{}))
    case 10n 1n+m: Got.with(rest, vs => Maybe.map(&2, Nt.Fn, Fl.Val, f => Fl.Val.fun{f, vs}, Names.fn(ns, lo)), Stack.take(1n+m, st, False{}, Fl.Val.nil{}, Nil{}))
    case 11n 1n+m: Got.with(rest, vs => Maybe.map(&2, Nt.Fn, Fl.Val, f => Fl.Val.exp{f, vs}, Names.fn(ns, lo)), Stack.take(1n+m, st, False{}, Fl.Val.nil{}, Nil{}))
    case 13n 0n: Got.with(rest, List.made, Stack.take(2n, st, False{}, Fl.Val.nil{}, Nil{}))
    case 15n m: Got.offer(Names.fn(ns, lo), rest, Stack.take(m, st, True{}, Fl.Val.nil{}, Nil{}))
    case 16n c: Got.array(st, Array.of(ns, c, lo, rest))
    case 17n 0n: Got.val(st, rest, List.get(&2, Fl.Val, kids, U32.to_nat(lo)))
    case 18n 0n: Some{Got{Con{Item.hole{}, st}, rest}}
    case t m: Got.val(st, rest, Scalar.value(ns, t, m, lo))

# its values are values that a program can have
def Item.is_good(i: Item) -> Bool:
  match i:
    case Item.val{v}: Re.Val.is_good(v, Re.Place.value{})
    case Item.hole{}: False{}
    case Item.call{Pa.Offer{_, vs, _}}: Re.Val.is_good(vs, Re.Place.held{})

def Got.end(g: Maybe<&2, Got>) -> Maybe<&2, Item>:
  match g:
    case Some{Got{Con{+i, Nil{}}, Nil{}}}: Bool.pick(Maybe<&2, Item>, Item.is_good(i), Some{i}, None{})
    case _: None{}

# left: one for each word that can still come
def Body.go(left: Cells(), +ns: Names, +kids: Vals(), g: Maybe<&2, Got>) -> Maybe<&2, Item>:
  match left g:
    case Con{_, more} Some{Got{st, Con{Cell{lo, +hi}, rest}}}: Body.go(more, ns, kids, Word.read(ns, kids, Word.tag(hi), Word.count(hi), lo, st, rest))
    case _ end: Got.end(end)

def Body.read(ns: Names, kids: Vals(), ws: Maybe<&2, Cells()>) -> Maybe<&2, Item>:
  match ws:
    case Some{+xs}: Body.go(xs, ns, kids, Some{Got{Nil{}, xs}})
    case None{}: None{}

# what the bytes bs mean: a value or a call. None: nothing
def Body.is(ns: Names, kids: Vals(), bs: T.Bytes()) -> Maybe<&2, Item>:
  Body.read(ns, kids, Cells.of(bs))
