# What a published block means
# ============================
#
# A block is a piece of a heap in 64-bit words, each with its low half first, in the format of shared/word.bend. The word 0 is
# its value. Then come cells and arrays, in any order. Where a word in memory has an address, here it has the place of the cell in bytes, from
# the start of the block. In place of a label or a function it has the number of its name (Names). The bit of one owner is 0.
#
# Two kinds mean something else here: 13 is another block, the one at this place in the edges; 14 is an array.
# An array of 2^k elements starts with k, and in the high half r: 0 for scalars, else how many fields its rows have. With r > 0 a word follows with the
# number of the constructor, and in the high half the flags of a pointer to a row. Then one word for each column: the high half that all values of the
# column have, or 0 when they differ. Then the columns, each up to a full word: only the low halves, or whole words when they differ.

import Base
import ../../Shared/shared.bend as Sd
import ../../Shared/tree.bend as Tr
import ../../Shared/tree_nat.bend as Tn
import ../shared/target.bend as T
import ../shared/word.bend as Tw
import ../../Compiler/Native/impl.bend as Nt
import ../../Compiler/Native/calls.bend as Nc
import ../../Compiler/Flow/impl.bend as Fl
import ../../Book/impl.bend as Bk

# Names
# -----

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

type W64 is Data:
  W64{lo: U32, hi: U32}

def Words.four(a: Word(8n), b: Word(8n), c: Word(8n), d: Word(8n)) -> U32:
  U32.or(Sd.Byte.to_u32(a), U32.or(U32.shln(Sd.Byte.to_u32(b), 8n), U32.or(U32.shln(Sd.Byte.to_u32(c), 16n), U32.shln(Sd.Byte.to_u32(d), 24n))))

def Words.of(bs: T.Bytes()) -> Maybe<&2, List<&2, W64>>:
  match bs:
    case Nil{}: Some{Nil{}}
    case Con{a, Con{b, Con{c, Con{d, Con{e, Con{f, Con{g, Con{h, rest}}}}}}}}:
      Maybe.map(&2, List<&2, W64>, List<&2, W64>, ws => Con{W64{Words.four(a, b, c, d), Words.four(e, f, g, h)}, ws}, Words.of(rest))
    case _: None{}

# n words from the byte lo on
def Words.at(+ws: List<&2, W64>, +lo: U32, +n: Nat) -> Maybe<&2, List<&2, W64>>:
  +xs = List.take(&2, W64, List.drop(&2, W64, ws, U32.to_nat(U32.shrn(lo, 3n))), n)
  Bool.pick(Maybe<&2, List<&2, W64>>, U32.is_eq(U32.and(lo, 7), 0) && Nat.is_eq(List.length(&2, W64, xs), n), Some{xs}, None{})

type Sort is Data:
  Sort.rfl{}
  Sort.opq{}
  Sort.nil{}
  Sort.lab{}
  Sort.pair{q: Bk.Quan}
  Sort.con{}
  Sort.fun{}
  Sort.exp{}
  Sort.edge{}
  Sort.array{}
  Sort.nat{}
  Sort.u32{}
  Sort.word{n: Nat}
  Sort.ctor{n: U32}
  Sort.bad{}

def Sort.large(+k: U32) -> Sort:
  Bool.pick(Sort, U32.is_lt(k, 18), Sort.bad{}, Bool.pick(Sort, U32.is_lt(k, 51), Sort.word{U32.to_nat(U32.sub(k, 18))},
    Bool.pick(Sort, U32.is_lt(k, Tw.Kind.label()) || U32.is_le(16777216, k), Sort.bad{}, Sort.ctor{k})))

def Sort.of(k: U32) -> Sort:
  match k:
    case 2: Sort.rfl{}
    case 3: Sort.opq{}
    case 4: Sort.nil{}
    case 5: Sort.lab{}
    case 6: Sort.pair{Bk.Quan.Q0{}}
    case 7: Sort.pair{Bk.Quan.Q1{}}
    case 8: Sort.pair{Bk.Quan.Q2{}}
    case 9: Sort.con{}
    case 10: Sort.fun{}
    case 11: Sort.exp{}
    case 13: Sort.edge{}
    case 14: Sort.array{}
    case 16: Sort.nat{}
    case 17: Sort.u32{}
    case other: Sort.large(other)

def Sort.high(hi: U32) -> Sort:
  Sort.of(U32.shrn(hi, 7n))

def Flags.of(hi: U32) -> U32:
  U32.and(hi, 127)

# the value v, when its word has these flags
def Val.flagged(v: Fl.Val, want: U32, flags: U32) -> Maybe<&2, Fl.Val>:
  Bool.pick(Maybe<&2, Fl.Val>, U32.is_eq(want, flags), Some{v}, None{})

def Val.bits(+n: Nat, x: U32) -> Fl.Val:
  match x:
    case U32{w}: Fl.Val.word{n, Sd.Word.resize(32n, n, w)}

# a constructor with no fields: with the flag of Data, or one that fits no test
def Ctor.plain(k: List<&2, Word(8n)>, flags: U32) -> Maybe<&2, Fl.Val>:
  match flags:
    case 16: Some{Fl.Val.ctor{k, Fl.Val.nil{}}}
    case 0: Some{Fl.Val.odd{k}}
    case _: None{}

# a value that has no cell
def Scalar.value(+ns: Names, s: Sort, +flags: U32, +lo: U32) -> Maybe<&2, Fl.Val>:
  match s:
    case Sort.rfl{}: Val.flagged(Fl.Val.rfl{}, 16, flags)
    case Sort.opq{}: Val.flagged(Fl.Val.opq{}, 0, flags)
    case Sort.nil{}: Val.flagged(Fl.Val.nil{}, 0, flags)
    case Sort.lab{}: Maybe.bind(&2, List<&2, Word(8n)>, Fl.Val, Names.label(ns, lo), k => Val.flagged(Fl.Val.lab{k}, 16, flags))
    case Sort.fun{}: Maybe.bind(&2, Nt.Fn, Fl.Val, Names.fn(ns, lo), f => Val.flagged(Fl.Val.fun{f, Fl.Val.nil{}}, 0, flags))
    case Sort.exp{}: Maybe.bind(&2, Nt.Fn, Fl.Val, Names.fn(ns, lo), f => Val.flagged(Fl.Val.exp{f, Fl.Val.nil{}}, 0, flags))
    case Sort.nat{}: Val.flagged(Fl.Val.nat{U32.to_nat(lo)}, 16, flags)
    case Sort.u32{}: Val.flagged(Fl.Val.u32{lo}, 16, flags)
    case Sort.word{n}: Val.flagged(Val.bits(n, lo), 16, flags)
    case Sort.ctor{n}: Maybe.bind(&2, List<&2, Word(8n)>, Fl.Val, Names.label(ns, n), k => Ctor.plain(k, flags))
    case _: None{}

# Arrays
# ------

def Vals() -> Data:
  List<&2, Fl.Val>

def Scalar.word(ns: Names, w: W64) -> Maybe<&2, Fl.Val>:
  match w:
    case W64{lo, +hi}: Scalar.value(ns, Sort.high(hi), Flags.of(hi), lo)

def Scalars.whole(+ns: Names, ws: List<&2, W64>) -> Maybe<&2, Vals()>:
  match ws:
    case Nil{}: Some{Nil{}}
    case Con{w, rest}: Maybe.bind(&2, Fl.Val, Vals(), Scalar.word(ns, w), v => Maybe.map(&2, Vals(), Vals(), vs => Con{v, vs}, Scalars.whole(ns, rest)))

def Words.halves(ws: List<&2, W64>, +hi: U32) -> List<&2, W64>:
  match ws:
    case Nil{}: Nil{}
    case Con{W64{a, b}, rest}: Con{W64{a, hi}, Con{W64{b, hi}, Words.halves(rest, hi)}}

# a column of n values, and the words after it
type Column is Data:
  Column{vs: Vals(), rest: List<&2, W64>}

def Column.of(ns: Names, hi: U32, +n: Nat, +ws: List<&2, W64>) -> Maybe<&2, Column>:
  match hi:
    case 0: Maybe.map(&2, Vals(), Column, vs => Column{vs, List.drop(&2, W64, ws, n)}, Scalars.whole(ns, List.take(&2, W64, ws, n)))
    case h:
      +m = Nat.div(1n+n, 2n)
      Maybe.map(&2, Vals(), Column, vs => Column{vs, List.drop(&2, W64, ws, m)}, Scalars.whole(ns, List.take(&2, W64, Words.halves(List.take(&2, W64, ws, m), h), n)))

# the columns with the high halves hs
def Columns.of(+ns: Names, hs: List<&2, W64>, +n: Nat, ws: List<&2, W64>) -> Maybe<&2, List<&2, Vals()>>:
  match hs:
    case Nil{}: Some{Nil{}}
    case Con{W64{hi, 0}, rest}:
      Maybe.bind(&2, Column, List<&2, Vals()>, Column.of(ns, hi, n, ws), c => Columns.next(c, xs => Columns.of(ns, rest, n, xs)))
    case _: None{}

def Columns.next(c: Column, more: List<&2, W64> -> Maybe<&2, List<&2, Vals()>>) -> Maybe<&2, List<&2, Vals()>>:
  match c:
    case Column{vs, rest}: Maybe.map(&2, List<&2, Vals()>, List<&2, Vals()>, cs => Con{vs, cs}, more(rest))

# the lists of the fields of n rows, from their columns
def Column.zip(vs: Vals(), rows: Vals()) -> Vals():
  match vs rows:
    case Con{v, a} Con{r, b}: Con{Fl.Val.con{v, r}, Column.zip(a, b)}
    case _ _: Nil{}

def Rows.none(n: Nat) -> Vals():
  match n:
    case 0n: Nil{}
    case 1n+m: Con{Fl.Val.nil{}, Rows.none(m)}

def Rows.of(cs: List<&2, Vals()>, +n: Nat) -> Vals():
  match cs:
    case Nil{}: Rows.none(n)
    case Con{c, rest}: Column.zip(c, Rows.of(rest, n))

def Rows.ctor(+k: List<&2, Word(8n)>, rows: Vals()) -> Vals():
  match rows:
    case Nil{}: Nil{}
    case Con{r, rest}: Con{Fl.Val.ctor{k, r}, Rows.ctor(k, rest)}

type Part is Data:
  Part{v: Fl.Val, rest: Vals()}

def Part.value(p: Part) -> Fl.Val:
  match p:
    case Part{v, _}: v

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

def Array.value(k: Nat, es: Vals()) -> Maybe<&2, Fl.Val>:
  Maybe.map(&2, Part, Fl.Val, p => Part.value(p), Array.tree(k, es))

def Vals.first(cs: List<&2, Vals()>) -> Vals():
  match cs:
    case Con{c, _}: c
    case Nil{}: Nil{}

def Array.scalars(+ns: Names, +k: Nat, +ws: List<&2, W64>) -> Maybe<&2, Fl.Val>:
  Maybe.bind(&2, List<&2, Vals()>, Fl.Val, Columns.of(ns, List.take(&2, W64, ws, 1n), Nt.Flat.size(k), List.drop(&2, W64, ws, 1n)), cs => Array.value(k, Vals.first(cs)))

def Array.rows(+ns: Names, +k: Nat, +r: Nat, ws: List<&2, W64>) -> Maybe<&2, Fl.Val>:
  match ws:
    case Con{W64{n, flags}, +rest}:
      Bool.pick(Maybe<&2, Fl.Val>, Nat.is_lt(r, 16n) && U32.is_eq(flags, Tw.Ptr.flags(True{}, r)),
        Maybe.bind(&2, List<&2, Word(8n)>, Fl.Val, Names.label(ns, n), name =>
          Maybe.bind(&2, List<&2, Vals()>, Fl.Val, Columns.of(ns, List.take(&2, W64, rest, r), Nt.Flat.size(k), List.drop(&2, W64, rest, r)),
            cs => Array.value(k, Rows.ctor(name, Rows.of(cs, Nt.Flat.size(k)))))), None{})
    case Nil{}: None{}

def Array.at(ns: Names, ws: List<&2, W64>) -> Maybe<&2, Fl.Val>:
  match ws:
    case Con{W64{k, 0}, rest}: Array.scalars(ns, U32.to_nat(k), rest)
    case Con{W64{k, r}, rest}: Array.rows(ns, U32.to_nat(k), U32.to_nat(r), rest)
    case Nil{}: None{}

# Cells
# -----

# a word that has a cell. The flag of Data must be right, since the reader keeps it
def Val.held(+v: Fl.Val, n: Nat, flags: U32) -> Maybe<&2, Fl.Val>:
  Val.flagged(v, Tw.Ptr.flags(Fl.Val.is_data(v), n), flags)

def Vals.list(vs: Vals()) -> Fl.Val:
  match vs:
    case Nil{}: Fl.Val.nil{}
    case Con{v, rest}: Fl.Val.con{v, Vals.list(rest)}

def Cell.pair(q: Bk.Quan, vs: Vals(), flags: U32) -> Maybe<&2, Fl.Val>:
  match vs:
    case Con{a, Con{b, Nil{}}}: Val.held(Fl.Val.tup{q, a, b}, 2n, flags)
    case _: None{}

# a list of two values or more. Its tail is such a list, or the last value itself
def List.tail(a: Fl.Val, b: Fl.Val) -> Maybe<&2, Fl.Val>:
  match b:
    case Fl.Val.nil{}: None{}
    case Fl.Val.con{x, y}: Some{Fl.Val.con{a, Fl.Val.con{x, y}}}
    case v: Some{Fl.Val.con{a, Fl.Val.con{v, Fl.Val.nil{}}}}

def Cell.list(vs: Vals(), flags: U32) -> Maybe<&2, Fl.Val>:
  match vs:
    case Con{a, Con{b, Nil{}}}: Maybe.bind(&2, Fl.Val, Fl.Val, List.tail(a, b), v => Val.flagged(v, Tw.Ptr.flags(False{}, 2n), flags))
    case _: None{}

# how many words the cell of a function has, from its first word
def Head.size(hi: U32) -> Nat:
  U32.to_nat(U32.shrn(hi, 13n))

def Head.fn(ns: Names, w: W64) -> Maybe<&2, Nt.Fn>:
  match w:
    case W64{lo, +hi}: Bool.pick(Maybe<&2, Nt.Fn>, U32.is_eq(hi, Tw.High.hdr(Head.size(hi))) && Nat.is_lt(1n, Head.size(hi)), Names.fn(ns, lo), None{})

def Head.words(ws: Maybe<&2, List<&2, W64>>) -> Nat:
  match ws:
    case Some{Con{W64{_, hi}, _}}: Head.size(hi)
    case _: 0n

# the cell at lo that starts with a head
def Words.headed(+ws: List<&2, W64>, +lo: U32) -> Maybe<&2, List<&2, W64>>:
  Words.at(ws, lo, Head.words(Words.at(ws, lo, 1n)))

type Held is Data:
  Held{f: Nt.Fn, vs: Vals()}

def Held.of(ns: Names, ws: Maybe<&2, List<&2, W64>>, all: List<&2, W64> -> Maybe<&2, Vals()>) -> Maybe<&2, Held>:
  match ws:
    case Some{Con{h, rest}}: Maybe.bind(&2, Nt.Fn, Held, Head.fn(ns, h), f => Maybe.map(&2, Vals(), Held, vs => Held{f, vs}, all(rest)))
    case _: None{}

def Held.value(exp: Bool, flags: U32, h: Held) -> Maybe<&2, Fl.Val>:
  match exp h:
    case True{} Held{f, vs}: Val.flagged(Fl.Val.exp{f, Vals.list(vs)}, Tw.Flag.ptr(), flags)
    case False{} Held{f, vs}: Val.flagged(Fl.Val.fun{f, Vals.list(vs)}, Tw.Flag.ptr(), flags)

# the value of a word that has a cell, or that is another block. all: the values of some words
def Sort.value(+ns: Names, kids: Vals(), +ws: List<&2, W64>, s: Sort, +flags: U32, +lo: U32, all: List<&2, W64> -> Maybe<&2, Vals()>) -> Maybe<&2, Fl.Val>:
  match s:
    case Sort.edge{}: Maybe.bind(&2, Fl.Val, Fl.Val, List.get(&2, Fl.Val, kids, U32.to_nat(lo)), v => Val.flagged(v, 0, flags))
    case Sort.array{}: Maybe.bind(&2, Fl.Val, Fl.Val, Maybe.bind(&2, List<&2, W64>, Fl.Val, Words.at(ws, lo, 1n), _ => Array.at(ns, List.drop(&2, W64, ws, U32.to_nat(U32.shrn(lo, 3n))))),
      v => Val.flagged(v, 16, flags))
    case Sort.pair{q}: Maybe.bind(&2, Vals(), Fl.Val, Maybe.bind(&2, List<&2, W64>, Vals(), Words.at(ws, lo, 2n), all), vs => Cell.pair(q, vs, flags))
    case Sort.con{}: Maybe.bind(&2, Vals(), Fl.Val, Maybe.bind(&2, List<&2, W64>, Vals(), Words.at(ws, lo, 2n), all), vs => Cell.list(vs, flags))
    case Sort.fun{}: Maybe.bind(&2, Held, Fl.Val, Held.of(ns, Words.headed(ws, lo), all), h => Held.value(False{}, flags, h))
    case Sort.exp{}: Maybe.bind(&2, Held, Fl.Val, Held.of(ns, Words.headed(ws, lo), all), h => Held.value(True{}, flags, h))
    case Sort.ctor{n}:
      +r = U32.to_nat(U32.and(flags, 15))
      Maybe.bind(&2, List<&2, Word(8n)>, Fl.Val, Bool.pick(Maybe<&2, List<&2, Word(8n)>>, Nat.is_eq(r, 0n), None{}, Names.label(ns, n)), k =>
        Maybe.bind(&2, Vals(), Fl.Val, Maybe.bind(&2, List<&2, W64>, Vals(), Words.at(ws, lo, r), all), vs => Val.held(Fl.Val.ctor{k, Vals.list(vs)}, r, flags)))
    case _: None{}

def Sort.is_far(s: Sort, flags: U32) -> Bool:
  match s:
    case Sort.edge{}: True{}
    case Sort.array{}: True{}
    case _: Bool.not(U32.is_eq(U32.and(flags, 32), 0))

def Vals.next(v: Maybe<&2, Fl.Val>, vs: Maybe<&2, Vals()>) -> Maybe<&2, Vals()>:
  match v vs:
    case Some{x} Some{xs}: Some{Con{x, xs}}
    case _ _: None{}

def Word.value(far: Bool, +ns: Names, kids: Vals(), ws: List<&2, W64>, lo: U32, +hi: U32, all: List<&2, W64> -> Maybe<&2, Vals()>) -> Maybe<&2, Fl.Val>:
  match far:
    case True{}: Sort.value(ns, kids, ws, Sort.high(hi), Flags.of(hi), lo, all)
    case False{}: Scalar.value(ns, Sort.high(hi), Flags.of(hi), lo)

def W64.value(ns: Names, kids: Vals(), ws: List<&2, W64>, w: W64, all: List<&2, W64> -> Maybe<&2, Vals()>) -> Maybe<&2, Fl.Val>:
  match w:
    case W64{lo, +hi}: Word.value(Sort.is_far(Sort.high(hi), Flags.of(hi)), ns, kids, ws, lo, hi, all)

# the values of the words xs, all. deep: how many cells may lie below each other
def Words.values(deep: Nat, +ns: Names, +kids: Vals(), +ws: List<&2, W64>, xs: List<&2, W64>) -> Maybe<&2, Vals()>:
  match deep:
    case 0n: None{}
    case 1n++d: Words.each(ns, kids, ws, xs, ys => Words.values(d, ns, kids, ws, ys))

def Words.each(+ns: Names, +kids: Vals(), +ws: List<&2, W64>, xs: List<&2, W64>, +all: List<&2, W64> -> Maybe<&2, Vals()>) -> Maybe<&2, Vals()>:
  match xs:
    case Nil{}: Some{Nil{}}
    case Con{x, rest}: Vals.next(W64.value(ns, kids, ws, x, all), Words.each(ns, kids, ws, rest, all))
