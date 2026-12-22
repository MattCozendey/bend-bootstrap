import Base
import ../../Shared/shared.bend as Sd
import ../shared/leb.bend as Lb
import ../Names/impl.bend as Nm
import ../Native/impl.bend as Nt
import ../Runtime/impl.bend as Rt
import ../Emit/impl.bend as Em

# Linker
# ======
#
# The module of a program, from the code of its functions: those of the
# runtime, the start function, the two exports, then those of the defs. The
# defs come in the order of a trie of names, so the module depends on what they
# are and not on the order in which they were compiled. The functions of a def
# have successive numbers, and each label of the program has one, also in the
# order of names.

# add a byte
def Put(b: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Con{Sd.Byte.from_u32(b), r}

# the bytes bs, then r
def Puts(bs: List<&2, U32>, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match bs:
    case Nil{}:
      r
    case Con{b, rest}:
      Put(b, Puts(rest, r))

def Uleb(x: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Lb.Leb.unsigned(~Word(8n), ~Put, x, r)

def Sleb(hi: U32, lo: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Lb.Leb.signed(~Word(8n), ~Put, hi, lo, r)

# Numbers
# -------

# the number of the name k
def Numbers.get(k: List<&2, Word(8n)>, t: Nm.Trie<U32>) -> U32:
  Maybe.default(&2, U32, Nm.Trie.get(U32, k, t), 0)

# a trie of numbers and the next number
type Numbered is Data:
  Numbered{t: Nm.Trie<U32>, n: U32}

def Numbered.node(v: Maybe<&2, U32>, lo: Nm.Trie<U32>, r: Numbered) -> Numbered:
  match r:
    case Numbered{hi, n}:
      Numbered{Nm.Trie.node{v, lo, hi}, n}

def Numbered.then(r: Numbered, v: Maybe<&2, U32>, next: U32 -> Numbered) -> Numbered:
  match r:
    case Numbered{lo, n}:
      Numbered.node(v, lo, next(n))

# number the names of t from n on, in order: a name with the value v takes
# size(v) numbers
def Numbers.of(~V: Data, ~size: V -> U32, t: Nm.Trie<V>, +n: U32) -> Numbered:
  match t:
    case Nm.Trie.empty{}:
      Numbered{Nm.Trie.empty{}, n}
    case Nm.Trie.node{Some{v}, lo, hi}:
      Numbered.then(Numbers.of(~V, ~size, lo, U32.add(n, size(v))), Some{n}, m => Numbers.of(~V, ~size, hi, m))
    case Nm.Trie.node{None{}, lo, hi}:
      Numbered.then(Numbers.of(~V, ~size, lo, n), None{}, m => Numbers.of(~V, ~size, hi, m))

# Labels
# ------

def Labels.add(k: List<&2, Word(8n)>, t: Nm.Trie<U32>) -> Nm.Trie<U32>:
  Nm.Trie.set(U32, k, Some{0}, t)

# t with the labels that the pieces ps name
def Pieces.labels(ps: List<&2, Em.Piece>, t: Nm.Trie<U32>) -> Nm.Trie<U32>:
  match ps:
    case Nil{}:
      t
    case Con{Em.Piece.kind{k}, rest}:
      Pieces.labels(rest, Labels.add(k, t))
    case Con{Em.Piece.ctor{k, _, _}, rest}:
      Pieces.labels(rest, Labels.add(k, t))
    case Con{Em.Piece.lab{k}, rest}:
      Pieces.labels(rest, Labels.add(k, t))
    case Con{_, rest}:
      Pieces.labels(rest, t)

def Bodies.labels(bs: List<&2, Em.Body>, t: Nm.Trie<U32>) -> Nm.Trie<U32>:
  match bs:
    case Nil{}:
      t
    case Con{Em.Body{_, _, ps}, rest}:
      Bodies.labels(rest, Pieces.labels(ps, t))

# Code
# ----

# the numbers of the program: the first function of each def, and each label
type Table is Data:
  Table{fns: Nm.Trie<U32>, labs: Nm.Trie<U32>}

def Table.fn(t: Table, f: Nt.Fn) -> U32:
  match t f:
    case Table{fns, _} Nt.Fn.def{k, u}:
      U32.add(Numbers.get(k, fns), U32.from_nat(u))
    case _ Nt.Fn.rt{u}:
      U32.from_nat(u)

def Table.lab(t: Table, k: List<&2, Word(8n)>) -> U32:
  match t:
    case Table{_, labs}:
      Numbers.get(k, labs)

# the LEB128 of x in 4 bytes, for x < 2^27
def Four(+x: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Puts([Lb.Leb.more(x), Lb.Leb.more(U32.shrn(x, 7n)), Lb.Leb.more(U32.shrn(x, 14n)), U32.shrn(x, 21n)], r)

def Sign.byte(is_neg: Bool) -> U32:
  match is_neg:
    case False{}:
      0
    case True{}:
      127

# the signed LEB128 of a number of 64 bits, in n bytes and one more, which
# holds the sign
def Ten(n: Nat, +hi: U32, +lo: U32, is_neg: Bool, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      Put(Sign.byte(is_neg), r)
    case 1n+p:
      Put(Lb.Leb.more(lo), Ten(p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo), is_neg, r))

# the bytes of ps, then r
def Pieces.link(ps: List<&2, Em.Piece>, +t: Table, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match ps:
    case Nil{}:
      r
    case Con{Em.Piece.byte{b}, rest}:
      Put(b, Pieces.link(rest, t, r))
    case Con{Em.Piece.fn{f}, rest}:
      Four(Table.fn(t, f), Pieces.link(rest, t, r))
    case Con{Em.Piece.kind{k}, rest}:
      Four(Table.lab(t, k), Pieces.link(rest, t, r))
    case Con{Em.Piece.ctor{k, flags, lo}, rest}:
      +hi = Em.Hi(Table.lab(t, k), flags)
      Ten(9n, hi, lo, U32.is_ge(hi, 2147483648), Pieces.link(rest, t, r))
    case Con{Em.Piece.lab{k}, rest}:
      Sleb(Em.Hi(Em.Kind.lab(), Em.Flag.data()), Table.lab(t, k), Pieces.link(rest, t, r))
    case Con{Em.Piece.ref{hi, f}, rest}:
      Sleb(hi, Table.fn(t, f), Pieces.link(rest, t, r))

# Objects
# -------

# where functions come from
type Home is Data:
  # the def k
  Home.def{k: List<&2, Word(8n)>}
  # the compiler itself
  Home.rt{}

# the functions that come from one place: how many, how many bytes they take
# with their sizes, and what they are
type Obj is Data:
  Obj{h: Home, n: U32, size: U32, bs: List<&2, Em.Body>}

def Uleb.size(x: U32) -> U32:
  U32.from_nat(List.length(&2, Word(8n), Uleb(x, Nil{})))

def Obj.with(b: Em.Body, r: Obj) -> Obj:
  match b r:
    case Em.Body{n, +size, ps} Obj{h, m, all, bs}:
      Obj{h, U32.inc(m), U32.add(U32.add(size, Uleb.size(size)), all), Con{Em.Body{n, size, ps}, bs}}

def Obj.of(fs: List<&2, Nt.Fun>, h: Home) -> Obj:
  match fs:
    case Nil{}:
      Obj{h, 0, 0, Nil{}}
    case Con{f, rest}:
      Obj.with(Em.Fun.put(f), Obj.of(rest, h))

def Obj.home(u: Obj) -> Home:
  match u:
    case Obj{h, _, _, _}:
      h

def Obj.count(u: Obj) -> U32:
  match u:
    case Obj{_, n, _, _}:
      n

def Obj.bodies(u: Obj) -> List<&2, Em.Body>:
  match u:
    case Obj{_, _, _, bs}:
      bs

def Obj.size(u: Obj) -> U32:
  match u:
    case Obj{_, _, size, _}:
      size

def Objs.size(us: List<&2, Obj>, r: U32) -> U32:
  match us:
    case Nil{}:
      r
    case Con{u, rest}:
      Objs.size(rest, U32.add(Obj.size(u), r))

def Objs.count(us: List<&2, Obj>, r: U32) -> U32:
  match us:
    case Nil{}:
      r
    case Con{u, rest}:
      Objs.count(rest, U32.add(Obj.count(u), r))

def Objs.labels(us: List<&2, Obj>, t: Nm.Trie<U32>) -> Nm.Trie<U32>:
  match us:
    case Nil{}:
      t
    case Con{u, rest}:
      Objs.labels(rest, Bodies.labels(Obj.bodies(u), t))

# the values of t in order, then r
def Trie.values(-V: Data, t: Nm.Trie<V>, r: List<&2, V>) -> List<&2, V>:
  match t:
    case Nm.Trie.empty{}:
      r
    case Nm.Trie.node{Some{v}, lo, hi}:
      Con{v, Trie.values(V, lo, Trie.values(V, hi, r))}
    case Nm.Trie.node{None{}, lo, hi}:
      Trie.values(V, lo, Trie.values(V, hi, r))

# the most words that a function takes
def Bodies.words(bs: List<&2, Em.Body>, r: Nat) -> Nat:
  match bs:
    case Nil{}:
      r
    case Con{Em.Body{n, _, _}, rest}:
      Bodies.words(rest, Nat.max(n, r))

def Objs.words(us: List<&2, Obj>, r: Nat) -> Nat:
  match us:
    case Nil{}:
      r
    case Con{u, rest}:
      Objs.words(rest, Bodies.words(Obj.bodies(u), r))

# Sections
# --------

# the section of the number id with the content c, then r
def Section(id: U32, +c: List<&2, Word(8n)>, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Put(id, Uleb(U32.from_nat(List.length(&2, Word(8n), c)), List.append(&2, Word(8n), c, r)))

# n times the byte b, then r
def Puts.times(n: Nat, +b: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      r
    case 1n+p:
      Put(b, Puts.times(p, b, r))

# the types of the functions that take from i up to i + n words, less one
def Types.words(n: Nat, +i: Nat, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      r
    case 1n+p:
      Put(96, Uleb(U32.from_nat(i), Puts.times(i, 126, Puts([1, 126], Types.words(p, 1n+i, r)))))

# the types: those of alloc and run, then one for each number of words, of
# which n is the most
def Types.content(+n: Nat) -> List<&2, Word(8n)>:
  Uleb(U32.add(3, U32.from_nat(n)), Puts([96, 1, 127, 1, 127, 96, 2, 127, 127, 1, 127], Types.words(1n+n, 0n, Nil{})))

def Bodies.types(bs: List<&2, Em.Body>, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match bs:
    case Nil{}:
      r
    case Con{Em.Body{n, _, _}, rest}:
      Uleb(Em.Type.words(n), Bodies.types(rest, r))

def Objs.types(us: List<&2, Obj>, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match us:
    case Nil{}:
      r
    case Con{u, rest}:
      Bodies.types(Obj.bodies(u), Objs.types(rest, r))

# a register that starts with the word w
def Global(w: Nt.Wd, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Puts([126, 1], Pieces.link(Em.Wd.put(w, Nil{}), Table{Nm.Trie.empty{}, Nm.Trie.empty{}}, Put(11, r)))

def Global.adr(a: Nat, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Global(Nt.Wd.adr{a}, r)

# the registers, in the order of their numbers
def Globals.content() -> List<&2, Word(8n)>:
  Put(8, Global.adr(Rt.Nursery.start(), Global.adr(Rt.Nursery.lim(), Global.adr(0n, Global.adr(0n, Global.adr(Rt.Old.start(),
    Global.adr(Nat.add(Rt.Old.slack(), Rt.Old.start()), Global.adr(Nat.mul(Rt.Start.pages(), Nt.Page.words()), Global(Nt.Wd.nil{}, Nil{})))))))))

# memory, alloc and run, the functions n and n + 1
def Exports.content(+n: U32) -> List<&2, Word(8n)>:
  Puts([3, 6, 109, 101, 109, 111, 114, 121, 2, 0, 5, 97, 108, 108, 111, 99, 0], Uleb(n, Puts([3, 114, 117, 110, 0], Uleb(U32.inc(n), Nil{}))))

# the numbers from i on, n of them
def Counts(n: Nat, +i: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      r
    case 1n+p:
      Uleb(i, Counts(p, U32.inc(i), r))

# Names
# -----
#
# The last section is the custom section "name", which engines and their tools
# read (WASM spec, appendix 7.4.1). It gives each function a name that says where
# it comes from: the function 3 of the def k is k:3, and one of the compiler's
# own is rt(3). A def can have any name, but the last byte tells the two apart: a
# digit, or not.

def Digits.next.if(nine: Bool, d: U32, rest: List<&2, U32>, more: Unit -> List<&2, U32>) -> List<&2, U32>:
  match nine:
    case True{}:
      Con{48, more(Unit{})}
    case False{}:
      Con{U32.inc(d), rest}

# the number after ds; a number is the list of its decimal digits in ASCII, the
# lowest one first
def Digits.next(ds: List<&2, U32>) -> List<&2, U32>:
  match ds:
    case Nil{}:
      [49]
    case Con{+d, +rest}:
      Digits.next.if(U32.is_eq(d, 57), d, rest, u => Digits.next(rest))

# the number ds as one reads it, then r
def Digits.put(ds: List<&2, U32>, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match ds:
    case Nil{}:
      r
    case Con{d, rest}:
      Digits.put(rest, Put(d, r))

def Digits.size(ds: List<&2, U32>, m: U32) -> U32:
  match ds:
    case Nil{}:
      m
    case Con{_, rest}:
      Digits.size(rest, U32.inc(m))

# the names of n functions of the def k: from the function ds of k on, which is
# the function i of the module. m: how many bytes k has, and one more
def Names.def(n: Nat, +k: List<&2, Word(8n)>, +m: U32, +ds: List<&2, U32>, +i: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      r
    case 1n+p:
      Uleb(i, Uleb(Digits.size(ds, m), List.append(&2, Word(8n), k, Put(58, Digits.put(ds, Names.def(p, k, m, Digits.next(ds), U32.inc(i), r))))))

# the names of n functions of the compiler: from the function i of the module on,
# whose digits are ds
def Names.rt(n: Nat, +ds: List<&2, U32>, +i: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      r
    case 1n+p:
      Uleb(i, Uleb(Digits.size(ds, 4), Puts([114, 116, 40], Digits.put(ds, Put(41, Names.rt(p, Digits.next(ds), U32.inc(i), r))))))

# the names of the functions of us, from the function i of the module on
def Objs.names(us: List<&2, Obj>, +i: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match us:
    case Nil{}:
      r
    case Con{Obj{Home.def{+k}, +n, _, _}, rest}:
      Names.def(U32.to_nat(n), k, U32.inc(U32.from_nat(List.length(&2, Word(8n), k))), [48], i, Objs.names(rest, U32.add(i, n), r))
    case Con{Obj{Home.rt{}, +n, _, _}, rest}:
      Names.rt(U32.to_nat(n), [48], i, Objs.names(rest, U32.add(i, n), r))

# a section with the content c, at the end
def Section.last(id: U32, +c: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Put(id, Uleb(U32.from_nat(List.length(&2, Word(8n), c)), c))

# the names of the n functions of the module: m of the compiler, then those of us
def Names.section(us: List<&2, Obj>, +m: U32, n: U32) -> List<&2, Word(8n)>:
  Section.last(0, Puts([4, 110, 97, 109, 101], Section.last(1, Uleb(n, Names.rt(U32.to_nat(m), [48], 0, Objs.names(us, m, Nil{}))))))

# Module
# ------

# the code of alloc and run: they call the functions of the runtime with 64-bit
# words
def Export.alloc() -> List<&2, Em.Piece>:
  Em.Bytes([11, 0, 32, 0, 173, 16], Con{Em.Piece.fn{Nt.Fn.rt{Rt.Rt.alloc()}}, Em.Bytes([167, 11], Nil{})})

def Export.run() -> List<&2, Em.Piece>:
  Em.Bytes([14, 0, 32, 0, 173, 32, 1, 173, 16], Con{Em.Piece.fn{Nt.Fn.rt{Rt.Rt.run()}}, Em.Bytes([167, 11], Nil{})})

def Bodies.link(bs: List<&2, Em.Body>, +t: Table, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match bs:
    case Nil{}:
      r
    case Con{Em.Body{_, size, ps}, rest}:
      Uleb(size, Pieces.link(ps, t, Bodies.link(rest, t, r)))

def Objs.link(us: List<&2, Obj>, +t: Table, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match us:
    case Nil{}:
      r
    case Con{u, rest}:
      Bodies.link(Obj.bodies(u), t, Objs.link(rest, t, r))

def Numbered.trie(r: Numbered) -> Nm.Trie<U32>:
  match r:
    case Numbered{t, _}:
      t

def Label.size(n: U32) -> U32:
  1

# the module of the objects us, whose first functions have the numbers in t, and
# of the runtime rt with the start function; m: how many functions these are,
# and alloc and run come after them; n: how many there are in all
def Module.of(+rt: Obj, +us: List<&2, Obj>, +t: Table, +m: U32, +n: U32) -> List<&2, Word(8n)>:
  +words = Objs.words(us, Bodies.words(Obj.bodies(rt), 0n))
  Puts([0, 97, 115, 109, 1, 0, 0, 0],
    Section(1, Types.content(words),
    Section(3, Uleb(n, Bodies.types(Obj.bodies(rt), Puts([0, 1], Objs.types(us, Nil{})))),
    Section(4, Puts([1, 112, 0], Uleb(n, Nil{})),
    Section(5, Puts([1, 0], Uleb(U32.from_nat(Rt.Start.pages()), Nil{})),
    Section(6, Globals.content(),
    Section(7, Exports.content(m),
    Section(9, Puts([1, 0, 65, 0, 11], Uleb(n, Counts(U32.to_nat(n), 0, Nil{}))),
    Put(10, Uleb(U32.add(U32.add(Uleb.size(n), 27), Objs.size(us, Obj.size(rt))),
      Uleb(n, Bodies.link(Obj.bodies(rt), t, Pieces.link(Export.alloc(), t, Pieces.link(Export.run(), t, Objs.link(us, t,
    Names.section(us, U32.add(m, 2), n))))))))))))))))

# the module of the objects of the defs of a program and of its start function
def Module.link(+objs: Nm.Trie<Obj>, start: List<&2, Nt.Fun>) -> List<&2, Word(8n)>:
  +rt = Obj.of(List.append(&2, Nt.Fun, Rt.Runtime.funs(), start), Home.rt{})
  +us = Trie.values(Obj, objs, Nil{})
  +m = Obj.count(rt)
  +labels = Objs.labels(us, Bodies.labels(Obj.bodies(rt), Nm.Trie.empty{}))
  Module.of(rt, us, Table{Numbered.trie(Numbers.of(~Obj, ~Obj.count, objs, U32.add(m, 2))), Numbered.trie(Numbers.of(~U32, ~Label.size, labels, Em.Kind.label()))},
    m, U32.add(U32.add(m, 2), Objs.count(us, 0)))
