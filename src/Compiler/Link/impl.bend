import Base
import ../../Shared/shared.bend as Sd
import ../shared/leb.bend as Lb
import ../Names/impl.bend as Nm
import ../Native/impl.bend as Nt
import ../Emit/impl.bend as Em
import ../Runtime/impl.bend as Rt
import ../Object/impl.bend as Ob

# Linker
# ======
#
# The module of a program, from its objects. A linker takes them one by one and
# gives numbers to their functions and labels, so the module depends on the order
# in which they come. Then it writes the bytes, the last one first: a list grows at
# its front.
#
# The first object is that of the runtime. It ends with the functions that start
# the program, and the two exports.

# Bytes
# -----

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

def Uleb.nat(n: Nat, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Uleb(U32.from_nat(n), r)

def Sleb(hi: U32, lo: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Lb.Leb.signed(~Word(8n), ~Put, hi, lo, r)

# the four bytes in w, the lowest one first
def Four(+w: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Put(w, Put(U32.shrn(w, 8n), Put(U32.shrn(w, 16n), Put(U32.shrn(w, 24n), r))))

# the LEB128 of x in 4 bytes, for x < 2^27
def Leb4(+x: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Put(Lb.Leb.more(x), Put(Lb.Leb.more(U32.shrn(x, 7n)), Put(Lb.Leb.more(U32.shrn(x, 14n)), Put(U32.shrn(x, 21n), r))))

def Sign.byte(is_neg: Bool) -> U32:
  match is_neg:
    case False{}:
      0
    case True{}:
      127

# the signed LEB128 of a number of 64 bits, in n bytes and one more, which
# holds the sign
def Leb10(n: Nat, +hi: U32, +lo: U32, is_neg: Bool, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      Put(Sign.byte(is_neg), r)
    case 1n+p:
      Put(Lb.Leb.more(lo), Leb10(p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo), is_neg, r))

# Numbers
# -------

# numbers of names, and the next number
type Numbers is Data:
  Numbers{t: Nm.Trie<Nat>, n: Nat}

def Numbers.new(has: Maybe<&2, Nat>, +h: U32, k: List<&2, Word(8n)>, r: Numbers) -> Numbers:
  match has r:
    case Some{_} r0:
      r0
    case None{} Numbers{t, +n}:
      Numbers{Nm.Trie.put(Nat, t, h, h, k, Some{n}), 1n+n}

# r with a number for the name k, whose hash is h
def Numbers.name(+h: U32, +k: List<&2, Word(8n)>, r: Numbers) -> Numbers:
  match r:
    case Numbers{+t, n}:
      Numbers.new(Nm.Trie.find(Nat, t, h, h, k), h, k, Numbers{t, n})

# r with a number for each name of t
def Numbers.add(t: Nm.Trie<Ob.Place>, r: Numbers) -> Numbers:
  match t:
    case Nm.Trie.empty{}:
      r
    case Nm.Trie.node{h, k, _, lo, hi}:
      Numbers.add(hi, Numbers.add(lo, Numbers.name(h, k, r)))

# the number of the first function of each set of each def
type Firsts is Data:
  Firsts{cs: Nm.Trie<Nat>, vs: Nm.Trie<Nat>, ts: Nm.Trie<Nat>}

def Firsts.set(h: Nt.Home, n: Nat, r: Firsts) -> Firsts:
  match h r:
    case Nt.Home.def{Nt.Side.call{}, k} Firsts{cs, vs, ts}:
      Firsts{Nm.Trie.set(Nat, k, Some{n}, cs), vs, ts}
    case Nt.Home.def{Nt.Side.value{}, k} Firsts{cs, vs, ts}:
      Firsts{cs, Nm.Trie.set(Nat, k, Some{n}, vs), ts}
    case Nt.Home.def{Nt.Side.tree{}, k} Firsts{cs, vs, ts}:
      Firsts{cs, vs, Nm.Trie.set(Nat, k, Some{n}, ts)}
    case Nt.Home.rt{} r0:
      r0

def Firsts.side(s: Nt.Side, r: Firsts) -> Nm.Trie<Nat>:
  match s r:
    case Nt.Side.call{} Firsts{cs, _, _}:
      cs
    case Nt.Side.value{} Firsts{_, vs, _}:
      vs
    case Nt.Side.tree{} Firsts{_, _, ts}:
      ts

def Firsts.has(h: Nt.Home, r: Firsts) -> Bool:
  match h:
    case Nt.Home.def{s, k}:
      Maybe.is_some(&2, Nat, Nm.Trie.get(Nat, k, Firsts.side(s, r)))
    case Nt.Home.rt{}:
      True{}

# the numbers of the names of a table, by their places
type Row is Data:
  Row.none{}
  Row.node{n: Nat, lo: Row, hi: Row}

def Table.row(t: Nm.Trie<Ob.Place>, +ns: Nm.Trie<Nat>) -> Row:
  match t:
    case Nm.Trie.empty{}:
      Row.none{}
    case Nm.Trie.node{+h, k, _, lo, hi}:
      Row.node{Maybe.default(&2, Nat, Nm.Trie.find(Nat, ns, h, h, k), 0n), Table.row(lo, ns), Table.row(hi, ns)}

def Row.at(p: Ob.Place, r: Row) -> Nat:
  match p r:
    case Ob.Place.here{} Row.node{n, _, _}:
      n
    case Ob.Place.lo{q} Row.node{_, lo, _}:
      Row.at(q, lo)
    case Ob.Place.hi{q} Row.node{_, _, hi}:
      Row.at(q, hi)
    case _ _:
      0n

# Linker
# ------

# an object, where it comes from, and the number of its first function
type Placed is Data:
  Placed{h: Nt.Home, i: Nat, o: Ob.Obj}

type Linker is Data:
  Linker{
    # the objects, the last one first
    os: List<&2, Placed>,
    fs: Firsts,
    # the kinds of the labels
    ls: Numbers,
    # how many functions there are, and how many bytes of code
    n: Nat, size: Nat}

# l with the object o, which comes from h
def Linker.add(l: Linker, +h: Nt.Home, o: Ob.Obj) -> Linker:
  match l o:
    case Linker{os, fs, ls, +n, size} Ob.Obj{+m, +more, bs, Ob.Tables{+t, cs, vs, ts}}:
      Linker{Con{Placed{h, n, Ob.Obj{m, more, bs, Ob.Tables{t, cs, vs, ts}}}, os}, Firsts.set(h, n, fs), Numbers.add(t, ls), Nat.add(m, n), Nat.add(more, size)}

def Linker.has(l: Linker, h: Nt.Home) -> Bool:
  match l:
    case Linker{_, fs, _, _, _}:
      Firsts.has(h, fs)

# the exports: they call the functions of the runtime with 64-bit words
def Export.alloc() -> Em.Body:
  Em.Body{0, Em.Bytes([0, 32, 0, 173, 16], Em.Fn.put(Nt.Fn.rt{Rt.Rt.alloc()}, Em.Bytes([167, 11], Nil{})))}

def Export.run() -> Em.Body:
  Em.Body{1, Em.Bytes([0, 32, 0, 173, 32, 1, 173, 16], Em.Fn.put(Nt.Fn.rt{Rt.Rt.run()}, Em.Bytes([167, 11], Nil{})))}

# the linker of a program that starts with the functions fs. rt: the object of the
# runtime
def Linker.start(rt: Ob.Obj, fs: List<&2, Nt.Fun>) -> Linker:
  Linker.add(Linker{Nil{}, Firsts{Nm.Trie.empty{}, Nm.Trie.empty{}, Nm.Trie.empty{}}, Numbers{Nm.Trie.empty{}, U32.to_nat(Em.Kind.label())}, 0n, 0n},
    Nt.Home.rt{}, Ob.Obj.add(Export.run(), Ob.Obj.add(Export.alloc(), Ob.Obj.funs(fs, rt))))

# Code
# ----

# the numbers of the names of an object: the kinds of the labels, and the first
# functions of the sets
type Rows is Data:
  Rows{ls: Row, cs: Row, vs: Row, ts: Row}

def Rows.side(s: Nt.Side, r: Rows) -> Row:
  match s r:
    case Nt.Side.call{} Rows{_, cs, _, _}:
      cs
    case Nt.Side.value{} Rows{_, _, vs, _}:
      vs
    case Nt.Side.tree{} Rows{_, _, _, ts}:
      ts

# the number of the function u of the set s of the def at the place p
def Rows.fn(s: Nt.Side, p: Ob.Place, u: Nat, r: Rows) -> U32:
  U32.from_nat(Nat.add(Row.at(p, Rows.side(s, r)), u))

# the kind of the label at the place p
def Rows.kind(p: Ob.Place, r: Rows) -> U32:
  match r:
    case Rows{ls, _, _, _}:
      U32.from_nat(Row.at(p, ls))

def Ctor.bytes(+hi: U32, lo: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Leb10(9n, hi, lo, U32.is_ge(hi, 2147483648), r)

# the bytes of the pieces ps, then r
def Parts.link(ps: List<&2, Ob.Part>, +t: Rows, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match ps:
    case Nil{}:
      r
    case Con{Ob.Part.byte{b}, rest}:
      Parts.link(rest, t, Put(b, r))
    case Con{Ob.Part.four{w}, rest}:
      Parts.link(rest, t, Four(w, r))
    case Con{Ob.Part.fn{s, p, u}, rest}:
      Parts.link(rest, t, Leb4(Rows.fn(s, p, u, t), r))
    case Con{Ob.Part.ref{hi, s, p, u}, rest}:
      Parts.link(rest, t, Sleb(hi, Rows.fn(s, p, u, t), r))
    case Con{Ob.Part.kind{p}, rest}:
      Parts.link(rest, t, Leb4(Rows.kind(p, t), r))
    case Con{Ob.Part.ctor{p, flags, lo}, rest}:
      Parts.link(rest, t, Ctor.bytes(Em.Hi(Rows.kind(p, t), flags), lo, r))
    case Con{Ob.Part.lab{p}, rest}:
      Parts.link(rest, t, Sleb(Em.Hi(Em.Kind.lab(), Em.Flag.data()), Rows.kind(p, t), r))

def Bodies.link(bs: List<&2, Ob.Body>, +t: Rows, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match bs:
    case Nil{}:
      r
    case Con{Ob.Body{_, size, ps}, rest}:
      Bodies.link(rest, t, Uleb.nat(size, Parts.link(ps, t, r)))

def Tables.rows(t: Ob.Tables, fs: Firsts, ls: Nm.Trie<Nat>) -> Rows:
  match t fs:
    case Ob.Tables{tl, tc, tv, tt} Firsts{cs, vs, ts}:
      Rows{Table.row(tl, ls), Table.row(tc, cs), Table.row(tv, vs), Table.row(tt, ts)}

# the code of the objects os, then r. fs: the first functions; ls: the labels
def Objs.link(os: List<&2, Placed>, +fs: Firsts, +ls: Nm.Trie<Nat>, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match os:
    case Nil{}:
      r
    case Con{Placed{_, _, Ob.Obj{_, _, bs, t}}, rest}:
      Objs.link(rest, fs, ls, Bodies.link(bs, Tables.rows(t, fs, ls), r))

# Names
# -----
#
# The last section is the custom section "name", which engines and their tools
# read (WASM spec, appendix 7.4.1). It gives each function a name that says where
# it comes from: the function 3 of the calls of the def k is k:3, that of its value
# is k=3, that of its plain code is k~3, and one of the compiler's own is rt(3). A
# def can have any name, but the end of the name tells them apart. When these names
# take too much room, only the first function of each object has one.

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

# the names of n functions: from the function ds of an object on, which is the
# function i of the module. A name is pre, which has m bytes, the number, and the
# bytes end
def Names.funs(n: Nat, +pre: List<&2, Word(8n)>, +m: Nat, +end: List<&2, U32>, +ds: List<&2, U32>, +i: Nat, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      r
    case 1n+p:
      Uleb.nat(i, Uleb.nat(Nat.add(List.length(&2, U32, ds), m),
        List.append(&2, Word(8n), pre, Digits.put(ds, Puts(end, Names.funs(p, pre, m, end, Digits.next(ds), 1n+i, r))))))

def Bytes.size(k: List<&2, Word(8n)>) -> Nat:
  List.length(&2, Word(8n), k)

def Bytes.snoc(k: List<&2, Word(8n)>, b: U32) -> List<&2, Word(8n)>:
  List.append(&2, Word(8n), k, Put(b, Nil{}))

# :, = and ~
def Side.sign(s: Nt.Side) -> U32:
  match s:
    case Nt.Side.call{}:
      58
    case Nt.Side.value{}:
      61
    case Nt.Side.tree{}:
      126

# the names of n functions of h, the first of which is the function i of the module
def Home.names(h: Nt.Home, n: Nat, i: Nat, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match h:
    case Nt.Home.def{s, +k}:
      Names.funs(n, Bytes.snoc(k, Side.sign(s)), 1n+Bytes.size(k), Nil{}, [48], i, r)
    case Nt.Home.rt{}:
      Names.funs(n, Puts([114, 116, 40], Nil{}), 4n, [41], [48], i, r)

# how many of the n functions of an object have a name: all, or the first one
def Names.count(all: Bool, n: Nat) -> Nat:
  match all:
    case True{}:
      n
    case False{}:
      Nat.min(n, 1n)

# the names of the objects os, then r
def Objs.names(os: List<&2, Placed>, +all: Bool, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match os:
    case Nil{}:
      r
    case Con{Placed{h, i, Ob.Obj{n, _, _, _}}, rest}:
      Objs.names(rest, all, Home.names(h, Names.count(all, n), i, r))

# how many they are
def Objs.named(os: List<&2, Placed>, +all: Bool, r: Nat) -> Nat:
  match os:
    case Nil{}:
      r
    case Con{Placed{_, _, Ob.Obj{n, _, _, _}}, rest}:
      Objs.named(rest, all, Nat.add(Names.count(all, n), r))

# at most how many bytes the name of a function of h takes, with its number and
# its size
def Home.room(h: Nt.Home) -> Nat:
  match h:
    case Nt.Home.def{_, k}:
      Nat.add(24n, Bytes.size(k))
    case Nt.Home.rt{}:
      24n

# the same for the names of the objects os, and r bytes more
def Objs.room(os: List<&2, Placed>, +all: Bool, r: Nat) -> Nat:
  match os:
    case Nil{}:
      r
    case Con{Placed{h, _, Ob.Obj{n, _, _, _}}, rest}:
      Objs.room(rest, all, Nat.add(Nat.mul(Names.count(all, n), Home.room(h)), r))

# whether a section has room for them. It has up to 32 other bytes
def Names.fit(os: List<&2, Placed>, +all: Bool) -> Bool:
  Nt.Nat.fits(Objs.room(os, all, 32n))

# Sections
# --------

# the section of the number id with the content c, then r
def Section(id: U32, +c: List<&2, Word(8n)>, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Put(id, Uleb.nat(Bytes.size(c), List.append(&2, Word(8n), c, r)))

# a section with the content c, at the end
def Section.last(id: U32, +c: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Put(id, Uleb.nat(Bytes.size(c), c))

def Names.section(+os: List<&2, Placed>, +all: Bool) -> List<&2, Word(8n)>:
  Section.last(0, Puts([4, 110, 97, 109, 101], Section.last(1, Uleb.nat(Objs.named(os, all, 0n), Objs.names(os, all, Nil{})))))

# n times the byte b, then r
def Puts.times(n: Nat, +b: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      r
    case 1n+p:
      Put(b, Puts.times(p, b, r))

# the types of the functions that take i words, and up to n - 1 more
def Types.words(n: Nat, +i: Nat, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      r
    case 1n+p:
      Put(96, Uleb.nat(i, Puts.times(i, 126, Puts([1, 126], Types.words(p, 1n+i, r)))))

# the types: those of alloc and run, then one for each number of words (Emit);
# top: the last one
def Types.content(+top: Nat) -> List<&2, Word(8n)>:
  Uleb.nat(1n+top, Puts([96, 1, 127, 1, 127, 96, 2, 127, 127, 1, 127], Types.words(Nat.sub(top, 1n), 0n, Nil{})))

def Bodies.top(bs: List<&2, Ob.Body>, r: U32) -> U32:
  match bs:
    case Nil{}:
      r
    case Con{Ob.Body{t, _, _}, rest}:
      Bodies.top(rest, U32.max(t, r))

def Objs.top(os: List<&2, Placed>, r: U32) -> U32:
  match os:
    case Nil{}:
      r
    case Con{Placed{_, _, Ob.Obj{_, _, bs, _}}, rest}:
      Objs.top(rest, Bodies.top(bs, r))

def Bodies.types(bs: List<&2, Ob.Body>, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match bs:
    case Nil{}:
      r
    case Con{Ob.Body{t, _, _}, rest}:
      Bodies.types(rest, Uleb(t, r))

# the type of each function
def Objs.types(os: List<&2, Placed>, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match os:
    case Nil{}:
      r
    case Con{Placed{_, _, Ob.Obj{_, _, bs, _}}, rest}:
      Objs.types(rest, Bodies.types(bs, r))

# a register that starts at the address a
def Global(a: Nat, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Puts([126, 1, 66], Sleb(0, Em.Eight(a), Put(11, r)))

# the registers (Native), in the order of their numbers
def Globals.content() -> List<&2, Word(8n)>:
  Put(8, Global(Rt.Nursery.start(), Global(Rt.Nursery.lim(), Global(0n, Global(0n, Global(Rt.Old.start(),
    Global(Nat.add(Rt.Old.slack(), Rt.Old.start()), Global(Nat.mul(Rt.Start.pages(), Nt.Page.words()),
      Puts([126, 1, 66], Sleb(Em.Hi(Em.Kind.nil(), 0), 0, Put(11, Nil{})))))))))))

# memory, alloc and run, the functions n and n + 1
def Exports.content(+n: Nat) -> List<&2, Word(8n)>:
  Puts([3, 6, 109, 101, 109, 111, 114, 121, 2, 0, 5, 97, 108, 108, 111, 99, 0], Uleb.nat(n, Puts([3, 114, 117, 110, 0], Uleb.nat(1n+n, Nil{}))))

# the numbers below n, then r
def Counts(n: Nat, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      r
    case 1n+(+p):
      Counts(p, Uleb.nat(p, r))

# Module
# ------

# how many functions the first object has
def Objs.first(os: List<&2, Placed>) -> Nat:
  match os:
    case Nil{}:
      0n
    case Con{Placed{_, _, Ob.Obj{n, _, _, _}}, Nil{}}:
      n
    case Con{_, rest}:
      Objs.first(rest)

# the module of the objects os, which have n functions and size bytes of code
def Module.bytes(+os: List<&2, Placed>, fs: Firsts, ls: Nm.Trie<Nat>, +n: Nat, size: Nat) -> List<&2, Word(8n)>:
  Puts([0, 97, 115, 109, 1, 0, 0, 0],
    Section(1, Types.content(U32.to_nat(Objs.top(os, 0))),
    Section(3, Uleb.nat(n, Objs.types(os, Nil{})),
    Section(4, Puts([1, 112, 0], Uleb.nat(n, Nil{})),
    Section(5, Puts([1, 0], Uleb.nat(Rt.Start.pages(), Nil{})),
    Section(6, Globals.content(),
    Section(7, Exports.content(Nat.sub(Objs.first(os), 2n)),
    Section(9, Puts([1, 0, 65, 0, 11], Uleb.nat(n, Counts(n, Nil{}))),
    Put(10, Uleb.nat(Nat.add(Ob.Uleb.size(n), size), Uleb.nat(n, Objs.link(os, fs, ls,
      Names.section(os, Names.fit(os, True{}))))))))))))))

def Module.if(fits: Bool, bs: Unit -> List<&2, Word(8n)>) -> Maybe<&2, List<&2, Word(8n)>>:
  match fits:
    case True{}:
      Some{bs(Unit{})}
    case False{}:
      None{}

# the module of l; None{} when it is too large for the numbers of the format
def Linker.module(l: Linker) -> Maybe<&2, List<&2, Word(8n)>>:
  match l:
    case Linker{+os, fs, Numbers{ls, m}, +n, +size}:
      Module.if(Nat.is_lt(n, U32.to_nat(134217728)) && Nat.is_lt(m, U32.to_nat(67108864)) && Nt.Nat.fits(Nat.add(5n, size)) &&
        Names.fit(os, False{}), u => Module.bytes(os, fs, ls, n, size))
