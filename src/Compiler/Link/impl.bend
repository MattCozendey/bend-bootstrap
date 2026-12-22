import Base
import ../../Shared/shared.bend as Sd
import ../shared/leb.bend as Lb
import ../shared/bytes.bend as By
import ../Names/impl.bend as Nm
import ../Native/impl.bend as Nt
import ../Emit/impl.bend as Em
import ../Runtime/impl.bend as Rt
import ../Object/impl.bend as Ob
import ../Module/impl.bend as Md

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

# the four bytes in w, the lowest one first
def Four(+w: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  By.Put(w, By.Put(U32.shrn(w, 8n), By.Put(U32.shrn(w, 16n), By.Put(U32.shrn(w, 24n), r))))

# the LEB128 of x in 4 bytes, for x < 2^27
def Leb4(+x: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  By.Put(Lb.Leb.more(x), By.Put(Lb.Leb.more(U32.shrn(x, 7n)), By.Put(Lb.Leb.more(U32.shrn(x, 14n)), By.Put(U32.shrn(x, 21n), r))))

# the first 4 bytes of the LEB128 of a number with the low half x < 2^28, when there are more
def Low4(+x: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  By.Put(Lb.Leb.more(x), By.Put(Lb.Leb.more(U32.shrn(x, 7n)), By.Put(Lb.Leb.more(U32.shrn(x, 14n)), By.Put(Lb.Leb.more(U32.shrn(x, 21n)), r))))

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
      By.Put(Sign.byte(is_neg), r)
    case 1n+p:
      By.Put(Lb.Leb.more(lo), Leb10(p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo), is_neg, r))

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

# the linker of a program that starts with the functions fs. rt: the object of the
# runtime
def Linker.start(rt: Ob.Obj, fs: List<&2, Nt.Fun>) -> Linker:
  Linker.add(Linker{Nil{}, Firsts{Nm.Trie.empty{}, Nm.Trie.empty{}, Nm.Trie.empty{}}, Numbers{Nm.Trie.empty{}, U32.to_nat(Em.Kind.label())}, 0n, 0n},
    Nt.Home.rt{}, Ob.Obj.add(Md.Export.run(), Ob.Obj.add(Md.Export.alloc(), Ob.Obj.funs(fs, rt))))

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
      Parts.link(rest, t, By.Put(b, r))
    case Con{Ob.Part.four{w}, rest}:
      Parts.link(rest, t, Four(w, r))
    case Con{Ob.Part.fn{s, p, u}, rest}:
      Parts.link(rest, t, Leb4(Rows.fn(s, p, u, t), r))
    case Con{Ob.Part.kind{p}, rest}:
      Parts.link(rest, t, Leb4(Rows.kind(p, t), r))
    case Con{Ob.Part.fn_low{s, p, u}, rest}:
      Parts.link(rest, t, Low4(Rows.fn(s, p, u, t), r))
    case Con{Ob.Part.kind_low{p}, rest}:
      Parts.link(rest, t, Low4(Rows.kind(p, t), r))
    case Con{Ob.Part.ctor{p, flags, lo}, rest}:
      Parts.link(rest, t, Ctor.bytes(Em.Hi(Rows.kind(p, t), flags), lo, r))

def Bodies.link(bs: List<&2, Ob.Body>, +t: Rows, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match bs:
    case Nil{}:
      r
    case Con{Ob.Body{_, size, ps}, rest}:
      Bodies.link(rest, t, By.Uleb.nat(size, Parts.link(ps, t, r)))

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
      Digits.put(rest, By.Put(d, r))

# the names of n functions: from the function ds of an object on, which is the
# function i of the module. A name is pre, which has m bytes, the number, and the
# bytes end
def Names.funs(n: Nat, +pre: List<&2, Word(8n)>, +m: Nat, +end: List<&2, U32>, +ds: List<&2, U32>, +i: Nat, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      r
    case 1n+p:
      By.Uleb.nat(i, By.Uleb.nat(Nat.add(List.length(&2, U32, ds), m),
        List.append(&2, Word(8n), pre, Digits.put(ds, By.Puts(end, Names.funs(p, pre, m, end, Digits.next(ds), 1n+i, r))))))

def Bytes.snoc(k: List<&2, Word(8n)>, b: U32) -> List<&2, Word(8n)>:
  List.append(&2, Word(8n), k, By.Put(b, Nil{}))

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
      Names.funs(n, Bytes.snoc(k, Side.sign(s)), 1n+Md.Bytes.size(k), Nil{}, [48], i, r)
    case Nt.Home.rt{}:
      Names.funs(n, By.Puts([114, 116, 40], Nil{}), 4n, [41], [48], i, r)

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
      Nat.add(24n, Md.Bytes.size(k))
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

# Types
# -----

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
      Bodies.types(rest, By.Uleb(t, r))

# the type of each function
def Objs.types(os: List<&2, Placed>, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match os:
    case Nil{}:
      r
    case Con{Placed{_, _, Ob.Obj{_, _, bs, _}}, rest}:
      Objs.types(rest, Bodies.types(bs, r))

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
def Module.bytes(+os: List<&2, Placed>, fs: Firsts, ls: Nm.Trie<Nat>, n: Nat, size: Nat) -> List<&2, Word(8n)>:
  +alloc = Nat.sub(Objs.first(os), 2n)
  +all = Names.fit(os, True{})
  Md.Module.bytes(U32.to_nat(Objs.top(os, 0)), n, Objs.types(os, Nil{}), alloc, 1n+alloc, size,
    Objs.link(os, fs, ls, Md.Names.section(By.Uleb.nat(Objs.named(os, all, 0n), Objs.names(os, all, Nil{})))))

# whether n has at most 32 - k bits
def Nat.leaves(k: Nat, n: Nat) -> Bool:
  match k:
    case 0n:
      Nt.Nat.fits(n)
    case 1n+p:
      Nat.leaves(p, Nat.double(n))

# whether the format holds a module with n functions and size bytes of code, when m is
# the number after that of the last label: a number of a function or of a label has 4
# bytes in LEB128 (Object), and a label has 26 bits of a word (Emit)
def Module.fits(os: List<&2, Placed>, m: Nat, n: Nat, size: Nat) -> Bool:
  Nat.leaves(5n, n) && Nat.leaves(6n, m) && Nt.Nat.fits(Nat.add(5n, size)) && Names.fit(os, False{})

def Module.if(fits: Bool, bs: Unit -> List<&2, Word(8n)>) -> Maybe<&2, List<&2, Word(8n)>>:
  match fits:
    case True{}:
      Some{bs(Unit{})}
    case False{}:
      None{}

# the module of l; None{} when it is too large
def Linker.module(l: Linker) -> Maybe<&2, List<&2, Word(8n)>>:
  match l:
    case Linker{+os, fs, Numbers{ls, m}, +n, +size}:
      Module.if(Module.fits(os, m, n, size), u => Module.bytes(os, fs, ls, n, size))
