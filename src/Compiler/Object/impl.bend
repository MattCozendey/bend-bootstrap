import Base
import ../shared/leb.bend as Lb
import ../Names/impl.bend as Nm
import ../Native/impl.bend as Nt
import ../Emit/impl.bend as Em

# Objects
# =======
#
# The functions that come from one place, in the form that the linker takes. It
# writes a module from the last byte to the first one, so here the last function
# and its last piece come first. A piece names no label and no def: it has the
# place of the name in a table of the object. The linker looks up each name once
# for all the pieces of an object, so an engine links again fast at each edit.

# Tables
# ------

# where a name is in a table: the way to it from the root
type Place is Data:
  Place.here{}
  Place.lo{p: Place}
  Place.hi{p: Place}

# the names that the code uses, each with its place: the labels, the defs whose
# calls it runs, and the defs that it has as values
type Tables is Data:
  Tables{ls: Nm.Trie<Place>, cs: Nm.Trie<Place>, vs: Nm.Trie<Place>}

def Place.if(zero: Bool, lo: Unit -> Place, hi: Unit -> Place) -> Place:
  match zero:
    case True{}:
      Place.lo{lo(Unit{})}
    case False{}:
      Place.hi{hi(Unit{})}

# the place that a new name gets in t; b: its hash
def Table.free(t: Nm.Trie<Place>, +b: U32) -> Place:
  match t:
    case Nm.Trie.empty{}:
      Place.here{}
    case Nm.Trie.node{_, _, _, lo, hi}:
      Place.if(Nm.Bit.is_zero(b), u => Table.free(lo, U32.shr(b)), u => Table.free(hi, U32.shr(b)))

# a table, and the place of a name in it
type Added is Data:
  Added{t: Nm.Trie<Place>, p: Place}

def Table.add.if(p: Maybe<&2, Place>, +k: List<&2, Word(8n)>, +t: Nm.Trie<Place>) -> Added:
  match p:
    case Some{p0}:
      Added{t, p0}
    case None{}:
      +q = Table.free(t, Nm.Name.hash(k))
      Added{Nm.Trie.set(Place, k, Some{q}, t), q}

# t with the name k
def Table.add(+k: List<&2, Word(8n)>, +t: Nm.Trie<Place>) -> Added:
  Table.add.if(Nm.Trie.get(Place, k, t), k, t)

# Pieces
# ------

# a piece of the code (Emit), without names
type Part is Data:
  Part.byte{b: U32}
  # four bytes, the first one lowest
  Part.four{w: U32}
  Part.fn{v: Bool, p: Place, u: Nat}
  Part.ref{hi: U32, v: Bool, p: Place, u: Nat}
  Part.kind{p: Place}
  Part.ctor{p: Place, flags: U32, lo: U32}
  Part.lab{p: Place}

def Hi.size.if(last: Bool, more: Unit -> Nat) -> Nat:
  match last:
    case True{}:
      0n
    case False{}:
      1n+more(Unit{})

def Hi.size.go(i: Nat, +hi: U32) -> Nat:
  match i:
    case 0n:
      0n
    case 1n+p:
      Hi.size.if(U32.is_lt(hi, 4), u => Hi.size.go(p, U32.shrn(hi, 7n)))

# how many bytes the signed LEB128 of a number has whose high half is hi, which
# is neither 0 nor negative: 5 when that has 2 bits, and 1 more for each 7 bits
def Hi.size(hi: U32) -> Nat:
  Nat.add(5n, Hi.size.go(5n, hi))

def Part.size(p: Part) -> Nat:
  match p:
    case Part.byte{_}:
      1n
    case Part.four{_}:
      4n
    case Part.fn{_, _, _}:
      4n
    case Part.ref{hi, _, _, _}:
      Hi.size(hi)
    case Part.kind{_}:
      4n
    case Part.ctor{_, _, _}:
      10n
    case Part.lab{_}:
      Hi.size(Em.Hi(Em.Kind.lab(), Em.Flag.data()))

# a piece, and the tables that have its name
type Named is Data:
  Named{p: Part, t: Tables}

def Tables.label.of(a: Added, cs: Nm.Trie<Place>, vs: Nm.Trie<Place>, f: Place -> Part) -> Named:
  match a:
    case Added{ls, p}:
      Named{f(p), Tables{ls, cs, vs}}

def Tables.label(k: List<&2, Word(8n)>, t: Tables, f: Place -> Part) -> Named:
  match t:
    case Tables{ls, cs, vs}:
      Tables.label.of(Table.add(k, ls), cs, vs, f)

def Tables.call.of(a: Added, ls: Nm.Trie<Place>, vs: Nm.Trie<Place>, f: Place -> Part) -> Named:
  match a:
    case Added{cs, p}:
      Named{f(p), Tables{ls, cs, vs}}

def Tables.value.of(a: Added, ls: Nm.Trie<Place>, cs: Nm.Trie<Place>, f: Place -> Part) -> Named:
  match a:
    case Added{vs, p}:
      Named{f(p), Tables{ls, cs, vs}}

# v: k is a value here
def Tables.def(v: Bool, k: List<&2, Word(8n)>, t: Tables, f: Place -> Part) -> Named:
  match v t:
    case False{} Tables{ls, cs, vs}:
      Tables.call.of(Table.add(k, cs), ls, vs, f)
    case True{} Tables{ls, cs, vs}:
      Tables.value.of(Table.add(k, vs), ls, cs, f)

def Piece.part(p: Em.Piece, t: Tables) -> Named:
  match p:
    case Em.Piece.byte{b}:
      Named{Part.byte{b}, t}
    case Em.Piece.fn{+v, k, u}:
      Tables.def(v, k, t, q => Part.fn{v, q, u})
    case Em.Piece.ref{hi, +v, k, u}:
      Tables.def(v, k, t, q => Part.ref{hi, v, q, u})
    case Em.Piece.kind{k}:
      Tables.label(k, t, q => Part.kind{q})
    case Em.Piece.ctor{k, flags, lo}:
      Tables.label(k, t, q => Part.ctor{q, flags, lo})
    case Em.Piece.lab{k}:
      Tables.label(k, t, q => Part.lab{q})

# the low bytes of these numbers in one, the first one lowest
def Four.of(a: U32, b: U32, c: U32, d: U32) -> U32:
  U32.or(U32.and(a, 255), U32.or(U32.shln(U32.and(b, 255), 8n), U32.or(U32.shln(U32.and(c, 255), 16n), U32.shln(d, 24n))))

# the pieces of a function, the last one first; how many bytes they are; and the
# tables with their names
type Parts is Data:
  Parts{size: Nat, ps: List<&2, Part>, t: Tables}

def Named.then(n: Named, next: Part -> Tables -> Parts) -> Parts:
  match n:
    case Named{p, t}:
      next(p, t)

# the pieces ps, after r, which is size bytes
def Pieces.parts(ps: List<&2, Em.Piece>, +size: Nat, +r: List<&2, Part>, +t: Tables) -> Parts:
  match ps:
    case Nil{}:
      Parts{size, r, t}
    case Con{Em.Piece.byte{a}, Con{Em.Piece.byte{b}, Con{Em.Piece.byte{c}, Con{Em.Piece.byte{d}, rest}}}}:
      Pieces.parts(rest, Nat.add(4n, size), Con{Part.four{Four.of(a, b, c, d)}, r}, t)
    case Con{p, rest}:
      Named.then(Piece.part(p, t), +q => t2 => Pieces.parts(rest, Nat.add(Part.size(q), size), Con{q, r}, t2))

# Objects
# -------

# a function: the number of its type, how many bytes its code has, and the code
type Body is Data:
  Body{t: U32, size: Nat, ps: List<&2, Part>}

type Obj is Data:
  Obj{
    # how many functions, and how many bytes they are, each one with its size
    n: Nat, size: Nat,
    # the functions, the last one first
    bs: List<&2, Body>, t: Tables}

def Obj.empty() -> Obj:
  Obj{0n, 0n, Nil{}, Tables{Nm.Trie.empty{}, Nm.Trie.empty{}, Nm.Trie.empty{}}}

def Byte.put(b: U32, r: List<&2, U32>) -> List<&2, U32>:
  Con{b, r}

# how many bytes the unsigned LEB128 of x has
def Uleb.size(x: Nat) -> Nat:
  List.length(&2, U32, Lb.Leb.unsigned(~U32, ~Byte.put, U32.from_nat(x), Nil{}))

def Obj.with(r: Parts, t: U32, n: Nat, size: Nat, bs: List<&2, Body>) -> Obj:
  match r:
    case Parts{+m, ps, tb}:
      Obj{1n+n, Nat.add(Nat.add(Uleb.size(m), m), size), Con{Body{t, m, ps}, bs}, tb}

# o with one more function
def Obj.add(b: Em.Body, o: Obj) -> Obj:
  match b o:
    case Em.Body{t, ps} Obj{n, size, bs, tb}:
      Obj.with(Pieces.parts(ps, 0n, Nil{}, tb), t, n, size, bs)

# o with the functions fs
def Obj.funs(fs: List<&2, Nt.Fun>, o: Obj) -> Obj:
  match fs:
    case Nil{}:
      o
    case Con{f, rest}:
      Obj.funs(rest, Obj.add(Em.Fun.put(f), o))

def Obj.of(fs: List<&2, Nt.Fun>) -> Obj:
  Obj.funs(fs, Obj.empty())

# Homes
# -----

def Table.homes(+v: Bool, t: Nm.Trie<Place>, r: List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  match t:
    case Nm.Trie.empty{}:
      r
    case Nm.Trie.node{_, k, _, lo, hi}:
      Con{Nt.Home.of(v, k), Table.homes(v, lo, Table.homes(v, hi, r))}

# the homes of the functions that o uses, each of them once, then r
def Obj.homes(o: Obj, r: List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  match o:
    case Obj{_, _, _, Tables{_, cs, vs}}:
      Table.homes(False{}, cs, Table.homes(True{}, vs, r))
