import Base
import ../shared/leb.bend as Lb
import ../shared/bytes.bend as By
import ../shared/flo.bend as Fo
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../Emit/impl.bend as Em

# Objects
# =======
#
# The functions that come from one place, in the form that the linker takes. It
# writes a module from the last byte to the first one, so here the last function
# and the last part of its code come first. A part names no label and no def: it
# has the place of the name in a table of the object. The linker looks up each name
# once for all the parts of an object, so an engine links again fast at each edit.

# Tables
# ------

# where a name is in a table: the way to it from the root
type Place is Data:
  Place.here{}
  Place.lo{p: Place}
  Place.hi{p: Place}

# the names that the code uses, each with its place: the labels, and the defs, for
# each of their sets of functions
type Tables is Data:
  Tables{ls: Nm.Trie<Place>, cs: Nm.Trie<Place>, vs: Nm.Trie<Place>, ts: Nm.Trie<Place>}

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

# p: the place of k in t; h: its hash
def Table.add.if(p: Maybe<&2, Place>, +h: U32, +k: List<&2, Word(8n)>, +t: Nm.Trie<Place>) -> Added:
  match p:
    case Some{p0}:
      Added{t, p0}
    case None{}:
      +q = Table.free(t, h)
      Added{Nm.Trie.put(Place, t, h, h, k, Some{q}), q}

# t with the name k
def Table.add(+k: List<&2, Word(8n)>, +t: Nm.Trie<Place>) -> Added:
  +h = Nm.Name.hash(k)
  Table.add.if(Nm.Trie.find(Place, t, h, h, k), h, k, t)

# Parts
# -----

# a part of the code
type Part is Data:
  Part.byte{b: U32}
  # the low two bytes of w, the lowest first; and its low three
  Part.two{w: U32}
  Part.three{w: U32}
  # four bytes, the first one lowest
  Part.four{w: U32}
  # the bytes of eight Part.four, the last one first, as in a list of parts: one cell in place of
  # eight, and of the list cells that hold them
  Part.eight{a: U32, b: U32, c: U32, d: U32, e: U32, f: U32, g: U32, h: U32}
  # as Part.eight, of four and of two Part.four
  Part.half{a: U32, b: U32, c: U32, d: U32}
  Part.pair{a: U32, b: U32}
  # the number of the function u of the set s of the def at p, or of the label at p, in
  # 4 bytes; the same number as the first 4 bytes of a longer one
  Part.fn{s: Nt.Side, p: Place, u: Nat}
  Part.kind{p: Place}
  Part.fn_low{s: Nt.Side, p: Place, u: Nat}
  Part.kind_low{p: Place}
  # the word of the constructor at p (Em.Instr), in 10 bytes
  Part.ctor{p: Place, flags: U32, lo: U32}

def Part.size(p: Part) -> Nat:
  match p:
    case Part.byte{_}:
      1n
    case Part.ctor{_, _, _}:
      10n
    case Part.two{_}:
      2n
    case Part.three{_}:
      3n
    case Part.eight{_, _, _, _, _, _, _, _}:
      32n
    case Part.half{_, _, _, _}:
      16n
    case Part.pair{_, _}:
      8n
    case _:
      4n

# a part, and the tables that have its name
type Named is Data:
  Named{p: Part, t: Tables}

def Added.named(a: Added, t: Nm.Trie<Place> -> Tables, f: Place -> Part) -> Named:
  match a:
    case Added{t0, p}:
      Named{f(p), t(t0)}

def Tables.label(k: List<&2, Word(8n)>, t: Tables, f: Place -> Part) -> Named:
  match t:
    case Tables{ls, cs, vs, ts}:
      Added.named(Table.add(k, ls), ls2 => Tables{ls2, cs, vs, ts}, f)

def Tables.def(s: Nt.Side, k: List<&2, Word(8n)>, t: Tables, f: Place -> Part) -> Named:
  match s t:
    case Nt.Side.call{} Tables{ls, cs, vs, ts}:
      Added.named(Table.add(k, cs), cs2 => Tables{ls, cs2, vs, ts}, f)
    case Nt.Side.value{} Tables{ls, cs, vs, ts}:
      Added.named(Table.add(k, vs), vs2 => Tables{ls, cs, vs2, ts}, f)
    case Nt.Side.tree{} Tables{ls, cs, vs, ts}:
      Added.named(Table.add(k, ts), ts2 => Tables{ls, cs, vs, ts2}, f)

# Bytes
# -----

# the parts so far
type Out is Data:
  Out{
    # the last n bytes, 0 to 3 of them, wait in w for more; the first one is lowest
    n: Nat, w: U32,
    # the parts before them, the last one first
    ps: List<&2, Part>,
    # how many bytes all this is
    size: Nat, t: Tables}

# o with the byte b
def Out.byte(b: U32, o: Out) -> Out:
  match o:
    case Out{0n, _, ps, size, t}:
      Out{1n, b, ps, 1n+size, t}
    case Out{1n, w, ps, size, t}:
      Out{2n, U32.or(U32.and(w, 255), U32.shln(b, 8n)), ps, 1n+size, t}
    case Out{2n, w, ps, size, t}:
      Out{3n, U32.or(U32.and(w, 65535), U32.shln(b, 16n)), ps, 1n+size, t}
    case Out{_, w, ps, size, t}:
      Out{0n, 0, Con{Part.four{U32.or(U32.and(w, 16777215), U32.shln(b, 24n))}, ps}, 1n+size, t}

# the parts ps, and after them n bytes that wait in w
def Wait.parts(n: Nat, +w: U32, ps: List<&2, Part>) -> List<&2, Part>:
  match n:
    case 0n:
      ps
    case 1n:
      Con{Part.byte{w}, ps}
    case 2n:
      Con{Part.two{w}, ps}
    case _:
      Con{Part.three{w}, ps}

def Out.part(r: Named, n: Nat, w: U32, ps: List<&2, Part>, size: Nat) -> Out:
  match r:
    case Named{+p, t}:
      Out{0n, 0, Con{p, Wait.parts(n, w, ps)}, Nat.add(Part.size(p), size), t}

# o with a part that names the label k; the def k, for its set s
def Out.label(k: List<&2, Word(8n)>, f: Place -> Part, o: Out) -> Out:
  match o:
    case Out{n, w, ps, size, t}:
      Out.part(Tables.label(k, t, f), n, w, ps, size)

def Out.def(s: Nt.Side, k: List<&2, Word(8n)>, f: Place -> Part, o: Out) -> Out:
  match o:
    case Out{n, w, ps, size, t}:
      Out.part(Tables.def(s, k, t, f), n, w, ps, size)

def Out.leb.if(last: Bool, +x: U32, more: Out -> Out, o: Out) -> Out:
  match last:
    case True{}:
      Out.byte(x, o)
    case False{}:
      more(Out.byte(Lb.Leb.more(x), o))

# o with the unsigned LEB128 of x, in at most n bytes
def Out.uleb.at(n: Nat, last: Bool, +x: U32, o: Out) -> Out:
  match n last:
    case 0n _:
      o
    case 1n+_ True{}:
      Out.byte(x, o)
    case 1n+p False{}:
      +y = U32.shrn(x, 7n)
      Out.uleb.at(p, U32.is_lt(y, 128), y, Out.byte(Lb.Leb.more(x), o))

def Out.uleb.go(n: Nat, +x: U32, o: Out) -> Out:
  Out.uleb.at(n, U32.is_lt(x, 128), x, o)

def Out.uleb(x: U32, o: Out) -> Out:
  Out.uleb.go(5n, x, o)

# o with the signed LEB128 of the number with the halves hi and lo, which is not
# negative, in at most n bytes
def Out.sleb.at(n: Nat, last: Bool, +hi: U32, +lo: U32, o: Out) -> Out:
  match n last:
    case 0n _:
      o
    case 1n+_ True{}:
      Out.byte(lo, o)
    case 1n+p False{}:
      +h = U32.shrn(hi, 7n)
      +l = Lb.Leb.next(hi, lo)
      Out.sleb.at(p, U32.is_zero(h) && U32.is_lt(l, 64), h, l, Out.byte(Lb.Leb.more(lo), o))

def Out.sleb.go(n: Nat, +hi: U32, +lo: U32, o: Out) -> Out:
  Out.sleb.at(n, U32.is_zero(hi) && U32.is_lt(lo, 64), hi, lo, o)

def Out.sleb(hi: U32, lo: U32, o: Out) -> Out:
  Out.sleb.go(10n, hi, lo, o)

# the same after 4 bytes, which have a low half below 2^28, for a high half whose 3
# lowest bits are 0
def Out.high(hi: U32, o: Out) -> Out:
  Out.sleb.go(5n, 0, U32.shrn(hi, 3n), Out.byte(128, o))

# Code
# ----

def Opcode.byte(o: Em.Opcode) -> U32:
  match o:
    case Em.Opcode.or{}:
      132
    case Em.Opcode.add{}:
      124
    case Em.Opcode.wrap{}:
      167
    case Em.Opcode.eq{}:
      81
    case Em.Opcode.shr{}:
      136
    case Em.Opcode.and{}:
      131
    case Em.Opcode.lt{}:
      84
    case Em.Opcode.sub{}:
      125
    case Em.Opcode.select{}:
      27
    case Em.Opcode.or32{}:
      114
    case Em.Opcode.and32{}:
      113
    case Em.Opcode.extend{}:
      173
    case Em.Opcode.shl{}:
      134
    case Em.Opcode.xor{}:
      133
    case Em.Opcode.mul{}:
      126
    case Em.Opcode.div{}:
      128
    case Em.Opcode.rem{}:
      130
    case Em.Opcode.ge{}:
      90
    case Em.Opcode.ge_s{}:
      89
    case Em.Opcode.popcnt{}:
      123
    case Em.Opcode.ctz{}:
      122
    case Em.Opcode.clz{}:
      121
    case Em.Opcode.eqz{}:
      80
    case Em.Opcode.add32{}:
      106
    case Em.Opcode.sub32{}:
      107
    case Em.Opcode.mul32{}:
      108
    case Em.Opcode.shl32{}:
      116
    case Em.Opcode.shr32{}:
      118
    case Em.Opcode.eqz32{}:
      69
    case Em.Opcode.return{}:
      15
    case Em.Opcode.extend_s{}:
      172
    case Em.Opcode.unreachable{}:
      0

# the signed LEB128 of the constant m
def Out.mask(m: Em.Mask, o: Out) -> Out:
  match m:
    case Em.Mask.none{}:
      Out.byte(127, o)
    case Em.Mask.aligned{}:
      Out.byte(120, o)
    case Em.Mask.high{}:
      Out.byte(112, Out.byte(128, Out.byte(128, Out.byte(128, Out.byte(128, o)))))
    case Em.Mask.no_data{}:
      Out.byte(117, Out.byte(240, Out.byte(128, Out.byte(128, Out.byte(128, Out.byte(128, o))))))
    case Em.Mask.no_u{}:
      Out.byte(119, Out.byte(255, Out.byte(255, Out.byte(255, Out.byte(255, Out.byte(255, o))))))

# the code js with the local t
def Out.flo(js: List<&2, Fo.Is>, +t: U32, o: Out) -> Out:
  match js:
    case Nil{}:
      o
    case Con{Fo.Is.op{x}, rest}:
      Out.flo(rest, t, Out.byte(Fo.Flo.byte(x), o))
    case Con{Fo.Is.wrap{}, rest}:
      Out.flo(rest, t, Out.byte(167, o))
    case Con{Fo.Is.from{}, rest}:
      Out.flo(rest, t, Out.byte(190, o))
    case Con{Fo.Is.bits{}, rest}:
      Out.flo(rest, t, Out.byte(188, o))
    case Con{Fo.Is.wide{}, rest}:
      Out.flo(rest, t, Out.byte(173, o))
    case Con{Fo.Is.set{}, rest}:
      Out.flo(rest, t, Out.uleb(t, Out.byte(33, o)))
    case Con{Fo.Is.tee{}, rest}:
      Out.flo(rest, t, Out.uleb(t, Out.byte(34, o)))
    case Con{Fo.Is.get{}, rest}:
      Out.flo(rest, t, Out.uleb(t, Out.byte(32, o)))
    case Con{Fo.Is.num{hi, lo}, rest}:
      Out.flo(rest, t, Out.sleb(hi, lo, Out.byte(66, o)))
    case Con{Fo.Is.and{}, rest}:
      Out.flo(rest, t, Out.byte(131, o))
    case Con{Fo.Is.less{}, rest}:
      Out.flo(rest, t, Out.byte(84, o))
    case Con{Fo.Is.pick{}, rest}:
      Out.flo(rest, t, Out.byte(27, o))

# the number of the function f
def Out.fn(f: Nt.Fn, o: Out) -> Out:
  match f:
    case Nt.Fn.def{+s, k, u}:
      Out.def(s, k, p => Part.fn{s, p, u}, o)
    case Nt.Fn.rt{u}:
      Out.uleb(U32.from_nat(u), o)

# o with the code xs
def Out.code(xs: List<&2, Em.Instr>, o: Out) -> Out:
  match xs:
    case Nil{}:
      o
    case Con{Em.Instr.get{i}, rest}:
      Out.code(rest, Out.uleb(i, Out.byte(32, o)))
    case Con{Em.Instr.op{x}, rest}:
      Out.code(rest, Out.byte(Opcode.byte(x), o))
    case Con{Em.Instr.i64{hi, lo}, rest}:
      Out.code(rest, Out.sleb(hi, lo, Out.byte(66, o)))
    case Con{Em.Instr.load{a}, rest}:
      Out.code(rest, Out.uleb(a, Out.byte(3, Out.byte(41, o))))
    case Con{Em.Instr.set{i}, rest}:
      Out.code(rest, Out.uleb(i, Out.byte(33, o)))
    case Con{Em.Instr.tee{i}, rest}:
      Out.code(rest, Out.uleb(i, Out.byte(34, o)))
    case Con{Em.Instr.store{a}, rest}:
      Out.code(rest, Out.uleb(a, Out.byte(3, Out.byte(55, o))))
    case Con{Em.Instr.if{a, b}, rest}:
      Out.code(rest, Out.byte(11, Out.code(b, Out.byte(5, Out.code(a, Out.byte(126, Out.byte(4, o)))))))
    case Con{Em.Instr.ctor{k, flags, lo}, rest}:
      Out.code(rest, Out.label(k, p => Part.ctor{p, flags, lo}, Out.byte(66, o)))
    case Con{Em.Instr.kind{k}, rest}:
      Out.code(rest, Out.label(k, p => Part.kind{p}, Out.byte(66, o)))
    case Con{Em.Instr.reg{i}, rest}:
      Out.code(rest, Out.byte(i, Out.byte(35, o)))
    case Con{Em.Instr.reg_set{i}, rest}:
      Out.code(rest, Out.byte(i, Out.byte(36, o)))
    case Con{Em.Instr.ref{hi, +s, k, u}, rest}:
      Out.code(rest, Out.high(hi, Out.def(s, k, p => Part.fn_low{s, p, u}, Out.byte(66, o))))
    case Con{Em.Instr.call{u}, rest}:
      Out.code(rest, Out.uleb(u, Out.byte(16, o)))
    case Con{Em.Instr.jump{f}, rest}:
      Out.code(rest, Out.fn(f, Out.byte(18, o)))
    case Con{Em.Instr.goto{y}, rest}:
      Out.code(rest, Out.byte(0, Out.uleb(y, Out.byte(19, o))))
    case Con{Em.Instr.mask{m}, rest}:
      Out.code(rest, Out.mask(m, Out.byte(66, o)))
    case Con{Em.Instr.i32{x}, rest}:
      Out.code(rest, Out.byte(x, Out.byte(65, o)))
    case Con{Em.Instr.lab{k}, rest}:
      Out.code(rest, Out.high(Em.Hi(Em.Kind.lab(), Em.Flag.data()), Out.label(k, p => Part.kind_low{p}, Out.byte(66, o))))
    case Con{Em.Instr.when{a}, rest}:
      Out.code(rest, Out.byte(11, Out.code(a, Out.byte(64, Out.byte(4, o)))))
    case Con{Em.Instr.loop{a}, rest}:
      Out.code(rest, Out.byte(11, Out.code(a, Out.byte(126, Out.byte(3, o)))))
    case Con{Em.Instr.br{d}, rest}:
      Out.code(rest, Out.uleb(d, Out.byte(12, o)))
    case Con{Em.Instr.load8{}, rest}:
      Out.code(rest, Out.byte(0, Out.byte(0, Out.byte(49, o))))
    case Con{Em.Instr.store8{}, rest}:
      Out.code(rest, Out.byte(0, Out.byte(0, Out.byte(60, o))))
    case Con{Em.Instr.grow{}, rest}:
      Out.code(rest, Out.byte(0, Out.byte(64, o)))
    case Con{Em.Instr.flat_load{}, rest}:
      Out.code(rest, Out.byte(0, Out.byte(1, Out.byte(67, Out.byte(41, o)))))
    case Con{Em.Instr.flat_store{}, rest}:
      Out.code(rest, Out.byte(0, Out.byte(1, Out.byte(67, Out.byte(55, o)))))
    case Con{Em.Instr.flat_grow{}, rest}:
      Out.code(rest, Out.byte(1, Out.byte(64, o)))
    case Con{Em.Instr.flo{x, t}, rest}:
      Out.code(rest, Out.flo(Fo.Flo.code(x), t, o))

# o with the types and numbers of the locals of a function
def Out.locals(ls: Maybe<&2, U32>, o: Out) -> Out:
  match ls:
    case None{}:
      Out.byte(0, o)
    case Some{n}:
      Out.byte(126, Out.uleb(n, Out.byte(1, o)))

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
  Obj{0n, 0n, Nil{}, Tables{Nm.Trie.empty{}, Nm.Trie.empty{}, Nm.Trie.empty{}, Nm.Trie.empty{}}}

def Byte.put(b: U32, r: List<&2, U32>) -> List<&2, U32>:
  Con{b, r}

# how many bytes the unsigned LEB128 of x has
def Uleb.size(x: Nat) -> Nat:
  List.length(&2, U32, Lb.Leb.unsigned(~U32, ~Byte.put, U32.from_nat(x), Nil{}))

# the parts ps, the first one first, in front of r
def Parts.back(ps: List<&2, Part>, r: List<&2, Part>) -> List<&2, Part>:
  match ps:
    case Nil{}:
      r
    case Con{p, rest}:
      Parts.back(rest, Con{p, r})

# how many Part.four ps begins with, of eight, four and two
type Shape is Data:
  Shape.eight{}
  Shape.half{}
  Shape.pair{}
  Shape.one{}

def Parts.shape(ps: List<&2, Part>) -> Shape:
  match ps:
    case Con{Part.four{_}, Con{Part.four{_}, Con{Part.four{_}, Con{Part.four{_}, Con{Part.four{_}, Con{Part.four{_}, Con{Part.four{_}, Con{Part.four{_}, _}}}}}}}}:
      Shape.eight{}
    case Con{Part.four{_}, Con{Part.four{_}, Con{Part.four{_}, Con{Part.four{_}, _}}}}:
      Shape.half{}
    case Con{Part.four{_}, Con{Part.four{_}, _}}:
      Shape.pair{}
    case _:
      Shape.one{}

# the parts left to pack, and those packed, the last one first
type Pack is Data:
  Pack{ps: List<&2, Part>, r: List<&2, Part>}

def Pack.ps(k: Pack) -> List<&2, Part>:
  match k:
    case Pack{ps, _}:
      ps

def Pack.r(k: Pack) -> List<&2, Part>:
  match k:
    case Pack{_, r}:
      r

# the eight Part.four that ps begins with as one Part.eight in front of r, and the rest of ps
def Parts.eight(ps: List<&2, Part>, r: List<&2, Part>) -> Pack:
  match ps:
    case Con{Part.four{a}, Con{Part.four{b}, Con{Part.four{c}, Con{Part.four{d}, Con{Part.four{e}, Con{Part.four{f}, Con{Part.four{g}, Con{Part.four{h}, rest}}}}}}}}:
      Pack{rest, Con{Part.eight{a, b, c, d, e, f, g, h}, r}}
    case _:
      Pack{ps, r}

def Parts.half(ps: List<&2, Part>, r: List<&2, Part>) -> Pack:
  match ps:
    case Con{Part.four{a}, Con{Part.four{b}, Con{Part.four{c}, Con{Part.four{d}, rest}}}}:
      Pack{rest, Con{Part.half{a, b, c, d}, r}}
    case _:
      Pack{ps, r}

def Parts.pair(ps: List<&2, Part>, r: List<&2, Part>) -> Pack:
  match ps:
    case Con{Part.four{a}, Con{Part.four{b}, rest}}:
      Pack{rest, Con{Part.pair{a, b}, r}}
    case _:
      Pack{ps, r}

# the parts ps with the Part.four of each run in one Part.eight, Part.half and Part.pair, the
# most it can, after those of r, which come the last one first; n: how many parts may be left. s:
# the shape of ps. A part that is in no such run stays the cell that it is
def Parts.pack.go(n: Nat, s: Shape, +ps: List<&2, Part>, r: List<&2, Part>) -> List<&2, Part>:
  match n s:
    case 1n+m Shape.eight{}:
      +k = Parts.eight(ps, r)
      Parts.pack.go(m, Parts.shape(Pack.ps(k)), Pack.ps(k), Pack.r(k))
    case 1n+m Shape.half{}:
      +k = Parts.half(ps, r)
      Parts.pack.go(m, Parts.shape(Pack.ps(k)), Pack.ps(k), Pack.r(k))
    case 1n+m Shape.pair{}:
      +k = Parts.pair(ps, r)
      Parts.pack.go(m, Parts.shape(Pack.ps(k)), Pack.ps(k), Pack.r(k))
    case 1n+m Shape.one{}:
      match ps:
        case Con{p, +rest}:
          Parts.pack.go(m, Parts.shape(rest), rest, Con{p, r})
        case Nil{}:
          Parts.back(r, Nil{})
    case 0n _:
      Parts.back(r, ps)

# the parts ps of a body of n bytes, packed: a body has fewer parts than bytes, and one more
def Parts.pack(+n: Nat, +ps: List<&2, Part>) -> List<&2, Part>:
  Parts.pack.go(1n+n, Parts.shape(ps), ps, Nil{})

def Obj.with(o: Out, t: U32, n: Nat, size: Nat, bs: List<&2, Body>) -> Obj:
  match o:
    case Out{i, w, ps, +m, tb}:
      Obj{1n+n, Nat.add(Nat.add(Uleb.size(m), m), size), Con{Body{t, m, Parts.pack(m, Wait.parts(i, w, ps))}, bs}, tb}

# o with one more function
def Obj.add(b: Em.Body, o: Obj) -> Obj:
  match b o:
    case Em.Body{t, ls, xs} Obj{n, size, bs, tb}:
      Obj.with(Out.byte(11, Out.code(xs, Out.locals(ls, Out{0n, 0, Nil{}, 0n, tb}))), t, n, size, bs)

# o with the functions fs
def Obj.funs(fs: List<&2, Nt.Fun>, o: Obj) -> Obj:
  match fs:
    case Nil{}:
      o
    case Con{f, rest}:
      Obj.funs(rest, Obj.add(Em.Fun.put(f), o))

def Obj.of(fs: List<&2, Nt.Fun>) -> Obj:
  Obj.funs(fs, Obj.empty())

# Numbers
# -------
#
# A linker gives a number to each function and to each label of a program. For the
# names of an object it has these numbers at their places.

# the numbers of the functions of a home. The function u is where the bits of u + 1 say,
# from the lowest one on: 0 for lo, 1 for hi, and the highest one ends the way
type Fns is Data:
  Fns.none{}
  Fns.node{n: U32, lo: Fns, hi: Fns}

def Fns.if(here: Bool, zero: Bool, n: U32, lo: Unit -> U32, hi: Unit -> U32) -> U32:
  match here zero:
    case True{} _:
      n
    case False{} True{}:
      lo(Unit{})
    case False{} False{}:
      hi(Unit{})

# the number at the end of the way x
def Fns.go(t: Fns, +x: U32) -> U32:
  match t:
    case Fns.none{}:
      0
    case Fns.node{n, lo, hi}:
      Fns.if(U32.is_eq(x, 1), Nm.Bit.is_zero(x), n, y => Fns.go(lo, U32.shr(x)), y => Fns.go(hi, U32.shr(x)))

# that of the function u, or 0
def Fns.at(t: Fns, u: Nat) -> U32:
  Fns.go(t, U32.inc(U32.from_nat(u)))

# what a linker knows of the names of a table, by their places
type Row<-A: Data> is Data:
  Row.none{}
  Row.node{x: A, lo: Row<A>, hi: Row<A>}

# what it knows of the name at p, or d
def Row.at(-A: Data, p: Place, r: Row<A>, d: A) -> A:
  match p r:
    case Place.here{} Row.node{x, _, _}:
      x
    case Place.lo{q} Row.node{_, lo, _}:
      Row.at(A, q, lo, d)
    case Place.hi{q} Row.node{_, _, hi}:
      Row.at(A, q, hi, d)
    case _ _:
      d

# the same for the tables of an object: the numbers of the labels, and of the functions
# of the defs
type Rows is Data:
  Rows{ls: Row<U32>, cs: Row<Fns>, vs: Row<Fns>, ts: Row<Fns>}

def Rows.side(s: Nt.Side, r: Rows) -> Row<Fns>:
  match s r:
    case Nt.Side.call{} Rows{_, cs, _, _}:
      cs
    case Nt.Side.value{} Rows{_, _, vs, _}:
      vs
    case Nt.Side.tree{} Rows{_, _, _, ts}:
      ts

# the number of the function u of the set s of the def at the place p
def Rows.fn(s: Nt.Side, p: Place, u: Nat, r: Rows) -> U32:
  Fns.at(Row.at(Fns, p, Rows.side(s, r), Fns.none{}), u)

# the number of the label at the place p
def Rows.kind(p: Place, r: Rows) -> U32:
  match r:
    case Rows{ls, _, _, _}:
      Row.at(U32, p, ls, 0)

# Bytes of functions
# ------------------

# the four bytes in w, the lowest one first
def Four(+w: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  By.Put(w, By.Put(U32.shrn(w, 8n), By.Put(U32.shrn(w, 16n), By.Put(U32.shrn(w, 24n), r))))

# the LEB128 of x in 4 bytes, for x < 2^27
def Leb4(+x: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  By.Put(Lb.Leb.more(x), By.Put(Lb.Leb.more(U32.shrn(x, 7n)), By.Put(Lb.Leb.more(U32.shrn(x, 14n)), By.Put(U32.shrn(x, 21n), r))))

# the first 4 bytes of the LEB128 of a number with the low half x < 2^28, when there are
# more
def Low4(+x: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  By.Put(Lb.Leb.more(x), By.Put(Lb.Leb.more(U32.shrn(x, 7n)), By.Put(Lb.Leb.more(U32.shrn(x, 14n)), By.Put(Lb.Leb.more(U32.shrn(x, 21n)), r))))

def Sign.byte(is_neg: Bool) -> U32:
  match is_neg:
    case False{}:
      0
    case True{}:
      127

# the signed LEB128 of a number of 64 bits, in n bytes and one more, which holds the
# sign
def Leb10(n: Nat, +hi: U32, +lo: U32, is_neg: Bool, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      By.Put(Sign.byte(is_neg), r)
    case 1n+p:
      By.Put(Lb.Leb.more(lo), Leb10(p, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo), is_neg, r))

def Ctor.bytes(+hi: U32, lo: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Leb10(9n, hi, lo, U32.is_ge(hi, 2147483648), r)

# the bytes of the parts ps, the last one of which comes first, then r
def Parts.bytes(ps: List<&2, Part>, +t: Rows, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match ps:
    case Nil{}:
      r
    case Con{Part.four{w}, rest}:
      Parts.bytes(rest, t, Four(w, r))
    case Con{Part.eight{a, b, c, d, e, f, g, h}, rest}:
      Parts.bytes(rest, t, Four(h, Four(g, Four(f, Four(e, Four(d, Four(c, Four(b, Four(a, r)))))))))
    case Con{Part.half{a, b, c, d}, rest}:
      Parts.bytes(rest, t, Four(d, Four(c, Four(b, Four(a, r)))))
    case Con{Part.pair{a, b}, rest}:
      Parts.bytes(rest, t, Four(b, Four(a, r)))
    case Con{Part.byte{b}, rest}:
      Parts.bytes(rest, t, By.Put(b, r))
    case Con{Part.two{+w}, rest}:
      Parts.bytes(rest, t, By.Put(w, By.Put(U32.shrn(w, 8n), r)))
    case Con{Part.three{+w}, rest}:
      Parts.bytes(rest, t, By.Put(w, By.Put(U32.shrn(w, 8n), By.Put(U32.shrn(w, 16n), r))))
    case Con{Part.fn{s, p, u}, rest}:
      Parts.bytes(rest, t, Leb4(Rows.fn(s, p, u, t), r))
    case Con{Part.kind{p}, rest}:
      Parts.bytes(rest, t, Leb4(Rows.kind(p, t), r))
    case Con{Part.fn_low{s, p, u}, rest}:
      Parts.bytes(rest, t, Low4(Rows.fn(s, p, u, t), r))
    case Con{Part.kind_low{p}, rest}:
      Parts.bytes(rest, t, Low4(Rows.kind(p, t), r))
    case Con{Part.ctor{p, flags, lo}, rest}:
      Parts.bytes(rest, t, Ctor.bytes(Em.Hi(Rows.kind(p, t), flags), lo, r))

# the function b after its size, then r
def Body.bytes(b: Body, +t: Rows, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match b:
    case Body{_, size, ps}:
      By.Uleb.nat(size, Parts.bytes(ps, t, r))

# how many bytes this is
def Body.room(b: Body) -> Nat:
  match b:
    case Body{_, +size, _}:
      Nat.add(Uleb.size(size), size)

# a function for a number that no function has: it traps
def Body.filler() -> Body:
  Body{0, 3n, [Part.byte{11}, Part.byte{0}, Part.byte{0}]}

# Homes
# -----

def Table.homes(+s: Nt.Side, t: Nm.Trie<Place>, r: List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  match t:
    case Nm.Trie.empty{}:
      r
    case Nm.Trie.node{_, k, _, lo, hi}:
      Con{Nt.Home.def{s, k}, Table.homes(s, lo, Table.homes(s, hi, r))}

# the homes of the functions that o uses, each of them once, then r
def Obj.homes(o: Obj, r: List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  match o:
    case Obj{_, _, _, Tables{_, cs, vs, ts}}:
      Table.homes(Nt.Side.call{}, cs, Table.homes(Nt.Side.value{}, vs, Table.homes(Nt.Side.tree{}, ts, r)))
