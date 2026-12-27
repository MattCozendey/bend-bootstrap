import Base
import ../../Shared/f32.bend as F32
import ../../Shared/shared.bend as Sd
import ../Names/impl.bend as Nm
import ../Native/impl.bend as Nt
import ../Flow/impl.bend as Fl

# Recode
# ======
#
# Whether one code of Flow can take the place of another. Same.code walks the old code and the new
# one together. When it says yes, the new code gives what the old one gives, in no more words
# (proofs/). It can say no to a code that is right. So the code that makes a new code needs no
# proof: a wrong one is only thrown away.
#
# For each level of the old code it knows the level of the new one that has the same value, or
# nothing. The new code may leave out an operation of the old code, take a level that has the same
# operation, and read or write an array at a wrapped index in one step.

# Values
# ------

# a value with no cell, in parts that are easy to compare
type Token is Data:
  Token{t: Nat, k: List<&2, Word(8n)>, n: Nat, x: U32, f: Nt.Fn}

def Token.name(t: Nat, k: List<&2, Word(8n)>) -> Maybe<&2, Token>:
  Some{Token{t, k, 0n, 0, Nt.Fn.rt{0n}}}

def Token.fn(t: Nat, f: Nt.Fn) -> Maybe<&2, Token>:
  Some{Token{t, Nil{}, 0n, 0, f}}

def Val.token(v: Fl.Val) -> Maybe<&2, Token>:
  match v:
    case Fl.Val.lab{k}:
      Token.name(0n, k)
    case Fl.Val.rfl{}:
      Token.name(1n, Nil{})
    case Fl.Val.opq{}:
      Token.name(2n, Nil{})
    case Fl.Val.nil{}:
      Token.name(3n, Nil{})
    case Fl.Val.ctor{k, Fl.Val.nil{}}:
      Token.name(4n, k)
    case Fl.Val.odd{k}:
      Token.name(5n, k)
    case Fl.Val.nat{n}:
      Some{Token{6n, Nil{}, n, 0, Nt.Fn.rt{0n}}}
    case Fl.Val.u32{x}:
      Some{Token{7n, Nil{}, 0n, x, Nt.Fn.rt{0n}}}
    case Fl.Val.fun{f, Fl.Val.nil{}}:
      Token.fn(8n, f)
    case Fl.Val.exp{f, Fl.Val.nil{}}:
      Token.fn(9n, f)
    case _:
      None{}

def Token.same(a: Maybe<&2, Token>, b: Maybe<&2, Token>) -> Bool:
  match a b:
    case Some{Token{t, k, n, x, f}} Some{Token{u, j, m, y, g}}:
      Nat.is_eq(t, u) && (Nm.Name.same(k, j) && (Nat.is_eq(n, m) && (U32.is_eq(x, y) && Nt.Fn.is_eq(f, g))))
    case _ _:
      False{}

def Val.same(v: Fl.Val, w: Fl.Val) -> Bool:
  Token.same(Val.token(v), Val.token(w))

# Levels
# ------

# for each level of the old code, the level of the new one with the same value
def Levels() -> Data:
  List<&2, Maybe<&2, Nat>>

def Level.is(l: Maybe<&2, Nat>, j: Nat) -> Bool:
  match l:
    case Some{i}:
      Nat.is_eq(i, j)
    case None{}:
      False{}

def Level.at(ls: Levels(), i: Nat, j: Nat) -> Bool:
  match ls i:
    case Nil{} _:
      False{}
    case Con{l, _} 0n:
      Level.is(l, j)
    case Con{_, rest} 1n+p:
      Level.at(rest, p, j)

# one level more, which the new code has at l
def Levels.add(ls: Levels(), l: Maybe<&2, Nat>) -> Levels():
  List.append(&2, Maybe<&2, Nat>, ls, [l])

def Levels.from(r: Nat, +m: Nat) -> Levels():
  match r:
    case 0n:
      Nil{}
    case 1n+p:
      Con{Some{m}, Levels.from(p, 1n+m)}

# r levels more in both codes. m: the next level of the new one
def Levels.more(ls: Levels(), r: Nat, m: Nat) -> Levels():
  List.append(&2, Maybe<&2, Nat>, ls, Levels.from(r, m))

# whether the atom a of the old code has the value of the atom b of the new one
def Atom.is(ls: Levels(), a: Fl.Atom, b: Fl.Atom) -> Bool:
  match a b:
    case Fl.Atom.loc{i} Fl.Atom.loc{j}:
      Level.at(ls, i, j)
    case Fl.Atom.imm{v} Fl.Atom.imm{w}:
      Val.same(v, w)
    case _ _:
      False{}

def Atoms.are(+ls: Levels(), as: List<&2, Fl.Atom>, bs: List<&2, Fl.Atom>) -> Bool:
  match as bs:
    case Nil{} Nil{}:
      True{}
    case Con{a, r} Con{b, s}:
      Atom.is(ls, a, b) && Atoms.are(ls, r, s)
    case _ _:
      False{}

def Atom.is_loc(a: Fl.Atom, i: Nat) -> Bool:
  match a:
    case Fl.Atom.loc{j}:
      Nat.is_eq(j, i)
    case Fl.Atom.imm{_}:
      False{}

def Atom.is_one(a: Fl.Atom) -> Bool:
  match a:
    case Fl.Atom.imm{Fl.Val.u32{x}}:
      U32.is_eq(x, 1)
    case _:
      False{}

# Operations
# ----------

def Count.tag(c: Nt.Count) -> Nat:
  match c:
    case Nt.Count.ones{}:
      0n
    case Nt.Count.zeros{}:
      1n
    case Nt.Count.log{}:
      2n

def Flo.tag(o: F32.Flo) -> Nat:
  match o:
    case F32.Flo.add{}:
      0n
    case F32.Flo.sub{}:
      1n
    case F32.Flo.mul{}:
      2n
    case F32.Flo.div{}:
      3n
    case F32.Flo.sqrt{}:
      4n
    case F32.Flo.floor{}:
      5n
    case F32.Flo.ceil{}:
      6n
    case F32.Flo.trunc{}:
      7n
    case F32.Flo.convert{}:
      8n

def Prim.tag(p: Nt.Prim) -> Nat:
  match p:
    case Nt.Prim.nat_add{}:
      0n
    case Nt.Prim.nat_sub{}:
      1n
    case Nt.Prim.nat_mul{}:
      2n
    case Nt.Prim.nat_double{}:
      3n
    case Nt.Prim.nat_pred{}:
      4n
    case Nt.Prim.nat_div{}:
      5n
    case Nt.Prim.nat_mod{}:
      6n
    case Nt.Prim.u32_add{}:
      7n
    case Nt.Prim.u32_sub{}:
      8n
    case Nt.Prim.u32_mul{}:
      9n
    case Nt.Prim.u32_div{}:
      10n
    case Nt.Prim.u32_mod{}:
      11n
    case Nt.Prim.u32_and{}:
      12n
    case Nt.Prim.u32_or{}:
      13n
    case Nt.Prim.u32_xor{}:
      14n
    case Nt.Prim.u32_not{}:
      15n
    case Nt.Prim.u32_inc{}:
      16n
    case Nt.Prim.u32_shl{}:
      17n
    case Nt.Prim.u32_shr{}:
      18n
    case Nt.Prim.u32_shln{}:
      19n
    case Nt.Prim.u32_shrn{}:
      20n
    case Nt.Prim.u32_to_nat{}:
      21n
    case Nt.Prim.u32_count{_}:
      22n
    case Nt.Prim.u32_from_nat{}:
      23n
    case Nt.Prim.u32_fit{_}:
      24n
    case Nt.Prim.word_u32{_}:
      25n
    case Nt.Prim.word_nat{_}:
      26n
    case Nt.Prim.u32_word{}:
      27n
    case Nt.Prim.word_tail{_}:
      28n
    case Nt.Prim.f32{_}:
      29n

def Prim.arg(p: Nt.Prim) -> Nat:
  match p:
    case Nt.Prim.u32_count{c}:
      Count.tag(c)
    case Nt.Prim.u32_fit{n}:
      n
    case Nt.Prim.word_u32{n}:
      n
    case Nt.Prim.word_nat{n}:
      n
    case Nt.Prim.word_tail{n}:
      n
    case Nt.Prim.f32{o}:
      Flo.tag(o)
    case _:
      0n

def Prim.same(+p: Nt.Prim, +q: Nt.Prim) -> Bool:
  Nat.is_eq(Prim.tag(p), Prim.tag(q)) && Nat.is_eq(Prim.arg(p), Prim.arg(q))

def Rel.same(r: Nt.Rel, s: Nt.Rel) -> Bool:
  match r s:
    case Nt.Rel.eq{} Nt.Rel.eq{}:
      True{}
    case Nt.Rel.lt{} Nt.Rel.lt{}:
      True{}
    case Nt.Rel.bit{} Nt.Rel.bit{}:
      True{}
    case _ _:
      False{}

def Op.is(+ls: Levels(), o: Fl.Op, p: Fl.Op) -> Bool:
  match o p:
    case Fl.Op.tup{q, a, b} Fl.Op.tup{r, c, d}:
      Nt.Quan.is_eq(q, r) && (Atom.is(ls, a, c) && Atom.is(ls, b, d))
    case Fl.Op.con{a, b} Fl.Op.con{c, d}:
      Atom.is(ls, a, c) && Atom.is(ls, b, d)
    case Fl.Op.ctor{k, as} Fl.Op.ctor{j, bs}:
      Nm.Name.same(k, j) && Atoms.are(ls, as, bs)
    case Fl.Op.fun{f, as} Fl.Op.fun{g, bs}:
      Nt.Fn.is_eq(f, g) && Atoms.are(ls, as, bs)
    case Fl.Op.exp{f, as} Fl.Op.exp{g, bs}:
      Nt.Fn.is_eq(f, g) && Atoms.are(ls, as, bs)
    case Fl.Op.prim{t, a, b} Fl.Op.prim{u, c, d}:
      Prim.same(t, u) && (Atom.is(ls, a, c) && Atom.is(ls, b, d))
    case Fl.Op.pick{r, a, b, x, y} Fl.Op.pick{s, c, d, z, w}:
      Rel.same(r, s) && (Atom.is(ls, a, c) && (Atom.is(ls, b, d) && (Atom.is(ls, x, z) && Atom.is(ls, y, w))))
    case Fl.Op.whole{x} Fl.Op.whole{y}:
      Atom.is(ls, x, y)
    case _ _:
      False{}

# an operation of the new code, and the level that has what it gives
type Seen is Data:
  Seen{p: Fl.Op, j: Nat}

def Seens() -> Data:
  List<&2, Seen>

def Seens.more(ks: Seens(), p: Fl.Op, j: Nat) -> Seens():
  match p:
    case Fl.Op.prim{t, a, b}:
      Con{Seen{Fl.Op.prim{t, a, b}, j}, ks}
    case Fl.Op.pick{r, a, b, x, y}:
      Con{Seen{Fl.Op.pick{r, a, b, x, y}, j}, ks}
    case _:
      ks

def Seen.if(b: Bool, j: Nat, rest: Unit -> Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match b:
    case True{}:
      Some{j}
    case False{}:
      rest(Unit{})

# the level of the new code that has what o gives
def Seens.find(ks: Seens(), +ls: Levels(), +o: Fl.Op) -> Maybe<&2, Nat>:
  match ks:
    case Nil{}:
      None{}
    case Con{Seen{p, j}, rest}:
      Seen.if(Op.is(ls, o, p), j, u => Seens.find(rest, ls, o))

# whether the atom names no function: the homes of a program are found by the names in its blocks
def Atom.is_plain(a: Fl.Atom) -> Bool:
  match a:
    case Fl.Atom.loc{_}:
      True{}
    case Fl.Atom.imm{Fl.Val.u32{_}}:
      True{}
    case Fl.Atom.imm{Fl.Val.nat{_}}:
      True{}
    case Fl.Atom.imm{Fl.Val.ctor{_, Fl.Val.nil{}}}:
      True{}
    case _:
      False{}

# whether the new code may leave o out
def Op.is_plain(o: Fl.Op) -> Bool:
  match o:
    case Fl.Op.prim{_, _, _}:
      True{}
    case Fl.Op.pick{_, _, _, x, y}:
      Atom.is_plain(x) && Atom.is_plain(y)
    case _:
      False{}

# Wrapped indices
# ---------------
#
# Array.get and Array.set of Base take the size n of an array, and then the element x & (n - 1).
# The new code does this in one step (Code.at and Code.put with no size). When this step gives
# nothing, the new code goes on as the old one from the size on. So the walk goes on with two new
# codes until the old one gets to the array.

# what the walk knows of the old code after the size of the array
type Wrap is Data:
  Wrap{
    # what the new code writes; None{}: it reads
    v: Maybe<&2, Fl.Atom>,
    # the old code has read the element, and is about to write it
    got: Bool,
    # the array and the index of the new code
    a: Fl.Atom,
    x: Fl.Atom,
    # levels of the old code: the size, the size less 1, and the index
    n: Nat,
    s: Maybe<&2, Nat>,
    i: Maybe<&2, Nat>,
    # its next level
    l: Nat,
    # the new code when its step gives nothing: the levels, and the next one
    f: Fl.Code,
    ls: Levels(),
    m: Nat}

# just after the size, which is at the level n
def Wrap.start(v: Maybe<&2, Fl.Atom>, a: Fl.Atom, x: Fl.Atom, +n: Nat, f: Fl.Code, ls: Levels(), m: Nat) -> Wrap:
  Wrap{v, False{}, a, x, n, None{}, None{}, 1n+n, f, ls, m}

def Sub.is(n: Nat, a: Fl.Atom, b: Fl.Atom) -> Bool:
  Atom.is_loc(a, n) && Atom.is_one(b)

def Level.has(l: Maybe<&2, Nat>, a: Fl.Atom) -> Bool:
  match l:
    case Some{i}:
      Atom.is_loc(a, i)
    case None{}:
      False{}

def Level.or(b: Bool, l: Nat, o: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match b:
    case True{}:
      Some{l}
    case False{}:
      o

# the level l is the size less 1
def Wrap.sub(+n: Nat, s: Maybe<&2, Nat>, l: Nat, o: Fl.Op) -> Maybe<&2, Nat>:
  match o:
    case Fl.Op.prim{Nt.Prim.u32_sub{}, a, b}:
      Level.or(Sub.is(n, a, b), l, s)
    case _:
      s

# the level l is the index. ls: the levels of the new code
def Wrap.and(s: Maybe<&2, Nat>, x: Fl.Atom, ls: Levels(), i: Maybe<&2, Nat>, l: Nat, o: Fl.Op) -> Maybe<&2, Nat>:
  match o:
    case Fl.Op.prim{Nt.Prim.u32_and{}, a, b}:
      Level.or(Atom.is(ls, a, x) && Level.has(s, b), l, i)
    case _:
      i

# the old code takes the element at the wrapped index of the array of the new one
def Wrap.is(ls: Levels(), a: Fl.Atom, n: Nat, i: Maybe<&2, Nat>, b: Fl.Atom, k: Fl.Atom, j: Fl.Atom) -> Bool:
  Atom.is(ls, b, a) && (Atom.is_loc(k, n) && Level.has(i, j))

def Write.is(ls: Levels(), v: Maybe<&2, Fl.Atom>, w: Fl.Atom) -> Bool:
  match v:
    case Some{b}:
      Atom.is(ls, w, b)
    case None{}:
      False{}

# Codes
# -----
#
# Is.x: whether d is the instruction x with the same values. ls: the levels of the old code in d

def Is.op(ls: Levels(), o: Fl.Op, d: Fl.Code) -> Bool:
  match d:
    case Fl.Code.op{o1, _}:
      Op.is(ls, o, o1)
    case _:
      False{}

def Is.push(ls: Levels(), f: Nt.Fn, as: List<&2, Fl.Atom>, d: Fl.Code) -> Bool:
  match d:
    case Fl.Code.push{f1, as1, _}:
      Nt.Fn.is_eq(f, f1) && Atoms.are(ls, as, as1)
    case _:
      False{}

def Is.open(ls: Levels(), a: Fl.Atom, d: Fl.Code) -> Bool:
  match d:
    case Fl.Code.open{a1, _}:
      Atom.is(ls, a, a1)
    case _:
      False{}

def Is.split(ls: Levels(), q: Bool, a: Fl.Atom, d: Fl.Code) -> Bool:
  match d:
    case Fl.Code.split{q1, a1, _}:
      Nt.Bool.is_eq(q, q1) && Atom.is(ls, a, a1)
    case _:
      False{}

def Is.unpair(ls: Levels(), a: Fl.Atom, d: Fl.Code) -> Bool:
  match d:
    case Fl.Code.unpair{a1, _}:
      Atom.is(ls, a, a1)
    case _:
      False{}

def Is.pair(ls: Levels(), q: Bool, a: Fl.Atom, d: Fl.Code) -> Bool:
  match d:
    case Fl.Code.pair{q1, a1, _}:
      Nt.Bool.is_eq(q, q1) && Atom.is(ls, a, a1)
    case _:
      False{}

def Is.data(ls: Levels(), a: Fl.Atom, d: Fl.Code) -> Bool:
  match d:
    case Fl.Code.data{a1, _}:
      Atom.is(ls, a, a1)
    case _:
      False{}

def Is.rfl(ls: Levels(), a: Fl.Atom, d: Fl.Code) -> Bool:
  match d:
    case Fl.Code.rfl{a1, _}:
      Atom.is(ls, a, a1)
    case _:
      False{}

def Is.mat(ls: Levels(), a: Fl.Atom, k: List<&2, Word(8n)>, d: Fl.Code) -> Bool:
  match d:
    case Fl.Code.mat{a1, k1, _, _}:
      Atom.is(ls, a, a1) && Nm.Name.same(k, k1)
    case _:
      False{}

def Is.norm(ls: Levels(), a: Fl.Atom, d: Fl.Code) -> Bool:
  match d:
    case Fl.Code.norm{a1, _}:
      Atom.is(ls, a, a1)
    case _:
      False{}

def Is.arm(ls: Levels(), a: Fl.Atom, k: List<&2, Word(8n)>, n: Nat, d: Fl.Code) -> Bool:
  match d:
    case Fl.Code.arm{a1, k1, n1, _, _, _}:
      Atom.is(ls, a, a1) && (Nm.Name.same(k, k1) && Nat.is_eq(n, n1))
    case _:
      False{}

def Is.more(ls: Levels(), a: Fl.Atom, d: Fl.Code) -> Bool:
  match d:
    case Fl.Code.more{a1, _, _}:
      Atom.is(ls, a, a1)
    case _:
      False{}

def Is.num(ls: Levels(), t: Nt.Num, a: Fl.Atom, d: Fl.Code) -> Bool:
  match d:
    case Fl.Code.num{t1, a1, _, _}:
      Nt.Num.is_eq(t, t1) && Atom.is(ls, a, a1)
    case _:
      False{}

def Is.test(+ls: Levels(), r: Nt.Rel, a: Fl.Atom, b: Fl.Atom, d: Fl.Code) -> Bool:
  match d:
    case Fl.Code.test{r1, a1, b1, _, _}:
      Rel.same(r, r1) && (Atom.is(ls, a, a1) && Atom.is(ls, b, b1))
    case _:
      False{}

def Is.len(ls: Levels(), a: Fl.Atom, d: Fl.Code) -> Bool:
  match d:
    case Fl.Code.len{a1, _, _}:
      Atom.is(ls, a, a1)
    case _:
      False{}

def Is.at(+ls: Levels(), a: Fl.Atom, n: Fl.Atom, i: Fl.Atom, d: Fl.Code) -> Bool:
  match d:
    case Fl.Code.at{a1, n1, i1, _, _}:
      Atom.is(ls, a, a1) && (Atom.is(ls, n, n1) && Atom.is(ls, i, i1))
    case _:
      False{}

def Is.put(+ls: Levels(), a: Fl.Atom, n: Fl.Atom, i: Fl.Atom, v: Fl.Atom, d: Fl.Code) -> Bool:
  match d:
    case Fl.Code.put{a1, n1, i1, v1, _, _}:
      Atom.is(ls, a, a1) && (Atom.is(ls, n, n1) && (Atom.is(ls, i, i1) && Atom.is(ls, v, v1)))
    case _:
      False{}

def Is.ret(ls: Levels(), a: Fl.Atom, d: Fl.Code) -> Bool:
  match d:
    case Fl.Code.ret{a1}:
      Atom.is(ls, a, a1)
    case _:
      False{}

def Is.eval(ls: Levels(), a: Fl.Atom, d: Fl.Code) -> Bool:
  match d:
    case Fl.Code.eval{a1}:
      Atom.is(ls, a, a1)
    case _:
      False{}

def Is.app(+ls: Levels(), q: Bool, a: Fl.Atom, b: Fl.Atom, d: Fl.Code) -> Bool:
  match d:
    case Fl.Code.app{q1, a1, b1}:
      Nt.Bool.is_eq(q, q1) && (Atom.is(ls, a, a1) && Atom.is(ls, b, b1))
    case _:
      False{}

def Is.apply(+ls: Levels(), q: Bool, a: Fl.Atom, b: Fl.Atom, d: Fl.Code) -> Bool:
  match d:
    case Fl.Code.apply{q1, a1, b1}:
      Nt.Bool.is_eq(q, q1) && (Atom.is(ls, a, a1) && Atom.is(ls, b, b1))
    case _:
      False{}

def Is.jump(ls: Levels(), f: Nt.Fn, as: List<&2, Fl.Atom>, d: Fl.Code) -> Bool:
  match d:
    case Fl.Code.jump{f1, as1}:
      Nt.Fn.is_eq(f, f1) && Atoms.are(ls, as, as1)
    case _:
      False{}

def Is.min(+ls: Levels(), a: Fl.Atom, b: Fl.Atom, d: Fl.Code) -> Bool:
  match d:
    case Fl.Code.min{a1, b1}:
      Atom.is(ls, a, a1) && Atom.is(ls, b, b1)
    case _:
      False{}

def Is.stuck(d: Fl.Code) -> Bool:
  match d:
    case Fl.Code.stuck{}:
      True{}
    case _:
      False{}

# the code after the first instruction of d, when its test says yes
def Code.one(d: Fl.Code) -> Fl.Code:
  match d:
    case Fl.Code.op{_, c}:
      c
    case Fl.Code.push{_, _, c}:
      c
    case Fl.Code.open{_, c}:
      c
    case Fl.Code.split{_, _, c}:
      c
    case Fl.Code.unpair{_, c}:
      c
    case Fl.Code.pair{_, _, c}:
      c
    case Fl.Code.data{_, c}:
      c
    case Fl.Code.rfl{_, c}:
      c
    case Fl.Code.mat{_, _, c, _}:
      c
    case Fl.Code.norm{_, c}:
      c
    case Fl.Code.arm{_, _, _, c, _, _}:
      c
    case Fl.Code.more{_, c, _}:
      c
    case Fl.Code.num{_, _, c, _}:
      c
    case Fl.Code.test{_, _, _, c, _}:
      c
    case Fl.Code.len{_, c, _}:
      c
    case Fl.Code.at{_, _, _, c, _}:
      c
    case Fl.Code.put{_, _, _, _, c, _}:
      c
    case _:
      Fl.Code.stuck{}

# the same when it says no
def Code.two(d: Fl.Code) -> Fl.Code:
  match d:
    case Fl.Code.mat{_, _, _, c}:
      c
    case Fl.Code.arm{_, _, _, _, c, _}:
      c
    case Fl.Code.more{_, _, c}:
      c
    case Fl.Code.num{_, _, _, c}:
      c
    case Fl.Code.test{_, _, _, _, c}:
      c
    case Fl.Code.len{_, _, c}:
      c
    case Fl.Code.at{_, _, _, _, c}:
      c
    case Fl.Code.put{_, _, _, _, _, c}:
      c
    case _:
      Fl.Code.stuck{}

# the last code of Code.arm
def Code.three(d: Fl.Code) -> Fl.Code:
  match d:
    case Fl.Code.arm{_, _, _, _, _, c}:
      c
    case _:
      Fl.Code.stuck{}

# what is known after the first instruction of d, which gives the level j
def Seens.next(ks: Seens(), d: Fl.Code, j: Nat) -> Seens():
  match d:
    case Fl.Code.op{p, _}:
      Seens.more(ks, p, j)
    case _:
      ks

# where the walk is
type Mode is Data:
  Mode.same{}
  Mode.wrap{w: Wrap}

def Wrap.if(b: Bool, w: Wrap) -> Maybe<&2, Wrap>:
  match b:
    case True{}:
      Some{w}
    case False{}:
      None{}

# whether the atom has a value in a code whose next level is m
def Atom.is_there(a: Fl.Atom, m: Nat) -> Bool:
  match a:
    case Fl.Atom.loc{i}:
      Nat.is_lt(i, m)
    case Fl.Atom.imm{_}:
      True{}

# d reads or writes at a wrapped index, and h goes on after the size of the array a. ls: the old
# levels before the size; m: the next level of d
def Mode.near(+ls: Levels(), +a: Fl.Atom, d: Fl.Code, +m: Nat) -> Maybe<&2, Wrap>:
  match d:
    case Fl.Code.at{+b, k, +x, _, Fl.Code.len{c, f, _}}:
      Wrap.if(Atom.is(ls, a, b) && (Fl.Atom.is_nil(k) && (Atom.is(ls, a, c) && Atom.is_there(x, m))), Wrap.start(None{}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Levels.more(ls, 1n, m), 1n+m))
    case Fl.Code.put{+b, k, +x, +v, _, Fl.Code.len{c, f, _}}:
      Wrap.if(Atom.is(ls, a, b) && (Fl.Atom.is_nil(k) && (Atom.is(ls, a, c) && (Atom.is_there(x, m) && Atom.is_there(v, m)))), Wrap.start(Some{v}, b, x, List.length(&2, Maybe<&2, Nat>, ls), f, Levels.more(ls, 1n, m), 1n+m))
    case _:
      None{}

def Near.if(w: Maybe<&2, Wrap>, x: Unit -> Bool, y: Wrap -> Bool) -> Bool:
  match w:
    case Some{w0}:
      y(w0)
    case None{}:
      x(Unit{})

def Bool.if(b: Bool, x: Unit -> Bool, y: Unit -> Bool) -> Bool:
  match b:
    case True{}:
      x(Unit{})
    case False{}:
      y(Unit{})

# whether d does what c does. ls: the levels of c in d; m: the next level of d; ks: what d has done.
# In a wrap d is the code that gets the element, whose level is m
def Same.code(c: Fl.Code, t: Mode, +d: Fl.Code, +ls: Levels(), +m: Nat, +ks: Seens()) -> Bool:
  match c t:
    case Fl.Code.op{+o, +c1} Mode.wrap{Wrap{+v, +got, +a, +x, +n, +s, +i, +l, +f, +zs, +z}}:
      Is.op(zs, o, f) &&
        Same.code(c1, Mode.wrap{Wrap{v, got, a, x, n, Wrap.sub(n, s, l, o), Wrap.and(s, x, ls, i, l, o), 1n+l, Code.one(f), Levels.add(zs, Some{z}), 1n+z}}, d, Levels.add(ls, None{}), m, ks)
    case Fl.Code.at{+b, +k, +j, +h, +e} Mode.wrap{Wrap{None{}, _, +a, _, +n, _, +i, _, +f, +zs, +z}}:
      Wrap.is(ls, a, n, i, b, k, j) && (Same.code(h, Mode.same{}, d, Levels.add(ls, Some{m}), 1n+m, ks) && Same.code(e, Mode.same{}, f, zs, z, ks))
    case Fl.Code.at{+b, +k, +j, +h, +e} Mode.wrap{Wrap{Some{+v}, False{}, +a, +x, +n, +s, +i, +l, +f, +zs, +z}}:
      Wrap.is(ls, a, n, i, b, k, j) && (Is.at(zs, b, k, j, f) &&
        (Same.code(h, Mode.wrap{Wrap{Some{v}, True{}, a, x, n, s, i, 1n+l, Code.one(f), Levels.add(zs, Some{z}), 1n+z}}, d, Levels.add(ls, None{}), m, ks) && Same.code(e, Mode.same{}, Code.two(f), zs, z, ks)))
    case Fl.Code.put{+b, +k, +j, +w, +h, +e} Mode.wrap{Wrap{+v, True{}, +a, +x, +n, _, +i, _, +f, +zs, +z}}:
      Wrap.is(ls, a, n, i, b, k, j) && (Write.is(ls, v, w) && (Same.code(h, Mode.same{}, d, Levels.add(ls, Some{m}), 1n+m, ks) && Same.code(e, Mode.same{}, f, zs, z, ks)))
    case _ Mode.wrap{_}:
      False{}
    case Fl.Code.op{+o, +c1} Mode.same{}:
      Bool.if(Is.op(ls, o, d), u => Same.code(c1, Mode.same{}, Code.one(d), Levels.add(ls, Some{m}), 1n+m, Seens.next(ks, d, m)),
        u => Op.is_plain(o) && Same.code(c1, Mode.same{}, d, Levels.add(ls, Seens.find(ks, ls, o)), m, ks))
    case Fl.Code.push{f, as, +c1} Mode.same{}:
      Is.push(ls, f, as, d) && Same.code(c1, Mode.same{}, Code.one(d), ls, m, ks)
    case Fl.Code.open{a, +c1} Mode.same{}:
      Is.open(ls, a, d) && Same.code(c1, Mode.same{}, Code.one(d), Levels.more(ls, 2n, m), 2n+m, ks)
    case Fl.Code.split{q, a, +c1} Mode.same{}:
      Is.split(ls, q, a, d) && Same.code(c1, Mode.same{}, Code.one(d), Levels.more(ls, 2n, m), 2n+m, ks)
    case Fl.Code.unpair{a, +c1} Mode.same{}:
      Is.unpair(ls, a, d) && Same.code(c1, Mode.same{}, Code.one(d), Levels.more(ls, 3n, m), 3n+m, ks)
    case Fl.Code.pair{q, a, +c1} Mode.same{}:
      Is.pair(ls, q, a, d) && Same.code(c1, Mode.same{}, Code.one(d), Levels.more(ls, 2n, m), 2n+m, ks)
    case Fl.Code.data{a, +c1} Mode.same{}:
      Is.data(ls, a, d) && Same.code(c1, Mode.same{}, Code.one(d), ls, m, ks)
    case Fl.Code.rfl{a, +c1} Mode.same{}:
      Is.rfl(ls, a, d) && Same.code(c1, Mode.same{}, Code.one(d), ls, m, ks)
    case Fl.Code.mat{a, k, +h, +e} Mode.same{}:
      Is.mat(ls, a, k, d) && (Same.code(h, Mode.same{}, Code.one(d), ls, m, ks) && Same.code(e, Mode.same{}, Code.two(d), ls, m, ks))
    case Fl.Code.norm{a, +c1} Mode.same{}:
      Is.norm(ls, a, d) && Same.code(c1, Mode.same{}, Code.one(d), Levels.more(ls, 1n, m), 1n+m, ks)
    case Fl.Code.arm{a, k, +n, +h, +o, +e} Mode.same{}:
      Is.arm(ls, a, k, n, d) && (Same.code(h, Mode.same{}, Code.one(d), Levels.more(ls, n, m), Nat.add(n, m), ks) &&
          (Same.code(o, Mode.same{}, Code.two(d), ls, m, ks) && Same.code(e, Mode.same{}, Code.three(d), ls, m, ks)))
    case Fl.Code.more{a, +h, +e} Mode.same{}:
      Is.more(ls, a, d) && (Same.code(h, Mode.same{}, Code.one(d), ls, m, ks) && Same.code(e, Mode.same{}, Code.two(d), ls, m, ks))
    case Fl.Code.num{t, a, +h, +e} Mode.same{}:
      Is.num(ls, t, a, d) && (Same.code(h, Mode.same{}, Code.one(d), ls, m, ks) && Same.code(e, Mode.same{}, Code.two(d), ls, m, ks))
    case Fl.Code.test{r, a, b, +h, +e} Mode.same{}:
      Is.test(ls, r, a, b, d) && (Same.code(h, Mode.same{}, Code.one(d), ls, m, ks) && Same.code(e, Mode.same{}, Code.two(d), ls, m, ks))
    case Fl.Code.len{+a, +h, +e} Mode.same{}:
      Near.if(Mode.near(ls, a, d, m), u => Is.len(ls, a, d) && (Same.code(h, Mode.same{}, Code.one(d), Levels.more(ls, 1n, m), 1n+m, ks) && Same.code(e, Mode.same{}, Code.two(d), ls, m, ks)), w => Same.code(h, Mode.wrap{w}, Code.one(d), Levels.add(ls, None{}), m, ks) && Same.code(e, Mode.same{}, Code.two(Code.two(d)), ls, m, ks))
    case Fl.Code.at{a, n, i, +h, +e} Mode.same{}:
      Is.at(ls, a, n, i, d) && (Same.code(h, Mode.same{}, Code.one(d), Levels.more(ls, 1n, m), 1n+m, ks) && Same.code(e, Mode.same{}, Code.two(d), ls, m, ks))
    case Fl.Code.put{a, n, i, v, +h, +e} Mode.same{}:
      Is.put(ls, a, n, i, v, d) && (Same.code(h, Mode.same{}, Code.one(d), Levels.more(ls, 1n, m), 1n+m, ks) && Same.code(e, Mode.same{}, Code.two(d), ls, m, ks))
    case Fl.Code.ret{a} Mode.same{}:
      Is.ret(ls, a, d)
    case Fl.Code.eval{a} Mode.same{}:
      Is.eval(ls, a, d)
    case Fl.Code.app{q, a, b} Mode.same{}:
      Is.app(ls, q, a, b, d)
    case Fl.Code.apply{q, a, b} Mode.same{}:
      Is.apply(ls, q, a, b, d)
    case Fl.Code.jump{f, as} Mode.same{}:
      Is.jump(ls, f, as, d)
    case Fl.Code.min{a, b} Mode.same{}:
      Is.min(ls, a, b, d)
    case Fl.Code.stuck{} Mode.same{}:
      Is.stuck(d)
