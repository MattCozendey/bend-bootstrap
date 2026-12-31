# What is known of a run without running it
# =========================================
#
# Of some variables and of some words of control it is known that each is one of a few numbers. Such a number may stand on a sum of symbols: words that
# have a value but that nobody knows, as the start of a slice. This text goes through a code once and says what is known after it (code.known), and the
# law `sound` says that each run of the code ends so. The solver can compute what is known, also for a code as large as the end of a dispatch.
#
# So it says which words a code leaves, which ones it restores, and which branches it never takes.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as G
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../../Link/proofs/turn_mem.bend as Tm
import ./bulk_slide.bend as Bs
import ./touched.bend as To

def Us() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# What is known of a number
# -------------------------

# nothing; or that it is one of ds after the sum of the symbols ks
type Fact is Data:
  Fact.none{}
  Fact.one{ks: List<&2, U32>, ds: List<&2, U32>}

# the symbols stand for the words ss, the first one for the number 0
def Sum(ks: Us(), +ss: Us()) -> U32:
  match ks:
    case Nil{}:
      0
    case Con{k, rest}:
      U32.add(Maybe.default(&2, U32, Me.At(U32, ss, k, 0), 0), Sum(rest, ss))

def Has(ds: Us(), +x: U32, +s: U32) -> Data:
  match ds:
    case Nil{}:
      Empty
    case Con{+d, rest}:
      Either<&2, &2, {x == U32.add(s, d) : U32}, Has(rest, x, s)>

def Is(f: Fact, +x: U32, +ss: Us()) -> Data:
  match f:
    case Fact.none{}:
      Unit
    case Fact.one{+ks, +ds}:
      Has(ds, x, Sum(ks, ss))

# Lists of numbers
# ----------------

def Among(ds: Us(), +d: U32) -> Bool:
  match ds:
    case Nil{}:
      False{}
    case Con{e, rest}:
      Bool.or(U32.is_eq(d, e), Among(rest, d))

def Add(+ds: Us(), +d: U32) -> Us():
  Bool.pick(Us(), Among(ds, d), ds, Con{d, ds})

def Join(xs: Us(), +ys: Us()) -> Us():
  match xs:
    case Nil{}:
      ys
    case Con{+x, rest}:
      Add(Join(rest, ys), x)

def Equals(xs: Us(), ys: Us()) -> Bool:
  match xs ys:
    case Nil{} Nil{}:
      True{}
    case Con{x, a} Con{y, b}:
      Bool.and(U32.is_eq(x, y), Equals(a, b))
    case _ _:
      False{}

def Is.empty(ks: Us()) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

# Operations
# ----------

def Op.step(r: Maybe<&2, U32>, +acc: Us()) -> Us():
  match r:
    case Some{+z}:
      Add(acc, z)
    case None{}:
      acc

def Op.row(+o: Sh.Bin, +d: U32, ys: Us(), +acc: Us()) -> Us():
  match ys:
    case Nil{}:
      acc
    case Con{+e, rest}:
      Op.step(Me.Bin.eval(o, d, e), Op.row(o, d, rest, acc))

# all that o gives for a number of xs and one of ys
def Op.all(+o: Sh.Bin, xs: Us(), +ys: Us()) -> Us():
  match xs:
    case Nil{}:
      Nil{}
    case Con{+d, rest}:
      Op.row(o, d, ys, Op.all(o, rest, ys))

# o of two numbers without symbols
def Op.plain(+o: Sh.Bin, a: Fact, b: Fact) -> Fact:
  match a b:
    case Fact.one{Nil{}, xs} Fact.one{Nil{}, +ys}:
      Fact.one{Nil{}, Op.all(o, xs, ys)}
    case _ _:
      Fact.none{}

# a test gives 0 or 1
def Op.or.bit(f: Fact) -> Fact:
  match f:
    case Fact.one{ks, ds}:
      Fact.one{ks, ds}
    case Fact.none{}:
      Fact.one{Nil{}, [0, 1]}

def Op.add(a: Fact, b: Fact) -> Fact:
  match a b:
    case Fact.one{+ks, +xs} Fact.one{+js, +ys}:
      Fact.one{List.append(&2, U32, ks, js), Op.all(Sh.Bin.add{}, xs, ys)}
    case _ _:
      Fact.none{}

def Op.sub(a: Fact, b: Fact) -> Fact:
  match a b:
    case Fact.one{+ks, +xs} Fact.one{Nil{}, +ys}:
      Fact.one{ks, Op.all(Sh.Bin.sub{}, xs, ys)}
    case _ _:
      Fact.none{}

# o is eq or ne: the same symbols on both sides do not count
def Op.same(+o: Sh.Bin, a: Fact, b: Fact) -> Fact:
  match a b:
    case Fact.one{+ks, +xs} Fact.one{+js, +ys}:
      Bool.pick(Fact, Equals(ks, js), Fact.one{Nil{}, Op.all(o, xs, ys)}, Fact.none{})
    case _ _:
      Fact.none{}

def Fact.is_zero(f: Fact) -> Bool:
  match f:
    case Fact.one{Nil{}, Con{d, Nil{}}}:
      U32.is_eq(d, 0)
    case _:
      False{}

def Op.and(+a: Fact, +b: Fact) -> Fact:
  Bool.pick(Fact, Bool.or(Fact.is_zero(a), Fact.is_zero(b)), Fact.one{Nil{}, [0]}, Op.plain(Sh.Bin.and{}, a, b))

def Op.known(o: Sh.Bin, +a: Fact, +b: Fact) -> Fact:
  match o:
    case Sh.Bin.add{}:
      Op.add(a, b)
    case Sh.Bin.sub{}:
      Op.sub(a, b)
    case Sh.Bin.and{}:
      Op.and(a, b)
    case Sh.Bin.eq{}:
      Op.or.bit(Op.same(Sh.Bin.eq{}, a, b))
    case Sh.Bin.ne{}:
      Op.or.bit(Op.same(Sh.Bin.ne{}, a, b))
    case Sh.Bin.lt{}:
      Op.or.bit(Op.plain(Sh.Bin.lt{}, a, b))
    case Sh.Bin.ge{}:
      Op.or.bit(Op.plain(Sh.Bin.ge{}, a, b))
    case +p:
      Op.plain(p, a, b)

# Rules
# -----

def Bin.no(o: Sh.Bin) -> U32:
  match o:
    case Sh.Bin.add{}:
      0
    case Sh.Bin.sub{}:
      1
    case Sh.Bin.mul{}:
      2
    case Sh.Bin.div{}:
      3
    case Sh.Bin.mod{}:
      4
    case Sh.Bin.and{}:
      5
    case Sh.Bin.or{}:
      6
    case Sh.Bin.xor{}:
      7
    case Sh.Bin.shl{}:
      8
    case Sh.Bin.shr{}:
      9
    case Sh.Bin.eq{}:
      10
    case Sh.Bin.ne{}:
      11
    case Sh.Bin.lt{}:
      12
    case Sh.Bin.ge{}:
      13

def Bin.of(n: U32) -> Sh.Bin:
  match n:
    case 0:
      Sh.Bin.add{}
    case 1:
      Sh.Bin.sub{}
    case 2:
      Sh.Bin.mul{}
    case 3:
      Sh.Bin.div{}
    case 4:
      Sh.Bin.mod{}
    case 5:
      Sh.Bin.and{}
    case 6:
      Sh.Bin.or{}
    case 7:
      Sh.Bin.xor{}
    case 8:
      Sh.Bin.shl{}
    case 9:
      Sh.Bin.shr{}
    case 10:
      Sh.Bin.eq{}
    case 11:
      Sh.Bin.ne{}
    case 12:
      Sh.Bin.lt{}
    case _:
      Sh.Bin.ge{}

# the operation n of d after ks and of e after js gives f after rs. So a result that no list can say has a name
type Rule is Data:
  Rule{n: U32, ks: List<&2, U32>, d: U32, js: List<&2, U32>, e: U32, rs: List<&2, U32>, f: U32}

def Rules.at(rs: List<&2, Rule>, +n: U32, +ks: Us(), +d: U32, +js: Us(), +e: U32) -> Fact:
  match rs:
    case Nil{}:
      Fact.none{}
    case Con{Rule{m, as, a, bs, b, +zs, +z}, rest}:
      Bool.pick(Fact, Bool.and(Bool.and(U32.is_eq(m, n), Bool.and(U32.is_eq(a, d), U32.is_eq(b, e))), Bool.and(Equals(as, ks), Equals(bs, js))), Fact.one{zs, [z]}, Rules.at(rest, n, ks, d, js, e))

def Rules.find(rs: List<&2, Rule>, +n: U32, a: Fact, b: Fact) -> Fact:
  match a b:
    case Fact.one{+ks, Con{+d, Nil{}}} Fact.one{+js, Con{+e, Nil{}}}:
      Rules.at(rs, n, ks, d, js, e)
    case _ _:
      Fact.none{}

def Fact.first(f: Fact, g: Fact) -> Fact:
  match f:
    case Fact.one{ks, ds}:
      Fact.one{ks, ds}
    case Fact.none{}:
      g

# Tests
# -----

type Test is Data:
  Test.yes{}
  Test.no{}
  Test.both{}

def All.zero(ds: Us()) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{d, rest}:
      Bool.and(U32.is_eq(d, 0), All.zero(rest))

def None.zero(ds: Us()) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{d, rest}:
      Bool.and(U32.is_ne(d, 0), None.zero(rest))

# nz: the symbols that are not 0
def Fact.test(f: Fact, +nz: Us()) -> Test:
  match f:
    case Fact.one{Nil{}, +ds}:
      Bool.pick(Test, All.zero(ds), Test.no{}, Bool.pick(Test, None.zero(ds), Test.yes{}, Test.both{}))
    case Fact.one{Con{+k, Nil{}}, ds}:
      Bool.pick(Test, Bool.and(Among(nz, k), All.zero(ds)), Test.yes{}, Test.both{})
    case _:
      Test.both{}

# what is known of a number that is known by a, or by b
def Fact.or(a: Fact, b: Fact) -> Fact:
  match a b:
    case Fact.one{+ks, +xs} Fact.one{+js, +ys}:
      Bool.pick(Fact, Equals(ks, js), Fact.one{ks, Join(xs, ys)}, Fact.none{})
    case _ _:
      Fact.none{}

def Fact.pick(t: Test, a: Fact, b: Fact) -> Fact:
  match t:
    case Test.yes{}:
      a
    case Test.no{}:
      b
    case Test.both{}:
      Fact.or(a, b)

# Variables and words
# -------------------

type Var is Data:
  Var{i: U32, f: Fact}

# the word of control at the sum of ks and d
type Cell is Data:
  Cell{ks: List<&2, U32>, d: U32, f: Fact}

type Env is Data:
  Env{vars: List<&2, Var>, cells: List<&2, Cell>}

def Vars.get(xs: List<&2, Var>, +i: U32) -> Fact:
  match xs:
    case Nil{}:
      Fact.none{}
    case Con{Var{j, f}, rest}:
      Bool.pick(Fact, U32.is_eq(i, j), f, Vars.get(rest, i))

def Vars.set(xs: List<&2, Var>, +i: U32, +g: Fact) -> List<&2, Var>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{Var{+j, f}, rest}:
      Con{Var{j, Bool.pick(Fact, U32.is_eq(i, j), g, f)}, Vars.set(rest, i, g)}

def Cells.at(xs: List<&2, Cell>, +ks: Us(), +d: U32) -> Fact:
  match xs:
    case Nil{}:
      Fact.none{}
    case Con{Cell{js, e, f}, rest}:
      Bool.pick(Fact, Bool.and(U32.is_eq(d, e), Equals(js, ks)), f, Cells.at(rest, ks, d))

# the word is one of these
def Cells.all(+xs: List<&2, Cell>, +ks: Us(), ds: Us()) -> Fact:
  match ds:
    case Nil{}:
      Fact.none{}
    case Con{+d, Nil{}}:
      Cells.at(xs, ks, d)
    case Con{+d, rest}:
      Fact.or(Cells.at(xs, ks, d), Cells.all(xs, ks, rest))

def Cells.get(+xs: List<&2, Cell>, i: Fact) -> Fact:
  match i:
    case Fact.none{}:
      Fact.none{}
    case Fact.one{+ks, +ds}:
      Cells.all(xs, ks, ds)

# the words from the sum of ks on, n of them, are none of the k words from the sum of js on
type Far is Data:
  Far{ks: List<&2, U32>, n: U32, js: List<&2, U32>, k: U32}

def All.below(ds: Us(), +n: U32) -> Bool:
  match ds:
    case Nil{}:
      True{}
    case Con{d, rest}:
      Bool.and(U32.is_lt(d, n), All.below(rest, n))

# whether the words ds after ks are none of the word e after js
def Fars.say(fs: List<&2, Far>, +ks: Us(), +ds: Us(), +js: Us(), +e: U32) -> Bool:
  match fs:
    case Nil{}:
      False{}
    case Con{Far{as, +n, bs, +k}, rest}:
      Bool.or(Bool.and(Bool.and(Equals(as, ks), All.below(ds, n)), Bool.and(Equals(bs, js), U32.is_lt(e, k))), Fars.say(rest, ks, ds, js, e))

# the word e after js, when g is written at one of ds after ks
def Cell.set(+fs: List<&2, Far>, +ks: Us(), +ds: Us(), +g: Fact, +js: Us(), +e: U32, +f: Fact) -> Fact:
  Bool.pick(Fact, Equals(ks, js), Bool.pick(Fact, Among(ds, e), Fact.or(f, g), f), Bool.pick(Fact, Fars.say(fs, ks, ds, js, e), f, Fact.none{}))

# the one word that is written: then what was known of it does not count
def Cell.one(+fs: List<&2, Far>, +ks: Us(), ds: Us(), +g: Fact, +js: Us(), +e: U32, +f: Fact) -> Fact:
  match ds:
    case Con{+d, Nil{}}:
      Bool.pick(Fact, Bool.and(Equals(ks, js), U32.is_eq(e, d)), g, Cell.set(fs, ks, [d], g, js, e, f))
    case +es:
      Cell.set(fs, ks, es, g, js, e, f)

def Cells.put(+fs: List<&2, Far>, xs: List<&2, Cell>, +i: Fact, +g: Fact) -> List<&2, Cell>:
  match xs i:
    case Nil{} _:
      Nil{}
    case Con{Cell{+js, +e, +f}, rest} Fact.one{+ks, +ds}:
      Con{Cell{js, e, Cell.one(fs, ks, ds, g, js, e, f)}, Cells.put(fs, rest, Fact.one{ks, ds}, g)}
    case Con{Cell{+js, +e, _}, rest} Fact.none{}:
      Con{Cell{js, e, Fact.none{}}, Cells.put(fs, rest, Fact.none{}, g)}

# A code
# ------

def All.ones(ds: Us()) -> Us():
  match ds:
    case Nil{}:
      Nil{}
    case Con{d, rest}:
      Con{Me.Ones(d), All.ones(rest)}

# how many bits of a number are 1
def Fact.ones(f: Fact) -> Fact:
  match f:
    case Fact.one{Nil{}, ds}:
      Fact.one{Nil{}, All.ones(ds)}
    case _:
      Fact.none{}

# nz: the symbols that are not 0; words: those of the program, which no code writes
type Side is Data:
  Side{nz: List<&2, U32>, rules: List<&2, Rule>, words: List<&2, Cell>}

def Side.nz(sd: Side) -> Us():
  match sd:
    case Side{nz, _, _}:
      nz

def Side.rules(sd: Side) -> List<&2, Rule>:
  match sd:
    case Side{_, rs, _}:
      rs

def Side.words(sd: Side) -> List<&2, Cell>:
  match sd:
    case Side{_, _, ws}:
      ws

def Op.side(+o: Sh.Bin, +a: Fact, +b: Fact, sd: Side) -> Fact:
  Fact.first(Rules.find(Side.rules(sd), Bin.no(o), a, b), Op.known(o, a, b))

def Exp.known(e: Sh.Exp, +env: Env, +nz: Side) -> Fact:
  match e env:
    case Sh.Exp.k{+x} _:
      Fact.one{Nil{}, [x]}
    case Sh.Exp.var{+i} Env{vars, _}:
      Vars.get(vars, i)
    case Sh.Exp.at{+b, +i} Env{+vars, +cells}:
      +f = Exp.known(i, Env{vars, cells}, nz)
      Bool.pick(Fact, U32.is_eq(b, 0), Cells.get(cells, f), Bool.pick(Fact, U32.is_eq(b, 3), Cells.get(Side.words(nz), f), Fact.none{}))
    case Sh.Exp.op{+o, +x, +y} +env1:
      Op.side(o, Exp.known(x, env1, nz), Exp.known(y, env1, nz), nz)
    case Sh.Exp.ones{+x} +env1:
      Fact.ones(Exp.known(x, env1, nz))
    case Sh.Exp.pick{+c, +x, +y} +env1:
      Fact.pick(Fact.test(Exp.known(c, env1, nz), Side.nz(nz)), Exp.known(x, env1, nz), Exp.known(y, env1, nz))
    case _ _:
      Fact.none{}

# an entry stays when both have it
def Vars.or(xs: List<&2, Var>, ys: List<&2, Var>) -> List<&2, Var>:
  match xs ys:
    case Con{Var{+i, f}, a} Con{Var{+j, g}, b}:
      +rest = Vars.or(a, b)
      Bool.pick(List<&2, Var>, U32.is_eq(i, j), Con{Var{i, Fact.or(f, g)}, rest}, rest)
    case _ _:
      Nil{}

def Cells.or(xs: List<&2, Cell>, ys: List<&2, Cell>) -> List<&2, Cell>:
  match xs ys:
    case Con{Cell{+ks, +d, f}, a} Con{Cell{+js, +e, g}, b}:
      +rest = Cells.or(a, b)
      Bool.pick(List<&2, Cell>, Bool.and(U32.is_eq(d, e), Equals(ks, js)), Con{Cell{ks, d, Fact.or(f, g)}, rest}, rest)
    case _ _:
      Nil{}

def Env.or(a: Env, b: Env) -> Env:
  match a b:
    case Env{v, c} Env{w, d}:
      Env{Vars.or(v, w), Cells.or(c, d)}

def Env.set(env: Env, +i: U32, +f: Fact) -> Env:
  match env:
    case Env{v, c}:
      Env{Vars.set(v, i, f), c}

def Env.put(env: Env, +fs: List<&2, Far>, +b: U32, +i: Fact, +f: Fact) -> Env:
  match env:
    case Env{v, +c}:
      Env{v, Bool.pick(List<&2, Cell>, U32.is_eq(b, 0), Cells.put(fs, c, i, f), c)}

def Env.branch(t: Test, a: Maybe<&2, Env>, b: Maybe<&2, Env>) -> Maybe<&2, Env>:
  match t:
    case Test.yes{}:
      a
    case Test.no{}:
      b
    case Test.both{}:
      Maybe.bind(&2, Env, Env, a, +x => Maybe.map(&2, Env, Env, y => Env.or(x, y), b))

# what is known after c. There is nothing to say when c has a switch, or writes a word of the program
def Code.known(c: Sh.Code, +env: Env, +fs: List<&2, Far>, +nz: Side) -> Maybe<&2, Env>:
  match c:
    case Sh.Code.end{}:
      Some{env}
    case Sh.Code.set{+i, +e, +d}:
      Code.known(d, Env.set(env, i, Exp.known(e, env, nz)), fs, nz)
    case Sh.Code.put{+b, +at, +e, +d}:
      Bool.pick(Maybe<&2, Env>, U32.is_eq(b, 3), None{}, Code.known(d, Env.put(env, fs, b, Exp.known(at, env, nz), Exp.known(e, env, nz)), fs, nz))
    case Sh.Code.if{+t, +a, +b, +d}:
      Maybe.bind(&2, Env, Env, Env.branch(Fact.test(Exp.known(t, env, nz), Side.nz(nz)), Code.known(a, env, fs, nz), Code.known(b, env, fs, nz)), +x => Code.known(d, x, fs, nz))
    case _:
      None{}

# What it says of a run
# ---------------------

def Vars.hold(xs: List<&2, Var>, +vs: Us(), +ss: Us()) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{Var{+i, +f}, rest}:
      K.P2(Sigma<&2, &2, U32, +x => K.P2({Me.At(U32, vs, i, 0) == Some{x} : Maybe<&2, U32>}, Is(f, x, ss))>, Vars.hold(rest, vs, ss))

def Cells.hold(xs: List<&2, Cell>, +m: Mm.Buffers, +ss: Us()) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{Cell{+ks, +d, +f}, rest}:
      K.P2(Sigma<&2, &2, U32, +x => K.P2({Me.Read(m, 0, U32.add(Sum(ks, ss), d)) == Some{x} : Maybe<&2, U32>}, Is(f, x, ss))>, Cells.hold(rest, m, ss))

def Env.holds(env: Env, +vs: Us(), +m: Mm.Buffers, +ss: Us()) -> Data:
  match env:
    case Env{+v, +c}:
      K.P2(Vars.hold(v, vs, ss), Cells.hold(c, m, ss))

# the first n numbers are none of the first k, when the one ones are after a and the others after b
def Apart.row(+a: U32, +b: U32, +d: U32, k: Nat) -> Bool:
  match k:
    case 0n:
      True{}
    case 1n+(+e):
      Bool.and(Bool.not(U32.is_eq(U32.add(b, U32.from_nat(e)), U32.add(a, d))), Apart.row(a, b, d, e))

def Apart.all(+a: U32, +b: U32, n: Nat, +k: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+(+d):
      Bool.and(Apart.row(a, b, U32.from_nat(d), k), Apart.all(a, b, d, k))

def Fars.hold(fs: List<&2, Far>, +ss: Us()) -> Data:
  match fs:
    case Nil{}:
      Unit
    case Con{Far{+ks, +n, +js, +k}, rest}:
      K.P2(Yes(Apart.all(Sum(ks, ss), Sum(js, ss), U32.to_nat(n), U32.to_nat(k))), Fars.hold(rest, ss))

def Not.zero(nz: Us(), +ss: Us()) -> Data:
  match nz:
    case Nil{}:
      Unit
    case Con{+k, rest}:
      K.P2(Yes(U32.is_ne(U32.add(Sum([k], ss), 0), 0)), Not.zero(rest, ss))

def Rules.hold(rs: List<&2, Rule>, +ss: Us()) -> Data:
  match rs:
    case Nil{}:
      Unit
    case Con{Rule{+n, +ks, +d, +js, +e, +zs, +z}, rest}:
      K.P2({Me.Bin.eval(Bin.of(n), U32.add(Sum(ks, ss), d), U32.add(Sum(js, ss), e)) == Some{U32.add(Sum(zs, ss), z)} : Maybe<&2, U32>}, Rules.hold(rest, ss))

def Words.hold(xs: List<&2, Cell>, +m: Mm.Buffers, +ss: Us()) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{Cell{+ks, +d, +f}, rest}:
      K.P2(Sigma<&2, &2, U32, +x => K.P2({Me.Read(m, 3, U32.add(Sum(ks, ss), d)) == Some{x} : Maybe<&2, U32>}, Is(f, x, ss))>, Words.hold(rest, m, ss))

def Side.holds(sd: Side, +m: Mm.Buffers, +ss: Us()) -> Data:
  match sd:
    case Side{+nz, +rs, +ws}:
      K.P2(Not.zero(nz, ss), K.P2(Rules.hold(rs, ss), Words.hold(ws, m, ss)))
