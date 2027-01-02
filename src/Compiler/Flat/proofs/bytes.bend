# flat: how many bytes the code of a term becomes
# ===============================================
#
# Code.cost counts the bytes that Emit writes for the functions of a naive code: those of its
# own block, and those of the blocks that it makes. A def of n nodes may have 64 for each node
# (README 3.1: Program.need), and the worst terms need 55 of them.
#
# r is how many bytes the index of a local has at most, and o an offset in a cell. They depend
# on how many locals the function has, so each block is counted for three sizes (Fun.cost).

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Select/impl.bend as Sl
import ./terms.bend as Te

# What a code knows of a value
# ----------------------------

type Know is Data:
  # it takes w bytes to push it
  Know.at{w: Nat}
  # a list that the block made: its head and its tail
  Know.list{a: Know, b: Know}
  # constants, which no block captures: a label, no value, and the others
  Know.lab{}
  Know.nil{}
  Know.imm{}

def list.at() -> Know:
  Know.list{Know.at{2n}, Know.nil{}}


# x, or y when b holds
def Two(b: Bool, x: Nat, y: Nat) -> Nat:
  match b:
    case False{}:
      x
    case True{}:
      y

# the bytes that push a level
def Price(k: Know, r: Nat) -> Nat:
  match k:
    case Know.at{x}:
      x
    case Know.list{_, _}:
      1n+r
    case Know.lab{}:
      8n
    case Know.nil{}:
      8n
    case Know.imm{}:
      8n

# a new local, and a load from the cell that a new local points to
def Know.loc(r: Nat) -> Know:
  Know.at{1n+r}

def Know.load(r: Nat) -> Know:
  Know.at{5n+r}

def Know.or(m: Maybe<&2, Know>) -> Know:
  match m:
    case Some{x}:
      x
    case None{}:
      Know.imm{}

# what is known of the atom a in the environment env, whose level 0 is the first one
def Atom.know(a: Cd.Atom, env: List<&2, Know>) -> Know:
  match a:
    case Cd.Atom.loc{i}:
      Know.or(List.get(&2, Know, env, i))
    case Cd.Atom.lab{_}:
      Know.lab{}
    case Cd.Atom.nil{}:
      Know.nil{}
    case _:
      Know.imm{}

def know.loc(env: List<&2, Know>) -> Know:
  Atom.know(Cd.Atom.loc{2n}, env)


def list.know(a: Cd.Atom, +kn: List<&2, Know>, b: Cd.Atom) -> Know:
  Know.list{Atom.know(a, kn), Atom.know(b, kn)}


def Atoms.know(as: List<&2, Cd.Atom>, +env: List<&2, Know>) -> List<&2, Know>:
  match as:
    case Nil{}:
      as
    case Con{a, rest}:
      Con{Atom.know(a, env), Atoms.know(rest, env)}

def Atom.price(a: Cd.Atom, env: List<&2, Know>, r: Nat) -> Nat:
  Price(Atom.know(a, env), r)

def add.price2(p1: Cd.Atom, +kn: List<&2, Know>, p2: Cd.Atom) -> Nat:
  Nat.add(Atom.price(p1, kn, 1n), Atom.price(p2, kn, 1n))


def add.price(nk: Nat, p1: Cd.Atom, +kn: List<&2, Know>, p2: Cd.Atom) -> Nat:
  Nat.add(nk, Nat.add(Nat.mul(5n, Atom.price(p1, kn, 1n)), Atom.price(p2, kn, 1n)))


# env, then the levels xs
def Env.with(env: List<&2, Know>, xs: List<&2, Know>) -> List<&2, Know>:
  List.append(&2, Know, env, xs)

# what a block knows of the values xs that it captures, each a load from its cell, and then of
# the values last
def Caps.know(xs: List<&2, Know>, last: List<&2, Know>) -> List<&2, Know>:
  match xs:
    case Nil{}:
      last
    case Con{Know.lab{}, rest}:
      Con{Know.lab{}, Caps.know(rest, last)}
    case Con{Know.nil{}, rest}:
      Con{Know.nil{}, Caps.know(rest, last)}
    case Con{Know.imm{}, rest}:
      Con{Know.imm{}, Caps.know(rest, last)}
    case Con{Know.at{_}, rest}:
      Con{Know.at{6n}, Caps.know(rest, last)}
    case Con{Know.list{_, _}, rest}:
      Con{Know.at{6n}, Caps.know(rest, last)}

def know.at(kk: Know) -> List<&2, Know>:
  Caps.know([kk], [Know.at{2n}])


# how many of them are words of the cell
def Caps.count(xs: List<&2, Know>) -> Nat:
  match xs:
    case Con{Know.at{_}, rest}:
      1n+Caps.count(rest)
    case Con{Know.list{_, _}, rest}:
      1n+Caps.count(rest)
    case Con{_, rest}:
      Caps.count(rest)
    case Nil{}:
      0n

# the bytes that put them in the cell; a constant is not in it
def Caps.cost(xs: List<&2, Know>, +r: Nat, +o: Nat) -> Nat:
  match xs:
    case Con{Know.at{w}, rest}:
      Nat.add(Nat.add(4n, Nat.add(r, o)), Nat.add(w, Caps.cost(rest, r, o)))
    case Con{Know.list{_, _}, rest}:
      Nat.add(Nat.add(4n, Nat.add(r, o)), Nat.add(1n+r, Caps.cost(rest, r, o)))
    case Con{_, rest}:
      Caps.cost(rest, r, o)
    case Nil{}:
      0n

# Functions
# ---------

# there are new cells: before the next call, or at the end, the code adds their bytes to the
# register hp
def Late(late: Bool, r: Nat, o: Nat) -> Nat:
  match late:
    case False{}:
      0n
    case True{}:
      Nat.add(5n, Nat.add(r, o))

# a function of nw words. x, m and y: the bytes of its code when all its locals are below 128,
# below 16,384, and when there are more. The indices of the first locals of a larger function are
# shorter than the ones that count: 123 of them by a byte, and very many by 3 bytes
def Fun.cost(+nw: Nat, x: Nat, m: Nat, y: Nat) -> Nat:
  Nat.max(Nat.add(42n, Nat.add(Nat.mul(2n, nw), x)),
    Nat.max(Nat.sub(Nat.add(47n, Nat.add(Nat.mul(2n, nw), m)), 123n), Nat.sub(Nat.add(61n, Nat.add(Nat.mul(2n, nw), y)), 5000n)))

# a block. Those that make no cell keep the register hp in its global
def Block.cost(c: Cd.Code, +env: List<&2, Know>, nw: Nat, +k: Nat, x: Nat, m: Nat, y: Nat) -> Nat:
  match c:
    case Cd.Code.apply{_, f, p}:
      Nat.add(13n, Nat.add(k, add.price2(f, env, p)))
    case Cd.Code.min{a, b}:
      Nat.add(36n, Nat.add(Nat.mul(2n, k), add.price2(a, env, b)))
    case Cd.Code.app{d, f, a}:
      Nat.add(Two(d, 42n, 50n), add.price(k, f, env, a))
    case Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.cut{_, Cd.Code.stuck{}}}}:
      13n
    case _:
      Fun.cost(nw, x, m, y)

# Parts of codes
# --------------

# the words that the code of a function takes, whose argument is dead (d) or not
def Fun.words(d: Bool) -> Nat:
  match d:
    case False{}:
      3n
    case True{}:
      4n

# a function or a thunk with n values: a cell, or a constant when it has none
def Hold.cost(n: Nat, +r: Nat, +o: Nat, xs: List<&2, Know>) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+_:
      Nat.add(Nat.add(23n, Nat.add(Nat.mul(3n, r), o)), Caps.cost(xs, r, o))

def Hold.know(n: Nat, r: Nat) -> Know:
  match n:
    case 0n:
      Know.imm{}
    case 1n+_:
      Know.loc(r)

# Functions
# ---------

def Hold.late(n: Nat, late: Bool) -> Bool:
  match n:
    case 0n:
      late
    case 1n+_:
      True{}

# Parts of codes
# --------------

# the pairs of a constant that is no number
def Lit.cost(v: Cd.Val, +r: Nat, +o: Nat) -> Nat:
  match v:
    case Cd.Val.tup{_, a, b}:
      Nat.add(Nat.add(53n, Nat.add(Nat.mul(6n, r), Nat.mul(4n, o))), Nat.add(Lit.cost(a, r, o), Lit.cost(b, r, o)))
    case _:
      0n

# the list of the arguments of a call
def Args.cost(as: List<&2, Cd.Atom>, +env: List<&2, Know>, +r: Nat) -> Nat:
  match as:
    case Nil{}:
      0n
    case Con{a, rest}:
      Nat.add(Nat.add(7n, Nat.mul(3n, r)), Nat.add(Atom.price(a, env, r), Args.cost(rest, env, r)))

# a list taken apart: free when the block made it
def Open.cost(x: Know, +r: Nat, +o: Nat, late: Bool, go: Know -> Know -> Bool -> Nat) -> Nat:
  match x:
    case Know.list{a, b}:
      go(a, b, late)
    case +y:
      Nat.add(Nat.add(12n, Nat.mul(4n, r)), Nat.add(Late(late, r, o), Nat.add(Nat.mul(2n, Price(y, r)), go(Know.loc(r), Know.loc(r), False{}))))

# a test of a label, which is decided when the label is known; of a list
def Mat.cost(x: Know, +r: Nat, +o: Nat, late: Bool, h: Nat, m: Nat) -> Nat:
  match x:
    case Know.lab{}:
      Nat.max(h, m)
    case +y:
      Nat.add(25n, Nat.add(Late(late, r, o), Nat.add(Nat.mul(2n, Price(y, r)), Nat.add(h, m))))

def More.cost(x: Know, r: Nat, h: Nat, m: Nat) -> Nat:
  match x:
    case Know.list{_, _}:
      h
    case Know.nil{}:
      m
    case +y:
      Nat.add(13n, Nat.add(Price(y, r), Nat.add(h, m)))

# the fields of a constructor: loads, but locals when it can be a number
def Loads.know(n: Nat, +r: Nat) -> List<&2, Know>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{Know.load(r), Loads.know(p, r)}

def Lets.cost(n: Nat, +r: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      Nat.add(Nat.add(49n, Nat.mul(6n, r)), Lets.cost(p, r))

def Fields.cost(s: Nt.Special, n: Nat, r: Nat) -> Nat:
  match s:
    case Nt.Special.none{}:
      0n
    case _:
      Lets.cost(n, r)

# the tests and the fields of an array, which its constructor's name pays
def Tree.cost(t: Sl.Tree) -> Nat:
  match t:
    case Sl.Tree.none{}:
      0n
    case _:
      1000n

def cost.named(j: List<&2, Word(8n)>) -> Nat:
  Tree.cost(Sl.Tree.named(j))


# Codes
# -----

# the bytes of the code c in the environment env, with those of the blocks that it makes. k: the
# bytes that push the frame below; late: there are new cells
def Code.cost(c: Cd.Code, +r: Nat, +o: Nat, +env: List<&2, Know>, +k: Nat, +late: Bool) -> Nat:
  match c:
    case Cd.Code.stuck{}:
      Nat.add(2n, Late(late, r, o))
    case Cd.Code.ret{a}:
      Nat.add(8n, Nat.add(Late(late, r, o), Nat.add(Nat.mul(2n, k), Atom.price(a, env, r))))
    case Cd.Code.lit{v}:
      Nat.add(Nat.add(21n, Nat.add(r, o)), Nat.add(Nat.mul(2n, k), Lit.cost(v, r, o)))
    case Cd.Code.eval{a}:
      Nat.add(50n, Nat.add(Nat.mul(3n, Late(late, r, o)), Nat.add(Nat.mul(4n, k), Nat.mul(8n, Atom.price(a, env, r)))))
    case Cd.Code.app{q, f, x}:
      Nat.add(Two(q, 31n, 39n), Nat.add(Nat.mul(2n, Late(late, r, o)), Nat.add(k, Nat.add(Nat.mul(5n, Atom.price(f, env, r)), Atom.price(x, env, r)))))
    case Cd.Code.apply{_, f, p}:
      Nat.add(2n, Nat.add(Late(late, r, o), Nat.add(k, Nat.add(Atom.price(f, env, r), Atom.price(p, env, r)))))
    case Cd.Code.call{_, as}:
      Nat.add(13n, Nat.add(Late(late, r, o), Nat.add(k, Args.cost(as, env, r))))
    case Cd.Code.jump{_}:
      Nat.add(5n, Nat.add(Late(late, r, o), k))
    case Cd.Code.min{a, b}:
      Nat.add(Nat.add(25n, Nat.mul(4n, r)), Nat.add(Late(late, r, o), Nat.add(Nat.mul(2n, k), Nat.add(Atom.price(a, env, r), Atom.price(b, env, r)))))
    case Cd.Code.push{+f, as, d}:
      +xs = Atoms.know(as, env)
      +fe = Caps.know(xs, [Know.at{2n}])
      Nat.add(Te.add.of2(r, o), Nat.add(k, Nat.add(Caps.cost(xs, r, o), Nat.add(Block.cost(f, fe, 2n, 6n, Code.cost(f, 1n, 2n, fe, 6n, False{}), Code.cost(f, 2n, 3n, fe, 6n, False{}), Code.cost(f, 5n, 5n, fe, 6n, False{})), Code.cost(d, r, o, env, 1n+r, True{})))))
    case Cd.Code.clo{+q, +f, as, d}:
      +xs = Atoms.know(as, env)
      +fe = Caps.know(xs, [Know.at{2n}])
      +n = Caps.count(xs)
      Nat.add(Hold.cost(n, r, o, xs), Nat.add(Block.cost(f, fe, Fun.words(q), 2n, Code.cost(f, 1n, 2n, fe, 2n, False{}), Code.cost(f, 2n, 3n, fe, 2n, False{}), Code.cost(f, 5n, 5n, fe, 2n, False{})), Code.cost(d, r, o, Env.with(env, [Hold.know(n, r)]), k, Hold.late(n, late))))
    case Cd.Code.exp{+f, as, d}:
      +xs = Atoms.know(as, env)
      +fe = Caps.know(xs, Nil{})
      +n = Caps.count(xs)
      Nat.add(Hold.cost(n, r, o, xs), Nat.add(Block.cost(f, fe, 2n, 2n, Code.cost(f, 1n, 2n, fe, 2n, False{}), Code.cost(f, 2n, 3n, fe, 2n, False{}), Code.cost(f, 5n, 5n, fe, 2n, False{})), Code.cost(d, r, o, Env.with(env, [Hold.know(n, r)]), k, Hold.late(n, late))))
    case Cd.Code.pap{_, _, a, d}:
      Nat.add(Te.add.of2(r, o), Nat.add(Atom.price(a, env, r), Code.cost(d, r, o, Env.with(env, [Know.loc(r)]), k, True{})))
    case Cd.Code.tup{_, a, b, d}:
      Nat.add(Nat.add(37n, Nat.add(Nat.mul(6n, r), Nat.mul(4n, o))), Nat.add(Atom.price(a, env, r), Nat.add(Atom.price(b, env, r), Code.cost(d, r, o, Env.with(env, [Know.loc(r)]), k, True{}))))
    case Cd.Code.con{+a, +b, d}:
      Nat.add(Nat.add(6n, Nat.mul(2n, r)), Nat.add(Late(late, r, o), Nat.add(Atom.price(a, env, r), Nat.add(Atom.price(b, env, r), Code.cost(d, r, o, Env.with(env, [list.know(a, env, b)]), k, False{})))))
    case Cd.Code.open{a, d}:
      Open.cost(Atom.know(a, env), r, o, late, x => y => l => Code.cost(d, r, o, Env.with(env, [x, y]), k, l))
    case Cd.Code.split{_, a, d}:
      Nat.add(Nat.add(46n, Nat.mul(5n, r)), Nat.add(Nat.mul(3n, Atom.price(a, env, r)), Code.cost(d, r, o, Env.with(env, [Know.load(r), Know.load(r)]), k, False{})))
    case Cd.Code.unpair{a, d}:
      Nat.add(Nat.add(58n, Nat.mul(6n, r)), Nat.add(Nat.mul(3n, Atom.price(a, env, r)), Code.cost(d, r, o, Env.with(env, [Know.loc(r), Know.load(r), Know.load(r)]), k, False{})))
    case Cd.Code.data{a, d}:
      Nat.add(13n, Nat.add(Late(late, r, o), Nat.add(Atom.price(a, env, r), Code.cost(d, r, o, env, k, late))))
    case Cd.Code.rfl{a, d}:
      Nat.add(14n, Nat.add(Late(late, r, o), Nat.add(Atom.price(a, env, r), Code.cost(d, r, o, env, k, late))))
    case Cd.Code.mat{a, _, h, m}:
      Mat.cost(Atom.know(a, env), r, o, late, Code.cost(h, r, o, env, k, late), Code.cost(m, r, o, env, k, late))
    case Cd.Code.more{a, h, m}:
      More.cost(Atom.know(a, env), r, Code.cost(h, r, o, env, k, late), Code.cost(m, r, o, env, k, late))
    case Cd.Code.case{a, +j, +n, h, m}:
      Nat.add(Nat.add(96n, Nat.mul(10n, r)), Nat.add(Nat.mul(3n, Atom.price(a, env, r)), Nat.add(Nat.add(Fields.cost(Nt.Special.of(j), n, r), Tree.cost(Sl.Tree.named(j))), Nat.add(Code.cost(h, r, o, Env.with(env, Loads.know(n, r)), k, False{}), Code.cost(m, r, o, env, k, False{})))))
    case Cd.Code.cut{as, d}:
      Code.cost(d, r, o, Atoms.know(as, env), k, late)

def cost.with(d: Cd.Code, +r: Nat, o: Nat, env: List<&2, Know>, +n: Nat, k: Nat, late: Bool) -> Nat:
  Code.cost(d, r, o, Env.with(env, [Hold.know(n, r)]), k, Hold.late(n, late))


def cost.of4(f: Cd.Code, kn2: List<&2, Know>) -> Nat:
  Code.cost(f, 5n, 5n, kn2, 2n, False{})


def cost.of3(f: Cd.Code, kn2: List<&2, Know>) -> Nat:
  Code.cost(f, 2n, 3n, kn2, 2n, False{})


def cost.of2(f: Cd.Code, kn2: List<&2, Know>) -> Nat:
  Code.cost(f, 1n, 2n, kn2, 2n, False{})


# the main block of a def with the code c, which has the environment list x: a function of nw
# words
def Main.cost(+c: Cd.Code, x: Know, nw: Nat) -> Nat:
  +env = {[x] : List<&2, Know>}
  Block.cost(c, env, nw, 2n, cost.of2(c, env), cost.of3(c, env), cost.of4(c, env))

# Slim codes
# ----------

# how often the code c pays Late at most, on all its ways to the next call
def Code.saves(c: Cd.Code) -> Nat:
  match c:
    case Cd.Code.push{_, _, _}:
      0n
    case Cd.Code.pap{_, _, _, _}:
      0n
    case Cd.Code.tup{_, _, _, _}:
      0n
    case Cd.Code.lit{_}:
      0n
    case Cd.Code.open{_, d}:
      Nat.max(1n, Code.saves(d))
    case Cd.Code.clo{_, _, _, d}:
      Nat.max(1n, Code.saves(d))
    case Cd.Code.exp{_, _, d}:
      Nat.max(1n, Code.saves(d))
    case Cd.Code.cut{_, d}:
      Code.saves(d)
    case Cd.Code.data{_, d}:
      1n+Code.saves(d)
    case Cd.Code.rfl{_, d}:
      1n+Code.saves(d)
    case Cd.Code.mat{_, _, h, m}:
      2n+Nat.add(Code.saves(h), Code.saves(m))
    case Cd.Code.more{_, h, m}:
      1n+Nat.add(Code.saves(h), Code.saves(m))
    case Cd.Code.split{_, _, _}:
      4n
    case Cd.Code.unpair{_, _}:
      4n
    case Cd.Code.case{_, _, _, _, _}:
      4n
    case Cd.Code.eval{_}:
      3n
    case Cd.Code.app{_, _, _}:
      2n
    case _:
      1n


# at most one captured value
def One(as: List<&2, Cd.Atom>) -> Data:
  K.Yes(Nat.is_lt(List.length(&2, Cd.Atom, as), 2n))

def Code.is_ret(c: Cd.Code) -> Bool:
  match c:
    case Cd.Code.ret{_}:
      True{}
    case _:
      False{}

# what the naive compiler gives: a block captures at most one value; a pair, a function or a
# thunk is given back at once; the code after a push soon makes a call; and a constructor has
# fewer than 16 fields
def Slim(c: Cd.Code) -> Data:
  match c:
    case Cd.Code.push{f, as, +d}:
      K.P2(K.P2(One(as), K.Yes(Nat.is_lt(Code.saves(d), 4n))), K.P2(Slim(f), Slim(d)))
    case Cd.Code.clo{_, f, as, d}:
      K.P2(K.P2(One(as), K.Yes(Code.is_ret(d))), Slim(f))
    case Cd.Code.exp{f, as, d}:
      K.P2(K.P2(One(as), K.Yes(Code.is_ret(d))), Slim(f))
    case Cd.Code.tup{_, _, _, d}:
      K.Yes(Code.is_ret(d))
    case Cd.Code.pap{_, _, _, d}:
      K.Yes(Code.is_ret(d))
    case Cd.Code.con{_, _, d}:
      Slim(d)
    case Cd.Code.open{_, d}:
      Slim(d)
    case Cd.Code.split{_, _, d}:
      Slim(d)
    case Cd.Code.unpair{_, d}:
      Slim(d)
    case Cd.Code.data{_, d}:
      Slim(d)
    case Cd.Code.rfl{_, d}:
      Slim(d)
    case Cd.Code.cut{_, d}:
      Slim(d)
    case Cd.Code.mat{_, _, h, m}:
      K.P2(Slim(h), Slim(m))
    case Cd.Code.more{_, h, m}:
      K.P2(Slim(h), Slim(m))
    case Cd.Code.case{_, _, n, h, m}:
      K.P2(K.Yes(Nat.is_lt(n, 16n)), K.P2(Slim(h), Slim(m)))
    case _:
      K.Yes(True{})
