# flat: how many bytes the code of a term becomes
# ===============================================
#
# Code.bytes bounds the bytes of the functions of a naive code: those of its own block, and
# those of the blocks that it makes. A def of n nodes may have 64 for each node (README 3.1:
# Program.need), and the worst terms need 57 of them. So this counts almost exactly.
#
# The bytes of an index depend on how many locals the function has. So there are two counts:
# for a function whose locals are all below 128 (one byte), and for a larger one (big: at
# most five bytes). A large function pays 2 more for each local, thus 240 in all, and the
# code that makes it gets these back (Fun.bytes).

import Base
import ../../shared/wasm/kit.bend as K
import ../../Code/impl.bend as Cd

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

# x bytes in a small function, and y in a large one
def Two(big: Bool, x: Nat, y: Nat) -> Nat:
  match big:
    case False{}:
      x
    case True{}:
      y

def Know.bytes(x: Know, big: Bool) -> Nat:
  match x:
    case Know.at{w}:
      w
    case Know.list{_, _}:
      Two(big, 2n, 6n)
    case Know.lab{}:
      7n
    case Know.nil{}:
      7n
    case Know.imm{}:
      8n

# a new local of the block, and a load from the pair that a local points to
def Know.loc(big: Bool) -> Know:
  Know.at{Two(big, 2n, 6n)}

# the head and the tail of a list that the block did not make. They are locals; but a list
# that it made must not cost more than such a one, and its parts can be loads
def Know.head(big: Bool) -> Know:
  Know.at{Two(big, 8n, 10n)}

def Know.tail() -> Know:
  Know.at{7n}

def Know.load(big: Bool) -> Know:
  Know.at{Two(big, 6n, 10n)}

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

def Atoms.know(as: List<&2, Cd.Atom>, +env: List<&2, Know>) -> List<&2, Know>:
  match as:
    case Nil{}:
      Nil{}
    case Con{a, rest}:
      Con{Atom.know(a, env), Atoms.know(rest, env)}

def Atom.bytes(a: Cd.Atom, env: List<&2, Know>, big: Bool) -> Nat:
  Know.bytes(Atom.know(a, env), big)

# env, then the levels xs
def Env.with(env: List<&2, Know>, xs: List<&2, Know>) -> List<&2, Know>:
  List.append(&2, Know, env, xs)

# what a load from the cell of the block takes: 6. (A value of more may stand for a constant
# that the block has instead, so it keeps up to 8.)
def Cap.bytes(w: Nat) -> Nat:
  Nat.max(6n, Nat.min(w, 8n))

# what a block knows of the values xs that it captures, and then of the values last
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
    case Con{Know.at{w}, rest}:
      Con{Know.at{Cap.bytes(w)}, Caps.know(rest, last)}
    case Con{Know.list{_, _}, rest}:
      Con{Know.at{6n}, Caps.know(rest, last)}

# how many of them are words of the cell, and the bytes that put them there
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

def Caps.bytes(xs: List<&2, Know>, +big: Bool) -> Nat:
  match xs:
    case Con{Know.at{w}, rest}:
      Nat.add(Two(big, 7n, 14n), Nat.add(w, Caps.bytes(rest, big)))
    case Con{Know.list{_, _}, rest}:
      Nat.add(Two(big, 9n, 20n), Caps.bytes(rest, big))
    case Con{_, rest}:
      Caps.bytes(rest, big)
    case Nil{}:
      0n

# Codes
# -----

# before the first call after a new cell, the code adds the bytes of the cells to the
# address of the next one (Emit: Hp.save); once more when it looks into a pair first
def Late(late: Bool, big: Bool) -> Nat:
  match late:
    case False{}:
      0n
    case True{}:
      Two(big, 4n, 7n)

def Fill(late: Bool, big: Bool) -> Nat:
  match late:
    case False{}:
      0n
    case True{}:
      Two(big, 12n, 26n)

# a function of nw words, whose own code has x bytes when it is small, and y when it is large
def Fun.bytes(+nw: Nat, x: Nat, y: Nat) -> Nat:
  Nat.max(Nat.add(46n, Nat.add(Nat.double(nw), x)), Nat.sub(Nat.add(68n, Nat.add(Nat.double(nw), y)), 240n))

# the block of the code c in the environment env: x and y are the bytes of c. Some short
# blocks make no cell, and are counted exactly
def Block.bytes(c: Cd.Code, +env: List<&2, Know>, nw: Nat, +k: Nat, x: Nat, y: Nat) -> Nat:
  match c:
    case Cd.Code.apply{_, f, p}:
      Nat.add(13n, Nat.add(k, Nat.add(Atom.bytes(f, env, False{}), Atom.bytes(p, env, False{}))))
    case Cd.Code.min{a, b}:
      Nat.add(36n, Nat.add(Nat.double(k), Nat.add(Atom.bytes(a, env, False{}), Atom.bytes(b, env, False{}))))
    case Cd.Code.app{d, f, a}:
      Nat.add(Two(d, 42n, 49n), Nat.add(k, Nat.add(Nat.mul(5n, Atom.bytes(f, env, False{})), Atom.bytes(a, env, False{}))))
    case Cd.Code.con{_, _, Cd.Code.con{_, _, Cd.Code.cut{_, Cd.Code.stuck{}}}}:
      13n
    case _:
      Fun.bytes(nw, x, y)

# the words that the code of a function takes, whose argument is dead (d) or not
def Fun.words(d: Bool) -> Nat:
  match d:
    case False{}:
      3n
    case True{}:
      4n

# a value of a function or a thunk: a cell, or a constant when it captures nothing; and what
# the code knows of it
def Hold.bytes(n: Nat, +big: Bool, xs: List<&2, Know>) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+_:
      Nat.add(Two(big, 28n, 45n), Caps.bytes(xs, big))

def Hold.know(n: Nat, big: Bool) -> Know:
  match n:
    case 0n:
      Know.imm{}
    case 1n+_:
      Know.loc(big)

def Hold.late(n: Nat, late: Bool) -> Bool:
  match n:
    case 0n:
      late
    case 1n+_:
      True{}

def Val.pairs(v: Cd.Val) -> Nat:
  match v:
    case Cd.Val.tup{_, a, b}:
      1n+Nat.add(Val.pairs(a), Val.pairs(b))
    case _:
      0n

# the list of the arguments as of a call, and the call
def Args.bytes(as: List<&2, Cd.Atom>, +env: List<&2, Know>, +big: Bool) -> Nat:
  match as:
    case Nil{}:
      0n
    case Con{a, rest}:
      Nat.add(Two(big, 14n, 32n), Nat.add(Atom.bytes(a, env, big), Args.bytes(rest, env, big)))

# a list taken apart: free when the block made it. go: the rest, with what is known of the
# head and of the tail
def Open.bytes(x: Know, +big: Bool, late: Bool, go: Know -> Know -> Bool -> Nat) -> Nat:
  match x:
    case Know.list{a, b}:
      go(a, b, late)
    case +y:
      Nat.add(Two(big, 24n, 52n), Nat.add(Late(late, big), Nat.add(Nat.double(Know.bytes(y, big)), go(Know.head(big), Know.tail(), False{}))))

# a test of a label, which is decided when the label is known; of a list. h and m: the bytes of
# the two codes
def Mat.bytes(x: Know, +big: Bool, late: Bool, h: Nat, m: Nat) -> Nat:
  match x:
    case Know.lab{}:
      Nat.max(h, m)
    case +y:
      Nat.add(Two(big, 28n, 32n), Nat.add(Nat.double(Late(late, big)), Nat.add(Nat.double(Know.bytes(y, big)), Nat.add(h, m))))

def More.bytes(x: Know, +big: Bool, late: Bool, h: Nat, m: Nat) -> Nat:
  match x:
    case Know.list{_, _}:
      h
    case Know.nil{}:
      m
    case +y:
      Nat.add(12n, Nat.add(Late(late, big), Nat.add(Know.bytes(y, big), Nat.add(h, m))))

# the fields of a constructor
def Loads.know(n: Nat, +big: Bool) -> List<&2, Know>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{Know.load(big), Loads.know(p, big)}

# the bytes of the code c in the environment env, with those of the blocks that it makes. k:
# the bytes that push the frame below; late: there are new cells (Late)
def Code.bytes(c: Cd.Code, +big: Bool, +env: List<&2, Know>, +k: Nat, +late: Bool) -> Nat:
  match c:
    case Cd.Code.stuck{}:
      Nat.add(Two(big, 6n, 10n), Late(late, big))
    case Cd.Code.ret{a}:
      Nat.add(Two(big, 12n, 16n), Nat.add(Late(late, big), Nat.add(Nat.double(k), Atom.bytes(a, env, big))))
    case Cd.Code.lit{v}:
      Nat.add(Two(big, 27n, 34n), Nat.add(Nat.double(k), Nat.mul(Two(big, 73n, 111n), Val.pairs(v))))
    case Cd.Code.eval{a}:
      Nat.add(Two(big, 62n, 74n), Nat.add(Nat.mul(3n, Late(late, big)), Nat.add(Nat.mul(4n, k), Nat.mul(8n, Atom.bytes(a, env, big)))))
    case Cd.Code.app{+q, f, x}:
      Nat.add(Two(big, Two(q, 39n, 46n), Two(q, 47n, 54n)), Nat.add(Nat.double(Late(late, big)), Nat.add(k, Nat.add(Nat.mul(5n, Atom.bytes(f, env, big)), Atom.bytes(x, env, big)))))
    case Cd.Code.apply{_, f, p}:
      Nat.add(Two(big, 6n, 10n), Nat.add(Late(late, big), Nat.add(k, Nat.add(Atom.bytes(f, env, big), Atom.bytes(p, env, big)))))
    case Cd.Code.call{_, +as}:
      Nat.add(Two(big, 16n, 20n), Nat.add(Late(late, big), Nat.add(k, Args.bytes(as, env, big))))
    case Cd.Code.jump{_}:
      Nat.add(Two(big, 9n, 13n), Nat.add(Late(late, big), k))
    case Cd.Code.min{a, b}:
      Nat.add(Two(big, 41n, 71n), Nat.add(Late(late, big), Nat.add(Nat.double(k), Nat.add(Atom.bytes(a, env, big), Atom.bytes(b, env, big)))))
    case Cd.Code.push{+f, as, d}:
      +xs = Atoms.know(as, env)
      +fe = Caps.know(xs, [Know.at{2n}])
      Nat.add(Nat.add(Two(big, 35n, 59n), Nat.add(k, Caps.bytes(xs, big))),
        Nat.add(Block.bytes(f, fe, 2n, 6n, Code.bytes(f, False{}, fe, 6n, False{}), Code.bytes(f, True{}, fe, 6n, False{})), Code.bytes(d, big, env, Two(big, 2n, 6n), True{})))
    case Cd.Code.clo{+q, +f, as, d}:
      +xs = Atoms.know(as, env)
      +fe = Caps.know(xs, [Know.at{2n}])
      +n = Caps.count(xs)
      Nat.add(Hold.bytes(n, big, xs),
        Nat.add(Block.bytes(f, fe, Fun.words(q), 2n, Code.bytes(f, False{}, fe, 2n, False{}), Code.bytes(f, True{}, fe, 2n, False{})), Code.bytes(d, big, Env.with(env, [Hold.know(n, big)]), k, Hold.late(n, late))))
    case Cd.Code.exp{+f, as, d}:
      +xs = Atoms.know(as, env)
      +fe = Caps.know(xs, Nil{})
      +n = Caps.count(xs)
      Nat.add(Hold.bytes(n, big, xs),
        Nat.add(Block.bytes(f, fe, 2n, 2n, Code.bytes(f, False{}, fe, 2n, False{}), Code.bytes(f, True{}, fe, 2n, False{})), Code.bytes(d, big, Env.with(env, [Hold.know(n, big)]), k, Hold.late(n, late))))
    case Cd.Code.pap{_, _, a, d}:
      Nat.add(Two(big, 35n, 59n), Nat.add(Atom.bytes(a, env, big), Code.bytes(d, big, Env.with(env, [Know.loc(big)]), k, True{})))
    case Cd.Code.tup{_, a, b, d}:
      Nat.add(Two(big, 51n, 89n), Nat.add(Nat.add(Atom.bytes(a, env, big), Atom.bytes(b, env, big)), Code.bytes(d, big, Env.with(env, [Know.loc(big)]), k, True{})))
    case Cd.Code.con{+a, +b, d}:
      Nat.add(Two(big, 12n, 26n), Nat.add(Late(late, big), Nat.add(Nat.add(Atom.bytes(a, env, big), Atom.bytes(b, env, big)), Code.bytes(d, big, Env.with(env, [Know.list{Atom.know(a, env), Atom.know(b, env)}]), k, False{}))))
    case Cd.Code.open{+a, d}:
      Open.bytes(Atom.know(a, env), big, late, x => y => l => Code.bytes(d, big, Env.with(env, [x, y]), k, l))
    case Cd.Code.split{_, a, d}:
      Nat.add(Two(big, 59n, 89n), Nat.add(Fill(late, big), Nat.add(Nat.mul(3n, Atom.bytes(a, env, big)), Code.bytes(d, big, Env.with(env, [Know.load(big), Know.load(big)]), k, False{}))))
    case Cd.Code.unpair{a, d}:
      Nat.add(Two(big, 66n, 98n), Nat.add(Fill(late, big), Nat.add(Nat.mul(3n, Atom.bytes(a, env, big)), Code.bytes(d, big, Env.with(env, [Know.loc(big), Know.load(big), Know.load(big)]), k, False{}))))
    case Cd.Code.data{a, d}:
      Nat.add(Two(big, 17n, 21n), Nat.add(Late(late, big), Nat.add(Atom.bytes(a, env, big), Code.bytes(d, big, env, k, late))))
    case Cd.Code.rfl{a, d}:
      Nat.add(Two(big, 18n, 22n), Nat.add(Late(late, big), Nat.add(Atom.bytes(a, env, big), Code.bytes(d, big, env, k, late))))
    case Cd.Code.mat{a, _, h, m}:
      Mat.bytes(Atom.know(a, env), big, late, Code.bytes(h, big, env, k, late), Code.bytes(m, big, env, k, late))
    case Cd.Code.more{a, h, m}:
      More.bytes(Atom.know(a, env), big, late, Code.bytes(h, big, env, k, late), Code.bytes(m, big, env, k, late))
    case Cd.Code.case{a, _, +n, h, m}:
      Nat.add(Two(big, 140n, 190n), Nat.add(Nat.add(Fill(late, big), Nat.add(Nat.mul(3n, Atom.bytes(a, env, big)), Nat.mul(Two(big, 60n, 84n), n))),
        Nat.add(Code.bytes(h, big, Env.with(env, Con{Know.loc(big), Loads.know(n, big)}), k, False{}), Code.bytes(m, big, Env.with(env, [Know.loc(big)]), k, False{}))))
    case Cd.Code.cut{as, d}:
      Code.bytes(d, big, Atoms.know(as, env), k, late)

# the main block of a def with the code c, which has the environment list x: a function of nw
# words
def Main.bytes(+c: Cd.Code, x: Know, nw: Nat) -> Nat:
  +env = {[x] : List<&2, Know>}
  Block.bytes(c, env, nw, 2n, Code.bytes(c, False{}, env, 2n, False{}), Code.bytes(c, True{}, env, 2n, False{}))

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

def Ok(b: Bool) -> Data:
  {b == True{} : Bool}

# at most one captured value
def One(as: List<&2, Cd.Atom>) -> Data:
  Ok(Nat.is_lt(List.length(&2, Cd.Atom, as), 2n))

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
      K.P2(K.P2(One(as), Ok(Nat.is_lt(Code.saves(d), 4n))), K.P2(Slim(f), Slim(d)))
    case Cd.Code.clo{_, f, as, d}:
      K.P2(K.P2(One(as), Ok(Code.is_ret(d))), Slim(f))
    case Cd.Code.exp{f, as, d}:
      K.P2(K.P2(One(as), Ok(Code.is_ret(d))), Slim(f))
    case Cd.Code.tup{_, _, _, d}:
      Ok(Code.is_ret(d))
    case Cd.Code.pap{_, _, _, d}:
      Ok(Code.is_ret(d))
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
      K.P2(Ok(Nat.is_lt(n, 16n)), K.P2(Slim(h), Slim(m)))
    case _:
      Ok(True{})
