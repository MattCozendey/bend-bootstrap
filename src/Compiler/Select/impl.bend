import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Program/impl.bend as Pg
import ../Names/impl.bend as Nm
import ../Code/impl.bend as Cd
import ../Native/impl.bend as Nt

# Selection
# =========
#
# The functions of the low language (Native) for a code (Code): one for each
# def, and one for each code that a frame, a function or a thunk holds. A
# value is one word, and the environment of a code is static: each level is a
# local or a word that is known.
#
# A function's code takes its cell, the argument and the frame below; a
# thunk's code takes its cell and the frame below; a frame's code takes the
# value that it waited for and its cell; and a def that is a code to run takes
# its values and the frame below. All of them end with the status of the run.

# Functions of the runtime
# ------------------------

# what the bottom frame does with the last value
def Rt.done() -> Nat:
  0n

# the constructor that a word is, from its label and how many fields it has;
# and the pair that a constructor is
def Rt.case() -> Nat:
  1n

def Rt.split() -> Nat:
  2n

# the label that two labels meet at
def Rt.min() -> Nat:
  3n

# run an unevaluated value
def Rt.eval() -> Nat:
  4n

# call a function with a list of arguments; t: the live ones are unevaluated
def Rt.apply(t: Bool) -> Nat:
  match t:
    case False{}:
      5n
    case True{}:
      6n

# the code of a thunk that is stuck
def Rt.stuck() -> Nat:
  7n

# collect, and go on with a function of n words
def Rt.collect(n: Nat) -> Nat:
  Nat.add(40n, n)

# the words that Rt.split may take
def Split.room() -> Nat:
  32n

# Words
# -----

# the status of a run: a result, no more memory, no result, a request
def Status.ok() -> Nt.Wd:
  Nt.Wd.num{0n}

def Status.memory() -> Nt.Wd:
  Nt.Wd.num{1n}

def Status.none() -> Nt.Wd:
  Nt.Wd.num{2n}

def Status.more() -> Nt.Wd:
  Nt.Wd.num{3n}

# an expression that a test or an operation of one word does not look at
def Exp.any() -> Nt.Exp:
  Nt.Exp.imm{Nt.Wd.none{}}

def Wd.ctor.if(zero: Bool, wnil: Bool, k: List<&2, Word(8n)>) -> Nt.Wd:
  match zero wnil:
    case True{} _:
      Nt.Wd.nat{0n}
    case False{} True{}:
      Nt.Wd.word{0n, WNil{}}
    case False{} False{}:
      Nt.Wd.ctor{k}

# the constructor k with no fields
def Wd.ctor(+k: List<&2, Word(8n)>) -> Nt.Wd:
  Wd.ctor.if(Sd.Name.is_eq(k, Nt.Name.zero()), Sd.Name.is_eq(k, Pg.Program.name.wnil()), k)

# Environments
# ------------

# the word at the level i
def Env.at(env: List<&2, Nt.Exp>, i: Nat) -> Nt.Exp:
  match env i:
    case Nil{} _:
      Exp.any()
    case Con{e, _} 0n:
      e
    case Con{_, rest} 1n+p:
      Env.at(rest, p)

def Env.snoc(env: List<&2, Nt.Exp>, e: Nt.Exp) -> List<&2, Nt.Exp>:
  match env:
    case Nil{}:
      [e]
    case Con{x, rest}:
      Con{x, Env.snoc(rest, e)}

def Dead.of(d: Maybe<&2, Bool>) -> Bool:
  match d:
    case Some{b}:
      b
    case None{}:
      False{}

# the word of an atom. dd: which defs are functions of a dead argument
def Atom.exp(+dd: Nm.Trie<Bool>, env: List<&2, Nt.Exp>, a: Cd.Atom) -> Nt.Exp:
  match a:
    case Cd.Atom.loc{i}:
      Env.at(env, i)
    case Cd.Atom.lab{k}:
      Nt.Exp.imm{Nt.Wd.lab{k}}
    case Cd.Atom.rfl{}:
      Nt.Exp.imm{Nt.Wd.rfl{}}
    case Cd.Atom.opq{}:
      Nt.Exp.imm{Nt.Wd.opq{}}
    case Cd.Atom.nil{}:
      Nt.Exp.imm{Nt.Wd.nil{}}
    case Cd.Atom.glo{+k}:
      Nt.Exp.imm{Nt.Wd.fun{Dead.of(Nm.Trie.get(Bool, k, dd)), Nt.Fn.def{k, 0n}}}
    case Cd.Atom.bad{}:
      Nt.Exp.imm{Nt.Wd.exp{Nt.Fn.rt{Rt.stuck()}}}

def Atom.exps(+dd: Nm.Trie<Bool>, +env: List<&2, Nt.Exp>, as: List<&2, Cd.Atom>) -> List<&2, Nt.Exp>:
  match as:
    case Nil{}:
      Nil{}
    case Con{a, rest}:
      Con{Atom.exp(dd, env, a), Atom.exps(dd, env, rest)}

# What a code captures
# --------------------

# the words that a cell stores, the environment of its code, and how many
# words the cell stores
type Caps is Data:
  Caps{es: List<&2, Nt.Exp>, env: List<&2, Nt.Exp>, n: Nat}

def Caps.con(e: Nt.Exp, l: Nt.Exp, r: Caps) -> Caps:
  match r:
    case Caps{es, env, n}:
      Caps{Con{e, es}, Con{l, env}, 1n+n}

def Caps.known(e: Nt.Exp, r: Caps) -> Caps:
  match r:
    case Caps{es, env, n}:
      Caps{es, Con{e, env}, n}

# the captured values es; the code finds each in a local, from l on, or knows
# it; last: the environment after them
def Caps.of(es: List<&2, Nt.Exp>, +l: Nat, last: List<&2, Nt.Exp>) -> Caps:
  match es:
    case Nil{}:
      Caps{Nil{}, last, 0n}
    case Con{Nt.Exp.imm{w}, rest}:
      Caps.known(Nt.Exp.imm{w}, Caps.of(rest, l, last))
    case Con{e, rest}:
      Caps.con(e, Nt.Exp.loc{l}, Caps.of(rest, 1n+l, last))

# c, after it binds the n words of the cell e from the word i on
def Caps.load(n: Nat, e: Nt.Exp, +i: Nat, c: Nt.Ins) -> Nt.Ins:
  match n:
    case 0n:
      c
    case 1n+p:
      +e0 = e
      Nt.Ins.let{Nt.Exp.load{e0, i}, Caps.load(p, e0, 1n+i, c)}

# Functions
# ---------

# the first n locals, before es
def Exp.locs(n: Nat, +i: Nat, es: List<&2, Nt.Exp>) -> List<&2, Nt.Exp>:
  match n:
    case 0n:
      es
    case 1n+p:
      Con{Nt.Exp.loc{i}, Exp.locs(p, 1n+i, es)}

# the function f of n words and of the code c, which takes m words for cells
def Fun.of(m: Nat, +f: Nt.Fn, +n: Nat, c: Nt.Ins) -> Nt.Fun:
  match m:
    case 0n:
      Nt.Fun{f, n, c}
    case 1n+(+p):
      Nt.Fun{f, n, Nt.Ins.if{Nt.Test.lt{}, Nt.Exp.reg{Nt.Reg.lim()}, Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.reg{Nt.Reg.hp()}, Nt.Exp.imm{Nt.Wd.num{1n+p}}},
        Nt.Ins.jump{Nt.Fn.rt{Rt.collect(n)}, Exp.locs(n, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+p}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}])}, c}}

# where the code belongs: to the def k, or to the runtime
type Home is Data:
  Home.def{k: List<&2, Word(8n)>}
  Home.rt{}

# its function u
def Home.fn(o: Home, u: Nat) -> Nt.Fn:
  match o:
    case Home.def{k}:
      Nt.Fn.def{k, u}
    case Home.rt{}:
      Nt.Fn.rt{u}

# the instructions of a code, the words that they take for cells, the functions
# made so far, the last one first, and the next function's number
type Gen is Data:
  Gen{c: Nt.Ins, m: Nat, fs: List<&2, Nt.Fun>, u: Nat}

def Gen.with(g: Gen, m: Nat, f: Nt.Ins -> Nt.Ins) -> Gen:
  match g:
    case Gen{c, m0, fs, u}:
      Gen{f(c), Nat.add(m, m0), fs, u}

def Gen.or.of(g: Gen, c: Nt.Ins, m: Nat, f: Nt.Ins -> Nt.Ins -> Nt.Ins) -> Gen:
  match g:
    case Gen{c2, m2, fs, u}:
      Gen{f(c, c2), Nat.max(m, m2), fs, u}

# the code g or the code that next gives, with the functions of both
def Gen.or(g: Gen, next: List<&2, Nt.Fun> -> Nat -> Gen, f: Nt.Ins -> Nt.Ins -> Nt.Ins) -> Gen:
  match g:
    case Gen{c, m, fs, u}:
      Gen.or.of(next(fs, u), c, m, f)

# g is the code of a function of n words, which first does f; next gets the
# function's name
def Gen.fun(g: Gen, +o: Home, n: Nat, f: Nt.Ins -> Nt.Ins, next: Nt.Fn -> List<&2, Nt.Fun> -> Nat -> Gen) -> Gen:
  match g:
    case Gen{c, m, fs, +u}:
      +fn = Home.fn(o, u)
      next(fn, Con{Fun.of(m, fn, n, f(c)), fs}, 1n+u)

# Instructions
# ------------

# end with the status that says that the program has no result
def Ins.stuck() -> Nt.Ins:
  Nt.Ins.ret{Nt.Exp.imm{Status.none()}}

# give the word e to the frame k
def Ins.give(e: Nt.Exp, +k: Nt.Exp) -> Nt.Ins:
  Nt.Ins.goto{Nt.Exp.load{k, 0n}, [e, k]}

# the word that names the code of e, a function or a thunk
def Exp.code(+e: Nt.Exp) -> Nt.Exp:
  Nt.Exp.if{Nt.Test.ptr{}, e, Exp.any(), Nt.Exp.load{e, 0n}, e}

def Ins.app.known(ok: Bool, d: Bool, +g: Nt.Fn, x: Nt.Exp, k: Nt.Exp) -> Nt.Ins:
  match ok:
    case True{}:
      Nt.Ins.jump{g, [Nt.Exp.imm{Nt.Wd.fun{d, g}}, x, k]}
    case False{}:
      Ins.stuck()

# call the function f, whose argument is dead (d) or not
def Ins.app(d: Bool, f: Nt.Exp, x: Nt.Exp, k: Nt.Exp) -> Nt.Ins:
  match f:
    case Nt.Exp.imm{Nt.Wd.fun{+b, +g}}:
      Ins.app.known(Nt.Bool.is_eq(b, d), b, g, x, k)
    case +f0:
      Nt.Ins.if{Nt.Test.fun{d}, f0, Exp.any(), Nt.Ins.goto{Exp.code(f0), [f0, x, k]}, Ins.stuck()}

# run the unevaluated value e
def Ins.eval(+e: Nt.Exp, +k: Nt.Exp) -> Nt.Ins:
  Nt.Ins.if{Nt.Test.data{}, e, Exp.any(), Ins.give(e, k),
    Nt.Ins.if{Nt.Test.exp{}, e, Exp.any(), Nt.Ins.goto{Exp.code(e), [e, k]},
      Nt.Ins.jump{Nt.Fn.rt{Rt.eval()}, [e, k]}}}

# bind the pair that e is, or none
def Ins.pair(+e: Nt.Exp, c: Nt.Ins) -> Nt.Ins:
  Nt.Ins.fix{Nt.Test.is_pair{}, e, Exp.any(), e, Rt.split(), [e], c}

# bind the two words of the cell e
def Ins.both(+e: Nt.Exp, c: Nt.Ins) -> Nt.Ins:
  Nt.Ins.let{Nt.Exp.load{e, 0n}, Nt.Ins.let{Nt.Exp.load{e, 1n}, c}}

def Test.first(d: Bool) -> Nt.Test:
  match d:
    case True{}:
      Nt.Test.pair{Bk.Quan.Q0{}}
    case False{}:
      Nt.Test.live{}

# the label of the quantity of the pair e: Q0 or Q1
def Exp.flag(e: Nt.Exp) -> Nt.Exp:
  Nt.Exp.if{Nt.Test.pair{Bk.Quan.Q0{}}, e, Exp.any(), Nt.Exp.imm{Nt.Wd.lab{Cd.Name.quan(True{})}}, Nt.Exp.imm{Nt.Wd.lab{Cd.Name.quan(False{})}}}

# bind e as a constructor: the constructor k with n fields, when it is that
def Ins.ctor(+e: Nt.Exp, k: List<&2, Word(8n)>, n: Nat, c: Nt.Ins) -> Nt.Ins:
  Nt.Ins.fix{Nt.Test.is_ctor{}, e, Exp.any(), e, Rt.case(), [e, Nt.Exp.imm{Nt.Wd.lab{k}}, Nt.Exp.imm{Nt.Wd.num{n}}], c}

# bind the n fields of e, the constructor k, from the field i on
def Ins.fields(n: Nat, +k: List<&2, Word(8n)>, +e: Nt.Exp, +i: Nat, c: Nt.Ins) -> Nt.Ins:
  match n:
    case 0n:
      c
    case 1n+p:
      Nt.Ins.let{Nt.Exp.field{k, e, i}, Ins.fields(p, k, e, 1n+i, c)}

# Codes
# -----

# a frame, from what its code captures: body gives the code of the frame, and
# rest the code that runs before it
def Push.gen(r: Caps, +o: Home, +k: Nt.Exp, body: List<&2, Nt.Exp> -> Nat -> Gen, rest: List<&2, Nt.Fun> -> Nat -> Gen) -> Gen:
  match r:
    case Caps{+es, env, +m}:
      Gen.fun(body(env, 3n+m), o, 2n, c => Nt.Ins.let{Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, Caps.load(m, Nt.Exp.loc{1n}, 2n, c)},
        +fn => fs => u => Gen.with(rest(fs, u), 2n+m, c => Nt.Ins.cell{Nt.Cell.frame{}, Con{Nt.Exp.imm{Nt.Wd.hdr{2n+m, fn}}, Con{k, es}}, c}))

# a cell of the kind t, or the word w when the code captures nothing
def Hold.gen(+m: Nat, w: Nt.Wd, +t: Nt.Cell, +fn: Nt.Fn, +es: List<&2, Nt.Exp>, +n: Nat, fs: List<&2, Nt.Fun>, u: Nat, rest: Nt.Exp -> Nat -> List<&2, Nt.Fun> -> Nat -> Gen) -> Gen:
  match m:
    case 0n:
      rest(Nt.Exp.imm{w}, n, fs, u)
    case 1n+(+p):
      Gen.with(rest(Nt.Exp.loc{n}, 1n+n, fs, u), 2n+p, c => Nt.Ins.cell{t, Con{Nt.Exp.imm{Nt.Wd.hdr{2n+p, fn}}, es}, c})

# a function of an argument that is dead (d) or not
def Clo.gen(r: Caps, +o: Home, +d: Bool, +n: Nat, body: List<&2, Nt.Exp> -> Nat -> Gen, rest: Nt.Exp -> Nat -> List<&2, Nt.Fun> -> Nat -> Gen) -> Gen:
  match r:
    case Caps{es, env, +m}:
      Gen.fun(body(env, 3n+m), o, 3n, c => Caps.load(m, Nt.Exp.loc{0n}, 1n, c),
        +fn => fs => u => Hold.gen(m, Nt.Wd.fun{d, fn}, Nt.Cell.fun{d}, fn, es, n, fs, u, rest))

def Thunk.gen(r: Caps, +o: Home, +n: Nat, body: List<&2, Nt.Exp> -> Nat -> Gen, rest: Nt.Exp -> Nat -> List<&2, Nt.Fun> -> Nat -> Gen) -> Gen:
  match r:
    case Caps{es, env, +m}:
      Gen.fun(body(env, 2n+m), o, 2n, c => Caps.load(m, Nt.Exp.loc{0n}, 1n, c),
        +fn => fs => u => Hold.gen(m, Nt.Wd.exp{fn}, Nt.Cell.exp{}, fn, es, n, fs, u, rest))

def Env.append(env: List<&2, Nt.Exp>, es: List<&2, Nt.Exp>) -> List<&2, Nt.Exp>:
  match env:
    case Nil{}:
      es
    case Con{x, rest}:
      Con{x, Env.append(rest, es)}

# the instructions of c, with the environment env, the frame k and n locals.
# dd: which defs are functions of a dead argument
def Code.gen(c: Cd.Code, +dd: Nm.Trie<Bool>, +o: Home, +env: List<&2, Nt.Exp>, +k: Nt.Exp, +n: Nat, fs: List<&2, Nt.Fun>, u: Nat) -> Gen:
  match c:
    case Cd.Code.ret{a}:
      Gen{Ins.give(Atom.exp(dd, env, a), k), 0n, fs, u}
    case Cd.Code.eval{a}:
      Gen{Ins.eval(Atom.exp(dd, env, a), k), 0n, fs, u}
    case Cd.Code.app{d, f, x}:
      Gen{Ins.app(d, Atom.exp(dd, env, f), Atom.exp(dd, env, x), k), 0n, fs, u}
    case Cd.Code.apply{t, f, p}:
      Gen{Nt.Ins.jump{Nt.Fn.rt{Rt.apply(t)}, [Atom.exp(dd, env, f), Atom.exp(dd, env, p), k]}, 0n, fs, u}
    case Cd.Code.jump{j, i, as}:
      Gen{Nt.Ins.jump{Nt.Fn.def{j, i}, Env.snoc(Atom.exps(dd, env, as), k)}, 0n, fs, u}
    case Cd.Code.push{f, as, c2}:
      Push.gen(Caps.of(Atom.exps(dd, env, as), 3n, [Nt.Exp.loc{0n}]), o, k,
        env2 => n2 => Code.gen(f, dd, o, env2, Nt.Exp.loc{2n}, n2, fs, u),
        fs2 => u2 => Code.gen(c2, dd, o, env, Nt.Exp.loc{n}, 1n+n, fs2, u2))
    case Cd.Code.tup{+q, a, b, c2}:
      +ea = Atom.exp(dd, env, a)
      +eb = Atom.exp(dd, env, b)
      Gen.with(Code.gen(c2, dd, o, Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n, fs, u), 2n, d => Nt.Ins.cell{Nt.Cell.pair{q}, [ea, eb], d})
    case Cd.Code.con{a, b, c2}:
      +ea = Atom.exp(dd, env, a)
      +eb = Atom.exp(dd, env, b)
      Gen.with(Code.gen(c2, dd, o, Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n, fs, u), 2n, d => Nt.Ins.cell{Nt.Cell.con{}, [ea, eb], d})
    case Cd.Code.clo{d, f, as, c2}:
      Clo.gen(Caps.of(Atom.exps(dd, env, as), 3n, [Nt.Exp.loc{1n}]), o, d, n,
        env2 => n2 => Code.gen(f, dd, o, env2, Nt.Exp.loc{2n}, n2, fs, u),
        e => n2 => fs2 => u2 => Code.gen(c2, dd, o, Env.snoc(env, e), k, n2, fs2, u2))
    case Cd.Code.exp{f, as, c2}:
      Thunk.gen(Caps.of(Atom.exps(dd, env, as), 2n, Nil{}), o, n,
        env2 => n2 => Code.gen(f, dd, o, env2, Nt.Exp.loc{1n}, n2, fs, u),
        e => n2 => fs2 => u2 => Code.gen(c2, dd, o, Env.snoc(env, e), k, n2, fs2, u2))
    case Cd.Code.open{a, c2}:
      +e = Atom.exp(dd, env, a)
      Gen.with(Code.gen(c2, dd, o, Env.append(env, [Nt.Exp.loc{n}, Nt.Exp.loc{1n+n}]), k, 2n+n, fs, u), 0n, d => Ins.both(e, d))
    case Cd.Code.split{+d, a, c2}:
      +e = Atom.exp(dd, env, a)
      Gen.with(Code.gen(c2, dd, o, Env.append(env, [Nt.Exp.loc{1n+n}, Nt.Exp.loc{2n+n}]), k, 3n+n, fs, u), Split.room(),
        c3 => Ins.pair(e, Nt.Ins.if{Test.first(d), Nt.Exp.loc{n}, Exp.any(), Ins.both(Nt.Exp.loc{n}, c3), Ins.stuck()}))
    case Cd.Code.unpair{a, c2}:
      +e = Atom.exp(dd, env, a)
      Gen.with(Code.gen(c2, dd, o, Env.append(env, [Nt.Exp.loc{1n+n}, Nt.Exp.loc{2n+n}, Nt.Exp.loc{3n+n}]), k, 4n+n, fs, u), Split.room(),
        c3 => Ins.pair(e, Nt.Ins.if{Nt.Test.is_pair{}, Nt.Exp.loc{n}, Exp.any(), Nt.Ins.let{Exp.flag(Nt.Exp.loc{n}), Ins.both(Nt.Exp.loc{n}, c3)}, Ins.stuck()}))
    case Cd.Code.data{a, c2}:
      +e = Atom.exp(dd, env, a)
      Gen.with(Code.gen(c2, dd, o, env, k, n, fs, u), 0n, d => Nt.Ins.if{Nt.Test.data{}, e, Exp.any(), d, Ins.stuck()})
    case Cd.Code.mat{a, +j, h, m}:
      +e = Atom.exp(dd, env, a)
      Gen.or(Code.gen(h, dd, o, env, k, n, fs, u), fs2 => u2 => Code.gen(m, dd, o, env, k, n, fs2, u2),
        ch => cm => Nt.Ins.if{Nt.Test.lab{j}, e, Exp.any(), ch, Nt.Ins.if{Nt.Test.is_lab{}, e, Exp.any(), cm, Ins.stuck()}})
    case Cd.Code.case{a, +j, +r, h, m}:
      +e = Atom.exp(dd, env, a)
      Gen.or(Code.gen(h, dd, o, Env.append(env, Exp.locs(r, 1n+n, Nil{})), k, Nat.add(r, 1n+n), fs, u), fs2 => u2 => Code.gen(m, dd, o, env, k, 1n+n, fs2, u2),
        ch => cm => Ins.ctor(e, j, r, Nt.Ins.if{Nt.Test.ctor{j}, Nt.Exp.loc{n}, Exp.any(),
          Nt.Ins.if{Nt.Test.count{j, r}, Nt.Exp.loc{n}, Exp.any(), Ins.fields(r, j, Nt.Exp.loc{n}, 0n, ch), Ins.stuck()}, cm}))
    case Cd.Code.rfl{a, c2}:
      +e = Atom.exp(dd, env, a)
      Gen.with(Code.gen(c2, dd, o, env, k, n, fs, u), 0n, d => Nt.Ins.if{Nt.Test.rfl{}, e, Exp.any(), d, Ins.stuck()})
    case Cd.Code.min{a, b}:
      Gen{Nt.Ins.call{Rt.min(), [Atom.exp(dd, env, a), Atom.exp(dd, env, b)],
        Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{n}, Exp.any(), Ins.stuck(), Ins.give(Nt.Exp.loc{n}, k)}}, 0n, fs, u}
    case Cd.Code.cut{as, c2}:
      Code.gen(c2, dd, o, Atom.exps(dd, env, as), k, n, fs, u)
    case Cd.Code.mark{_, _, c2}:
      Code.gen(c2, dd, o, env, k, n, fs, u)
    case Cd.Code.stuck{}:
      Gen{Ins.stuck(), 0n, fs, u}

# Defs
# ----

# the blocks of a def, the last one first, and the functions that they hold
type Blocks is Data:
  Blocks{bs: List<&2, Nt.Fun>, fs: List<&2, Nt.Fun>, u: Nat}

def Block.of(g: Gen, f: Nt.Fn, n: Nat, bs: List<&2, Nt.Fun>) -> Blocks:
  match g:
    case Gen{c, m, fs, u}:
      Blocks{Con{Fun.of(m, f, n, c), bs}, fs, u}

# the function of a def: a function has its cell, the argument and the frame
def Def.block(+dd: Nm.Trie<Bool>, d: Cd.Def, bs: List<&2, Nt.Fun>, fs: List<&2, Nt.Fun>, u: Nat) -> Blocks:
  match d:
    case Cd.Def.fun{+k, j, _, f}:
      Block.of(Code.gen(f, dd, Home.def{k}, [Nt.Exp.imm{Nt.Wd.nil{}}, Nt.Exp.loc{1n}], Nt.Exp.loc{2n}, 3n, fs, u), Nt.Fn.def{k, j}, 3n, bs)
    case Cd.Def.run{+k, j, f}:
      Block.of(Code.gen(f, dd, Home.def{k}, [Nt.Exp.loc{0n}], Nt.Exp.loc{1n}, 2n, fs, u), Nt.Fn.def{k, j}, 2n, bs)

def Funs.rev(fs: List<&2, Nt.Fun>, r: List<&2, Nt.Fun>) -> List<&2, Nt.Fun>:
  match fs:
    case Nil{}:
      r
    case Con{f, rest}:
      Funs.rev(rest, Con{f, r})

def Blocks.funs(b: Blocks) -> List<&2, Nt.Fun>:
  match b:
    case Blocks{bs, fs, _}:
      Funs.rev(bs, Funs.rev(fs, Nil{}))

def Defs.blocks(ds: List<&2, Cd.Def>, +dd: Nm.Trie<Bool>, b: Blocks) -> Blocks:
  match ds b:
    case Nil{} b0:
      b0
    case Con{d, rest} Blocks{bs, fs, u}:
      Defs.blocks(rest, dd, Def.block(dd, d, bs, fs, u))

# the functions of the defs ds, all of one name: the number of a function is
# its place in the list
def Defs.funs(+ds: List<&2, Cd.Def>, +dd: Nm.Trie<Bool>) -> List<&2, Nt.Fun>:
  Blocks.funs(Defs.blocks(ds, dd, Blocks{Nil{}, Nil{}, List.length(&2, Cd.Def, ds)}))
