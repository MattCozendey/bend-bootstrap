import Base
import ../../Book/impl.bend as Bk
import ../../Program/impl.bend as Pg
import ../Code/impl.bend as Cd
import ../Native/impl.bend as Nt
import ../Flow/impl.bend as Fl

# Selection
# =========
#
# The functions of the low language (Native) for the blocks of a program
# (Flow), one for each. A value is one word, and the environment of a code is
# static: each level is an expression, a local or a load from a cell that a
# local points to.
#
# The words of a function: those that it is called with, then the frame below.
# A function's code is called with its cell and the argument, a thunk's code
# with its cell, a frame's code with the value that it waited for and its cell,
# and any other block with its values. A frame's cell has the frame below. All
# of them end with the status of the run. A function of a dead argument takes
# one word more: so a call that disagrees with it on this traps.

# Functions of the runtime
# ------------------------

# what the bottom frame does with the last value
def Rt.done() -> Nat:
  0n

# Flow's Code.norm of a word that is no constructor, or none; and the pair that
# a constructor is, or none
def Rt.norm() -> Nat:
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

# a cell of the constructor Succ, WCon or U32, whose fields make no number
def Rt.box(s: Nt.Special) -> Nat:
  match s:
    case Nt.Special.succ{}:
      18n
    case Nt.Special.wcon{}:
      40n
    case _:
      41n

# collect, and go on with a function of n words
def Rt.collect(n: Nat) -> Nat:
  Nat.add(42n, n)

# the words that Rt.norm and Rt.split may take
def Norm.room() -> Nat:
  16n

def Split.room() -> Nat:
  32n

# Words
# -----

# an expression that a test or an operation of one word does not look at
def Exp.any() -> Nt.Exp:
  Nt.Exp.imm{Nt.Wd.none{}}

def Wd.fun(vs: Fl.Val, w: Nt.Wd) -> Nt.Wd:
  match vs:
    case Fl.Val.nil{}:
      w
    case _:
      Nt.Wd.none{}

# the word of a value that has no cell
def Wd.of(v: Fl.Val) -> Nt.Wd:
  match v:
    case Fl.Val.lab{k}:
      Nt.Wd.lab{k}
    case Fl.Val.rfl{}:
      Nt.Wd.rfl{}
    case Fl.Val.opq{}:
      Nt.Wd.opq{}
    case Fl.Val.nil{}:
      Nt.Wd.nil{}
    case Fl.Val.ctor{k, vs}:
      Wd.fun(vs, Nt.Wd.ctor{k})
    case Fl.Val.odd{k}:
      Nt.Wd.odd{k}
    case Fl.Val.nat{n}:
      Nt.Wd.nat{n}
    case Fl.Val.u32{U32{w}}:
      Nt.Wd.u32{w}
    case Fl.Val.word{n, w}:
      Nt.Wd.word{n, w}
    case Fl.Val.fun{f, vs}:
      Wd.fun(vs, Nt.Wd.fun{f})
    case Fl.Val.exp{f, vs}:
      Wd.fun(vs, Nt.Wd.exp{f})
    case _:
      Nt.Wd.none{}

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

def Env.append(env: List<&2, Nt.Exp>, es: List<&2, Nt.Exp>) -> List<&2, Nt.Exp>:
  match env:
    case Nil{}:
      es
    case Con{x, rest}:
      Con{x, Env.append(rest, es)}

def Env.set(env: List<&2, Nt.Exp>, i: Nat, e: Nt.Exp) -> List<&2, Nt.Exp>:
  match env i:
    case Nil{} _:
      Nil{}
    case Con{_, rest} 0n:
      Con{e, rest}
    case Con{x, rest} 1n+p:
      Con{x, Env.set(rest, p, e)}

def Atom.exp(env: List<&2, Nt.Exp>, a: Fl.Atom) -> Nt.Exp:
  match a:
    case Fl.Atom.loc{i}:
      Env.at(env, i)
    case Fl.Atom.imm{v}:
      Nt.Exp.imm{Wd.of(v)}

def Atom.exps(+env: List<&2, Nt.Exp>, as: List<&2, Fl.Atom>) -> List<&2, Nt.Exp>:
  match as:
    case Nil{}:
      Nil{}
    case Con{a, rest}:
      Con{Atom.exp(env, a), Atom.exps(env, rest)}

# the first n locals, before es
def Exp.locs(n: Nat, +i: Nat, es: List<&2, Nt.Exp>) -> List<&2, Nt.Exp>:
  match n:
    case 0n:
      es
    case 1n+p:
      Con{Nt.Exp.loc{i}, Exp.locs(p, 1n+i, es)}

# n words of the cell at the local l, from the word i on
def Exp.loads(n: Nat, +l: Nat, +i: Nat) -> List<&2, Nt.Exp>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{Nt.Exp.load{Nt.Exp.loc{l}, i}, Exp.loads(p, l, 1n+i)}

# Instructions
# ------------

# end with the status that says that the program has no result
def Ins.stuck() -> Nt.Ins:
  Nt.Ins.ret{Nt.Exp.imm{Nt.Status.none()}}

# give the word e to the frame k
def Ins.give(e: Nt.Exp, +k: Nt.Exp) -> Nt.Ins:
  Nt.Ins.goto{Nt.Exp.load{k, 0n}, [e, k]}

# the word that names the code of e, a function or a thunk
def Exp.code(+e: Nt.Exp) -> Nt.Exp:
  Nt.Exp.if{Nt.Test.ptr{}, e, Exp.any(), Nt.Exp.load{e, 0n}, e}

# the words for a function: its cell f, its argument, dead (d) or not, and the
# frame below
def Call.words(d: Bool, f: Nt.Exp, x: Nt.Exp, k: Nt.Exp) -> List<&2, Nt.Exp>:
  match d:
    case False{}:
      [f, x, k]
    case True{}:
      [f, x, k, Exp.any()]

# call the function f, whose argument is dead (d) or not
def Ins.app(d: Bool, f: Nt.Exp, x: Nt.Exp, k: Nt.Exp) -> Nt.Ins:
  match f:
    case Nt.Exp.imm{Nt.Wd.fun{+g}}:
      Nt.Ins.goto{Nt.Exp.imm{Nt.Wd.fun{g}}, Call.words(d, Nt.Exp.imm{Nt.Wd.fun{g}}, x, k)}
    case +f0:
      Nt.Ins.if{Nt.Test.fun{}, f0, Exp.any(), Nt.Ins.goto{Exp.code(f0), Call.words(d, f0, x, k)}, Ins.stuck()}

# run the unevaluated value e
def Ins.eval(+e: Nt.Exp, +k: Nt.Exp) -> Nt.Ins:
  Nt.Ins.if{Nt.Test.data{}, e, Exp.any(), Ins.give(e, k),
    Nt.Ins.if{Nt.Test.exp{}, e, Exp.any(), Nt.Ins.goto{Exp.code(e), [e, k]},
      Nt.Ins.jump{Nt.Fn.rt{Rt.eval()}, [e, k]}}}

# bind the pair that e is
def Ins.pair(+e: Nt.Exp, c: Nt.Ins) -> Nt.Ins:
  Nt.Ins.fix{Nt.Test.is_pair{}, e, Exp.any(), e, Rt.split(), [e], c}

def Test.first(d: Bool) -> Nt.Test:
  match d:
    case True{}:
      Nt.Test.pair{Bk.Quan.Q0{}}
    case False{}:
      Nt.Test.live{}

# the label of the quantity of the pair e: Q0 or Q1
def Exp.flag(e: Nt.Exp) -> Nt.Exp:
  Nt.Exp.if{Nt.Test.pair{Bk.Quan.Q0{}}, e, Exp.any(), Nt.Exp.imm{Nt.Wd.lab{Cd.Name.quan(True{})}}, Nt.Exp.imm{Nt.Wd.lab{Cd.Name.quan(False{})}}}

# bind e as a constructor
def Ins.norm(+e: Nt.Exp, c: Nt.Ins) -> Nt.Ins:
  Nt.Ins.fix{Nt.Test.is_ctor{}, e, Exp.any(), e, Rt.norm(), [e], c}

def Code.is_stuck(c: Fl.Code) -> Bool:
  match c:
    case Fl.Code.stuck{}:
      True{}
    case _:
      False{}

# bind the fields from i on, n of them, of e, the constructor k
def Ins.fields(n: Nat, +k: List<&2, Word(8n)>, +e: Nt.Exp, +i: Nat, c: Nt.Ins) -> Nt.Ins:
  match n:
    case 0n:
      c
    case 1n+p:
      Nt.Ins.let{Nt.Exp.field{k, e, i}, Ins.fields(p, k, e, 1n+i, c)}

# Codes
# -----

# the instructions of a code, and the words that they take for cells
type Gen is Data:
  Gen{c: Nt.Ins, m: Nat}

def Gen.with(g: Gen, m: Nat, f: Nt.Ins -> Nt.Ins) -> Gen:
  match g:
    case Gen{c, m0}:
      Gen{f(c), Nat.add(m, m0)}

def Gen.or(g: Gen, h: Gen, f: Nt.Ins -> Nt.Ins -> Nt.Ins) -> Gen:
  match g h:
    case Gen{c, m} Gen{d, n}:
      Gen{f(c, d), Nat.max(m, n)}

def Gen.or3(g: Gen, h: Gen, i: Gen, f: Nt.Ins -> Nt.Ins -> Nt.Ins -> Nt.Ins) -> Gen:
  match g h i:
    case Gen{c, m} Gen{d, n} Gen{e, o}:
      Gen{f(c, d, e), Nat.max(m, Nat.max(n, o))}

# a cell whose first word names its code: the function f, or the word w when
# it captures nothing
def Hold.cell(es: List<&2, Nt.Exp>, w: Nt.Wd, t: Nt.Cell, f: Nt.Fn, c: Nt.Ins) -> Nt.Ins:
  match es:
    case Nil{}:
      Nt.Ins.let{Nt.Exp.imm{w}, c}
    case Con{e, +rest}:
      Nt.Ins.cell{t, Con{Nt.Exp.imm{Nt.Wd.hdr{2n+List.length(&2, Nt.Exp, rest), f}}, Con{e, rest}}, c}

# a constructor that can be a number: s names it
def Ctor.special(s: Nt.Special, +k: List<&2, Word(8n)>, es: List<&2, Nt.Exp>, c: Nt.Ins) -> Nt.Ins:
  match s es:
    case Nt.Special.succ{} Con{+x, Nil{}}:
      Nt.Ins.fix{Nt.Test.small{}, x, Exp.any(), Nt.Exp.op{Nt.Op.succ{}, x, Exp.any()}, Rt.box(Nt.Special.succ{}), [x], c}
    case Nt.Special.wcon{} Con{+x, Con{+y, Nil{}}}:
      Nt.Ins.fix{Nt.Test.bits{}, x, y, Nt.Exp.op{Nt.Op.cons{}, x, y}, Rt.box(Nt.Special.wcon{}), [x, y], c}
    case Nt.Special.u32{} Con{+x, Nil{}}:
      Nt.Ins.fix{Nt.Test.num{Nt.Num.word{32n}}, x, Exp.any(), Nt.Exp.op{Nt.Op.to_u32{}, x, Exp.any()}, Rt.box(Nt.Special.u32{}), [x], c}
    case _ +es0:
      Nt.Ins.cell{Nt.Cell.ctor{k, List.length(&2, Nt.Exp, es0)}, es0, c}

# whether p gives a Nat that can be larger than its operands
def Prim.grows(p: Nt.Prim) -> Bool:
  match p:
    case Nt.Prim.nat_add{}:
      True{}
    case Nt.Prim.nat_mul{}:
      True{}
    case Nt.Prim.nat_double{}:
      True{}
    case _:
      False{}

# c, after the number in the local l: a Nat that no word holds is a term that no
# memory holds
def Prim.ins(grows: Bool, l: Nat, c: Nt.Ins) -> Nt.Ins:
  match grows:
    case True{}:
      Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{l}, Exp.any(), Nt.Ins.ret{Nt.Exp.imm{Nt.Status.memory()}}, c}
    case False{}:
      c

# l: the local that o binds
def Op.ins(o: Fl.Op, +env: List<&2, Nt.Exp>, +l: Nat, c: Nt.Ins) -> Nt.Ins:
  match o:
    case Fl.Op.tup{q, a, b}:
      Nt.Ins.cell{Nt.Cell.pair{q}, [Atom.exp(env, a), Atom.exp(env, b)], c}
    # Code.gen binds it
    case Fl.Op.con{_, _}:
      c
    case Fl.Op.ctor{+k, as}:
      Ctor.special(Nt.Special.of(k), k, Atom.exps(env, as), c)
    case Fl.Op.fun{+f, as}:
      Hold.cell(Atom.exps(env, as), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, c)
    case Fl.Op.exp{+f, as}:
      Hold.cell(Atom.exps(env, as), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, c)
    case Fl.Op.prim{+p, a, b}:
      Nt.Ins.let{Nt.Exp.op{Nt.Op.prim{p}, Atom.exp(env, a), Atom.exp(env, b)}, Prim.ins(Prim.grows(p), l, c)}
    case Fl.Op.pick{r, a, b, x, y}:
      Nt.Ins.let{Nt.Exp.if{Nt.Test.rel{r}, Atom.exp(env, a), Atom.exp(env, b), Atom.exp(env, x), Atom.exp(env, y)}, c}

# the words that the cell of o takes
def Op.room(o: Fl.Op) -> Nat:
  match o:
    case Fl.Op.tup{_, _, _}:
      2n
    case Fl.Op.con{_, _}:
      2n
    case Fl.Op.ctor{_, as}:
      List.length(&2, Fl.Atom, as)
    case Fl.Op.fun{_, as}:
      1n+List.length(&2, Fl.Atom, as)
    case Fl.Op.exp{_, as}:
      1n+List.length(&2, Fl.Atom, as)
    case _:
      0n

# the fields of the constructor k at the local l: loads, or locals when k can
# be a number
type Fields is Data:
  Fields.load{}
  Fields.let{}

def Fields.of(s: Nt.Special) -> Fields:
  match s:
    case Nt.Special.none{}:
      Fields.load{}
    case _:
      Fields.let{}

# the case of the constructor k with the fields r of the word e: go gives the
# code of the case from its environment and its next local
def Arm.gen(s: Fields, +r: Nat, +k: List<&2, Word(8n)>, +e: Nt.Exp, +n: Nat, env: List<&2, Nt.Exp>, go: List<&2, Nt.Exp> -> Nat -> Gen) -> Gen:
  match s e:
    case Fields.load{} Nt.Exp.loc{l}:
      go(Env.append(env, Exp.loads(r, l, 0n)), n)
    case _ e0:
      Gen.with(go(Env.append(env, Exp.locs(r, n, Nil{})), Nat.add(r, n)), 0n, c => Ins.fields(r, k, e0, 0n, c))

# h when e is the constructor k with n fields; o when it is k with others; else
# m. only: o and m are stuck
def Arm.ins(only: Bool, +k: List<&2, Word(8n)>, n: Nat, +e: Nt.Exp, h: Nt.Ins, o: Nt.Ins, m: Nt.Ins) -> Nt.Ins:
  match only:
    case True{}:
      Nt.Ins.if{Nt.Test.exact{k, n}, e, Exp.any(), h, m}
    case False{}:
      Nt.Ins.if{Nt.Test.ctor{k}, e, Exp.any(), Nt.Ins.if{Nt.Test.count{k, n}, e, Exp.any(), h, o}, m}

def Exp.local(e: Nt.Exp, i: Nat, +env: List<&2, Nt.Exp>, +n: Nat, go: Nt.Exp -> List<&2, Nt.Exp> -> Nat -> Gen) -> Gen:
  match e:
    case Nt.Exp.load{x, j}:
      Gen.with(go(Nt.Exp.loc{n}, Env.set(env, i, Nt.Exp.loc{n}), 1n+n), 0n, c => Nt.Ins.let{Nt.Exp.load{x, j}, c})
    case e0:
      go(e0, env, n)

# go on with the word of a in a local. n: the next local
def Atom.local(a: Fl.Atom, +env: List<&2, Nt.Exp>, +n: Nat, go: Nt.Exp -> List<&2, Nt.Exp> -> Nat -> Gen) -> Gen:
  match a:
    case Fl.Atom.loc{+i}:
      Exp.local(Env.at(env, i), i, env, n, go)
    case Fl.Atom.imm{v}:
      go(Nt.Exp.imm{Wd.of(v)}, env, n)

# go on with the word e in a local
def Exp.bound(e: Nt.Exp, +n: Nat, go: Nt.Exp -> Nat -> Gen) -> Gen:
  match e:
    case Nt.Exp.loc{i}:
      go(Nt.Exp.loc{i}, n)
    case Nt.Exp.imm{w}:
      go(Nt.Exp.imm{w}, n)
    case e0:
      Gen.with(go(Nt.Exp.loc{n}, 1n+n), 0n, c => Nt.Ins.let{e0, c})

# go on with the list of the value a and the list b
def Con.gen(b: Nt.Exp, +a: Nt.Exp, +n: Nat, go: Nt.Exp -> Nat -> Gen) -> Gen:
  match b:
    case Nt.Exp.imm{Nt.Wd.nil{}}:
      Exp.bound(a, n, go)
    case +b0:
      Gen.with(go(Nt.Exp.loc{1n+n}, 2n+n), 2n,
        c => Nt.Ins.cell{Nt.Cell.con{}, [a, b0], Nt.Ins.let{Nt.Exp.if{Nt.Test.nil{}, b0, Exp.any(), a, Nt.Exp.loc{n}}, c}})

# the head and the tail of the list e
def Con.head(+e: Nt.Exp) -> Nt.Exp:
  Nt.Exp.if{Nt.Test.con{}, e, Exp.any(), Nt.Exp.load{e, 0n}, e}

def Con.tail(+e: Nt.Exp) -> Nt.Exp:
  Nt.Exp.if{Nt.Test.con{}, e, Exp.any(), Nt.Exp.load{e, 1n}, Nt.Exp.imm{Nt.Wd.nil{}}}

# the instructions of c, with the environment env, the frame k and n locals
def Code.gen(c: Fl.Code, +env: List<&2, Nt.Exp>, +k: Nt.Exp, +n: Nat) -> Gen:
  match c:
    case Fl.Code.op{Fl.Op.con{a, b}, +c2}:
      Con.gen(Atom.exp(env, b), Atom.exp(env, a), n, e => n2 => Code.gen(c2, Env.snoc(env, e), k, n2))
    case Fl.Code.op{+o, c2}:
      Gen.with(Code.gen(c2, Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Op.room(o), d => Op.ins(o, env, n, d))
    case Fl.Code.push{f, +as, c2}:
      +m = Nat.add(2n, List.length(&2, Fl.Atom, as))
      Gen.with(Code.gen(c2, env, Nt.Exp.loc{n}, 1n+n), m,
        d => Nt.Ins.cell{Nt.Cell.frame{}, Con{Nt.Exp.imm{Nt.Wd.hdr{m, f}}, Con{k, Atom.exps(env, as)}}, d})
    case Fl.Code.open{a, +c2}:
      Exp.bound(Atom.exp(env, a), n, +e => +m => Gen.with(Code.gen(c2, Env.append(env, Exp.locs(2n, m, Nil{})), k, 2n+m), 0n,
        d => Nt.Ins.let{Con.head(e), Nt.Ins.let{Con.tail(e), d}}))
    case Fl.Code.more{a, h, m}:
      Gen.or(Code.gen(h, env, k, n), Code.gen(m, env, k, n), ch => cm => Nt.Ins.if{Nt.Test.nil{}, Atom.exp(env, a), Exp.any(), cm, ch})
    case Fl.Code.split{d, a, c2}:
      Gen.with(Code.gen(c2, Env.append(env, Exp.loads(2n, n, 0n)), k, 1n+n), Split.room(),
        c3 => Ins.pair(Atom.exp(env, a), Nt.Ins.if{Test.first(d), Nt.Exp.loc{n}, Exp.any(), c3, Ins.stuck()}))
    case Fl.Code.unpair{a, c2}:
      Gen.with(Code.gen(c2, Env.append(env, Con{Nt.Exp.loc{1n+n}, Exp.loads(2n, n, 0n)}), k, 2n+n), Split.room(),
        c3 => Ins.pair(Atom.exp(env, a), Nt.Ins.let{Exp.flag(Nt.Exp.loc{n}), c3}))
    case Fl.Code.data{a, c2}:
      Gen.with(Code.gen(c2, env, k, n), 0n, d => Nt.Ins.if{Nt.Test.data{}, Atom.exp(env, a), Exp.any(), d, Ins.stuck()})
    case Fl.Code.rfl{a, c2}:
      Gen.with(Code.gen(c2, env, k, n), 0n, d => Nt.Ins.if{Nt.Test.rfl{}, Atom.exp(env, a), Exp.any(), d, Ins.stuck()})
    case Fl.Code.mat{a, +j, h, m}:
      +e = Atom.exp(env, a)
      Gen.or(Code.gen(h, env, k, n), Code.gen(m, env, k, n),
        ch => cm => Nt.Ins.if{Nt.Test.lab{j}, e, Exp.any(), ch, Nt.Ins.if{Nt.Test.is_lab{}, e, Exp.any(), cm, Ins.stuck()}})
    case Fl.Code.norm{a, c2}:
      Gen.with(Code.gen(c2, Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Norm.room(), d => Ins.norm(Atom.exp(env, a), d))
    case Fl.Code.arm{a, +j, +r, h, +o, +m}:
      +e = Atom.exp(env, a)
      Gen.or3(Arm.gen(Fields.of(Nt.Special.of(j)), r, j, e, n, env, env2 => n2 => Code.gen(h, env2, k, n2)), Code.gen(o, env, k, n), Code.gen(m, env, k, n),
        ch => co => cm => Arm.ins(Code.is_stuck(o) && Code.is_stuck(m), j, r, e, ch, co, cm))
    case Fl.Code.num{+t, a, h, m}:
      Atom.local(a, env, n, +e => +env2 => +n2 => Gen.or(Code.gen(h, env2, k, n2), Code.gen(m, env2, k, n2),
        ch => cm => Nt.Ins.if{Nt.Test.num{t}, e, Exp.any(), ch, cm}))
    case Fl.Code.test{r, a, b, h, m}:
      Gen.or(Code.gen(h, env, k, n), Code.gen(m, env, k, n),
        ch => cm => Nt.Ins.if{Nt.Test.rel{r}, Atom.exp(env, a), Atom.exp(env, b), ch, cm})
    case Fl.Code.ret{a}:
      Gen{Ins.give(Atom.exp(env, a), k), 0n}
    case Fl.Code.eval{a}:
      Gen{Ins.eval(Atom.exp(env, a), k), 0n}
    case Fl.Code.app{d, f, x}:
      Gen{Ins.app(d, Atom.exp(env, f), Atom.exp(env, x), k), 0n}
    case Fl.Code.apply{t, f, p}:
      Gen{Nt.Ins.jump{Nt.Fn.rt{Rt.apply(t)}, [Atom.exp(env, f), Atom.exp(env, p), k]}, 0n}
    case Fl.Code.jump{f, as}:
      Gen{Nt.Ins.jump{f, Env.snoc(Atom.exps(env, as), k)}, 0n}
    case Fl.Code.min{a, b}:
      Gen{Nt.Ins.call{Rt.min(), [Atom.exp(env, a), Atom.exp(env, b)],
        Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{n}, Exp.any(), Ins.stuck(), Ins.give(Nt.Exp.loc{n}, k)}}, 0n}
    case _:
      Gen{Ins.stuck(), 0n}

# Functions
# ---------

# the function f of n words and of the code c, which takes m words for cells
def Fun.of(m: Nat, +f: Nt.Fn, +n: Nat, c: Nt.Ins) -> Nt.Fun:
  match m:
    case 0n:
      Nt.Fun{f, n, c}
    case 1n+(+p):
      Nt.Fun{f, n, Nt.Ins.if{Nt.Test.lt{}, Nt.Exp.reg{Nt.Reg.lim()}, Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.reg{Nt.Reg.hp()}, Nt.Exp.imm{Nt.Wd.num{1n+p}}},
        Nt.Ins.jump{Nt.Fn.rt{Rt.collect(n)}, Exp.locs(n, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+p}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}])}, c}}

def Gen.fun(g: Gen, f: Nt.Fn, n: Nat) -> Nt.Fun:
  match g:
    case Gen{c, m}:
      Fun.of(m, f, n, c)

# the environment of a block, from its extra value: what it captured is at the
# local l, from the word i on
def Held.env(n: Nat, x: Nt.Exp, l: Nat, i: Nat) -> List<&2, Nt.Exp>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{x, Exp.loads(p, l, i)}

# how many words the code of a function takes, whose argument is dead (d) or not
def Fun.words(d: Bool) -> Nat:
  match d:
    case False{}:
      3n
    case True{}:
      4n

# the function of a block
def Block.fun(b: Fl.Block) -> Nt.Fun:
  match b:
    case Fl.Block{f, Fl.Way.run{}, +n, c}:
      Gen.fun(Code.gen(c, Exp.locs(n, 0n, Nil{}), Nt.Exp.loc{n}, 1n+n), f, 1n+n)
    case Fl.Block{f, Fl.Way.fun{d}, n, c}:
      +m = Fun.words(d)
      Gen.fun(Code.gen(c, Held.env(n, Nt.Exp.loc{1n}, 0n, 1n), Nt.Exp.loc{2n}, m), f, m)
    case Fl.Block{f, Fl.Way.exp{}, n, c}:
      Gen.fun(Code.gen(c, Exp.loads(n, 0n, 1n), Nt.Exp.loc{1n}, 2n), f, 2n)
    case Fl.Block{f, Fl.Way.frame{}, n, c}:
      Gen.fun(Code.gen(c, Held.env(n, Nt.Exp.loc{0n}, 1n, 2n), Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 2n), f, 2n)

def Blocks.funs(bs: List<&2, Fl.Block>) -> List<&2, Nt.Fun>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{b, rest}:
      Con{Block.fun(b), Blocks.funs(rest)}
