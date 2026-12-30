import Base
import ../shared.bend as Cfg
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Program/impl.bend as Pg
import ../Code/impl.bend as Cd
import ../Native/impl.bend as Nt
import ../Flow/impl.bend as Fl
import ../Recode/impl.bend as Rc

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

# the output of v, then the end with a status (Rt.Fun.output)
def Rt.output() -> Nat:
  27n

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
def Rt.collect.if(few: Bool, +n: Nat) -> Nat:
  match few:
    case True{}:
      Nat.add(42n, n)
    case False{}:
      Nat.add(86n, n)

def Rt.collect(+n: Nat) -> Nat:
  Rt.collect.if(Nat.is_lt(n, 25n), n)

# the head and the tail of a list; the list of a value and a list
def Rt.head() -> Nat:
  69n

def Rt.tail() -> Nat:
  70n

def Rt.cons() -> Nat:
  71n

# the value of a flat array of one element
def Rt.leaf() -> Nat:
  72n

# the element i of a flat array; the flat array with the scalar v there; 2^k elements that are
# the scalar v. The last two are none when there is no memory for them, or when a tree is better
def Rt.array.get() -> Nat:
  73n

def Rt.array.set() -> Nat:
  75n

def Rt.array.new() -> Nat:
  80n

# how many elements the array a has: n for each at a; n is 1 at first. The element i of the array a
# of n elements; a with v there. They are none when the tree is not so
def Rt.tree.size() -> Nat:
  104n

def Rt.tree.at() -> Nat:
  105n

def Rt.tree.put() -> Nat:
  106n

# a, x: the element x of the array a, wrapped to its size; a, x, v: a with v there
def Rt.near.at() -> Nat:
  109n

def Rt.near.put() -> Nat:
  110n

# the array of two halves. The caller has room for a cell
def Rt.node() -> Nat:
  81n

# the most fields of a row: an element of a flat array that is a constructor of scalars. What
# gives such an element makes a cell for it, which the caller has room for
def Row.most() -> Nat:
  Fl.Row.room()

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

# the words of n levels, the last one first: a block can have many of them, and
# its code uses the last ones most
type Env is Data:
  Env{n: Nat, es: List<&2, Nt.Exp>}

def Exp.or(e: Maybe<&2, Nt.Exp>) -> Nt.Exp:
  match e:
    case Some{e0}:
      e0
    case None{}:
      Exp.any()

# the word at the level i
def Env.at(env: Env, i: Nat) -> Nt.Exp:
  match env:
    case Env{n, es}:
      Exp.or(List.get(&2, Nt.Exp, es, Nat.sub(n, 1n+i)))

def Env.snoc(env: Env, e: Nt.Exp) -> Env:
  match env:
    case Env{n, es}:
      Env{1n+n, Con{e, es}}

# env, then the words es
def Env.with(es: List<&2, Nt.Exp>, env: Env) -> Env:
  match es:
    case Nil{}:
      env
    case Con{e, rest}:
      Env.with(rest, Env.snoc(env, e))

def Env.of(es: List<&2, Nt.Exp>) -> Env:
  Env.with(es, Env{0n, Nil{}})

# env with the word e at the level i
def Env.set(env: Env, i: Nat, e: Nt.Exp) -> Env:
  match env:
    case Env{+n, es}:
      Env{n, List.set(&2, Nt.Exp, es, Nat.sub(n, 1n+i), e)}

def Atom.exp(env: Env, a: Fl.Atom) -> Nt.Exp:
  match a:
    case Fl.Atom.loc{i}:
      Env.at(env, i)
    case Fl.Atom.imm{v}:
      Nt.Exp.imm{Wd.of(v)}

def Atom.exps(+env: Env, as: List<&2, Fl.Atom>) -> List<&2, Nt.Exp>:
  match as:
    case Nil{}:
      Nil{}
    case Con{a, rest}:
      Con{Atom.exp(env, a), Atom.exps(env, rest)}

# the words of the atoms as, then es
def Atom.exps.then(env: Env, as: List<&2, Fl.Atom>, es: List<&2, Nt.Exp>) -> List<&2, Nt.Exp>:
  List.append(&2, Nt.Exp, Atom.exps(env, as), es)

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
      [f, x, k, Nt.Exp.imm{Nt.Wd.nil{}}]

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

# Arrays
# ------
#
# An array is a tree of ANode and ALeaf, or a flat array: one word that stands for such a tree
# of scalars. A code that asks which constructor a flat array is, or for its fields, gets
# what it would get from the tree.

# the two constructors that a flat array (Native: Wd.arr) can stand for
type Tree is Data:
  # ALeaf with one field; ANode with two; another constructor
  Tree.leaf{}
  Tree.node{}
  Tree.none{}

def Tree.if(b: Bool, t: Tree) -> Tree:
  match b:
    case True{}:
      t
    case False{}:
      Tree.none{}

def Name.leaf() -> List<&2, Word(8n)>:
  Fl.Name.leaf()

def Name.node() -> List<&2, Word(8n)>:
  Fl.Name.node()

def Tree.of(k: List<&2, Word(8n)>, r: Nat) -> Tree:
  match r:
    case 1n:
      Tree.if(Sd.Name.is_eq(k, Name.leaf()), Tree.leaf{})
    case 2n:
      Tree.if(Sd.Name.is_eq(k, Name.node()), Tree.node{})
    case _:
      Tree.none{}

def Tree.or(t: Tree, u: Tree) -> Tree:
  match t:
    case Tree.none{}:
      u
    case t0:
      t0

# the same for a constructor k of any number of fields
def Tree.named(+k: List<&2, Word(8n)>) -> Tree:
  Tree.or(Tree.if(Sd.Name.is_eq(k, Name.leaf()), Tree.leaf{}), Tree.if(Sd.Name.is_eq(k, Name.node()), Tree.node{}))

def Exp.one(o: Nt.Op, e: Nt.Exp) -> Nt.Exp:
  Nt.Exp.op{o, e, Exp.any()}

# a when e is a flat array, else b
def Exp.arr(e: Nt.Exp, a: Nt.Exp, b: Nt.Exp) -> Nt.Exp:
  Nt.Exp.if{Nt.Test.arr{}, e, Exp.any(), a, b}

def Exp.u32(x: U32) -> Nt.Exp:
  Nt.Exp.imm{Wd.of(Fl.Val.u32{x})}

# a constructor of the name and of the number of fields that e has
def Exp.tree(+e: Nt.Exp) -> Nt.Exp:
  Exp.arr(e, Nt.Exp.if{Nt.Test.rel{Nt.Rel.eq{}}, Exp.one(Nt.Op.count{}, e), Exp.u32(1),
    Nt.Exp.imm{Nt.Wd.ptr{Nt.Cell.ctor{Name.leaf(), 1n}, True{}, 0n, False{}}}, Nt.Exp.imm{Nt.Wd.ptr{Nt.Cell.ctor{Name.node(), 2n}, True{}, 0n, False{}}}}, e)

# what the test for a constructor k looks at in place of e, for its name (Tree.named). An array
# has the name of its constructor, whatever number of fields the test asks for
def Exp.seen(t: Tree, e: Nt.Exp) -> Nt.Exp:
  match t:
    case Tree.none{}:
      e
    case _:
      Exp.tree(e)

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

# the end with no memory, as Rt.output gives it: so a runtime may take it over
def Ins.memory() -> Nt.Ins:
  Nt.Ins.jump{Nt.Fn.rt{Rt.output()}, [Nt.Exp.imm{Nt.Wd.ctor{Pg.Program.name.nil()}}, Nt.Exp.imm{Nt.Wd.adr{0n}}, Nt.Exp.imm{Nt.Wd.num{0n}}, Nt.Exp.imm{Nt.Status.memory()}]}

# c, after the number in the local l: a Nat that no word holds is a term that no
# memory holds
def Prim.ins(grows: Bool, l: Nat, c: Nt.Ins) -> Nt.Ins:
  match grows:
    case True{}:
      Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{l}, Exp.any(), Ins.memory(), c}
    case False{}:
      c

# the constructor k of the words es
def Ctor.ins(t: Tree, +k: List<&2, Word(8n)>, es: List<&2, Nt.Exp>, c: Nt.Ins) -> Nt.Ins:
  match t:
    case Tree.node{}:
      Nt.Ins.call{Rt.node(), es, c}
    case _:
      Ctor.special(Nt.Special.of(k), k, es, c)

# Op.whole of the word x, in the locals l (the pair of its components of the quantity Q1, when x is
# a pair of the quantity Q2) and 1 + l (the value)
def Whole.ins(+x: Nt.Exp, +l: Nat, c: Nt.Ins) -> Nt.Ins:
  Nt.Ins.cell{Nt.Cell.pair{Bk.Quan.Q1{}}, Con{Nt.Exp.if{Nt.Test.pair{Bk.Quan.Q2{}}, x, Exp.any(), Nt.Exp.load{x, 0n}, x}, Con{Nt.Exp.if{Nt.Test.pair{Bk.Quan.Q2{}}, x, Exp.any(), Nt.Exp.load{x, 1n}, x}, Nil{}}},
    Nt.Ins.let{Nt.Exp.if{Nt.Test.pair{Bk.Quan.Q2{}}, x, Exp.any(), Nt.Exp.loc{l}, x}, c}}

# l: the local that o binds
def Op.ins(o: Fl.Op, +env: Env, +l: Nat, c: Nt.Ins) -> Nt.Ins:
  match o:
    case Fl.Op.tup{q, a, b}:
      Nt.Ins.cell{Nt.Cell.pair{q}, [Atom.exp(env, a), Atom.exp(env, b)], c}
    case Fl.Op.con{a, b}:
      Nt.Ins.call{Rt.cons(), [Atom.exp(env, a), Atom.exp(env, b)], c}
    case Fl.Op.ctor{+k, as}:
      +es = Atom.exps(env, as)
      Ctor.ins(Tree.of(k, List.length(&2, Nt.Exp, es)), k, es, c)
    case Fl.Op.fun{+f, as}:
      Hold.cell(Atom.exps(env, as), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, c)
    case Fl.Op.exp{+f, as}:
      Hold.cell(Atom.exps(env, as), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, c)
    case Fl.Op.prim{+p, a, b}:
      Nt.Ins.let{Nt.Exp.op{Nt.Op.prim{p}, Atom.exp(env, a), Atom.exp(env, b)}, Prim.ins(Prim.grows(p), l, c)}
    case Fl.Op.pick{r, a, b, x, y}:
      Nt.Ins.let{Nt.Exp.if{Nt.Test.rel{r}, Atom.exp(env, a), Atom.exp(env, b), Atom.exp(env, x), Atom.exp(env, y)}, c}
    case Fl.Op.whole{x}:
      Whole.ins(Atom.exp(env, x), l, c)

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

# go on with the word of e in a local. n: the next local
def Exp.bind(e: Nt.Exp, +n: Nat, go: Nat -> Nat -> Gen) -> Gen:
  match e:
    case Nt.Exp.loc{l}:
      go(l, n)
    case e0:
      Gen.with(go(n, 1n+n), 0n, c => Nt.Ins.let{e0, c})

# the first or the second half of the array at the local l
def Exp.half(+l: Nat, first: Bool) -> Nt.Exp:
  match first:
    case True{}:
      Exp.arr(Nt.Exp.loc{l}, Exp.one(Nt.Op.left{}, Nt.Exp.loc{l}), Nt.Exp.load{Nt.Exp.loc{l}, 0n})
    case False{}:
      Exp.arr(Nt.Exp.loc{l}, Exp.one(Nt.Op.right{}, Nt.Exp.loc{l}), Nt.Exp.load{Nt.Exp.loc{l}, 1n})

# the case of the constructor k with the fields r of the word e: go gives the
# code of the case from its environment and its next local
def Arm.gen(s: Fields, t: Tree, +r: Nat, +k: List<&2, Word(8n)>, +e: Nt.Exp, +n: Nat, env: Env, go: Env -> Nat -> Gen) -> Gen:
  match s t e:
    case _ Tree.node{} e0:
      Exp.bind(e0, n, +l => +n2 => Gen.with(go(Env.with([Nt.Exp.loc{n2}, Nt.Exp.loc{1n+n2}], env), 2n+n2), 0n,
        c => Nt.Ins.let{Exp.half(l, True{}), Nt.Ins.let{Exp.half(l, False{}), c}}))
    case _ Tree.leaf{} e0:
      Exp.bind(e0, n, +l => +n2 => Gen.with(go(Env.snoc(env, Nt.Exp.loc{n2}), 1n+n2), Row.most(),
        c => Nt.Ins.fix{Nt.Test.ptr{}, Nt.Exp.loc{l}, Exp.any(), Nt.Exp.load{Nt.Exp.loc{l}, 0n}, Rt.leaf(), [Nt.Exp.loc{l}], c}))
    case Fields.load{} Tree.none{} Nt.Exp.loc{l}:
      go(Env.with(Exp.loads(r, l, 0n), env), n)
    case _ _ e0:
      Gen.with(go(Env.with(Exp.locs(r, n, Nil{}), env), Nat.add(r, n)), 0n, c => Ins.fields(r, k, e0, 0n, c))

def Atom.is_same(a: Fl.Atom, b: Fl.Atom) -> Bool:
  match a b:
    case Fl.Atom.loc{i} Fl.Atom.loc{j}:
      Nat.is_eq(i, j)
    case _ _:
      False{}

# whether the case of i gives nothing for the constructor j, whose number of fields is not r;
# same: this case is for r fields, so j can only get into o
def Arm.is_apart(same: Bool, o: Fl.Code, i: List<&2, Word(8n)>, j: List<&2, Word(8n)>) -> Bool:
  match same:
    case True{}:
      Code.is_stuck(o)
    case False{}:
      Bool.not(Sd.Name.is_eq(i, j))

# whether c has no result when a is a constructor of the name j whose number of fields is not r;
# n: how many cases it looks at
def Code.is_without(n: Nat, c: Fl.Code, +a: Fl.Atom, +j: List<&2, Word(8n)>, +r: Nat) -> Bool:
  match n c:
    case _ Fl.Code.stuck{}:
      True{}
    case 1n+p Fl.Code.arm{b, i, q, _, o, m}:
      Atom.is_same(a, b) && (Arm.is_apart(Nat.is_eq(q, r), o, i, j) && Code.is_without(p, m, a, j, r))
    case _ _:
      False{}

# how many cases Arm.is_exact looks at: 8 give most of the gain, and a match with many cases stays
# cheap to compile. None for a constructor that can be a number, whose exact test is long
def Arm.reach(s: Fields) -> Nat:
  match s:
    case Fields.load{}:
      8n
    case Fields.let{}:
      0n

# whether the constructor j with another number of fields than r has no result: then one test
# is enough for the name and the number
def Arm.is_exact(s: Fields, o: Fl.Code, m: Fl.Code, +a: Fl.Atom, +j: List<&2, Word(8n)>, +r: Nat) -> Bool:
  Code.is_stuck(o) && Code.is_without(Arm.reach(s), m, a, j, r)

# h when e is the constructor k with n fields; o when it is k with others; else
# m. only: k with others has no result in o, nor in m
def Arm.ins(only: Bool, +k: List<&2, Word(8n)>, n: Nat, +e: Nt.Exp, h: Nt.Ins, o: Nt.Ins, m: Nt.Ins) -> Nt.Ins:
  match only:
    case True{}:
      Nt.Ins.if{Nt.Test.exact{k, n}, e, Exp.any(), h, m}
    case False{}:
      Nt.Ins.if{Nt.Test.ctor{k}, e, Exp.any(), Nt.Ins.if{Nt.Test.count{k, n}, e, Exp.any(), h, o}, m}

def Exp.local(e: Nt.Exp, i: Nat, +env: Env, +n: Nat, go: Nt.Exp -> Env -> Nat -> Gen) -> Gen:
  match e:
    case Nt.Exp.load{x, j}:
      Gen.with(go(Nt.Exp.loc{n}, Env.set(env, i, Nt.Exp.loc{n}), 1n+n), 0n, c => Nt.Ins.let{Nt.Exp.load{x, j}, c})
    case e0:
      go(e0, env, n)

# go on with the word of a in a local. n: the next local
def Atom.local(a: Fl.Atom, +env: Env, +n: Nat, go: Nt.Exp -> Env -> Nat -> Gen) -> Gen:
  match a:
    case Fl.Atom.loc{+i}:
      Exp.local(Env.at(env, i), i, env, n, go)
    case Fl.Atom.imm{v}:
      go(Nt.Exp.imm{Wd.of(v)}, env, n)

# c, with how many elements the array e has in a local; or nil
def Size.ins(+e: Nt.Exp, c: Nt.Ins) -> Nt.Ins:
  Nt.Ins.fix{Nt.Test.arr{}, e, Exp.any(), Nt.Exp.op{Nt.Op.count{}, e, Exp.any()}, Rt.tree.size(), [e, Nt.Exp.imm{Wd.of(Fl.Val.u32{1})}], c}

# Code.at and Code.put: x is the size of the array, or no value
def Look.call(x: Fl.Atom, +env: Env, a: Fl.Atom, i: Fl.Atom, c: Nt.Ins) -> Nt.Ins:
  match x:
    case Fl.Atom.imm{Fl.Val.nil{}}:
      Nt.Ins.call{Rt.near.at(), [Atom.exp(env, a), Atom.exp(env, i)], c}
    case x0:
      Nt.Ins.call{Rt.tree.at(), [Atom.exp(env, a), Atom.exp(env, x0), Atom.exp(env, i)], c}

def Write.call(x: Fl.Atom, +env: Env, a: Fl.Atom, i: Fl.Atom, v: Fl.Atom, c: Nt.Ins) -> Nt.Ins:
  match x:
    case Fl.Atom.imm{Fl.Val.nil{}}:
      Nt.Ins.call{Rt.near.put(), [Atom.exp(env, a), Atom.exp(env, i), Atom.exp(env, v)], c}
    case x0:
      Nt.Ins.call{Rt.tree.put(), [Atom.exp(env, a), Atom.exp(env, x0), Atom.exp(env, v), Atom.exp(env, i)], c}

# the instructions of c, with the environment env, the frame k and n locals
def Code.gen(c: Fl.Code, +env: Env, +k: Nt.Exp, +n: Nat) -> Gen:
  match c:
    case Fl.Code.op{Fl.Op.whole{x}, c2}:
      Gen.with(Code.gen(c2, Env.snoc(env, Nt.Exp.loc{1n+n}), k, 2n+n), 2n, d => Whole.ins(Atom.exp(env, x), n, d))
    case Fl.Code.op{+o, c2}:
      Gen.with(Code.gen(c2, Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Fl.Op.room(o), d => Op.ins(o, env, n, d))
    case Fl.Code.push{f, +as, c2}:
      +m = Nat.add(2n, List.length(&2, Fl.Atom, as))
      Gen.with(Code.gen(c2, env, Nt.Exp.loc{n}, 1n+n), m,
        d => Nt.Ins.cell{Nt.Cell.frame{}, Con{Nt.Exp.imm{Nt.Wd.hdr{m, f}}, Con{k, Atom.exps(env, as)}}, d})
    case Fl.Code.open{a, c2}:
      +e = Atom.exp(env, a)
      Gen.with(Code.gen(c2, Env.with(Exp.locs(2n, n, Nil{}), env), k, 2n+n), 0n, d => Nt.Ins.call{Rt.head(), [e], Nt.Ins.call{Rt.tail(), [e], d}})
    case Fl.Code.more{a, h, m}:
      Gen.or(Code.gen(h, env, k, n), Code.gen(m, env, k, n), ch => cm => Nt.Ins.if{Nt.Test.nil{}, Atom.exp(env, a), Exp.any(), cm, ch})
    case Fl.Code.split{d, a, c2}:
      Gen.with(Code.gen(c2, Env.with(Exp.loads(2n, n, 0n), env), k, 1n+n), Fl.Split.room(),
        c3 => Ins.pair(Atom.exp(env, a), Nt.Ins.if{Test.first(d), Nt.Exp.loc{n}, Exp.any(), c3, Ins.stuck()}))
    case Fl.Code.unpair{a, c2}:
      Gen.with(Code.gen(c2, Env.with(Con{Nt.Exp.loc{1n+n}, Exp.loads(2n, n, 0n)}, env), k, 2n+n), Fl.Split.room(),
        c3 => Ins.pair(Atom.exp(env, a), Nt.Ins.let{Exp.flag(Nt.Exp.loc{n}), c3}))
    case Fl.Code.pair{d, a, c2}:
      Gen.with(Code.gen(c2, Env.with(Exp.loads(2n, n, 0n), env), k, 1n+n), 0n,
        c3 => Nt.Ins.let{Atom.exp(env, a), Nt.Ins.if{Test.first(d), Nt.Exp.loc{n}, Exp.any(), c3, Ins.stuck()}})
    case Fl.Code.data{a, c2}:
      Gen.with(Code.gen(c2, env, k, n), 0n, d => Nt.Ins.if{Nt.Test.data{}, Atom.exp(env, a), Exp.any(), d, Ins.stuck()})
    case Fl.Code.rfl{a, c2}:
      Gen.with(Code.gen(c2, env, k, n), 0n, d => Nt.Ins.if{Nt.Test.rfl{}, Atom.exp(env, a), Exp.any(), d, Ins.stuck()})
    case Fl.Code.mat{a, +j, h, m}:
      +e = Atom.exp(env, a)
      Gen.or(Code.gen(h, env, k, n), Code.gen(m, env, k, n),
        ch => cm => Nt.Ins.if{Nt.Test.lab{j}, e, Exp.any(), ch, Nt.Ins.if{Nt.Test.is_lab{}, e, Exp.any(), cm, Ins.stuck()}})
    case Fl.Code.norm{a, c2}:
      Gen.with(Code.gen(c2, Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Fl.Norm.room(), d => Ins.norm(Atom.exp(env, a), d))
    case Fl.Code.arm{+a, +j, +r, h, +o, +m}:
      +e = Atom.exp(env, a)
      +s = Fields.of(Nt.Special.of(j))
      +t = Tree.of(j, r)
      Gen.or3(Arm.gen(s, t, r, j, e, n, env, env2 => n2 => Code.gen(h, env2, k, n2)), Code.gen(o, env, k, n), Code.gen(m, env, k, n),
        ch => co => cm => Arm.ins(Arm.is_exact(s, o, m, a, j, r), j, r, Exp.seen(Tree.named(j), e), ch, co, cm))
    case Fl.Code.num{+t, a, h, m}:
      Atom.local(a, env, n, +e => +env2 => +n2 => Gen.or(Code.gen(h, env2, k, n2), Code.gen(m, env2, k, n2),
        ch => cm => Nt.Ins.if{Nt.Test.num{t}, e, Exp.any(), ch, cm}))
    case Fl.Code.test{r, a, b, h, m}:
      Gen.or(Code.gen(h, env, k, n), Code.gen(m, env, k, n),
        ch => cm => Nt.Ins.if{Nt.Test.rel{r}, Atom.exp(env, a), Atom.exp(env, b), ch, cm})
    case Fl.Code.len{a, h, m}:
      Gen.or(Code.gen(h, Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Code.gen(m, env, k, 1n+n),
        ch => cm => Size.ins(Atom.exp(env, a), Nt.Ins.if{Nt.Test.nil{}, Nt.Exp.loc{n}, Exp.any(), cm, ch}))
    case Fl.Code.at{a, x, i, h, m}:
      Gen.with(Gen.or(Code.gen(h, Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Code.gen(m, env, k, 1n+n),
        ch => cm => Look.call(x, env, a, i, Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{n}, Exp.any(), cm, ch})), Row.most(), d => d)
    case Fl.Code.put{a, x, i, v, h, m}:
      Gen.with(Gen.or(Code.gen(h, Env.snoc(env, Nt.Exp.loc{n}), k, 1n+n), Code.gen(m, env, k, 1n+n),
        ch => cm => Write.call(x, env, a, i, v, Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{n}, Exp.any(), cm, ch})), Fl.Put.room(), d => d)
    case Fl.Code.ret{a}:
      Gen{Ins.give(Atom.exp(env, a), k), 0n}
    case Fl.Code.eval{a}:
      Gen{Ins.eval(Atom.exp(env, a), k), 0n}
    case Fl.Code.app{d, f, x}:
      Gen{Ins.app(d, Atom.exp(env, f), Atom.exp(env, x), k), 0n}
    case Fl.Code.apply{t, f, p}:
      Gen{Nt.Ins.jump{Nt.Fn.rt{Rt.apply(t)}, [Atom.exp(env, f), Atom.exp(env, p), k]}, 0n}
    case Fl.Code.jump{f, as}:
      Gen{Nt.Ins.jump{f, Atom.exps.then(env, as, [k])}, 0n}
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
      Gen.fun(Code.gen(c, Env.of(Exp.locs(n, 0n, Nil{})), Nt.Exp.loc{n}, 1n+n), f, 1n+n)
    case Fl.Block{f, Fl.Way.fun{d}, n, c}:
      +m = Fun.words(d)
      Gen.fun(Code.gen(c, Env.of(Held.env(n, Nt.Exp.loc{1n}, 0n, 1n)), Nt.Exp.loc{2n}, m), f, m)
    case Fl.Block{f, Fl.Way.exp{}, n, c}:
      Gen.fun(Code.gen(c, Env.of(Exp.loads(n, 0n, 1n)), Nt.Exp.loc{1n}, 2n), f, 2n)
    case Fl.Block{f, Fl.Way.frame{}, n, c}:
      Gen.fun(Code.gen(c, Env.of(Held.env(n, Nt.Exp.loc{0n}, 1n, 2n)), Nt.Exp.load{Nt.Exp.loc{1n}, 1n}, 2n), f, 2n)

def Blocks.each(bs: List<&2, Fl.Block>) -> List<&2, Nt.Fun>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{b, rest}:
      Con{Block.fun(b), Blocks.each(rest)}

# Functions on arrays
# -------------------
#
# Array.size, Array.get.go, Array.swap.go and Array.new of Base go down a tree. For a flat
# array one step gives what all of theirs do. The code of a home says that it is one of them:
# its blocks are the ones below. Then the block that goes down first asks for a flat array, and
# goes on as before when it is none.

def Atom.same(a: Fl.Atom, b: Fl.Atom) -> Bool:
  match a b:
    case Fl.Atom.loc{i} Fl.Atom.loc{j}:
      Nat.is_eq(i, j)
    case Fl.Atom.imm{Fl.Val.ctor{j, Fl.Val.nil{}}} Fl.Atom.imm{Fl.Val.ctor{k, Fl.Val.nil{}}}:
      Sd.Name.is_eq(j, k)
    case Fl.Atom.imm{Fl.Val.nat{m}} Fl.Atom.imm{Fl.Val.nat{n}}:
      Nat.is_eq(m, n)
    case Fl.Atom.imm{Fl.Val.u32{x}} Fl.Atom.imm{Fl.Val.u32{y}}:
      U32.is_eq(x, y)
    case _ _:
      False{}

def Atoms.same(as: List<&2, Fl.Atom>, bs: List<&2, Fl.Atom>) -> Bool:
  match as bs:
    case Nil{} Nil{}:
      True{}
    case Con{a, r} Con{b, s}:
      Atom.same(a, b) && Atoms.same(r, s)
    case _ _:
      False{}

def Prim.same(p: Nt.Prim, q: Nt.Prim) -> Bool:
  match p q:
    case Nt.Prim.u32_shr{} Nt.Prim.u32_shr{}:
      True{}
    case Nt.Prim.u32_shl{} Nt.Prim.u32_shl{}:
      True{}
    case Nt.Prim.u32_sub{} Nt.Prim.u32_sub{}:
      True{}
    case Nt.Prim.nat_pred{} Nt.Prim.nat_pred{}:
      True{}
    case _ _:
      False{}

def Op.same(o: Fl.Op, p: Fl.Op) -> Bool:
  match o p:
    case Fl.Op.ctor{j, as} Fl.Op.ctor{k, bs}:
      Sd.Name.is_eq(j, k) && Atoms.same(as, bs)
    case Fl.Op.prim{p1, a, b} Fl.Op.prim{q1, c, d}:
      Prim.same(p1, q1) && (Atom.same(a, c) && Atom.same(b, d))
    case Fl.Op.pick{Nt.Rel.lt{}, a, b, x, y} Fl.Op.pick{Nt.Rel.lt{}, c, d, z, w}:
      Atom.same(a, c) && (Atom.same(b, d) && (Atom.same(x, z) && Atom.same(y, w)))
    case _ _:
      False{}

# whether c and d are the same code, of the kinds that the functions below have
def Code.same(c: Fl.Code, d: Fl.Code) -> Bool:
  match c d:
    case Fl.Code.op{o, c2} Fl.Code.op{p, d2}:
      Op.same(o, p) && Code.same(c2, d2)
    case Fl.Code.push{f, as, c2} Fl.Code.push{g, bs, d2}:
      Nt.Fn.is_eq(f, g) && (Atoms.same(as, bs) && Code.same(c2, d2))
    case Fl.Code.data{a, c2} Fl.Code.data{b, d2}:
      Atom.same(a, b) && Code.same(c2, d2)
    case Fl.Code.norm{a, c2} Fl.Code.norm{b, d2}:
      Atom.same(a, b) && Code.same(c2, d2)
    case Fl.Code.arm{a, j, m, h, o, e} Fl.Code.arm{b, k, n, h2, o2, e2}:
      Atom.same(a, b) && (Sd.Name.is_eq(j, k) && (Nat.is_eq(m, n) && (Code.same(h, h2) && (Code.same(o, o2) && Code.same(e, e2)))))
    case Fl.Code.num{Nt.Num.u32{}, a, h, m} Fl.Code.num{Nt.Num.u32{}, b, h2, m2}:
      Atom.same(a, b) && (Code.same(h, h2) && Code.same(m, m2))
    case Fl.Code.test{Nt.Rel.eq{}, a, b, h, m} Fl.Code.test{Nt.Rel.eq{}, c1, d1, h2, m2}:
      Atom.same(a, c1) && (Atom.same(b, d1) && (Code.same(h, h2) && Code.same(m, m2)))
    case Fl.Code.ret{a} Fl.Code.ret{b}:
      Atom.same(a, b)
    case Fl.Code.jump{f, as} Fl.Code.jump{g, bs}:
      Nt.Fn.is_eq(f, g) && Atoms.same(as, bs)
    case Fl.Code.stuck{} Fl.Code.stuck{}:
      True{}
    case _ _:
      False{}

# whether b is the block f of n values that starts like w and whose code is c
def Block.same(b: Fl.Block, f: Nt.Fn, w: Fl.Way, n: Nat, c: Fl.Code) -> Bool:
  match b:
    case Fl.Block{g, v, m, d}:
      Nt.Fn.is_eq(f, g) && (Fl.Way.is_eq(v, w) && (Nat.is_eq(m, n) && Code.same(d, c)))

def Loc(i: Nat) -> Fl.Atom:
  Fl.Atom.loc{i}

def Code.prim(p: Nt.Prim, a: Nat, b: Fl.Atom, c: Fl.Code) -> Fl.Code:
  Fl.Code.op{Fl.Op.prim{p, Loc(a), b}, c}

def Name.tuple() -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(84), Sd.Byte.from_u32(117), Sd.Byte.from_u32(112), Sd.Byte.from_u32(108), Sd.Byte.from_u32(101)]

# the case of the constructor k with n fields, which is the only one
def Code.only(i: Nat, k: List<&2, Word(8n)>, n: Nat, h: Fl.Code, m: Fl.Code) -> Fl.Code:
  Fl.Code.arm{Loc(i), k, n, h, Fl.Code.stuck{}, m}

# the pair of the levels a and b, which is the level n
def Code.both(a: Nat, b: Fl.Atom, n: Nat) -> Fl.Code:
  Fl.Code.op{Fl.Op.ctor{Name.tuple(), [Loc(a), b]}, Fl.Code.ret{Loc(n)}}

def Atom.bool(b: Bool) -> Fl.Atom:
  Fl.Atom.imm{Fl.Val.ctor{Nt.Name.bool(b), Fl.Val.nil{}}}

# the two halves of an array, the levels a and b, in this order (lo) or in the other one
def Loc.halves(lo: Bool, +a: Nat, +b: Nat) -> List<&2, Fl.Atom>:
  match lo:
    case True{}:
      [Loc(a), Loc(b)]
    case False{}:
      [Loc(b), Loc(a)]

# the frame that waits for the first half (lo) of an array, or for the second, and a value
def Code.back(lo: Bool) -> Fl.Code:
  Fl.Code.norm{Loc(0n), Code.only(3n, Name.tuple(), 2n,
    Fl.Code.op{Fl.Op.ctor{Name.node(), Loc.halves(lo, 4n, 1n)}, Code.both(6n, Loc(5n), 7n)}, Fl.Code.stuck{})}

def Code.less(a: Nat, b: Nat, c: Fl.Code) -> Fl.Code:
  Fl.Code.op{Fl.Op.pick{Nt.Rel.lt{}, Loc(a), Loc(b), Atom.bool(True{}), Atom.bool(False{})}, c}

# Array.get.go goes down: the levels are the type, the array, its size, the index, and whether
# this is in the first half. Array.swap.go has one level more, before the last one: the
# new value. s: how many more, vs: them
def Code.down(+h: Nt.Fn, lo: Nt.Fn, hi: Nt.Fn, +s: Nat, +vs: List<&2, Fl.Atom>, leaf: Fl.Code) -> Fl.Code:
  Fl.Code.norm{Loc(1n), Code.only(Nat.add(5n, s), Name.leaf(), 1n, leaf,
    Code.only(Nat.add(5n, s), Name.node(), 2n, Fl.Code.norm{Loc(Nat.add(4n, s)),
      Code.only(Nat.add(8n, s), Nt.Name.bool(True{}), 0n,
        Code.prim(Nt.Prim.u32_shr{}, 2n, Loc(2n), Code.prim(Nt.Prim.u32_shr{}, Nat.add(9n, s), Loc(Nat.add(9n, s)),
          Code.less(3n, Nat.add(10n, s), Fl.Code.push{lo, [Loc(Nat.add(7n, s)), Loc(0n)],
            Fl.Code.jump{h, List.append(&2, Fl.Atom, [Loc(0n), Loc(Nat.add(6n, s)), Loc(Nat.add(9n, s)), Loc(3n)], List.append(&2, Fl.Atom, vs, [Loc(Nat.add(11n, s))]))}}))),
        Code.only(Nat.add(8n, s), Nt.Name.bool(False{}), 0n,
          Code.prim(Nt.Prim.u32_shr{}, 2n, Loc(2n), Code.prim(Nt.Prim.u32_sub{}, 3n, Loc(Nat.add(9n, s)), Code.prim(Nt.Prim.u32_shr{}, Nat.add(9n, s), Loc(Nat.add(9n, s)),
            Code.less(Nat.add(10n, s), Nat.add(11n, s), Fl.Code.push{hi, [Loc(Nat.add(6n, s)), Loc(0n)],
              Fl.Code.jump{h, List.append(&2, Fl.Atom, [Loc(0n), Loc(Nat.add(7n, s)), Loc(Nat.add(9n, s)), Loc(Nat.add(10n, s))], List.append(&2, Fl.Atom, vs, [Loc(Nat.add(12n, s))]))}})))),
          Fl.Code.stuck{}))}, Fl.Code.stuck{}))}

def Code.get(h: Nt.Fn, lo: Nt.Fn, hi: Nt.Fn) -> Fl.Code:
  Code.down(h, lo, hi, 0n, Nil{}, Fl.Code.data{Loc(6n), Code.both(5n, Loc(6n), 7n)})

def Code.set(h: Nt.Fn, lo: Nt.Fn, hi: Nt.Fn) -> Fl.Code:
  Code.down(h, lo, hi, 1n, [Loc(4n)], Fl.Code.op{Fl.Op.ctor{Name.leaf(), [Loc(4n)]}, Code.both(8n, Loc(7n), 9n)})

# Array.size: the type and the array
def Code.size(h: Nt.Fn, f: Nt.Fn) -> Fl.Code:
  Fl.Code.norm{Loc(1n), Code.only(2n, Name.leaf(), 1n, Code.both(2n, Fl.Atom.imm{Fl.Val.u32{1}}, 4n),
    Code.only(2n, Name.node(), 2n, Fl.Code.push{f, [Loc(4n), Loc(0n)], Fl.Code.jump{h, [Loc(0n), Loc(3n)]}}, Fl.Code.stuck{}))}

# its frame. g: what it does with a size that is no number
def Code.sized(g: Nt.Fn) -> Fl.Code:
  Fl.Code.norm{Loc(0n), Code.only(3n, Name.tuple(), 2n, Fl.Code.num{Nt.Num.u32{}, Loc(5n),
    Fl.Code.op{Fl.Op.ctor{Name.node(), [Loc(4n), Loc(1n)]}, Code.prim(Nt.Prim.u32_shl{}, 5n, Loc(5n), Code.both(6n, Loc(7n), 8n))},
    Fl.Code.jump{g, [Loc(0n), Loc(1n), Loc(2n)]}}, Fl.Code.stuck{})}

# Array.new: the type, the exponent of the size, and the value
def Code.new(h: Nt.Fn, f: Nt.Fn) -> Fl.Code:
  Fl.Code.test{Nt.Rel.eq{}, Loc(1n), Fl.Atom.imm{Fl.Val.nat{0n}},
    Fl.Code.data{Loc(2n), Fl.Code.op{Fl.Op.ctor{Name.leaf(), [Loc(2n)]}, Fl.Code.ret{Loc(3n)}}},
    Fl.Code.data{Loc(2n), Code.prim(Nt.Prim.nat_pred{}, 1n, Loc(1n), Fl.Code.push{f, [Loc(2n), Loc(3n), Loc(0n)], Fl.Code.jump{h, [Loc(0n), Loc(3n), Loc(2n)]}})}}

# a function that goes down an array, and the numbers of its frames in its home
type Walk is Data:
  # g: where the frame goes with a size that is no number
  Walk.size{u: Nat, g: Nt.Fn}
  Walk.get{u: Nat, v: Nat}
  Walk.set{u: Nat, v: Nat}
  Walk.new{u: Nat, v: Nat}
  Walk.none{}

def Block.has(b: Maybe<&2, Fl.Block>, f: Nt.Fn, w: Fl.Way, n: Nat, c: Fl.Code) -> Bool:
  match b:
    case Some{b0}:
      Block.same(b0, f, w, n, c)
    case None{}:
      False{}

def Blocks.has(bs: List<&2, Fl.Block>, u: Nat, f: Nt.Fn, w: Fl.Way, n: Nat, c: Fl.Code) -> Bool:
  Block.has(List.get(&2, Fl.Block, bs, u), f, w, n, c)

# whether the block b is such a function. h: its home, whose blocks are bs
def Walk.is(t: Walk, +h: Nt.Home, +bs: List<&2, Fl.Block>, b: Fl.Block) -> Bool:
  match t b:
    case Walk.none{} _:
      False{}
    case Walk.size{+u, g} Fl.Block{+f, w, n, c}:
      Block.same(Fl.Block{f, w, n, c}, f, Fl.Way.run{}, 2n, Code.size(f, Nt.Home.fn(h, u))) &&
        Blocks.has(bs, u, Nt.Home.fn(h, u), Fl.Way.frame{}, 3n, Code.sized(g))
    case Walk.get{+u, +v} Fl.Block{+f, w, n, c}:
      Block.same(Fl.Block{f, w, n, c}, f, Fl.Way.run{}, 5n, Code.get(f, Nt.Home.fn(h, u), Nt.Home.fn(h, v))) &&
        (Blocks.has(bs, u, Nt.Home.fn(h, u), Fl.Way.frame{}, 3n, Code.back(True{})) && Blocks.has(bs, v, Nt.Home.fn(h, v), Fl.Way.frame{}, 3n, Code.back(False{})))
    case Walk.set{+u, +v} Fl.Block{+f, w, n, c}:
      Block.same(Fl.Block{f, w, n, c}, f, Fl.Way.run{}, 6n, Code.set(f, Nt.Home.fn(h, u), Nt.Home.fn(h, v))) &&
        (Blocks.has(bs, u, Nt.Home.fn(h, u), Fl.Way.frame{}, 3n, Code.back(True{})) && Blocks.has(bs, v, Nt.Home.fn(h, v), Fl.Way.frame{}, 3n, Code.back(False{})))
    case Walk.new{+u, +v} Fl.Block{+f, w, n, c}:
      Block.same(Fl.Block{f, w, n, c}, f, Fl.Way.run{}, 3n, Code.new(f, Nt.Home.fn(h, u))) &&
        (Blocks.has(bs, u, Nt.Home.fn(h, u), Fl.Way.frame{}, 4n, Fl.Code.push{Nt.Home.fn(h, v), [Loc(0n)], Fl.Code.jump{f, [Loc(3n), Loc(2n), Loc(1n)]}}) &&
          Blocks.has(bs, v, Nt.Home.fn(h, v), Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Name.node(), [Loc(1n), Loc(0n)]}, Fl.Code.ret{Loc(2n)}}))

# the numbers of the frames that a code makes, in order
def Fn.num(f: Nt.Fn) -> Nat:
  match f:
    case Nt.Fn.def{_, _, u}:
      u
    case Nt.Fn.rt{u}:
      u

# z: how deep it reads. A code deeper than that is no walk, which is far less deep, so it gives
# more frames than a walk has
def Code.frames(z: Nat, c: Fl.Code, us: List<&2, Nat>) -> List<&2, Nat>:
  match z c:
    case 0n _:
      [0n, 0n, 0n]
    case 1n+p Fl.Code.op{_, d}:
      Code.frames(p, d, us)
    case 1n+p Fl.Code.push{f, _, d}:
      Con{Fn.num(f), Code.frames(p, d, us)}
    case 1n+p Fl.Code.data{_, d}:
      Code.frames(p, d, us)
    case 1n+p Fl.Code.norm{_, d}:
      Code.frames(p, d, us)
    case 1n+(+p) Fl.Code.arm{_, _, _, h, _, m}:
      Code.frames(p, h, Code.frames(p, m, us))
    case 1n+(+p) Fl.Code.test{_, _, _, h, m}:
      Code.frames(p, h, Code.frames(p, m, us))
    case _ _:
      us

def Walk.depth() -> Nat:
  32n

# where the frame of a size goes with one that is no number
def Code.other(c: Fl.Code) -> Nt.Fn:
  match c:
    case Fl.Code.norm{_, Fl.Code.arm{_, _, _, Fl.Code.num{_, _, _, Fl.Code.jump{g, _}}, _, _}}:
      g
    case _:
      Nt.Fn.rt{0n}

def Block.other(b: Maybe<&2, Fl.Block>) -> Nt.Fn:
  match b:
    case Some{Fl.Block{_, _, _, c}}:
      Code.other(c)
    case None{}:
      Nt.Fn.rt{0n}

# what the block b can be, from its number of arguments and its frames
def Walk.guess(n: Nat, us: List<&2, Nat>, bs: List<&2, Fl.Block>) -> Walk:
  match n us:
    case 2n Con{+u, Nil{}}:
      Walk.size{u, Block.other(List.get(&2, Fl.Block, bs, u))}
    case 3n Con{+u, Nil{}}:
      Walk.new{u, 2n+u}
    case 5n Con{u, Con{v, Nil{}}}:
      Walk.get{u, v}
    case 6n Con{u, Con{v, Nil{}}}:
      Walk.set{u, v}
    case _ _:
      Walk.none{}

def Walk.if(b: Bool, t: Walk) -> Walk:
  match b:
    case True{}:
      t
    case False{}:
      Walk.none{}

def Walk.sure(+t: Walk, h: Nt.Home, bs: List<&2, Fl.Block>, b: Fl.Block) -> Walk:
  Walk.if(Walk.is(t, h, bs, b), t)

# what the block b is
def Walk.of(+h: Nt.Home, +bs: List<&2, Fl.Block>, +b: Fl.Block) -> Walk:
  match b:
    case Fl.Block{f, w, n, +c}:
      Walk.sure(Walk.guess(n, Code.frames(Walk.depth(), c, Nil{}), bs), h, bs, Fl.Block{f, w, n, c})

def Blocks.home(bs: List<&2, Fl.Block>) -> Nt.Home:
  match bs:
    case Con{Fl.Block{Nt.Fn.def{s, k, _}, _, _, _}, _}:
      Nt.Home.def{s, k}
    case _:
      Nt.Home.rt{}

# Joining
# -------
#
# A block that goes on with a walk down an array has the result in one instruction, and then
# goes on with the frame that waits for it. So the pair that the walk gives has no cell, and the
# frame has none either. When the instruction gives nothing, the block goes the long way.

# what a level of the old code is in the new one: an atom, or a constructor that has no cell yet
type Sym is Data:
  Sym.atom{a: Fl.Atom}
  Sym.ctor{k: List<&2, Word(8n)>, as: List<&2, Fl.Atom>}

# how the level i of the new code came to be
type Known is Data:
  Known.op{i: Nat, o: Fl.Op}
  # it is a U32
  Known.u32{i: Nat}

# a frame that no code has made yet
type Held is Data:
  Held{f: Nt.Fn, as: List<&2, Fl.Atom>}

# atoms, and the ops that they need first; n: the next level after these
type Got is Data:
  Got{as: List<&2, Fl.Atom>, os: List<&2, Fl.Op>, n: Nat}

def Sym.got(s: Sym, +n: Nat) -> Got:
  match s:
    case Sym.atom{a}:
      Got{[a], Nil{}, n}
    case Sym.ctor{k, as}:
      Got{[Loc(n)], [Fl.Op.ctor{k, as}], 1n+n}

def Env.sym(env: List<&2, Sym>, a: Fl.Atom) -> Sym:
  match a:
    case Fl.Atom.imm{v}:
      Sym.atom{Fl.Atom.imm{v}}
    case Fl.Atom.loc{i}:
      Maybe.default(&2, Sym, List.get(&2, Sym, env, i), Sym.atom{Fl.Atom.imm{Fl.Val.opq{}}})

def Got.before(as: List<&2, Fl.Atom>, os: List<&2, Fl.Op>, g: Got) -> Got:
  match g:
    case Got{bs, ps, n}:
      Got{List.append(&2, Fl.Atom, as, bs), List.append(&2, Fl.Op, os, ps), n}

def Got.then(g: Got, h: Nat -> Got) -> Got:
  match g:
    case Got{as, os, n}:
      Got.before(as, os, h(n))

def Gots.of(as: List<&2, Fl.Atom>, +env: List<&2, Sym>, n: Nat) -> Got:
  match as:
    case Nil{}:
      Got{Nil{}, Nil{}, n}
    case Con{a, rest}:
      Got.then(Sym.got(Env.sym(env, a), n), m => Gots.of(rest, env, m))

def Ops.code(os: List<&2, Fl.Op>, c: Fl.Code) -> Fl.Code:
  match os:
    case Nil{}:
      c
    case Con{o, rest}:
      Fl.Code.op{o, Ops.code(rest, c)}

def Got.code(g: Got, go: List<&2, Fl.Atom> -> Nat -> Fl.Code) -> Fl.Code:
  match g:
    case Got{as, os, n}:
      Ops.code(os, go(as, n))

def Atoms.nth(as: List<&2, Fl.Atom>, i: Nat) -> Fl.Atom:
  Maybe.default(&2, Fl.Atom, List.get(&2, Fl.Atom, as, i), Fl.Atom.imm{Fl.Val.opq{}})

def Op.atoms(o: Fl.Op) -> List<&2, Fl.Atom>:
  match o:
    case Fl.Op.tup{_, a, b}:
      [a, b]
    case Fl.Op.con{a, b}:
      [a, b]
    case Fl.Op.ctor{_, as}:
      as
    case Fl.Op.fun{_, as}:
      as
    case Fl.Op.exp{_, as}:
      as
    case Fl.Op.prim{_, a, b}:
      [a, b]
    case Fl.Op.pick{_, a, b, x, y}:
      [a, b, x, y]
    case Fl.Op.whole{x}:
      [x]

def Op.on(o: Fl.Op, +as: List<&2, Fl.Atom>) -> Fl.Op:
  match o:
    case Fl.Op.tup{q, _, _}:
      Fl.Op.tup{q, Atoms.nth(as, 0n), Atoms.nth(as, 1n)}
    case Fl.Op.con{_, _}:
      Fl.Op.con{Atoms.nth(as, 0n), Atoms.nth(as, 1n)}
    case Fl.Op.ctor{k, _}:
      Fl.Op.ctor{k, as}
    case Fl.Op.fun{f, _}:
      Fl.Op.fun{f, as}
    case Fl.Op.exp{f, _}:
      Fl.Op.exp{f, as}
    case Fl.Op.prim{p, _, _}:
      Fl.Op.prim{p, Atoms.nth(as, 0n), Atoms.nth(as, 1n)}
    case Fl.Op.pick{r, _, _, _, _}:
      Fl.Op.pick{r, Atoms.nth(as, 0n), Atoms.nth(as, 1n), Atoms.nth(as, 2n), Atoms.nth(as, 3n)}
    case Fl.Op.whole{_}:
      Fl.Op.whole{Atoms.nth(as, 0n)}

# r atoms, the levels from n on
def Locs.from(r: Nat, +n: Nat) -> List<&2, Fl.Atom>:
  match r:
    case 0n:
      Nil{}
    case 1n+p:
      Con{Loc(n), Locs.from(p, 1n+n)}

def Helds.code(ws: List<&2, Held>, c: Fl.Code) -> Fl.Code:
  match ws:
    case Nil{}:
      c
    case Con{Held{f, as}, rest}:
      Helds.code(rest, Fl.Code.push{f, as, c})

def Syms.atoms(as: List<&2, Fl.Atom>) -> List<&2, Sym>:
  match as:
    case Nil{}:
      Nil{}
    case Con{a, rest}:
      Con{Sym.atom{a}, Syms.atoms(rest)}

# env with r levels more, the locals from n on
def Syms.more(env: List<&2, Sym>, r: Nat, n: Nat) -> List<&2, Sym>:
  List.append(&2, Sym, env, Syms.atoms(Locs.from(r, n)))

def Known.find.if(b: Bool, o: Fl.Op, rest: Unit -> Maybe<&2, Fl.Op>) -> Maybe<&2, Fl.Op>:
  match b:
    case True{}:
      Some{o}
    case False{}:
      rest(Unit{})

def Known.find(ks: List<&2, Known>, +i: Nat) -> Maybe<&2, Fl.Op>:
  match ks:
    case Nil{}:
      None{}
    case Con{Known.op{j, o}, rest}:
      Known.find.if(Nat.is_eq(j, i), o, u => Known.find(rest, i))
    case Con{_, rest}:
      Known.find(rest, i)

def Known.at(ks: List<&2, Known>, a: Fl.Atom) -> Maybe<&2, Fl.Op>:
  match a:
    case Fl.Atom.loc{i}:
      Known.find(ks, i)
    case _:
      None{}

# whether the level i is a U32
def Known.has_u32(ks: List<&2, Known>, +i: Nat) -> Bool:
  match ks:
    case Nil{}:
      False{}
    case Con{Known.u32{j}, rest}:
      Bool.or(Nat.is_eq(j, i), Known.has_u32(rest, i))
    case Con{Known.op{j, Fl.Op.prim{p, _, _}}, rest}:
      Bool.or(Nat.is_eq(j, i) && Nt.Num.is_eq(Nt.Prim.num(p), Nt.Num.u32{}), Known.has_u32(rest, i))
    case Con{_, rest}:
      Known.has_u32(rest, i)

def Atom.is_u32(ks: List<&2, Known>, a: Fl.Atom) -> Bool:
  match a:
    case Fl.Atom.loc{i}:
      Known.has_u32(ks, i)
    case _:
      False{}

# what is known when the atom a is a number of the kind t
def Known.num(ks: List<&2, Known>, t: Nt.Num, a: Fl.Atom) -> List<&2, Known>:
  match t a:
    case Nt.Num.u32{} Fl.Atom.loc{i}:
      Con{Known.u32{i}, ks}
    case _ _:
      ks

def Num.is_u32(t: Nt.Num) -> Bool:
  Nt.Num.is_eq(t, Nt.Num.u32{})

# whether o gives half of n
def Op.is_half(o: Maybe<&2, Fl.Op>, n: Fl.Atom) -> Bool:
  match o:
    case Some{Fl.Op.prim{Nt.Prim.u32_shr{}, a, _}}:
      Atom.same(a, n)
    case _:
      False{}

# whether o says if i is in the first half of n
def Op.is_first(o: Maybe<&2, Fl.Op>, i: Fl.Atom, n: Fl.Atom, ks: List<&2, Known>) -> Bool:
  match o:
    case Some{Fl.Op.pick{Nt.Rel.lt{}, a, b, x, y}}:
      Atom.same(a, i) && (Atom.same(x, Atom.bool(True{})) && (Atom.same(y, Atom.bool(False{})) && Op.is_half(Known.at(ks, b), n)))
    case _:
      False{}

# whether n and i are U32, and z says if i is in the first half
def Args.are_fine(+n: Fl.Atom, +i: Fl.Atom, z: Fl.Atom, +ks: List<&2, Known>) -> Bool:
  Atom.is_u32(ks, n) && (Atom.is_u32(ks, i) && Op.is_first(Known.at(ks, z), i, n, ks))

# how a jump goes on
type Next is Data:
  Next.jump{}
  Next.size{a: Fl.Atom}
  Next.get{a: Fl.Atom, n: Fl.Atom, i: Fl.Atom}
  Next.set{a: Fl.Atom, n: Fl.Atom, i: Fl.Atom, v: Fl.Atom}

def Next.if(b: Bool, x: Next) -> Next:
  match b:
    case True{}:
      x
    case False{}:
      Next.jump{}

def Next.of(t: Walk, as: List<&2, Fl.Atom>, ks: List<&2, Known>) -> Next:
  match t as:
    case Walk.size{_, _} Con{_, Con{a, Nil{}}}:
      Next.size{a}
    case Walk.get{_, _} Con{_, Con{a, Con{+n, Con{+i, Con{z, Nil{}}}}}}:
      Next.if(Args.are_fine(n, i, z, ks), Next.get{a, n, i})
    case Walk.set{_, _} Con{_, Con{a, Con{+n, Con{+i, Con{v, Con{z, Nil{}}}}}}}:
      Next.if(Args.are_fine(n, i, z, ks), Next.set{a, n, i, v})
    case _ _:
      Next.jump{}

def Walk.at(b: Maybe<&2, Fl.Block>, h: Nt.Home, all: List<&2, Fl.Block>) -> Walk:
  match b:
    case Some{b0}:
      Walk.of(h, all, b0)
    case None{}:
      Walk.none{}

# the code of a frame of n values
def Frame.code.if(b: Bool, c: Fl.Code) -> Maybe<&2, Fl.Code>:
  match b:
    case True{}:
      Some{c}
    case False{}:
      None{}

def Frame.code(b: Maybe<&2, Fl.Block>, n: Nat) -> Maybe<&2, Fl.Code>:
  match b:
    case Some{Fl.Block{_, Fl.Way.frame{}, m, c}}:
      Frame.code.if(Nat.is_eq(m, n), c)
    case _:
      None{}

def Sym.pair(a: Fl.Atom, b: Fl.Atom) -> Sym:
  Sym.ctor{Name.tuple(), [a, b]}

# go gets what is known of the new levels
def Next.code(x: Next, +n: Nat, +m: Fl.Code, go: List<&2, Known> -> Sym -> Nat -> Fl.Code) -> Fl.Code:
  match x:
    case Next.jump{}:
      m
    case Next.size{+a}:
      Fl.Code.len{a, go([Known.u32{n}], Sym.pair(a, Loc(n)), 1n+n), m}
    case Next.get{+a, k, i}:
      Fl.Code.at{a, k, i, go(Nil{}, Sym.pair(a, Loc(n)), 1n+n), m}
    case Next.set{+a, +k, +i, v}:
      Fl.Code.at{a, k, i, Fl.Code.put{a, k, i, v, go(Nil{}, Sym.pair(Loc(1n+n), Loc(n)), 2n+n), m}, m}

def Ret.code(c: Maybe<&2, Fl.Code>, old: Fl.Code, go: Fl.Code -> Fl.Code) -> Fl.Code:
  match c:
    case Some{c0}:
      go(c0)
    case None{}:
      old

# the code when the constructor of the name j with n fields meets the case of k with r fields
def Arm.pick(same: Bool, fits: Bool, h: Unit -> Fl.Code, o: Unit -> Fl.Code, m: Unit -> Fl.Code) -> Fl.Code:
  match same fits:
    case True{} True{}:
      h(Unit{})
    case True{} False{}:
      o(Unit{})
    case False{} _:
      m(Unit{})

def Sym.code(s: Sym, f: List<&2, Word(8n)> -> List<&2, Fl.Atom> -> Fl.Code, g: Unit -> Fl.Code) -> Fl.Code:
  match s:
    case Sym.ctor{k, as}:
      f(k, as)
    case Sym.atom{_}:
      g(Unit{})

# the case for the constructor j of the atoms as
def Arm.code(+j: List<&2, Word(8n)>, +as: List<&2, Fl.Atom>, +k: List<&2, Word(8n)>, r: Nat, h: List<&2, Sym> -> Fl.Code, o: Unit -> Fl.Code, m: Unit -> Fl.Code) -> Fl.Code:
  Arm.pick(Sd.Name.is_eq(j, k), Nat.is_eq(List.length(&2, Fl.Atom, as), r), u => h(Syms.atoms(as)), o, m)

def Bool.code(b: Bool, h: Unit -> Fl.Code, m: Unit -> Fl.Code) -> Fl.Code:
  match b:
    case True{}:
      h(Unit{})
    case False{}:
      m(Unit{})

# the block f of the home h
def Block.at.if(b: Bool, x: Maybe<&2, Fl.Block>) -> Maybe<&2, Fl.Block>:
  match b:
    case True{}:
      x
    case False{}:
      None{}

def Block.at(all: List<&2, Fl.Block>, +f: Nt.Fn, h: Nt.Home) -> Maybe<&2, Fl.Block>:
  +u = Fn.num(f)
  Block.at.if(Nt.Fn.is_eq(f, Nt.Home.fn(h, u)), List.get(&2, Fl.Block, all, u))

# the code of the newest frame that waits, with its atoms and the others
def Held.code(ws: List<&2, Held>, old: Fl.Code, h: Nt.Home, all: List<&2, Fl.Block>, go: Fl.Code -> List<&2, Fl.Atom> -> List<&2, Held> -> Fl.Code) -> Fl.Code:
  match ws:
    case Nil{}:
      old
    case Con{Held{f, +as}, rest}:
      Ret.code(Frame.code(Block.at(all, f, h), 1n+List.length(&2, Fl.Atom, as)), old, c => go(c, as, rest))

def Join.limit(limits: Cfg.Limits) -> Cfg.Count():
  match limits:
    case Cfg.Limits{_, _, _, _, _, _, _, n}:
      n

def Code.join.at(+cap: Nat, z: Nat, c: Fl.Code, +n: Nat, +env: List<&2, Sym>, +ks: List<&2, Known>, +ws: List<&2, Held>, +h: Nt.Home, +all: List<&2, Fl.Block>) -> Fl.Code:
  match z c:
    case +z0 Fl.Code.op{+o, d}:
      Got.code(Gots.of(Op.atoms(o), env, n), +as => +m => Fl.Code.op{Op.on(o, as), Code.join.at(cap, z0, d, 1n+m, Syms.more(env, 1n, m), Con{Known.op{m, Op.on(o, as)}, ks}, ws, h, all)})
    case +z0 Fl.Code.push{f, as, d}:
      Got.code(Gots.of(as, env, n), bs => m => Code.join.at(cap, z0, d, m, env, ks, Con{Held{f, bs}, ws}, h, all))
    case +z0 Fl.Code.norm{+a, +d}:
      Sym.code(Env.sym(env, a), k => as => Code.join.at(cap, z0, d, n, List.append(&2, Sym, env, [Sym.ctor{k, as}]), ks, ws, h, all),
        u => Got.code(Gots.of([a], env, n), as => +m => Fl.Code.norm{Atoms.nth(as, 0n), Code.join.at(cap, z0, d, 1n+m, Syms.more(env, 1n, m), ks, ws, h, all)}))
    case +z0 Fl.Code.arm{+a, +k, +r, +x, +o, +y}:
      Sym.code(Env.sym(env, a), j => as => Arm.code(j, as, k, r, bs => Code.join.at(cap, z0, x, n, List.append(&2, Sym, env, bs), ks, ws, h, all), u => Code.join.at(cap, z0, o, n, env, ks, ws, h, all), u => Code.join.at(cap, z0, y, n, env, ks, ws, h, all)),
        u => Got.code(Gots.of([a], env, n), as => +m => Fl.Code.arm{Atoms.nth(as, 0n), k, r, Code.join.at(cap, z0, x, Nat.add(r, m), Syms.more(env, r, m), ks, ws, h, all), Code.join.at(cap, z0, o, m, env, ks, ws, h, all), Code.join.at(cap, z0, y, m, env, ks, ws, h, all)}))
    case +z0 Fl.Code.open{a, d}:
      Got.code(Gots.of([a], env, n), +as => +m => Fl.Code.open{Atoms.nth(as, 0n), Code.join.at(cap, z0, d, 2n+m, Syms.more(env, 2n, m), ks, ws, h, all)})
    case +z0 Fl.Code.split{q, a, d}:
      Got.code(Gots.of([a], env, n), +as => +m => Fl.Code.split{q, Atoms.nth(as, 0n), Code.join.at(cap, z0, d, 2n+m, Syms.more(env, 2n, m), ks, ws, h, all)})
    case +z0 Fl.Code.unpair{a, d}:
      Got.code(Gots.of([a], env, n), +as => +m => Fl.Code.unpair{Atoms.nth(as, 0n), Code.join.at(cap, z0, d, 3n+m, Syms.more(env, 3n, m), ks, ws, h, all)})
    case +z0 Fl.Code.pair{q, a, d}:
      Got.code(Gots.of([a], env, n), +as => +m => Fl.Code.pair{q, Atoms.nth(as, 0n), Code.join.at(cap, z0, d, 2n+m, Syms.more(env, 2n, m), ks, ws, h, all)})
    case +z0 Fl.Code.data{a, +d}:
      Got.code(Gots.of([a], env, n), +as => +m => Bool.code(Atom.is_u32(ks, Atoms.nth(as, 0n)), u => Code.join.at(cap, z0, d, m, env, ks, ws, h, all), u => Fl.Code.data{Atoms.nth(as, 0n), Code.join.at(cap, z0, d, m, env, ks, ws, h, all)}))
    case +z0 Fl.Code.rfl{a, d}:
      Got.code(Gots.of([a], env, n), +as => +m => Fl.Code.rfl{Atoms.nth(as, 0n), Code.join.at(cap, z0, d, m, env, ks, ws, h, all)})
    case +z0 Fl.Code.mat{a, k, x, y}:
      Got.code(Gots.of([a], env, n), +as => +m => Fl.Code.mat{Atoms.nth(as, 0n), k, Code.join.at(cap, z0, x, m, env, ks, ws, h, all), Code.join.at(cap, z0, y, m, env, ks, ws, h, all)})
    case +z0 Fl.Code.more{a, x, y}:
      Got.code(Gots.of([a], env, n), +as => +m => Fl.Code.more{Atoms.nth(as, 0n), Code.join.at(cap, z0, x, m, env, ks, ws, h, all), Code.join.at(cap, z0, y, m, env, ks, ws, h, all)})
    case +z0 Fl.Code.num{+t, a, +x, y}:
      Got.code(Gots.of([a], env, n), +as => +m => Bool.code(Nat.is_lt(z0, cap) && (Num.is_u32(t) && Atom.is_u32(ks, Atoms.nth(as, 0n))), u => Code.join.at(cap, z0, x, m, env, ks, ws, h, all), u => Fl.Code.num{t, Atoms.nth(as, 0n), Code.join.at(cap, z0, x, m, env, Known.num(ks, t, Atoms.nth(as, 0n)), ws, h, all), Code.join.at(cap, z0, y, m, env, ks, ws, h, all)}))
    case +z0 Fl.Code.test{r, a, b, x, y}:
      Got.code(Gots.of([a, b], env, n), +as => +m => Fl.Code.test{r, Atoms.nth(as, 0n), Atoms.nth(as, 1n), Code.join.at(cap, z0, x, m, env, ks, ws, h, all), Code.join.at(cap, z0, y, m, env, ks, ws, h, all)})
    case +z0 Fl.Code.len{a, x, y}:
      Got.code(Gots.of([a], env, n), +as => +m => Fl.Code.len{Atoms.nth(as, 0n), Code.join.at(cap, z0, x, 1n+m, Syms.more(env, 1n, m), ks, ws, h, all), Code.join.at(cap, z0, y, m, env, ks, ws, h, all)})
    case +z0 Fl.Code.at{a, k, i, x, y}:
      Got.code(Gots.of([a, k, i], env, n), +as => +m => Fl.Code.at{Atoms.nth(as, 0n), Atoms.nth(as, 1n), Atoms.nth(as, 2n), Code.join.at(cap, z0, x, 1n+m, Syms.more(env, 1n, m), ks, ws, h, all), Code.join.at(cap, z0, y, m, env, ks, ws, h, all)})
    case +z0 Fl.Code.put{a, k, i, v, x, y}:
      Got.code(Gots.of([a, k, i, v], env, n), +as => +m => Fl.Code.put{Atoms.nth(as, 0n), Atoms.nth(as, 1n), Atoms.nth(as, 2n), Atoms.nth(as, 3n), Code.join.at(cap, z0, x, 1n+m, Syms.more(env, 1n, m), ks, ws, h, all), Code.join.at(cap, z0, y, m, env, ks, ws, h, all)})
    case 0n Fl.Code.ret{a}:
      Got.code(Gots.of([a], env, n), as => m => Helds.code(ws, Fl.Code.ret{Atoms.nth(as, 0n)}))
    case 1n+p Fl.Code.ret{+a}:
      +old = Got.code(Gots.of([a], env, n), as => m => Helds.code(ws, Fl.Code.ret{Atoms.nth(as, 0n)}))
      Sym.code(Env.sym(env, a), k => as => Held.code(ws, old, h, all, f => bs => rest => Code.join.at(cap, p, f, n, Con{Sym.ctor{k, as}, Syms.atoms(bs)}, ks, rest, h, all)), u => old)
    case 0n Fl.Code.jump{f, as}:
      Got.code(Gots.of(as, env, n), bs => m => Helds.code(ws, Fl.Code.jump{f, bs}))
    case 1n+p Fl.Code.jump{+f, as}:
      Got.code(Gots.of(as, env, n), +bs => +m => Next.code(Next.of(Walk.at(Block.at(all, f, h), h, all), bs, ks), m, Helds.code(ws, Fl.Code.jump{f, bs}),
        js => s => +i => Code.join.at(cap, p, Fl.Code.ret{Loc(0n)}, i, [s], List.append(&2, Known, js, ks), ws, h, all)))
    case _ Fl.Code.eval{a}:
      Got.code(Gots.of([a], env, n), +as => m => Helds.code(ws, Fl.Code.eval{Atoms.nth(as, 0n)}))
    case _ Fl.Code.app{d, f, x}:
      Got.code(Gots.of([f, x], env, n), +as => m => Helds.code(ws, Fl.Code.app{d, Atoms.nth(as, 0n), Atoms.nth(as, 1n)}))
    case _ Fl.Code.apply{t, f, p}:
      Got.code(Gots.of([f, p], env, n), +as => m => Helds.code(ws, Fl.Code.apply{t, Atoms.nth(as, 0n), Atoms.nth(as, 1n)}))
    case _ Fl.Code.min{a, b}:
      Got.code(Gots.of([a, b], env, n), +as => m => Helds.code(ws, Fl.Code.min{Atoms.nth(as, 0n), Atoms.nth(as, 1n)}))
    case _ Fl.Code.stuck{}:
      Helds.code(ws, Fl.Code.stuck{})

# c in the new code: env has what its levels are, ws the frames that wait, the newest first, ks
# what is known, and n is the next level. z: how many walks and frames can come in place
# The new code names each home that the old one names (Build finds the homes of a program by the
# names in its functions): so the way of a test that has only one end stays in the code of the
# block itself. It goes in the code of a frame, which is a block of its own too
def Code.join(~limits: Cfg.Limits, z: Nat, c: Fl.Code, +n: Nat, +env: List<&2, Sym>, +ks: List<&2, Known>, +ws: List<&2, Held>, +h: Nt.Home, +all: List<&2, Fl.Block>) -> Fl.Code:
  Code.join.at(Cfg.limit(~Join.limit(limits)), z, c, n, env, ks, ws, h, all)

# Reads and writes at a wrapped index
# -----------------------------------
#
# Array.get and Array.set of Base take the size n of the array, and then the element x & (n - 1).
# One instruction does both: Code.at and Code.put with no value for n. The steps between, which
# the code after them does not need, are left for the way that finds nothing.

# A wrapped access removes one consecutive range of levels. Levels below
# first keep their number. From after to limit they shift down by width.
type Lev is Data:
  Lev{first: Nat, after: Nat, width: Nat, limit: Nat}

def Lev.start(+n: Nat, +width: Nat) -> Lev:
  +after = Nat.add(width, n)
  Lev{n, after, width, 1n+after}

def Lev.more(env: Lev, r: Nat) -> Lev:
  match env:
    case Lev{first, after, width, limit}:
      Lev{first, after, width, Nat.add(r, limit)}

def Lev.local(before: Bool, live: Bool, i: Nat, width: Nat) -> Fl.Atom:
  match before live:
    case True{} _:
      Loc(i)
    case False{} True{}:
      Loc(Nat.sub(i, width))
    case False{} False{}:
      Fl.Atom.imm{Fl.Val.opq{}}

def Lev.at(env: Lev, a: Fl.Atom) -> Fl.Atom:
  match env a:
    case _ Fl.Atom.imm{v}:
      Fl.Atom.imm{v}
    case Lev{first, after, width, limit} Fl.Atom.loc{+i}:
      Lev.local(Nat.is_lt(i, first), Nat.is_le(after, i) && Nat.is_lt(i, limit), i, width)

def Lev.all(+env: Lev, as: List<&2, Fl.Atom>) -> List<&2, Fl.Atom>:
  match as:
    case Nil{}:
      Nil{}
    case Con{a, rest}:
      Con{Lev.at(env, a), Lev.all(env, rest)}

def Atom.is_in(a: Fl.Atom, n: Nat, end: Nat) -> Bool:
  match a:
    case Fl.Atom.imm{_}:
      False{}
    case Fl.Atom.loc{+i}:
      Nat.is_le(n, i) && Nat.is_lt(i, end)

def Atoms.are_in(as: List<&2, Fl.Atom>, hit: Bool, +n: Nat, +end: Nat) -> Bool:
  match as hit:
    case _ True{}:
      True{}
    case Nil{} False{}:
      False{}
    case Con{a, rest} False{}:
      Atoms.are_in(rest, Atom.is_in(a, n, end), n, end)

# Stop at the first use of a level from n up to, but excluding, end.
def Code.looks(c: Fl.Code, hit: Bool, +n: Nat, +end: Nat) -> Bool:
  match c hit:
    case _ True{}:
      True{}
    case Fl.Code.op{o, d} False{}:
      Code.looks(d, Atoms.are_in(Op.atoms(o), False{}, n, end), n, end)
    case Fl.Code.push{_, as, d} False{}:
      Code.looks(d, Atoms.are_in(as, False{}, n, end), n, end)
    case Fl.Code.open{a, d} False{}:
      Code.looks(d, Atom.is_in(a, n, end), n, end)
    case Fl.Code.split{_, a, d} False{}:
      Code.looks(d, Atom.is_in(a, n, end), n, end)
    case Fl.Code.unpair{a, d} False{}:
      Code.looks(d, Atom.is_in(a, n, end), n, end)
    case Fl.Code.pair{_, a, d} False{}:
      Code.looks(d, Atom.is_in(a, n, end), n, end)
    case Fl.Code.data{a, d} False{}:
      Code.looks(d, Atom.is_in(a, n, end), n, end)
    case Fl.Code.rfl{a, d} False{}:
      Code.looks(d, Atom.is_in(a, n, end), n, end)
    case Fl.Code.norm{a, d} False{}:
      Code.looks(d, Atom.is_in(a, n, end), n, end)
    case Fl.Code.mat{a, _, x, y} False{}:
      Code.looks(y, Code.looks(x, Atom.is_in(a, n, end), n, end), n, end)
    case Fl.Code.more{a, x, y} False{}:
      Code.looks(y, Code.looks(x, Atom.is_in(a, n, end), n, end), n, end)
    case Fl.Code.arm{a, _, _, x, o, y} False{}:
      Code.looks(y, Code.looks(o, Code.looks(x, Atom.is_in(a, n, end), n, end), n, end), n, end)
    case Fl.Code.num{_, a, x, y} False{}:
      Code.looks(y, Code.looks(x, Atom.is_in(a, n, end), n, end), n, end)
    case Fl.Code.test{_, a, b, x, y} False{}:
      Code.looks(y, Code.looks(x, Atoms.are_in([a, b], False{}, n, end), n, end), n, end)
    case Fl.Code.len{a, x, y} False{}:
      Code.looks(y, Code.looks(x, Atom.is_in(a, n, end), n, end), n, end)
    case Fl.Code.at{a, k, i, x, y} False{}:
      Code.looks(y, Code.looks(x, Atoms.are_in([a, k, i], False{}, n, end), n, end), n, end)
    case Fl.Code.put{a, k, i, v, x, y} False{}:
      Code.looks(y, Code.looks(x, Atoms.are_in([a, k, i, v], False{}, n, end), n, end), n, end)
    case Fl.Code.ret{a} False{}:
      Atom.is_in(a, n, end)
    case Fl.Code.jump{_, as} False{}:
      Atoms.are_in(as, False{}, n, end)
    case Fl.Code.eval{a} False{}:
      Atom.is_in(a, n, end)
    case Fl.Code.app{_, f, x} False{}:
      Atoms.are_in([f, x], False{}, n, end)
    case Fl.Code.apply{_, f, p} False{}:
      Atoms.are_in([f, p], False{}, n, end)
    case Fl.Code.min{a, b} False{}:
      Atoms.are_in([a, b], False{}, n, end)
    case Fl.Code.stuck{} False{}:
      False{}

# c with its levels in the new code
def Code.lev(c: Fl.Code, +env: Lev) -> Fl.Code:
  match c:
    case Fl.Code.op{+o, d}:
      Fl.Code.op{Op.on(o, Lev.all(env, Op.atoms(o))), Code.lev(d, Lev.more(env, 1n))}
    case Fl.Code.push{f, as, d}:
      Fl.Code.push{f, Lev.all(env, as), Code.lev(d, env)}
    case Fl.Code.open{a, d}:
      Fl.Code.open{Lev.at(env, a), Code.lev(d, Lev.more(env, 2n))}
    case Fl.Code.split{q, a, d}:
      Fl.Code.split{q, Lev.at(env, a), Code.lev(d, Lev.more(env, 2n))}
    case Fl.Code.unpair{a, d}:
      Fl.Code.unpair{Lev.at(env, a), Code.lev(d, Lev.more(env, 3n))}
    case Fl.Code.pair{q, a, d}:
      Fl.Code.pair{q, Lev.at(env, a), Code.lev(d, Lev.more(env, 2n))}
    case Fl.Code.data{a, d}:
      Fl.Code.data{Lev.at(env, a), Code.lev(d, env)}
    case Fl.Code.rfl{a, d}:
      Fl.Code.rfl{Lev.at(env, a), Code.lev(d, env)}
    case Fl.Code.norm{a, d}:
      Fl.Code.norm{Lev.at(env, a), Code.lev(d, Lev.more(env, 1n))}
    case Fl.Code.mat{a, k, x, y}:
      Fl.Code.mat{Lev.at(env, a), k, Code.lev(x, env), Code.lev(y, env)}
    case Fl.Code.more{a, x, y}:
      Fl.Code.more{Lev.at(env, a), Code.lev(x, env), Code.lev(y, env)}
    case Fl.Code.arm{a, k, +r, x, o, y}:
      Fl.Code.arm{Lev.at(env, a), k, r, Code.lev(x, Lev.more(env, r)), Code.lev(o, env), Code.lev(y, env)}
    case Fl.Code.num{t, a, x, y}:
      Fl.Code.num{t, Lev.at(env, a), Code.lev(x, env), Code.lev(y, env)}
    case Fl.Code.test{r, a, b, x, y}:
      Fl.Code.test{r, Lev.at(env, a), Lev.at(env, b), Code.lev(x, env), Code.lev(y, env)}
    case Fl.Code.len{a, x, y}:
      Fl.Code.len{Lev.at(env, a), Code.lev(x, Lev.more(env, 1n)), Code.lev(y, env)}
    case Fl.Code.at{a, k, i, x, y}:
      Fl.Code.at{Lev.at(env, a), Lev.at(env, k), Lev.at(env, i), Code.lev(x, Lev.more(env, 1n)), Code.lev(y, env)}
    case Fl.Code.put{a, k, i, v, x, y}:
      Fl.Code.put{Lev.at(env, a), Lev.at(env, k), Lev.at(env, i), Lev.at(env, v), Code.lev(x, Lev.more(env, 1n)), Code.lev(y, env)}
    case Fl.Code.ret{a}:
      Fl.Code.ret{Lev.at(env, a)}
    case Fl.Code.jump{f, as}:
      Fl.Code.jump{f, Lev.all(env, as)}
    case Fl.Code.eval{a}:
      Fl.Code.eval{Lev.at(env, a)}
    case Fl.Code.app{d, f, x}:
      Fl.Code.app{d, Lev.at(env, f), Lev.at(env, x)}
    case Fl.Code.apply{t, f, p}:
      Fl.Code.apply{t, Lev.at(env, f), Lev.at(env, p)}
    case Fl.Code.min{a, b}:
      Fl.Code.min{Lev.at(env, a), Lev.at(env, b)}
    case Fl.Code.stuck{}:
      Fl.Code.stuck{}

# no value, for the size of an array
def Atom.nil() -> Fl.Atom:
  Fl.Atom.imm{Fl.Val.nil{}}

def Atom.u32(x: U32) -> Fl.Atom:
  Fl.Atom.imm{Fl.Val.u32{x}}

def Near.pick(b: Bool, x: Unit -> Fl.Code, y: Unit -> Fl.Code) -> Fl.Code:
  match b:
    case True{}:
      x(Unit{})
    case False{}:
      y(Unit{})

# whether the atoms are those of the index x0 & (n - 1) in the array a, whose size is at the level n
def Near.fits(+n: Nat, +a: Fl.Atom, s1: Fl.Atom, s2: Fl.Atom, x0: Fl.Atom, l: Fl.Atom, b: Fl.Atom, k: Fl.Atom, i: Fl.Atom) -> Bool:
  Atom.same(s1, Loc(n)) && (Atom.same(s2, Atom.u32(1)) && (Atom.same(l, Loc(1n+n)) && (Bool.not(Atom.is_in(x0, n, 2n+n)) && (Atom.same(b, a) && (Atom.same(k, Loc(n)) && Atom.same(i, Loc(2n+n)))))))

# c: what the array gives to its reader
def Near.read(+n: Nat, +a: Fl.Atom, +x0: Fl.Atom, c: Fl.Code, +os: List<&2, Fl.Op>, +b: Fl.Atom, +k: Fl.Atom, +i: Fl.Atom, +w: Fl.Code, +y: Fl.Code) -> Fl.Code:
  match c:
    case Fl.Code.put{+b1, +k1, +i1, +v, +x, +w1}:
      +end = {6n+n : Nat}
      same = Atom.same(b1, a) && (Atom.same(k1, Loc(n)) && Atom.same(i1, Loc(2n+n)))
      Near.pick(Code.looks(x, Bool.not(same) || Atom.is_in(v, n, end), n, end),
        u => Fl.Code.len{a, Ops.code(os, Fl.Code.at{b, k, i, Fl.Code.put{b1, k1, i1, v, x, w1}, w}), y},
        u => Fl.Code.put{a, Atom.nil(), x0, v, Code.lev(x, Lev.start(n, 6n)), Fl.Code.len{a, Ops.code(os, Fl.Code.at{b, k, i, w1, w}), y}})
    case +x:
      Near.pick(Code.looks(x, False{}, n, 5n+n), u => Fl.Code.len{a, Ops.code(os, Fl.Code.at{b, k, i, x, w}), y},
        u => Fl.Code.at{a, Atom.nil(), x0, Code.lev(x, Lev.start(n, 5n)), Fl.Code.len{a, Ops.code(os, w), y}})

def Near.len(+n: Nat, +a: Fl.Atom, x: Fl.Code, +y: Fl.Code) -> Fl.Code:
  match x:
    case Fl.Code.op{Fl.Op.prim{Nt.Prim.u32_sub{}, +s1, +s2}, Fl.Code.op{Fl.Op.prim{Nt.Prim.u32_and{}, +x0, +l}, Fl.Code.op{Fl.Op.prim{Nt.Prim.u32_shr{}, +h1, +h2}, Fl.Code.op{Fl.Op.pick{+r, +p1, +p2, +p3, +p4}, Fl.Code.at{+b, +k, +i, +c, +w}}}}}:
      +os = {[Fl.Op.prim{Nt.Prim.u32_sub{}, s1, s2}, Fl.Op.prim{Nt.Prim.u32_and{}, x0, l}, Fl.Op.prim{Nt.Prim.u32_shr{}, h1, h2}, Fl.Op.pick{r, p1, p2, p3, p4}] : List<&2, Fl.Op>}
      Near.pick(Near.fits(n, a, s1, s2, x0, l, b, k, i), u => Near.read(n, a, x0, c, os, b, k, i, w, y), u => Fl.Code.len{a, Ops.code(os, Fl.Code.at{b, k, i, c, w}), y})
    case +o:
      Fl.Code.len{a, o, y}

# c with one instruction for each read and write that can be so; n: its next level
def Code.near(c: Fl.Code, +n: Nat) -> Fl.Code:
  match c:
    case Fl.Code.op{o, d}:
      Fl.Code.op{o, Code.near(d, 1n+n)}
    case Fl.Code.push{f, as, d}:
      Fl.Code.push{f, as, Code.near(d, n)}
    case Fl.Code.open{a, d}:
      Fl.Code.open{a, Code.near(d, 2n+n)}
    case Fl.Code.split{q, a, d}:
      Fl.Code.split{q, a, Code.near(d, 2n+n)}
    case Fl.Code.unpair{a, d}:
      Fl.Code.unpair{a, Code.near(d, 3n+n)}
    case Fl.Code.pair{q, a, d}:
      Fl.Code.pair{q, a, Code.near(d, 2n+n)}
    case Fl.Code.data{a, d}:
      Fl.Code.data{a, Code.near(d, n)}
    case Fl.Code.rfl{a, d}:
      Fl.Code.rfl{a, Code.near(d, n)}
    case Fl.Code.norm{a, d}:
      Fl.Code.norm{a, Code.near(d, 1n+n)}
    case Fl.Code.mat{a, k, x, y}:
      Fl.Code.mat{a, k, Code.near(x, n), Code.near(y, n)}
    case Fl.Code.more{a, x, y}:
      Fl.Code.more{a, Code.near(x, n), Code.near(y, n)}
    case Fl.Code.arm{a, k, +r, x, o, y}:
      Fl.Code.arm{a, k, r, Code.near(x, Nat.add(r, n)), Code.near(o, n), Code.near(y, n)}
    case Fl.Code.num{t, a, x, y}:
      Fl.Code.num{t, a, Code.near(x, n), Code.near(y, n)}
    case Fl.Code.test{r, a, b, x, y}:
      Fl.Code.test{r, a, b, Code.near(x, n), Code.near(y, n)}
    case Fl.Code.len{a, x, y}:
      Near.len(n, a, Code.near(x, 1n+n), Code.near(y, n))
    case Fl.Code.at{a, k, i, x, y}:
      Fl.Code.at{a, k, i, Code.near(x, 1n+n), Code.near(y, n)}
    case Fl.Code.put{a, k, i, v, x, y}:
      Fl.Code.put{a, k, i, v, Code.near(x, 1n+n), Code.near(y, n)}
    case d:
      d

# Whether Code.near can find anything, stopping at the first candidate.
def Code.wraps(c: Fl.Code, hit: Bool) -> Bool:
  match c hit:
    case _ True{}:
      True{}
    case Fl.Code.op{_, d} False{}:
      Code.wraps(d, False{})
    case Fl.Code.push{_, _, d} False{}:
      Code.wraps(d, False{})
    case Fl.Code.open{_, d} False{}:
      Code.wraps(d, False{})
    case Fl.Code.split{_, _, d} False{}:
      Code.wraps(d, False{})
    case Fl.Code.unpair{_, d} False{}:
      Code.wraps(d, False{})
    case Fl.Code.pair{_, _, d} False{}:
      Code.wraps(d, False{})
    case Fl.Code.data{_, d} False{}:
      Code.wraps(d, False{})
    case Fl.Code.rfl{_, d} False{}:
      Code.wraps(d, False{})
    case Fl.Code.norm{_, d} False{}:
      Code.wraps(d, False{})
    case Fl.Code.mat{_, _, x, y} False{}:
      Code.wraps(y, Code.wraps(x, False{}))
    case Fl.Code.more{_, x, y} False{}:
      Code.wraps(y, Code.wraps(x, False{}))
    case Fl.Code.arm{_, _, _, x, o, y} False{}:
      Code.wraps(y, Code.wraps(o, Code.wraps(x, False{})))
    case Fl.Code.num{_, _, x, y} False{}:
      Code.wraps(y, Code.wraps(x, False{}))
    case Fl.Code.test{_, _, _, x, y} False{}:
      Code.wraps(y, Code.wraps(x, False{}))
    case Fl.Code.len{_, Fl.Code.op{Fl.Op.prim{Nt.Prim.u32_sub{}, _, _}, _}, _} False{}:
      True{}
    case Fl.Code.len{_, x, y} False{}:
      Code.wraps(y, Code.wraps(x, False{}))
    case Fl.Code.at{_, _, _, x, y} False{}:
      Code.wraps(y, Code.wraps(x, False{}))
    case Fl.Code.put{_, _, _, _, x, y} False{}:
      Code.wraps(y, Code.wraps(x, False{}))
    case _ False{}:
      False{}

# the first instruction of the walk itself
def Walk.code(t: Walk, +c: Fl.Code) -> Fl.Code:
  match t:
    case Walk.size{_, _}:
      Fl.Code.len{Loc(1n), Code.both(1n, Loc(2n), 3n), c}
    case _:
      c

def Block.join(~limits: Cfg.Limits, b: Fl.Block, +h: Nt.Home, +all: List<&2, Fl.Block>) -> Fl.Block:
  match b:
    case Fl.Block{+f, +w, +n, +c}:
      Fl.Block{f, w, n, Walk.code(Walk.of(h, all, Fl.Block{f, w, n, c}), Code.join(~limits, Cfg.limit(~Join.limit(limits)), c, n, Syms.atoms(Locs.from(n, 0n)), Nil{}, Nil{}, h, all))}

def Blocks.join.go(~limits: Cfg.Limits, bs: List<&2, Fl.Block>, +h: Nt.Home, +all: List<&2, Fl.Block>) -> List<&2, Fl.Block>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{b, rest}:
      Con{Block.join(~limits, b, h, all), Blocks.join.go(~limits, rest, h, all)}

def Blocks.join(~limits: Cfg.Limits, +bs: List<&2, Fl.Block>) -> List<&2, Fl.Block>:
  Blocks.join.go(~limits, bs, Blocks.home(bs), bs)

# Their codes
# -----------

def If(o: Nt.Test, x: Nt.Exp, h: Nt.Ins, m: Nt.Ins) -> Nt.Ins:
  Nt.Ins.if{o, x, Exp.any(), h, m}

def Exp.when(o: Nt.Test, x: Nt.Exp, y: Nt.Exp, a: Nt.Exp) -> Nt.Exp:
  Nt.Exp.if{o, x, y, a, Nt.Exp.imm{Nt.Wd.nil{}}}

def Exp.nat(n: Nat) -> Nt.Exp:
  Nt.Exp.imm{Nt.Wd.nat{n}}

# how many elements the flat array e has, a U32
def Exp.count(e: Nt.Exp) -> Nt.Exp:
  Exp.one(Nt.Op.count{}, e)

def Test.less() -> Nt.Test:
  Nt.Test.rel{Nt.Rel.lt{}}

# x when e can be an element of a flat array: Data that is no such array
def Exp.kept(+e: Nt.Exp, x: Nt.Exp) -> Nt.Exp:
  Exp.when(Nt.Test.data{}, e, Exp.any(), Exp.arr(e, Nt.Exp.imm{Nt.Wd.nil{}}, x))

# x when e is a scalar: Data with no cell, and no flat array
def Exp.scalar(+e: Nt.Exp, x: Nt.Exp) -> Nt.Exp:
  Exp.when(Nt.Test.data{}, e, Exp.any(), Nt.Exp.if{Nt.Test.ptr{}, e, Exp.any(), Nt.Exp.imm{Nt.Wd.nil{}}, Exp.arr(e, Nt.Exp.imm{Nt.Wd.nil{}}, x)})

def Exp.num(e: Nt.Exp) -> Nt.Exp:
  Exp.one(Nt.Op.num{}, e)

# Array.new, in one step when the array can be flat. c: its code; d: c after one more local
def New.fast(c: Nt.Ins, d: Nt.Ins) -> Nt.Ins:
  If(Nt.Test.nil{}, Exp.when(Nt.Test.num{Nt.Num.nat{}}, Nt.Exp.loc{1n}, Exp.any(), Exp.when(Test.less(), Nt.Exp.loc{1n}, Exp.nat(24n), Exp.kept(Nt.Exp.loc{2n}, Nt.Exp.imm{Nt.Wd.rfl{}}))), c,
    Nt.Ins.call{Rt.array.new(), [Nt.Exp.loc{1n}, Nt.Exp.loc{2n}], If(Nt.Test.none{}, Nt.Exp.loc{4n}, d, Ins.give(Nt.Exp.loc{4n}, Nt.Exp.loc{3n}))})

def Fun.fast(b: Fl.Block) -> Nt.Fun:
  match b:
    case Fl.Block{f, _, +n, +c}:
      +env = Env.of(Exp.locs(n, 0n, Nil{}))
      Gen.fun(Gen.or(Code.gen(c, env, Nt.Exp.loc{n}, 1n+n), Code.gen(c, env, Nt.Exp.loc{n}, 2n+n),
        i => j => New.fast(i, j)), f, 1n+n)

def Fun.walk(t: Walk, b: Fl.Block) -> Nt.Fun:
  match t:
    case Walk.new{_, _}:
      Fun.fast(b)
    case _:
      Block.fun(b)

def Funs.walk(bs: List<&2, Fl.Block>, +h: Nt.Home, +all: List<&2, Fl.Block>) -> List<&2, Nt.Fun>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{+b, rest}:
      Con{Fun.walk(Walk.of(h, all, b), b), Funs.walk(rest, h, all)}

# whether functions that go down an array can be among bs: those of a def, called with arguments,
# with frames. The blocks of a def that the optimizer leaves alone are never so
def Blocks.are_open(bs: List<&2, Fl.Block>) -> Bool:
  match bs:
    case Con{Fl.Block{Nt.Fn.def{Nt.Side.call{}, _, _}, _, 1n+_, _}, Con{_, _}}:
      True{}
    case _:
      False{}

def Funs.if(b: Bool, +bs: List<&2, Fl.Block>) -> List<&2, Nt.Fun>:
  match b:
    case True{}:
      Funs.walk(bs, Blocks.home(bs), bs)
    case False{}:
      Blocks.each(bs)

# the functions of the blocks bs of a home
def Blocks.sel(+bs: List<&2, Fl.Block>) -> List<&2, Nt.Fun>:
  Funs.if(Blocks.are_open(bs), bs)

# the most words that a joined block may ask for: as many as one of the optimizer (Drive: Room.limit)
def Join.room() -> U32:
  262144

def Blocks.fit(bs: List<&2, Fl.Block>) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{b, rest}:
      Bool.and(Fl.Block.fits(b, Join.room()), Blocks.fit(rest))

# js when they fit, else bs
def Joined.if(fit: Bool, js: List<&2, Fl.Block>, bs: List<&2, Fl.Block>) -> List<&2, Fl.Block>:
  match fit:
    case True{}:
      js
    case False{}:
      bs

def Joined.of(+js: List<&2, Fl.Block>, bs: List<&2, Fl.Block>) -> List<&2, Fl.Block>:
  Joined.if(Blocks.fit(js), js, bs)

def Open.blocks(~limits: Cfg.Limits, b: Bool, +bs: List<&2, Fl.Block>) -> List<&2, Fl.Block>:
  match b:
    case True{}:
      Joined.of(Blocks.join(~limits, bs), bs)
    case False{}:
      bs

# the code c of n levels, or the code d when it does the same and fits
def Code.or(ok: Bool, d: Fl.Code, c: Fl.Code) -> Fl.Code:
  match ok:
    case True{}:
      d
    case False{}:
      c

# the code d fits in m words
def Code.is_small(d: Fl.Code, m: U32) -> Bool:
  Fl.Code.fits(d, U32.to_nat(m))

def Code.recode(+c: Fl.Code, +n: Nat, +d: Fl.Code, m: U32) -> Fl.Code:
  Code.or(Rc.Same.code(c, Rc.Mode.same{}, d, Rc.Levels.from(n, 0n), n, Nil{}) && Code.is_small(d, m), d, c)

def Code.near.if(b: Bool, +c: Fl.Code, +n: Nat, m: U32) -> Fl.Code:
  match b:
    case True{}:
      Code.recode(c, n, Code.near(c, n), m)
    case False{}:
      c

def Block.recode(b: Fl.Block, m: U32) -> Fl.Block:
  match b:
    case Fl.Block{f, w, +n, +c}:
      Fl.Block{f, w, n, Code.near.if(Code.wraps(c, False{}), c, n, m)}

def Blocks.recode(bs: List<&2, Fl.Block>, +m: U32) -> List<&2, Fl.Block>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{b, rest}:
      Con{Block.recode(b, m), Blocks.recode(rest, m)}

def Open.recode(b: Bool, bs: List<&2, Fl.Block>, m: U32) -> List<&2, Fl.Block>:
  match b:
    case True{}:
      Blocks.recode(bs, m)
    case False{}:
      bs

# the blocks of a home, joined when they can be
def Home.joined(~limits: Cfg.Limits, +bs: List<&2, Fl.Block>) -> List<&2, Fl.Block>:
  Open.blocks(~limits, Blocks.are_open(bs), bs)

# the blocks of a home, with better codes where one is known
def Home.recode(+bs: List<&2, Fl.Block>) -> List<&2, Fl.Block>:
  Open.recode(Blocks.are_open(bs), bs, Join.room())

def Home.blocks(~limits: Cfg.Limits, +bs: List<&2, Fl.Block>) -> List<&2, Fl.Block>:
  Home.recode(Home.joined(~limits, bs))

# the functions of a home, whose blocks are bs
def Home.funs(~limits: Cfg.Limits, +bs: List<&2, Fl.Block>) -> List<&2, Nt.Fun>:
  Blocks.sel(Home.blocks(~limits, bs))

# the same, for one use of bs: the law of the log speaks of it
def Blocks.funs(~limits: Cfg.Limits, bs: List<&2, Fl.Block>) -> List<&2, Nt.Fun>:
  match bs:
    case Nil{}:
      Home.funs(~limits, Nil{})
    case Con{+b, +rest}:
      Home.funs(~limits, Con{b, rest})
