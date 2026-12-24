import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Program/impl.bend as Pg
import ../Names/impl.bend as Nm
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
  [Sd.Byte.from_u32(65), Sd.Byte.from_u32(78), Sd.Byte.from_u32(111), Sd.Byte.from_u32(100), Sd.Byte.from_u32(101)]

def Tree.of(k: List<&2, Word(8n)>, r: Nat) -> Tree:
  match r:
    case 1n:
      Tree.if(Nm.Name.same(k, Name.leaf()), Tree.leaf{})
    case 2n:
      Tree.if(Nm.Name.same(k, Name.node()), Tree.node{})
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
  Tree.or(Tree.if(Nm.Name.same(k, Name.leaf()), Tree.leaf{}), Tree.if(Nm.Name.same(k, Name.node()), Tree.node{}))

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
    Nt.Exp.imm{Nt.Wd.ptr{Nt.Cell.ctor{Name.leaf(), 1n}, True{}, 0n}}, Nt.Exp.imm{Nt.Wd.ptr{Nt.Cell.ctor{Name.node(), 2n}, True{}, 0n}}}, e)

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

# c, after the number in the local l: a Nat that no word holds is a term that no
# memory holds
def Prim.ins(grows: Bool, l: Nat, c: Nt.Ins) -> Nt.Ins:
  match grows:
    case True{}:
      Nt.Ins.if{Nt.Test.none{}, Nt.Exp.loc{l}, Exp.any(), Nt.Ins.ret{Nt.Exp.imm{Nt.Status.memory()}}, c}
    case False{}:
      c

# the constructor k of the words es
def Ctor.ins(t: Tree, +k: List<&2, Word(8n)>, es: List<&2, Nt.Exp>, c: Nt.Ins) -> Nt.Ins:
  match t:
    case Tree.node{}:
      Nt.Ins.call{Rt.node(), es, c}
    case _:
      Ctor.special(Nt.Special.of(k), k, es, c)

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
      Bool.not(Nm.Name.same(i, j))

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

# the instructions of c, with the environment env, the frame k and n locals
def Code.gen(c: Fl.Code, +env: Env, +k: Nt.Exp, +n: Nat) -> Gen:
  match c:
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
      Nm.Name.same(j, k)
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
      Nm.Name.same(j, k) && Atoms.same(as, bs)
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
      Atom.same(a, b) && (Nm.Name.same(j, k) && (Nat.is_eq(m, n) && (Code.same(h, h2) && (Code.same(o, o2) && Code.same(e, e2)))))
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

type Walk is Data:
  Walk.size{}
  Walk.get{}
  Walk.set{}
  Walk.new{}
  Walk.none{}

def Block.has(b: Maybe<&2, Fl.Block>, f: Nt.Fn, w: Fl.Way, n: Nat, c: Fl.Code) -> Bool:
  match b:
    case Some{b0}:
      Block.same(b0, f, w, n, c)
    case None{}:
      False{}

def Blocks.has(bs: List<&2, Fl.Block>, u: Nat, f: Nt.Fn, w: Fl.Way, n: Nat, c: Fl.Code) -> Bool:
  Block.has(List.get(&2, Fl.Block, bs, u), f, w, n, c)

# whether bs are the blocks of a function of this kind; h: their home
def Walk.is(t: Walk, +h: Nt.Home, +bs: List<&2, Fl.Block>) -> Bool:
  match t:
    case Walk.none{}:
      False{}
    case Walk.size{}:
      Blocks.has(bs, 0n, Nt.Home.fn(h, 0n), Fl.Way.run{}, 2n, Code.size(Nt.Home.fn(h, 0n), Nt.Home.fn(h, 1n))) &&
        Blocks.has(bs, 1n, Nt.Home.fn(h, 1n), Fl.Way.frame{}, 3n, Code.sized(Nt.Home.fn(h, 2n)))
    case Walk.get{}:
      Blocks.has(bs, 1n, Nt.Home.fn(h, 1n), Fl.Way.run{}, 5n, Code.get(Nt.Home.fn(h, 1n), Nt.Home.fn(h, 3n), Nt.Home.fn(h, 4n))) &&
        (Blocks.has(bs, 3n, Nt.Home.fn(h, 3n), Fl.Way.frame{}, 3n, Code.back(True{})) && Blocks.has(bs, 4n, Nt.Home.fn(h, 4n), Fl.Way.frame{}, 3n, Code.back(False{})))
    case Walk.set{}:
      Blocks.has(bs, 1n, Nt.Home.fn(h, 1n), Fl.Way.run{}, 6n, Code.set(Nt.Home.fn(h, 1n), Nt.Home.fn(h, 3n), Nt.Home.fn(h, 4n))) &&
        (Blocks.has(bs, 3n, Nt.Home.fn(h, 3n), Fl.Way.frame{}, 3n, Code.back(True{})) && Blocks.has(bs, 4n, Nt.Home.fn(h, 4n), Fl.Way.frame{}, 3n, Code.back(False{})))
    case Walk.new{}:
      Blocks.has(bs, 1n, Nt.Home.fn(h, 1n), Fl.Way.run{}, 3n, Code.new(Nt.Home.fn(h, 1n), Nt.Home.fn(h, 3n))) &&
        (Blocks.has(bs, 3n, Nt.Home.fn(h, 3n), Fl.Way.frame{}, 4n, Fl.Code.push{Nt.Home.fn(h, 5n), [Loc(0n)], Fl.Code.jump{Nt.Home.fn(h, 1n), [Loc(3n), Loc(2n), Loc(1n)]}}) &&
          Blocks.has(bs, 5n, Nt.Home.fn(h, 5n), Fl.Way.frame{}, 2n, Fl.Code.op{Fl.Op.ctor{Name.node(), [Loc(1n), Loc(0n)]}, Fl.Code.ret{Loc(2n)}}))

def Walk.or(b: Bool, t: Walk, rest: Unit -> Walk) -> Walk:
  match b:
    case True{}:
      t
    case False{}:
      rest(Unit{})

# the kind that the name of a home promises
def Home.walk(h: Nt.Home) -> Walk:
  match h:
    case Nt.Home.def{Nt.Side.call{}, +k}:
      Walk.or(Nm.Name.same([Sd.Byte.from_u32(65), Sd.Byte.from_u32(114), Sd.Byte.from_u32(114), Sd.Byte.from_u32(97), Sd.Byte.from_u32(121), Sd.Byte.from_u32(46), Sd.Byte.from_u32(115), Sd.Byte.from_u32(105), Sd.Byte.from_u32(122), Sd.Byte.from_u32(101)], k), Walk.size{},
        _ => Walk.or(Nm.Name.same([Sd.Byte.from_u32(65), Sd.Byte.from_u32(114), Sd.Byte.from_u32(114), Sd.Byte.from_u32(97), Sd.Byte.from_u32(121), Sd.Byte.from_u32(46), Sd.Byte.from_u32(103), Sd.Byte.from_u32(101), Sd.Byte.from_u32(116), Sd.Byte.from_u32(46), Sd.Byte.from_u32(103), Sd.Byte.from_u32(111)], k), Walk.get{},
          _ => Walk.or(Nm.Name.same([Sd.Byte.from_u32(65), Sd.Byte.from_u32(114), Sd.Byte.from_u32(114), Sd.Byte.from_u32(97), Sd.Byte.from_u32(121), Sd.Byte.from_u32(46), Sd.Byte.from_u32(115), Sd.Byte.from_u32(119), Sd.Byte.from_u32(97), Sd.Byte.from_u32(112), Sd.Byte.from_u32(46), Sd.Byte.from_u32(103), Sd.Byte.from_u32(111)], k), Walk.set{},
            _ => Walk.or(Nm.Name.same([Sd.Byte.from_u32(65), Sd.Byte.from_u32(114), Sd.Byte.from_u32(114), Sd.Byte.from_u32(97), Sd.Byte.from_u32(121), Sd.Byte.from_u32(46), Sd.Byte.from_u32(110), Sd.Byte.from_u32(101), Sd.Byte.from_u32(119)], k), Walk.new{}, _ => Walk.none{}))))
    case _:
      Walk.none{}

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

# x when a is a flat array of n elements that has the element i, and z says whether i is in the
# first half
def Exp.inside(+a: Nt.Exp, +n: Nt.Exp, +i: Nt.Exp, +z: Nt.Exp, +x: Nt.Exp) -> Nt.Exp:
  Exp.when(Nt.Test.arr{}, a, Exp.any(), Exp.when(Nt.Test.num{Nt.Num.u32{}}, n, Exp.any(), Exp.when(Nt.Test.num{Nt.Num.u32{}}, i, Exp.any(),
    Exp.when(Nt.Test.rel{Nt.Rel.eq{}}, n, Exp.count(a), Exp.when(Test.less(), i, n,
      Nt.Exp.if{Test.less(), i, Nt.Exp.op{Nt.Op.prim{Nt.Prim.u32_shr{}}, n, Exp.any()},
        Exp.when(Nt.Test.exact{Nt.Name.bool(True{}), 0n}, z, Exp.any(), x), Exp.when(Nt.Test.exact{Nt.Name.bool(False{}), 0n}, z, Exp.any(), x)})))))

def Ins.both(a: Nt.Exp, b: Nt.Exp, n: Nat, k: Nt.Exp) -> Nt.Ins:
  Nt.Ins.cell{Nt.Cell.ctor{Name.tuple(), 2n}, [a, b], Ins.give(Nt.Exp.loc{n}, k)}

def Exp.num(e: Nt.Exp) -> Nt.Exp:
  Exp.one(Nt.Op.num{}, e)

# c, but in one step when the array is flat. d is c after one more local. A write
# comes before the read of the old array, so that d has all the room of c
def Walk.fast(t: Walk, c: Nt.Ins, d: Nt.Ins) -> Nt.Ins:
  match t:
    case Walk.none{}:
      c
    case Walk.size{}:
      If(Nt.Test.arr{}, Nt.Exp.loc{1n}, Ins.both(Nt.Exp.loc{1n}, Exp.count(Nt.Exp.loc{1n}), 3n, Nt.Exp.loc{2n}), c)
    case Walk.get{}:
      If(Nt.Test.arr{}, Exp.inside(Nt.Exp.loc{1n}, Nt.Exp.loc{2n}, Nt.Exp.loc{3n}, Nt.Exp.loc{4n}, Nt.Exp.loc{1n}), Nt.Ins.call{Rt.array.get(), [Nt.Exp.loc{1n}, Exp.num(Nt.Exp.loc{3n})], Ins.both(Nt.Exp.loc{1n}, Nt.Exp.loc{6n}, 7n, Nt.Exp.loc{5n})}, c)
    case Walk.set{}:
      If(Nt.Test.arr{}, Exp.inside(Nt.Exp.loc{1n}, Nt.Exp.loc{2n}, Nt.Exp.loc{3n}, Nt.Exp.loc{5n}, Exp.kept(Nt.Exp.loc{4n}, Nt.Exp.loc{1n})), Nt.Ins.call{Rt.array.set(), [Nt.Exp.loc{1n}, Exp.num(Nt.Exp.loc{3n}), Nt.Exp.loc{4n}],
        If(Nt.Test.none{}, Nt.Exp.loc{7n}, d, Nt.Ins.call{Rt.array.get(), [Nt.Exp.loc{1n}, Exp.num(Nt.Exp.loc{3n})], Ins.both(Nt.Exp.loc{7n}, Nt.Exp.loc{8n}, 9n, Nt.Exp.loc{6n})})}, c)
    case Walk.new{}:
      If(Nt.Test.nil{}, Exp.when(Nt.Test.num{Nt.Num.nat{}}, Nt.Exp.loc{1n}, Exp.any(), Exp.when(Test.less(), Nt.Exp.loc{1n}, Exp.nat(23n), Exp.kept(Nt.Exp.loc{2n}, Nt.Exp.imm{Nt.Wd.rfl{}}))), c,
        Nt.Ins.call{Rt.array.new(), [Nt.Exp.loc{1n}, Nt.Exp.loc{2n}], If(Nt.Test.none{}, Nt.Exp.loc{4n}, d, Ins.give(Nt.Exp.loc{4n}, Nt.Exp.loc{3n}))})

# the number of the block that starts it
def Walk.at(t: Walk) -> Nat:
  match t:
    case Walk.size{}:
      0n
    case _:
      1n

def Fun.fast(+t: Walk, b: Fl.Block) -> Nt.Fun:
  match b:
    case Fl.Block{f, _, +n, +c}:
      +env = Env.of(Exp.locs(n, 0n, Nil{}))
      Gen.fun(Gen.or(Code.gen(c, env, Nt.Exp.loc{n}, 1n+n), Code.gen(c, env, Nt.Exp.loc{n}, 2n+n),
        i => j => Walk.fast(t, i, j)), f, 1n+n)

def Funs.fast(t: Walk, b: Maybe<&2, Fl.Block>, u: Nat, fs: List<&2, Nt.Fun>) -> List<&2, Nt.Fun>:
  match b:
    case Some{b0}:
      List.set(&2, Nt.Fun, fs, u, Fun.fast(t, b0))
    case None{}:
      fs

def Funs.of(b: Bool, +t: Walk, +bs: List<&2, Fl.Block>) -> List<&2, Nt.Fun>:
  match b:
    case True{}:
      Funs.fast(t, List.get(&2, Fl.Block, bs, Walk.at(t)), Walk.at(t), Blocks.each(bs))
    case False{}:
      Blocks.each(bs)

def Blocks.home(bs: List<&2, Fl.Block>) -> Nt.Home:
  match bs:
    case Con{Fl.Block{Nt.Fn.def{s, k, _}, _, _, _}, _}:
      Nt.Home.def{s, k}
    case _:
      Nt.Home.rt{}

# whether the first block takes arguments
def Blocks.are_called(bs: List<&2, Fl.Block>) -> Bool:
  match bs:
    case Con{Fl.Block{_, _, 1n+_, _}, _}:
      True{}
    case _:
      False{}

# the functions of a home, whose blocks are bs
def Home.funs(+bs: List<&2, Fl.Block>) -> List<&2, Nt.Fun>:
  +h = Blocks.home(bs)
  +t = Home.walk(h)
  Funs.of(Walk.is(t, h, bs) && Blocks.are_called(bs), t, bs)

# the same, for one use of bs: the law of the log speaks of it
def Blocks.funs(bs: List<&2, Fl.Block>) -> List<&2, Nt.Fun>:
  match bs:
    case Nil{}:
      Home.funs(Nil{})
    case Con{+b, +rest}:
      Home.funs(Con{b, rest})
