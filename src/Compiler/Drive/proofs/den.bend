# Drive: what the data of the optimizer mean
# ==========================================
#
# A value of Flow, a symbol, a name, a state and a template each stand for values
# or states of K (../../Code/impl.bend). What they stand for is a function, which
# gives None{} for one that stands for nothing.

import Base
import ../../shared.bend as Cfg
import ../../../Shared/tree.bend as Tr
import ../../../Shared/tree_nat.bend as Tn
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/impl.bend as Nv
import ../../Naive/spec.bend as Sp
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Face/impl.bend as Fc
import ../../Flat/impl.bend as Fa
import ../../Prims/impl.bend as Pm
import ../../Build/impl.bend as Bd
import ../../Build/proofs/whole.bend as Bw
import ../impl.bend as Dr

# Constructors of K
# -----------------

# the pairs of the list xs, which end with the label ()
def K.row(xs: Cd.Val) -> Cd.Val:
  match xs:
    case Cd.Val.con{a, b}:
      Cd.Val.tup{Bk.Quan.Q1{}, a, K.row(b)}
    case _:
      Cd.Val.lab{Pg.Program.name.unit()}

# the constructor k with the fields xs
def K.ctor(k: List<&2, Word(8n)>, xs: Cd.Val) -> Cd.Val:
  Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{k}, K.row(xs)}

def K.one(a: Cd.Val) -> Cd.Val:
  Cd.Val.con{a, Cd.Val.nil{}}

def K.bool(b: Bool) -> Cd.Val:
  K.ctor(Nt.Name.bool(b), Cd.Val.nil{})

def K.nat(n: Nat) -> Cd.Val:
  match n:
    case 0n:
      K.ctor(Nt.Name.zero(), Cd.Val.nil{})
    case 1n+p:
      K.ctor(Nt.Name.succ(), K.one(K.nat(p)))

def K.word(n: Nat, w: Word(n)) -> Cd.Val:
  match n w:
    case 0n _:
      K.ctor(Pg.Program.name.wnil(), Cd.Val.nil{})
    case 1n+p WCon{b, w2}:
      K.ctor(Pg.Program.name.wcon(), Cd.Val.con{K.bool(b), K.one(K.word(p, w2))})

def K.u32(x: U32) -> Cd.Val:
  match x:
    case U32{w}:
      K.ctor(Nt.Name.u32(), K.one(K.word(32n, w)))

def K.num(x: Nt.Number) -> Cd.Val:
  match x:
    case Nt.Number.nat{n}:
      K.nat(n)
    case Nt.Number.u32{y}:
      K.u32(y)
    case Nt.Number.word{n, w}:
      K.word(n, w)

# Names
# -----

# what each name of a table stands for, the first name first
def Rho() -> Data:
  List<&2, Maybe<&2, Cd.Val>>

def Rho.at(r: Rho(), i: Nat) -> Maybe<&2, Cd.Val>:
  match r i:
    case Nil{} _:
      None{}
    case Con{v, _} 0n:
      v
    case Con{_, rest} 1n+p:
      Rho.at(rest, p)

def Rho.snoc(r: Rho(), v: Maybe<&2, Cd.Val>) -> Rho():
  match r:
    case Nil{}:
      [v]
    case Con{x, rest}:
      Con{x, Rho.snoc(rest, v)}

def Rho.length(r: Rho()) -> Nat:
  match r:
    case Nil{}:
      0n
    case Con{_, rest}:
      1n+Rho.length(rest)

# Constants
# ---------

def Thunk.den(u: Nat) -> Maybe<&2, Cd.Val>:
  match u:
    case 7n:
      Some{Cd.Val.exp{Cd.Code.stuck{}, Cd.Val.nil{}}}
    case _:
      None{}

# a value that has no cell, and is no function of the optimizer's own
def Imm.den(kd: List<&2, Cd.Def>, v: Fl.Val) -> Maybe<&2, Cd.Val>:
  match v:
    case Fl.Val.lab{k}:
      Some{Cd.Val.lab{k}}
    case Fl.Val.rfl{}:
      Some{Cd.Val.rfl{}}
    case Fl.Val.opq{}:
      Some{Cd.Val.opq{}}
    case Fl.Val.ctor{k, Fl.Val.nil{}}:
      Some{K.ctor(k, Cd.Val.nil{})}
    case Fl.Val.nat{n}:
      Some{K.nat(n)}
    case Fl.Val.u32{x}:
      Some{K.u32(x)}
    case Fl.Val.word{n, w}:
      Some{K.word(n, w)}
    case Fl.Val.fun{Nt.Fn.def{Nt.Side.value{}, k, 0n}, Fl.Val.nil{}}:
      Cd.Val.glo(Cd.Def.find(kd, k))
    case Fl.Val.exp{Nt.Fn.rt{u}, Fl.Val.nil{}}:
      Thunk.den(u)
    case Fl.Val.nil{}:
      Some{Cd.Val.nil{}}
    case _:
      None{}

# Symbols
# -------

def Sym.den(+kd: List<&2, Cd.Def>, +r: Rho(), s: Dr.Sym) -> Maybe<&2, Cd.Val>:
  match s:
    case Dr.Sym.nam{i}:
      Rho.at(r, i)
    case Dr.Sym.imm{v}:
      Imm.den(kd, v)
    case Dr.Sym.con{a, b}:
      Cd.Atom.vals.con(Sym.den(kd, r, a), Sym.den(kd, r, b))

# the list of the values of the symbols ss
def Syms.den(+kd: List<&2, Cd.Def>, +r: Rho(), ss: List<&2, Dr.Sym>) -> Maybe<&2, Cd.Val>:
  match ss:
    case Nil{}:
      Some{Cd.Val.nil{}}
    case Con{s, rest}:
      Cd.Atom.vals.con(Sym.den(kd, r, s), Syms.den(kd, r, rest))

def Maybe.when(ok: Bool, v: Unit -> Maybe<&2, Cd.Val>) -> Maybe<&2, Cd.Val>:
  match ok:
    case True{}:
      v(Unit{})
    case False{}:
      None{}

# the pair of x and y, which are no lists
def Pair.den(q: Bk.Quan, x: Maybe<&2, Cd.Val>, y: Maybe<&2, Cd.Val>) -> Maybe<&2, Cd.Val>:
  match x y:
    case Some{+a} Some{+b}:
      Maybe.when(Bool.and(Ks.Val.is_term(a), Ks.Val.is_term(b)), u => Some{Cd.Val.tup{q, a, b}})
    case _ _:
      None{}

# the pairs of the list xs, which has no lists
def Row.den(xs: Maybe<&2, Cd.Val>) -> Maybe<&2, Cd.Val>:
  match xs:
    case Some{+ys}:
      Maybe.when(Ks.Val.are_terms(ys), u => Some{K.row(ys)})
    case None{}:
      None{}

# the constructor k with the fields xs
def Ctor.den(k: List<&2, Word(8n)>, xs: Maybe<&2, Cd.Val>) -> Maybe<&2, Cd.Val>:
  match xs:
    case Some{+ys}:
      Maybe.when(Ks.Val.are_terms(ys), u => Some{K.ctor(k, ys)})
    case None{}:
      None{}

def Val.map(v: Maybe<&2, Cd.Val>, f: Cd.Val -> Cd.Val) -> Maybe<&2, Cd.Val>:
  match v:
    case Some{x}:
      Some{f(x)}
    case None{}:
      None{}

# the value that a node says how to make; None{} for a node that only says
# something of a value
def Node.den(+kd: List<&2, Cd.Def>, +r: Rho(), nd: Dr.Node) -> Maybe<&2, Cd.Val>:
  match nd:
    case Dr.Node.tup{q, a, b}:
      Pair.den(q, Sym.den(kd, r, a), Sym.den(kd, r, b))
    case Dr.Node.row{Con{a, as}}:
      Row.den(Syms.den(kd, r, Con{a, as}))
    case Dr.Node.ctor{k, as}:
      Ctor.den(k, Syms.den(kd, r, as))
    case Dr.Node.fun{d, f, vs}:
      Val.map(Syms.den(kd, r, vs), xs => Cd.Val.fun{d, f, xs})
    case Dr.Node.pap{k, d, p}:
      Val.map(Sym.den(kd, r, p), xs => Cd.Val.pap{k, d, xs})
    case Dr.Node.exp{f, vs}:
      Val.map(Syms.den(kd, r, vs), xs => Cd.Val.exp{f, xs})
    case _:
      None{}

# Frames
# ------

def Frame.cons(f: Cd.Code, vs: Maybe<&2, Cd.Val>, fs: Maybe<&2, List<&2, Cd.Frame>>) -> Maybe<&2, List<&2, Cd.Frame>>:
  match vs fs:
    case Some{xs} Some{gs}:
      Some{Con{Cd.Frame{f, xs}, gs}}
    case _ _:
      None{}

# the frames fs, then the frames kf
def Frs.den(+kd: List<&2, Cd.Def>, +r: Rho(), fs: List<&2, Dr.Fr>, kf: List<&2, Cd.Frame>) -> Maybe<&2, List<&2, Cd.Frame>>:
  match fs:
    case Nil{}:
      Some{kf}
    case Con{Dr.Fr{f, vs, _}, rest}:
      Frame.cons(f, Syms.den(kd, r, vs), Frs.den(kd, r, rest, kf))

# Templates
# ---------
#
# The names of a template are known once the values are that its block gets: each
# name is one of these values, or its node says how to make it from the names
# before it. gs: what the block gets, the first value first.

def Ent.eval(kd: List<&2, Cd.Def>, e: Dr.Ent, gs: Rho(), r: Rho()) -> Maybe<&2, Cd.Val>:
  match e:
    case Dr.Ent{Some{Fl.Atom.loc{j}}, Dr.Node.any{}, _, _}:
      Rho.at(gs, j)
    case Dr.Ent{None{}, nd, _, _}:
      Node.den(kd, r, nd)
    case _:
      None{}

def Eval.snoc(+kd: List<&2, Cd.Def>, e: Dr.Ent, +gs: Rho(), +r: Rho()) -> Rho():
  Rho.snoc(r, Ent.eval(kd, e, gs, r))

# es: the entries, the last one first
def Ents.eval(+kd: List<&2, Cd.Def>, es: List<&2, Dr.Ent>, +gs: Rho()) -> Rho():
  match es:
    case Nil{}:
      Nil{}
    case Con{e, rest}:
      Eval.snoc(kd, e, gs, Ents.eval(kd, rest, gs))

# whether the value v is stored as its sort says
def Sort.has(so: Dr.Sort, v: Maybe<&2, Fl.Val>) -> Bool:
  match so v:
    case Dr.Sort.data{} Some{x}:
      Fl.Val.is_data(x)
    case Dr.Sort.num{t} Some{x}:
      Fl.Val.is_num(t, x)
    case Dr.Sort.data{} None{}:
      False{}
    case Dr.Sort.num{_} None{}:
      False{}
    case _ _:
      True{}

def Ent.fits(e: Dr.Ent, env: Fl.Val) -> Bool:
  match e:
    case Dr.Ent{Some{Fl.Atom.loc{j}}, _, so, _}:
      Sort.has(so, Fl.Val.at(env, j))
    case _:
      True{}

# whether the values that a block gets are of the sorts that its template says
def Ents.fit(es: List<&2, Dr.Ent>, +env: Fl.Val) -> Bool:
  match es:
    case Nil{}:
      True{}
    case Con{e, rest}:
      Bool.and(Ent.fits(e, env), Ents.fit(rest, env))

# the first name is the first value that the block gets
def Ents.hole(es: List<&2, Dr.Ent>) -> Bool:
  match es:
    case Con{Dr.Ent{Some{Fl.Atom.loc{0n}}, Dr.Node.any{}, Dr.Sort.any{}, _}, Nil{}}:
      True{}
    case Con{_, Con{e, rest}}:
      Ents.hole(Con{e, rest})
    case _:
      False{}

# the m entries of es, the last one first; one that es does not have is the empty one
def Ix.list(+es: Tr.Tree<Maybe<&2, Dr.Ent>>, m: Nat) -> List<&2, Dr.Ent>:
  match m:
    case 0n:
      Nil{}
    case 1n+(+p):
      Con{Maybe.default(&2, Dr.Ent, Tn.Tree.nat.get(~Dr.Ent, es, p), Dr.Ent.none()), Ix.list(es, p)}

# the entry e of the name p is right for n values; k: whether the names before it are, for
# the values that it leaves
def Ent.right(e: Maybe<&2, Dr.Ent>, +es: Tr.Tree<Maybe<&2, Dr.Ent>>, +p: Nat, +n: Nat, k: Nat -> Bool) -> Bool:
  match e:
    case Some{Dr.Ent{Some{Fl.Atom.loc{+j}}, Dr.Node.any{}, _, None{}}}:
      Bool.and(Nat.is_eq(n, 1n+j), k(j))
    case Some{Dr.Ent{None{}, nd, +so, None{}}}:
      Bool.and(Dr.Sort.is_eq(so, Dr.Node.sort(nd, so, Dr.Tab{es, p, n})), k(n))
    case _:
      False{}

# es has m names for n values, each value once and in their order; a name that is no
# value of the block is not built, and its sort is the one that its node has
def Ents.are_right(+es: Tr.Tree<Maybe<&2, Dr.Ent>>, m: Nat, +n: Nat) -> Bool:
  match m:
    case 0n:
      Nat.is_eq(n, 0n)
    case 1n+(+p):
      Ent.right(Tn.Tree.nat.get(~Dr.Ent, es, p), es, p, n, j => Ents.are_right(es, p, j))

# the table t is right for a block that gets the values env; hole: the block does
# not know the first one
def Tab.fits(hole: Bool, t: Dr.Tab, +env: Fl.Val) -> Bool:
  match t:
    case Dr.Tab{+es, +m, +n}:
      Bool.and(Bool.or(Bool.not(hole), Ents.hole(Ix.list(es, m))), Bool.and(Ents.are_right(es, m, n), Bool.and(Nat.is_eq(n, Fl.Val.length(env)), Ents.fit(Ix.list(es, m), env))))

def Tab.eval(kd: List<&2, Cd.Def>, t: Dr.Tab, gs: Rho()) -> Rho():
  match t:
    case Dr.Tab{es, m, _}:
      Ents.eval(kd, Ix.list(es, m), gs)

# the values of the list v
def Rho.of(v: Cd.Val) -> Rho():
  match v:
    case Cd.Val.con{a, b}:
      Con{Some{a}, Rho.of(b)}
    case _:
      Nil{}

# Blocks
# ------

# what a block gets. The blocks of the plain code can get lists (a call's arguments so far
# are one); the optimizer's own get values of terms
type Fit is Data:
  Fit.terms{}
  # w: a frame that waits for a list. ns: what each value is that the block captured, or
  # got from a jump: 0n, the value of a term; 1n+n, a list of more than n values
  Fit.of{w: Bool, ns: List<&2, Nat>}

# the block f has the template t. l: what it gets; g: it ends with a list
type Spec is Data:
  Spec{f: Nt.Fn, t: Dr.Tpl, l: Fit, g: Bool}

# the book, and the templates of the blocks of the program
type Env is Data:
  Env{bk: List<&2, Bk.Def>, ts: List<&2, Spec>}

def Env.book(E: Env) -> List<&2, Bk.Def>:
  match E:
    case Env{bk, _}:
      bk

# the program of K
def Env.defs(E: Env) -> List<&2, Cd.Def>:
  Bw.Book.made(Env.book(E))

def Args.made(d: Maybe<&2, Bk.Def>) -> List<&2, Bool>:
  match d:
    case Some{Bk.Def{_, _, +v, _}}:
      Fc.Def.args(Nv.Term.is_fun(v), v)
    case None{}:
      Nil{}

def Args.of(ds: List<&2, Bk.Def>, k: List<&2, Word(8n)>) -> List<&2, Bool>:
  Args.made(Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)))

# what is known of the def d of the book ds, as Build computes it
def Info.made(~limits: Cfg.Limits, d: Maybe<&2, Bk.Def>, +ds: List<&2, Bk.Def>) -> Maybe<&2, Fc.Info>:
  match d:
    case Some{+d0}:
      Some{Fc.Def.info(~limits, d0, u => Bd.Def.code(Bw.Book.found(ds), Nv.Sigs.of(ds), d0), Pm.Prims.at(Bd.Defs.of(ds), Bd.Def.name(d0)))}
    case None{}:
      None{}

# what is known of the def k of the book ds
def Info.of(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, k: List<&2, Word(8n)>) -> Maybe<&2, Fc.Info>:
  Info.made(~limits, Nm.Trie.get(Bk.Def, k, Bd.Defs.of(ds)), ds)

def Spec.find.if(hit: Bool, t: Dr.Tpl, rest: Unit -> Maybe<&2, Dr.Tpl>) -> Maybe<&2, Dr.Tpl>:
  match hit:
    case True{}:
      Some{t}
    case False{}:
      rest(Unit{})

def Spec.find(ts: List<&2, Spec>, +f: Nt.Fn) -> Maybe<&2, Dr.Tpl>:
  match ts:
    case Nil{}:
      None{}
    case Con{Spec{g, t, _, _}, rest}:
      Spec.find.if(Nt.Fn.is_eq(g, f), t, u => Spec.find(rest, f))

def Value.tpl.of(d: Maybe<&2, Bool>, k: List<&2, Word(8n)>, u: Nat, ds: List<&2, Bool>) -> Maybe<&2, Dr.Tpl>:
  match d:
    case Some{e}:
      Some{Dr.Def.part(k, e, u, ds)}
    case None{}:
      None{}

# the function that the def k of the arguments ds is on the first u of them
def Value.tpl(+ds: List<&2, Bool>, k: List<&2, Word(8n)>, +u: Nat) -> Maybe<&2, Dr.Tpl>:
  Value.tpl.of(List.get(&2, Bool, ds, u), k, u, ds)

# the def k on a list of its first arguments, which the block gets as one value; d:
# the next one is dead
def Tree.fun(k: List<&2, Word(8n)>, +d: Bool) -> Dr.Tpl:
  Dr.Tpl{Fl.Way.fun{d}, Dr.Body.pap{k, d, Dr.Sym.nam{1n}}, Dr.Tab.args(2n), False{}}

# ds: the arguments of k, none when it is no function
def Tree.tpl(ds: List<&2, Bool>, k: List<&2, Word(8n)>, u: Nat) -> Maybe<&2, Dr.Tpl>:
  match ds u:
    case Con{_, _} 1n:
      Some{Tree.fun(k, False{})}
    case Con{_, _} 2n:
      Some{Tree.fun(k, True{})}
    case _ _:
      None{}

# a frame of the runtime that has one value: the frame of the code f
def Rt.frame(f: Cd.Code) -> Maybe<&2, Dr.Tpl>:
  Some{Dr.Tpl{Fl.Way.frame{}, Dr.Body.frs{[Dr.Fr{f, [Dr.Sym.nam{1n}], Dr.Mark.one{}}]}, Dr.Tab.args(2n), False{}}}

# the blocks of the runtime (Fl.Rt.blocks)
def Rt.tpl(u: Nat) -> Maybe<&2, Dr.Tpl>:
  match u:
    case 7n:
      Some{Dr.Tpl{Fl.Way.exp{}, Dr.Body.go{Cd.Code.stuck{}, Nil{}, Nil{}, 0n}, Dr.Tab.args(0n), False{}}}
    case 32n:
      Rt.frame(Cd.Code.pair_a(Bk.Quan.Q1{}))
    case 33n:
      Rt.frame(Cd.Code.pair_b(Bk.Quan.Q1{}))
    case 34n:
      Rt.frame(Cd.Code.pair_a(Bk.Quan.Q2{}))
    case 35n:
      Rt.frame(Cd.Code.pair_b(Bk.Quan.Q2{}))
    case 36n:
      Rt.frame(Cd.Code.pair_b(Bk.Quan.Q0{}))
    case 37n:
      Rt.frame(Cd.Code.apply{False{}, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}})
    case 38n:
      Rt.frame(Cd.Code.apply{True{}, Cd.Atom.loc{1n}, Cd.Atom.loc{0n}})
    case 39n:
      Rt.frame(Cd.Code.app{False{}, Cd.Atom.loc{0n}, Cd.Atom.loc{1n}})
    case _:
      None{}

def Tpl.or(t: Maybe<&2, Dr.Tpl>, other: Unit -> Maybe<&2, Dr.Tpl>) -> Maybe<&2, Dr.Tpl>:
  match t:
    case Some{t0}:
      Some{t0}
    case None{}:
      other(Unit{})

# the template of the block f
def Spec.at(E: Env, f: Nt.Fn) -> Maybe<&2, Dr.Tpl>:
  match E f:
    # after the runtime's blocks come those that start the program
    case Env{_, ts} Nt.Fn.rt{+u}:
      Tpl.or(Rt.tpl(u), z => Spec.find(ts, Nt.Fn.rt{u}))
    case Env{bk, ts} Nt.Fn.def{Nt.Side.value{}, +k, +u}:
      Tpl.or(Value.tpl(Args.of(bk, k), k, u), z => Spec.find(ts, Nt.Fn.def{Nt.Side.value{}, k, u}))
    case Env{bk, ts} Nt.Fn.def{Nt.Side.tree{}, +k, +u}:
      Tpl.or(Tree.tpl(Args.of(bk, k), k, u), z => Spec.find(ts, Nt.Fn.def{Nt.Side.tree{}, k, u}))
    case Env{_, ts} Nt.Fn.def{Nt.Side.call{}, k, u}:
      Spec.find(ts, Nt.Fn.def{Nt.Side.call{}, k, u})

# Values of Flow
# --------------

# the values ys as a cell of Flow holds them: a word for each, and their own words
def Held.size(ys: Cd.Val) -> Nat:
  match ys:
    case Cd.Val.con{a, b}:
      1n+Nat.add(Sp.Val.words(a, False{}), Held.size(b))
    case ys0:
      Sp.Val.words(ys0, True{})

# the value v, which has as many words as a cell of Flow with the values ys
def Holds.den(v: Maybe<&2, Cd.Val>, ys: Cd.Val) -> Maybe<&2, Cd.Val>:
  match v:
    case Some{+x}:
      Maybe.when(Nat.is_le(Sp.Cell.words(Held.size(ys)), Sp.Val.words(x, False{})), u => Some{x})
    case None{}:
      None{}

def Specs.gets.if(hit: Bool, l: Fit, rest: Unit -> Fit) -> Fit:
  match hit:
    case True{}:
      l
    case False{}:
      rest(Unit{})

def Specs.gets(ts: List<&2, Spec>, +f: Nt.Fn) -> Fit:
  match ts:
    case Nil{}:
      Fit.terms{}
    case Con{Spec{g, _, l, _}, rest}:
      Specs.gets.if(Nt.Fn.is_eq(g, f), l, u => Specs.gets(rest, f))

# what the runtime's block u gets (Rt.tpl): the frames that call a function hold the list
# of the arguments that are left
def Rt.gets(u: Nat) -> Fit:
  match u:
    case 37n:
      Fit.of{False{}, [1n]}
    case 38n:
      Fit.of{False{}, [1n]}
    case _:
      Fit.terms{}

def Rt.gets.or(t: Maybe<&2, Dr.Tpl>, u: Nat, other: Unit -> Fit) -> Fit:
  match t:
    case Some{_}:
      Rt.gets(u)
    case None{}:
      other(Unit{})

# what the block f gets
def Fn.gets(E: Env, f: Nt.Fn) -> Fit:
  match E f:
    case Env{_, ts} Nt.Fn.rt{+u}:
      Rt.gets.or(Rt.tpl(u), u, z => Specs.gets(ts, Nt.Fn.rt{u}))
    # the first arguments of a def, each one alone
    case _ Nt.Fn.def{Nt.Side.value{}, _, _}:
      Fit.terms{}
    case Env{_, ts} Nt.Fn.def{Nt.Side.call{}, k, u}:
      Specs.gets(ts, Nt.Fn.def{Nt.Side.call{}, k, u})
    case Env{_, ts} Nt.Fn.def{Nt.Side.tree{}, k, u}:
      Specs.gets(ts, Nt.Fn.def{Nt.Side.tree{}, k, u})

# the list v has n values or more, all of terms
def Val.is_long(n: Nat, v: Cd.Val) -> Bool:
  match n v:
    case 0n v0:
      Ks.Val.are_terms(v0)
    case 1n+p Cd.Val.con{a, b}:
      Bool.and(Ks.Val.is_term(a), Val.is_long(p, b))
    case 1n+_ _:
      False{}

# the value v is what n says of it (Fit.of)
def Val.fits(n: Nat, v: Cd.Val) -> Bool:
  match n:
    case 0n:
      Ks.Val.is_term(v)
    case 1n+p:
      Val.is_long(1n+p, v)

def Vals.fit.of(ns: List<&2, Nat>, ys: Cd.Val) -> Bool:
  match ns ys:
    case Nil{} Cd.Val.nil{}:
      True{}
    case Con{n, rest} Cd.Val.con{a, b}:
      Bool.and(Val.fits(n, a), Vals.fit.of(rest, b))
    case _ _:
      False{}

def Vals.fit(l: Fit, ys: Cd.Val) -> Bool:
  match l:
    case Fit.terms{}:
      Ks.Val.are_terms(ys)
    case Fit.of{_, ns}:
      Vals.fit.of(ns, ys)

# what a value is that a frame gives or waits for: a list with a value (w), or a term
def Fit.sort(w: Bool) -> Nat:
  match w:
    case True{}:
      1n
    case False{}:
      0n

# the frame waits for a list
def Fit.waits(l: Fit) -> Bool:
  match l:
    case Fit.terms{}:
      False{}
    case Fit.of{w, _}:
      w

# all values that a block of the way w starts with: the argument of a function, or what a
# frame waited for, comes before those that it captured
def Fit.start(l: Fit, w: Fl.Way) -> Fit:
  match l w:
    case Fit.terms{} _:
      Fit.terms{}
    case Fit.of{_, ns} Fl.Way.fun{_}:
      Fit.of{False{}, Con{0n, ns}}
    case Fit.of{w0, ns} Fl.Way.frame{}:
      Fit.of{False{}, Con{Fit.sort(w0), ns}}
    case Fit.of{w0, ns} _:
      Fit.of{w0, ns}

def Fun.den.body(b: Dr.Body, +kd: List<&2, Cd.Def>, r: Rho(), d: Bool) -> Maybe<&2, Cd.Val>:
  match b:
    case Dr.Body.fun{f, vs}:
      Val.map(Syms.den(kd, r, vs), xs => Cd.Val.fun{d, f, xs})
    case Dr.Body.pap{k, e, p}:
      Val.map(Sym.den(kd, r, p), xs => Cd.Val.pap{k, e, xs})
    case _:
      None{}

def Exp.den.body(b: Dr.Body, +kd: List<&2, Cd.Def>, r: Rho()) -> Maybe<&2, Cd.Val>:
  match b:
    case Dr.Body.go{f, vs, Nil{}, _}:
      Val.map(Syms.den(kd, r, vs), xs => Cd.Val.exp{f, xs})
    case _:
      None{}

# the dead flag of a body that says it
def Body.takes(b: Dr.Body, d: Bool) -> Bool:
  match b:
    case Dr.Body.pap{_, e, _}:
      Nt.Bool.is_eq(e, d)
    case _:
      True{}

# the function whose block has the template t, with the values vs, which are the
# list xs in K; l: what the block gets
def Fun.den(t: Maybe<&2, Dr.Tpl>, +kd: List<&2, Cd.Def>, l: Fit, vs: Fl.Val, xs: Maybe<&2, Cd.Val>) -> Maybe<&2, Cd.Val>:
  match t xs:
    case Some{Dr.Tpl{Fl.Way.fun{+d}, +b, +t2, _}} Some{+ys}:
      Maybe.when(Bool.and(Vals.fit(l, ys), Bool.and(Body.takes(b, d), Tab.fits(True{}, t2, Fl.Val.con{Fl.Val.nil{}, vs}))), u => Holds.den(Fun.den.body(b, kd, Tab.eval(kd, t2, Con{None{}, Rho.of(ys)}), d), ys))
    case _ _:
      None{}

# the thunk
def Exp.den(t: Maybe<&2, Dr.Tpl>, +kd: List<&2, Cd.Def>, l: Fit, vs: Fl.Val, xs: Maybe<&2, Cd.Val>) -> Maybe<&2, Cd.Val>:
  match t xs:
    case Some{Dr.Tpl{Fl.Way.exp{}, b, +t2, _}} Some{+ys}:
      Maybe.when(Bool.and(Vals.fit(l, ys), Tab.fits(False{}, t2, vs)), u => Holds.den(Exp.den.body(b, kd, Tab.eval(kd, t2, Rho.of(ys))), ys))
    case _ _:
      None{}

# the value of K that a value of Flow is. A list is the list of the values
def Val.den(+E: Env, v: Fl.Val) -> Maybe<&2, Cd.Val>:
  match v:
    case Fl.Val.lab{k}:
      Some{Cd.Val.lab{k}}
    case Fl.Val.rfl{}:
      Some{Cd.Val.rfl{}}
    case Fl.Val.opq{}:
      Some{Cd.Val.opq{}}
    case Fl.Val.tup{q, a, b}:
      Pair.den(q, Val.den(E, a), Val.den(E, b))
    case Fl.Val.ctor{k, vs}:
      Ctor.den(k, Val.den(E, vs))
    case Fl.Val.nat{n}:
      Some{K.nat(n)}
    case Fl.Val.u32{x}:
      Some{K.u32(x)}
    case Fl.Val.word{n, w}:
      Some{K.word(n, w)}
    case Fl.Val.odd{_}:
      None{}
    case Fl.Val.fun{+f, +vs}:
      Fun.den(Spec.at(E, f), Env.defs(E), Fn.gets(E, f), vs, Val.den(E, vs))
    case Fl.Val.exp{+f, +vs}:
      Exp.den(Spec.at(E, f), Env.defs(E), Fn.gets(E, f), vs, Val.den(E, vs))
    case Fl.Val.nil{}:
      Some{Cd.Val.nil{}}
    case Fl.Val.con{a, b}:
      Cd.Atom.vals.con(Val.den(E, a), Val.den(E, b))

def Vals.den(v: Maybe<&2, Fl.Val>, E: Env) -> Maybe<&2, Cd.Val>:
  match v:
    case Some{x}:
      Val.den(E, x)
    case None{}:
      None{}

# Frames of Flow
# --------------

def Frame.den.body(b: Dr.Body, kd: List<&2, Cd.Def>, r: Rho(), kf: List<&2, Cd.Frame>) -> Maybe<&2, List<&2, Cd.Frame>>:
  match b:
    case Dr.Body.frs{fs}:
      Frs.den(kd, r, fs, kf)
    case _:
      None{}

def Frame.when(ok: Bool, v: Unit -> Maybe<&2, List<&2, Cd.Frame>>) -> Maybe<&2, List<&2, Cd.Frame>>:
  match ok:
    case True{}:
      v(Unit{})
    case False{}:
      None{}

# the same: the frames fs that come before kf hold as many words as the values ys
def Holds.frames(fs: Maybe<&2, List<&2, Cd.Frame>>, ys: Cd.Val, kf: List<&2, Cd.Frame>) -> Maybe<&2, List<&2, Cd.Frame>>:
  match fs:
    case Some{+gs}:
      Frame.when(Nat.is_le(2n+Nat.add(Held.size(ys), Sp.Frames.words(kf)), Sp.Frames.words(gs)), u => Some{gs})
    case None{}:
      None{}

# the frames of the block t with the values vs, then the frames kf
def Frame.den(t: Maybe<&2, Dr.Tpl>, +kd: List<&2, Cd.Def>, l: Fit, vs: Fl.Val, xs: Maybe<&2, Cd.Val>, kf: Maybe<&2, List<&2, Cd.Frame>>) -> Maybe<&2, List<&2, Cd.Frame>>:
  match t xs kf:
    case Some{Dr.Tpl{Fl.Way.frame{}, b, +t2, _}} Some{+ys} Some{+gs}:
      Frame.when(Bool.and(Vals.fit(l, ys), Tab.fits(True{}, t2, Fl.Val.con{Fl.Val.nil{}, vs})), u => Holds.frames(Frame.den.body(b, kd, Tab.eval(kd, t2, Con{None{}, Rho.of(ys)}), gs), ys, gs))
    case _ _ _:
      None{}

def Stack.den(+E: Env, fs: List<&2, Fl.Frame>) -> Maybe<&2, List<&2, Cd.Frame>>:
  match fs:
    case Nil{}:
      Some{Nil{}}
    case Con{Fl.Frame{+f, +vs}, rest}:
      Frame.den(Spec.at(E, f), Env.defs(E), Fn.gets(E, f), vs, Val.den(E, vs), Stack.den(E, rest))

# What a frame waits for
# ----------------------

# the values of the list v
def Val.count(v: Cd.Val) -> Nat:
  match v:
    case Cd.Val.con{_, b}:
      1n+Val.count(b)
    case _:
      0n

# the first of the frames fs waits for a list
def Top.waits(fs: List<&2, Cd.Frame>) -> Bool:
  match fs:
    case Con{Cd.Frame{f, vs}, _}:
      Dr.List.waits(f, Val.count(vs))
    case Nil{}:
      False{}

# the same of the frames m, if there are any
def Tops.waits(m: Maybe<&2, List<&2, Cd.Frame>>) -> Bool:
  match m:
    case Some{fs}:
      Top.waits(fs)
    case None{}:
      False{}

# Places of a run of K
# --------------------
#
# A place is what comes next: a state, or an end.

def Step.map(v: Maybe<&2, Cd.Val>, f: Cd.Val -> Cd.Step) -> Maybe<&2, Cd.Step>:
  match v:
    case Some{x}:
      Some{f(x)}
    case None{}:
      None{}

def Step.map2(v: Maybe<&2, Cd.Val>, w: Maybe<&2, Cd.Val>, f: Cd.Val -> Cd.Val -> Cd.Step) -> Maybe<&2, Cd.Step>:
  match v w:
    case Some{x} Some{y}:
      Some{f(x, y)}
    case _ _:
      None{}

def Frames.then(fs: Maybe<&2, List<&2, Cd.Frame>>, f: List<&2, Cd.Frame> -> Maybe<&2, Cd.Step>) -> Maybe<&2, Cd.Step>:
  match fs:
    case Some{gs}:
      f(gs)
    case None{}:
      None{}

# r, on the frames kf
def Run.pos(r: Dr.Run, +kd: List<&2, Cd.Def>, +p: Rho(), +kf: List<&2, Cd.Frame>) -> Maybe<&2, Cd.Step>:
  match r:
    case Dr.Run.code{c, e}:
      Step.map(Syms.den(kd, p, e), xs => Cd.Step.next{Cd.State{c, xs, kf}})
    case Dr.Run.val{x}:
      Step.map(Sym.den(kd, p, x), v => Cd.Step.ret(v, kf))
    case Dr.Run.app{d, f, x}:
      Step.map2(Sym.den(kd, p, f), Sym.den(kd, p, x), g => y => Cd.Step.app(kd, d, g, y, kf))
    case Dr.Run.args{+k, l}:
      Step.map(Sym.den(kd, p, l), xs => Cd.Step.call(Cd.Def.find(kd, k), xs, kf))

# the state s, whose names stand for p, on the frames kf
def St.pos(s: Dr.St, +kd: List<&2, Cd.Def>, +p: Rho(), kf: List<&2, Cd.Frame>) -> Maybe<&2, Cd.Step>:
  match s:
    case Dr.St{r, fs, _, _}:
      Frames.then(Frs.den(kd, p, fs, kf), +gs => Run.pos(r, kd, p, gs))

# a block of the body b, whose names stand for p: the first name is the value that
# the block gets. It gives the value to a frame: no block starts where K has ended
def Body.pos(b: Dr.Body, +kd: List<&2, Cd.Def>, +p: Rho(), +kf: List<&2, Cd.Frame>) -> Maybe<&2, Cd.Step>:
  match b:
    case Dr.Body.fun{f, vs}:
      Step.map2(Syms.den(kd, p, vs), Rho.at(p, 0n), xs => x => Cd.Step.next{Cd.State{f, Cd.Val.snoc(xs, x), kf}})
    case Dr.Body.pap{+k, d, l}:
      Step.map2(Sym.den(kd, p, l), Rho.at(p, 0n), xs => x => Cd.Step.call(Cd.Def.find(kd, k), Cd.Val.append(xs, Cd.Val.con{Cd.Val.lab{Cd.Name.quan(d)}, Cd.Val.con{x, Cd.Val.nil{}}}), kf))
    case Dr.Body.args{+k, l}:
      Step.map(Sym.den(kd, p, l), xs => Cd.Step.call(Cd.Def.find(kd, k), xs, kf))
    case Dr.Body.frs{Con{f, fs}}:
      Frames.then(Frs.den(kd, p, Con{f, fs}, kf), gs => Step.map(Rho.at(p, 0n), x => Cd.Step.ret(x, gs)))
    case Dr.Body.frs{Nil{}}:
      None{}
    case Dr.Body.go{c, e, fs, _}:
      Frames.then(Frs.den(kd, p, fs, kf), gs => Step.map(Syms.den(kd, p, e), xs => Cd.Step.next{Cd.State{c, xs, gs}}))

def Step.when(ok: Bool, v: Unit -> Maybe<&2, Cd.Step>) -> Maybe<&2, Cd.Step>:
  match ok:
    case True{}:
      v(Unit{})
    case False{}:
      None{}

def Tpl.pos.of(ys: Maybe<&2, Cd.Val>, l: Fit, b: Dr.Body, +t: Dr.Tab, +kd: List<&2, Cd.Def>, env: Fl.Val, +kf: List<&2, Cd.Frame>) -> Maybe<&2, Cd.Step>:
  match ys:
    case Some{+xs}:
      Step.when(Bool.and(Vals.fit(l, xs), Tab.fits(False{}, t, env)), u => Body.pos(b, kd, Tab.eval(kd, t, Rho.of(xs)), kf))
    case None{}:
      None{}

# the place where a block of the template t starts, with the values env; l: what it gets
def Tpl.pos.if(l: Fit, t: Dr.Tpl, +E: Env, +env: Fl.Val, kf: List<&2, Cd.Frame>) -> Maybe<&2, Cd.Step>:
  match t:
    case Dr.Tpl{w, b, t2, _}:
      Tpl.pos.of(Val.den(E, env), Fit.start(l, w), b, t2, Env.defs(E), env, kf)

# the same for a block of the optimizer
def Tpl.pos(t: Dr.Tpl, +E: Env, +env: Fl.Val, kf: List<&2, Cd.Frame>) -> Maybe<&2, Cd.Step>:
  Tpl.pos.if(Fit.terms{}, t, E, env, kf)

# Memory
# ------

def Maybe.words(v: Maybe<&2, Cd.Val>, in: Bool) -> Nat:
  match v:
    case Some{x}:
      Sp.Val.words(x, in)
    case None{}:
      0n

def Frames.words(fs: Maybe<&2, List<&2, Cd.Frame>>) -> Nat:
  match fs:
    case Some{gs}:
      Sp.Frames.words(gs)
    case None{}:
      0n

# the words of K at the place where a block of the body b starts: those of the
# environment of a code, and of the frames. For Body.go, only the values that the
# block gets count, each one once: the code's environment can have one many times
def Body.words(b: Dr.Body, w: Fl.Way, t: Dr.Tab, +kd: List<&2, Cd.Def>, +p: Rho(), +kf: List<&2, Cd.Frame>) -> Nat:
  match b:
    case Dr.Body.fun{_, vs}:
      Nat.add(Maybe.words(Syms.den(kd, p, Dr.Syms.snoc(vs, Dr.Sym.nam{0n})), True{}), Sp.Frames.words(kf))
    case Dr.Body.pap{_, d, l}:
      Nat.add(Maybe.words(Syms.den(kd, p, [Dr.Args.snoc(l, d, Dr.Sym.nam{0n})]), True{}), Sp.Frames.words(kf))
    case Dr.Body.args{_, l}:
      Nat.add(Maybe.words(Syms.den(kd, p, [l]), True{}), Sp.Frames.words(kf))
    case Dr.Body.frs{fs}:
      Nat.add(Maybe.words(Rho.at(p, 0n), False{}), Frames.words(Frs.den(kd, p, fs, kf)))
    case Dr.Body.go{_, _, fs, n}:
      Nat.add(Maybe.words(Syms.den(kd, p, Dr.Tab.first(t, w, n)), True{}), Frames.words(Frs.den(kd, p, fs, kf)))

def Tpl.words.of(ys: Maybe<&2, Cd.Val>, w: Fl.Way, b: Dr.Body, +t: Dr.Tab, +kd: List<&2, Cd.Def>, kf: List<&2, Cd.Frame>) -> Nat:
  match ys:
    case Some{xs}:
      Body.words(b, w, t, kd, Tab.eval(kd, t, Rho.of(xs)), kf)
    case None{}:
      0n

# the same for a block of the template t, with the values env
def Tpl.words(t: Dr.Tpl, +E: Env, env: Fl.Val, kf: List<&2, Cd.Frame>) -> Nat:
  match t:
    case Dr.Tpl{w, b, t2, _}:
      Tpl.words.of(Val.den(E, env), w, b, t2, Env.defs(E), kf)
