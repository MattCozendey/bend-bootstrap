# Drive: what the data of the optimizer mean
# ==========================================
#
# A value of Flow, a symbol, a name, a state and a template each stand for values
# or states of K (../../Code/impl.bend). What they stand for is a function, which
# gives None{} for one that stands for nothing.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Face/impl.bend as Fc
import ../../Flat/impl.bend as Fa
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

def Ds.first(ds: List<&2, Bool>) -> Maybe<&2, Bool>:
  match ds:
    case Con{d, _}:
      Some{d}
    case Nil{}:
      None{}

def Glo.den.of(d: Maybe<&2, Bool>, k: List<&2, Word(8n)>) -> Maybe<&2, Cd.Val>:
  match d:
    case Some{e}:
      Some{Cd.Val.pap{k, e, Cd.Val.nil{}}}
    case None{}:
      None{}

# the def k with no argument
def Glo.den(ns: Nm.Trie<Fc.Info>, +k: List<&2, Word(8n)>) -> Maybe<&2, Cd.Val>:
  Glo.den.of(Ds.first(Fc.Info.args(Nm.Trie.get(Fc.Info, k, ns))), k)

def Thunk.den(u: Nat) -> Maybe<&2, Cd.Val>:
  match u:
    case 7n:
      Some{Cd.Val.exp{Cd.Code.stuck{}, Cd.Val.nil{}}}
    case _:
      None{}

# a value that has no cell, and is no function of the optimizer's own
def Imm.den(ns: Nm.Trie<Fc.Info>, v: Fl.Val) -> Maybe<&2, Cd.Val>:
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
      Glo.den(ns, k)
    case Fl.Val.exp{Nt.Fn.rt{u}, Fl.Val.nil{}}:
      Thunk.den(u)
    case Fl.Val.nil{}:
      Some{Cd.Val.nil{}}
    case _:
      None{}

# Symbols
# -------

def Sym.den(+ns: Nm.Trie<Fc.Info>, +r: Rho(), s: Dr.Sym) -> Maybe<&2, Cd.Val>:
  match s:
    case Dr.Sym.nam{i}:
      Rho.at(r, i)
    case Dr.Sym.imm{v}:
      Imm.den(ns, v)
    case Dr.Sym.con{a, b}:
      Cd.Atom.vals.con(Sym.den(ns, r, a), Sym.den(ns, r, b))

# the list of the values of the symbols ss
def Syms.den(+ns: Nm.Trie<Fc.Info>, +r: Rho(), ss: List<&2, Dr.Sym>) -> Maybe<&2, Cd.Val>:
  match ss:
    case Nil{}:
      Some{Cd.Val.nil{}}
    case Con{s, rest}:
      Cd.Atom.vals.con(Sym.den(ns, r, s), Syms.den(ns, r, rest))

def Val.map(v: Maybe<&2, Cd.Val>, f: Cd.Val -> Cd.Val) -> Maybe<&2, Cd.Val>:
  match v:
    case Some{x}:
      Some{f(x)}
    case None{}:
      None{}

def Val.map2(v: Maybe<&2, Cd.Val>, w: Maybe<&2, Cd.Val>, f: Cd.Val -> Cd.Val -> Cd.Val) -> Maybe<&2, Cd.Val>:
  match v w:
    case Some{x} Some{y}:
      Some{f(x, y)}
    case _ _:
      None{}

# the value that a node says how to make; None{} for a node that only says
# something of a value
def Node.den(+ns: Nm.Trie<Fc.Info>, +r: Rho(), nd: Dr.Node) -> Maybe<&2, Cd.Val>:
  match nd:
    case Dr.Node.tup{q, a, b}:
      Val.map2(Sym.den(ns, r, a), Sym.den(ns, r, b), x => y => Cd.Val.tup{q, x, y})
    case Dr.Node.row{as}:
      Val.map(Syms.den(ns, r, as), xs => K.row(xs))
    case Dr.Node.ctor{k, as}:
      Val.map(Syms.den(ns, r, as), xs => K.ctor(k, xs))
    case Dr.Node.fun{d, f, vs}:
      Val.map(Syms.den(ns, r, vs), xs => Cd.Val.fun{d, f, xs})
    case Dr.Node.pap{k, d, p}:
      Val.map(Sym.den(ns, r, p), xs => Cd.Val.pap{k, d, xs})
    case Dr.Node.exp{f, vs}:
      Val.map(Syms.den(ns, r, vs), xs => Cd.Val.exp{f, xs})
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
def Frs.den(+ns: Nm.Trie<Fc.Info>, +r: Rho(), fs: List<&2, Dr.Fr>, kf: List<&2, Cd.Frame>) -> Maybe<&2, List<&2, Cd.Frame>>:
  match fs:
    case Nil{}:
      Some{kf}
    case Con{Dr.Fr{f, vs, _}, rest}:
      Frame.cons(f, Syms.den(ns, r, vs), Frs.den(ns, r, rest, kf))

# Templates
# ---------
#
# The names of a template are known once the values are that its block gets: each
# name is one of these values, or its node says how to make it from the names
# before it. gs: what the block gets, the first value first.

def Ent.eval(ns: Nm.Trie<Fc.Info>, e: Dr.Ent, gs: Rho(), r: Rho()) -> Maybe<&2, Cd.Val>:
  match e:
    case Dr.Ent{Some{Fl.Atom.loc{j}}, Dr.Node.any{}, _, _}:
      Rho.at(gs, j)
    case Dr.Ent{None{}, nd, _, _}:
      Node.den(ns, r, nd)
    case _:
      None{}

def Eval.snoc(+ns: Nm.Trie<Fc.Info>, e: Dr.Ent, +gs: Rho(), +r: Rho()) -> Rho():
  Rho.snoc(r, Ent.eval(ns, e, gs, r))

# es: the entries, the last one first
def Ents.eval(+ns: Nm.Trie<Fc.Info>, es: List<&2, Dr.Ent>, +gs: Rho()) -> Rho():
  match es:
    case Nil{}:
      Nil{}
    case Con{e, rest}:
      Eval.snoc(ns, e, gs, Ents.eval(ns, rest, gs))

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

# the table t is right for a block that gets the values env; hole: the block does
# not know the first one
def Tab.fits(hole: Bool, t: Dr.Tab, +env: Fl.Val) -> Bool:
  match t:
    case Dr.Tab{+es, m, n}:
      Bool.and(Bool.or(Bool.not(hole), Ents.hole(es)), Bool.and(Nat.is_eq(m, List.length(&2, Dr.Ent, es)), Bool.and(Nat.is_eq(n, Fl.Val.length(env)), Ents.fit(es, env))))

def Tab.eval(ns: Nm.Trie<Fc.Info>, t: Dr.Tab, gs: Rho()) -> Rho():
  match t:
    case Dr.Tab{es, _, _}:
      Ents.eval(ns, es, gs)

# the values of the list v
def Rho.of(v: Cd.Val) -> Rho():
  match v:
    case Cd.Val.con{a, b}:
      Con{Some{a}, Rho.of(b)}
    case _:
      Nil{}

# Blocks
# ------

# the block f has the template t
type Spec is Data:
  Spec{f: Nt.Fn, t: Dr.Tpl}

# what is known of the defs, and the templates that the optimizer made
type Env is Data:
  Env{ns: Nm.Trie<Fc.Info>, ts: List<&2, Spec>}

def Env.infos(E: Env) -> Nm.Trie<Fc.Info>:
  match E:
    case Env{ns, _}:
      ns

def Env.specs(E: Env) -> List<&2, Spec>:
  match E:
    case Env{_, ts}:
      ts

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
    case Con{Spec{g, t}, rest}:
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

def Tree.tpl(k: List<&2, Word(8n)>, u: Nat) -> Maybe<&2, Dr.Tpl>:
  match u:
    case 1n:
      Some{Tree.fun(k, False{})}
    case 2n:
      Some{Tree.fun(k, True{})}
    case _:
      None{}

# a frame of the runtime that has one value: the frame of the code f
def Rt.frame(f: Cd.Code) -> Maybe<&2, Dr.Tpl>:
  Some{Dr.Tpl{Fl.Way.frame{}, Dr.Body.frs{[Dr.Fr{f, [Dr.Sym.nam{1n}], Dr.Mark.one{}}]}, Dr.Tab.args(2n), False{}}}

# the blocks of the runtime (Fl.Rt.blocks)
def Rt.tpl(u: Nat) -> Maybe<&2, Dr.Tpl>:
  match u:
    case 7n:
      Some{Dr.Tpl{Fl.Way.exp{}, Dr.Body.go{Cd.Code.stuck{}, Nil{}, Nil{}}, Dr.Tab.args(0n), False{}}}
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
    case Env{_, _} Nt.Fn.rt{u}:
      Rt.tpl(u)
    case Env{ns, ts} Nt.Fn.def{Nt.Side.value{}, +k, +u}:
      Tpl.or(Value.tpl(Fc.Info.args(Nm.Trie.get(Fc.Info, k, ns)), k, u), z => Spec.find(ts, Nt.Fn.def{Nt.Side.value{}, k, u}))
    case Env{_, ts} Nt.Fn.def{Nt.Side.tree{}, +k, +u}:
      Tpl.or(Tree.tpl(k, u), z => Spec.find(ts, Nt.Fn.def{Nt.Side.tree{}, k, u}))
    case Env{_, ts} Nt.Fn.def{Nt.Side.call{}, k, u}:
      Spec.find(ts, Nt.Fn.def{Nt.Side.call{}, k, u})

# Values of Flow
# --------------

def Fun.den.body(b: Dr.Body, +ns: Nm.Trie<Fc.Info>, r: Rho(), d: Bool) -> Maybe<&2, Cd.Val>:
  match b:
    case Dr.Body.fun{f, vs}:
      Val.map(Syms.den(ns, r, vs), xs => Cd.Val.fun{d, f, xs})
    case Dr.Body.pap{k, e, p}:
      Val.map(Sym.den(ns, r, p), xs => Cd.Val.pap{k, e, xs})
    case _:
      None{}

def Exp.den.body(b: Dr.Body, +ns: Nm.Trie<Fc.Info>, r: Rho()) -> Maybe<&2, Cd.Val>:
  match b:
    case Dr.Body.go{f, vs, Nil{}}:
      Val.map(Syms.den(ns, r, vs), xs => Cd.Val.exp{f, xs})
    case _:
      None{}

def Maybe.when(ok: Bool, v: Unit -> Maybe<&2, Cd.Val>) -> Maybe<&2, Cd.Val>:
  match ok:
    case True{}:
      v(Unit{})
    case False{}:
      None{}

# the dead flag of a body that says it
def Body.takes(b: Dr.Body, d: Bool) -> Bool:
  match b:
    case Dr.Body.pap{_, e, _}:
      Nt.Bool.is_eq(e, d)
    case _:
      True{}

# the function whose block has the template t, with the values vs, which are the
# list xs in K
def Fun.den(t: Maybe<&2, Dr.Tpl>, +ns: Nm.Trie<Fc.Info>, vs: Fl.Val, xs: Maybe<&2, Cd.Val>) -> Maybe<&2, Cd.Val>:
  match t xs:
    case Some{Dr.Tpl{Fl.Way.fun{+d}, +b, +t2, _}} Some{ys}:
      Maybe.when(Bool.and(Body.takes(b, d), Tab.fits(True{}, t2, Fl.Val.con{Fl.Val.nil{}, vs})), u => Fun.den.body(b, ns, Tab.eval(ns, t2, Con{None{}, Rho.of(ys)}), d))
    case _ _:
      None{}

# the thunk
def Exp.den(t: Maybe<&2, Dr.Tpl>, +ns: Nm.Trie<Fc.Info>, vs: Fl.Val, xs: Maybe<&2, Cd.Val>) -> Maybe<&2, Cd.Val>:
  match t xs:
    case Some{Dr.Tpl{Fl.Way.exp{}, b, +t2, _}} Some{ys}:
      Maybe.when(Tab.fits(False{}, t2, vs), u => Exp.den.body(b, ns, Tab.eval(ns, t2, Rho.of(ys))))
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
      Val.map2(Val.den(E, a), Val.den(E, b), x => y => Cd.Val.tup{q, x, y})
    case Fl.Val.ctor{k, vs}:
      Val.map(Val.den(E, vs), xs => K.ctor(k, xs))
    case Fl.Val.nat{n}:
      Some{K.nat(n)}
    case Fl.Val.u32{x}:
      Some{K.u32(x)}
    case Fl.Val.word{n, w}:
      Some{K.word(n, w)}
    case Fl.Val.odd{_}:
      None{}
    case Fl.Val.fun{f, +vs}:
      Fun.den(Spec.at(E, f), Env.infos(E), vs, Val.den(E, vs))
    case Fl.Val.exp{f, +vs}:
      Exp.den(Spec.at(E, f), Env.infos(E), vs, Val.den(E, vs))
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

# the values of an environment
def Vals.rho(+E: Env, env: Fl.Val) -> Rho():
  match env:
    case Fl.Val.con{a, b}:
      Con{Val.den(E, a), Vals.rho(E, b)}
    case _:
      Nil{}

# Frames of Flow
# --------------

def Frame.den.body(b: Dr.Body, ns: Nm.Trie<Fc.Info>, r: Rho(), kf: List<&2, Cd.Frame>) -> Maybe<&2, List<&2, Cd.Frame>>:
  match b:
    case Dr.Body.frs{fs}:
      Frs.den(ns, r, fs, kf)
    case _:
      None{}

def Frame.when(ok: Bool, v: Unit -> Maybe<&2, List<&2, Cd.Frame>>) -> Maybe<&2, List<&2, Cd.Frame>>:
  match ok:
    case True{}:
      v(Unit{})
    case False{}:
      None{}

# the frames of the block t with the values vs, then the frames kf
def Frame.den(t: Maybe<&2, Dr.Tpl>, +ns: Nm.Trie<Fc.Info>, vs: Fl.Val, xs: Maybe<&2, Cd.Val>, kf: Maybe<&2, List<&2, Cd.Frame>>) -> Maybe<&2, List<&2, Cd.Frame>>:
  match t xs kf:
    case Some{Dr.Tpl{Fl.Way.frame{}, b, +t2, _}} Some{ys} Some{gs}:
      Frame.when(Tab.fits(True{}, t2, Fl.Val.con{Fl.Val.nil{}, vs}), u => Frame.den.body(b, ns, Tab.eval(ns, t2, Con{None{}, Rho.of(ys)}), gs))
    case _ _ _:
      None{}

def Stack.den(+E: Env, fs: List<&2, Fl.Frame>) -> Maybe<&2, List<&2, Cd.Frame>>:
  match fs:
    case Nil{}:
      Some{Nil{}}
    case Con{Fl.Frame{f, +vs}, rest}:
      Frame.den(Spec.at(E, f), Env.infos(E), vs, Val.den(E, vs), Stack.den(E, rest))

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
def Run.pos(r: Dr.Run, +ns: Nm.Trie<Fc.Info>, +kd: List<&2, Cd.Def>, +p: Rho(), +kf: List<&2, Cd.Frame>) -> Maybe<&2, Cd.Step>:
  match r:
    case Dr.Run.code{c, e}:
      Step.map(Syms.den(ns, p, e), xs => Cd.Step.next{Cd.State{c, xs, kf}})
    case Dr.Run.val{x}:
      Step.map(Sym.den(ns, p, x), v => Cd.Step.ret(v, kf))
    case Dr.Run.app{d, f, x}:
      Step.map2(Sym.den(ns, p, f), Sym.den(ns, p, x), g => y => Cd.Step.app(kd, d, g, y, kf))
    case Dr.Run.args{+k, l}:
      Step.map(Sym.den(ns, p, l), xs => Cd.Step.call(Cd.Def.find(kd, k), xs, kf))

# the state s, whose names stand for p, on the frames kf
def St.pos(s: Dr.St, +ns: Nm.Trie<Fc.Info>, +kd: List<&2, Cd.Def>, +p: Rho(), kf: List<&2, Cd.Frame>) -> Maybe<&2, Cd.Step>:
  match s:
    case Dr.St{r, fs, _, _}:
      Frames.then(Frs.den(ns, p, fs, kf), +gs => Run.pos(r, ns, kd, p, gs))

# a block of the body b, whose names stand for p: the first name is the value that
# the block gets
def Body.pos(b: Dr.Body, +ns: Nm.Trie<Fc.Info>, +kd: List<&2, Cd.Def>, +p: Rho(), +kf: List<&2, Cd.Frame>) -> Maybe<&2, Cd.Step>:
  match b:
    case Dr.Body.fun{f, vs}:
      Step.map2(Syms.den(ns, p, vs), Rho.at(p, 0n), xs => x => Cd.Step.next{Cd.State{f, Cd.Val.snoc(xs, x), kf}})
    case Dr.Body.pap{+k, d, l}:
      Step.map2(Sym.den(ns, p, l), Rho.at(p, 0n), xs => x => Cd.Step.call(Cd.Def.find(kd, k), Cd.Val.append(xs, Cd.Val.con{Cd.Val.lab{Cd.Name.quan(d)}, Cd.Val.con{x, Cd.Val.nil{}}}), kf))
    case Dr.Body.frs{fs}:
      Frames.then(Frs.den(ns, p, fs, kf), gs => Step.map(Rho.at(p, 0n), x => Cd.Step.ret(x, gs)))
    case Dr.Body.go{c, e, fs}:
      Frames.then(Frs.den(ns, p, fs, kf), gs => Step.map(Syms.den(ns, p, e), xs => Cd.Step.next{Cd.State{c, xs, gs}}))

def Step.when(ok: Bool, v: Unit -> Maybe<&2, Cd.Step>) -> Maybe<&2, Cd.Step>:
  match ok:
    case True{}:
      v(Unit{})
    case False{}:
      None{}

# the place where a block of the template t starts, with the values env
def Tpl.pos(t: Dr.Tpl, +E: Env, kd: List<&2, Cd.Def>, +env: Fl.Val, kf: List<&2, Cd.Frame>) -> Maybe<&2, Cd.Step>:
  match t:
    case Dr.Tpl{_, b, +t2, _}:
      Step.when(Tab.fits(False{}, t2, env), u => Body.pos(b, Env.infos(E), kd, Tab.eval(Env.infos(E), t2, Vals.rho(E, env)), kf))
