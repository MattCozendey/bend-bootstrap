# Drive: when a state of the optimizer is right
# =============================================
#
# While the optimizer writes a block, its state stands for a place of a run of K.
# Here is what this says, for one run of the block: for the values env that the
# code has bound so far. Everything is Data, so a proof can use it many times.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Naive/spec.bend as Sp
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Face/impl.bend as Fc
import ../impl.bend as Dr
import ./den.bend as D

# Pairs
# -----

def P2(-A: Data, -B: Data) -> Data:
  Sigma<&2, &2, A, _ => B>

def P3(-A: Data, -B: Data, -C: Data) -> Data:
  P2(A, P2(B, C))

def P4(-A: Data, -B: Data, -C: Data, -E: Data) -> Data:
  P2(A, P3(B, C, E))

def P5(-A: Data, -B: Data, -C: Data, -E: Data, -F: Data) -> Data:
  P2(A, P4(B, C, E, F))

# the value v is x
def Is(-v: Maybe<&2, Cd.Val>, -x: Cd.Val) -> Data:
  {v == Some{x} : Maybe<&2, Cd.Val>}

def True(-b: Bool) -> Data:
  {b == True{} : Bool}

# The run
# -------

# what is fixed while a block is written. E: what the blocks are; kd, s0: the
# program of K and the place where its run starts; nb: after how many steps the run
# is at the start of the block; kf: the frames of K below the block
type Cx is Data:
  Cx{E: D.Env, kd: List<&2, Cd.Def>, s0: Cd.Step, nb: Nat, kf: List<&2, Cd.Frame>}

def Cx.env(x: Cx) -> D.Env:
  match x:
    case Cx{E, _, _, _, _}:
      E

def Cx.infos(x: Cx) -> Nm.Trie<Fc.Info>:
  D.Env.infos(Cx.env(x))

def Cx.defs(x: Cx) -> List<&2, Cd.Def>:
  match x:
    case Cx{_, kd, _, _, _}:
      kd

def Cx.start(x: Cx) -> Nat:
  match x:
    case Cx{_, _, _, nb, _}:
      nb

def Cx.frames(x: Cx) -> List<&2, Cd.Frame>:
  match x:
    case Cx{_, _, _, _, kf}:
      kf

# where the run is after n steps
def Cx.at(x: Cx, n: Nat) -> Cd.Step:
  match x:
    case Cx{_, kd, s0, _, _}:
      Cd.State.run(n, kd, s0)

def Step.is_wrong(s: Cd.Step) -> Bool:
  match s:
    case Cd.Step.wrong{}:
      True{}
    case _:
      False{}

# the run does not go wrong after n steps
def Fine(-x: Cx, -n: Nat) -> Data:
  {Step.is_wrong(Cx.at(x, n)) == False{} : Bool}

# after how many steps the run is at the place p
def At(-x: Cx, -n: Nat, -p: Maybe<&2, Cd.Step>) -> Data:
  {p == Some{Cx.at(x, n)} : Maybe<&2, Cd.Step>}

# Memory: the run held w words at the end of a block before its n-th step, but for a
# few words
def Slack() -> Nat:
  8n

def Held(-x: Cx, -n: Nat, -w: Nat) -> Data:
  Sigma<&2, &2, Nat, m => Sigma<&2, &2, Cd.State, t => Sigma<&2, &2, Nat, u =>
    P4(True(Nat.is_lt(m, n)), {Cx.at(x, m) == Cd.Step.next{t} : Cd.Step}, {Sp.State.words(Cx.defs(x), t) == Some{u} : Maybe<&2, Nat>}, True(Nat.is_le(w, Nat.add(Slack(), u))))>>>

# Names
# -----

def Node.is_closure(nd: Dr.Node) -> Bool:
  match nd:
    case Dr.Node.fun{_, _, _}:
      True{}
    case Dr.Node.pap{_, _, _}:
      True{}
    case Dr.Node.exp{_, _}:
      True{}
    case _:
      False{}

# the constant u is the value v; clo: it is a function or a thunk that the block
# made, which captures nothing
def Imm.is(clo: Bool, -E: D.Env, -u: Fl.Val, -v: Cd.Val) -> Data:
  match clo:
    case True{}:
      Is(D.Val.den(E, u), v)
    case False{}:
      Is(D.Imm.den(D.Env.infos(E), u), v)

# the value v is at the place at, when it is built
def Built(at: Maybe<&2, Fl.Atom>, nd: Dr.Node, -E: D.Env, -env: Fl.Val, -v: Cd.Val) -> Data:
  match at:
    case None{}:
      Unit
    case Some{Fl.Atom.loc{j}}:
      Is(D.Vals.den(Fl.Val.at(env, j), E), v)
    case Some{Fl.Atom.imm{u}}:
      Imm.is(Node.is_closure(nd), E, u, v)

# a constructor of K: its label, and what follows it
type Ctor is Data:
  Ctor{k: List<&2, Word(8n)>, t: Cd.Val}

# the constructor that v is for a case (Cd.Step.case)
def K.view(v: Cd.Val) -> Maybe<&2, Ctor>:
  match v:
    case Cd.Val.tup{Bk.Quan.Q0{}, _, _}:
      None{}
    case Cd.Val.tup{_, Cd.Val.lab{k}, t}:
      Some{Ctor{k, t}}
    case _:
      None{}

# the same when its first pair has the quantity Q1
def K.is_ctor(v: Cd.Val) -> Bool:
  match v:
    case Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{_}, _}:
      True{}
    case _:
      False{}

def K.count.con(dead: Bool, r: Maybe<&2, Nat>) -> Maybe<&2, Nat>:
  match dead r:
    case False{} Some{n}:
      Some{1n+n}
    case _ _:
      None{}

# how many fields t is, when they are at most n (Cd.Val.fields)
def K.count(n: Nat, t: Cd.Val) -> Maybe<&2, Nat>:
  match n t:
    case _ Cd.Val.lab{k}:
      Bool.if(Maybe<&2, Nat>, Cd.Val.is_unit(Cd.Val.lab{k}), Some{0n}, None{})
    case 1n+p Cd.Val.tup{q, _, b}:
      K.count.con(Cd.Quan.is_dead(q), K.count(p, b))
    case _ _:
      None{}

# v is the constructor k with the fields xs, whatever the quantities of its live
# pairs are
def View(-v: Cd.Val, -k: List<&2, Word(8n)>, -n: Nat, -xs: Cd.Val) -> Data:
  Sigma<&2, &2, Cd.Val, t => P2({K.view(v) == Some{Ctor{k, t}} : Maybe<&2, Ctor>}, Is(Cd.Val.fields(n, t), xs))>

# y is what Flow's norm gives for the value v
def Norm(y: Fl.Val, -E: D.Env, -v: Cd.Val) -> Data:
  match y:
    case Fl.Val.odd{j}:
      Sigma<&2, &2, Cd.Val, t => P2({K.view(v) == Some{Ctor{j, t}} : Maybe<&2, Ctor>}, {K.count(15n, t) == None{} : Maybe<&2, Nat>})>
    case y0:
      Sigma<&2, &2, List<&2, Word(8n)>, k => Sigma<&2, &2, Fl.Val, vs => Sigma<&2, &2, Cd.Val, xs =>
        P3({Fl.Val.view(y0) == Some{Fl.View{k, vs}} : Maybe<&2, Fl.View>}, Is(D.Val.den(E, vs), xs), View(v, k, Fl.Val.length(vs), xs))>>>

def K.live(v: Cd.Val) -> Maybe<&2, Cd.Val>:
  match v:
    case Cd.Val.tup{Bk.Quan.Q0{}, _, _}:
      None{}
    case Cd.Val.tup{_, _, b}:
      Some{b}
    case _:
      None{}

# what follows the first i fields of the constructor v
def K.rest(i: Nat, v: Maybe<&2, Cd.Val>) -> Maybe<&2, Cd.Val>:
  match i v:
    case 0n Some{x}:
      K.live(x)
    case 1n+p Some{x}:
      K.rest(p, K.live(x))
    case _ None{}:
      None{}

def K.part(fst: Bool, a: Cd.Val, b: Cd.Val) -> Cd.Val:
  match fst:
    case True{}:
      a
    case False{}:
      b

# the name j, if any, stands for v
def Other(j: Maybe<&2, Nat>, -r: D.Rho(), -v: Cd.Val) -> Data:
  match j:
    case Some{j0}:
      Is(D.Rho.at(r, j0), v)
    case None{}:
      Unit

# what the node nd says of the value v
def Known(nd: Dr.Node, -E: D.Env, -env: Fl.Val, -r: D.Rho(), -v: Cd.Val) -> Data:
  match nd:
    case Dr.Node.any{}:
      Unit
    case Dr.Node.norm{a}:
      Sigma<&2, &2, Fl.Val, y => P2({Fl.Atom.val(env, a) == Some{y} : Maybe<&2, Fl.Val>}, Norm(y, E, v))>
    case Dr.Node.view{k, as}:
      Sigma<&2, &2, Cd.Val, xs => P2(Is(D.Syms.den(D.Env.infos(E), r, as), xs), View(v, k, List.length(&2, Dr.Sym, as), xs))>
    case Dr.Node.two{l, a, b}:
      Sigma<&2, &2, Bk.Quan, q => Sigma<&2, &2, Cd.Val, x => Sigma<&2, &2, Cd.Val, y =>
        P4({v == Cd.Val.tup{q, x, y} : Cd.Val}, Is(D.Sym.den(D.Env.infos(E), r, l), Cd.Val.lab{Cd.Name.quan(Cd.Quan.is_dead(q))}),
          Is(D.Sym.den(D.Env.infos(E), r, a), x), Is(D.Sym.den(D.Env.infos(E), r, b), y))>>>
    case Dr.Node.part{s, fst, j}:
      Sigma<&2, &2, Bk.Quan, q => Sigma<&2, &2, Cd.Val, x => Sigma<&2, &2, Cd.Val, y =>
        P4(Is(D.Sym.den(D.Env.infos(E), r, s), Cd.Val.tup{q, x, y}), {Cd.Quan.is_dead(q) == False{} : Bool}, {v == K.part(fst, x, y) : Cd.Val},
          Other(j, r, K.part(Bool.not(fst), x, y)))>>>
    case Dr.Node.rest{s, i}:
      Is(K.rest(i, D.Sym.den(D.Env.infos(E), r, s)), v)
    case Dr.Node.tail{s, i, as}:
      P2(Is(K.rest(i, D.Sym.den(D.Env.infos(E), r, s)), v),
        Sigma<&2, &2, Cd.Val, xs => P2(Is(D.Syms.den(D.Env.infos(E), r, as), xs), Is(Cd.Val.fields(List.length(&2, Dr.Sym, as), v), xs))>)
    case Dr.Node.open{_}:
      Empty
    case Dr.Node.prim{p, a, b}:
      Sigma<&2, &2, Nt.Number, x => Sigma<&2, &2, Nt.Number, y => Sigma<&2, &2, Nt.Number, z =>
        P4(Is(D.Sym.den(D.Env.infos(E), r, a), D.K.num(x)), Is(D.Sym.den(D.Env.infos(E), r, b), D.K.num(y)),
          {Nt.Prim.run(p, x, y) == Some{z} : Maybe<&2, Nt.Number>}, {v == D.K.num(z) : Cd.Val})>>>
    case Dr.Node.pick{o, a, b, s, t}:
      Sigma<&2, &2, Nt.Number, x => Sigma<&2, &2, Nt.Number, y => Sigma<&2, &2, Bool, c =>
        P5(Is(D.Sym.den(D.Env.infos(E), r, a), D.K.num(x)), Is(D.Sym.den(D.Env.infos(E), r, b), D.K.num(y)),
          {Nt.Rel.run(o, x, y) == Some{c} : Maybe<&2, Bool>}, Is(D.Sym.den(D.Env.infos(E), r, Bool.if(Dr.Sym, c, s, t)), v), True(K.is_ctor(v)))>>>
    case nd0:
      Is(D.Node.den(D.Env.infos(E), r, nd0), v)

# the number x is stored as one, when it is built
def Stored(at: Maybe<&2, Fl.Atom>, -env: Fl.Val, -x: Nt.Number) -> Data:
  match at:
    case Some{a}:
      {Fl.Atom.val(env, a) == Some{Fl.Number.val(x)} : Maybe<&2, Fl.Val>}
    case None{}:
      Unit

# the value v is of the sort so
def Sorted(so: Dr.Sort, at: Maybe<&2, Fl.Atom>, -env: Fl.Val, -v: Cd.Val) -> Data:
  match so:
    case Dr.Sort.data{}:
      True(Cd.Val.is_data(v))
    case Dr.Sort.num{t}:
      Sigma<&2, &2, Nt.Number, x => P3({v == D.K.num(x) : Cd.Val}, True(Nt.Num.is_eq(Nt.Num.of(x), t)), Stored(at, env, x))>
    case _:
      Unit

# the entry e is right for a name that stands for v
def EntOk(e: Dr.Ent, -E: D.Env, -env: Fl.Val, -r: D.Rho(), -v: Cd.Val) -> Data:
  match e:
    case Dr.Ent{at, nd, so, _}:
      P3(Built(at, nd, E, env, v), Known(nd, E, env, r, v), Sorted(so, at, env, v))

# the same for a name that may stand for nothing
def NameOk(v: Maybe<&2, Cd.Val>, e: Dr.Ent, -E: D.Env, -env: Fl.Val, -r: D.Rho()) -> Data:
  match v:
    case Some{x}:
      EntOk(e, E, env, r, x)
    case None{}:
      Unit

# es: the entries, the last one first
def EntsOk(es: List<&2, Dr.Ent>, -E: D.Env, -env: Fl.Val, -r: D.Rho()) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{e, rest}:
      P2(NameOk(D.Rho.at(r, List.length(&2, Dr.Ent, rest)), e, E, env, r), EntsOk(rest, E, env, r))

# the table t is right, when the code has bound the values env and the names stand
# for r
def TabOk(t: Dr.Tab, -E: D.Env, -env: Fl.Val, -r: D.Rho()) -> Data:
  match t:
    case Dr.Tab{es, m, n}:
      P4({m == List.length(&2, Dr.Ent, es) : Nat}, {m == D.Rho.length(r) : Nat}, {n == Fl.Val.length(env) : Nat}, EntsOk(es, E, env, r))

# a table of more names keeps what the first ones stand for
def Grown(-r: D.Rho(), -p: D.Rho()) -> Data:
  Sigma<&2, &2, D.Rho(), q => {p == List.append(&2, Maybe<&2, Cd.Val>, r, q) : D.Rho()}>

# States
# ------

# the run did a step since the start of the block, when go says so
def Went(go: Bool, -x: Cx, -n: Nat) -> Data:
  match go:
    case True{}:
      True(Nat.is_lt(Cx.start(x), n))
    case False{}:
      True(Nat.is_le(Cx.start(x), n))

def Maybe.words(v: Maybe<&2, Cd.Val>) -> Nat:
  match v:
    case Some{x}:
      Sp.Val.words(x, False{})
    case None{}:
      0n

# the words of the values that r hands on
def Run.words(r: Dr.Run, -ns: Nm.Trie<Fc.Info>, -p: D.Rho()) -> Nat:
  match r:
    case Dr.Run.code{_, _}:
      0n
    case Dr.Run.val{x}:
      Maybe.words(D.Sym.den(ns, p, x))
    case Dr.Run.app{_, f, x}:
      Nat.add(Maybe.words(D.Sym.den(ns, p, f)), Maybe.words(D.Sym.den(ns, p, x)))
    case Dr.Run.args{_, l}:
      Maybe.words(D.Sym.den(ns, p, l))

# the environment ev and the frames fs were held at the start of a code of K
def Kept(ev: Maybe<&2, List<&2, Dr.Sym>>, -fs: List<&2, Dr.Fr>, -x: Cx, -p: D.Rho(), -n: Nat) -> Data:
  match ev:
    case Some{e}:
      Sigma<&2, &2, Cd.Val, xs => Sigma<&2, &2, List<&2, Cd.Frame>, gs =>
        P3(Is(D.Syms.den(Cx.infos(x), p, e), xs), {D.Frs.den(Cx.infos(x), p, fs, Cx.frames(x)) == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>},
          Held(x, n, Nat.add(Sp.Val.words(xs, True{}), Sp.Frames.words(gs))))>>
    case None{}:
      Unit

# what the state holds was held by K
def Room(r: Dr.Run, -fs: List<&2, Dr.Fr>, ev: Maybe<&2, List<&2, Dr.Sym>>, -x: Cx, -p: D.Rho(), -n: Nat) -> Data:
  match r:
    case Dr.Run.code{_, _}:
      Kept(ev, fs, x, p, n)
    case r0:
      Sigma<&2, &2, List<&2, Cd.Frame>, gs =>
        P2({D.Frs.den(Cx.infos(x), p, fs, Cx.frames(x)) == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>}, Held(x, n, Nat.add(Run.words(r0, Cx.infos(x), p), Sp.Frames.words(gs))))>

# the state s is right: the code has bound the values env, its names stand for r,
# and the run of K is there after n steps
def StOk(s: Dr.St, -x: Cx, -env: Fl.Val, -r: D.Rho(), -n: Nat) -> Data:
  match s:
    case Dr.St{u, fs, t, Dr.Mode{_, _, _, _, _, go, ev}}:
      P4(TabOk(t, Cx.env(x), env, r), At(x, n, D.St.pos(s, Cx.infos(x), Cx.defs(x), r, Cx.frames(x))), Went(go, x, n), Room(u, fs, ev, x, r, n))

# the state s is right for the values env
def Right(-s: Dr.St, -x: Cx, -env: Fl.Val) -> Data:
  Sigma<&2, &2, D.Rho(), r => Sigma<&2, &2, Nat, n => StOk(s, x, env, r, n)>>

# Acts
# ----

# the run of K is stuck
def Stuck(-x: Cx) -> Data:
  Sigma<&2, &2, Nat, n => {Cx.at(x, n) == Cd.Step.stuck{} : Cd.Step}>

# what an instruction does with the values env
type Ran is Data:
  Ran.ok{env: Fl.Val}
  Ran.stuck{}
  Ran.wrong{}

def Ran.op(v: Maybe<&2, Fl.Val>, env: Fl.Val) -> Ran:
  match v:
    case Some{x}:
      Ran.ok{Fl.Val.snoc(env, x)}
    case None{}:
      Ran.wrong{}

def Ran.step(s: Fl.Step) -> Ran:
  match s:
    case Fl.Step.next{Fl.State{_, env, _}}:
      Ran.ok{env}
    case Fl.Step.stuck{}:
      Ran.stuck{}
    case _:
      Ran.wrong{}

# Flow's step of the instruction b
def Bind.ran(b: Dr.Bind, +env: Fl.Val) -> Ran:
  Ran.step(Fl.State.step(Nil{}, Fl.State{Dr.Bind.code(b, Fl.Code.stuck{}), env, Nil{}}))

def Ran.is(w: Ran, -x: Cx, -s: Dr.St) -> Data:
  match w:
    case Ran.ok{env}:
      Right(s, x, env)
    case Ran.stuck{}:
      Stuck(x)
    case Ran.wrong{}:
      Empty

# which way a test goes
type Way is Data:
  Way.yes{env: Fl.Val}
  Way.no{}
  # a constructor of the label that has other fields
  Way.other{}
  Way.stuck{}
  Way.wrong{}

def Way.pick(b: Bool, env: Fl.Val) -> Way:
  match b:
    case True{}:
      Way.yes{env}
    case False{}:
      Way.no{}

def Way.test(b: Maybe<&2, Bool>, env: Fl.Val) -> Way:
  match b:
    case Some{c}:
      Way.pick(c, env)
    case None{}:
      Way.wrong{}

def Way.mat(v: Maybe<&2, Fl.Val>, k: List<&2, Word(8n)>, env: Fl.Val) -> Way:
  match v:
    case Some{Fl.Val.lab{j}}:
      Way.pick(Sd.Name.is_eq(j, k), env)
    case Some{_}:
      Way.stuck{}
    case None{}:
      Way.wrong{}

def Way.hit(same: Bool, full: Bool, env: Fl.Val, vs: Fl.Val) -> Way:
  match same full:
    case True{} True{}:
      Way.yes{Fl.Val.append(env, vs)}
    case True{} False{}:
      Way.other{}
    case False{} _:
      Way.no{}

def Way.view(v: Maybe<&2, Fl.View>, k: List<&2, Word(8n)>, n: Nat, env: Fl.Val) -> Way:
  match v:
    case Some{Fl.View{j, +vs}}:
      Way.hit(Sd.Name.is_eq(j, k), Nat.is_eq(n, Fl.Val.length(vs)), env, vs)
    case None{}:
      Way.wrong{}

def Way.arm(v: Maybe<&2, Fl.Val>, k: List<&2, Word(8n)>, n: Nat, env: Fl.Val) -> Way:
  match v:
    case Some{Fl.Val.odd{j}}:
      Way.hit(Sd.Name.is_eq(j, k), False{}, env, Fl.Val.nil{})
    case Some{v0}:
      Way.view(Fl.Val.view(v0), k, n, env)
    case None{}:
      Way.wrong{}

def Fork.way(f: Dr.Fork, +env: Fl.Val) -> Way:
  match f:
    case Dr.Fork.test{r, a, b}:
      Way.test(Fl.Rel.maybe(r, Fl.Atom.val(env, a), Fl.Atom.val(env, b)), env)
    case Dr.Fork.mat{a, k}:
      Way.mat(Fl.Atom.val(env, a), k, env)
    case Dr.Fork.arm{a, k, n, _}:
      Way.arm(Fl.Atom.val(env, a), k, n, env)

# h and m: the states for yes and no. A constructor with other fields is stuck
def Way.is(w: Way, -x: Cx, -env: Fl.Val, -h: Dr.St, -m: Dr.St) -> Data:
  match w:
    case Way.yes{env2}:
      Right(h, x, env2)
    case Way.no{}:
      Right(m, x, env)
    case Way.other{}:
      Stuck(x)
    case Way.stuck{}:
      Stuck(x)
    case Way.wrong{}:
      Empty

# a test of a number: when it says no, the block starts again
def Guard.is(v: Maybe<&2, Fl.Val>, t: Nt.Num, -x: Cx, -env: Fl.Val, -s: Dr.St) -> Data:
  match v:
    case Some{u}:
      Bool.if(Data, Fl.Val.is_num(t, u), Right(s, x, env), Unit)
    case None{}:
      Empty

# Act.shape: a constructor with r fields goes to the state St.shaped of r
def Shape.hit(same: Bool, -x: Cx, -env: Fl.Val, vs: Fl.Val, a: Fl.Atom, k: List<&2, Word(8n)>, i: Nat, y: Nat, z: Nat, s: Dr.St, m: Dr.St) -> Data:
  match same:
    case True{}:
      Right(Dr.St.shaped(s, a, k, i, y, z, Fl.Val.length(vs)), x, Fl.Val.append(env, vs))
    case False{}:
      Right(m, x, env)

def Shape.view(v: Maybe<&2, Fl.View>, -x: Cx, -env: Fl.Val, a: Fl.Atom, k: List<&2, Word(8n)>, i: Nat, y: Nat, z: Nat, s: Dr.St, m: Dr.St) -> Data:
  match v:
    case Some{Fl.View{j, vs}}:
      Shape.hit(Sd.Name.is_eq(j, k), x, env, vs, a, k, i, y, z, s, m)
    case None{}:
      Empty

def Shape.is(v: Maybe<&2, Fl.Val>, -x: Cx, -env: Fl.Val, a: Fl.Atom, k: List<&2, Word(8n)>, i: Nat, y: Nat, z: Nat, s: Dr.St, m: Dr.St) -> Data:
  match v:
    case Some{Fl.Val.odd{j}}:
      Bool.if(Data, Sd.Name.is_eq(j, k), Unit, Right(m, x, env))
    case Some{v0}:
      Shape.view(Fl.Val.view(v0), x, env, a, k, i, y, z, s, m)
    case None{}:
      Empty

# Ends
# ----

# the frames that the pushes ps make, the newest one first, then the frames kf
def Pushes.den(ps: List<&2, Dr.Push>, +E: D.Env, +env: Fl.Val, kf: List<&2, Cd.Frame>) -> Maybe<&2, List<&2, Cd.Frame>>:
  match ps:
    case Nil{}:
      Some{kf}
    case Con{Dr.Push{h, as}, rest}:
      Push.den(Fl.Atom.vals(env, as), h, E, Pushes.den(rest, E, env, kf))

def Vals.words(v: Maybe<&2, Fl.Val>) -> Nat:
  0n
