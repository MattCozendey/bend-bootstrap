# Drive: when a state of the optimizer is right
# =============================================
#
# While the optimizer writes a block, its state stands for a place of a run of K.
# Here is what this says, for one run of the block: for the values env that the
# code has bound so far. Everything is Data, so a proof can use it many times.

import Base
import ../../shared.bend as Cfg
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/impl.bend as Nv
import ../../Naive/spec.bend as Sp
import ../../Prims/impl.bend as Pm
import ../../Build/impl.bend as Bd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Face/impl.bend as Fc
import ../impl.bend as Dr
import ../../Naive/proofs/kit.bend as Nk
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

def P6(-A: Data, -B: Data, -C: Data, -E: Data, -F: Data, -G: Data) -> Data:
  P2(A, P5(B, C, E, F, G))

def Data.if(b: Bool, A: Data, B: Data) -> Data:
  match b:
    case True{}:
      A
    case False{}:
      B

# the value v is x
def Is(-v: Maybe<&2, Cd.Val>, -x: Cd.Val) -> Data:
  {v == Some{x} : Maybe<&2, Cd.Val>}

def True(-b: Bool) -> Data:
  {b == True{} : Bool}

# The run
# -------

# what is fixed while a block is written. E: the book, and what the blocks are; s0:
# the place where the run of K starts, and w0: how many words its values have; nb:
# after how many steps the run is at the start of the block; kf: the frames of K
# below the block; pl: the block has a plain version, where it can start again
type Cx is Data:
  Cx{E: D.Env, s0: Cd.Step, w0: Nat, nb: Nat, kf: List<&2, Cd.Frame>, pl: Bool}

def Cx.env(x: Cx) -> D.Env:
  match x:
    case Cx{E, _, _, _, _, _}:
      E

def Cx.words(x: Cx) -> Nat:
  match x:
    case Cx{_, _, w0, _, _, _}:
      w0

# the program of K
def Cx.defs(x: Cx) -> List<&2, Cd.Def>:
  D.Env.defs(Cx.env(x))

def Cx.start(x: Cx) -> Nat:
  match x:
    case Cx{_, _, _, nb, _, _}:
      nb

def Cx.frames(x: Cx) -> List<&2, Cd.Frame>:
  match x:
    case Cx{_, _, _, _, kf, _}:
      kf

def Cx.plain(x: Cx) -> Bool:
  match x:
    case Cx{_, _, _, _, _, pl}:
      pl

# where the run is after n steps
def Cx.at(x: Cx, n: Nat) -> Cd.Step:
  match x:
    case Cx{E, s0, _, _, _, _}:
      Cd.State.run(n, D.Env.defs(E), s0)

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

# Memory
# ------
#
# The run of K holds words at its start and at the end of each of its blocks
# (Sp.State.words). What the program holds at the start of a block, K held shortly
# before, but for a few words.

# K held u words before its n-th step: at the start (first), or at the end of a block
def Held.at(first: Bool, -x: Cx, -n: Nat, -u: Nat) -> Data:
  match first:
    case True{}:
      {u == Cx.words(x) : Nat}
    case False{}:
      Sigma<&2, &2, Nat, m => Sigma<&2, &2, Cd.State, t =>
        P3(True(Nat.is_lt(m, n)), {Cx.at(x, m) == Cd.Step.next{t} : Cd.Step}, {Sp.State.words(Cx.defs(x), t) == Some{u} : Maybe<&2, Nat>})>>

# w words are at most c more than K held before its n-th step
def Held(-x: Cx, -n: Nat, -c: Nat, -w: Nat) -> Data:
  Sigma<&2, &2, Bool, first => Sigma<&2, &2, Nat, u => P2(Held.at(first, x, n, u), True(Nat.is_le(w, Nat.add(c, u))))>>

# the same at any time
def Ever(-x: Cx, -w: Nat) -> Data:
  Sigma<&2, &2, Nat, n => Held(x, n, 8n, w)>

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
      Is(D.Imm.den(D.Env.defs(E), u), v)

# a node that says something
def Node.says(nd: Dr.Node) -> Data:
  match nd:
    case Dr.Node.any{}:
      Empty
    case _:
      Unit

# the value v is at the place at, when it is built; else its node says what it is
def Built(at: Maybe<&2, Fl.Atom>, nd: Dr.Node, -E: D.Env, -env: Fl.Val, -v: Cd.Val) -> Data:
  match at:
    case None{}:
      Node.says(nd)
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

def K.count.end(unit: Bool) -> Maybe<&2, Nat>:
  match unit:
    case True{}:
      Some{0n}
    case False{}:
      None{}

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
      K.count.end(Cd.Val.is_unit(Cd.Val.lab{k}))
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

def K.is_pair(v: Cd.Val) -> Bool:
  match v:
    case Cd.Val.tup{_, _, _}:
      True{}
    case _:
      False{}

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

def K.pick(c: Bool, a: Dr.Sym, b: Dr.Sym) -> Dr.Sym:
  match c:
    case True{}:
      a
    case False{}:
      b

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
    case Dr.Node.norm{Fl.Atom.imm{_}}:
      Empty
    case Dr.Node.norm{a}:
      Sigma<&2, &2, Fl.Val, y => P2({Fl.Atom.val(env, a) == Some{y} : Maybe<&2, Fl.Val>}, Norm(y, E, v))>
    case Dr.Node.view{k, as}:
      Sigma<&2, &2, Cd.Val, xs => P2(Is(D.Syms.den(D.Env.defs(E), r, as), xs), View(v, k, List.length(&2, Dr.Sym, as), xs))>
    case Dr.Node.two{l, a, b}:
      Sigma<&2, &2, Bk.Quan, q => Sigma<&2, &2, Cd.Val, x => Sigma<&2, &2, Cd.Val, y =>
        P4({v == Cd.Val.tup{q, x, y} : Cd.Val}, Is(D.Sym.den(D.Env.defs(E), r, l), Cd.Val.lab{Cd.Name.quan(Cd.Quan.is_dead(q))}),
          Is(D.Sym.den(D.Env.defs(E), r, a), x), Is(D.Sym.den(D.Env.defs(E), r, b), y))>>>
    case Dr.Node.part{s, fst, j}:
      Sigma<&2, &2, Bk.Quan, q => Sigma<&2, &2, Cd.Val, x => Sigma<&2, &2, Cd.Val, y =>
        P4(Is(D.Sym.den(D.Env.defs(E), r, s), Cd.Val.tup{q, x, y}), {Cd.Quan.is_dead(q) == False{} : Bool}, {v == K.part(fst, x, y) : Cd.Val},
          Other(j, r, K.part(Bool.not(fst), x, y)))>>>
    case Dr.Node.rest{s, i}:
      Is(K.rest(i, D.Sym.den(D.Env.defs(E), r, s)), v)
    case Dr.Node.tail{_, _, Nil{}}:
      Empty
    case Dr.Node.tail{s, i, as}:
      P2(Is(K.rest(i, D.Sym.den(D.Env.defs(E), r, s)), v),
        Sigma<&2, &2, Cd.Val, xs => P2(Is(D.Syms.den(D.Env.defs(E), r, as), xs), Is(Cd.Val.fields(List.length(&2, Dr.Sym, as), v), xs))>)
    case Dr.Node.open{_}:
      Empty
    case Dr.Node.prim{p, a, b}:
      Sigma<&2, &2, Nt.Number, x => Sigma<&2, &2, Nt.Number, y => Sigma<&2, &2, Nt.Number, z =>
        P4(Is(D.Sym.den(D.Env.defs(E), r, a), D.K.num(x)), Is(D.Sym.den(D.Env.defs(E), r, b), D.K.num(y)),
          {Nt.Prim.run(p, x, y) == Some{z} : Maybe<&2, Nt.Number>}, {v == D.K.num(z) : Cd.Val})>>>
    case Dr.Node.pick{o, a, b, s, t}:
      Sigma<&2, &2, Nt.Number, x => Sigma<&2, &2, Nt.Number, y => Sigma<&2, &2, Bool, c =>
        P6(Is(D.Sym.den(D.Env.defs(E), r, a), D.K.num(x)), Is(D.Sym.den(D.Env.defs(E), r, b), D.K.num(y)),
          {Nt.Rel.run(o, x, y) == Some{c} : Maybe<&2, Bool>}, Is(D.Sym.den(D.Env.defs(E), r, K.pick(c, s, t)), v), True(K.is_ctor(v)),
          Sigma<&2, &2, Cd.Val, w => Is(D.Sym.den(D.Env.defs(E), r, K.pick(Bool.not(c), s, t)), w)>)>>>
    case nd0:
      Is(D.Node.den(D.Env.defs(E), r, nd0), v)

# the number x is stored as one, when it is built
def Stored(at: Maybe<&2, Fl.Atom>, -env: Fl.Val, -x: Nt.Number) -> Data:
  match at:
    case Some{a}:
      {Fl.Atom.val(env, a) == Some{Fl.Number.val(x)} : Maybe<&2, Fl.Val>}
    case None{}:
      Unit

# the number z is not much larger than what the run held, which has more than two words
# for each unit of a Nat. i: the name that stands for it; each name can count one more
def Few(z: Nt.Number, -x: Cx, -i: Nat) -> Data:
  match z:
    case Nt.Number.nat{n}:
      Sigma<&2, &2, Nat, w => P2(Ever(x, w), True(Nat.is_le(Nat.double(n), Nat.add(w, Nat.double(i)))))>
    case _:
      Unit

# the value v is of the sort so
def Sorted(so: Dr.Sort, at: Maybe<&2, Fl.Atom>, -x: Cx, -i: Nat, -env: Fl.Val, -v: Cd.Val) -> Data:
  match so:
    case Dr.Sort.data{}:
      True(Cd.Val.is_data(v))
    case Dr.Sort.num{t}:
      Sigma<&2, &2, Nt.Number, z => P4({v == D.K.num(z) : Cd.Val}, True(Nt.Num.is_eq(Nt.Num.of(z), t)), Stored(at, env, z), Few(z, x, i))>
    case _:
      Unit

# the name i stands for a value
def Named(-r: D.Rho(), -i: Nat) -> Data:
  Sigma<&2, &2, Cd.Val, v => Is(D.Rho.at(r, i), v)>

# so does the name i, if any
def Up(up: Maybe<&2, Nat>, -r: D.Rho()) -> Data:
  match up:
    case Some{i}:
      Named(r, i)
    case None{}:
      Unit

def Val.pick(c: Bool, a: Fl.Val, b: Fl.Val) -> Fl.Val:
  match c:
    case True{}:
      a
    case False{}:
      b

# a pick of two constants that is built is one of them itself, as it is stored
def Picked(at: Maybe<&2, Fl.Atom>, nd: Dr.Node, -env: Fl.Val) -> Data:
  match at nd:
    case Some{a} Dr.Node.pick{_, _, _, Dr.Sym.imm{x}, Dr.Sym.imm{y}}:
      Sigma<&2, &2, Bool, c => {Fl.Atom.val(env, a) == Some{Val.pick(c, x, y)} : Maybe<&2, Fl.Val>}>
    case _ _:
      Unit

# the entry e of the name i is right when the name stands for v
def EntOk(e: Dr.Ent, -x: Cx, -i: Nat, -env: Fl.Val, -r: D.Rho(), -v: Cd.Val) -> Data:
  match e:
    case Dr.Ent{at, nd, so, up}:
      P6(True(Ks.Val.is_clean(v)), Built(at, nd, Cx.env(x), env, v), Known(nd, Cx.env(x), env, r, v), Sorted(so, at, x, i, env, v), Up(up, r), Picked(at, nd, env))

# the same for a name that may stand for nothing
def NameOk(v: Maybe<&2, Cd.Val>, e: Dr.Ent, -x: Cx, -i: Nat, -env: Fl.Val, -r: D.Rho()) -> Data:
  match v:
    case Some{u}:
      EntOk(e, x, i, env, r, u)
    case None{}:
      Unit

# es: the entries, the last one first
def EntsOk(es: List<&2, Dr.Ent>, -x: Cx, -env: Fl.Val, -r: D.Rho()) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{e, rest}:
      P2(NameOk(D.Rho.at(r, List.length(&2, Dr.Ent, rest)), e, x, List.length(&2, Dr.Ent, rest), env, r), EntsOk(rest, x, env, r))

# the table t is right, when the code has bound the values env and the names stand
# for r
def TabOk(t: Dr.Tab, -x: Cx, -env: Fl.Val, -r: D.Rho()) -> Data:
  match t:
    case Dr.Tab{es, +m, n}:
      P4({m == List.length(&2, Dr.Ent, D.Ix.list(es, m)) : Nat}, {m == D.Rho.length(r) : Nat}, {n == Fl.Val.length(env) : Nat}, EntsOk(D.Ix.list(es, m), x, env, r))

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
def Run.words(r: Dr.Run, +kd: List<&2, Cd.Def>, +p: D.Rho()) -> Nat:
  match r:
    case Dr.Run.code{_, _}:
      0n
    case Dr.Run.val{x}:
      Maybe.words(D.Sym.den(kd, p, x))
    case Dr.Run.app{_, f, x}:
      Nat.add(Maybe.words(D.Sym.den(kd, p, f)), Maybe.words(D.Sym.den(kd, p, x)))
    case Dr.Run.args{_, l}:
      Maybe.words(D.Sym.den(kd, p, l))

# the environment ev and the frames fs were held at the start of a code of K
def Kept(ev: Maybe<&2, List<&2, Dr.Sym>>, -fs: List<&2, Dr.Fr>, -x: Cx, -p: D.Rho(), -n: Nat) -> Data:
  match ev:
    case Some{e}:
      Sigma<&2, &2, Cd.Val, xs => Sigma<&2, &2, List<&2, Cd.Frame>, gs =>
        P3(Is(D.Syms.den(Cx.defs(x), p, e), xs), {D.Frs.den(Cx.defs(x), p, fs, Cx.frames(x)) == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>},
          Held(x, n, 4n, Nat.add(Sp.Val.words(xs, True{}), Sp.Frames.words(gs))))>>
    case None{}:
      Unit

# by how many words r can hold more than K did
def Run.slack(r: Dr.Run) -> Nat:
  match r:
    case Dr.Run.val{_}:
      4n
    case Dr.Run.args{_, _}:
      2n
    case _:
      0n

def Step.is_stuck(s: Cd.Step) -> Bool:
  match s:
    case Cd.Step.stuck{}:
      True{}
    case _:
      False{}

# K made a call from some state on the frames gs, or on more
def Made(-x: Cx, -gs: List<&2, Cd.Frame>) -> Data:
  Sigma<&2, &2, Nat, m => Sigma<&2, &2, Cd.State, t => Sigma<&2, &2, List<&2, Cd.Frame>, top =>
    P2({Cx.at(x, m) == Cd.Step.next{t} : Cd.Step}, {Nk.State.after(Cx.defs(x), t) == List.append(&2, Cd.Frame, top, gs) : List<&2, Cd.Frame>})>>>

# when the step p of K on the frames gs is stuck, K made it from some state
def Had(-x: Cx, -p: Cd.Step, -gs: List<&2, Cd.Frame>) -> Data:
  Sigma<&2, &2, Bool, b => Data.if(b, {Step.is_stuck(p) == False{} : Bool}, Made(x, gs))>

# no list goes to the frames gs
def Plain(-gs: List<&2, Cd.Frame>) -> Data:
  {D.Top.waits(gs) == False{} : Bool}

# what the state holds was held by K
def Room(r: Dr.Run, -fs: List<&2, Dr.Fr>, ev: Maybe<&2, List<&2, Dr.Sym>>, -x: Cx, -p: D.Rho(), -n: Nat) -> Data:
  match r:
    case Dr.Run.code{_, _}:
      Kept(ev, fs, x, p, n)
    case Dr.Run.app{d, f, y}:
      Sigma<&2, &2, List<&2, Cd.Frame>, gs =>
        P3({D.Frs.den(Cx.defs(x), p, fs, Cx.frames(x)) == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>}, Held(x, n, 0n, Nat.add(Run.words(Dr.Run.app{d, f, y}, Cx.defs(x), p), Sp.Frames.words(gs))), P2(Plain(gs), Had(x, Cx.at(x, n), gs)))>
    case Dr.Run.args{k, l}:
      Sigma<&2, &2, List<&2, Cd.Frame>, gs =>
        P3({D.Frs.den(Cx.defs(x), p, fs, Cx.frames(x)) == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>}, Held(x, n, 2n, Nat.add(Run.words(Dr.Run.args{k, l}, Cx.defs(x), p), Sp.Frames.words(gs))), Plain(gs))>
    case r0:
      Sigma<&2, &2, List<&2, Cd.Frame>, gs =>
        P2({D.Frs.den(Cx.defs(x), p, fs, Cx.frames(x)) == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>}, Held(x, n, Run.slack(r0), Nat.add(Run.words(r0, Cx.defs(x), p), Sp.Frames.words(gs))))>

# so does each name of tk
def Tasks(tk: List<&2, Nat>, -r: D.Rho()) -> Data:
  match tk:
    case Nil{}:
      Unit
    case Con{i, rest}:
      P2(Named(r, i), Tasks(rest, r))

# the state s is right: the code has bound the values env, its names stand for r,
# and the run of K is there after n steps
def StOk(s: Dr.St, -x: Cx, -env: Fl.Val, -r: D.Rho(), -n: Nat) -> Data:
  match s:
    case Dr.St{u, fs, t, Dr.Mode{tk, _, _, _, pl, go, ev}}:
      P6(TabOk(t, x, env, r), At(x, n, D.St.pos(s, Cx.defs(x), r, Cx.frames(x))), Went(go, x, n), Room(u, fs, ev, x, r, n), Tasks(tk, r), {pl == Cx.plain(x) : Bool})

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

def Way.num(v: Maybe<&2, Fl.Val>, t: Nt.Num, env: Fl.Val) -> Way:
  match v:
    case Some{u}:
      Way.pick(Fl.Val.is_num(t, u), env)
    case None{}:
      Way.wrong{}

def Fork.way.of(f: Dr.Fork, +env: Fl.Val) -> Way:
  match f:
    case Dr.Fork.test{r, a, b}:
      Way.test(Fl.Rel.maybe(r, Fl.Atom.val(env, a), Fl.Atom.val(env, b)), env)
    case Dr.Fork.mat{a, k}:
      Way.mat(Fl.Atom.val(env, a), k, env)
    case Dr.Fork.arm{a, k, n}:
      Way.arm(Fl.Atom.val(env, a), k, n, env)
    case Dr.Fork.num{t, a}:
      Way.num(Fl.Atom.val(env, a), t, env)

def Way.if(fine: Bool, w: Way) -> Way:
  match fine:
    case True{}:
      w
    case False{}:
      Way.wrong{}

# Flow has a rule for the test only when its values are what it asks for
def Fork.way(+f: Dr.Fork, +env: Fl.Val) -> Way:
  Way.if(Fl.State.is_fine(Fl.State{Dr.Fork.code(f, Fl.Code.stuck{}, Fl.Code.stuck{}, Fl.Code.stuck{}), env, Nil{}}), Fork.way.of(f, env))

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

# a test of a number: when it says no, the plain version of the block starts
def Guard.is(v: Maybe<&2, Fl.Val>, t: Nt.Num, -x: Cx, -env: Fl.Val, -s: Dr.St) -> Data:
  match v:
    case Some{+u}:
      P2(True(Fl.Val.is_term(u)), Data.if(Fl.Val.is_num(t, u), Right(s, x, env), Unit))
    case None{}:
      Empty

# Act.shape: a constructor with r fields goes to the state St.shaped of r, or to the
# plain version of the block when the optimizer took another number of fields
def Shape.hit(same: Bool, -x: Cx, -env: Fl.Val, vs: Fl.Val, -a: Fl.Atom, +k: List<&2, Word(8n)>, -i: Nat, -y: Nat, -z: Nat, -s: Dr.St, -m: Dr.St) -> Data:
  match same:
    case True{}:
      Right(Dr.St.shaped(s, a, k, i, y, z, Fl.Val.length(vs)), x, Fl.Val.append(env, vs))
    case False{}:
      Right(m, x, env)

def Shape.view(v: Maybe<&2, Fl.View>, -x: Cx, -env: Fl.Val, -a: Fl.Atom, +k: List<&2, Word(8n)>, -i: Nat, -y: Nat, -z: Nat, -s: Dr.St, -m: Dr.St) -> Data:
  match v:
    case Some{Fl.View{j, vs}}:
      Shape.hit(Sd.Name.is_eq(j, k), x, env, vs, a, k, i, y, z, s, m)
    case None{}:
      Empty

def Shape.is(v: Maybe<&2, Fl.Val>, -x: Cx, -env: Fl.Val, -a: Fl.Atom, +k: List<&2, Word(8n)>, -i: Nat, -y: Nat, -z: Nat, -s: Dr.St, -m: Dr.St) -> Data:
  match v:
    case Some{Fl.Val.odd{j}}:
      Data.if(Sd.Name.is_eq(j, k), Unit, Right(m, x, env))
    case Some{v0}:
      Shape.view(Fl.Val.view(v0), x, env, a, k, i, y, z, s, m)
    case None{}:
      Empty

# Ends
# ----

def Push.den(vs: Maybe<&2, Fl.Val>, h: Dr.Tpl, +E: D.Env, kf: Maybe<&2, List<&2, Cd.Frame>>) -> Maybe<&2, List<&2, Cd.Frame>>:
  match vs:
    case Some{+v}:
      D.Frame.den(Some{h}, D.Env.defs(E), D.Fit.terms{}, v, D.Val.den(E, v), kf)
    case None{}:
      None{}

# the frames that the pushes ps make, the newest one first, then the frames kf
def Pushes.den(ps: List<&2, Dr.Push>, +E: D.Env, +env: Fl.Val, kf: List<&2, Cd.Frame>) -> Maybe<&2, List<&2, Cd.Frame>>:
  match ps:
    case Nil{}:
      Some{kf}
    case Con{Dr.Push{h, as}, rest}:
      Push.den(Fl.Atom.vals(env, as), h, E, Pushes.den(rest, E, env, kf))

# no list goes from one of the pushes ps to the next one
def Later.fine(ps: List<&2, Dr.Push>, +E: D.Env, +env: Fl.Val, +kf: List<&2, Cd.Frame>) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{h, rest}:
      Bool.not(D.Tops.waits(Pushes.den(Con{h, rest}, E, env, kf)))

def Tails(ps: List<&2, Dr.Push>, +E: D.Env, +env: Fl.Val, +kf: List<&2, Cd.Frame>) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{_, +rest}:
      Bool.and(Later.fine(rest, E, env, kf), Tails(rest, E, env, kf))

# the end e gives no list to the frames gs. That a value which it returns is none, K says (drive_end.bend)
def End.plain(e: Dr.End, -gs: List<&2, Cd.Frame>) -> Data:
  match e:
    case Dr.End.ret{_}:
      Unit
    case Dr.End.stuck{}:
      Unit
    case Dr.End.none{}:
      Unit
    case _:
      Plain(gs)

def First.plain(ps: List<&2, Dr.Push>, e: Dr.End, -gs: List<&2, Cd.Frame>) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{_, _}:
      End.plain(e, gs)

# the values at the atoms
def Atom.is(-E: D.Env, -env: Fl.Val, -a: Fl.Atom, -v: Cd.Val) -> Data:
  Is(D.Vals.den(Fl.Atom.val(env, a), E), v)

# the value of a term at the atom
def Atom.term(-E: D.Env, -env: Fl.Val, -a: Fl.Atom, -v: Cd.Val) -> Data:
  P2(Atom.is(E, env, a, v), True(Ks.Val.is_term(v)))

def Atoms.are(-E: D.Env, -env: Fl.Val, -as: List<&2, Fl.Atom>, -vs: Fl.Val, -xs: Cd.Val) -> Data:
  P2({Fl.Atom.vals(env, as) == Some{vs} : Maybe<&2, Fl.Val>}, Is(D.Val.den(E, vs), xs))

# after a step or more since the start of the block, the run is at p, and it held w
# words but for c
def Goes(-x: Cx, -p: Cd.Step, -c: Nat, -w: Nat) -> Data:
  Sigma<&2, &2, Nat, n => P3(True(Nat.is_lt(Cx.start(x), n)), {Cx.at(x, n) == p : Cd.Step}, Held(x, n, c, w))>

# the words of a value, and of the frames
def Hands(v: Cd.Val, gs: List<&2, Cd.Frame>) -> Nat:
  Nat.add(Sp.Val.words(v, False{}), Sp.Frames.words(gs))

# the template of the block where the calls of the def d go
def Call.tpl(d: Cd.Def, E: D.Env, k: List<&2, Word(8n)>) -> Dr.Tpl:
  Dr.Def.entry(D.Args.of(D.Env.book(E), k), Dr.Def.code(d))

# the words of the values xs, each one counted alone, and of the frames
def Gives(xs: Cd.Val, gs: List<&2, Cd.Frame>) -> Nat:
  Nat.add(Sp.Val.words(xs, True{}), Sp.Frames.words(gs))

# after n steps, the run is where a block of the template t starts with the values vs
# on the frames gs; and K held what the block needs, and what it gets, but for one word
# of the value that a frame's block ignores
def Place(-t: Dr.Tpl, -x: Cx, -n: Nat, -vs: Fl.Val, -gs: List<&2, Cd.Frame>) -> Data:
  P3(At(x, n, D.Tpl.pos(t, Cx.env(x), vs, gs)), Held(x, n, 4n, D.Tpl.words(t, Cx.env(x), vs, gs)),
    Sigma<&2, &2, Cd.Val, ys => P2(Is(D.Val.den(Cx.env(x), vs), ys), Held(x, n, 5n, Gives(ys, gs)))>)

# the same after a step or more since the start of the block
def Enters(-t: Dr.Tpl, -x: Cx, -vs: Fl.Val, -gs: List<&2, Cd.Frame>) -> Data:
  Sigma<&2, &2, Nat, n => P2(True(Nat.is_lt(Cx.start(x), n)), Place(t, x, n, vs, gs))>

# the words of the environment and the frames at the place p
def Step.size(p: Cd.Step) -> Nat:
  match p:
    case Cd.Step.next{Cd.State{_, e, fs}}:
      Nat.add(Sp.Val.words(e, True{}), Sp.Frames.words(fs))
    case _:
      0n

# the same for a call of a def, where K held the list of all arguments too
def Calls(-t: Dr.Tpl, -x: Cx, -vs: Fl.Val, -gs: List<&2, Cd.Frame>) -> Data:
  Sigma<&2, &2, Nat, n => P3(True(Nat.is_lt(Cx.start(x), n)), Place(t, x, n, vs, gs), Held(x, n, 4n, Step.size(Cx.at(x, n))))>

def Tpl.way(t: Dr.Tpl) -> Fl.Way:
  match t:
    case Dr.Tpl{w, _, _, _}:
      w

# the end e is right on the frames gs
def End.is(e: Dr.End, -x: Cx, -env: Fl.Val, -gs: List<&2, Cd.Frame>) -> Data:
  match e:
    case Dr.End.ret{a}:
      Sigma<&2, &2, Cd.Val, v => P2(Atom.term(Cx.env(x), env, a, v), Goes(x, Cd.Step.ret(v, gs), 4n, Hands(v, gs)))>
    case Dr.End.eval{a}:
      Sigma<&2, &2, Cd.Val, v => P2(Atom.term(Cx.env(x), env, a, v), Goes(x, Cd.Step.eval(v, gs), 0n, Hands(v, gs)))>
    case Dr.End.app{d, f, a}:
      Sigma<&2, &2, Cd.Val, u => Sigma<&2, &2, Cd.Val, v => P4(Atom.term(Cx.env(x), env, f, u), Atom.term(Cx.env(x), env, a, v),
        Goes(x, Cd.Step.app(Cx.defs(x), d, u, v, gs), 0n, Nat.add(Sp.Val.words(u, False{}), Hands(v, gs))), Had(x, Cd.Step.app(Cx.defs(x), d, u, v, gs), gs))>>
    case Dr.End.min{a, b}:
      Sigma<&2, &2, Cd.Val, u => Sigma<&2, &2, Cd.Val, v => P4(Atom.term(Cx.env(x), env, a, u), Atom.term(Cx.env(x), env, b, v),
        Goes(x, Cd.Step.min(u, v, gs), 0n, Nat.add(Sp.Val.words(u, False{}), Hands(v, gs))), Made(x, gs))>>
    case Dr.End.call{k, as}:
      Sigma<&2, &2, Fl.Val, vs => Sigma<&2, &2, Cd.Def, d =>
        P3({Fl.Atom.vals(env, as) == Some{vs} : Maybe<&2, Fl.Val>}, {Cd.Def.find(Cx.defs(x), k) == Some{d} : Maybe<&2, Cd.Def>}, Calls(Call.tpl(d, Cx.env(x), k), x, vs, gs))>>
    case Dr.End.goto{h, as}:
      Sigma<&2, &2, Fl.Val, vs => P2({Fl.Atom.vals(env, as) == Some{vs} : Maybe<&2, Fl.Val>}, Enters(h, x, vs, gs))>
    case Dr.End.box{h, as}:
      Sigma<&2, &2, Fl.Val, vs => P3({Fl.Atom.vals(env, as) == Some{vs} : Maybe<&2, Fl.Val>}, {Tpl.way(h) == Fl.Way.frame{} : Fl.Way}, Enters(h, x, Fl.Val.con{Fl.Val.rfl{}, vs}, gs))>
    case Dr.End.stuck{}:
      Stuck(x)
    case Dr.End.none{}:
      Unit

# Acts that are right
# -------------------

# the function or the thunk of the template h, with the values vs, which are xs in K
def Clo.den(h: Dr.Tpl, kd: List<&2, Cd.Def>, vs: Fl.Val, xs: Cd.Val) -> Maybe<&2, Cd.Val>:
  match h:
    case Dr.Tpl{Fl.Way.fun{d}, b, t, sl}:
      D.Fun.den(Some{Dr.Tpl{Fl.Way.fun{d}, b, t, sl}}, kd, D.Fit.terms{}, vs, Some{xs})
    case h0:
      D.Exp.den(Some{h0}, kd, D.Fit.terms{}, vs, Some{xs})

# the name i of the state s stands for the closure of h with the values as
def Hold.is(-h: Dr.Tpl, -as: List<&2, Fl.Atom>, -i: Nat, -nd: Dr.Node, -s: Dr.St, -x: Cx, -env: Fl.Val) -> Data:
  Sigma<&2, &2, D.Rho(), r => Sigma<&2, &2, Nat, n => Sigma<&2, &2, Fl.Val, vs => Sigma<&2, &2, Cd.Val, xs => Sigma<&2, &2, Cd.Val, v =>
    P5(StOk(s, x, env, r, n), Atoms.are(Cx.env(x), env, as, vs, xs), Is(Clo.den(h, Cx.defs(x), vs, xs), v), Is(D.Rho.at(r, i), v),
      P2(True(Node.is_closure(nd)), Is(D.Node.den(Cx.defs(x), r, nd), v)))>>>>>

# the act a is right for the values env
def Act.is(a: Dr.Act, -x: Cx, +env: Fl.Val) -> Data:
  match a:
    case Dr.Act.step{s}:
      Right(s, x, env)
    # a number that an operation makes, and that no word holds, was held by K
    case Dr.Act.bind{+b, s}:
      P2(Ran.is(Bind.ran(b, env), x, s), Ever(x, Fs.State.words(Fl.State{Dr.Bind.code(b, Fl.Code.stuck{}), env, Nil{}})))
    case Dr.Act.hold{h, as, i, nd, s}:
      Hold.is(h, as, i, nd, s, x, env)
    case Dr.Act.fork{f, h, m}:
      Way.is(Fork.way(f, env), x, env, h, m)
    case Dr.Act.guard{t, a0, s}:
      P2(True(Cx.plain(x)), Guard.is(Fl.Atom.val(env, a0), t, x, env, s))
    case Dr.Act.shape{a0, k, i, y, z, s, m, g}:
      P3(True(Cx.plain(x)), Shape.is(Fl.Atom.val(env, a0), x, env, a0, k, i, y, z, s, m), Right(g, x, env))
    case Dr.Act.ask{_, _, yes, no}:
      P2(Right(yes, x, env), Right(no, x, env))
    case Dr.Act.memo{s}:
      Right(s, x, env)
    case Dr.Act.end{+ps, +e}:
      Sigma<&2, &2, List<&2, Cd.Frame>, gs => P4({Pushes.den(ps, Cx.env(x), env, Cx.frames(x)) == Some{gs} : Maybe<&2, List<&2, Cd.Frame>>}, True(Tails(ps, Cx.env(x), env, Cx.frames(x))), First.plain(ps, e, gs), End.is(e, x, env, gs))>
    case _:
      Unit

# Starts of blocks
# ----------------

# a block of the template t starts with the values env on the frames fs of Flow, and
# the run of K is there
def Starts(-t: Dr.Tpl, -x: Cx, -env: Fl.Val, -fs: List<&2, Fl.Frame>) -> Data:
  P2({D.Stack.den(Cx.env(x), fs) == Some{Cx.frames(x)} : Maybe<&2, List<&2, Cd.Frame>>}, Place(t, x, Cx.start(x), env, Cx.frames(x)))

# What is known of the defs
# -------------------------
#
# The optimizer of a def sees what is known of the defs that this one names (Dr.Ctx),
# which is a part of what is known of the whole book.

# the optimizer knows all of i, or nothing
def Info.part(i: Maybe<&2, Fc.Info>, -j: Maybe<&2, Fc.Info>) -> Data:
  match i:
    case Some{i0}:
      {j == Some{i0} : Maybe<&2, Fc.Info>}
    case None{}:
      Unit

# what the proof needs of the name k
def Name.known(~limits: Cfg.Limits, +cx: Dr.Ctx, -E: D.Env, +k: List<&2, Word(8n)>) -> Data:
  Info.part(Dr.Ctx.info(cx, k), D.Info.of(~limits, D.Env.book(E), k))

# the def at hand is a def of the book
def Ctx.own(cx: Dr.Ctx, -E: D.Env) -> Data:
  match cx:
    case Dr.Ctx{_, d, _}:
      {Cd.Def.find(D.Env.defs(E), Cd.Def.name(d)) == Some{d} : Maybe<&2, Cd.Def>}

# what the optimizer knows, in the book of E. An act looks at one name
def Ctx.fits(~limits: Cfg.Limits, +cx: Dr.Ctx, -E: D.Env) -> Type:
  Sigma<&1, &1, Ctx.own(cx, E), _ => @+k: List<&2, Word(8n)> -> Name.known(~limits, cx, E, k)>
