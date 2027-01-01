# What a task of the lanes does: the way of Flow through a block
# ==============================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/alike.bend as A
import ../../../../Compiler/Native/proofs/acts.bend as Ac
import ../../../../Compiler/Native/proofs/exits.bend as Ex
import ../../../../Compiler/Native/proofs/walk.bend as Wa
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_path.bend as P
import ../../../../Compiler/Select/proofs/lanes_flag.bend as Fg
import ./lanes_state.bend as T

def Code.of(s: Fl.State) -> Fl.Code:
  match s:
    case Fl.State{c, _, _}:
      c

# where the call beside r starts, on the frames fs
def Start(r: Nc.Beside, fs: P.Fs()) -> Fl.State:
  match r:
    case Nc.Beside{c, e, _, g, _, js}:
      Fl.State{c, e, Con{g, P.On(js, fs)}}

def start.go(r: Nc.Beside, +fs: P.Fs()) -> {T.Beside.go(r, fs) == Fl.Step.next{Start(r, fs)} : Fl.Step}:
  match r:
    case Nc.Beside{_, _, _, _, _, _}:
      {==}

def start.frames(r: Nc.Beside, +fs: P.Fs()) -> {Ss.Step.frames(Fl.Step.next{Start(r, fs)}) == Nc.Beside.frames(r, fs) : P.Fs()}:
  match r:
    case Nc.Beside{_, _, _, _, _, _}:
      {==}

# Steps inside a block
# --------------------

def goes.up(+m: Nat, +bs: P.Bls(), +c: Fl.Code, +e: Fl.Val, +js: P.Fs(), +t: Fl.State, +s: Fl.Step, l: A.F(Ex.Leaver(c)), q: {Fl.State.step(bs, Fl.State{c, e, js}) == s : Fl.Step}, h: Fg.Goes(m, bs, s, t)) -> Fg.Goes(1n+m, bs, Wa.St(c, e, js), t):
  %Equal.sym(Bool, Ex.Leaver(c), False{}, l) : {Fg.Inner.on(_, u => Fg.Inner.at(m, bs, Fl.State.step(bs, Fl.State{c, e, js}))) == Some{t} : Maybe<&2, Fl.State>}
  %Equal.sym(Fl.Step, Fl.State.step(bs, Fl.State{c, e, js}), s, q) : {Fg.Inner.at(m, bs, _) == Some{t} : Maybe<&2, Fl.State>}
  h

# a run that goes further than t goes on from t. u is where a call is made, and t is before that
def Rest(+i: Nat, +bs: P.Bls(), +t: Fl.State, +u: Fl.State) -> Type:
  Sigma<Nat, j => Fg.Goes(j, bs, Fl.Step.next{t}, u)>

def split.on(b: Bool, +n: Nat, +i: Nat, +bs: P.Bls(), +c: Fl.Code, +e: Fl.Val, +js: P.Fs(), +t: Fl.State, +u: Fl.State, +l: {Ex.Leaver(c) == b : Bool},
  h: Fg.Goes(1n+n, bs, Wa.St(c, e, js), t), g: Fg.Goes(1n+i, bs, Wa.St(c, e, js), u), ih: Fg.Goes(n, bs, Fl.State.step(bs, Fl.State{c, e, js}), t) -> Fg.Goes(i, bs, Fl.State.step(bs, Fl.State{c, e, js}), u) -> Rest(i, bs, t, u)) -> Rest(1n+i, bs, t, u):
  match b:
    case True{}:
      Fg.goes.out(Rest(1n+i, bs, t, u), n, bs, c, e, js, t, l, h)
    case False{}:
      ih(Fg.goes.step(n, bs, c, e, js, t, Fl.State.step(bs, Fl.State{c, e, js}), l, {==}, h), Fg.goes.step(i, bs, c, e, js, u, Fl.State.step(bs, Fl.State{c, e, js}), l, {==}, g))

def no.goes(-G: Type, n: Nat, +bs: P.Bls(), +v: Fl.Val, +t: Fl.State, h: Fg.Goes(n, bs, Fl.Step.done{v}, t)) -> G:
  match n:
    case 0n:
      K.none.some(Fl.State, G, t, h)
    case 1n+_:
      K.none.some(Fl.State, G, t, h)

def split(n: Nat, i: Nat, +bs: P.Bls(), s: Fl.Step, +t: Fl.State, +u: Fl.State, +l: A.T(Ex.Leaver(Code.of(u))), +h: Fg.Goes(n, bs, s, t), +g: Fg.Goes(i, bs, s, u)) -> Rest(i, bs, t, u):
  match n i s:
    case 0n +i0 Fl.Step.next{+s0}:
      (i0, (%K.some.inj(Fl.State, s0, t, h) : Fg.Goes(i0, bs, Fl.Step.next{_}, u); g))
    case 1n+(+m) 0n Fl.Step.next{Fl.State{+c, +e, +js}}:
      Fg.goes.out(Rest(0n, bs, t, u), m, bs, c, e, js, t, (%Equal.sym(Fl.State, Fl.State{c, e, js}, u, K.some.inj(Fl.State, Fl.State{c, e, js}, u, g)) : A.T(Ex.Leaver(Code.of(_))); l), h)
    case 1n+(+m) 1n+(+k) Fl.Step.next{Fl.State{+c, +e, +js}}:
      split.on(Ex.Leaver(c), m, k, bs, c, e, js, t, u, {==}, h, g, a => b => split(m, k, bs, Fl.State.step(bs, Fl.State{c, e, js}), t, u, l, a, b))
    case +n0 +i0 Fl.Step.done{+v}:
      no.goes(Rest(i0, bs, t, u), n0, bs, v, t, h)
    case +n0 +i0 Fl.Step.stuck{}:
      Fg.goes.stuck(Rest(i0, bs, t, u), n0, bs, t, h)
    case +n0 +i0 Fl.Step.wrong{}:
      Fg.goes.not(Rest(i0, bs, t, u), n0, bs, t, h)

# such a way takes none of the frames below it
def path.on(b: Bool, +n: Nat, +bs: P.Bls(), +c: Fl.Code, +e: Fl.Val, +js: P.Fs(), +t: Fl.State, +l: {Ex.Leaver(c) == b : Bool}, h: Fg.Goes(1n+n, bs, Wa.St(c, e, js), t),
  ih: Fg.Goes(n, bs, Fl.State.step(bs, Fl.State{c, e, js}), t) -> Ss.Path(n, bs, Fl.State.step(bs, Fl.State{c, e, js}), t)) -> Ss.Path(1n+n, bs, Wa.St(c, e, js), t):
  match b:
    case True{}:
      Fg.goes.out(Ss.Path(1n+n, bs, Wa.St(c, e, js), t), n, bs, c, e, js, t, l, h)
    case False{}:
      P.step(bs, n, Fl.State{c, e, js}, t, l, ih(Fg.goes.step(n, bs, c, e, js, t, Fl.State.step(bs, Fl.State{c, e, js}), l, {==}, h)))

def path(n: Nat, +bs: P.Bls(), s: Fl.Step, +t: Fl.State, +h: Fg.Goes(n, bs, s, t)) -> Ss.Path(n, bs, s, t):
  match n s:
    case 0n Fl.Step.next{+s0}:
      %K.some.inj(Fl.State, s0, t, h) : Ss.Path(0n, bs, Fl.Step.next{s0}, _)
      P.here(bs, s0)
    case 1n+(+m) Fl.Step.next{Fl.State{+c, +e, +js}}:
      path.on(Ex.Leaver(c), m, bs, c, e, js, t, {==}, h, g => path(m, bs, Fl.State.step(bs, Fl.State{c, e, js}), t, g))
    case +n0 Fl.Step.done{+v}:
      no.goes(Ss.Path(n0, bs, Fl.Step.done{v}, t), n0, bs, v, t, h)
    case +n0 Fl.Step.stuck{}:
      Fg.goes.stuck(Ss.Path(n0, bs, Fl.Step.stuck{}, t), n0, bs, t, h)
    case +n0 Fl.Step.wrong{}:
      Fg.goes.not(Ss.Path(n0, bs, Fl.Step.wrong{}, t), n0, bs, t, h)

# The way to the call beside
# --------------------------

def MB() -> Data:
  Maybe<&2, Nc.Beside>

def Way(+bs: P.Bls(), +s: Fl.Step, +t: Fl.State) -> Type:
  Sigma<Nat, n => Fg.Goes(n, bs, s, t)>

def way.up(+bs: P.Bls(), +c: Fl.Code, +e: Fl.Val, +js: P.Fs(), +t: Fl.State, +s: Fl.Step, l: A.F(Ex.Leaver(c)), q: {Fl.State.step(bs, Fl.State{c, e, js}) == s : Fl.Step}, h: Way(bs, s, t)) -> Way(bs, Wa.St(c, e, js), t):
  (+n, g) = h
  (1n+n, goes.up(n, bs, c, e, js, t, s, l, q, g))

# from the state of c on, the search comes to r by steps inside the block, on all frames
def Finds(+k: Nat, +bs: P.Bls()) -> Type:
  @+c: Fl.Code -> @+e: Fl.Val -> @+js: P.Fs() -> @+hs: Nc.Holes() -> @+r: Nc.Beside -> {Nc.Beside.find(k, bs, Wa.St(c, e, js), hs) == Some{r} : MB()} -> @+fs: P.Fs() ->
    Way(bs, Wa.St(c, e, P.On(js, fs)), Start(r, fs))

# the holes after an instruction that is no push
def Next(+m: Nat, +bs: P.Bls(), +c: Fl.Code, +e: Fl.Val, +js: P.Fs(), +r: Nc.Beside) -> Type:
  Sigma<Nc.Holes(), k => {Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{c, e, js}), k) == Some{r} : MB()}>

def or.next(hs: Maybe<&2, Nc.Holes()>, -more: Nc.Holes() -> MB(), +r: Nc.Beside, h: {Nc.Beside.or(None{}, hs, more) == Some{r} : MB()}) -> Sigma<Nc.Holes(), k => {more(k) == Some{r} : MB()}>:
  match hs:
    case Some{+k}:
      (k, h)
    case None{}:
      K.none.some(Nc.Beside, Sigma<Nc.Holes(), k => {more(k) == Some{r} : MB()}>, r, h)

def find.next(c: Fl.Code, +m: Nat, +bs: P.Bls(), +e: Fl.Val, +js: P.Fs(), +hs: Nc.Holes(), +r: Nc.Beside, t: A.T(Ac.Head(c, Nil{})), h: {Nc.Beside.find(1n+m, bs, Wa.St(c, e, js), hs) == Some{r} : MB()}) -> Next(m, bs, c, e, js, r):
  match c:
    case Fl.Code.push{+f, +as, +d}:
      K.ff(Next(m, bs, Fl.Code.push{f, as, d}, e, js, r), t)
    case Fl.Code.op{+o, +d}:
      or.next(Nc.Code.holes(Fl.Code.op{o, d}, Fl.Val.length(e), hs), k => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.op{o, d}, e, js}), k), r, h)
    case Fl.Code.open{+a, +d}:
      or.next(Nc.Code.holes(Fl.Code.open{a, d}, Fl.Val.length(e), hs), k => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.open{a, d}, e, js}), k), r, h)
    case Fl.Code.split{+z, +a, +d}:
      or.next(Nc.Code.holes(Fl.Code.split{z, a, d}, Fl.Val.length(e), hs), k => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.split{z, a, d}, e, js}), k), r, h)
    case Fl.Code.unpair{+a, +d}:
      or.next(Nc.Code.holes(Fl.Code.unpair{a, d}, Fl.Val.length(e), hs), k => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.unpair{a, d}, e, js}), k), r, h)
    case Fl.Code.pair{+z, +a, +d}:
      or.next(Nc.Code.holes(Fl.Code.pair{z, a, d}, Fl.Val.length(e), hs), k => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.pair{z, a, d}, e, js}), k), r, h)
    case Fl.Code.data{+a, +d}:
      or.next(Nc.Code.holes(Fl.Code.data{a, d}, Fl.Val.length(e), hs), k => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.data{a, d}, e, js}), k), r, h)
    case Fl.Code.rfl{+a, +d}:
      or.next(Nc.Code.holes(Fl.Code.rfl{a, d}, Fl.Val.length(e), hs), k => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.rfl{a, d}, e, js}), k), r, h)
    case Fl.Code.norm{+a, +d}:
      or.next(Nc.Code.holes(Fl.Code.norm{a, d}, Fl.Val.length(e), hs), k => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.norm{a, d}, e, js}), k), r, h)
    case Fl.Code.mat{+a, +z, +h1, +m1}:
      or.next(Nc.Code.holes(Fl.Code.mat{a, z, h1, m1}, Fl.Val.length(e), hs), k => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.mat{a, z, h1, m1}, e, js}), k), r, h)
    case Fl.Code.arm{+a, +z, +n1, +h1, +o1, +m1}:
      or.next(Nc.Code.holes(Fl.Code.arm{a, z, n1, h1, o1, m1}, Fl.Val.length(e), hs), k => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.arm{a, z, n1, h1, o1, m1}, e, js}), k), r, h)
    case Fl.Code.more{+a, +h1, +m1}:
      or.next(Nc.Code.holes(Fl.Code.more{a, h1, m1}, Fl.Val.length(e), hs), k => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.more{a, h1, m1}, e, js}), k), r, h)
    case Fl.Code.num{+z, +a, +h1, +m1}:
      or.next(Nc.Code.holes(Fl.Code.num{z, a, h1, m1}, Fl.Val.length(e), hs), k => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.num{z, a, h1, m1}, e, js}), k), r, h)
    case Fl.Code.test{+z, +a, +b, +h1, +m1}:
      or.next(Nc.Code.holes(Fl.Code.test{z, a, b, h1, m1}, Fl.Val.length(e), hs), k => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.test{z, a, b, h1, m1}, e, js}), k), r, h)
    case Fl.Code.len{+a, +h1, +m1}:
      or.next(Nc.Code.holes(Fl.Code.len{a, h1, m1}, Fl.Val.length(e), hs), k => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.len{a, h1, m1}, e, js}), k), r, h)
    case Fl.Code.at{+a, +k1, +i1, +h1, +m1}:
      or.next(Nc.Code.holes(Fl.Code.at{a, k1, i1, h1, m1}, Fl.Val.length(e), hs), k => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.at{a, k1, i1, h1, m1}, e, js}), k), r, h)
    case Fl.Code.put{+a, +k1, +i1, +x1, +h1, +m1}:
      or.next(Nc.Code.holes(Fl.Code.put{a, k1, i1, x1, h1, m1}, Fl.Val.length(e), hs), k => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.put{a, k1, i1, x1, h1, m1}, e, js}), k), r, h)
    case Fl.Code.ret{+a}:
      or.next(Nc.Code.holes(Fl.Code.ret{a}, Fl.Val.length(e), hs), k => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.ret{a}, e, js}), k), r, h)
    case Fl.Code.eval{+a}:
      or.next(Nc.Code.holes(Fl.Code.eval{a}, Fl.Val.length(e), hs), k => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.eval{a}, e, js}), k), r, h)
    case Fl.Code.app{+z, +a, +b}:
      or.next(Nc.Code.holes(Fl.Code.app{z, a, b}, Fl.Val.length(e), hs), k => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.app{z, a, b}, e, js}), k), r, h)
    case Fl.Code.apply{+z, +a, +b}:
      or.next(Nc.Code.holes(Fl.Code.apply{z, a, b}, Fl.Val.length(e), hs), k => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.apply{z, a, b}, e, js}), k), r, h)
    case Fl.Code.jump{+a, +b}:
      or.next(Nc.Code.holes(Fl.Code.jump{a, b}, Fl.Val.length(e), hs), k => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.jump{a, b}, e, js}), k), r, h)
    case Fl.Code.min{+a, +b}:
      or.next(Nc.Code.holes(Fl.Code.min{a, b}, Fl.Val.length(e), hs), k => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.min{a, b}, e, js}), k), r, h)
    case Fl.Code.stuck{}:
      or.next(Nc.Code.holes(Fl.Code.stuck{}, Fl.Val.length(e), hs), k => Nc.Beside.find(m, bs, Fl.State.step(bs, Fl.State{Fl.Code.stuck{}, e, js}), k), r, h)

def find.act(o: Ac.Act, +m: Nat, +bs: P.Bls(), +c: Fl.Code, +e: Fl.Val, +js: P.Fs(), +k: Nc.Holes(), +r: Nc.Beside, +fs: P.Fs(), +l: A.F(Ex.Leaver(c)), +g: {Fl.State.step(bs, Fl.State{c, e, P.On(js, fs)}) == Ac.Act.step(o, e, P.On(js, fs)) : Fl.Step},
  h: {Nc.Beside.find(m, bs, Ac.Act.step(o, e, js), k) == Some{r} : MB()}, ih: Finds(m, bs)) -> Way(bs, Wa.St(c, e, P.On(js, fs)), Start(r, fs)):
  match o:
    case Ac.Act.stay{+c2}:
      way.up(bs, c, e, P.On(js, fs), Start(r, fs), Wa.St(c2, e, P.On(js, fs)), l, g, ih(c2, e, js, k, r, h, fs))
    case Ac.Act.bind{+c2, +vs}:
      way.up(bs, c, e, P.On(js, fs), Start(r, fs), Wa.St(c2, Fl.Val.append(e, vs), P.On(js, fs)), l, g, ih(c2, Fl.Val.append(e, vs), js, k, r, h, fs))
    case Ac.Act.stuck{}:
      Wa.not.found(Way(bs, Wa.St(c, e, P.On(js, fs)), Start(r, fs)), Nc.Beside.find(m, bs, Fl.Step.stuck{}, k), Nc.Beside.find(m, bs, Fl.Step.stuck{}, k), r, {==}, Wa.find.stuck(m, bs, k), h)
    case Ac.Act.wrong{}:
      Wa.not.found(Way(bs, Wa.St(c, e, P.On(js, fs)), Start(r, fs)), Nc.Beside.find(m, bs, Fl.Step.wrong{}, k), Nc.Beside.find(m, bs, Fl.Step.wrong{}, k), r, {==}, Wa.find.wrong(m, bs, k), h)

def find.inner(+m: Nat, +bs: P.Bls(), +c: Fl.Code, +e: Fl.Val, +js: P.Fs(), +r: Nc.Beside, +fs: P.Fs(), +l: A.F(Ex.Leaver(c)), +t: A.T(Ac.Head(c, Nil{})), n: Next(m, bs, c, e, js, r), ih: Finds(m, bs)) -> Way(bs, Wa.St(c, e, P.On(js, fs)), Start(r, fs)):
  (+k, h) = n
  find.act(Fg.Which(bs, c, e, t), m, bs, c, e, js, k, r, fs, l, Fg.which.step(bs, c, e, t, Fg.Which(bs, c, e, t), {==}, P.On(js, fs)),
    (%Fg.which.step(bs, c, e, t, Fg.Which(bs, c, e, t), {==}, js) : {Nc.Beside.find(m, bs, _, k) == Some{r} : MB()}; h), ih)

# the push of a frame: it is the one of the call beside, or the search goes on
def find.with(ok: Bool, v: A.MV(), +m: Nat, +bs: P.Bls(), +g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +e: Fl.Val, +js: P.Fs(), +hs: Nc.Holes(), +r: Nc.Beside, +fs: P.Fs(),
  +q: {Fl.State.step(bs, Fl.State{Fl.Code.push{g, as, d}, e, P.On(js, fs)}) == Fl.Step.with(v, vs => Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{g, vs}, P.On(js, fs)}}}) : Fl.Step},
  h: {Nc.Beside.or(Nc.Beside.with(ok, v, g, as, d, e, hs, js), Some{hs}, k => Nc.Beside.find(m, bs, Fl.Step.with(v, vs => Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{g, vs}, js}}}), k)) == Some{r} : MB()}, ih: Finds(m, bs)) ->
  Way(bs, Wa.St(Fl.Code.push{g, as, d}, e, P.On(js, fs)), Start(r, fs)):
  match ok v:
    case True{} Some{+ws}:
      %K.some.inj(Nc.Beside, Nc.Beside{d, e, hs, Fl.Frame{g, ws}, Nc.Holes.frame(as, hs), js}, r, h) : Way(bs, Wa.St(Fl.Code.push{g, as, d}, e, P.On(js, fs)), Start(_, fs))
      (1n, goes.up(0n, bs, Fl.Code.push{g, as, d}, e, P.On(js, fs), Fl.State{d, e, Con{Fl.Frame{g, ws}, P.On(js, fs)}}, Wa.St(d, e, Con{Fl.Frame{g, ws}, P.On(js, fs)}), {==}, q, {==}))
    case False{} Some{+ws}:
      way.up(bs, Fl.Code.push{g, as, d}, e, P.On(js, fs), Start(r, fs), Wa.St(d, e, Con{Fl.Frame{g, ws}, P.On(js, fs)}), {==}, q, ih(d, e, Con{Fl.Frame{g, ws}, js}, hs, r, h, fs))
    case True{} None{}:
      Wa.not.found(Way(bs, Wa.St(Fl.Code.push{g, as, d}, e, P.On(js, fs)), Start(r, fs)), Nc.Beside.find(m, bs, Fl.Step.wrong{}, hs), Nc.Beside.find(m, bs, Fl.Step.wrong{}, hs), r, {==}, Wa.find.wrong(m, bs, hs), h)
    case False{} None{}:
      Wa.not.found(Way(bs, Wa.St(Fl.Code.push{g, as, d}, e, P.On(js, fs)), Start(r, fs)), Nc.Beside.find(m, bs, Fl.Step.wrong{}, hs), Nc.Beside.find(m, bs, Fl.Step.wrong{}, hs), r, {==}, Wa.find.wrong(m, bs, hs), h)

def find.leaver(c: Fl.Code, -G: Type, +m: Nat, +bs: P.Bls(), +e: Fl.Val, +js: P.Fs(), +hs: Nc.Holes(), +r: Nc.Beside, l: A.T(Ex.Leaver(c)), h: {Nc.Beside.find(1n+m, bs, Wa.St(c, e, js), hs) == Some{r} : MB()}) -> G:
  match c:
    case Fl.Code.op{_, _}:
      K.ff(G, l)
    case Fl.Code.open{_, _}:
      K.ff(G, l)
    case Fl.Code.split{_, _, _}:
      K.ff(G, l)
    case Fl.Code.unpair{_, _}:
      K.ff(G, l)
    case Fl.Code.pair{_, _, _}:
      K.ff(G, l)
    case Fl.Code.data{_, _}:
      K.ff(G, l)
    case Fl.Code.rfl{_, _}:
      K.ff(G, l)
    case Fl.Code.norm{_, _}:
      K.ff(G, l)
    case Fl.Code.mat{_, _, _, _}:
      K.ff(G, l)
    case Fl.Code.arm{_, _, _, _, _, _}:
      K.ff(G, l)
    case Fl.Code.more{_, _, _}:
      K.ff(G, l)
    case Fl.Code.num{_, _, _, _}:
      K.ff(G, l)
    case Fl.Code.test{_, _, _, _, _}:
      K.ff(G, l)
    case Fl.Code.len{_, _, _}:
      K.ff(G, l)
    case Fl.Code.at{_, _, _, _, _}:
      K.ff(G, l)
    case Fl.Code.put{_, _, _, _, _, _}:
      K.ff(G, l)
    case Fl.Code.ret{_}:
      K.none.some(Nc.Beside, G, r, h)
    case Fl.Code.eval{_}:
      K.none.some(Nc.Beside, G, r, h)
    case Fl.Code.app{_, _, _}:
      K.none.some(Nc.Beside, G, r, h)
    case Fl.Code.apply{_, _, _}:
      K.none.some(Nc.Beside, G, r, h)
    case Fl.Code.jump{_, _}:
      K.none.some(Nc.Beside, G, r, h)
    case Fl.Code.min{_, _}:
      K.none.some(Nc.Beside, G, r, h)
    case Fl.Code.stuck{}:
      K.none.some(Nc.Beside, G, r, h)
    case Fl.Code.push{_, _, _}:
      K.ff(G, l)

def find.way(+m: Nat, +bs: P.Bls(), +c: Fl.Code, +e: Fl.Val, +js: P.Fs(), +hs: Nc.Holes(), +r: Nc.Beside, +fs: P.Fs(), h: {Nc.Beside.find(1n+m, bs, Wa.St(c, e, js), hs) == Some{r} : MB()}, w: P.Way(c), ih: Finds(m, bs)) ->
  Way(bs, Wa.St(c, e, P.On(js, fs)), Start(r, fs)):
  match w:
    case Inl{Tuple{+t, Tuple{+l, _}}}:
      find.inner(m, bs, c, e, js, r, fs, l, t, find.next(c, m, bs, e, js, hs, r, t, h), ih)
    case Inr{Inl{l}}:
      find.leaver(c, Way(bs, Wa.St(c, e, P.On(js, fs)), Start(r, fs)), m, bs, e, js, hs, r, l, h)
    case Inr{Inr{Tuple{+g, Tuple{+as, Tuple{+d, +q}}}}}:
      %Equal.sym(Fl.Code, c, Fl.Code.push{g, as, d}, q) : Way(bs, Wa.St(_, e, P.On(js, fs)), Start(r, fs))
      find.with(Nc.Reads.is_beside(Nc.Code.scan(d, Fl.Val.length(e), hs, Nil{})), Fl.Atom.vals(e, as), m, bs, g, as, d, e, js, hs, r, fs, {==}, (%q : {Nc.Beside.find(1n+m, bs, Wa.St(_, e, js), hs) == Some{r} : MB()}; h), ih)

def finds(k: Nat, +bs: P.Bls()) -> Finds(k, bs):
  match k:
    case 0n:
      +c => +e => +js => +hs => +r => h => +fs => K.none.some(Nc.Beside, Way(bs, Wa.St(c, e, P.On(js, fs)), Start(r, fs)), r, h)
    case 1n+(+m):
      +c => +e => +js => +hs => +r => h => +fs => find.way(m, bs, c, e, js, hs, r, fs, h, P.way(c), finds(m, bs))

def start.finds(ok: Bool, +k: Nat, +bs: P.Bls(), +c: Fl.Code, +vs: Fl.Val, +hs: Nc.Holes(), +r: Nc.Beside, +fs: P.Fs(), h: {Nc.Beside.find(k, bs, Fl.Step.start(ok, c, vs, Nil{}), hs) == Some{r} : MB()}) -> Way(bs, Fl.Step.start(ok, c, vs, fs), Start(r, fs)):
  match ok:
    case True{}:
      finds(k, bs)(c, vs, Nil{}, hs, r, h, fs)
    case False{}:
      Wa.not.found(Way(bs, Fl.Step.wrong{}, Start(r, fs)), Nc.Beside.find(k, bs, Fl.Step.wrong{}, hs), Nc.Beside.find(k, bs, Fl.Step.wrong{}, hs), r, {==}, Wa.find.wrong(k, bs, hs), h)

def enter.finds(b: Maybe<&2, Fl.Block>, +k: Nat, +bs: P.Bls(), +vs: Fl.Val, +hs: Nc.Holes(), +r: Nc.Beside, +fs: P.Fs(), h: {Nc.Beside.find(k, bs, Fl.Step.enter(b, Fl.Way.frame{}, vs, Nil{}), hs) == Some{r} : MB()}) ->
  Way(bs, Fl.Step.enter(b, Fl.Way.frame{}, vs, fs), Start(r, fs)):
  match b:
    case Some{Fl.Block{_, +w, +n, +c}}:
      start.finds(Fl.Way.is_eq(w, Fl.Way.frame{}) && Nat.is_eq(n, Fl.Val.length(vs)), k, bs, c, vs, hs, r, fs, h)
    case None{}:
      Wa.not.found(Way(bs, Fl.Step.wrong{}, Start(r, fs)), Nc.Beside.find(k, bs, Fl.Step.wrong{}, hs), Nc.Beside.find(k, bs, Fl.Step.wrong{}, hs), r, {==}, Wa.find.wrong(k, bs, hs), h)

# THE WAY TO THE CALL BESIDE stays in the block of the frame that got the value x
def beside.goes(+k: Nat, +bs: P.Bls(), +hs: Nc.Holes(), f: Fl.Frame, +x: Fl.Val, +r: Nc.Beside, +fs: P.Fs(), h: {Nc.Frame.beside(k, bs, hs, f, x) == Some{r} : MB()}) -> Way(bs, Fl.Step.ret(bs, x, Con{f, fs}), Start(r, fs)):
  match f:
    case Fl.Frame{+g, +vs}:
      enter.finds(Fl.Block.find(bs, g), k, bs, Fl.Val.con{x, vs}, hs, r, fs, h)

def rest.of(+i: Nat, +bs: P.Bls(), +s: Fl.Step, +t: Fl.State, +u: Fl.State, +l: A.T(Ex.Leaver(Code.of(u))), w: Way(bs, s, t), g: Fg.Goes(i, bs, s, u)) -> Rest(i, bs, t, u):
  (+n, h) = w
  split(n, i, bs, s, t, u, l, h, g)

# and what this block calls at last, it calls in the call beside
def beside.rest(+k: Nat, +bs: P.Bls(), +hs: Nc.Holes(), +f: Fl.Frame, +x: Fl.Val, +r: Nc.Beside, +fs: P.Fs(), +i: Nat, +u: Fl.State, +l: A.T(Ex.Leaver(Code.of(u))), h: {Nc.Frame.beside(k, bs, hs, f, x) == Some{r} : MB()}, g: Fg.Goes(i, bs, Fl.Step.ret(bs, x, Con{f, fs}), u)) -> Rest(i, bs, Start(r, fs), u):
  rest.of(i, bs, Fl.Step.ret(bs, x, Con{f, fs}), Start(r, fs), u, l, beside.goes(k, bs, hs, f, x, r, fs, h), g)
