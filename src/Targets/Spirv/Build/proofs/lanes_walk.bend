# The walk from the top frame down to the one below a fork ends with the frame of its call beside
# ===============================================================================================
#
# The machine (../../Machine/group.bend, Below) goes from the top frame down to the frame below F, and keeps the last frame that it saw with the flag 2. In
# the block of F these are the frames whose names Block.sure lists. This frame is the G of the call beside that Frame.beside finds, with the
# same frames below it. Without a frame with the flag 2 the machine makes no use of the fork, so nothing is said then.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/alike.bend as A
import ../../../../Compiler/Native/proofs/acts.bend as Ac
import ../../../../Compiler/Native/proofs/exits.bend as Ex
import ../../../../Compiler/Native/proofs/walk.bend as Wa
import ../../../../Compiler/Native/proofs/calls.bend as Cc
import ../../../../Compiler/Native/proofs/same.bend as Sa
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/forks.bend as Fk
import ../../../../Compiler/Select/proofs/sim_path.bend as P
import ../../../../Compiler/Select/proofs/lanes_path.bend as Lp
import ../../../../Compiler/Select/proofs/lanes_flag.bend as Fg
import ./lanes_tasks_ways.bend as W
import ./lanes_tasks_above.bend as B
import ./lanes_tasks_entries.bend as E
import ../group.bend as Gb

# The frames that the block a marks with the flag 2: Fk.Frames.first
def Marks(a: Fl.Block) -> List<&2, Nc.Rejoin>:
  +b = a
  Fk.Block.sure(b, Nc.Block.waits(b, [0n]))

def Frame.fn(f: Fl.Frame) -> Nt.Fn:
  match f:
    case Fl.Frame{g, _}:
      g

def last.or(m: Maybe<&2, P.Fs()>, ok: Bool, us: P.Fs()) -> Maybe<&2, P.Fs()>:
  match m ok:
    case Some{gs} _:
      Some{gs}
    case None{} True{}:
      Some{us}
    case None{} False{}:
      None{}

# the deepest frame of us with a mark, and those below it
def Walk.last(us: P.Fs(), +ws: List<&2, Nc.Rejoin>) -> Maybe<&2, P.Fs()>:
  match us:
    case Nil{}:
      None{}
    case Con{+f, +rest}:
      last.or(Walk.last(rest, ws), Gb.Rejoins.has(ws, Frame.fn(f)), Con{f, rest})

# STATEMENT: j steps inside the block a of the frame f after it got x, down to the state t. us: the frames that it pushed
def Walk.fine() -> Type:
  @+bs: P.Bls() -> @+f: Nt.Fn -> @+vs: Fl.Val -> @+x: Fl.Val -> @+a: Fl.Block -> @+js: P.Fs() -> @+j: Nat -> @+t: Fl.State ->
    {Fl.Block.find(bs, f) == Some{a} : Maybe<&2, Fl.Block>} -> Fg.Goes(j, bs, Fl.Step.ret(bs, x, Con{Fl.Frame{f, vs}, js}), t) ->
      Sigma<P.Fs(), us => {B.frames.of(t) == P.On(us, js) : P.Fs()} &
        (@+gs: P.Fs() -> {Walk.last(us, Marks(a)) == Some{gs} : Maybe<&2, P.Fs()>} ->
          Sigma<Nc.Beside, r => {Nc.Frame.beside(j, bs, [0n], Fl.Frame{f, vs}, x) == Some{r} : W.MB()} & {Nc.Beside.frames(r, js) == P.On(gs, js) : P.Fs()}>)>

# The same way without the frames below
# -------------------------------------

def env.of(t: Fl.State) -> Fl.Val:
  match t:
    case Fl.State{_, e, _}:
      e

def With(+t: Fl.State, us: P.Fs()) -> Fl.State:
  Fl.State{W.Code.of(t), env.of(t), us}

def Shift(+j: Nat, +bs: P.Bls(), +s: Fl.Step, +js: P.Fs(), +t: Fl.State) -> Data:
  Hp.Ex(P.Fs(), us => Gc.And({B.frames.of(t) == P.On(us, js) : P.Fs()}, Fg.Goes(j, bs, s, With(t, us))))

def Shifts(+j: Nat, +bs: P.Bls()) -> Type:
  @+c: Fl.Code -> @+e: Fl.Val -> @+ks: P.Fs() -> @+js: P.Fs() -> @+t: Fl.State -> Fg.Goes(j, bs, Wa.St(c, e, P.On(ks, js)), t) -> Shift(j, bs, Wa.St(c, e, ks), js, t)

def shift.up(+m: Nat, +bs: P.Bls(), +c: Fl.Code, +e: Fl.Val, +ks: P.Fs(), +js: P.Fs(), +t: Fl.State, +s: Fl.Step, +l: A.F(Ex.Leaver(c)), +q: {Fl.State.step(bs, Fl.State{c, e, ks}) == s : Fl.Step}, h: Shift(m, bs, s, js, t)) -> Shift(1n+m, bs, Wa.St(c, e, ks), js, t):
  (+us, (a, g)) = h
  (us, (a, W.goes.up(m, bs, c, e, ks, With(t, us), s, l, q, g)))

def shift.act(o: Ac.Act, +m: Nat, +bs: P.Bls(), +c: Fl.Code, +e: Fl.Val, +ks: P.Fs(), +js: P.Fs(), +t: Fl.State, +l: A.F(Ex.Leaver(c)), +q: {Fl.State.step(bs, Fl.State{c, e, ks}) == Ac.Act.step(o, e, ks) : Fl.Step},
  h: Fg.Goes(m, bs, Ac.Act.step(o, e, P.On(ks, js)), t), ih: Shifts(m, bs)) -> Shift(1n+m, bs, Wa.St(c, e, ks), js, t):
  match o:
    case Ac.Act.stay{+c2}:
      shift.up(m, bs, c, e, ks, js, t, Wa.St(c2, e, ks), l, q, ih(c2, e, ks, js, t, h))
    case Ac.Act.bind{+c2, +vs}:
      shift.up(m, bs, c, e, ks, js, t, Wa.St(c2, Fl.Val.append(e, vs), ks), l, q, ih(c2, Fl.Val.append(e, vs), ks, js, t, h))
    case Ac.Act.stuck{}:
      Fg.goes.stuck(Shift(1n+m, bs, Wa.St(c, e, ks), js, t), m, bs, t, h)
    case Ac.Act.wrong{}:
      Fg.goes.not(Shift(1n+m, bs, Wa.St(c, e, ks), js, t), m, bs, t, h)

def shift.push(v: A.MV(), +m: Nat, +bs: P.Bls(), +g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +e: Fl.Val, +ks: P.Fs(), +js: P.Fs(), +t: Fl.State,
  +q: {Fl.State.step(bs, Fl.State{Fl.Code.push{g, as, d}, e, ks}) == Fl.Step.with(v, vs => Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{g, vs}, ks}}}) : Fl.Step},
  h: Fg.Goes(m, bs, Fl.Step.with(v, vs => Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{g, vs}, P.On(ks, js)}}}), t), ih: Shifts(m, bs)) -> Shift(1n+m, bs, Wa.St(Fl.Code.push{g, as, d}, e, ks), js, t):
  match v:
    case Some{+ws}:
      shift.up(m, bs, Fl.Code.push{g, as, d}, e, ks, js, t, Wa.St(d, e, Con{Fl.Frame{g, ws}, ks}), {==}, q, ih(d, e, Con{Fl.Frame{g, ws}, ks}, js, t, h))
    case None{}:
      Fg.goes.not(Shift(1n+m, bs, Wa.St(Fl.Code.push{g, as, d}, e, ks), js, t), m, bs, t, h)

def shift.way(+m: Nat, +bs: P.Bls(), +c: Fl.Code, +e: Fl.Val, +ks: P.Fs(), +js: P.Fs(), +t: Fl.State, h: Fg.Goes(1n+m, bs, Wa.St(c, e, P.On(ks, js)), t), w: P.Way(c), ih: Shifts(m, bs)) -> Shift(1n+m, bs, Wa.St(c, e, ks), js, t):
  match w:
    case Inl{Tuple{+n, Tuple{+l, _}}}:
      shift.act(Fg.Which(bs, c, e, n), m, bs, c, e, ks, js, t, l, Fg.which.step(bs, c, e, n, Fg.Which(bs, c, e, n), {==}, ks),
        Fg.goes.step(m, bs, c, e, P.On(ks, js), t, Ac.Act.step(Fg.Which(bs, c, e, n), e, P.On(ks, js)), l, Fg.which.step(bs, c, e, n, Fg.Which(bs, c, e, n), {==}, P.On(ks, js)), h), ih)
    case Inr{Inl{l}}:
      Fg.goes.out(Shift(1n+m, bs, Wa.St(c, e, ks), js, t), m, bs, c, e, P.On(ks, js), t, l, h)
    case Inr{Inr{Tuple{+g, Tuple{+as, Tuple{+d, +q}}}}}:
      %Equal.sym(Fl.Code, c, Fl.Code.push{g, as, d}, q) : Shift(1n+m, bs, Wa.St(_, e, ks), js, t)
      shift.push(Fl.Atom.vals(e, as), m, bs, g, as, d, e, ks, js, t, {==}, Fg.goes.step(m, bs, Fl.Code.push{g, as, d}, e, P.On(ks, js), t, Fl.Step.with(Fl.Atom.vals(e, as), vs => Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{g, vs}, P.On(ks, js)}}}), {==}, {==},
        (%q : Fg.Goes(1n+m, bs, Wa.St(_, e, P.On(ks, js)), t); h)), ih)

def same.state(t: Fl.State, +c: Fl.Code, +e: Fl.Val, +gs: P.Fs(), h: {Some{Fl.State{c, e, gs}} == Some{t} : Maybe<&2, Fl.State>}) -> {Fl.State{c, e, gs} == t : Fl.State}:
  K.some.inj(Fl.State, Fl.State{c, e, gs}, t, h)

def shifts(j: Nat, +bs: P.Bls()) -> Shifts(j, bs):
  match j:
    case 0n:
      +c => +e => +ks => +js => +t => h => (ks, (%same.state(t, c, e, P.On(ks, js), h) : Gc.And({B.frames.of(_) == P.On(ks, js) : P.Fs()}, Fg.Goes(0n, bs, Wa.St(c, e, ks), With(_, ks))); ({==}, {==})))
    case 1n+(+m):
      +c => +e => +ks => +js => +t => h => shift.way(m, bs, c, e, ks, js, t, h, P.way(c), shifts(m, bs))

def shift.start(ok: Bool, +j: Nat, +bs: P.Bls(), +c: Fl.Code, +vs: Fl.Val, +js: P.Fs(), +t: Fl.State, h: Fg.Goes(j, bs, Fl.Step.start(ok, c, vs, js), t)) -> Shift(j, bs, Fl.Step.start(ok, c, vs, Nil{}), js, t):
  match ok:
    case True{}:
      shifts(j, bs)(c, vs, Nil{}, js, t, h)
    case False{}:
      Fg.goes.not(Shift(j, bs, Fl.Step.wrong{}, js, t), j, bs, t, h)

def shift.enter(b: Maybe<&2, Fl.Block>, +j: Nat, +bs: P.Bls(), +vs: Fl.Val, +js: P.Fs(), +t: Fl.State, h: Fg.Goes(j, bs, Fl.Step.enter(b, Fl.Way.frame{}, vs, js), t)) -> Shift(j, bs, Fl.Step.enter(b, Fl.Way.frame{}, vs, Nil{}), js, t):
  match b:
    case Some{Fl.Block{_, +w, +n, +c}}:
      shift.start(Fl.Way.is_eq(w, Fl.Way.frame{}) && Nat.is_eq(n, Fl.Val.length(vs)), j, bs, c, vs, js, t, h)
    case None{}:
      Fg.goes.not(Shift(j, bs, Fl.Step.wrong{}, js, t), j, bs, t, h)

# The state that pushes the frame of the call beside
# --------------------------------------------------

def Beside.js(r: Nc.Beside) -> P.Fs():
  match r:
    case Nc.Beside{_, _, _, _, _, js}:
      js

def Pre(+k: Nat, +bs: P.Bls(), +s: Fl.Step, +r: Nc.Beside) -> Data:
  Hp.Ex(Nat, m => Hp.Ex(Fl.State, q => Gc.And(Fg.Goes(m, bs, s, q), Gc.And(Gc.Le(1n+m, k), {B.frames.of(q) == Beside.js(r) : P.Fs()}))))

def Pres(+k: Nat, +bs: P.Bls()) -> Type:
  @+c: Fl.Code -> @+e: Fl.Val -> @+js: P.Fs() -> @+hs: Nc.Holes() -> @+r: Nc.Beside -> {Nc.Beside.find(k, bs, Wa.St(c, e, js), hs) == Some{r} : W.MB()} -> Pre(k, bs, Wa.St(c, e, js), r)

def pre.up(+k: Nat, +bs: P.Bls(), +c: Fl.Code, +e: Fl.Val, +js: P.Fs(), +r: Nc.Beside, +s: Fl.Step, +l: A.F(Ex.Leaver(c)), +q: {Fl.State.step(bs, Fl.State{c, e, js}) == s : Fl.Step}, h: Pre(k, bs, s, r)) -> Pre(1n+k, bs, Wa.St(c, e, js), r):
  (+m, (+t, (g, (n, f)))) = h
  (1n+m, (t, (W.goes.up(m, bs, c, e, js, t, s, l, q, g), (n, f))))

def pre.act(o: Ac.Act, +m: Nat, +bs: P.Bls(), +c: Fl.Code, +e: Fl.Val, +js: P.Fs(), +k: Nc.Holes(), +r: Nc.Beside, +l: A.F(Ex.Leaver(c)), +g: {Fl.State.step(bs, Fl.State{c, e, js}) == Ac.Act.step(o, e, js) : Fl.Step},
  h: {Nc.Beside.find(m, bs, Ac.Act.step(o, e, js), k) == Some{r} : W.MB()}, ih: Pres(m, bs)) -> Pre(1n+m, bs, Wa.St(c, e, js), r):
  match o:
    case Ac.Act.stay{+c2}:
      pre.up(m, bs, c, e, js, r, Wa.St(c2, e, js), l, g, ih(c2, e, js, k, r, h))
    case Ac.Act.bind{+c2, +vs}:
      pre.up(m, bs, c, e, js, r, Wa.St(c2, Fl.Val.append(e, vs), js), l, g, ih(c2, Fl.Val.append(e, vs), js, k, r, h))
    case Ac.Act.stuck{}:
      Wa.not.found(Pre(1n+m, bs, Wa.St(c, e, js), r), Nc.Beside.find(m, bs, Fl.Step.stuck{}, k), Nc.Beside.find(m, bs, Fl.Step.stuck{}, k), r, {==}, Wa.find.stuck(m, bs, k), h)
    case Ac.Act.wrong{}:
      Wa.not.found(Pre(1n+m, bs, Wa.St(c, e, js), r), Nc.Beside.find(m, bs, Fl.Step.wrong{}, k), Nc.Beside.find(m, bs, Fl.Step.wrong{}, k), r, {==}, Wa.find.wrong(m, bs, k), h)

def pre.inner(+m: Nat, +bs: P.Bls(), +c: Fl.Code, +e: Fl.Val, +js: P.Fs(), +r: Nc.Beside, +l: A.F(Ex.Leaver(c)), +t: A.T(Ac.Head(c, Nil{})), n: W.Next(m, bs, c, e, js, r), ih: Pres(m, bs)) -> Pre(1n+m, bs, Wa.St(c, e, js), r):
  (+k, h) = n
  pre.act(Fg.Which(bs, c, e, t), m, bs, c, e, js, k, r, l, Fg.which.step(bs, c, e, t, Fg.Which(bs, c, e, t), {==}, js), (%Fg.which.step(bs, c, e, t, Fg.Which(bs, c, e, t), {==}, js) : {Nc.Beside.find(m, bs, _, k) == Some{r} : W.MB()}; h), ih)

def pre.with(ok: Bool, v: A.MV(), +m: Nat, +bs: P.Bls(), +g: Nt.Fn, +as: List<&2, Fl.Atom>, +d: Fl.Code, +e: Fl.Val, +js: P.Fs(), +hs: Nc.Holes(), +r: Nc.Beside,
  +q: {Fl.State.step(bs, Fl.State{Fl.Code.push{g, as, d}, e, js}) == Fl.Step.with(v, vs => Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{g, vs}, js}}}) : Fl.Step},
  h: {Nc.Beside.or(Nc.Beside.with(ok, v, g, as, d, e, hs, js), Some{hs}, k => Nc.Beside.find(m, bs, Fl.Step.with(v, vs => Fl.Step.next{Fl.State{d, e, Con{Fl.Frame{g, vs}, js}}}), k)) == Some{r} : W.MB()}, ih: Pres(m, bs)) -> Pre(1n+m, bs, Wa.St(Fl.Code.push{g, as, d}, e, js), r):
  match ok v:
    case True{} Some{+ws}:
      %K.some.inj(Nc.Beside, Nc.Beside{d, e, hs, Fl.Frame{g, ws}, Nc.Holes.frame(as, hs), js}, r, h) : Pre(1n+m, bs, Wa.St(Fl.Code.push{g, as, d}, e, js), _)
      (0n, (Fl.State{Fl.Code.push{g, as, d}, e, js}, ({==}, (K.le.of_zero(m), {==}))))
    case False{} Some{+ws}:
      pre.up(m, bs, Fl.Code.push{g, as, d}, e, js, r, Wa.St(d, e, Con{Fl.Frame{g, ws}, js}), {==}, q, ih(d, e, Con{Fl.Frame{g, ws}, js}, hs, r, h))
    case True{} None{}:
      Wa.not.found(Pre(1n+m, bs, Wa.St(Fl.Code.push{g, as, d}, e, js), r), Nc.Beside.find(m, bs, Fl.Step.wrong{}, hs), Nc.Beside.find(m, bs, Fl.Step.wrong{}, hs), r, {==}, Wa.find.wrong(m, bs, hs), h)
    case False{} None{}:
      Wa.not.found(Pre(1n+m, bs, Wa.St(Fl.Code.push{g, as, d}, e, js), r), Nc.Beside.find(m, bs, Fl.Step.wrong{}, hs), Nc.Beside.find(m, bs, Fl.Step.wrong{}, hs), r, {==}, Wa.find.wrong(m, bs, hs), h)

def pre.way(+m: Nat, +bs: P.Bls(), +c: Fl.Code, +e: Fl.Val, +js: P.Fs(), +hs: Nc.Holes(), +r: Nc.Beside, h: {Nc.Beside.find(1n+m, bs, Wa.St(c, e, js), hs) == Some{r} : W.MB()}, w: P.Way(c), ih: Pres(m, bs)) -> Pre(1n+m, bs, Wa.St(c, e, js), r):
  match w:
    case Inl{Tuple{+t, Tuple{+l, _}}}:
      pre.inner(m, bs, c, e, js, r, l, t, W.find.next(c, m, bs, e, js, hs, r, t, h), ih)
    case Inr{Inl{l}}:
      W.find.leaver(c, Pre(1n+m, bs, Wa.St(c, e, js), r), m, bs, e, js, hs, r, l, h)
    case Inr{Inr{Tuple{+g, Tuple{+as, Tuple{+d, +q}}}}}:
      %Equal.sym(Fl.Code, c, Fl.Code.push{g, as, d}, q) : Pre(1n+m, bs, Wa.St(_, e, js), r)
      pre.with(Nc.Reads.is_beside(Nc.Code.scan(d, Fl.Val.length(e), hs, Nil{})), Fl.Atom.vals(e, as), m, bs, g, as, d, e, js, hs, r, {==}, (%q : {Nc.Beside.find(1n+m, bs, Wa.St(_, e, js), hs) == Some{r} : W.MB()}; h), ih)

def pres(k: Nat, +bs: P.Bls()) -> Pres(k, bs):
  match k:
    case 0n:
      +c => +e => +js => +hs => +r => h => K.none.some(Nc.Beside, Pre(0n, bs, Wa.St(c, e, js), r), r, h)
    case 1n+(+m):
      +c => +e => +js => +hs => +r => h => pre.way(m, bs, c, e, js, hs, r, h, P.way(c), pres(m, bs))

def done.not(k: Nat, -G: Type, +bs: P.Bls(), +v: Fl.Val, +hs: Nc.Holes(), +r: Nc.Beside, h: {Nc.Beside.find(k, bs, Fl.Step.done{v}, hs) == Some{r} : W.MB()}) -> G:
  match k:
    case 0n:
      K.none.some(Nc.Beside, G, r, h)
    case 1n+_:
      K.none.some(Nc.Beside, G, r, h)

def pre.of(s: Fl.Step, +k: Nat, +bs: P.Bls(), +hs: Nc.Holes(), +r: Nc.Beside, h: {Nc.Beside.find(k, bs, s, hs) == Some{r} : W.MB()}) -> Pre(k, bs, s, r):
  match s:
    case Fl.Step.next{Fl.State{+c, +e, +js}}:
      pres(k, bs)(c, e, js, hs, r, h)
    case Fl.Step.done{+v}:
      done.not(k, Pre(k, bs, Fl.Step.done{v}, r), bs, v, hs, r, h)
    case Fl.Step.stuck{}:
      Wa.not.found(Pre(k, bs, Fl.Step.stuck{}, r), Nc.Beside.find(k, bs, Fl.Step.stuck{}, hs), Nc.Beside.find(k, bs, Fl.Step.stuck{}, hs), r, {==}, Wa.find.stuck(k, bs, hs), h)
    case Fl.Step.wrong{}:
      Wa.not.found(Pre(k, bs, Fl.Step.wrong{}, r), Nc.Beside.find(k, bs, Fl.Step.wrong{}, hs), Nc.Beside.find(k, bs, Fl.Step.wrong{}, hs), r, {==}, Wa.find.wrong(k, bs, hs), h)

# More steps find the same call
# -----------------------------

def more.or(b: W.MB(), hs: Maybe<&2, Nc.Holes()>, +m: Nat, +j: Nat, +bs: P.Bls(), +s: Fl.Step, +r: Nc.Beside, h: {Nc.Beside.or(b, hs, k => Nc.Beside.find(m, bs, s, k)) == Some{r} : W.MB()}, ih: @+k: Nc.Holes() -> {Nc.Beside.find(m, bs, s, k) == Some{r} : W.MB()} -> {Nc.Beside.find(Nat.add(m, j), bs, s, k) == Some{r} : W.MB()}) ->
  {Nc.Beside.or(b, hs, k => Nc.Beside.find(Nat.add(m, j), bs, s, k)) == Some{r} : W.MB()}:
  match b hs:
    case Some{+x} +k:
      h
    case None{} Some{+k}:
      ih(k, h)
    case None{} None{}:
      h

def find.more(k: Nat, +j: Nat, +bs: P.Bls(), s: Fl.Step, +hs: Nc.Holes(), +r: Nc.Beside, h: {Nc.Beside.find(k, bs, s, hs) == Some{r} : W.MB()}) -> {Nc.Beside.find(Nat.add(k, j), bs, s, hs) == Some{r} : W.MB()}:
  match k s:
    case 0n +s0:
      K.none.some(Nc.Beside, {Nc.Beside.find(j, bs, s0, hs) == Some{r} : W.MB()}, r, h)
    case 1n+(+m) Fl.Step.next{Fl.State{+c, +e, +js}}:
      more.or(Nc.Beside.here(c, e, hs, js), Nc.Code.holes(c, Fl.Val.length(e), hs), m, j, bs, Fl.State.step(bs, Fl.State{c, e, js}), r, h, +l => g => find.more(m, j, bs, Fl.State.step(bs, Fl.State{c, e, js}), l, r, g))
    case 1n+(+m) Fl.Step.done{+v}:
      K.none.some(Nc.Beside, {None{} == Some{r} : W.MB()}, r, h)
    case 1n+(+m) Fl.Step.stuck{}:
      K.none.some(Nc.Beside, {None{} == Some{r} : W.MB()}, r, h)
    case 1n+(+m) Fl.Step.wrong{}:
      K.none.some(Nc.Beside, {None{} == Some{r} : W.MB()}, r, h)

def find.upto(+m: Nat, +k: Nat, +bs: P.Bls(), +s: Fl.Step, +hs: Nc.Holes(), +r: Nc.Beside, +l: Gc.Le(m, k), h: {Nc.Beside.find(m, bs, s, hs) == Some{r} : W.MB()}) -> {Nc.Beside.find(k, bs, s, hs) == Some{r} : W.MB()}:
  %K.le.sub(m, k, l) : {Nc.Beside.find(_, bs, s, hs) == Some{r} : W.MB()}
  find.more(m, Nat.sub(k, m), bs, s, hs, r, h)

# two searches find one call
def find.same(+m: Nat, +k: Nat, +bs: P.Bls(), +s: Fl.Step, +hs: Nc.Holes(), +r: Nc.Beside, +q: Nc.Beside, h: {Nc.Beside.find(m, bs, s, hs) == Some{r} : W.MB()}, g: {Nc.Beside.find(k, bs, s, hs) == Some{q} : W.MB()}) -> {r == q : Nc.Beside}:
  K.some.inj(Nc.Beside, r, q, Equal.trans(W.MB(), Some{r}, Nc.Beside.find(Nat.add(m, k), bs, s, hs), Some{q}, Equal.sym(W.MB(), Nc.Beside.find(Nat.add(m, k), bs, s, hs), Some{r}, find.more(m, k, bs, s, hs, r, h)),
    (%K.add.comm(k, m) : {Nc.Beside.find(_, bs, s, hs) == Some{q} : W.MB()}; find.more(k, m, bs, s, hs, q, g))))

# Below the frame of the call beside no frame has a mark
# ------------------------------------------------------

def Marked(+ws: List<&2, Nc.Rejoin>, +f: Fl.Frame) -> Data:
  {Gb.Rejoins.has(ws, Frame.fn(f)) == True{} : Bool}

def named.next(+h: Nt.Fn, +hs: Nc.Holes(), +rest: List<&2, Nc.Rejoin>, +g: Nt.Fn, k: Fg.Named(rest, g)) -> Fg.Named(Con{Nc.Rejoin{h, hs}, rest}, g):
  (+i, (+ks, e)) = k
  (1n+i, (ks, e))

def named.if(b: Bool, +h: Nt.Fn, +hs: Nc.Holes(), +rest: List<&2, Nc.Rejoin>, +g: Nt.Fn, +e: {Nt.Fn.is_eq(g, h) == b : Bool}, k: {Bool.or(b, Gb.Rejoins.has(rest, g)) == True{} : Bool}, ih: {Gb.Rejoins.has(rest, g) == True{} : Bool} -> Fg.Named(rest, g)) -> Fg.Named(Con{Nc.Rejoin{h, hs}, rest}, g):
  match b:
    case True{}:
      (0n, (hs, (%Sa.fn.eq(g, h, e) : {Some{Nc.Rejoin{_, hs}} == Some{Nc.Rejoin{g, hs}} : Maybe<&2, Nc.Rejoin>}; {==})))
    case False{}:
      named.next(h, hs, rest, g, ih(k))

# a name with a mark is one of the list
def named.of(ws: List<&2, Nc.Rejoin>, +g: Nt.Fn, k: {Gb.Rejoins.has(ws, g) == True{} : Bool}) -> Fg.Named(ws, g):
  match ws:
    case Nil{}:
      K.ft(Fg.Named(Nil{}, g), Equal.sym(Bool, False{}, True{}, k))
    case Con{Nc.Rejoin{+h, +hs}, +rest}:
      named.if(Nt.Fn.is_eq(g, h), h, hs, rest, g, {==}, k, q => named.of(rest, g, q))

def is.self(f: Fl.Frame) -> {Fg.Frame.is(f, Frame.fn(f)) == True{} : Bool}:
  match f:
    case Fl.Frame{+g, _}:
      Sa.fn.refl(g)

def is.name(f: Fl.Frame, +g: Nt.Fn, h: A.T(Fg.Frame.is(f, g))) -> {Frame.fn(f) == g : Nt.Fn}:
  match f:
    case Fl.Frame{+k, _}:
      Sa.fn.eq(k, g, h)

def clear.at(us: P.Fs(), +f: Fl.Frame, +rest: P.Fs(), +g: Nt.Fn, h: Fg.Clear(P.On(us, Con{f, rest}), g)) -> A.F(Fg.Frame.is(f, g)):
  match us:
    case Nil{}:
      (a, _) = h
      a
    case Con{_, +more}:
      (_, b) = h
      clear.at(more, f, rest, g, b)

# a frame that is there is not clear of its own name
def clear.not(-G: Type, +us: P.Fs(), +f: Fl.Frame, +rest: P.Fs(), h: Fg.Clear(P.On(us, Con{f, rest}), Frame.fn(f))) -> G:
  K.ft(G, Equal.trans(Bool, True{}, Fg.Frame.is(f, Frame.fn(f)), False{}, Equal.sym(Bool, Fg.Frame.is(f, Frame.fn(f)), True{}, is.self(f)), clear.at(us, f, rest, Frame.fn(f), h)))

def frames.nil(r: Nc.Beside, +gf: Fl.Frame, +rs: P.Fs(), +h: {Nc.Beside.frames(r, Nil{}) == Con{gf, P.On(rs, Nil{})} : P.Fs()}) -> {Beside.js(r) == rs : P.Fs()}:
  match r:
    case Nc.Beside{_, _, _, +g, _, +js}:
      Equal.trans(P.Fs(), js, P.On(js, Nil{}), rs, Equal.sym(P.Fs(), P.On(js, Nil{}), js, K.app.nil(Fl.Frame, js)), Equal.trans(P.Fs(), P.On(js, Nil{}), P.On(rs, Nil{}), rs, Equal.cong(P.Fs(), P.Fs(), z => Lp.rest(z), Con{g, P.On(js, Nil{})}, Con{gf, P.On(rs, Nil{})}, h), K.app.nil(Fl.Frame, rs)))

def frames.all(r: Nc.Beside, +gf: Fl.Frame, +rs: P.Fs(), +js: P.Fs(), +h: {Nc.Beside.frames(r, Nil{}) == Con{gf, P.On(rs, Nil{})} : P.Fs()}) -> {Nc.Beside.frames(r, js) == Con{gf, P.On(rs, js)} : P.Fs()}:
  match r:
    case Nc.Beside{+c, +e, +hs, +g, +ks, +us}:
      %Equal.cong(P.Fs(), Fl.Frame, z => Lp.head(z, gf), Con{g, P.On(us, Nil{})}, Con{gf, P.On(rs, Nil{})}, h) : {Con{g, P.On(us, js)} == Con{_, P.On(rs, js)} : P.Fs()}
      Equal.cong(P.Fs(), P.Fs(), z => Con{g, P.On(z, js)}, us, rs, frames.nil(Nc.Beside{c, e, hs, g, ks, us}, gf, rs, h))

def Under(+j: Nat, +bs: P.Bls(), +f: Nt.Fn, +vs: Fl.Val, +x: Fl.Val, +r: Nc.Beside) -> Data:
  {Nc.Frame.beside(j, bs, [0n], Fl.Frame{f, vs}, x) == Some{r} : W.MB()}

def low.or(+m: Nat, +j: Nat, +bs: P.Bls(), +f: Nt.Fn, +vs: Fl.Val, +x: Fl.Val, +r: Nc.Beside, +g: Nt.Fn, +d: Fl.Code, +u: Fl.Val, +us: P.Fs(), +e: {us == Beside.js(r) : P.Fs()}, +at: Under(j, bs, f, vs, x, r),
  o: Either<Fg.Clear(us, g), Sigma<Nc.Beside, b => Sigma<P.Fs(), ts => Sigma<Fl.Frame, gf => Sigma<P.Fs(), rs => Sigma<Nat, i =>
    {Nc.Beside.find(m, bs, Fl.Step.ret(bs, x, [Fl.Frame{f, vs}]), [0n]) == Some{b} : Wa.MB()} & {Nc.Beside.frames(b, Nil{}) == Con{gf, P.On(rs, Nil{})} : P.Fs()} & A.T(Fg.Frame.is(gf, g)) & {us == P.On(ts, Con{gf, rs}) : P.Fs()} &
      Fg.Clear(ts, g) & (@+gs: P.Fs() -> {Fl.State.run(i, bs, Nc.Beside.start(b, Nc.Beside.values(b), gs)) == Wa.St(d, u, P.On(ts, gs)) : Fl.Step})>>>>>>) -> Fg.Clear(Beside.js(r), g):
  match o:
    case Inl{c}:
      (%e : Fg.Clear(_, g); c)
    case Inr{Tuple{+b, Tuple{+ts, Tuple{+gf, Tuple{+rs, Tuple{+i, Tuple{+w, Tuple{+q, Tuple{_, Tuple{+y, _}}}}}}}}}}:
      Cc.not.less(Fg.Clear(Beside.js(r), g), ts, gf, rs, Equal.trans(P.Fs(), P.On(ts, Con{gf, rs}), us, rs, Equal.sym(P.Fs(), us, P.On(ts, Con{gf, rs}), y), Equal.trans(P.Fs(), us, Beside.js(r), rs, e,
        (%find.same(m, j, bs, Fl.Step.ret(bs, x, [Fl.Frame{f, vs}]), [0n], b, r, w, at) : {Beside.js(_) == rs : P.Fs()}; frames.nil(b, gf, rs, q)))))

# m steps are before the push: what is found then is this call, and has more frames than there are
def low.if(+m: Nat, +j: Nat, +bs: P.Bls(), +f: Nt.Fn, +vs: Fl.Val, +x: Fl.Val, +r: Nc.Beside, +g: Nt.Fn, +d: Fl.Code, +u: Fl.Val, +fs: P.Fs(), +e: {fs == Beside.js(r) : P.Fs()}, +at: Under(j, bs, f, vs, x, r),
  h: Fg.Marked(m, bs, Fl.Step.ret(bs, x, [Fl.Frame{f, vs}]), Nil{}, [0n], g, d, u, fs)) -> Fg.Clear(Beside.js(r), g):
  (+us, (+q, o)) = h
  low.or(m, j, bs, f, vs, x, r, g, d, u, us, Equal.trans(P.Fs(), us, fs, Beside.js(r), Equal.trans(P.Fs(), us, P.On(us, Nil{}), fs, Equal.sym(P.Fs(), P.On(us, Nil{}), us, K.app.nil(Fl.Frame, us)), Equal.sym(P.Fs(), fs, P.On(us, Nil{}), q)), e), at, o)

def low.pre(q: Fl.State, +m: Nat, +j: Nat, +bs: P.Bls(), +f: Nt.Fn, +vs: Fl.Val, +x: Fl.Val, +a: Fl.Block, +r: Nc.Beside, +g: Nt.Fn, +b: {Fl.Block.find(bs, f) == Some{a} : Maybe<&2, Fl.Block>}, +at: Under(j, bs, f, vs, x, r), +n: Fg.Named(Marks(a), g),
  +h: Fg.Goes(m, bs, Fl.Step.ret(bs, x, [Fl.Frame{f, vs}]), q), +e: {B.frames.of(q) == Beside.js(r) : P.Fs()}) -> Fg.Clear(Beside.js(r), g):
  match q:
    case Fl.State{+d, +u, +fs}:
      low.if(m, j, bs, f, vs, x, r, g, d, u, fs, e, at, Fg.marked(m, bs, f, vs, x, a, Nil{}, [0n], g, d, u, fs, b, n, h))

def low.of(+j: Nat, +bs: P.Bls(), +f: Nt.Fn, +vs: Fl.Val, +x: Fl.Val, +a: Fl.Block, +r: Nc.Beside, +g: Nt.Fn, +b: {Fl.Block.find(bs, f) == Some{a} : Maybe<&2, Fl.Block>}, +at: Under(j, bs, f, vs, x, r), +n: Fg.Named(Marks(a), g), h: Pre(j, bs, Fl.Step.ret(bs, x, [Fl.Frame{f, vs}]), r)) -> Fg.Clear(Beside.js(r), g):
  (+m, (+q, (+k, (_, +e)))) = h
  low.pre(q, m, j, bs, f, vs, x, a, r, g, b, at, n, k, e)

def low(+j: Nat, +bs: P.Bls(), +f: Nt.Fn, +vs: Fl.Val, +x: Fl.Val, +a: Fl.Block, +r: Nc.Beside, +g: Nt.Fn, +b: {Fl.Block.find(bs, f) == Some{a} : Maybe<&2, Fl.Block>}, +at: Under(j, bs, f, vs, x, r), +n: Fg.Named(Marks(a), g)) -> Fg.Clear(Beside.js(r), g):
  low.of(j, bs, f, vs, x, a, r, g, b, at, n, pre.of(Fl.Step.ret(bs, x, [Fl.Frame{f, vs}]), j, bs, [0n], r, at))

# no frame of us has a mark
def Bare(us: P.Fs(), +ws: List<&2, Nc.Rejoin>) -> Data:
  match us:
    case Nil{}:
      Unit
    case Con{f, rest}:
      Gc.And({Gb.Rejoins.has(ws, Frame.fn(f)) == False{} : Bool}, Bare(rest, ws))

def bare.if(t: Bool, +j: Nat, +bs: P.Bls(), +f: Nt.Fn, +vs: Fl.Val, +x: Fl.Val, +a: Fl.Block, +r: Nc.Beside, +b: {Fl.Block.find(bs, f) == Some{a} : Maybe<&2, Fl.Block>}, +at: Under(j, bs, f, vs, x, r), +ks: P.Fs(), +h: Fl.Frame, +rest: P.Fs(), +e: {Beside.js(r) == P.On(ks, Con{h, rest}) : P.Fs()},
  +q: {Gb.Rejoins.has(Marks(a), Frame.fn(h)) == t : Bool}) -> {t == False{} : Bool}:
  match t:
    case True{}:
      clear.not({True{} == False{} : Bool}, ks, h, rest, (%e : Fg.Clear(_, Frame.fn(h)); low(j, bs, f, vs, x, a, r, Frame.fn(h), b, at, named.of(Marks(a), Frame.fn(h), q))))
    case False{}:
      {==}

def bare(us: P.Fs(), +j: Nat, +bs: P.Bls(), +f: Nt.Fn, +vs: Fl.Val, +x: Fl.Val, +a: Fl.Block, +r: Nc.Beside, +b: {Fl.Block.find(bs, f) == Some{a} : Maybe<&2, Fl.Block>}, +at: Under(j, bs, f, vs, x, r), +ks: P.Fs(), +e: {Beside.js(r) == P.On(ks, us) : P.Fs()}) -> Bare(us, Marks(a)):
  match us:
    case Nil{}:
      Unit{}
    case Con{+h, +rest}:
      (bare.if(Gb.Rejoins.has(Marks(a), Frame.fn(h)), j, bs, f, vs, x, a, r, b, at, ks, h, rest, e, {==}),
        bare(rest, j, bs, f, vs, x, a, r, b, at, P.On(ks, [h]), Equal.trans(P.Fs(), Beside.js(r), P.On(ks, Con{h, rest}), P.On(P.On(ks, [h]), rest), e, Equal.sym(P.Fs(), P.On(P.On(ks, [h]), rest), P.On(ks, Con{h, rest}), P.on.on(ks, [h], rest)))))

# What the walk ends with
# -----------------------

def last.none(us: P.Fs(), +ws: List<&2, Nc.Rejoin>, h: Bare(us, ws)) -> {Walk.last(us, ws) == None{} : Maybe<&2, P.Fs()>}:
  match us:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      (a, b) = h
      %Equal.sym(Maybe<&2, P.Fs()>, Walk.last(rest, ws), None{}, last.none(rest, ws, b)) : {last.or(_, Gb.Rejoins.has(ws, Frame.fn(f)), Con{f, rest}) == None{} : Maybe<&2, P.Fs()>}
      %Equal.sym(Bool, Gb.Rejoins.has(ws, Frame.fn(f)), False{}, a) : {last.or(None{}, _, Con{f, rest}) == None{} : Maybe<&2, P.Fs()>}
      {==}

def last.some(+gs: P.Fs(), ok: Bool, +us: P.Fs()) -> {last.or(Some{gs}, ok, us) == Some{gs} : Maybe<&2, P.Fs()>}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def last.at(vs: P.Fs(), +f: Fl.Frame, +rs: P.Fs(), +ws: List<&2, Nc.Rejoin>, +m: Marked(ws, f), +h: Bare(rs, ws)) -> {Walk.last(P.On(vs, Con{f, rs}), ws) == Some{Con{f, rs}} : Maybe<&2, P.Fs()>}:
  match vs:
    case Nil{}:
      %Equal.sym(Maybe<&2, P.Fs()>, Walk.last(rs, ws), None{}, last.none(rs, ws, h)) : {last.or(_, Gb.Rejoins.has(ws, Frame.fn(f)), Con{f, rs}) == Some{Con{f, rs}} : Maybe<&2, P.Fs()>}
      %Equal.sym(Bool, Gb.Rejoins.has(ws, Frame.fn(f)), True{}, m) : {last.or(None{}, _, Con{f, rs}) == Some{Con{f, rs}} : Maybe<&2, P.Fs()>}
      {==}
    case Con{+g, +rest}:
      %Equal.sym(Maybe<&2, P.Fs()>, Walk.last(P.On(rest, Con{f, rs}), ws), Some{Con{f, rs}}, last.at(rest, f, rs, ws, m, h)) : {last.or(_, Gb.Rejoins.has(ws, Frame.fn(g)), Con{g, P.On(rest, Con{f, rs})}) == Some{Con{f, rs}} : Maybe<&2, P.Fs()>}
      last.some(Con{f, rs}, Gb.Rejoins.has(ws, Frame.fn(g)), Con{g, P.On(rest, Con{f, rs})})

# the frame that the walk ends with is there, and has a mark
def There(+us: P.Fs(), +ws: List<&2, Nc.Rejoin>) -> Data:
  Hp.Ex(P.Fs(), ks => Hp.Ex(Fl.Frame, f => Hp.Ex(P.Fs(), rs => Gc.And({us == P.On(ks, Con{f, rs}) : P.Fs()}, Marked(ws, f)))))

def there.up(+f: Fl.Frame, +rest: P.Fs(), +ws: List<&2, Nc.Rejoin>, h: There(rest, ws)) -> There(Con{f, rest}, ws):
  (+ks, (+g, (+rs, (q, m)))) = h
  (Con{f, ks}, (g, (rs, (Equal.cong(P.Fs(), P.Fs(), z => Con{f, z}, rest, P.On(ks, Con{g, rs}), q), m))))

def there.if(m: Maybe<&2, P.Fs()>, ok: Bool, +f: Fl.Frame, +rest: P.Fs(), +ws: List<&2, Nc.Rejoin>, +gs: P.Fs(), +e: {Gb.Rejoins.has(ws, Frame.fn(f)) == ok : Bool}, h: {last.or(m, ok, Con{f, rest}) == Some{gs} : Maybe<&2, P.Fs()>}, ih: {m == Some{gs} : Maybe<&2, P.Fs()>} -> There(rest, ws)) -> There(Con{f, rest}, ws):
  match m ok:
    case Some{+k} +o:
      there.up(f, rest, ws, ih(h))
    case None{} True{}:
      (Nil{}, (f, (rest, ({==}, e))))
    case None{} False{}:
      K.none.some(P.Fs(), There(Con{f, rest}, ws), gs, h)

def there(us: P.Fs(), +ws: List<&2, Nc.Rejoin>, +gs: P.Fs(), h: {Walk.last(us, ws) == Some{gs} : Maybe<&2, P.Fs()>}) -> There(us, ws):
  match us:
    case Nil{}:
      K.none.some(P.Fs(), There(Nil{}, ws), gs, h)
    case Con{+f, +rest}:
      there.if(Walk.last(rest, ws), Gb.Rejoins.has(ws, Frame.fn(f)), f, rest, ws, gs, {==}, h, k => there(rest, ws, gs, k))

def Ends(+j: Nat, +bs: P.Bls(), +f: Nt.Fn, +vs: Fl.Val, +x: Fl.Val, +js: P.Fs(), +gs: P.Fs()) -> Type:
  Sigma<Nc.Beside, r => {Nc.Frame.beside(j, bs, [0n], Fl.Frame{f, vs}, x) == Some{r} : W.MB()} & {Nc.Beside.frames(r, js) == P.On(gs, js) : P.Fs()}>

def ends.with(+j: Nat, +bs: P.Bls(), +f: Nt.Fn, +vs: Fl.Val, +x: Fl.Val, +a: Fl.Block, +js: P.Fs(), +gs: P.Fs(), +us: P.Fs(), +b: {Fl.Block.find(bs, f) == Some{a} : Maybe<&2, Fl.Block>}, +e: {Walk.last(us, Marks(a)) == Some{gs} : Maybe<&2, P.Fs()>},
  +r: Nc.Beside, +ks: P.Fs(), +gf: Fl.Frame, +rs: P.Fs(), +at: Under(j, bs, f, vs, x, r), +q: {Nc.Beside.frames(r, Nil{}) == Con{gf, P.On(rs, Nil{})} : P.Fs()}, +m: Marked(Marks(a), gf), +u: {us == P.On(ks, Con{gf, rs}) : P.Fs()}) -> Ends(j, bs, f, vs, x, js, gs):
  +l = {last.at(ks, gf, rs, Marks(a), m, bare(rs, j, bs, f, vs, x, a, r, b, at, Nil{}, frames.nil(r, gf, rs, q))) : {Walk.last(P.On(ks, Con{gf, rs}), Marks(a)) == Some{Con{gf, rs}} : Maybe<&2, P.Fs()>}}
  +g = {K.some.inj(P.Fs(), Con{gf, rs}, gs, Equal.trans(Maybe<&2, P.Fs()>, Some{Con{gf, rs}}, Walk.last(P.On(ks, Con{gf, rs}), Marks(a)), Some{gs}, Equal.sym(Maybe<&2, P.Fs()>, Walk.last(P.On(ks, Con{gf, rs}), Marks(a)), Some{Con{gf, rs}}, l), (%u : {Walk.last(_, Marks(a)) == Some{gs} : Maybe<&2, P.Fs()>}; e))) : {Con{gf, rs} == gs : P.Fs()}}
  (r, (at, (%g : {Nc.Beside.frames(r, js) == P.On(_, js) : P.Fs()}; frames.all(r, gf, rs, js, q))))

def mark.of(+ws: List<&2, Nc.Rejoin>, +h: Fl.Frame, +gf: Fl.Frame, +m: Marked(ws, h), +i: A.T(Fg.Frame.is(gf, Frame.fn(h)))) -> Marked(ws, gf):
  %Equal.sym(Nt.Fn, Frame.fn(gf), Frame.fn(h), is.name(gf, Frame.fn(h), i)) : {Gb.Rejoins.has(ws, _) == True{} : Bool}
  m

def ends.or(+j: Nat, +bs: P.Bls(), +f: Nt.Fn, +vs: Fl.Val, +x: Fl.Val, +a: Fl.Block, +js: P.Fs(), +gs: P.Fs(), +us: P.Fs(), +b: {Fl.Block.find(bs, f) == Some{a} : Maybe<&2, Fl.Block>}, +e: {Walk.last(us, Marks(a)) == Some{gs} : Maybe<&2, P.Fs()>},
  +ks: P.Fs(), +h: Fl.Frame, +rs: P.Fs(), +q: {us == P.On(ks, Con{h, rs}) : P.Fs()}, +m: Marked(Marks(a), h), +d: Fl.Code, +u: Fl.Val, +vs1: P.Fs(), +s: {vs1 == us : P.Fs()},
  o: Either<Fg.Clear(vs1, Frame.fn(h)), Sigma<Nc.Beside, r => Sigma<P.Fs(), ts => Sigma<Fl.Frame, gf => Sigma<P.Fs(), rs1 => Sigma<Nat, i =>
    {Nc.Beside.find(j, bs, Fl.Step.ret(bs, x, [Fl.Frame{f, vs}]), [0n]) == Some{r} : Wa.MB()} & {Nc.Beside.frames(r, Nil{}) == Con{gf, P.On(rs1, Nil{})} : P.Fs()} & A.T(Fg.Frame.is(gf, Frame.fn(h))) & {vs1 == P.On(ts, Con{gf, rs1}) : P.Fs()} &
      Fg.Clear(ts, Frame.fn(h)) & (@+zs: P.Fs() -> {Fl.State.run(i, bs, Nc.Beside.start(r, Nc.Beside.values(r), zs)) == Wa.St(d, u, P.On(ts, zs)) : Fl.Step})>>>>>>) -> Ends(j, bs, f, vs, x, js, gs):
  match o:
    case Inl{c}:
      clear.not(Ends(j, bs, f, vs, x, js, gs), ks, h, rs, (%q : Fg.Clear(_, Frame.fn(h)); %s : Fg.Clear(_, Frame.fn(h)); c))
    case Inr{Tuple{+r, Tuple{+ts, Tuple{+gf, Tuple{+rs1, Tuple{+i, Tuple{+at, Tuple{+w, Tuple{+n, Tuple{+y, _}}}}}}}}}}:
      ends.with(j, bs, f, vs, x, a, js, gs, us, b, e, r, ts, gf, rs1, at, w, mark.of(Marks(a), h, gf, m, n), Equal.trans(P.Fs(), us, vs1, P.On(ts, Con{gf, rs1}), Equal.sym(P.Fs(), vs1, us, s), y))

def ends.marked(+j: Nat, +bs: P.Bls(), +f: Nt.Fn, +vs: Fl.Val, +x: Fl.Val, +a: Fl.Block, +js: P.Fs(), +gs: P.Fs(), +us: P.Fs(), +b: {Fl.Block.find(bs, f) == Some{a} : Maybe<&2, Fl.Block>}, +e: {Walk.last(us, Marks(a)) == Some{gs} : Maybe<&2, P.Fs()>},
  +ks: P.Fs(), +h: Fl.Frame, +rs: P.Fs(), +q: {us == P.On(ks, Con{h, rs}) : P.Fs()}, +m: Marked(Marks(a), h), +d: Fl.Code, +u: Fl.Val, k: Fg.Marked(j, bs, Fl.Step.ret(bs, x, [Fl.Frame{f, vs}]), Nil{}, [0n], Frame.fn(h), d, u, us)) -> Ends(j, bs, f, vs, x, js, gs):
  (+vs1, (+w, o)) = k
  ends.or(j, bs, f, vs, x, a, js, gs, us, b, e, ks, h, rs, q, m, d, u, vs1, Equal.trans(P.Fs(), vs1, P.On(vs1, Nil{}), us, Equal.sym(P.Fs(), P.On(vs1, Nil{}), vs1, K.app.nil(Fl.Frame, vs1)), Equal.sym(P.Fs(), us, P.On(vs1, Nil{}), w)), o)

def ends.there(+j: Nat, +bs: P.Bls(), +f: Nt.Fn, +vs: Fl.Val, +x: Fl.Val, +a: Fl.Block, +js: P.Fs(), +gs: P.Fs(), +us: P.Fs(), +d: Fl.Code, +u: Fl.Val, +b: {Fl.Block.find(bs, f) == Some{a} : Maybe<&2, Fl.Block>}, +e: {Walk.last(us, Marks(a)) == Some{gs} : Maybe<&2, P.Fs()>},
  +g: Fg.Goes(j, bs, Fl.Step.ret(bs, x, [Fl.Frame{f, vs}]), Fl.State{d, u, us}), t: There(us, Marks(a))) -> Ends(j, bs, f, vs, x, js, gs):
  (+ks, (+h, (+rs, (+q, +m)))) = t
  ends.marked(j, bs, f, vs, x, a, js, gs, us, b, e, ks, h, rs, q, m, d, u, Fg.marked(j, bs, f, vs, x, a, Nil{}, [0n], Frame.fn(h), d, u, us, b, named.of(Marks(a), Frame.fn(h), m), g))

def walk.with(+bs: P.Bls(), +f: Nt.Fn, +vs: Fl.Val, +x: Fl.Val, +a: Fl.Block, +js: P.Fs(), +j: Nat, +t: Fl.State, +b: {Fl.Block.find(bs, f) == Some{a} : Maybe<&2, Fl.Block>}, h: Shift(j, bs, Fl.Step.ret(bs, x, [Fl.Frame{f, vs}]), js, t)) ->
  Sigma<P.Fs(), us => {B.frames.of(t) == P.On(us, js) : P.Fs()} & (@+gs: P.Fs() -> {Walk.last(us, Marks(a)) == Some{gs} : Maybe<&2, P.Fs()>} -> Ends(j, bs, f, vs, x, js, gs))>:
  (+us, (q, +g)) = h
  (us, (q, +gs => +e => ends.there(j, bs, f, vs, x, a, js, gs, us, W.Code.of(t), env.of(t), b, e, g, there(us, Marks(a), gs, e))))

# THE WALK ENDS WITH THE FRAME OF THE CALL BESIDE
def walk() -> Walk.fine():
  +bs => +f => +vs => +x => +a => +js => +j => +t => +b => h => walk.with(bs, f, vs, x, a, js, j, t, b, shift.enter(Fl.Block.find(bs, f), j, bs, Fl.Val.con{x, vs}, js, t, h))
