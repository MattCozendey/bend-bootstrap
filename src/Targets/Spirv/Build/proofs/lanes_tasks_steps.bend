# What a task of the lanes does: it goes on by Flow, begins, stops and goes back
# ==============================================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/alike.bend as A
import ../../../../Compiler/Native/proofs/exits.bend as Ex
import ../../../../Compiler/Native/proofs/calls.bend as Cc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_then.bend as Th
import ../../../../Compiler/Select/proofs/sim_path.bend as P
import ../../../../Compiler/Select/proofs/lanes_flag.bend as Fg
import ../../../../Compiler/Select/proofs/lanes_calls.bend as C
import ./lanes_state.bend as T
import ./lanes_tasks.bend as S
import ./lanes_tasks_ways.bend as W
import ./lanes_tasks_above.bend as B
import ./lanes_tasks_entries.bend as E
import ./lanes_blank.bend as Bl
import ./lanes_there_gives.bend as Gv

# A hop
# -----

# S.Hop from the step s on, to use it more than once
def Jump(+bs: P.Bls(), +i: Nat, +u: Fl.State, +s: Fl.Step, +d: Ss.Call) -> Data:
  Gc.And(Fg.Goes(i, bs, s, u), Gc.And(Th.Ends.in(u, d), {Fl.State.step(bs, u) == Ss.Call.step(bs, d) : Fl.Step}))

def jump.of(+bs: P.Bls(), +i: Nat, +u: Fl.State, +c: Ss.Call, +d: Ss.Call, h: S.Hop(bs, i, u, c, d)) -> Jump(bs, i, u, Ss.Call.step(bs, c), d):
  (g, (t, e)) = h
  (g, (t, e))

def jump.up(+bs: P.Bls(), +i: Nat, +u: Fl.State, +s: Fl.Step, +d: Ss.Call, +fs: P.Fs(), h: Jump(bs, i, u, s, d), +o: P.Over(Ss.Step.frames(s), fs)) -> E.Up(bs, s, Ss.Call.step(bs, d), fs):
  (+g, (_, +e)) = h
  E.up.of(bs, s, Ss.Call.step(bs, d), fs, B.goes.above(i, bs, s, u, Ss.Call.step(bs, d), fs, g, B.over.on(Ss.Step.frames(s), fs, o), e))

def jump.zero(+bs: P.Bls(), +i: Nat, +u: Fl.State, +s: Fl.Step, +d: Ss.Call, +fs: P.Fs(), h: Jump(bs, i, u, s, d), +o: P.Over(Ss.Step.frames(s), fs)) -> Ss.Above(0n, bs, s, fs):
  (+g, _) = h
  B.goes.first(i, bs, s, u, fs, g, B.over.on(Ss.Step.frames(s), fs, o))

def path.frames(u: Fl.State, +i: Nat, +bs: P.Bls(), +s: Fl.Step, +fs: P.Fs(), +q: {Fl.State.run(i, bs, s) == Fl.Step.next{u} : Fl.Step}, a: Ss.Above(i, bs, s, fs)) -> P.Over(B.frames.of(u), fs):
  match u:
    case Fl.State{+c, +e, +gs}:
      P.above.frames(i, bs, s, c, e, gs, fs, q, a)

def goes.frames(+bs: P.Bls(), +i: Nat, +u: Fl.State, +s: Fl.Step, +fs: P.Fs(), +g: Fg.Goes(i, bs, s, u), +o: P.Over(Ss.Step.frames(s), fs)) -> P.Over(B.frames.of(u), fs):
  path.frames(u, i, bs, s, fs, B.path.run(i, bs, s, u, W.path(i, bs, s, u, g)), B.path.down(s, i, bs, u, fs, W.path(i, bs, s, u, g), B.goes.first(i, bs, s, u, fs, g, B.over.on(Ss.Step.frames(s), fs, o))))

# the call at the end has the frames that were there
def jump.frames(+bs: P.Bls(), +i: Nat, +u: Fl.State, +s: Fl.Step, +d: Ss.Call, +fs: P.Fs(), h: Jump(bs, i, u, s, d), +o: P.Over(Ss.Step.frames(s), fs)) -> P.Over(T.Call.frames(d), fs):
  (+g, (+t, _)) = h
  %Equal.sym(P.Fs(), T.Call.frames(d), B.frames.of(u), B.in.frames(u, d, t)) : P.Over(_, fs)
  goes.frames(bs, i, u, s, fs, g, o)

# The way to the call beside, and in it
# -------------------------------------

def Fine(+bs: P.Bls(), +o: T.Offer) -> Data:
  Hp.Ex(Nat, k => {Nc.Frame.beside(k, bs, [0n], T.Offer.frame(o), Fl.Val.opq{}) == Some{T.Offer.beside(o)} : W.MB()})

def fine.of(+bs: P.Bls(), o: T.Offer, h: T.Offer.comes(bs, o)) -> Fine(bs, o):
  match o:
    case T.Offer{+f, +b}:
      (+k, e) = h
      (k, e)

def fine.to(+bs: P.Bls(), o: T.Offer, h: Fine(bs, o)) -> T.Offer.comes(bs, o):
  match o:
    case T.Offer{+f, +b}:
      (+k, e) = h
      (k, e)

def Jumps(+bs: P.Bls(), +u: Fl.State, +s: Fl.Step, +d: Ss.Call) -> Data:
  Hp.Ex(Nat, j => Jump(bs, j, u, s, d))

def rest.jumps(+bs: P.Bls(), +i: Nat, +u: Fl.State, +t: Fl.State, +d: Ss.Call, +a: Th.Ends.in(u, d), +e: {Fl.State.step(bs, u) == Ss.Call.step(bs, d) : Fl.Step}, r: W.Rest(i, bs, t, u)) -> Jumps(bs, u, Fl.Step.next{t}, d):
  (+j, g) = r
  (j, (g, (a, e)))

# the frame f got x, and its block calls d at the end: so it does from the start of the call beside r on
def inside(+k: Nat, +bs: P.Bls(), +f: Fl.Frame, +x: Fl.Val, +r: Nc.Beside, +fs: P.Fs(), +i: Nat, +u: Fl.State, +d: Ss.Call, +at: {Nc.Frame.beside(k, bs, [0n], f, x) == Some{r} : W.MB()}, h: Jump(bs, i, u, Ss.Call.step(bs, Ss.Give.call(x, Con{f, fs})), d)) -> Jumps(bs, u, T.Beside.go(r, fs), d):
  (+g, (+t, +e)) = h
  %Equal.sym(Fl.Step, T.Beside.go(r, fs), Fl.Step.next{W.Start(r, fs)}, W.start.go(r, fs)) : Jumps(bs, u, _, d)
  rest.jumps(bs, i, u, W.Start(r, fs), d, t, e, W.beside.rest(k, bs, [0n], f, x, r, fs, i, u, B.in.leaves(u, d, t), at, (%C.give.step(bs, x, Con{f, fs}) : Fg.Goes(i, bs, _, u); g)))

def go.frames(+r: Nc.Beside, +fs: P.Fs()) -> {Ss.Step.frames(T.Beside.go(r, fs)) == Nc.Beside.frames(r, fs) : P.Fs()}:
  %Equal.sym(Fl.Step, T.Beside.go(r, fs), Fl.Step.next{W.Start(r, fs)}, W.start.go(r, fs)) : {Ss.Step.frames(_) == Nc.Beside.frames(r, fs) : P.Fs()}
  W.start.frames(r, fs)

def go.over(+r: Nc.Beside, +fs: P.Fs()) -> P.Over(Ss.Step.frames(T.Beside.go(r, fs)), Nc.Beside.frames(r, fs)):
  %Equal.sym(P.Fs(), Ss.Step.frames(T.Beside.go(r, fs)), Nc.Beside.frames(r, fs), go.frames(r, fs)) : P.Over(_, Nc.Beside.frames(r, fs))
  E.over.refl(Nc.Beside.frames(r, fs))

# what the way in the call beside says of d
def In(+bs: P.Bls(), +r: Nc.Beside, +fs: P.Fs(), +d: Ss.Call) -> Data:
  Gc.And(E.Up(bs, T.Beside.go(r, fs), Ss.Call.step(bs, d), Nc.Beside.frames(r, fs)), P.Over(T.Call.frames(d), Nc.Beside.frames(r, fs)))

def in.of(+bs: P.Bls(), +r: Nc.Beside, +fs: P.Fs(), +u: Fl.State, +d: Ss.Call, h: Jumps(bs, u, T.Beside.go(r, fs), d)) -> In(bs, r, fs, d):
  (+j, +g) = h
  (jump.up(bs, j, u, T.Beside.go(r, fs), d, Nc.Beside.frames(r, fs), g, go.over(r, fs)), jump.frames(bs, j, u, T.Beside.go(r, fs), d, Nc.Beside.frames(r, fs), g, go.over(r, fs)))

# The own work of a task, for an offer with a call beside
# -------------------------------------------------------

def OwnIn(+bs: P.Bls(), +o: T.Offer, +fs: P.Fs(), +p: T.Point) -> Type:
  T.Offer.comes(bs, o) & Either<{p == T.Point.call{T.Offer.enter(o, fs)} : T.Point}, T.Comes.above(bs, T.Beside.go(T.Offer.beside(o), fs), T.Point.step(bs, p), Nc.Beside.frames(T.Offer.beside(o), fs)) & T.On(T.Point.stay(p), Nc.Beside.frames(T.Offer.beside(o), fs))>

def own.in(+bs: P.Bls(), +o: T.Offer, +fs: P.Fs(), +d: Ss.Call, +f: Fine(bs, o), i: In(bs, T.Offer.beside(o), fs, d)) -> OwnIn(bs, o, fs, T.Point.call{d}):
  (a, b) = i
  (fine.to(bs, o, f), Inr{(E.up.to(bs, T.Beside.go(T.Offer.beside(o), fs), Ss.Call.step(bs, d), Nc.Beside.frames(T.Offer.beside(o), fs), a), B.over.on(T.Call.frames(d), Nc.Beside.frames(T.Offer.beside(o), fs), b))})

# from the frame of the own offer to the call beside, in one hop
def own.enters(o: T.Offer, +bs: P.Bls(), +fs: P.Fs(), +i: Nat, +u: Fl.State, +c: Ss.Call, +d: Ss.Call, +f: Fine(bs, o), +e: {c == T.Offer.enter(o, fs) : Ss.Call}, +h: Jump(bs, i, u, Ss.Call.step(bs, c), d)) -> OwnIn(bs, o, fs, T.Point.call{d}):
  match o:
    case T.Offer{+g, +b}:
      (+k, +at) = f
      own.in(bs, T.Offer{g, b}, fs, d, (k, at), in.of(bs, b, fs, u, d, inside(k, bs, g, Fl.Val.opq{}, b, fs, i, u, d, at, (%e : Jump(bs, i, u, Ss.Call.step(bs, _), d); h))))

def own.on(+bs: P.Bls(), +o: T.Offer, +fs: P.Fs(), +i: Nat, +u: Fl.State, +c: Ss.Call, +d: Ss.Call, +f: Fine(bs, o), +l: P.Over(S.Call.rest(bs, c), Nc.Beside.frames(T.Offer.beside(o), fs)), +h: Jump(bs, i, u, Ss.Call.step(bs, c), d),
  e: Either<{T.Point.call{c} == T.Point.call{T.Offer.enter(o, fs)} : T.Point}, T.Comes.above(bs, T.Beside.go(T.Offer.beside(o), fs), Ss.Call.step(bs, c), Nc.Beside.frames(T.Offer.beside(o), fs)) & T.On(T.Call.frames(c), Nc.Beside.frames(T.Offer.beside(o), fs))>) -> OwnIn(bs, o, fs, T.Point.call{d}):
  match e:
    case Inl{+q}:
      own.enters(o, bs, fs, i, u, c, d, f, Equal.cong(T.Point, Ss.Call, z => Bl.point.call(z, c), T.Point.call{c}, T.Point.call{T.Offer.enter(o, fs)}, q), h)
    case Inr{Tuple{a, _}}:
      (fine.to(bs, o, f), Inr{(B.chain(bs, T.Beside.go(T.Offer.beside(o), fs), Ss.Call.step(bs, c), Ss.Call.step(bs, d), Nc.Beside.frames(T.Offer.beside(o), fs), a, jump.zero(bs, i, u, Ss.Call.step(bs, c), d, Nc.Beside.frames(T.Offer.beside(o), fs), h, l),
          E.up.to(bs, Ss.Call.step(bs, c), Ss.Call.step(bs, d), Nc.Beside.frames(T.Offer.beside(o), fs), jump.up(bs, i, u, Ss.Call.step(bs, c), d, Nc.Beside.frames(T.Offer.beside(o), fs), h, l))),
        B.over.on(T.Call.frames(d), Nc.Beside.frames(T.Offer.beside(o), fs), jump.frames(bs, i, u, Ss.Call.step(bs, c), d, Nc.Beside.frames(T.Offer.beside(o), fs), h, l)))})

def own.some(+bs: P.Bls(), +o: T.Offer, +fs: P.Fs(), +i: Nat, +u: Fl.State, +c: Ss.Call, +d: Ss.Call, k: OwnIn(bs, o, fs, T.Point.call{c}),
  l: Either<Gc.And(T.Offer.comes(bs, o), {c == T.Offer.enter(o, fs) : Ss.Call}), T.On(S.Call.rest(bs, c), Nc.Beside.frames(T.Offer.beside(o), fs))>, +h: Jump(bs, i, u, Ss.Call.step(bs, c), d)) -> OwnIn(bs, o, fs, T.Point.call{d}):
  (a, e) = k
  match l:
    case Inl{Tuple{_, +q}}:
      own.enters(o, bs, fs, i, u, c, d, fine.of(bs, o, a), q, h)
    case Inr{r}:
      own.on(bs, o, fs, i, u, c, d, fine.of(bs, o, a), B.on.over(S.Call.rest(bs, c), Nc.Beside.frames(T.Offer.beside(o), fs), r), h, e)

# the call that the task makes is not that of a blank offer
def low.not(+bs: P.Bls(), +o: T.Offer, +fs: P.Fs(), +c: Ss.Call, l: Either<Gc.And(T.Offer.comes(bs, o), {c == T.Offer.enter(o, fs) : Ss.Call}), T.On(S.Call.rest(bs, c), Nc.Beside.frames(T.Offer.beside(o), fs))>, h: Bl.Bare(bs, o, fs, T.Point.call{c})) -> Empty:
  match l:
    case Inl{Tuple{+f, _}}:
      Bl.bare.not(bs, o, fs, T.Point.call{c}, f, h)
    case Inr{r}:
      Bl.rest.not(bs, o, fs, c, B.on.over(S.Call.rest(bs, c), Nc.Beside.frames(T.Offer.beside(o), fs), r), h)

def own.goes(+bs: P.Bls(), +o: T.Offer, +fs: P.Fs(), +i: Nat, +u: Fl.State, +c: Ss.Call, +d: Ss.Call, k: Either<Bl.Bare(bs, o, fs, T.Point.call{c}), OwnIn(bs, o, fs, T.Point.call{c})>,
  l: Either<Gc.And(T.Offer.comes(bs, o), {c == T.Offer.enter(o, fs) : Ss.Call}), T.On(S.Call.rest(bs, c), Nc.Beside.frames(T.Offer.beside(o), fs))>, +h: Jump(bs, i, u, Ss.Call.step(bs, c), d)) -> OwnIn(bs, o, fs, T.Point.call{d}):
  match k:
    case Inl{+b}:
      Empty.absurd(OwnIn(bs, o, fs, T.Point.call{d}), low.not(bs, o, fs, c, l, b))
    case Inr{w}:
      own.some(bs, o, fs, i, u, c, d, w, l, h)

def up.comes(+bs: P.Bls(), +s: Fl.Step, +t: Fl.Step, +fs: P.Fs(), a: E.Up(bs, s, t, fs)) -> T.Comes(bs, s, t):
  (+n, (q, _)) = a
  (n, q)

def comes.on(own: Maybe<&2, T.Own>, +bs: P.Bls(), +s: Fl.Step, +i: Nat, +u: Fl.State, +c: Ss.Call, +d: Ss.Call, k: T.Task.comes(bs, s, own, T.Point.call{c}), l: S.Own.low(bs, own, c), +h: Jump(bs, i, u, Ss.Call.step(bs, c), d)) -> T.Task.comes(bs, s, own, T.Point.call{d}):
  match own:
    case None{}:
      Cc.chain(bs, s, Ss.Call.step(bs, c), Ss.Call.step(bs, d), k, up.comes(bs, Ss.Call.step(bs, c), Ss.Call.step(bs, d), S.Call.rest(bs, c), jump.up(bs, i, u, Ss.Call.step(bs, c), d, S.Call.rest(bs, c), h, E.over.refl(S.Call.rest(bs, c)))))
    case Some{T.Own{_, +o, +fs}}:
      Inr{own.goes(bs, o, fs, i, u, c, d, k, l, h)}

# A CALL GOES ON BY FLOW
def goes.with(+bs: P.Bls(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +l: Nat, +c: Ss.Call, +d: Ss.Call, +es: List<&2, T.Entry>, +i: Nat, +u: Fl.State, k: T.Task.fine(bs, s, T.Task{own, T.Hand.runs{l}, T.Point.call{c}, es}), +h: Jump(bs, i, u, Ss.Call.step(bs, c), d),
  +g: T.Call.suits(bs, d), o: S.Own.low(bs, own, c), w: S.Entries.low(es, S.Call.rest(bs, c))) -> T.Task.fine(bs, s, T.Task{own, T.Hand.runs{l}, T.Point.call{d}, es}):
  (a, (_, b)) = k
  (comes.on(own, bs, s, i, u, c, d, a, o, h), (g, E.entries.on(es, T.Own.depth(own), bs, T.Task.start(bs, s, own), T.Point.call{c}, T.Point.call{d}, S.Call.rest(bs, c), b, w,
    jump.zero(bs, i, u, Ss.Call.step(bs, c), d, S.Call.rest(bs, c), h, E.over.refl(S.Call.rest(bs, c))), jump.up(bs, i, u, Ss.Call.step(bs, c), d, S.Call.rest(bs, c), h, E.over.refl(S.Call.rest(bs, c))),
    jump.frames(bs, i, u, Ss.Call.step(bs, c), d, S.Call.rest(bs, c), h, E.over.refl(S.Call.rest(bs, c))))))

def goes() -> S.Goes.on():
  +bs => +s => +own => +l => +c => +d => +es => +i => +u => k => h => +g => o => w => goes.with(bs, s, own, l, c, d, es, i, u, k, jump.of(bs, i, u, c, d, h), g, o, w)

# Good frames
# -----------

def Good(fs: P.Fs()) -> Data:
  {Re.Frames.are_good(fs) == True{} : Bool}

def good.rest(js: P.Fs(), +fs: P.Fs(), h: Good(P.On(js, fs))) -> Good(fs):
  match js:
    case Nil{}:
      h
    case Con{Fl.Frame{_, +vs}, +rest}:
      good.rest(rest, fs, K.and.r(Re.Val.is_good(vs, Re.Place.held{}), Re.Frames.are_good(P.On(rest, fs)), h))

def good.over(+gs: P.Fs(), +fs: P.Fs(), +h: Good(gs), o: P.Over(gs, fs)) -> Good(fs):
  (+js, +q) = o
  good.rest(js, fs, (%q : Good(_); h))

def good.con(+a: Fl.Val, +b: Fl.Val, +f: Nt.Fn, +fs: P.Fs(), +h: {(Re.Val.is_good(a, Re.Place.value{}) && Re.Val.is_good(b, Re.Place.held{})) && Re.Frames.are_good(fs) == True{} : Bool}) -> Good(Con{Fl.Frame{f, b}, fs}):
  K.and.i(Re.Val.is_good(b, Re.Place.held{}), Re.Frames.are_good(fs), K.and.r(Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.held{}), K.and.l(Re.Val.is_good(a, Re.Place.value{}) && Re.Val.is_good(b, Re.Place.held{}), Re.Frames.are_good(fs), h)),
    K.and.r(Re.Val.is_good(a, Re.Place.value{}) && Re.Val.is_good(b, Re.Place.held{}), Re.Frames.are_good(fs), h))

def good.block(w: Fl.Way, vs: Fl.Val, +f: Nt.Fn, +fs: P.Fs(), h: {Ss.Call.is_good(Ss.Call.block{f, w, vs, fs}) == True{} : Bool}) -> Good(T.Call.frames(Ss.Call.block{f, w, vs, fs})):
  match w vs:
    case Fl.Way.run{} +v0:
      K.and.r(Ss.Way.suits(Fl.Way.run{}, v0) && Re.Val.is_good(v0, Re.Place.held{}), Re.Frames.are_good(fs), h)
    case Fl.Way.exp{} +v0:
      K.and.r(Ss.Way.suits(Fl.Way.exp{}, v0) && Re.Val.is_good(v0, Re.Place.held{}), Re.Frames.are_good(fs), h)
    case Fl.Way.fun{+q} +v0:
      K.and.r(Ss.Way.suits(Fl.Way.fun{q}, v0) && Re.Val.is_good(v0, Re.Place.held{}), Re.Frames.are_good(fs), h)
    case Fl.Way.frame{} Fl.Val.con{+a, +b}:
      good.con(a, b, f, fs, h)
    case Fl.Way.frame{} Fl.Val.lab{+x}:
      K.ff(Good(fs), h)
    case Fl.Way.frame{} Fl.Val.rfl{}:
      K.ff(Good(fs), h)
    case Fl.Way.frame{} Fl.Val.opq{}:
      K.ff(Good(fs), h)
    case Fl.Way.frame{} Fl.Val.tup{+x, +y, +z}:
      K.ff(Good(fs), h)
    case Fl.Way.frame{} Fl.Val.ctor{+x, +y}:
      K.ff(Good(fs), h)
    case Fl.Way.frame{} Fl.Val.nat{+x}:
      K.ff(Good(fs), h)
    case Fl.Way.frame{} Fl.Val.u32{+x}:
      K.ff(Good(fs), h)
    case Fl.Way.frame{} Fl.Val.word{+x, +y}:
      K.ff(Good(fs), h)
    case Fl.Way.frame{} Fl.Val.odd{+x}:
      K.ff(Good(fs), h)
    case Fl.Way.frame{} Fl.Val.fun{+x, +y}:
      K.ff(Good(fs), h)
    case Fl.Way.frame{} Fl.Val.exp{+x, +y}:
      K.ff(Good(fs), h)
    case Fl.Way.frame{} Fl.Val.nil{}:
      K.ff(Good(fs), h)

def good.frames(c: Ss.Call, h: {Ss.Call.is_good(c) == True{} : Bool}) -> Good(T.Call.frames(c)):
  match c:
    case Ss.Call.done{_}:
      {==}
    case Ss.Call.block{+f, +w, +vs, +fs}:
      good.block(w, vs, f, fs, h)
    case Ss.Call.eval{+v, +fs}:
      K.and.r(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}), Re.Frames.are_good(fs), h)
    case Ss.Call.apply{_, +f, +p, +fs}:
      K.and.r(Fl.Val.is_term(f) && Re.Val.is_good(f, Re.Place.value{}) && Re.Val.is_good(p, Re.Place.value{}), Re.Frames.are_good(fs), h)
    case Ss.Call.call{_, _, +f, +x, +fs}:
      K.and.r(Fl.Val.is_term(f) && Re.Val.is_good(f, Re.Place.value{}) && Re.Val.is_good(x, Re.Place.value{}), Re.Frames.are_good(fs), h)

# a good value that goes to good frames is a good call
def give.good(+y: Fl.Val, +f: Fl.Frame, +fs: P.Fs(), +a: {Re.Val.is_good(y, Re.Place.value{}) == True{} : Bool}, h: Good(Con{f, fs})) -> {Ss.Call.is_good(Ss.Give.call(y, Con{f, fs})) == True{} : Bool}:
  match f:
    case Fl.Frame{+g, +vs}:
      %Equal.sym(Bool, Re.Val.is_good(y, Re.Place.value{}), True{}, a) : {(_ && Re.Val.is_good(vs, Re.Place.held{})) && Re.Frames.are_good(fs) == True{} : Bool}
      h

# A new task
# ----------

def beside.over(r: Nc.Beside, +fs: P.Fs()) -> P.Over(Nc.Beside.frames(r, fs), fs):
  match r:
    case Nc.Beside{_, _, _, +g, _, +js}:
      (Con{g, js}, {==})

def waits.good(+bs: P.Bls(), +o: T.Offer, +r: Nc.Beside, +fs: P.Fs(), k: T.Offer.comes(bs, o) & Nc.Beside.is_like(T.Offer.beside(o), r) & Good(Nc.Beside.frames(r, fs))) -> Good(fs):
  (_, (_, +g)) = k
  good.over(Nc.Beside.frames(r, fs), fs, g, beside.over(r, fs))

def suits.good(p: T.Point, h: T.Hand, +bs: P.Bls(), k: T.Point.suits(bs, p, h)) -> Good(T.Point.stay(p)):
  match p h:
    case T.Point.call{+c} T.Hand.runs{_}:
      good.frames(c, K.p2.fst({Ss.Call.is_good(c) == True{} : Bool}, T.There(bs, c), k))
    case T.Point.call{+c} T.Hand.parks{}:
      Empty.absurd(Good(T.Call.frames(c)), k)
    case T.Point.call{+c} T.Hand.leaves{_}:
      Empty.absurd(Good(T.Call.frames(c)), k)
    case T.Point.call{+c} T.Hand.left{}:
      Empty.absurd(Good(T.Call.frames(c)), k)
    case T.Point.waits{_, +o, +r, +fs} T.Hand.runs{_}:
      Empty.absurd(Good(fs), k)
    case T.Point.waits{_, +o, +r, +fs} T.Hand.parks{}:
      waits.good(bs, o, r, fs, k)
    case T.Point.waits{_, +o, +r, +fs} T.Hand.leaves{_}:
      waits.good(bs, o, r, fs, k)
    case T.Point.waits{_, +o, +r, +fs} T.Hand.left{}:
      waits.good(bs, o, r, fs, k)

def mid(es: List<&2, T.Entry>, +n: Nat, +bs: P.Bls(), +s: Fl.Step, +p: T.Point, +e: T.Entry, +more: List<&2, T.Entry>, h: T.Entries.fine(List.append(&2, T.Entry, es, Con{e, more}), bs, s, p, n)) -> T.Entry.fine(bs, s, p, e):
  match es:
    case Nil{}:
      (_, (b, _)) = h
      b
    case Con{+x, +rest}:
      (_, (_, c)) = h
      mid(rest, T.Entry.depth(x), bs, s, p, e, more, c)

def new.with(o: T.Offer, +bs: P.Bls(), +s: Fl.Step, +id: Nat, +fs: P.Fs(), +l: Nat, a: T.Offer.fine(bs, o), g: Good(Con{T.Offer.frame(o), fs})) -> T.Task.fine(bs, s, T.Task.new(id, o, fs, l)):
  match o a:
    case T.Offer{+f, +b} Inl{+c}:
      (Inr{(c, Inl{{==}})}, (Gv.suits(bs, Fl.Val.opq{}, Con{f, fs}, give.good(Fl.Val.opq{}, f, fs, {==}, g)), Unit{}))
    case T.Offer{+f, +b} Inr{+c}:
      (Inl{(c, {==})}, (Gv.suits(bs, Fl.Val.opq{}, Con{f, fs}, give.good(Fl.Val.opq{}, f, fs, {==}, g)), Unit{}))

def new.of(p: T.Phase, +bs: P.Bls(), +s0: Fl.Step, +s: Fl.Step, +q: T.Point, +id: Nat, +o: T.Offer, +fs: P.Fs(), +l: Nat, w: {S.Phase.is_self(p) == False{} : Bool}, +g: Good(T.Point.stay(q)), h: T.Entry.fine(bs, s0, q, T.Entry{id, o, p, fs})) -> T.Task.fine(bs, s, T.Task.new(id, o, fs, l)):
  match p:
    case T.Phase.self{+r}:
      K.ft(T.Task.fine(bs, s, T.Task.new(id, o, fs, l)), w)
    case T.Phase.open{}:
      (a, b) = h
      new.with(o, bs, s, id, fs, l, a, good.over(T.Point.stay(q), Con{T.Offer.frame(o), fs}, g, B.on.over(T.Point.stay(q), Con{T.Offer.frame(o), fs}, b)))
    case T.Phase.given{}:
      (a, b) = h
      new.with(o, bs, s, id, fs, l, a, good.over(T.Point.stay(q), Con{T.Offer.frame(o), fs}, g, B.on.over(T.Point.stay(q), Con{T.Offer.frame(o), fs}, b)))

def new.whole(+bs: P.Bls(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +h: T.Hand, +q: T.Point, +es: List<&2, T.Entry>, +more: List<&2, T.Entry>, +id: Nat, +o: T.Offer, +p: T.Phase, +fs: P.Fs(), +l: Nat, w: {S.Phase.is_self(p) == False{} : Bool},
  k: T.Task.fine(bs, s, T.Task{own, h, q, List.append(&2, T.Entry, es, Con{T.Entry{id, o, p, fs}, more})})) -> T.Task.fine(bs, s, T.Task.new(id, o, fs, l)):
  (_, (a, b)) = k
  new.of(p, bs, T.Task.start(bs, s, own), s, q, id, o, fs, l, w, suits.good(q, h, bs, a), mid(es, T.Own.depth(own), bs, T.Task.start(bs, s, own), q, T.Entry{id, o, p, fs}, more, b))

def new() -> S.New.fine():
  +bs => +s => +own => +h => +q => +es => +more => +id => +o => +p => +fs => +l => w => k => new.whole(bs, s, own, h, q, es, more, id, o, p, fs, l, w, k)

# A stop, and the way back
# ------------------------

def stop.fine(+bs: P.Bls(), +s: Fl.Step, t: T.Task, k: T.Task.fine(bs, s, t)) -> T.Task.fine(bs, s, T.Task.stop(t)):
  match t:
    case T.Task{+own, +h, +p, +es}:
      (a, (b, _)) = k
      (a, (b, Unit{}))

def stop() -> S.Stop.fine():
  +bs => +s => +t => k => stop.fine(bs, s, t, k)

def back.fine(+bs: P.Bls(), +s: Fl.Step, +c: Ss.Call, k: T.Check.comes(bs, s, Some{c})) -> T.Task.fine(bs, s, T.Task{None{}, T.Hand.runs{0n}, T.Point.call{c}, Nil{}}):
  (a, b) = k
  (a, (b, Unit{}))

def back() -> S.Back.fine():
  +bs => +s => +c => k => back.fine(bs, s, c, k)
