# A task that finds something wrong finds it before the call beside gives its value
# ================================================================================
#
# Task.wrong of lanes_tasks.bend says for the own work of a helper that its run on the frames that it has comes to a wrong step. That can be after the call beside gave its
# value, where the frame goes on with a hole, and then it says nothing of the program. Wrong says more: the call beside is wrong on all frames, as Beside.is_wrong
# (Compiler/Select/proofs/lanes_fork.bend) has it. A program that is right has no such offer.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/calls.bend as Cc
import ../../../../Compiler/Native/proofs/exits.bend as Ex
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/run_flow.bend as Rf
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_path.bend as P
import ../../../../Compiler/Select/proofs/lanes_path.bend as Lp
import ../../../../Compiler/Select/proofs/lanes_flag.bend as Fg
import ../../../../Compiler/Select/proofs/lanes_calls.bend as C
import ../../../../Compiler/Select/proofs/lanes_fork.bend as Fo
import ./lanes_state.bend as T
import ./lanes_tasks.bend as S
import ./lanes_tasks_ways.bend as Wy
import ./lanes_tasks_above.bend as B
import ./lanes_tasks_entries.bend as E
import ./lanes_blank.bend as Bl
import ./lanes_tasks_steps.bend as G
import ./lanes_tasks_waits.bend as H
import ./lanes_tasks_gets.bend as I
import ./lanes_tasks_said.bend as Td

def Wrong(+bs: T.Blocks(), +s: Fl.Step, own: Maybe<&2, T.Own>) -> Type:
  match own:
    case None{}:
      T.Comes(bs, s, Fl.Step.wrong{})
    case Some{T.Own{_, +o, _}}:
      G.Fine(bs, o) & Fo.Beside.is_wrong(bs, T.Offer.beside(o))

# On all frames
# -------------

# what the call beside does on its frames gs, it does on all frames, up to a state above them
def lift(b: Nc.Beside, +bs: P.Bls(), +gs: P.Fs(), +d: Fl.Code, +u: Fl.Val, +ks: P.Fs(), h: E.Up(bs, T.Beside.go(b, gs), P.At(d, u, ks, Nc.Beside.frames(b, gs)), Nc.Beside.frames(b, gs)), +f: Fl.Frame, +fs: P.Fs()) ->
  C.Reaches(bs, Nc.Beside.start(b, Nc.Beside.values(b), Con{f, fs}), P.At(d, u, ks, Con{f, fs})):
  match b:
    case Nc.Beside{+c, +e, +hs, +g, +ho, +js}:
      (+n, (+q, a)) = h
      (n, Lp.all(n, bs, Ex.Out.on{c, e, Nil{}}, d, u, ks, g, P.On(js, gs), B.above.full(n, bs, P.At(c, e, Nil{}, Con{g, P.On(js, gs)}), P.At(d, u, ks, Con{g, P.On(js, gs)}), Con{g, P.On(js, gs)}, a, q, (ks, {==})), q, f, fs))

# The frame of the last entry got x, and its block is wrong on all frames
# -----------------------------------------------------------------------

def waits.lift(+bs: P.Bls(), +o: T.Offer, +gs: P.Fs(), +w: Fl.Frame, +fs: P.Fs(), +x: Fl.Val, +c: Fl.Code, +t: I.Takes(bs, x, w, c), +ks: P.Fs(), +e: {fs == P.On(ks, Nc.Beside.frames(T.Offer.beside(o), gs)) : P.Fs()}, run: @+hs: P.Fs() -> T.Comes(bs, Fl.Step.ret(bs, x, Con{w, hs}), Fl.Step.wrong{}),
  h: T.Comes.above(bs, T.Beside.go(T.Offer.beside(o), gs), Ss.Call.step(bs, Ss.Give.call(x, Con{w, fs})), Nc.Beside.frames(T.Offer.beside(o), gs))) -> Fo.Beside.is_wrong(bs, T.Offer.beside(o)):
  +b = T.Offer.beside(o)
  +g0 = {Equal.trans(Fl.Step, Ss.Call.step(bs, Ss.Give.call(x, Con{w, fs})), Fl.Step.ret(bs, x, Con{w, fs}), Fl.Step.next{Fl.State{c, Fl.Val.con{x, I.env(w)}, fs}}, C.give.step(bs, x, Con{w, fs}), I.takes.all(bs, x, w, c, fs, t)) : {Ss.Call.step(bs, Ss.Give.call(x, Con{w, fs})) == Fl.Step.next{Fl.State{c, Fl.Val.con{x, I.env(w)}, fs}} : Fl.Step}}
  +k = {(%e : E.Up(bs, T.Beside.go(b, gs), Fl.Step.next{Fl.State{c, Fl.Val.con{x, I.env(w)}, _}}, Nc.Beside.frames(b, gs)); %g0 : E.Up(bs, T.Beside.go(b, gs), _, Nc.Beside.frames(b, gs)); E.up.of(bs, T.Beside.go(b, gs), Ss.Call.step(bs, Ss.Give.call(x, Con{w, fs})), Nc.Beside.frames(b, gs), h)) :
    E.Up(bs, T.Beside.go(b, gs), P.At(c, Fl.Val.con{x, I.env(w)}, ks, Nc.Beside.frames(b, gs)), Nc.Beside.frames(b, gs))}
  +f => +hs => Cc.chain(bs, Nc.Beside.start(b, Nc.Beside.values(b), Con{f, hs}), P.At(c, Fl.Val.con{x, I.env(w)}, ks, Con{f, hs}), Fl.Step.wrong{}, lift(b, bs, gs, c, Fl.Val.con{x, I.env(w)}, ks, k, f, hs),
    (%I.takes.all(bs, x, w, c, P.On(ks, Con{f, hs}), t) : T.Comes(bs, _, Fl.Step.wrong{}); run(P.On(ks, Con{f, hs}))))

def waits.some(+bs: P.Bls(), +o: T.Offer, +gs: P.Fs(), +w: Fl.Frame, +fs: P.Fs(), +x: Fl.Val, +c: Fl.Code, +t: I.Takes(bs, x, w, c), v: P.Over(fs, Nc.Beside.frames(T.Offer.beside(o), gs)), run: @+hs: P.Fs() -> T.Comes(bs, Fl.Step.ret(bs, x, Con{w, hs}), Fl.Step.wrong{}),
  h: T.Comes.above(bs, T.Beside.go(T.Offer.beside(o), gs), Ss.Call.step(bs, Ss.Give.call(x, Con{w, fs})), Nc.Beside.frames(T.Offer.beside(o), gs))) -> Fo.Beside.is_wrong(bs, T.Offer.beside(o)):
  (+ks, +e) = v
  waits.lift(bs, o, gs, w, fs, x, c, t, ks, e, run, h)

def waits.in(+bs: P.Bls(), +o: T.Offer, +gs: P.Fs(), +w: Fl.Frame, +fs: P.Fs(), +x: Fl.Val, +c: Fl.Code, +t: I.Takes(bs, x, w, c), +n: Gc.Le(E.Len(Nc.Beside.frames(T.Offer.beside(o), gs)), E.Len(fs)), run: @+hs: P.Fs() -> T.Comes(bs, Fl.Step.ret(bs, x, Con{w, hs}), Fl.Step.wrong{}),
  e: Either<{T.Point.call{Ss.Give.call(x, Con{w, fs})} == T.Point.call{T.Offer.enter(o, gs)} : T.Point}, T.Comes.above(bs, T.Beside.go(T.Offer.beside(o), gs), Ss.Call.step(bs, Ss.Give.call(x, Con{w, fs})), Nc.Beside.frames(T.Offer.beside(o), gs)) &
    T.On(T.Call.frames(Ss.Give.call(x, Con{w, fs})), Nc.Beside.frames(T.Offer.beside(o), gs))>) -> Fo.Beside.is_wrong(bs, T.Offer.beside(o)):
  match e:
    case Inl{+q}:
      H.not.enter(Fo.Beside.is_wrong(bs, T.Offer.beside(o)), o, gs, w, fs, x, n, H.point.eq(Ss.Give.call(x, Con{w, fs}), T.Offer.enter(o, gs), q))
    case Inr{Tuple{c0, l}}:
      waits.some(bs, o, gs, w, fs, x, c, t, E.over.drop(w, fs, Nc.Beside.frames(T.Offer.beside(o), gs), (%B.give.frames(x, Con{w, fs}) : P.Over(_, Nc.Beside.frames(T.Offer.beside(o), gs)); B.on.over(T.Call.frames(Ss.Give.call(x, Con{w, fs})), Nc.Beside.frames(T.Offer.beside(o), gs), l)), n), run, c0)

def hop.not(-X: Type, +bs: P.Bls(), +w: Fl.Frame, +fs: P.Fs(), +x: Fl.Val, +i: Nat, +u: Fl.State, +d: Ss.Call, hop: G.Jump(bs, i, u, Ss.Call.step(bs, Ss.Give.call(x, Con{w, fs})), d), +l: I.Lost(bs, x, w)) -> X:
  (g, _) = hop
  Fg.goes.not(X, i, bs, u, (%I.lost.all(bs, x, w, fs, l) : Fg.Goes(i, bs, _, u); %C.give.step(bs, x, Con{w, fs}) : Fg.Goes(i, bs, _, u); g))

def waits.own(+bs: P.Bls(), +x: Fl.Val, +w: Fl.Frame, +o: T.Offer, +gs: P.Fs(), +fs: P.Fs(), +i: Nat, +u: Fl.State, +d: Ss.Call, +hop: G.Jump(bs, i, u, Ss.Call.step(bs, Ss.Give.call(x, Con{w, fs})), d), +n: Gc.Le(E.Len(Nc.Beside.frames(T.Offer.beside(o), gs)), E.Len(fs)),
  run: @+hs: P.Fs() -> T.Comes(bs, Fl.Step.ret(bs, x, Con{w, hs}), Fl.Step.wrong{}), z: I.Took(bs, x, w), k: G.OwnIn(bs, o, gs, T.Point.call{Ss.Give.call(x, Con{w, fs})})) -> G.Fine(bs, o) & Fo.Beside.is_wrong(bs, T.Offer.beside(o)):
  match z:
    case Inl{+l}:
      hop.not(G.Fine(bs, o) & Fo.Beside.is_wrong(bs, T.Offer.beside(o)), bs, w, fs, x, i, u, d, hop, l)
    case Inr{Tuple{+c, +t}}:
      (f, e) = k
      (G.fine.of(bs, o, f), waits.in(bs, o, gs, w, fs, x, c, t, n, run, e))

def waits.wrong(own: Maybe<&2, T.Own>, +bs: P.Bls(), +s: Fl.Step, +w: Fl.Frame, +fs: P.Fs(), +x: Fl.Val, +i: Nat, +u: Fl.State, +d: Ss.Call, +hop: G.Jump(bs, i, u, Ss.Call.step(bs, Ss.Give.call(x, Con{w, fs})), d), +n: Gc.Le(T.Own.depth(own), E.Len(fs)),
  run: @+hs: P.Fs() -> T.Comes(bs, Fl.Step.ret(bs, x, Con{w, hs}), Fl.Step.wrong{}), k: T.Task.comes(bs, s, own, T.Point.call{Ss.Give.call(x, Con{w, fs})})) -> Wrong(bs, s, own):
  match own:
    case None{}:
      Cc.chain(bs, s, Ss.Call.step(bs, Ss.Give.call(x, Con{w, fs})), Fl.Step.wrong{}, k, C.reaches.from(bs, Ss.Call.step(bs, Ss.Give.call(x, Con{w, fs})), Fl.Step.ret(bs, x, Con{w, fs}), Fl.Step.wrong{}, C.give.step(bs, x, Con{w, fs}), run(fs)))
    case Some{T.Own{_, +o, +gs}}:
      waits.own(bs, x, w, o, gs, fs, i, u, d, hop, n, run, I.takes.or(bs, x, w), Bl.works(bs, o, gs, T.Point.call{Ss.Give.call(x, Con{w, fs})}, +q => Bl.under.not(bs, o, gs, x, w, fs, n, q), k))

# As in lanes_tasks_waits.bend
def waits.or(+k: Nat, +bs: P.Bls(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +g: Nt.Fn, +vs: Fl.Val, +b: Nc.Beside, +x: Fl.Val, +fs: P.Fs(), +es: List<&2, T.Entry>, +id: Nat, +p: T.Phase, +i: Nat, +u: Fl.State, +d: Ss.Call, +h: T.Hand, +away: {S.Hand.is_away(h) == True{} : Bool},
  +found: {Nc.Frame.beside(k, bs, [0n], Fl.Frame{g, vs}, Fl.Val.opq{}) == Some{b} : Wy.MB()}, +hop: G.Jump(bs, i, u, Ss.Call.step(bs, Ss.Give.call(x, Con{Fl.Frame{g, vs}, fs})), d), +good: T.Call.suits(bs, d),
  own0: T.Task.comes(bs, s, own, T.Point.call{Ss.Give.call(x, Con{Fl.Frame{g, vs}, fs})}), +n: Gc.Le(T.Own.depth(own), E.Len(fs)), l: S.Entries.low(es, fs), e: T.Entries.fine(es, bs, T.Task.start(bs, s, own), T.Point.call{Ss.Give.call(x, Con{Fl.Frame{g, vs}, fs})}, T.Own.depth(own)),
  w: Cc.Ends(k, bs, [0n], b, g, vs, x)) -> Either<Wrong(bs, s, own), H.Waiting(bs, s, own, h, id, T.Offer{Fl.Frame{g, vs}, b}, fs, es, p, d, x)>:
  match w:
    case Inl{Tuple{_, run}}:
      Inl{waits.wrong(own, bs, s, Fl.Frame{g, vs}, fs, x, i, u, d, hop, n, run, own0)}
    case Inr{Tuple{+r, Tuple{+at, Tuple{like, _}}}}:
      Inr{H.waits.is(k, bs, s, own, g, vs, b, x, fs, es, id, p, i, u, d, h, away, found, hop, good, own0, n, l, e, r, at, like, G.in.of(bs, r, fs, u, d, G.inside(k, bs, Fl.Frame{g, vs}, x, r, fs, i, u, d, at, hop)))}

def waits.kept(o: T.Offer, +bs: P.Bls(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +x: Fl.Val, +fs: P.Fs(), +es: List<&2, T.Entry>, +id: Nat, +p: T.Phase, +i: Nat, +u: Fl.State, +d: Ss.Call, +h: T.Hand, +away: {S.Hand.is_away(h) == True{} : Bool},
  +hop: G.Jump(bs, i, u, Ss.Call.step(bs, Ss.Give.call(x, Con{T.Offer.frame(o), fs})), d), +good: T.Call.suits(bs, d), a: T.Task.comes(bs, s, own, T.Point.call{Ss.Give.call(x, Con{T.Offer.frame(o), fs})}), f: G.Fine(bs, o),
  b: E.Below(T.Own.depth(own), fs, es), e: T.Entries.fine(es, bs, T.Task.start(bs, s, own), T.Point.call{Ss.Give.call(x, Con{T.Offer.frame(o), fs})}, T.Own.depth(own))) -> Either<Wrong(bs, s, own), H.Waiting(bs, s, own, h, id, o, fs, es, p, d, x)>:
  match o:
    case T.Offer{Fl.Frame{+g, +vs}, +b0}:
      (+k, +found) = f
      (+n, l) = b
      waits.or(k, bs, s, own, g, vs, b0, x, fs, es, id, p, i, u, d, h, away, found, hop, good, a, n, l, e, H.forked(k, bs, g, vs, b0, x, found))

def waits.with(+bs: P.Bls(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +x: Fl.Val, +fs: P.Fs(), +es: List<&2, T.Entry>, +id: Nat, +o: T.Offer, +p: T.Phase, +i: Nat, +u: Fl.State, +d: Ss.Call, +h: T.Hand, +cm: G.Fine(bs, o), +away: {S.Hand.is_away(h) == True{} : Bool},
  +hop: G.Jump(bs, i, u, Ss.Call.step(bs, Ss.Give.call(x, Con{T.Offer.frame(o), fs})), d), +good: T.Call.suits(bs, d), a: T.Task.comes(bs, s, own, T.Point.call{Ss.Give.call(x, Con{T.Offer.frame(o), fs})}),
  k: H.Kept(T.Own.depth(own), fs, es, bs, T.Task.start(bs, s, own), T.Point.call{Ss.Give.call(x, Con{T.Offer.frame(o), fs})}, T.Entry{id, o, p, fs})) -> Either<Wrong(bs, s, own), H.Waiting(bs, s, own, h, id, o, fs, es, p, d, x)>:
  (b, (e, _)) = k
  waits.kept(o, bs, s, own, x, fs, es, id, p, i, u, d, h, away, hop, good, a, cm, b, e)

def waits.whole(+bs: P.Bls(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +l: Nat, +x: Fl.Val, +fs: P.Fs(), +es: List<&2, T.Entry>, +id: Nat, +o: T.Offer, +p: T.Phase, +i: Nat, +u: Fl.State, +d: Ss.Call, +h: T.Hand, +cm: G.Fine(bs, o), +away: {S.Hand.is_away(h) == True{} : Bool},
  k: T.Task.fine(bs, s, T.Task{own, T.Hand.runs{l}, T.Point.call{Ss.Give.call(x, Con{T.Offer.frame(o), fs})}, List.append(&2, T.Entry, es, [T.Entry{id, o, p, fs}])}),
  +hop: G.Jump(bs, i, u, Ss.Call.step(bs, Ss.Give.call(x, Con{T.Offer.frame(o), fs})), d), +good: T.Call.suits(bs, d)) -> Either<Wrong(bs, s, own), H.Waiting(bs, s, own, h, id, o, fs, es, p, d, x)>:
  (a, (_, b)) = k
  waits.with(bs, s, own, x, fs, es, id, o, p, i, u, d, h, cm, away, hop, good, a, H.kept(es, T.Own.depth(own), T.Offer.frame(o), fs, bs, T.Task.start(bs, s, own), T.Point.call{Ss.Give.call(x, Con{T.Offer.frame(o), fs})}, T.Entry{id, o, p, fs}, B.give.frames(x, Con{T.Offer.frame(o), fs}), b))

# The value that is there does not fit
# ------------------------------------

def go.at(+c: Fl.Code, +e: Fl.Val, +g: Fl.Frame, +js: P.Fs(), +ks: P.Fs(), +gs: P.Fs()) -> {Fl.Step.next{Fl.State{c, e, Con{g, P.On(js, P.On(ks, gs))}}} == P.At(c, e, Con{g, P.On(js, ks)}, gs) : Fl.Step}:
  Equal.cong(P.Fs(), Fl.Step, z => Fl.Step.next{Fl.State{c, e, Con{g, z}}}, P.On(js, P.On(ks, gs)), P.On(P.On(js, ks), gs), Equal.sym(P.Fs(), P.On(P.On(js, ks), gs), P.On(js, P.On(ks, gs)), P.on.on(js, ks, gs)))

# the call beside of the own work comes to the call beside r, on all frames
def gets.lift(r: Nc.Beside, +bs: P.Bls(), +b: Nc.Beside, +gs: P.Fs(), +ks: P.Fs(), +u: E.Up(bs, T.Beside.go(b, gs), T.Beside.go(r, P.On(ks, Nc.Beside.frames(b, gs))), Nc.Beside.frames(b, gs)), +f: Fl.Frame, +hs: P.Fs()) -> C.Reaches(bs, Nc.Beside.start(b, Nc.Beside.values(b), Con{f, hs}), T.Beside.go(r, P.On(ks, Con{f, hs}))):
  match r:
    case Nc.Beside{+c, +e, +ho, +g, +hq, +js}:
      %Equal.sym(Fl.Step, Fl.Step.next{Fl.State{c, e, Con{g, P.On(js, P.On(ks, Con{f, hs}))}}}, P.At(c, e, Con{g, P.On(js, ks)}, Con{f, hs}), go.at(c, e, g, js, ks, Con{f, hs})) : C.Reaches(bs, Nc.Beside.start(b, Nc.Beside.values(b), Con{f, hs}), _)
      lift(b, bs, gs, c, e, Con{g, P.On(js, ks)}, (%go.at(c, e, g, js, ks, Nc.Beside.frames(b, gs)) : E.Up(bs, T.Beside.go(b, gs), _, Nc.Beside.frames(b, gs)); u), f, hs)

def gets.some(+bs: P.Bls(), +o: T.Offer, +gs: P.Fs(), +r: Nc.Beside, +fs: P.Fs(), +y: Fl.Val, +o1: T.Offer, k: I.Behind(bs, o, gs, r, fs), +h: I.Lost(bs, y, I.frame(r)), +q: Cc.Free(T.Offer.beside(o1)), like: Nc.Beside.is_like(T.Offer.beside(o1), r), w: Nc.Beside.gives(bs, T.Offer.beside(o1), y)) -> G.Fine(bs, o) & Fo.Beside.is_wrong(bs, T.Offer.beside(o)):
  (m, (u, (+ks, +e))) = k
  +v = {(%e : E.Up(bs, T.Beside.go(T.Offer.beside(o), gs), T.Beside.go(r, _), Nc.Beside.frames(T.Offer.beside(o), gs)); u) : E.Up(bs, T.Beside.go(T.Offer.beside(o), gs), T.Beside.go(r, P.On(ks, Nc.Beside.frames(T.Offer.beside(o), gs))), Nc.Beside.frames(T.Offer.beside(o), gs))}
  (m, +f => +hs => Cc.chain(bs, Nc.Beside.start(T.Offer.beside(o), Nc.Beside.values(T.Offer.beside(o)), Con{f, hs}), T.Beside.go(r, P.On(ks, Con{f, hs})), Fl.Step.wrong{}, gets.lift(r, bs, T.Offer.beside(o), gs, ks, v, f, hs),
    I.lost.comes(r, bs, y, P.On(ks, Con{f, hs}), h, Fo.value.like(bs, T.Offer.beside(o1), r, y, P.On(ks, Con{f, hs}), q, like, w))))

def gets.wrong(own: Maybe<&2, T.Own>, +bs: P.Bls(), +s: Fl.Step, +r: Nc.Beside, +fs: P.Fs(), +y: Fl.Val, +o1: T.Offer, k: I.Mine(own, bs, s, r, fs), +h: I.Lost(bs, y, I.frame(r)), +q: Cc.Free(T.Offer.beside(o1)), like: Nc.Beside.is_like(T.Offer.beside(o1), r), w: Nc.Beside.gives(bs, T.Offer.beside(o1), y)) -> Wrong(bs, s, own):
  match own:
    case None{}:
      Cc.chain(bs, s, T.Beside.go(r, fs), Fl.Step.wrong{}, I.data.comes(bs, s, T.Beside.go(r, fs), k), I.lost.comes(r, bs, y, fs, h, Fo.value.like(bs, T.Offer.beside(o1), r, y, fs, q, like, w)))
    case Some{T.Own{_, +o, +gs}}:
      gets.some(bs, o, gs, r, fs, y, o1, k, h, q, like, w)

# As in lanes_tasks_gets.bend
def gets.if(+bs: P.Bls(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: P.Fs(), +es: List<&2, T.Entry>, +l: Nat, +y: Fl.Val, +m: I.Mine(own, bs, s, r, fs), e: I.Lows(es, T.Own.depth(own), bs, T.Task.start(bs, s, own), T.Point.waits{id, o, r, fs}),
  +g: G.Good(Nc.Beside.frames(r, fs)), +a: {Re.Val.is_good(y, Re.Place.value{}) == True{} : Bool}, like: Nc.Beside.is_like(T.Offer.beside(o), r), w: Nc.Beside.gives(bs, T.Offer.beside(o), y), +q: Cc.Free(T.Offer.beside(o)), z: I.Took(bs, y, I.frame(r))) ->
  Either<Wrong(bs, s, own), T.Task.fine(bs, s, T.Task{own, T.Hand.runs{l}, T.Point.call{Ss.Give.call(y, Nc.Beside.frames(r, fs))}, es})>:
  match z:
    case Inl{+h}:
      Inl{gets.wrong(own, bs, s, r, fs, y, o, m, h, q, like, w)}
    case Inr{Tuple{+d, +t}}:
      Inr{I.gets.on(bs, s, own, id, o, r, fs, es, l, y, m, e, g, a, I.got(fs, r, bs, T.Offer.beside(o), y, d, q, t, like, w))}

def gets.with(+bs: P.Bls(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: P.Fs(), +es: List<&2, T.Entry>, +l: Nat, +y: Fl.Val, +m: I.Mine(own, bs, s, r, fs), e: I.Lows(es, T.Own.depth(own), bs, T.Task.start(bs, s, own), T.Point.waits{id, o, r, fs}), k: I.Suits(bs, o, r, fs), v: T.Said.one(bs, o, y)) ->
  Either<Wrong(bs, s, own), T.Task.fine(bs, s, T.Task{own, T.Hand.runs{l}, T.Point.call{Ss.Give.call(y, Nc.Beside.frames(r, fs))}, es})>:
  (f, (like, g)) = k
  (_, (w, a)) = v
  gets.if(bs, s, own, id, o, r, fs, es, l, y, m, e, g, a, like, w, I.free.of(o, bs, G.fine.of(bs, o, f)), I.takes.or(bs, y, I.frame(r)))

def gets.whole(+bs: P.Bls(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +h: T.Hand, +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: P.Fs(), +es: List<&2, T.Entry>, +l: Nat, +y: Fl.Val, k: T.Task.fine(bs, s, T.Task{own, h, T.Point.waits{id, o, r, fs}, es}), v: T.Said.one(bs, o, y)) ->
  Either<Wrong(bs, s, own), T.Task.fine(bs, s, T.Task{own, T.Hand.runs{l}, T.Point.call{Ss.Give.call(y, Nc.Beside.frames(r, fs))}, es})>:
  (a, (b, c)) = k
  gets.with(bs, s, own, id, o, r, fs, es, l, y, I.mine.of(own, bs, s, id, o, r, fs, a), I.lows(es, T.Own.depth(own), bs, T.Task.start(bs, s, own), T.Point.waits{id, o, r, fs}, c), I.suits.of(h, bs, id, o, r, fs, b), v)

# The own work gives a value: the frame of its call beside takes one, so it is fine
# ---------------------------------------------------------------------------------

def Takes(+bs: T.Blocks(), +o: T.Offer) -> Data:
  {Rf.is_next(Fl.Step.ret(bs, Fl.Val.opq{}, [I.frame(T.Offer.beside(o))])) == True{} : Bool}

# whether a frame takes a value does not depend on the value
def start.next(ok: Bool, +c: Fl.Code, +vs: Fl.Val, +ws: Fl.Val, h: {Fl.Step.start(ok, c, vs, Nil{}) == Fl.Step.wrong{} : Fl.Step}, n: {Rf.is_next(Fl.Step.start(ok, c, ws, Nil{})) == True{} : Bool}) -> Empty:
  match ok:
    case True{}:
      K.ft(Empty, Equal.cong(Fl.Step, Bool, z => Rf.is_next(z), Fl.Step.next{Fl.State{c, vs, Nil{}}}, Fl.Step.wrong{}, h))
    case False{}:
      K.ff(Empty, n)

def enter.next(b: Maybe<&2, Fl.Block>, +x: Fl.Val, +y: Fl.Val, +vs: Fl.Val, h: {Fl.Step.enter(b, Fl.Way.frame{}, Fl.Val.con{x, vs}, Nil{}) == Fl.Step.wrong{} : Fl.Step}, n: {Rf.is_next(Fl.Step.enter(b, Fl.Way.frame{}, Fl.Val.con{y, vs}, Nil{})) == True{} : Bool}) -> Empty:
  match b:
    case Some{Fl.Block{_, +w, +m, +c}}:
      start.next(Fl.Way.is_eq(w, Fl.Way.frame{}) && Nat.is_eq(m, 1n+Fl.Val.length(vs)), c, Fl.Val.con{x, vs}, Fl.Val.con{y, vs}, h, n)
    case None{}:
      K.ff(Empty, n)

def lost.not(g: Fl.Frame, +bs: P.Bls(), +x: Fl.Val, +y: Fl.Val, h: I.Lost(bs, x, g), n: {Rf.is_next(Fl.Step.ret(bs, y, [g])) == True{} : Bool}) -> Empty:
  match g:
    case Fl.Frame{+f, +vs}:
      enter.next(Fl.Block.find(bs, f), x, y, vs, h, n)

def said.or(+bs: P.Bls(), +o: T.Offer, +fs: P.Fs(), +y: Fl.Val, f: T.Offer.comes(bs, o), +a: {Re.Val.is_good(y, Re.Place.value{}) == True{} : Bool}, +t0: Takes(bs, o), u: E.Up(bs, T.Beside.go(T.Offer.beside(o), fs), Fl.Step.ret(bs, y, Nc.Beside.frames(T.Offer.beside(o), fs)), Nc.Beside.frames(T.Offer.beside(o), fs)),
  z: I.Took(bs, y, I.frame(T.Offer.beside(o)))) -> T.Said.one(bs, o, y):
  match z:
    case Inl{+h}:
      Empty.absurd(T.Said.one(bs, o, y), lost.not(I.frame(T.Offer.beside(o)), bs, y, Fl.Val.opq{}, h, t0))
    case Inr{Tuple{+d, +t}}:
      (f, (Td.gives(T.Offer.beside(o), bs, y, fs, d, t, u), a))

def said.parts(+bs: P.Bls(), +o: T.Offer, +fs: P.Fs(), +y: Fl.Val, +t0: Takes(bs, o), w: T.Comes.above(bs, T.Beside.go(T.Offer.beside(o), fs), Ss.Call.step(bs, Ss.Give.call(y, Nc.Beside.frames(T.Offer.beside(o), fs))), Nc.Beside.frames(T.Offer.beside(o), fs)),
  +g: T.Call.suits(bs, Ss.Give.call(y, Nc.Beside.frames(T.Offer.beside(o), fs))), k: Bl.Works(bs, o, fs, T.Point.call{Ss.Give.call(y, Nc.Beside.frames(T.Offer.beside(o), fs))})) -> T.Said.one(bs, o, y):
  (f, _) = k
  said.or(bs, o, fs, y, f, Td.value.good(T.Offer.beside(o), y, fs, K.p2.fst({Ss.Call.is_good(Ss.Give.call(y, Nc.Beside.frames(T.Offer.beside(o), fs))) == True{} : Bool}, T.There(bs, Ss.Give.call(y, Nc.Beside.frames(T.Offer.beside(o), fs))), g)), t0, E.up.of(bs, T.Beside.go(T.Offer.beside(o), fs), Fl.Step.ret(bs, y, Nc.Beside.frames(T.Offer.beside(o), fs)), Nc.Beside.frames(T.Offer.beside(o), fs),
    (%C.give.step(bs, y, Nc.Beside.frames(T.Offer.beside(o), fs)) : T.Comes.above(bs, T.Beside.go(T.Offer.beside(o), fs), _, Nc.Beside.frames(T.Offer.beside(o), fs)); w)), I.takes.or(bs, y, I.frame(T.Offer.beside(o))))

def said.whole(+bs: P.Bls(), +s: Fl.Step, +id: Nat, +o: T.Offer, +fs: P.Fs(), +l: Nat, +y: Fl.Val, +es: List<&2, T.Entry>, +t0: Takes(bs, o), w: T.Comes.above(bs, T.Beside.go(T.Offer.beside(o), fs), Ss.Call.step(bs, Ss.Give.call(y, Nc.Beside.frames(T.Offer.beside(o), fs))), Nc.Beside.frames(T.Offer.beside(o), fs)),
  k: T.Task.fine(bs, s, T.Task{Some{T.Own{id, o, fs}}, T.Hand.runs{l}, T.Point.call{Ss.Give.call(y, Nc.Beside.frames(T.Offer.beside(o), fs))}, es})) -> T.Said.one(bs, o, y):
  (a, (g, _)) = k
  said.parts(bs, o, fs, y, t0, w, g, Bl.works(bs, o, fs, T.Point.call{Ss.Give.call(y, Nc.Beside.frames(T.Offer.beside(o), fs))}, +q => Bl.gives.not(bs, o, fs, y, q), a))
