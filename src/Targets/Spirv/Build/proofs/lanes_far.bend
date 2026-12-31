# A call that goes on through more than one block
# ===============================================
#
# A function of the low language is not always one block of Flow: Array.new (Fun.fast of Select/impl.bend) makes a flat array in one step, where Flow
# calls itself for each half. So from one call of the machine to the next one Flow runs through some blocks, and all that is known of them is what the law block
# of Select/proofs/sim_spec.bend says: they take none of the frames that wait. This is enough for a task that is not in the frame of its own offer.
# A frame that waits for a value has always the code of its block, so there Hop of lanes_tasks.bend holds. The call at the end is said as Block.law of lanes_block.bend says it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/calls.bend as Cc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_then.bend as Th
import ../../../../Compiler/Select/proofs/sim_path.bend as P
import ./lanes_state.bend as T
import ./lanes_tasks.bend as S
import ./lanes_tasks_above.bend as B
import ./lanes_tasks_entries.bend as E
import ./lanes_tasks_steps.bend as G

# from the start of the call c to the state u, which makes the call d: as Ends.call of Select/proofs/sim_spec.bend
def Far(+bs: T.Blocks(), +i: Nat, +u: Fl.State, +s: Fl.Step, +d: Ss.Call) -> Data:
  Gc.And(Ss.Path(i, bs, s, u), Gc.And({Fl.State.step(bs, u) == Ss.Call.step(bs, d) : Fl.Step}, Th.Ends.in(u, d)))

# the work for an offer has come to its call beside, and the value of this call does not come back now
def Own.on(+bs: T.Blocks(), own: Maybe<&2, T.Own>, +c: Ss.Call) -> Type:
  match own:
    case None{}:
      Unit
    case Some{T.Own{_, +o, +fs}}:
      T.On(S.Call.rest(bs, c), Nc.Beside.frames(T.Offer.beside(o), fs))

# STATEMENT: a call goes on by Flow, as the law block says it
def Goes.far() -> Type:
  @+bs: T.Blocks() -> @+s: Fl.Step -> @+own: Maybe<&2, T.Own> -> @+l: Nat -> @+c: Ss.Call -> @+d: Ss.Call -> @+es: List<&2, T.Entry> -> @+i: Nat -> @+u: Fl.State ->
    T.Task.fine(bs, s, T.Task{own, T.Hand.runs{l}, T.Point.call{c}, es}) -> Far(bs, i, u, Ss.Call.step(bs, c), d) -> {Ss.Call.is_good(d) == True{} : Bool} -> Own.on(bs, own, c) -> S.Entries.low(es, S.Call.rest(bs, c)) ->
      T.Task.fine(bs, s, T.Task{own, T.Hand.runs{l}, T.Point.call{d}, es})

def first(s: Fl.Step, i: Nat, +bs: P.Bls(), +gs: P.Fs(), +fs: P.Fs(), h: Ss.Above(i, bs, s, gs), o: P.Over(Ss.Step.frames(s), fs)) -> Ss.Above(0n, bs, s, fs):
  match s i:
    case Fl.Step.next{Fl.State{+c, +e, +hs}} _:
      o
    case Fl.Step.done{+v} 0n:
      Empty.absurd(Ss.Above(0n, bs, Fl.Step.done{v}, fs), h)
    case Fl.Step.done{+v} 1n+_:
      Empty.absurd(Ss.Above(0n, bs, Fl.Step.done{v}, fs), h)
    case Fl.Step.stuck{} 0n:
      Empty.absurd(Ss.Above(0n, bs, Fl.Step.stuck{}, fs), h)
    case Fl.Step.stuck{} 1n+_:
      Empty.absurd(Ss.Above(0n, bs, Fl.Step.stuck{}, fs), h)
    case Fl.Step.wrong{} 0n:
      Empty.absurd(Ss.Above(0n, bs, Fl.Step.wrong{}, fs), h)
    case Fl.Step.wrong{} 1n+_:
      Empty.absurd(Ss.Above(0n, bs, Fl.Step.wrong{}, fs), h)

def far.zero(+bs: P.Bls(), +i: Nat, +u: Fl.State, +s: Fl.Step, +d: Ss.Call, +fs: P.Fs(), h: Far(bs, i, u, s, d), +o: P.Over(Ss.Step.frames(s), fs)) -> Ss.Above(0n, bs, s, fs):
  ((_, +a), _) = h
  first(s, i, bs, Ss.Step.frames(s), fs, a, o)

def far.up(+bs: P.Bls(), +i: Nat, +u: Fl.State, +s: Fl.Step, +d: Ss.Call, +fs: P.Fs(), +h: Far(bs, i, u, s, d), +o: P.Over(Ss.Step.frames(s), fs)) -> E.Up(bs, s, Ss.Call.step(bs, d), fs):
  (+p, (+e, _)) = h
  E.up.of(bs, s, Ss.Call.step(bs, d), fs, (1n+i, (Equal.trans(Fl.Step, Fl.State.run(1n+i, bs, s), Fl.State.step(bs, u), Ss.Call.step(bs, d), B.next.run(i, bs, s, u, B.path.run(i, bs, s, u, p)), e),
    (%Equal.sym(Nat, Nat.sub(i, 0n), i, B.sub.zero(i)) : Ss.Above(_, bs, s, fs); B.path.down(s, i, bs, u, fs, p, far.zero(bs, i, u, s, d, fs, h, o))))))

def far.frames(+bs: P.Bls(), +i: Nat, +u: Fl.State, +s: Fl.Step, +d: Ss.Call, +fs: P.Fs(), +h: Far(bs, i, u, s, d), +o: P.Over(Ss.Step.frames(s), fs)) -> P.Over(T.Call.frames(d), fs):
  (+p, (_, +t)) = h
  %Equal.sym(P.Fs(), T.Call.frames(d), B.frames.of(u), B.in.frames(u, d, t)) : P.Over(_, fs)
  G.path.frames(u, i, bs, s, fs, B.path.run(i, bs, s, u, p), B.path.down(s, i, bs, u, fs, p, far.zero(bs, i, u, s, d, fs, h, o)))

def start.few(ok: Bool, +c: Fl.Code, +vs: Fl.Val, +fs: P.Fs()) -> Gc.Le(E.Len(Ss.Step.frames(Fl.Step.start(ok, c, vs, fs))), E.Len(fs)):
  match ok:
    case True{}:
      K.le.refl(E.Len(fs))
    case False{}:
      K.le.of_zero(E.Len(fs))

def enter.few(m: Maybe<&2, Fl.Block>, +w: Fl.Way, +vs: Fl.Val, +fs: P.Fs()) -> Gc.Le(E.Len(Ss.Step.frames(Fl.Step.enter(m, w, vs, fs))), E.Len(fs)):
  match m:
    case Some{Fl.Block{+f, +w2, +n, +c}}:
      start.few(Fl.Way.is_eq(w2, w) && Nat.is_eq(n, Fl.Val.length(vs)), c, vs, fs)
    case None{}:
      K.le.of_zero(E.Len(fs))

def enter.rest(o: T.Offer, +bs: P.Bls(), +fs: P.Fs()) -> Gc.Le(E.Len(S.Call.rest(bs, T.Offer.enter(o, fs))), E.Len(fs)):
  match o:
    case T.Offer{Fl.Frame{+f, +vs}, _}:
      enter.few(Fl.Block.find(bs, f), Fl.Way.frame{}, Fl.Val.con{Fl.Val.opq{}, vs}, fs)

# the frame of the offer has not the frames of the call beside below it
def first.not(+o: T.Offer, -G: Type, +c: Ss.Call, +fs: P.Fs(), +bs: P.Bls(), +l: P.Over(S.Call.rest(bs, c), Nc.Beside.frames(T.Offer.beside(o), fs)), +e: {c == T.Offer.enter(o, fs) : Ss.Call}) -> G:
  E.no.longer(G, E.Len(fs), K.le.trans(1n+E.Len(fs), E.Len(Nc.Beside.frames(T.Offer.beside(o), fs)), E.Len(fs), E.beside.len(T.Offer.beside(o), fs),
    K.le.trans(E.Len(Nc.Beside.frames(T.Offer.beside(o), fs)), E.Len(S.Call.rest(bs, c)), E.Len(fs), E.over.len(S.Call.rest(bs, c), Nc.Beside.frames(T.Offer.beside(o), fs), l),
      (%Equal.sym(Ss.Call, c, T.Offer.enter(o, fs), e) : Gc.Le(E.Len(S.Call.rest(bs, _)), E.Len(fs)); enter.rest(o, bs, fs)))))

def own.on(+bs: P.Bls(), +o: T.Offer, +fs: P.Fs(), +i: Nat, +u: Fl.State, +c: Ss.Call, +d: Ss.Call, f: T.Offer.fine(bs, o), +l: P.Over(S.Call.rest(bs, c), Nc.Beside.frames(T.Offer.beside(o), fs)), +h: Far(bs, i, u, Ss.Call.step(bs, c), d),
  e: Either<{T.Point.call{c} == T.Point.call{T.Offer.enter(o, fs)} : T.Point}, T.Comes.above(bs, T.Beside.go(T.Offer.beside(o), fs), Ss.Call.step(bs, c), Nc.Beside.frames(T.Offer.beside(o), fs)) & T.On(T.Call.frames(c), Nc.Beside.frames(T.Offer.beside(o), fs))>) -> G.OwnIn(bs, o, fs, T.Point.call{d}):
  match e:
    case Inl{+q}:
      first.not(o, G.OwnIn(bs, o, fs, T.Point.call{d}), c, fs, bs, l, Equal.cong(T.Point, Ss.Call, z => G.point.call(z, c), T.Point.call{c}, T.Point.call{T.Offer.enter(o, fs)}, q))
    case Inr{Tuple{a, _}}:
      (f, Inr{(B.chain(bs, T.Beside.go(T.Offer.beside(o), fs), Ss.Call.step(bs, c), Ss.Call.step(bs, d), Nc.Beside.frames(T.Offer.beside(o), fs), a, far.zero(bs, i, u, Ss.Call.step(bs, c), d, Nc.Beside.frames(T.Offer.beside(o), fs), h, l),
          E.up.to(bs, Ss.Call.step(bs, c), Ss.Call.step(bs, d), Nc.Beside.frames(T.Offer.beside(o), fs), far.up(bs, i, u, Ss.Call.step(bs, c), d, Nc.Beside.frames(T.Offer.beside(o), fs), h, l))),
        B.over.on(T.Call.frames(d), Nc.Beside.frames(T.Offer.beside(o), fs), far.frames(bs, i, u, Ss.Call.step(bs, c), d, Nc.Beside.frames(T.Offer.beside(o), fs), h, l)))})

def own.some(+bs: P.Bls(), +o: T.Offer, +fs: P.Fs(), +i: Nat, +u: Fl.State, +c: Ss.Call, +d: Ss.Call, k: G.OwnIn(bs, o, fs, T.Point.call{c}), l: T.On(S.Call.rest(bs, c), Nc.Beside.frames(T.Offer.beside(o), fs)), +h: Far(bs, i, u, Ss.Call.step(bs, c), d)) -> G.OwnIn(bs, o, fs, T.Point.call{d}):
  (a, e) = k
  own.on(bs, o, fs, i, u, c, d, a, B.on.over(S.Call.rest(bs, c), Nc.Beside.frames(T.Offer.beside(o), fs), l), h, e)

def comes.on(own: Maybe<&2, T.Own>, +bs: P.Bls(), +s: Fl.Step, +i: Nat, +u: Fl.State, +c: Ss.Call, +d: Ss.Call, k: T.Task.comes(bs, s, own, T.Point.call{c}), l: Own.on(bs, own, c), +h: Far(bs, i, u, Ss.Call.step(bs, c), d)) -> T.Task.comes(bs, s, own, T.Point.call{d}):
  match own:
    case None{}:
      Cc.chain(bs, s, Ss.Call.step(bs, c), Ss.Call.step(bs, d), k, G.up.comes(bs, Ss.Call.step(bs, c), Ss.Call.step(bs, d), S.Call.rest(bs, c), far.up(bs, i, u, Ss.Call.step(bs, c), d, S.Call.rest(bs, c), h, E.over.refl(S.Call.rest(bs, c)))))
    case Some{T.Own{_, +o, +fs}}:
      own.some(bs, o, fs, i, u, c, d, k, l, h)

def goes.with(+bs: P.Bls(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +l: Nat, +c: Ss.Call, +d: Ss.Call, +es: List<&2, T.Entry>, +i: Nat, +u: Fl.State, k: T.Task.fine(bs, s, T.Task{own, T.Hand.runs{l}, T.Point.call{c}, es}), +h: Far(bs, i, u, Ss.Call.step(bs, c), d),
  +g: {Ss.Call.is_good(d) == True{} : Bool}, o: Own.on(bs, own, c), w: S.Entries.low(es, S.Call.rest(bs, c))) -> T.Task.fine(bs, s, T.Task{own, T.Hand.runs{l}, T.Point.call{d}, es}):
  (a, (_, b)) = k
  (comes.on(own, bs, s, i, u, c, d, a, o, h), (g, E.entries.on(es, T.Own.depth(own), bs, T.Task.start(bs, s, own), T.Point.call{c}, T.Point.call{d}, S.Call.rest(bs, c), b, w,
    far.zero(bs, i, u, Ss.Call.step(bs, c), d, S.Call.rest(bs, c), h, E.over.refl(S.Call.rest(bs, c))), far.up(bs, i, u, Ss.Call.step(bs, c), d, S.Call.rest(bs, c), h, E.over.refl(S.Call.rest(bs, c))),
    far.frames(bs, i, u, Ss.Call.step(bs, c), d, S.Call.rest(bs, c), h, E.over.refl(S.Call.rest(bs, c))))))

def far() -> Goes.far():
  +bs => +s => +own => +l => +c => +d => +es => +i => +u => k => h => +g => o => w => goes.with(bs, s, own, l, c, d, es, i, u, k, h, g, o, w)
