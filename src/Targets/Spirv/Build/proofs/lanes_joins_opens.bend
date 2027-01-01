# The state behind a jump after which the lane has the same entries
# =================================================================
#
# For each such jump (F2 in handover/join/families.txt). LEMMA opens: when the lane has saved, and its task is at the start of the call e, the state is open again. This is the premise Others.now of ./lanes_next_opens.bend for the cells
# that the jump gives (Now of ./lanes_joins_step.bend).
#
#   Jump, Bound   what the lane wrote, and what the turn of all lanes gives       ./lanes_joins_opens_off.bend
#   Highs, News   of the first lane: two words of the list of frames, and the words that the mode of the first lane alone asks for
#   Zero          of the first lane: its status is 0, and behind the pass its pages are in the memory     ./lanes_inside_rest.bend

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_all.bend as Tl
import ./lanes_ground.bend as E
import ./lanes_rest.bend as Re
import ./lanes_rest_told.bend as Td
import ./lanes_next_call.bend as Nc
import ./lanes_helper_far.bend as Hf
import ./lanes_next_opens.bend as Nx
import ./lanes_lane_call.bend as Lc
import ./lanes_still_off.bend as So
import ./lanes_inside_rest.bend as Rs
import ./lanes_joins_step.bend as Js
import ./lanes_joins_lane.bend as Jl
import ./lanes_joins_parked.bend as Jp
import ./lanes_joins_opens_off.bend as Of
import ./lanes_joins_opens_on.bend as On

def Tasks() -> Data:
  List<&2, S.Task>

def Lanes() -> Data:
  List<&2, S.Lane>

# The question fits the program still
# -----------------------------------

# the lane of the only task
def Sole(a: S.All) -> Nat:
  match a:
    case S.All{Con{S.Task{_, S.Hand.runs{l}, _, _}, Nil{}}, _, _}:
      l
    case _:
      1n

def sole(+j: Nat, xs: Tasks(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, ys: Tasks(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>) -> Hp.Ex(Nat, n => {Sole(Nc.With(xs, Nc.Runs(1n+j, own, c, es), ys, sd, ck)) == 1n+n : Nat}):
  match xs ys:
    case Nil{} Nil{}:
      (j, {==})
    case Nil{} Con{_, _}:
      (0n, {==})
    case Con{S.Task{_, S.Hand.runs{_}, _, _}, Nil{}} _:
      (0n, {==})
    case Con{S.Task{_, S.Hand.runs{_}, _, _}, Con{_, _}} _:
      (0n, {==})
    case Con{S.Task{_, S.Hand.parks{}, _, _}, _} _:
      (0n, {==})
    case Con{S.Task{_, S.Hand.leaves{_}, _, _}, _} _:
      (0n, {==})
    case Con{S.Task{_, S.Hand.left{}, _, _}, _} _:
      (0n, {==})

def not.over(+a: S.All, -X: Type, k: Hp.Ex(Nat, n => {Sole(a) == 1n+n : Nat}), h: N.Is.over(a)) -> X:
  match k h:
    case Tuple{+n, +e} Tuple{+v, +f}:
      K.zero.succ(X, n, Equal.trans(Nat, 0n, Sole(a), 1n+n, Equal.sym(Nat, Sole(a), 0n, Equal.cong(S.All, Nat, z => Sole(z), a, N.Alone(Ss.Call.done{v}, None{}), f)), e))

def fits(-p: Data, +two: Nat, l: Nat, +xs: Tasks(), +ys: Tasks(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +b: S.All, +u: Mm.Buffers, +w: Mm.Buffers, z: Rs.Zero(l, u, w), h: N.Asks.fit(p, two, Nc.With(xs, Nc.Runs(l, own, c, es), ys, sd, ck), u)) -> N.Asks.fit(p, two, b, u):
  match l z h:
    case 0n Tuple{z, _} _:
      Inl{(0, (z, Inl{{==}}))}
    case 1n+_ _ Inl{x}:
      Inl{x}
    case 1n++j _ Inr{Tuple{x, _}}:
      not.over(Nc.With(xs, Nc.Runs(1n+j, own, c, es), ys, sd, ck), N.Asks.fit(p, two, b, u), sole(j, xs, own, c, es, ys, sd, ck), x)

def told(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +l: Nat, +w0: Nat, +xs: Tasks(), +ys: Tasks(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +b: S.All, +u: Mm.Buffers, +w: Mm.Buffers, z: Rs.Zero(l, u, w), h: Rs.Rest(N.Turn{g, q, s, r, e0, wd}, l, w0, Nc.With(xs, Nc.Runs(l, own, c, es), ys, sd, ck), u)) -> Rs.Rest(N.Turn{g, q, s, r, e0, wd}, l, w0, b, u):
  match h:
    case Tuple{Tuple{a, f}, k}:
      ((a, fits(N.Stuck(g, s), N.Prog.two(g), l, xs, ys, sd, ck, own, c, es, b, u, w, z, f)), k)

def wrote(+g: N.Prog, +ps: H.Spots(), +r: U32, +wd: Nat, +l: Nat, +w0: Nat, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, bd: Of.Bound(g, r, wd, l, w0, u), sy: Jl.Stays(g, l, ps, cs, u, w)) -> Rs.Wrote(g, l, cs, Nil{}, u, w):
  match bd sy:
    case Tuple{_, Tuple{_, Tuple{hl, Tuple{ro, _}}}} Tuple{_, k}:
      ((hl, ro), k)

# The state off
# -------------

# the epoch of this state is the next one, and the lane has still the old one in its slice
def none(+g: N.Prog, +q: Ss.Fix, +ps: H.Spots(), +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +w0: Nat, +i: Maybe<&2, N.Far>, +cs: S.Cells, +ds: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +a: S.All, +said: List<&2, Nat>, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>, +ro: Re.Room(N.Prog.two(g)), +sy: Jl.Stays(g, 0n, ps, cs, u, w), sa: Nc.Task.start(g, e0, said, ds, w, 0n, own, e, es), h: Lc.Off.with(i, N.Turn{g, q, s0, r, e0, wd}, 0n, w0, a, u, cs)) -> Empty:
  match sa h:
    case Tuple{_, Tuple{+v, Tuple{+vo, Tuple{+ek, _}}}} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{+ep, _}, _}}}}}}}:
      +two = N.Prog.two(g)
      So.none(two, e0, w, v, Td.small(two, ro), Equal.trans(Maybe<&2, U32>, S.Link(w, two, G.At.epoch()), S.Link(u, two, G.At.epoch()), Some{U32.inc(e0)}, Jl.first(g, ps, cs, u, w, G.At.epoch(), {==}, {==}, ro, sy), ep), vo, ek)

def once.of(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +o: Nat, +a: S.All, +us: Tasks(), +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32, h: N.Others.now.far(i, N.Turn{g, q, s, r, e, w}, o, a, us, cs, bs, p, k, c)) -> S.All.once(a):
  match h:
    case Tuple{Tuple{_, Tuple{_, on}}, _}:
      on

def once.off(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +l: Nat, +w0: Nat, +a: S.All, +u: Mm.Buffers, +cs: S.Cells, h: Lc.Off.with(i, N.Turn{g, q, s, r, e, w}, l, w0, a, u, cs)) -> S.All.once(a):
  match h:
    case Tuple{+p, Tuple{+k, Tuple{+c, Tuple{o, _}}}}:
      once.of(None{}, g, q, s, r, e, w, 1n+l, a, S.Tasks.rest(N.All.tasks(a)), cs, u, p, k, c, o)

# a lane from 1 on is not that of the first task
def not.lead(own: Maybe<&2, S.Own>, +j: Nat, +c: Ss.Call, +es: List<&2, S.Entry>, +ys: Tasks(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, -X: Type, h: S.All.once(Nc.With(Nil{}, Nc.Runs(1n+j, own, c, es), ys, sd, ck))) -> X:
  match own h:
    case None{} Tuple{e, _}:
      K.zero.succ(X, j, Equal.sym(Nat, 1n+j, 0n, e))
    case Some{_} Tuple{z, _}:
      Empty.absurd(X, z)

def off.far(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +ps: H.Spots(), +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +j: Nat, +w0: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +s2: S.Space, +u: Mm.Buffers, +w: Mm.Buffers, xs: Tasks(), +ys: Tasks(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: List<&2, S.Entry>,
  +bd: Of.Bound(g, r, wd, 1n+j, w0, u), +jp: Of.Jump(g, q, ps, 1n+j, ck, m, shown, notes, ss, s, s2, u, w), +ow: N.Task.goes(g, e0, S.Said.ids(sd), Js.Now(m, shown, notes, ss, 1n+j, s2), w, Nc.Runs(1n+j, own, e, es)),
  +on: S.All.once(Nc.With(xs, Nc.Runs(1n+j, own, c, es), ys, sd, ck)), h: Lc.Off.with(Some{i}, N.Turn{g, q, s0, r, e0, wd}, 1n+j, w0, Nc.With(xs, Nc.Runs(1n+j, own, c, es), ys, sd, ck), u, S.Cells{m, shown, notes, ss})) -> Lc.Off.with(Some{i}, N.Turn{g, q, s0, r, e0, wd}, 1n+j, w0, Nc.With(xs, Nc.Runs(1n+j, own, e, es), ys, sd, ck), w, Js.Now(m, shown, notes, ss, 1n+j, s2)):
  match xs on h:
    case Nil{} on _:
      not.lead(own, j, c, es, ys, sd, ck, Lc.Off.with(Some{i}, N.Turn{g, q, s0, r, e0, wd}, 1n+j, w0, Nc.With(Nil{}, Nc.Runs(1n+j, own, e, es), ys, sd, ck), w, Js.Now(m, shown, notes, ss, 1n+j, s2)), on)
    case Con{+t0, +rest} +on h:
      Of.off(Some{i}, g, q, ps, s0, r, e0, wd, j, w0, m, shown, notes, ss, s, s2, u, w, t0, rest, ys, sd, ck, own, c, e, es, bd, jp, on, ow, h)

def real.off(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +ps: H.Spots(), +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +l: Nat, +w0: Nat, +ck: Maybe<&2, Ss.Call>, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +s2: S.Space, +u: Mm.Buffers, +w: Mm.Buffers, +a: S.All,
  bd: Of.Bound(g, r, wd, l, w0, u), +wh: Hf.Whole(u), jp: Of.Jump(g, q, ps, l, ck, m, shown, notes, ss, s, s2, u, w), h: Lc.Off.with(Some{i}, N.Turn{g, q, s0, r, e0, wd}, l, w0, a, u, S.Cells{m, shown, notes, ss})) -> Hf.Held(N.Prog.layout(g), w, Js.Now(m, shown, notes, ss, l, s2)):
  match h:
    case Tuple{+p, Tuple{+k, Tuple{+c, Tuple{o, _}}}}:
      Of.real(g, q, ps, r, wd, l, w0, ck, m, shown, notes, ss, s, s2, u, w, bd, wh, jp, Of.known(None{}, g, q, s0, r, e0, wd, 1n+l, a, S.Tasks.rest(N.All.tasks(a)), S.Cells{m, shown, notes, ss}, u, p, k, c, o))

def real.on(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +ps: H.Spots(), +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +l: Nat, +w0: Nat, +ck: Maybe<&2, Ss.Call>, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +s2: S.Space, +u: Mm.Buffers, +w: Mm.Buffers, +a: S.All,
  bd: Of.Bound(g, r, wd, l, w0, u), +wh: Hf.Whole(u), jp: Of.Jump(g, q, ps, l, ck, m, shown, notes, ss, s, s2, u, w), h: Lc.On.with(Some{i}, N.Turn{g, q, s0, r, e0, wd}, l, w0, a, u, S.Cells{m, shown, notes, ss})) -> Hf.Held(N.Prog.layout(g), w, Js.Now(m, shown, notes, ss, l, s2)):
  match h:
    case Tuple{+mo, Tuple{+p, Tuple{+k, Tuple{+c, Tuple{Tuple{o, _}, _}}}}}:
      Of.real(g, q, ps, r, wd, l, w0, ck, m, shown, notes, ss, s, s2, u, w, bd, wh, jp, Of.known(Some{i}, g, q, s0, r, e0, wd, 1n+l, a, N.All.tasks(a), S.Cells{m, shown, notes, ss}, u, p, k, c, o))

def room(+g: N.Prog, +r: U32, +wd: Nat, +l: Nat, +w0: Nat, +u: Mm.Buffers, h: Of.Bound(g, r, wd, l, w0, u)) -> Re.Room(N.Prog.two(g)):
  Of.bound.o(g, r, wd, l, w0, u, h)

def stays(+g: N.Prog, +q: Ss.Fix, +ps: H.Spots(), +l: Nat, +ck: Maybe<&2, Ss.Call>, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +s2: S.Space, +u: Mm.Buffers, +w: Mm.Buffers, h: Of.Jump(g, q, ps, l, ck, m, shown, notes, ss, s, s2, u, w)) -> Jl.Stays(g, l, ps, S.Cells{m, shown, notes, ss}, u, w):
  ((a, _), _) = h
  a

def off(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +ps: H.Spots(), +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, l: Nat, +w0: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +s2: S.Space, +u: Mm.Buffers, +w: Mm.Buffers, +xs: Tasks(), +ys: Tasks(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: List<&2, S.Entry>,
  +bd: Of.Bound(g, r, wd, l, w0, u), +wh: Hf.Whole(u), +jp: Of.Jump(g, q, ps, l, ck, m, shown, notes, ss, s, s2, u, w), sa: Nc.Task.start(g, e0, S.Said.ids(sd), Js.Now(m, shown, notes, ss, l, s2), w, l, own, e, es),
  +h: Lc.Off.with(Some{i}, N.Turn{g, q, s0, r, e0, wd}, l, w0, Nc.With(xs, Nc.Runs(l, own, c, es), ys, sd, ck), u, S.Cells{m, shown, notes, ss})) -> Lc.Off.with(Some{Nc.Far.next(l, i)}, N.Turn{g, q, s0, r, e0, wd}, l, w0, Nc.With(xs, Nc.Runs(l, own, e, es), ys, sd, ck), w, Js.Now(m, shown, notes, ss, l, s2)):
  match l bd jp sa h:
    case 0n +bd +jp sa h:
      +cs = {S.Cells{m, shown, notes, ss} : S.Cells}
      Empty.absurd(Lc.Off.with(Some{Nc.Far.next(0n, i)}, N.Turn{g, q, s0, r, e0, wd}, 0n, w0, Nc.With(xs, Nc.Runs(0n, own, e, es), ys, sd, ck), w, Js.Now(m, shown, notes, ss, 0n, s2)),
        none(g, q, ps, s0, r, e0, wd, w0, Some{i}, cs, Js.Now(m, shown, notes, ss, 0n, s2), u, w, Nc.With(xs, Nc.Runs(0n, own, c, es), ys, sd, ck), S.Said.ids(sd), own, e, es, room(g, r, wd, 0n, w0, u, bd), stays(g, q, ps, 0n, ck, m, shown, notes, ss, s, s2, u, w, jp), sa, h))
    case 1n++j +bd +jp sa +h:
      off.far(i, g, q, ps, s0, r, e0, wd, j, w0, m, shown, notes, ss, s, s2, u, w, xs, ys, sd, ck, own, c, e, es, bd, jp, Nc.goes(g, e0, S.Said.ids(sd), Js.Now(m, shown, notes, ss, 1n+j, s2), w, 1n+j, own, e, es, real.off(i, g, q, ps, s0, r, e0, wd, 1n+j, w0, ck, m, shown, notes, ss, s, s2, u, w, Nc.With(xs, Nc.Runs(1n+j, own, c, es), ys, sd, ck), bd, wh, jp, h), sa), once.off(Some{i}, g, q, s0, r, e0, wd, 1n+j, w0, Nc.With(xs, Nc.Runs(1n+j, own, c, es), ys, sd, ck), u, S.Cells{m, shown, notes, ss}, h), h)

# The state
# ---------

def with(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +ps: H.Spots(), +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +l: Nat, +w0: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +s2: S.Space, +u: Mm.Buffers, +w: Mm.Buffers, +xs: Tasks(), +ys: Tasks(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: List<&2, S.Entry>,
  +bd: Of.Bound(g, r, wd, l, w0, u), +wh: Hf.Whole(u), +lay: Gc.Layout.fine(N.Prog.layout(g)), up: E.Ends.up(u, w), +jp: Of.Jump(g, q, ps, l, ck, m, shown, notes, ss, s, s2, u, w), hi: Jp.Highs(l, s, s2, u, w), en: Hp.Ex(Maybe<&2, S.Frames()>, x => S.Call.enters(e, x)), nw: On.News(g, l, u, w), +sa: Nc.Task.start(g, e0, S.Said.ids(sd), Js.Now(m, shown, notes, ss, l, s2), w, l, own, e, es),
  h: Nx.Open.with(i, N.Turn{g, q, s0, r, e0, wd}, l, w0, Nc.With(xs, Nc.Runs(l, own, c, es), ys, sd, ck), u, S.Cells{m, shown, notes, ss})) -> Nx.Open.with(Nc.Far.next(l, i), N.Turn{g, q, s0, r, e0, wd}, l, w0, Nc.With(xs, Nc.Runs(l, own, e, es), ys, sd, ck), w, Js.Now(m, shown, notes, ss, l, s2)):
  match h:
    case Inl{+x}:
      Inl{On.on(i, g, q, ps, s0, r, e0, wd, l, w0, m, shown, notes, ss, s, s2, u, w, xs, ys, sd, ck, own, c, e, es, bd, lay, up, jp, hi, en, nw, Nc.goes.far(i, g, e0, S.Said.ids(sd), Js.Now(m, shown, notes, ss, l, s2), w, l, own, e, es, real.on(i, g, q, ps, s0, r, e0, wd, l, w0, ck, m, shown, notes, ss, s, s2, u, w, Nc.With(xs, Nc.Runs(l, own, c, es), ys, sd, ck), bd, wh, jp, x), sa), x)}
    case Inr{+x}:
      Inr{off(i, g, q, ps, s0, r, e0, wd, l, w0, m, shown, notes, ss, s, s2, u, w, xs, ys, sd, ck, own, c, e, es, bd, wh, jp, sa, x)}

def far(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +l: Nat, +w0: Nat, +b: S.All, +w: Mm.Buffers, +cs: S.Cells, re: Rs.Rest(N.Turn{g, q, s, r, e0, wd}, l, w0, b, w), h: Nx.Open.with(i, N.Turn{g, q, s, r, e0, wd}, l, w0, b, w, cs)) -> L.Open.far(Some{i}, N.Turn{g, q, s, r, e0, wd}, l, w0, b, w):
  match re h:
    case Tuple{a, k} Inl{x}:
      ((Inl{(cs, x)}, a), k)
    case Tuple{a, k} Inr{x}:
      ((Inr{Inl{(cs, x)}}, a), k)

def rest(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +l: Nat, +w0: Nat, +a: S.All, +u: Mm.Buffers, h: L.Open.far(Some{i}, N.Turn{g, q, s, r, e0, wd}, l, w0, a, u)) -> Rs.Rest(N.Turn{g, q, s, r, e0, wd}, l, w0, a, u):
  match h:
    case Tuple{Tuple{_, a}, k}:
      (a, k)

# LEMMA
def opens(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +ps: H.Spots(), +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +l: Nat, +w0: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +s2: S.Space, +u: Mm.Buffers, +w: Mm.Buffers, +xs: Tasks(), +ys: Tasks(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: List<&2, S.Entry>,
  +bd: Of.Bound(g, r, wd, l, w0, u), +wh: Hf.Whole(u), +lay: Gc.Layout.fine(N.Prog.layout(g)), up: E.Ends.up(u, w), +jp: Of.Jump(g, q, ps, l, ck, m, shown, notes, ss, s, s2, u, w), hi: Jp.Highs(l, s, s2, u, w), en: Hp.Ex(Maybe<&2, S.Frames()>, x => S.Call.enters(e, x)), nw: On.News(g, l, u, w), +ze: Rs.Zero(l, u, w), +sa: Nc.Task.start(g, e0, S.Said.ids(sd), Js.Now(m, shown, notes, ss, l, s2), w, l, own, e, es),
  op: L.Open.far(Some{i}, N.Turn{g, q, s0, r, e0, wd}, l, w0, Nc.With(xs, Nc.Runs(l, own, c, es), ys, sd, ck), u), h: Nx.Open.with(i, N.Turn{g, q, s0, r, e0, wd}, l, w0, Nc.With(xs, Nc.Runs(l, own, c, es), ys, sd, ck), u, S.Cells{m, shown, notes, ss})) ->
    Gc.And(L.Open.far(Some{Nc.Far.next(l, i)}, N.Turn{g, q, s0, r, e0, wd}, l, w0, Nc.With(xs, Nc.Runs(l, own, e, es), ys, sd, ck), w), Nx.Open.with(Nc.Far.next(l, i), N.Turn{g, q, s0, r, e0, wd}, l, w0, Nc.With(xs, Nc.Runs(l, own, e, es), ys, sd, ck), w, Js.Now(m, shown, notes, ss, l, s2))):
  +a = {Nc.With(xs, Nc.Runs(l, own, c, es), ys, sd, ck) : S.All}
  +b = {Nc.With(xs, Nc.Runs(l, own, e, es), ys, sd, ck) : S.All}
  +cs = {S.Cells{m, shown, notes, ss} : S.Cells}
  +ds = {Js.Now(m, shown, notes, ss, l, s2) : S.Cells}
  +o2 = {with(i, g, q, ps, s0, r, e0, wd, l, w0, m, shown, notes, ss, s, s2, u, w, xs, ys, sd, ck, own, c, e, es, bd, wh, lay, up, jp, hi, en, nw, sa, h) : Nx.Open.with(Nc.Far.next(l, i), N.Turn{g, q, s0, r, e0, wd}, l, w0, b, w, ds)}
  (far(Nc.Far.next(l, i), g, q, s0, r, e0, wd, l, w0, b, w, ds, Rs.rest(g, q, s0, r, e0, wd, l, w0, b, cs, Nil{}, u, w, wrote(g, ps, r, wd, l, w0, cs, u, w, bd, stays(g, q, ps, l, ck, m, shown, notes, ss, s, s2, u, w, jp)), ze, told(g, q, s0, r, e0, wd, l, w0, xs, ys, sd, ck, own, c, es, b, u, w, ze, rest(i, g, q, s0, r, e0, wd, l, w0, a, u, op))), o2), o2)
