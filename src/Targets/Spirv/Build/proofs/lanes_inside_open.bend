# The whole state behind a pass that stays in its call
# =====================================================
#
# The state before the pass is in one of three kinds: on, off, or a stop. In each of them the lane has a task that runs (./lanes_inside_find.bend). What the pass did is Move: the words that it wrote, the entries of the first lane, the
# parked program, the page count, and the lane's own task with one turn more. LEMMAS on, off and stop: the state behind it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_all.bend as Tl
import ./lanes_next_call.bend as Nc
import ./lanes_rest.bend as Re
import ./lanes_rest_ahead.bend as Ahe
import ./lanes_rest_all.bend as Al
import ./lanes_room_rest.bend as Rm
import ./lanes_fewer_state.bend as Fs
import ./lanes_lane_call.bend as Lc
import ./lanes_joins_lens.bend as Jl
import ./lanes_end_one.bend as Eo
import ./lanes_inside_law.bend as I
import ./lanes_inside_slice.bend as Is
import ./lanes_inside_lens.bend as Le
import ./lanes_inside_on.bend as On
import ./lanes_inside_off.bend as Of
import ./lanes_inside_own.bend as Ow
import ./lanes_inside_rest.bend as Rs
import ./lanes_inside_stop.bend as St

def Ts() -> Data:
  List<&2, S.Task>

def Said() -> Data:
  List<&2, S.Said>

def Check() -> Data:
  Maybe<&2, Ss.Call>

# the first lane counts its pages, and the word of them is the same
def Count(l: Nat, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  match l:
    case 0n:
      Gc.And(N.Counted(w), {Me.Read(w, 0, 34) == Me.Read(u, 0, 34) : Maybe<&2, U32>})
    case 1n+_:
      Unit

def Move(+ix: Maybe<&2, N.Far>, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +g: N.Prog, +e: U32, +said: List<&2, Nat>, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Le.Wrote(g, l, cs, u, w), Gc.And(Is.Steady(l, N.Prog.two(g), u, w), Gc.And(Ow.Aside(l, own, cs, u, w), Gc.And(Count(l, u, w), N.Task.goes.far(ix, g, e, said, cs, w, Nc.Runs(l, own, c, es))))))

# the word 0 of the first lane before the pass
def Quiet(l: Nat, +u: Mm.Buffers) -> Data:
  match l:
    case 0n:
      S.Control.is(u, 0, 0)
    case 1n+_:
      Unit

# The rest of the state
# ---------------------

def zero(l: Nat, +u: Mm.Buffers, +w: Mm.Buffers, a: Quiet(l, u), b: Count(l, u, w)) -> Rs.Zero(l, u, w):
  match l:
    case 0n:
      (a, b)
    case 1n+_:
      Unit{}

def wrote(+g: N.Prog, +l: Nat, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, k: Le.Wrote(g, l, cs, u, w)) -> Rs.Wrote(g, l, cs, Nil{}, u, w):
  (a, (b, _)) = k
  (a, b)

# The task
# --------

def space(+ix: Maybe<&2, N.Far>, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +g: N.Prog, +e: U32, +said: List<&2, Nat>, +cs: S.Cells, +w: Mm.Buffers, h: N.Task.goes.far(ix, g, e, said, cs, w, Nc.Runs(l, own, c, es))) -> Hp.Ex(S.Space, s => {S.Spaces.of(N.Cells.lanes(cs), l) == Some{s} : Maybe<&2, S.Space>}):
  (_, (_, (_, (_, (_, (+s, (e1, _))))))) = h
  (s, e1)

def busy(+ts: Ts(), +xs: Ts(), +ys: Ts(), +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +eq: {ts == Tl.Tasks.at(xs, Nc.Runs(l, own, c, es), ys) : Ts()}) -> S.Yes(S.Nats.has(S.Tasks.lanes(ts), l)):
  %Equal.sym(Ts(), ts, Tl.Tasks.at(xs, Nc.Runs(l, own, c, es), ys), eq) : S.Yes(S.Nats.has(S.Tasks.lanes(_), l))
  Jl.has(xs, l, own, c, es, ys)

# a lane from 1 on works only in the mode with many
def back(l: Nat, +g: N.Prog, +ts: Ts(), +cs: S.Cells, +u: Mm.Buffers, +r: U32, +e: U32, +m: U32, +bu: S.Yes(S.Nats.has(S.Tasks.lanes(ts), l)), h: N.Mode.now(u, N.Prog.two(g), r, e, ts, l, m), +lm: S.Link.is(u, N.Prog.two(g), G.At.mode(), m)) -> Re.Back.fine(l, g, Nil{}, Nil{}, cs, u):
  match l bu h:
    case 0n _ _:
      Inl{{==}}
    case 1n++i +bu Inl{+a}:
      Inr{Inr{(%a : S.Link.is(u, N.Prog.two(g), G.At.mode(), _); lm)}}
    case 1n++i +bu Inr{Tuple{Tuple{+o, +z}, _}}:
      K.ff(Re.Back.fine(1n+i, g, Nil{}, Nil{}, cs, u), Equal.trans(Bool, False{}, S.Nats.has(S.Tasks.lanes(ts), 1n+i), True{}, Equal.sym(Bool, S.Nats.has(S.Tasks.lanes(ts), 1n+i), False{}, Eo.alone(ts, i, o, z)), bu))

def Tells(+i: Maybe<&2, N.Far>, +j: Maybe<&2, N.Far>, +t: N.Turn, +g: N.Prog, +q: Ss.Fix, +e: U32, +l: Nat, +sd: Said(), +ck: Check(), +ow: Maybe<&2, S.Own>, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +m: U32, +ts: Ts()) -> Type:
  Rm.Has(g, q, S.All{ts, sd, ck}, cs, u, m) -> N.Tasks.now.far(i, ts, t, 1n+l, S.Said.ids(sd), cs, u) -> Al.Tasks.own(j, ts, l, t, S.Said.ids(sd), cs, w)

def tells(+i: Maybe<&2, N.Far>, +j: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +ts: Ts(), +xs: Ts(), +ys: Ts(), +sd: Said(), +ck: Check(), +ow: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +m: U32, +eq: {ts == Tl.Tasks.at(xs, Nc.Runs(l, ow, c, es), ys) : Ts()},
  +mv: Move(j, l, ow, c, es, g, e, S.Said.ids(sd), cs, u, w)) -> Tells(i, j, N.Turn{g, q, s, r, e, wd}, g, q, e, l, sd, ck, ow, cs, u, w, m, ts):
  (wr, (_, (as, (_, go)))) = mv
  %Equal.sym(Ts(), ts, Tl.Tasks.at(xs, Nc.Runs(l, ow, c, es), ys), eq) : Tells(i, j, N.Turn{g, q, s, r, e, wd}, g, q, e, l, sd, ck, ow, cs, u, w, m, _)
  ha => ta => Ow.own(i, j, g, q, s, r, e, wd, l, xs, ys, sd, ck, ow, c, es, cs, u, w, m, wr, ha, as, ta, go)

# On
# --

# what is asked of the state on
def Parts(t: N.Turn, +l: Nat, +ts: Ts(), +said: List<&2, Nat>, +i: Maybe<&2, N.Far>, +cs: S.Cells, +u: Mm.Buffers, +m: U32) -> Data:
  match t:
    case N.Turn{+g, +q, +s, +r, +e, +w}:
      Gc.And(N.Tasks.now.far(i, ts, N.Turn{g, q, s, r, e, w}, 1n+l, said, cs, u), Gc.And(N.Mode.now(u, N.Prog.two(g), r, e, ts, l, m), S.Link.is(u, N.Prog.two(g), G.At.mode(), m)))

def parts(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, h: L.Body.far(i, N.Turn{g, q, s, r, e, wd}, l, a, cs, u, m, p, k, c)) -> Parts(N.Turn{g, q, s, r, e, wd}, l, N.All.tasks(a), S.Said.ids(N.All.said(a)), i, cs, u, m):
  match h:
    case Tuple{Tuple{_, Tuple{ta, _}}, Tuple{_, Tuple{Tuple{mo, _}, Tuple{_, Tuple{_, Tuple{lm, _}}}}}}:
      (ta, (mo, lm))

def facts(+ix: Maybe<&2, N.Far>, +i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +ts: Ts(), +xs: Ts(), +ys: Ts(), +sd: Said(), +ck: Check(), +ow: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +m: U32, +eq: {ts == Tl.Tasks.at(xs, Nc.Runs(l, ow, c, es), ys) : Ts()},
  mv: Move(ix, l, ow, c, es, g, e, S.Said.ids(sd), cs, u, w), h: Parts(N.Turn{g, q, s, r, e, wd}, l, ts, S.Said.ids(sd), i, cs, u, m)) -> On.Facts(g, l, S.All{ts, sd, ck}, cs, u, w):
  match mv h:
    case Tuple{wr, Tuple{st, Tuple{_, Tuple{_, go}}}} Tuple{_, Tuple{mo, +lm}}:
      +bu = {busy(ts, xs, ys, l, ow, c, es, eq) : S.Yes(S.Nats.has(S.Tasks.lanes(ts), l))}
      (wr, (st, (bu, (space(ix, l, ow, c, es, g, e, S.Said.ids(sd), cs, w, go), back(l, g, ts, cs, u, r, e, m, bu, mo, lm)))))

def tasks(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +ts: Ts(), +said: List<&2, Nat>, +cs: S.Cells, +u: Mm.Buffers, +m: U32, h: Parts(N.Turn{g, q, s, r, e, wd}, l, ts, said, i, cs, u, m)) -> N.Tasks.now.far(i, ts, N.Turn{g, q, s, r, e, wd}, 1n+l, said, cs, u):
  (a, _) = h
  a

# the clauses that are the same in each kind
def close(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +a: S.All, +w: Mm.Buffers, re: Rs.Rest(N.Turn{g, q, s, r, e, wd}, l, w0, a, w),
  h: Gc.Alt(L.Open.on.far(Some{i}, N.Turn{g, q, s, r, e, wd}, l, w0, a, w), Gc.Alt(L.Open.off.far(Some{i}, N.Turn{g, q, s, r, e, wd}, l, w0, a, w), L.Open.stop.far(Some{i}, N.Turn{g, q, s, r, e, wd}, l, w0, a, w)))) -> L.Open.far(Some{i}, N.Turn{g, q, s, r, e, wd}, l, w0, a, w):
  (qu, (ep, (le, lo))) = re
  ((h, qu), (ep, (le, lo)))

def rest(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +a: S.All, +said: List<&2, Nat>, +ow: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, mv: Move(ix, l, ow, c, es, g, e, said, cs, u, w), z: Quiet(l, u), re: Rs.Rest(N.Turn{g, q, s, r, e, wd}, l, w0, a, u)) -> Rs.Rest(N.Turn{g, q, s, r, e, wd}, l, w0, a, w):
  (wr, (_, (_, (co, _)))) = mv
  Rs.rest(g, q, s, r, e, wd, l, w0, a, cs, Nil{}, u, w, wrote(g, l, cs, u, w, wr), zero(l, u, w, z, co), re)

def above(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +a: S.All, +u: Mm.Buffers, h: Rs.Rest(N.Turn{g, q, s, r, e, wd}, l, w0, a, u)) -> Gc.Le(1n, Rt.Layout.old(N.Prog.layout(g))):
  (_, (_, (_, lo))) = h
  Ahe.loaded(g, q, s, r, e, wd, u, lo)

# LEMMA on
def on(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +ts: Ts(), +xs: Ts(), +ys: Ts(), +sd: Said(), +ck: Check(), +ow: Maybe<&2, S.Own>, +cl: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)),
  +eq: {ts == Tl.Tasks.at(xs, Nc.Runs(l, ow, cl, es), ys) : Ts()}, +mv: Move(Some{I.Next(l, i)}, l, ow, cl, es, g, e, S.Said.ids(sd), cs, u, w), up: On.Up(l, u, w), z: Quiet(l, u), +re: Rs.Rest(N.Turn{g, q, s, r, e, wd}, l, w0, S.All{ts, sd, ck}, u), +body: L.Body.far(Some{i}, N.Turn{g, q, s, r, e, wd}, l, S.All{ts, sd, ck}, cs, u, m, p, k, c), rd: Al.Reads(N.Turn{g, q, s, r, e, wd}, l, w0, S.All{ts, sd, ck}, cs, u, m, p, k, c)) ->
    Gc.And(L.Open.far(Some{I.Next(l, i)}, N.Turn{g, q, s, r, e, wd}, l, w0, S.All{ts, sd, ck}, w), Lc.On.with(Some{I.Next(l, i)}, N.Turn{g, q, s, r, e, wd}, l, w0, S.All{ts, sd, ck}, w, cs)):
  +a = {S.All{ts, sd, ck} : S.All}
  +j = {Some{I.Next(l, i)} : Maybe<&2, N.Far>}
  +pa = {parts(Some{i}, g, q, s, r, e, wd, l, a, cs, u, m, p, k, c, body) : Parts(N.Turn{g, q, s, r, e, wd}, l, ts, S.Said.ids(sd), Some{i}, cs, u, m)}
  +o = {On.on(i, g, q, s, r, e, wd, l, a, cs, u, w, w0, m, p, k, c, hw, h0, hr, facts(j, Some{i}, g, q, s, r, e, wd, l, ts, xs, ys, sd, ck, ow, cl, es, cs, u, w, m, eq, mv, pa), up, above(g, q, s, r, e, wd, l, w0, a, u, re),
    tells(Some{i}, j, g, q, s, r, e, wd, l, ts, xs, ys, sd, ck, ow, cl, es, cs, u, w, m, eq, mv)(Rm.has(Some{i}, g, q, s, r, e, wd, l, a, cs, u, m, p, k, c, body))(tasks(Some{i}, g, q, s, r, e, wd, l, ts, S.Said.ids(sd), cs, u, m, pa)), body, rd) : Lc.On.with(j, N.Turn{g, q, s, r, e, wd}, l, w0, a, w, cs)}
  (close(I.Next(l, i), g, q, s, r, e, wd, l, w0, a, w, rest(j, g, q, s, r, e, wd, l, w0, a, S.Said.ids(sd), ow, cl, es, cs, u, w, mv, z, re), Inl{(cs, o)}), o)

# Off
# ---

def asks(+g: N.Prog, +j: Nat, +e: U32, +said: List<&2, Nat>, +t0: S.Task, +ts: Ts(), +xs: Ts(), +ys: Ts(), +ow: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +eq: {ts == Tl.Tasks.at(xs, Nc.Runs(1n+j, ow, c, es), ys) : Ts()}, mv: Move(None{}, 1n+j, ow, c, es, g, e, said, cs, u, w)) -> Of.Asks(g, j, Con{t0, ts}, cs, u, w):
  (wr, (st, _)) = mv
  (wr, (st, busy(Con{t0, ts}, Con{t0, xs}, ys, 1n+j, ow, c, es, Equal.cong(Ts(), Ts(), +z => Con{t0, z}, ts, Tl.Tasks.at(xs, Nc.Runs(1n+j, ow, c, es), ys), eq))))

def Helps(+t: N.Turn, +j: Nat, +t0: S.Task, +sd: Said(), +ck: Check(), +cs: S.Cells, +w: Mm.Buffers, +ts: Ts()) -> Type:
  S.All.once(S.All{Con{t0, ts}, sd, ck}) -> Fs.Tasks.own(ts, None{}, 1n+j, t, S.Said.ids(sd), cs, w)

def helps(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +j: Nat, +t0: S.Task, +ts: Ts(), +xs: Ts(), +ys: Ts(), +sd: Said(), +ck: Check(), +ow: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +eq: {ts == Tl.Tasks.at(xs, Nc.Runs(1n+j, ow, c, es), ys) : Ts()}, +mv: Move(None{}, 1n+j, ow, c, es, g, e, S.Said.ids(sd), cs, u, w)) -> Helps(N.Turn{g, q, s, r, e, wd}, j, t0, sd, ck, cs, w, ts):
  (_, (_, (_, (_, go)))) = mv
  %Equal.sym(Ts(), ts, Tl.Tasks.at(xs, Nc.Runs(1n+j, ow, c, es), ys), eq) : Helps(N.Turn{g, q, s, r, e, wd}, j, t0, sd, ck, cs, w, _)
  on => Ow.rest(g, q, s, r, e, wd, j, t0, xs, ys, sd, ck, ow, c, es, cs, w, on, go)

# LEMMA off
def off(rule: Of.Still.law(), +i: N.Far, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +j: Nat, +w0: Nat, +t0: S.Task, +ts: Ts(), +xs: Ts(), +ys: Ts(), +sd: Said(), +ck: Check(), +ow: Maybe<&2, S.Own>, +cl: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +on: S.All.once(S.All{Con{t0, ts}, sd, ck}),
  +eq: {ts == Tl.Tasks.at(xs, Nc.Runs(1n+j, ow, cl, es), ys) : Ts()}, +mv: Move(None{}, 1n+j, ow, cl, es, g, e, S.Said.ids(sd), cs, u, w), re: Rs.Rest(N.Turn{g, q, s, r, e, wd}, 1n+j, w0, S.All{Con{t0, ts}, sd, ck}, u), +h: Lc.Off.with(Some{i}, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, S.All{Con{t0, ts}, sd, ck}, u, cs)) ->
    Gc.And(L.Open.far(Some{i}, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, S.All{Con{t0, ts}, sd, ck}, w), Lc.Off.with(Some{i}, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, S.All{Con{t0, ts}, sd, ck}, w, cs)):
  +a = {S.All{Con{t0, ts}, sd, ck} : S.All}
  +o = {Of.off(rule, Some{i}, g, q, s, r, e, wd, j, w0, t0, ts, sd, ck, cs, u, w, hw, h0, hr, asks(g, j, e, S.Said.ids(sd), t0, ts, xs, ys, ow, cl, es, cs, u, w, eq, mv), helps(g, q, s, r, e, wd, j, t0, ts, xs, ys, sd, ck, ow, cl, es, cs, u, w, eq, mv)(on), h) : Lc.Off.with(Some{i}, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, a, w, cs)}
  (close(i, g, q, s, r, e, wd, 1n+j, w0, a, w, rest(None{}, g, q, s, r, e, wd, 1n+j, w0, a, S.Said.ids(sd), ow, cl, es, cs, u, w, mv, Unit{}, re), Inr{Inl{(cs, o)}}), o)

# Stop
# ----

# what the pass did in a stop
def Halt(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +a: S.All, +ps: Re.Spots(), +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(St.Wrote(g, ps, u, w), Gc.And(Count(0n, u, w), St.Machine(i, g, q, a, w)))

def halt.wrote(+g: N.Prog, +ps: Re.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, h: St.Wrote(g, ps, u, w)) -> Rs.Wrote(g, 0n, St.None.cells(), ps, u, w):
  (ro, k) = h
  (({==}, ro), k)

# LEMMA stop
def stop(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +w0: Nat, +a: S.All, +ps: Re.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, +h0: Gc.Le(w0, 64n), +ot: S.Yes(U32.is_lt(N.Other(r), 2)), mv: Halt(I.Next(0n, i), g, q, a, ps, u, w), z: S.Control.is(u, 0, 0), re: Rs.Rest(N.Turn{g, q, s, r, e, wd}, 0n, w0, a, u), h: L.Open.stop.far(Some{i}, N.Turn{g, q, s, r, e, wd}, 0n, w0, a, u)) ->
    Gc.And(L.Open.far(Some{I.Next(0n, i)}, N.Turn{g, q, s, r, e, wd}, 0n, w0, a, w), L.Open.stop.far(Some{I.Next(0n, i)}, N.Turn{g, q, s, r, e, wd}, 0n, w0, a, w)):
  (+wr, (co, mc)) = mv
  +o = {St.stop(i, g, q, s, r, e, wd, w0, a, ps, u, w, h0, ot, wr, mc, h) : L.Open.stop.far(Some{I.Next(0n, i)}, N.Turn{g, q, s, r, e, wd}, 0n, w0, a, w)}
  (close(I.Next(0n, i), g, q, s, r, e, wd, 0n, w0, a, w, Rs.rest(g, q, s, r, e, wd, 0n, w0, a, St.None.cells(), ps, u, w, halt.wrote(g, ps, u, w, wr), (z, co), re), Inr{Inr{o}}), o)
