# The whole state over a write of full or short
# =============================================
#
# A lane that has no room, or is not to show now, writes one link, full or short, and goes on at the start of its call. LEMMA opens: then the state is Opens of ./lanes_lane_call.bend again, for the same tasks and cells. u: the memory
# when the lane has saved without this write, w: with it.
#
#   Write   what differs between u and w

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_all.bend as Tl
import ./lanes_ground.bend as E
import ./lanes_next_call.bend as Nc
import ./lanes_rest_ahead.bend as Ahe
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_rest_real.bend as Rr
import ./lanes_rest_told.bend as Td
import ./lanes_lane_call.bend as Lc
import ./lanes_lane_named.bend as Ln
import ./lanes_next_opens.bend as Nx
import ./lanes_joins_opens.bend as Jo
import ./lanes_still_off.bend as So
import ./lanes_inside_open.bend as Io
import ./lanes_told_slice.bend as Is
import ./lanes_told_lens.bend as Le
import ./lanes_told_on.bend as On
import ./lanes_told_off.bend as Of
import ./lanes_told_sim.bend as Ms
import ./lanes_told_tasks.bend as Tt
import ./lanes_told_rest.bend as Rs
import ./lanes_told_start.bend as St

def Ts() -> Data:
  List<&2, S.Task>

def Said() -> Data:
  List<&2, S.Said>

def Check() -> Data:
  Maybe<&2, Ss.Call>

def Write(+g: N.Prog, +l: Nat, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Le.Wrote(g, l, cs, li, u, w), Tt.Moved(N.Prog.two(g), l, u, w))

def size(+g: N.Prog, +l: Nat, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, k: Le.Wrote(g, l, cs, li, u, w)) -> {W.Size(w, 1) == W.Size(u, 1) : Maybe<&2, U32>}:
  (_, (+kp, _)) = k
  Rr.size.keeps(Is.Zones(g, l, cs, li), u, w, 1, kp, {==})

# What the first lane says of itself
# ----------------------------------

def zero(l: Nat, +g: N.Prog, +cs: S.Cells, +li: Bool, +ep: U32, +said: List<&2, Nat>, +u: Mm.Buffers, +w: Mm.Buffers, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>, k: Write(g, l, cs, li, u, w), mo: Ms.Many(l, N.Prog.two(g), u), sa: Lc.Start.now(g, ep, said, cs, u, l, own, e, es), lo: N.Counted(u)) -> Rs.Zero(l, N.Prog.two(g), u, w):
  match l k mo sa:
    case 0n Tuple{+k, +mv} mo sa:
      ((St.status(g, ep, said, cs, u, own, e, es, sa), mo), (St.counted(N.Prog.two(g), u, w, mv, size(g, 0n, cs, li, u, w, k), lo), St.pages(N.Prog.two(g), u, w, mv)))
    case 1n+_ _ _ _:
      Unit{}

def up(l: Nat, +two: Nat, +u: Mm.Buffers, +w: Mm.Buffers, mv: Tt.Moved(two, l, u, w)) -> On.Up(l, u, w):
  match l mv:
    case 0n +mv:
      St.up(two, u, w, mv)
    case 1n+_ _:
      Unit{}

def counted(g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +u: Mm.Buffers, h: N.Loaded(N.Turn{g, q, s, r, e, wd}, u)) -> N.Counted(u):
  match g h:
    case N.Prog{_, _, _, _, _, _} Tuple{_, Tuple{_, Tuple{d, _}}}:
      d

def count(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +a: S.All, +u: Mm.Buffers, h: Rs.Rest(N.Turn{g, q, s, r, e, wd}, l, w0, a, u)) -> N.Counted(u):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, lo}}}:
      counted(g, q, s, r, e, wd, u, lo)

def old(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +a: S.All, +u: Mm.Buffers, h: Rs.Rest(N.Turn{g, q, s, r, e, wd}, l, w0, a, u)) -> Gc.Le(1n, Rt.Layout.old(N.Prog.layout(g))):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, lo}}}:
      Ahe.loaded(g, q, s, r, e, wd, u, lo)

def space(+g: N.Prog, +ep: U32, +said: List<&2, Nat>, +cs: S.Cells, +u: Mm.Buffers, +l: Nat, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>, h: Lc.Start.now(g, ep, said, cs, u, l, own, e, es)) -> Hp.Ex(S.Space, s => {S.Spaces.of(N.Cells.lanes(cs), l) == Some{s} : Maybe<&2, S.Space>}):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+s, Tuple{e1, _}}}}}}}:
      (s, e1)

# the epoch of the state off is the next one, and the first lane has still the old one in its slice
def none(+g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +w0: Nat, +i: Maybe<&2, N.Far>, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +a: S.All, +said: List<&2, Nat>, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>, k: Write(g, 0n, cs, li, u, w), sa: Lc.Start.now(g, e0, said, cs, u, 0n, own, e, es), h: Lc.Off.with(i, N.Turn{g, q, s0, r, e0, wd}, 0n, w0, a, u, cs)) -> Empty:
  match k sa h:
    case Tuple{Tuple{Tuple{_, ro}, _}, _} Tuple{_, Tuple{+v, Tuple{+vo, Tuple{+ek, _}}}} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{+ep, _}, _}}}}}}}:
      So.none(N.Prog.two(g), e0, u, v, Td.small(N.Prog.two(g), ro), ep, vo, ek)

# On
# --

def body.once(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, h: L.Body.far(Some{i}, N.Turn{g, q, s, r, e, wd}, l, a, cs, u, m, p, k, c)) -> S.All.once(a):
  match h:
    case Tuple{o, _}:
      Jo.once.of(Some{i}, g, q, s, r, e, wd, 1n+l, a, N.All.tasks(a), cs, u, p, k, c, o)

def on.of(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +xs: Ts(), +ys: Ts(), +sd: Said(), +ck: Check(), +ow: Maybe<&2, S.Own>, +cl: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +m: U32, +p: U32, +k0: U32, +c: U32, +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)),
  +k: Le.Wrote(g, l, cs, li, u, w), +mv: Tt.Moved(N.Prog.two(g), l, u, w), +mo: Ms.Many(l, N.Prog.two(g), u), +lo: Gc.Le(1n, Rt.Layout.old(N.Prog.layout(g))), +sa: Lc.Start.now(g, e, S.Said.ids(sd), cs, u, l, ow, cl, es), pa: Io.Parts(N.Turn{g, q, s, r, e, wd}, l, Tl.Tasks.at(xs, Nc.Runs(l, ow, cl, es), ys), S.Said.ids(sd), Some{i}, cs, u, m), +body: L.Body.far(Some{i}, N.Turn{g, q, s, r, e, wd}, l, Nc.With(xs, Nc.Runs(l, ow, cl, es), ys, sd, ck), cs, u, m, p, k0, c), rd: Al.Reads(N.Turn{g, q, s, r, e, wd}, l, w0, Nc.With(xs, Nc.Runs(l, ow, cl, es), ys, sd, ck), cs, u, m, p, k0, c)) ->
    Lc.On.with(Some{i}, N.Turn{g, q, s, r, e, wd}, l, w0, Nc.With(xs, Nc.Runs(l, ow, cl, es), ys, sd, ck), w, cs):
  match pa:
    case Tuple{+ta, Tuple{+mb, +lm}}:
      +a = {Nc.With(xs, Nc.Runs(l, ow, cl, es), ys, sd, ck) : S.All}
      +ts = {Tl.Tasks.at(xs, Nc.Runs(l, ow, cl, es), ys) : Ts()}
      +bu = {Io.busy(ts, xs, ys, l, ow, cl, es, {==}) : S.Yes(S.Nats.has(S.Tasks.lanes(ts), l))}
      +f1 = {St.steady(l, N.Prog.two(g), u, w, mv) : Is.Steady(l, N.Prog.two(g), u, w)}
      +f2 = {space(g, e, S.Said.ids(sd), cs, u, l, ow, cl, es, sa) : Hp.Ex(S.Space, s1 => {S.Spaces.of(N.Cells.lanes(cs), l) == Some{s1} : Maybe<&2, S.Space>})}
      +f3 = {Io.back(l, g, ts, cs, u, r, e, m, bu, mb, lm) : Re.Back.fine(l, g, Nil{}, Nil{}, cs, u)}
      +f = {(k, (f1, (bu, (f2, f3)))) : On.Facts(g, l, a, cs, li, u, w)}
      +o1 = {body.once(i, g, q, s, r, e, wd, l, a, cs, u, m, p, k0, c, body) : S.All.once(a)}
      +o2 = {Tt.own(Some{i}, g, q, s, r, e, wd, l, xs, ys, sd, ck, ow, cl, es, cs, u, w, mv, mo, o1, ta) : Al.Tasks.own(Some{i}, ts, l, N.Turn{g, q, s, r, e, wd}, S.Said.ids(sd), cs, w)}
      On.on(i, g, q, s, r, e, wd, l, a, cs, li, u, w, w0, m, p, k0, c, hw, h0, hr, lo, f, up(l, N.Prog.two(g), u, w, mv), o2, body, rd)

def on(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +xs: Ts(), +ys: Ts(), +sd: Said(), +ck: Check(), +ow: Maybe<&2, S.Own>, +cl: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)),
  +k: Le.Wrote(g, l, cs, li, u, w), +mv: Tt.Moved(N.Prog.two(g), l, u, w), +mo: Ms.Many(l, N.Prog.two(g), u), +lo: Gc.Le(1n, Rt.Layout.old(N.Prog.layout(g))), +sa: Lc.Start.now(g, e, S.Said.ids(sd), cs, u, l, ow, cl, es), h: Lc.On.with(Some{i}, N.Turn{g, q, s, r, e, wd}, l, w0, Nc.With(xs, Nc.Runs(l, ow, cl, es), ys, sd, ck), u, cs)) ->
    Lc.On.with(Some{i}, N.Turn{g, q, s, r, e, wd}, l, w0, Nc.With(xs, Nc.Runs(l, ow, cl, es), ys, sd, ck), w, cs):
  match h:
    case Tuple{+m, Tuple{+p, Tuple{+k0, Tuple{+c, Tuple{+body, rd}}}}}:
      on.of(i, g, q, s, r, e, wd, l, w0, xs, ys, sd, ck, ow, cl, es, cs, li, u, w, m, p, k0, c, hw, h0, hr, k, mv, mo, lo, sa, Io.parts(Some{i}, g, q, s, r, e, wd, l, Nc.With(xs, Nc.Runs(l, ow, cl, es), ys, sd, ck), cs, u, m, p, k0, c, body), body, rd)

# Off
# ---

def off.tasks(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +j: Nat, +w0: Nat, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, h: Lc.Off.with(Some{i}, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, a, u, cs)) -> N.Tasks.now.far(None{}, S.Tasks.rest(N.All.tasks(a)), N.Turn{g, q, s, r, e, wd}, 2n+j, S.Said.ids(N.All.said(a)), cs, u):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{ta, _}}, _}}}}:
      ta

def off.far(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +j: Nat, +w0: Nat, xs: Ts(), +ys: Ts(), +sd: Said(), +ck: Check(), +ow: Maybe<&2, S.Own>, +cl: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)),
  +k: Le.Wrote(g, 1n+j, cs, li, u, w), +mv: Tt.Moved(N.Prog.two(g), 1n+j, u, w), +on: S.All.once(Nc.With(xs, Nc.Runs(1n+j, ow, cl, es), ys, sd, ck)), +h: Lc.Off.with(Some{i}, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, Nc.With(xs, Nc.Runs(1n+j, ow, cl, es), ys, sd, ck), u, cs)) ->
    Lc.Off.with(Some{i}, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, Nc.With(xs, Nc.Runs(1n+j, ow, cl, es), ys, sd, ck), w, cs):
  match xs on h:
    case Nil{} on _:
      Jo.not.lead(ow, j, cl, es, ys, sd, ck, Lc.Off.with(Some{i}, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, Nc.With(Nil{}, Nc.Runs(1n+j, ow, cl, es), ys, sd, ck), w, cs), on)
    case Con{+t0, +rest} +on +h:
      +ts = {Tl.Tasks.at(rest, Nc.Runs(1n+j, ow, cl, es), ys) : Ts()}
      Of.off(Some{i}, g, q, s, r, e, wd, j, w0, t0, ts, sd, ck, cs, li, u, w, hw, h0, hr, (k, (St.steady(1n+j, N.Prog.two(g), u, w, mv), Io.busy(Con{t0, ts}, Con{t0, rest}, ys, 1n+j, ow, cl, es, {==}))),
        Tt.rest(g, q, s, r, e, wd, j, t0, rest, ys, sd, ck, ow, cl, es, cs, u, w, mv, on, off.tasks(i, g, q, s, r, e, wd, j, w0, S.All{Con{t0, ts}, sd, ck}, cs, u, h)), h)

def off(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, l: Nat, +w0: Nat, +xs: Ts(), +ys: Ts(), +sd: Said(), +ck: Check(), +ow: Maybe<&2, S.Own>, +cl: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)),
  +k: Le.Wrote(g, l, cs, li, u, w), +mv: Tt.Moved(N.Prog.two(g), l, u, w), +sa: Lc.Start.now(g, e, S.Said.ids(sd), cs, u, l, ow, cl, es), +h: Lc.Off.with(Some{i}, N.Turn{g, q, s, r, e, wd}, l, w0, Nc.With(xs, Nc.Runs(l, ow, cl, es), ys, sd, ck), u, cs)) ->
    Lc.Off.with(Some{i}, N.Turn{g, q, s, r, e, wd}, l, w0, Nc.With(xs, Nc.Runs(l, ow, cl, es), ys, sd, ck), w, cs):
  match l k mv sa h:
    case 0n +k +mv +sa +h:
      Empty.absurd(Lc.Off.with(Some{i}, N.Turn{g, q, s, r, e, wd}, 0n, w0, Nc.With(xs, Nc.Runs(0n, ow, cl, es), ys, sd, ck), w, cs), none(g, q, s, r, e, wd, w0, Some{i}, cs, li, u, w, Nc.With(xs, Nc.Runs(0n, ow, cl, es), ys, sd, ck), S.Said.ids(sd), ow, cl, es, (k, mv), sa, h))
    case 1n++j +k +mv _ +h:
      off.far(i, g, q, s, r, e, wd, j, w0, xs, ys, sd, ck, ow, cl, es, cs, li, u, w, hw, h0, hr, k, mv, Jo.once.off(Some{i}, g, q, s, r, e, wd, 1n+j, w0, Nc.With(xs, Nc.Runs(1n+j, ow, cl, es), ys, sd, ck), u, cs, h), h)

# The state
# ---------

def Either.of(+i: N.Far, +t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +u: Mm.Buffers, +cs: S.Cells) -> Data:
  Gc.Alt(Lc.On.with(Some{i}, t, l, w0, a, u, cs), Lc.Off.with(Some{i}, t, l, w0, a, u, cs))

def either(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +xs: Ts(), +ys: Ts(), +sd: Said(), +ck: Check(), +ow: Maybe<&2, S.Own>, +cl: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)),
  +k: Le.Wrote(g, l, cs, li, u, w), +mv: Tt.Moved(N.Prog.two(g), l, u, w), +mo: Ms.Many(l, N.Prog.two(g), u), +lo: Gc.Le(1n, Rt.Layout.old(N.Prog.layout(g))), +sa: Lc.Start.now(g, e, S.Said.ids(sd), cs, u, l, ow, cl, es), h: Either.of(i, N.Turn{g, q, s, r, e, wd}, l, w0, Nc.With(xs, Nc.Runs(l, ow, cl, es), ys, sd, ck), u, cs)) -> Either.of(i, N.Turn{g, q, s, r, e, wd}, l, w0, Nc.With(xs, Nc.Runs(l, ow, cl, es), ys, sd, ck), w, cs):
  match h:
    case Inl{x}:
      Inl{on(i, g, q, s, r, e, wd, l, w0, xs, ys, sd, ck, ow, cl, es, cs, li, u, w, hw, h0, hr, k, mv, mo, lo, sa, x)}
    case Inr{x}:
      Inr{off(i, g, q, s, r, e, wd, l, w0, xs, ys, sd, ck, ow, cl, es, cs, li, u, w, hw, h0, hr, k, mv, sa, x)}

def place(g: N.Prog, +e: Ss.Call, +y: Me.St, +z: Me.St, +kf: {Me.At(U32, C.St.vs(z), G.KF(), 0) == Me.At(U32, C.St.vs(y), G.KF(), 0) : Maybe<&2, U32>}, h: Lc.Place(g, e, y)) -> Lc.Place(g, e, z):
  match h:
    case Tuple{+at, Tuple{a, b}}:
      (at, (Equal.trans(Maybe<&2, U32>, Me.At(U32, C.St.vs(z), G.KF(), 0), Me.At(U32, C.St.vs(y), G.KF(), 0), Some{at}, kf, a), b))

def close(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +b: S.All, +w: Mm.Buffers, +cs: S.Cells, re: Rs.Rest(N.Turn{g, q, s, r, e, wd}, l, w0, b, w), h: Either.of(i, N.Turn{g, q, s, r, e, wd}, l, w0, b, w, cs)) -> L.Open.far(Some{i}, N.Turn{g, q, s, r, e, wd}, l, w0, b, w):
  Jo.far(i, g, q, s, r, e, wd, l, w0, b, w, cs, re, h)

def join(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +xs: Ts(), +ys: Ts(), +sd: Said(), +ck: Check(), +ow: Maybe<&2, S.Own>, +cl: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +y: Me.St, +z: Me.St, +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +kf: {Me.At(U32, C.St.vs(z), G.KF(), 0) == Me.At(U32, C.St.vs(y), G.KF(), 0) : Maybe<&2, U32>},
  +wr: Write(g, l, cs, li, u, w), +mo: Ms.Many(l, N.Prog.two(g), u), +re: Rs.Rest(N.Turn{g, q, s, r, e, wd}, l, w0, Nc.With(xs, Nc.Runs(l, ow, cl, es), ys, sd, ck), u), h: Either.of(i, N.Turn{g, q, s, r, e, wd}, l, w0, Nc.With(xs, Nc.Runs(l, ow, cl, es), ys, sd, ck), u, cs), pl: Gc.And(Lc.Place(g, cl, y), Gc.And(Lc.Live(cl), Lc.Begun(l, Some{i}))), +sa: Lc.Start.now(g, e, S.Said.ids(sd), cs, u, l, ow, cl, es)) ->
    Lc.Opens(Some{i}, N.Turn{g, q, s, r, e, wd}, l, w0, Nc.With(xs, Nc.Runs(l, ow, cl, es), ys, sd, ck), w, z):
  (+k, +mv) = wr
  (+p0, +lb) = pl
  +a = {Nc.With(xs, Nc.Runs(l, ow, cl, es), ys, sd, ck) : S.All}
  +kd = {either(i, g, q, s, r, e, wd, l, w0, xs, ys, sd, ck, ow, cl, es, cs, li, u, w, hw, h0, hr, k, mv, mo, old(g, q, s, r, e, wd, l, w0, a, u, re), sa, h) : Either.of(i, N.Turn{g, q, s, r, e, wd}, l, w0, a, w, cs)}
  +rr = {Rs.rest(g, q, s, r, e, wd, l, w0, a, cs, li, u, w, k, zero(l, g, cs, li, e, S.Said.ids(sd), u, w, ow, cl, es, wr, mo, sa, count(g, q, s, r, e, wd, l, w0, a, u, re)), re) : Rs.Rest(N.Turn{g, q, s, r, e, wd}, l, w0, a, w)}
  (close(i, g, q, s, r, e, wd, l, w0, a, w, cs, rr, kd), (cs, (kd, (xs, (ys, (ow, (cl, (es, ({==}, (place(g, cl, y, z, kf, p0), (lb, St.now(g, e, S.Said.ids(sd), cs, u, w, l, ow, cl, es, mv, sa))))))))))))

def join.at(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +xs: Ts(), +ys: Ts(), +sd: Said(), +ck: Check(), +ow: Maybe<&2, S.Own>, +cl: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +y: Me.St, +z: Me.St, +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +kf: {Me.At(U32, C.St.vs(z), G.KF(), 0) == Me.At(U32, C.St.vs(y), G.KF(), 0) : Maybe<&2, U32>},
  +wr: Write(g, l, cs, li, u, w), +mo: Ms.Many(l, N.Prog.two(g), u), +re: Rs.Rest(N.Turn{g, q, s, r, e, wd}, l, w0, Nc.With(xs, Nc.Runs(l, ow, cl, es), ys, sd, ck), u), h: Either.of(i, N.Turn{g, q, s, r, e, wd}, l, w0, Nc.With(xs, Nc.Runs(l, ow, cl, es), ys, sd, ck), u, cs), pl: Gc.And(Lc.Place(g, cl, y), Gc.And(Lc.Live(cl), Lc.Begun(l, Some{i}))), +sa: Lc.Start.now(g, e, S.Said.ids(sd), cs, u, l, ow, cl, es)) ->
    Ln.Opens.at(i, N.Turn{g, q, s, r, e, wd}, l, w0, cs, Nc.With(xs, Nc.Runs(l, ow, cl, es), ys, sd, ck), w, z):
  (+k, +mv) = wr
  (+p0, +lb) = pl
  +a = {Nc.With(xs, Nc.Runs(l, ow, cl, es), ys, sd, ck) : S.All}
  +kd = {either(i, g, q, s, r, e, wd, l, w0, xs, ys, sd, ck, ow, cl, es, cs, li, u, w, hw, h0, hr, k, mv, mo, old(g, q, s, r, e, wd, l, w0, a, u, re), sa, h) : Either.of(i, N.Turn{g, q, s, r, e, wd}, l, w0, a, w, cs)}
  +rr = {Rs.rest(g, q, s, r, e, wd, l, w0, a, cs, li, u, w, k, zero(l, g, cs, li, e, S.Said.ids(sd), u, w, ow, cl, es, wr, mo, sa, count(g, q, s, r, e, wd, l, w0, a, u, re)), re) : Rs.Rest(N.Turn{g, q, s, r, e, wd}, l, w0, a, w)}
  (close(i, g, q, s, r, e, wd, l, w0, a, w, cs, rr, kd), (kd, (xs, (ys, (ow, (cl, (es, ({==}, (place(g, cl, y, z, kf, p0), (lb, St.now(g, e, S.Said.ids(sd), cs, u, w, l, ow, cl, es, mv, sa)))))))))))

# what the lane wrote, for each cells that the state can have
def Writes(+g: N.Prog, +l: Nat, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers) -> Type:
  @+cs: S.Cells -> Write(g, l, cs, li, u, w)

def Out(+i: N.Far, +t: N.Turn, +l: Nat, +w0: Nat, +sd: Said(), +ck: Check(), +w: Mm.Buffers, +z: Me.St, +ts: Ts()) -> Data:
  Lc.Opens(Some{i}, t, l, w0, S.All{ts, sd, ck}, w, z)

def rest.at(+ts: Ts(), +at: Ts(), +eq: {ts == at : Ts()}, +i: N.Far, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +sd: Said(), +ck: Check(), +u: Mm.Buffers, h: L.Open.far(Some{i}, N.Turn{g, q, s, r, e, wd}, l, w0, S.All{ts, sd, ck}, u)) -> Rs.Rest(N.Turn{g, q, s, r, e, wd}, l, w0, S.All{at, sd, ck}, u):
  %eq : Rs.Rest(N.Turn{g, q, s, r, e, wd}, l, w0, S.All{_, sd, ck}, u)
  Jo.rest(i, g, q, s, r, e, wd, l, w0, S.All{ts, sd, ck}, u, h)

def Out.at(+i: N.Far, +t: N.Turn, +l: Nat, +w0: Nat, +cs: S.Cells, +sd: Said(), +ck: Check(), +w: Mm.Buffers, +z: Me.St, +ts: Ts()) -> Data:
  Ln.Opens.at(i, t, l, w0, cs, S.All{ts, sd, ck}, w, z)

# LEMMA
def opens(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, b: S.All, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +y: Me.St, +z: Me.St, +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +kf: {Me.At(U32, C.St.vs(z), G.KF(), 0) == Me.At(U32, C.St.vs(y), G.KF(), 0) : Maybe<&2, U32>}, wr: Writes(g, l, li, u, w), +mo: Ms.Many(l, N.Prog.two(g), u), h: Lc.Opens(Some{i}, N.Turn{g, q, s, r, e, wd}, l, w0, b, u, y)) ->
    Lc.Opens(Some{i}, N.Turn{g, q, s, r, e, wd}, l, w0, b, w, z):
  match b h:
    case S.All{+ts, +sd, +ck} Tuple{+op, Tuple{+cs, Tuple{+kd, Tuple{+xs, Tuple{+ys, Tuple{+ow, Tuple{+cl, Tuple{+es, Tuple{+eq, Tuple{pl, Tuple{lb, sa}}}}}}}}}}}:
      +t = {N.Turn{g, q, s, r, e, wd} : N.Turn}
      +at = {Tl.Tasks.at(xs, Nc.Runs(l, ow, cl, es), ys) : Ts()}
      %Equal.sym(Ts(), ts, at, eq) : Out(i, t, l, w0, sd, ck, w, z, _)
      join(i, g, q, s, r, e, wd, l, w0, xs, ys, sd, ck, ow, cl, es, cs, li, u, w, y, z, hw, h0, hr, kf, wr(cs), mo, rest.at(ts, at, eq, i, g, q, s, r, e, wd, l, w0, sd, ck, u, op), (%eq : Either.of(i, t, l, w0, S.All{_, sd, ck}, u, cs); kd), (pl, lb), sa)

# LEMMA: the same with the cells named
def opens.at(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, b: S.All, +cs: S.Cells, +li: Bool, +u: Mm.Buffers, +w: Mm.Buffers, +y: Me.St, +z: Me.St, +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +kf: {Me.At(U32, C.St.vs(z), G.KF(), 0) == Me.At(U32, C.St.vs(y), G.KF(), 0) : Maybe<&2, U32>}, wr: Writes(g, l, li, u, w), +mo: Ms.Many(l, N.Prog.two(g), u), h: Ln.Opens.at(i, N.Turn{g, q, s, r, e, wd}, l, w0, cs, b, u, y)) ->
    Ln.Opens.at(i, N.Turn{g, q, s, r, e, wd}, l, w0, cs, b, w, z):
  match b h:
    case S.All{+ts, +sd, +ck} Tuple{+op, Tuple{+kd, Tuple{+xs, Tuple{+ys, Tuple{+ow, Tuple{+cl, Tuple{+es, Tuple{+eq, Tuple{pl, Tuple{lb, sa}}}}}}}}}}:
      +t = {N.Turn{g, q, s, r, e, wd} : N.Turn}
      +at = {Tl.Tasks.at(xs, Nc.Runs(l, ow, cl, es), ys) : Ts()}
      %Equal.sym(Ts(), ts, at, eq) : Out.at(i, t, l, w0, cs, sd, ck, w, z, _)
      join.at(i, g, q, s, r, e, wd, l, w0, xs, ys, sd, ck, ow, cl, es, cs, li, u, w, y, z, hw, h0, hr, kf, wr(cs), mo, rest.at(ts, at, eq, i, g, q, s, r, e, wd, l, w0, sd, ck, u, op), (%eq : Either.of(i, t, l, w0, S.All{_, sd, ck}, u, cs); kd), (pl, lb), sa)
