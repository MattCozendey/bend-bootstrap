# The state behind a jump after which the lane has less
# =====================================================
#
#   less     LEMMA: as `on` of ./lanes_joins_lens.bend, but an entry goes away or the own work has ended (Less of ./lanes_fewer_state.bend). There are many lanes then

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as Lo
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_all.bend as Tl
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_fewer.bend as Fw
import ./lanes_fewer_state.bend as Fs
import ./lanes_next_call.bend as Nc
import ./lanes_lane_call.bend as Lc
import ./lanes_joins_step.bend as Js
import ./lanes_joins_far.bend as Jf
import ./lanes_joins_on.bend as Jo
import ./lanes_joins_own.bend as Jw
import ./lanes_joins_lane.bend as Jl
import ./lanes_joins_lens.bend as Jn
import ./lanes_room_gives.bend as Rg

def Tasks() -> Data:
  List<&2, S.Task>

def slot.of(l: Nat, +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +b: S.All, +cs: S.Cells, +w: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, h: Al.Slot.own(l, N.Turn{g, q, s0, r, e0, wd}, g, e0, b, cs, w, r, m, p, k, c)) -> Fs.Slot.own(l, N.Turn{g, q, s0, r, e0, wd}, b, cs, w, p, k, c):
  match l h:
    case 0n Tuple{Tuple{a, x}, Tuple{_, f}}:
      (a, (x, f))
    case 1n+_ h:
      h

def few(+ts: Tasks(), +us: Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +l: Nat, +m: U32, h: Fs.Less(ts, us, ss, ck, l, m)) -> Gc.And(Fw.Few(ts, us), S.All.once(S.All{us, ss, ck})):
  match h:
    case Tuple{Tuple{_, f}, Tuple{_, Tuple{_, Tuple{_, o}}}}:
      (f, o)

def new.none(l: Nat, +w: Mm.Buffers, +two: Nat) -> Jn.New.first(l, w, two, G.Mode.many()):
  match l:
    case 0n:
      Inl{{==}}
    case 1n+_:
      Unit{}

def less.of(+i: N.Far, +g: N.Prog, +ps: H.Spots(), +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +l: Nat, +w0: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +s2: S.Space, +u: Mm.Buffers, +w: Mm.Buffers, +ts: Tasks(), +xs: Tasks(), +ys: Tasks(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>, +p: U32, +k: U32, +c: U32,
  +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), sl: Jn.Slice(g, ps, l, S.Cells{m, shown, notes, ss}, ss, s, s2, u, w), le: Fs.Less(ts, Tl.Tasks.at(xs, Nc.Runs(l, own, e, es), ys), sd, ck, l, G.Mode.many()), fo: Gc.And(Fw.Few(ts, Tl.Tasks.at(xs, Nc.Runs(l, own, e, es), ys)), S.All.once(Nc.With(xs, Nc.Runs(l, own, e, es), ys, sd, ck))),
  +ow: N.Task.goes.far(Some{Nc.Far.next(l, i)}, g, e0, S.Said.ids(sd), Js.Now(m, shown, notes, ss, l, s2), w, Nc.Runs(l, own, e, es)), pk: Jw.Parked(l, xs, Some{Nc.Far.next(l, i)}, N.Turn{g, q, s0, r, e0, wd}, S.Said.ids(sd), Js.Now(m, shown, notes, ss, l, s2), w),
  body: L.Body.far(Some{i}, N.Turn{g, q, s0, r, e0, wd}, l, S.All{ts, sd, ck}, S.Cells{m, shown, notes, ss}, u, G.Mode.many(), p, k, c),
  h: Gc.And(Al.Body.but(Some{Nc.Far.next(l, i)}, N.Turn{g, q, s0, r, e0, wd}, l, S.All{ts, sd, ck}, Js.Now(m, shown, notes, ss, l, s2), w, G.Mode.many(), p, k, c), Al.Reads(N.Turn{g, q, s0, r, e0, wd}, l, w0, S.All{ts, sd, ck}, Js.Now(m, shown, notes, ss, l, s2), w, G.Mode.many(), p, k, c))) ->
    Lc.On.with(Some{Nc.Far.next(l, i)}, N.Turn{g, q, s0, r, e0, wd}, l, w0, Nc.With(xs, Nc.Runs(l, own, e, es), ys, sd, ck), w, Js.Now(m, shown, notes, ss, l, s2)):
  match sl fo:
    case Tuple{st, Tuple{of, Tuple{ke, en}}} Tuple{+f, +o2}:
      +t = {N.Turn{g, q, s0, r, e0, wd} : N.Turn}
      +us = {Tl.Tasks.at(xs, Nc.Runs(l, own, e, es), ys) : Tasks()}
      +a = {S.All{ts, sd, ck} : S.All}
      +b = {S.All{us, sd, ck} : S.All}
      +ds = {Js.Now(m, shown, notes, ss, l, s2) : S.Cells}
      +nx = {Some{Nc.Far.next(l, i)} : Maybe<&2, N.Far>}
      Jo.fewer(nx, g, q, s0, r, e0, wd, l, w0, ts, us, sd, ck, ds, w, p, k, c, le, Jw.own(xs, l, ys, sd, ck, own, e, es, nx, t, ds, w, o2, pk, Inl{ow}),
        slot.of(l, g, q, s0, r, e0, wd, b, ds, w, G.Mode.many(), p, k, c, Jn.slot(l, Some{i}, g, ps, q, s0, r, e0, wd, m, shown, notes, ss, s, s2, u, w, a, b, G.Mode.many(), p, k, c, hw, hr, hl, ro, st, {==}, f, Jn.has(xs, l, own, e, es, ys), of, ke, en, new.none(l, w, N.Prog.two(g)), Jn.view(nx, g, e0, S.Said.ids(sd), ds, w, l, own, e, es, ow), body)),
        Rg.but(nx, g, q, s0, r, e0, wd, l, w0, a, ds, w, G.Mode.many(), p, k, c, h))

# LEMMA
def less(+i: N.Far, +g: N.Prog, +ps: H.Spots(), +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +l: Nat, +w0: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +s2: S.Space, +u: Mm.Buffers, +w: Mm.Buffers, +ts: Tasks(), +xs: Tasks(), +ys: Tasks(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>, +p: U32, +k: U32, +c: U32,
  +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), sl: Jn.Slice(g, ps, l, S.Cells{m, shown, notes, ss}, ss, s, s2, u, w), +le: Fs.Less(ts, Tl.Tasks.at(xs, Nc.Runs(l, own, e, es), ys), sd, ck, l, G.Mode.many()),
  +ow: N.Task.goes.far(Some{Nc.Far.next(l, i)}, g, e0, S.Said.ids(sd), Js.Now(m, shown, notes, ss, l, s2), w, Nc.Runs(l, own, e, es)), pk: Jw.Parked(l, xs, Some{Nc.Far.next(l, i)}, N.Turn{g, q, s0, r, e0, wd}, S.Said.ids(sd), Js.Now(m, shown, notes, ss, l, s2), w),
  body: L.Body.far(Some{i}, N.Turn{g, q, s0, r, e0, wd}, l, S.All{ts, sd, ck}, S.Cells{m, shown, notes, ss}, u, G.Mode.many(), p, k, c),
  h: Gc.And(Al.Body.but(Some{i}, N.Turn{g, q, s0, r, e0, wd}, l, S.All{ts, sd, ck}, Js.Now(m, shown, notes, ss, l, s2), w, G.Mode.many(), p, k, c), Al.Reads(N.Turn{g, q, s0, r, e0, wd}, l, w0, S.All{ts, sd, ck}, Js.Now(m, shown, notes, ss, l, s2), w, G.Mode.many(), p, k, c))) ->
    Lc.On.with(Some{Nc.Far.next(l, i)}, N.Turn{g, q, s0, r, e0, wd}, l, w0, Nc.With(xs, Nc.Runs(l, own, e, es), ys, sd, ck), w, Js.Now(m, shown, notes, ss, l, s2)):
  (h1, h2) = h
  less.of(i, g, ps, q, s0, r, e0, wd, l, w0, m, shown, notes, ss, s, s2, u, w, ts, xs, ys, sd, ck, own, e, es, p, k, c, hw, hr, hl, ro, sl, le, few(ts, Tl.Tasks.at(xs, Nc.Runs(l, own, e, es), ys), sd, ck, l, G.Mode.many(), le), ow, pk, body,
    (Jf.buts(l, i, N.Turn{g, q, s0, r, e0, wd}, S.All{ts, sd, ck}, Js.Now(m, shown, notes, ss, l, s2), w, G.Mode.many(), p, k, c, h1), h2))
