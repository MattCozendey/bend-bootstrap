# The lens for "off": the state is whole again when the lane 1 + j has made its jump
# =================================================================================
#
# The first lane has begun a new epoch in this dispatch. LEMMA off: from the clauses on all others behind the jump (Off.law of ./lanes_rest_off.bend) and the new clause of the lane to Lc.Off.with. ts and us: the tasks before and after, behind
# the task t0 of the program; the entries may be the same or fewer (Less).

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

import ./lanes_rest_others.bend as Ot
import ./lanes_rest_join.bend as Rj
import ./lanes_rest_whole.bend as Wh
import ./lanes_reads.bend as Rd
import ./lanes_joins_alike.bend as Ja
import ./lanes_apart.bend as Ap
import ./lanes_goes.bend as Go
import ./lanes_echo_half.bend as Eh

def Tasks() -> Data:
  List<&2, S.Task>

def Saids() -> Data:
  List<&2, S.Said>

# What the jump does to the tasks
# -------------------------------

def Less(+t0: S.Task, +xs: Tasks(), +ys: Tasks(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +j: Nat) -> Data:
  +ts = {Con{t0, xs} : Tasks()}
  +us = {Con{t0, ys} : Tasks()}
  Gc.And(Gc.And(Wh.Buts(ts, us, 1n+j), Wh.Buts(xs, ys, 1n+j)), Gc.And(Fw.Few(ts, us), Gc.And(Fw.Fewer(N.Numbers(S.All{us, ss, ck}), N.Numbers(S.All{ts, ss, ck})), Gc.And({N.Tasks.lefts(ts) == N.Tasks.lefts(us) : List<&2, Nat>}, S.All.once(S.All{us, ss, ck})))))

def numbers(+ts: Tasks(), +us: Tasks(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +f: Fw.Few(ts, us)) -> Fw.Fewer(N.Numbers(S.All{us, ss, ck}), N.Numbers(S.All{ts, ss, ck})):
  +x = {S.Said.ids(ss) : List<&2, Nat>}
  Fw.both(S.Tasks.owns(us), S.Tasks.owns(ts), List.append(&2, Nat, S.Tasks.wants(us), x), List.append(&2, Nat, S.Tasks.wants(ts), x), Fw.few.owns(ts, us, f), Fw.both(S.Tasks.wants(us), S.Tasks.wants(ts), x, x, Fw.few.wants(ts, us, f), Fw.self(x)))

def buts(+a: S.All, +b: S.All, +l: Nat, h: Wh.Both(a, b, l)) -> Gc.And(Wh.Buts(N.All.tasks(a), N.All.tasks(b), l), {N.Tasks.lefts(N.All.tasks(a)) == N.Tasks.lefts(N.All.tasks(b)) : List<&2, Nat>}):
  match h:
    case Tuple{Tuple{b, _}, Tuple{x, _}}:
      (b, x)

# the lane only comes to another call
def same.of(+t0: S.Task, +xs: Tasks(), +us: Tasks(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +j: Nat, +y: Wh.Both(S.All{Con{t0, xs}, ss, ck}, S.All{Con{t0, us}, ss, ck}, 1n+j), z: Wh.Both(S.All{xs, ss, ck}, S.All{us, ss, ck}, 1n+j), x: Gc.And(Wh.Buts(Con{t0, xs}, Con{t0, us}, 1n+j), {N.Tasks.lefts(Con{t0, xs}) == N.Tasks.lefts(Con{t0, us}) : List<&2, Nat>}), on: S.All.once(S.All{Con{t0, us}, ss, ck})) -> Less(t0, xs, us, ss, ck, j):
  match z x:
    case Tuple{Tuple{b2, _}, _} Tuple{b1, lf}:
      +f = {Jn.few(S.All{Con{t0, xs}, ss, ck}, S.All{Con{t0, us}, ss, ck}, 1n+j, y) : Fw.Few(Con{t0, xs}, Con{t0, us})}
      ((b1, b2), (f, (numbers(Con{t0, xs}, Con{t0, us}, ss, ck, f), (lf, on))))

def same(+t0: S.Task, +xs: Tasks(), +ys: Tasks(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +j: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: List<&2, S.Entry>, on: S.All.once(Nc.With(Con{t0, xs}, Nc.Runs(1n+j, own, c, es), ys, ss, ck))) -> Less(t0, Tl.Tasks.at(xs, Nc.Runs(1n+j, own, c, es), ys), Tl.Tasks.at(xs, Nc.Runs(1n+j, own, e, es), ys), ss, ck, j):
  +l = {1n+j : Nat}
  +a = {Nc.With(Con{t0, xs}, Nc.Runs(l, own, c, es), ys, ss, ck) : S.All}
  +b = {Nc.With(Con{t0, xs}, Nc.Runs(l, own, e, es), ys, ss, ck) : S.All}
  +y = {Wh.both(a, b, l, Ja.alike(Con{t0, xs}, ys, ss, ck, l, own, c, e, es)) : Wh.Both(a, b, l)}
  same.of(t0, Tl.Tasks.at(xs, Nc.Runs(l, own, c, es), ys), Tl.Tasks.at(xs, Nc.Runs(l, own, e, es), ys), ss, ck, j, y, Wh.both(Nc.With(xs, Nc.Runs(l, own, c, es), ys, ss, ck), Nc.With(xs, Nc.Runs(l, own, e, es), ys, ss, ck), l, Ja.alike(xs, ys, ss, ck, l, own, c, e, es)), buts(a, b, l, y), Ja.once(Con{t0, xs}, ys, ss, ck, l, own, c, e, es, on))

# The state without what the lane has of its own
# ----------------------------------------------

def Parts(+i: Maybe<&2, N.Far>, t: N.Turn, +j: Nat, +w0: Nat, +a: S.All, +u: Mm.Buffers, +cs: S.Cells) -> Data:
  match t:
    case N.Turn{+g, +q, +s, +r, +e, +wd}:
      Hp.Ex(U32, p => Hp.Ex(U32, k => Hp.Ex(U32, c => Gc.And(Fs.But.off(i, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, a, cs, u, p, k, c), Re.Own.lane(N.Turn{g, q, s, r, e, wd}, g, e, 2n+j, N.All.tasks(a), S.Said.ids(N.All.said(a)), cs, u, p, k, c, j)))))

def parts(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +j: Nat, +w0: Nat, +a: S.All, +u: Mm.Buffers, +cs: S.Cells, +hl: Gc.Le(2n+j, 64n), h: Lc.Off.with(i, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, a, u, cs)) -> Parts(i, N.Turn{g, q, s, r, e, wd}, j, w0, a, u, cs):
  match h:
    case Tuple{+p, Tuple{+k, Tuple{+c, Tuple{Tuple{Tuple{f1, Tuple{f2, _}}, Tuple{ta, Tuple{sa, Tuple{rc, Tuple{ec, +la}}}}}, Tuple{rd, Tuple{Tuple{pr, bo}, Tuple{ep, Tuple{bk, yy}}}}}}}}:
      +t = {N.Turn{g, q, s, r, e, wd} : N.Turn}
      +ts = {N.All.tasks(a) : Tasks()}
      +ids = {S.Said.ids(N.All.said(a)) : List<&2, Nat>}
      (p, (k, (c, (((f1, f2), (Rj.but(None{}, S.Tasks.rest(ts), 1n+j, t, 2n+j, ids, cs, u, ta), ((sa, rc), ((ec, Ot.forget(Nat.sub(N.Lanes.most(), 1n), 1n+j, t, g, e, 2n+j, ts, ids, cs, u, p, k, c, la)), ((rd, (bo, (ep, (bk, yy)))), pr))))),
        Rd.lane.at(Nat.sub(N.Lanes.most(), 1n), j, t, g, e, 2n+j, ts, ids, cs, u, p, k, c, la, hl)))))

# The state whole again
# ---------------------

def close(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +j: Nat, +w0: Nat, +t0: S.Task, +xs: Tasks(), +ys: Tasks(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32, le: Less(t0, xs, ys, ss, ck, j), ow: Fs.Tasks.own(ys, None{}, 1n+j, N.Turn{g, q, s, r, e, wd}, S.Said.ids(ss), cs, bs),
  so: Fs.Slot.own(1n+j, N.Turn{g, q, s, r, e, wd}, S.All{Con{t0, ys}, ss, ck}, cs, bs, p, k, c), h: Fs.But.off(i, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, S.All{Con{t0, xs}, ss, ck}, cs, bs, p, k, c)) -> Lc.Off.with(i, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, S.All{Con{t0, ys}, ss, ck}, bs, cs):
  match le h:
    case Tuple{Tuple{+y, +y1}, Tuple{+f, Tuple{n, Tuple{+lf, on}}}} Tuple{Tuple{c1, Tuple{c2, c3}}, Tuple{ta, Tuple{Tuple{sa, re}, Tuple{Tuple{ec, la}, Tuple{Tuple{Tuple{x1, Tuple{x2, x3}}, Tuple{z1, z2}}, pr}}}}}:
      +t = {N.Turn{g, q, s, r, e, wd} : N.Turn}
      +ts = {Con{t0, xs} : Tasks()}
      +us = {Con{t0, ys} : Tasks()}
      (p, (k, (c, (((c1, ((c2, c3), on)), (Fs.tasks(ys, None{}, 1n+j, t, S.Said.ids(ss), cs, bs, ow, (%y1 : N.Tasks.now.far(None{}, _, t, 2n+j, S.Said.ids(ss), cs, bs); ta)), (sa, (Fs.records(g, q, s, r, e, wd, 1n+j, ts, us, ss, ck, cs, bs, f, n, lf, re), (Fs.echo.old(1n+j, ts, us, f, t, N.Prog.two(g), bs, N.Cells.notes(cs), S.Said.ids(ss), ec),
        Ot.fill(Nat.sub(N.Lanes.most(), 1n), t, g, e, j, us, S.Said.ids(ss), 2n+j, cs, bs, p, k, c, Fs.lanes(Nat.sub(N.Lanes.most(), 1n), ts, us, 1n+j, y, f, t, g, e, 2n+j, S.Said.ids(ss), cs, bs, p, k, c, la), so)))))),
          ((Fs.read(g, q, s, r, e, wd, 1n+j, w0, ts, us, bs, y, x1), (Wh.deal(g, q, s, r, e, wd, 1n+j, w0, ts, us, cs, bs, y, x2), x3)), ((Fs.program(i, g, q, r, e, t0, xs, ys, ss, ck, cs, bs, pr), z1), z2))))))

def rest.own(+t0: S.Task, +ys: Tasks(), +i: Maybe<&2, N.Far>, +l: Nat, +t: N.Turn, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, h: Fs.Tasks.own(Con{t0, ys}, i, l, t, said, cs, bs)) -> Fs.Tasks.own(ys, i, l, t, said, cs, bs):
  match t0 h:
    case S.Task{_, _, _, _} Tuple{_, x}:
      x

def few(+t0: S.Task, +xs: Tasks(), +ys: Tasks(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +j: Nat, h: Less(t0, xs, ys, ss, ck, j)) -> Gc.And(Fw.Few(Con{t0, xs}, Con{t0, ys}), S.All.once(S.All{Con{t0, ys}, ss, ck})):
  match h:
    case Tuple{_, Tuple{f, Tuple{_, Tuple{_, o}}}}:
      (f, o)

def held(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, +p: U32, +k: U32, +c: U32, h: Fs.But.off(i, N.Turn{g, q, s, r, e, wd}, l, w0, a, cs, u, p, k, c)) -> Eh.Held(g, u, cs):
  match h:
    case Tuple{Tuple{Tuple{f, Tuple{r, _}}, _}, _}:
      (r, f)

def off.of(+i: Maybe<&2, N.Far>, +g: N.Prog, +ps: H.Spots(), +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +j: Nat, +w0: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +s2: S.Space, +u: Mm.Buffers, +w: Mm.Buffers, +t0: S.Task, +ts: Tasks(), +xs: Tasks(), +ys: Tasks(), +sd: Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>, +p: U32, +k: U32, +c: U32,
  +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +hl: Gc.Le(2n+j, 64n), +ro: Re.Room(N.Prog.two(g)), sl: Jn.Slice(g, ps, 1n+j, S.Cells{m, shown, notes, ss}, ss, s, s2, u, w), le: Less(t0, ts, Tl.Tasks.at(xs, Nc.Runs(1n+j, own, e, es), ys), sd, ck, j), fo: Gc.And(Fw.Few(Con{t0, ts}, Con{t0, Tl.Tasks.at(xs, Nc.Runs(1n+j, own, e, es), ys)}), S.All.once(S.All{Con{t0, Tl.Tasks.at(xs, Nc.Runs(1n+j, own, e, es), ys)}, sd, ck})),
  +ow: N.Task.goes.far(None{}, g, e0, S.Said.ids(sd), Js.Now(m, shown, notes, ss, 1n+j, s2), w, Nc.Runs(1n+j, own, e, es)), vw: Hp.Ex(Mm.Buffers, x => S.View.of(w, 1n+j, N.Prog.two(g), x)),
  +he: Eh.Held(g, u, S.Cells{m, shown, notes, ss}), la: Re.Own.lane(N.Turn{g, q, s0, r, e0, wd}, g, e0, 2n+j, Con{t0, ts}, S.Said.ids(sd), S.Cells{m, shown, notes, ss}, u, p, k, c, j), h: Fs.But.off(i, N.Turn{g, q, s0, r, e0, wd}, 1n+j, w0, S.All{Con{t0, ts}, sd, ck}, Js.Now(m, shown, notes, ss, 1n+j, s2), w, p, k, c)) ->
    Lc.Off.with(i, N.Turn{g, q, s0, r, e0, wd}, 1n+j, w0, S.All{Con{t0, Tl.Tasks.at(xs, Nc.Runs(1n+j, own, e, es), ys)}, sd, ck}, w, Js.Now(m, shown, notes, ss, 1n+j, s2)):
  match sl fo vw:
    case Tuple{st, Tuple{of, Tuple{ke, en}}} Tuple{+f, +o2} Tuple{+x, +y}:
      +t = {N.Turn{g, q, s0, r, e0, wd} : N.Turn}
      +us = {Tl.Tasks.at(xs, Nc.Runs(1n+j, own, e, es), ys) : Tasks()}
      +ds = {Js.Now(m, shown, notes, ss, 1n+j, s2) : S.Cells}
      close(i, g, q, s0, r, e0, wd, j, w0, t0, ts, us, sd, ck, ds, w, p, k, c, le, rest.own(t0, us, None{}, 1n+j, t, S.Said.ids(sd), ds, w, Jw.own(Con{t0, xs}, 1n+j, ys, sd, ck, own, e, es, None{}, t, ds, w, o2, Unit{}, Inl{ow})),
        Jl.lane(g, ps, j, S.Cells{m, shown, notes, ss}, m, s, s2, u, w, q, s0, r, e0, wd, hl, hw, hr, he, ro, st, S.All{Con{t0, ts}, sd, ck}, S.All{Con{t0, us}, sd, ck}, G.Mode.many(), p, k, c, {==}, f, Jn.has(Con{t0, xs}, 1n+j, own, e, es, ys), of, Jn.kept(1n+j, j, {==}, s, s2, ke, en), x, y, la), h)

def off.parts(+i: Maybe<&2, N.Far>, +g: N.Prog, +ps: H.Spots(), +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +j: Nat, +w0: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +s2: S.Space, +u: Mm.Buffers, +w: Mm.Buffers, +t0: S.Task, +ts: Tasks(), +xs: Tasks(), +ys: Tasks(), +sd: Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>,
  +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +hl: Gc.Le(2n+j, 64n), +ro: Re.Room(N.Prog.two(g)), sl: Jn.Slice(g, ps, 1n+j, S.Cells{m, shown, notes, ss}, ss, s, s2, u, w), +le: Less(t0, ts, Tl.Tasks.at(xs, Nc.Runs(1n+j, own, e, es), ys), sd, ck, j), +ow: N.Task.goes.far(None{}, g, e0, S.Said.ids(sd), Js.Now(m, shown, notes, ss, 1n+j, s2), w, Nc.Runs(1n+j, own, e, es)),
  h: Parts(i, N.Turn{g, q, s0, r, e0, wd}, j, w0, S.All{Con{t0, ts}, sd, ck}, u, S.Cells{m, shown, notes, ss}),
  f: @+p: U32 -> @+k: U32 -> @+c: U32 -> Fs.But.off(i, N.Turn{g, q, s0, r, e0, wd}, 1n+j, w0, S.All{Con{t0, ts}, sd, ck}, S.Cells{m, shown, notes, ss}, u, p, k, c) -> Fs.But.off(i, N.Turn{g, q, s0, r, e0, wd}, 1n+j, w0, S.All{Con{t0, ts}, sd, ck}, Js.Now(m, shown, notes, ss, 1n+j, s2), w, p, k, c)) ->
    Lc.Off.with(i, N.Turn{g, q, s0, r, e0, wd}, 1n+j, w0, S.All{Con{t0, Tl.Tasks.at(xs, Nc.Runs(1n+j, own, e, es), ys)}, sd, ck}, w, Js.Now(m, shown, notes, ss, 1n+j, s2)):
  match h:
    case Tuple{+p, Tuple{+k, Tuple{+c, Tuple{+b, la}}}}:
      +ds = {Js.Now(m, shown, notes, ss, 1n+j, s2) : S.Cells}
      +us = {Tl.Tasks.at(xs, Nc.Runs(1n+j, own, e, es), ys) : Tasks()}
      off.of(i, g, ps, q, s0, r, e0, wd, j, w0, m, shown, notes, ss, s, s2, u, w, t0, ts, xs, ys, sd, ck, own, e, es, p, k, c, hw, hr, hl, ro, sl, le, few(t0, ts, us, sd, ck, j, le), ow, Jn.view(None{}, g, e0, S.Said.ids(sd), ds, w, 1n+j, own, e, es, ow), held(i, g, q, s0, r, e0, wd, 1n+j, w0, S.All{Con{t0, ts}, sd, ck}, S.Cells{m, shown, notes, ss}, u, p, k, c, b), la, f(p)(k)(c)(b))

# LEMMA. ts: the tasks before, behind that of the program
def off(+i: Maybe<&2, N.Far>, +g: N.Prog, +ps: H.Spots(), +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +j: Nat, +w0: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +s2: S.Space, +u: Mm.Buffers, +w: Mm.Buffers, +t0: S.Task, +ts: Tasks(), +xs: Tasks(), +ys: Tasks(), +sd: Saids(), +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +e: Ss.Call, +es: List<&2, S.Entry>,
  +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +hl: Gc.Le(2n+j, 64n), +ro: Re.Room(N.Prog.two(g)), sl: Jn.Slice(g, ps, 1n+j, S.Cells{m, shown, notes, ss}, ss, s, s2, u, w), +le: Less(t0, ts, Tl.Tasks.at(xs, Nc.Runs(1n+j, own, e, es), ys), sd, ck, j), +ow: N.Task.goes.far(None{}, g, e0, S.Said.ids(sd), Js.Now(m, shown, notes, ss, 1n+j, s2), w, Nc.Runs(1n+j, own, e, es)),
  h: Lc.Off.with(i, N.Turn{g, q, s0, r, e0, wd}, 1n+j, w0, S.All{Con{t0, ts}, sd, ck}, u, S.Cells{m, shown, notes, ss}),
  f: @+p: U32 -> @+k: U32 -> @+c: U32 -> Fs.But.off(i, N.Turn{g, q, s0, r, e0, wd}, 1n+j, w0, S.All{Con{t0, ts}, sd, ck}, S.Cells{m, shown, notes, ss}, u, p, k, c) -> Fs.But.off(i, N.Turn{g, q, s0, r, e0, wd}, 1n+j, w0, S.All{Con{t0, ts}, sd, ck}, Js.Now(m, shown, notes, ss, 1n+j, s2), w, p, k, c)) ->
    Lc.Off.with(i, N.Turn{g, q, s0, r, e0, wd}, 1n+j, w0, S.All{Con{t0, Tl.Tasks.at(xs, Nc.Runs(1n+j, own, e, es), ys)}, sd, ck}, w, Js.Now(m, shown, notes, ss, 1n+j, s2)):
  off.parts(i, g, ps, q, s0, r, e0, wd, j, w0, m, shown, notes, ss, s, s2, u, w, t0, ts, xs, ys, sd, ck, own, e, es, hw, hr, hl, ro, sl, le, ow, parts(i, g, q, s0, r, e0, wd, j, w0, S.All{Con{t0, ts}, sd, ck}, u, S.Cells{m, shown, notes, ss}, hl, h), f)
