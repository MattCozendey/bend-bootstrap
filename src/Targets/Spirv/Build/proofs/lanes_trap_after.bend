# A lane gives its offer back: the state "on", with its cells named
# ===================================================================
#
# As ./lanes_quits_after.bend: Out says also that the cells behind are one step from those before (State, On and Off of ./lanes_trap_named.bend)

import Base
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_trap_save.bend as Tv
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_lane.bend as L
import ./lanes_end_there.bend as Et
import ./lanes_given_up.bend as Gu
import ./lanes_lost.bend as Lo
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_rest_told.bend as Td
import ./lanes_room.bend as Ro2
import ./lanes_room_rest.bend as Rr2
import ./lanes_room_task.bend as Rt
import ./lanes_run_sizes.bend as Ra
import ./lanes_saves_writes.bend as Sw2
import ./lanes_went.bend as We
import ./lanes_quits_base.bend as Qb
import ./lanes_quits_done.bend as Qd
import ./lanes_quits_goes.bend as Qg
import ./lanes_quits_host.bend as Qh
import ./lanes_quits_recs.bend as Qr
import ./lanes_quits_saves.bend as Qs
import ./lanes_quits_state.bend as Q
import ./lanes_quits_task.bend as Qt
import ./lanes_quits_turn.bend as Qu
import ./lanes_quits_went.bend as Qw
import ./lanes_quits_wide.bend as Wi
import ./lanes_quits_thin.bend as Qth
import ./lanes_quits_cells.bend as Qc
import ./lanes_rest_held.bend as Hd
import ./lanes_saved.bend as Sa
import ./lanes_turn_keeps.bend as Tk
import ./lanes_quits_after.bend as Qa
import ./lanes_trap_named.bend as Tm
import ./lanes_trap_turn.bend as Tt
import ./lanes_lane_call.bend as Lc

def Tasks() -> Data:
  List<&2, S.Task>

def Es() -> Data:
  List<&2, S.Entry>

def Saids() -> Data:
  List<&2, S.Said>

def Vs() -> Data:
  List<&2, U32>

def Saves(+l: Nat, +ys: Vs(), +ds: Mm.Buffers, +us: Vs(), +w: Mm.Buffers) -> Data:
  {L.Does(L.Save.code(), Gr.U(l), Me.St{ys, ds}) == Some{Me.St{us, w}} : Maybe<&2, Me.St>}

def State(+i: N.Far, +t0: N.Turn, +g: N.Prog, +l: Nat, +w0: Nat, +a: S.All, +w: Mm.Buffers, +cs: S.Cells) -> Data:
  Gc.Alt(Tm.On(i, t0, g, l, w0, a, w, cs), Tm.Off(i, t0, g, l, w0, a, w, cs))

def Ends(+i: N.Far, +t0: N.Turn, +g: N.Prog, +l: Nat, +w0: Nat, +t: S.Task, +xs: Tasks(), +ys: Tasks(), +id: Nat, +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +u: Mm.Buffers, +w: Mm.Buffers, +cs: S.Cells) -> Data:
  Gc.And(Gc.And(State(Qb.Nxt(l, i), t0, g, l, w0, S.All{Q.Aft(t, xs, ys), ss, ck}, w, cs), Qh.Rest(t0, l, w0, w)), Gc.And(Ra.Kept(True{}, u, w), Gc.And(Qw.Left(N.Prog.two(g), id, S.Tasks.wants(Gu.Now(t, xs, ys)), u, w), Qw.First.has(l, {We.At.is(N.Prog.two(g), u, G.At.ground(), 0) == False{} : Bool}))))

def Out(+i: N.Far, +t0: N.Turn, +g: N.Prog, +l: Nat, +w0: Nat, +ts: Tasks(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +cs: S.Cells) -> Data:
  Hp.Ex(Vs(), us => Hp.Ex(Mm.Buffers, w => Gc.And(Saves(l, ys, ds, us, w),
    Hp.Ex(S.Task, t => Hp.Ex(Tasks(), xs => Hp.Ex(Tasks(), zs => Hp.Ex(Nat, id => Hp.Ex(S.Offer, o => Hp.Ex(S.Frames(), fs => Hp.Ex(Ss.Call, c => Hp.Ex(Es(), es => Gc.And({ts == Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, l, c, es), zs) : Tasks()}, Gc.And(S.All.once(S.All{ts, ss, ck}), Ends(i, t0, g, l, w0, t, xs, zs, id, ss, ck, u, w, cs))))))))))))))

def wrote(+g: N.Prog, +l: Nat, +cs: S.Cells, +ps: Wi.Ps(), +id: Nat, +es: Es(), +b: U32, +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +d2: Mm.Buffers, +v: Mm.Buffers, +us: Vs(), +y: Mm.Buffers, +w: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), h: Tv.Took(g, l, cs, ps, id, es, b, u, ys, ds, d2, v, us, y, w)) ->
  Gc.And(Saves(l, ys, d2, us, w), Qh.Wrote(l, g, cs, Qr.Recs(id, es, b, w), Qth.Ls(ps, Sw2.Notes(es, b, id)), u, w)):
  match h:
    case Tuple{Tuple{Tuple{_, Tuple{_, Tuple{_, run}}}, Tuple{_, Tuple{Tuple{kp, _}, th}}}, _}:
      (run, ((hl, ro), (kp, th)))

def put.in(+ps: Wi.Ps(), +i: N.Far, +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +l: Nat, +w0: Nat, +t: S.Task, +xs: Tasks(), +zs: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +c: Ss.Call, +es: Es(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +d2: Mm.Buffers, +v: Mm.Buffers, +us: Vs(), +y: Mm.Buffers, +w: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)),
  +md: S.Link.is(u, N.Prog.two(g), G.At.mode(), G.Mode.many()), +tk: Tv.Took(g, l, cs, ps, id, es, N.Other(r), u, ys, ds, d2, v, us, y, w), ho: Qh.Rest(N.Turn{g, q, s0, r, e0, wd}, l, w0, u), gi: Tt.Gives(i, N.Turn{g, q, s0, r, e0, wd}, g, l, w0, t, xs, zs, id, ss, ck, u, w, cs)) ->
  Gc.And(Saves(l, ys, d2, us, w), Ends(i, N.Turn{g, q, s0, r, e0, wd}, g, l, w0, t, xs, zs, id, ss, ck, u, w, cs)):
  match gi:
    case Tuple{op, Tuple{lf, ba}}:
      +wr = {wrote(g, l, cs, ps, id, es, N.Other(r), u, ys, ds, d2, v, us, y, w, hl, ro, tk) : Gc.And(Saves(l, ys, d2, us, w), Qh.Wrote(l, g, cs, Qr.Recs(id, es, N.Other(r), w), Qth.Ls(ps, Sw2.Notes(es, N.Other(r), id)), u, w))}
      +rw = {Lo.snd(Saves(l, ys, d2, us, w), Qh.Wrote(l, g, cs, Qr.Recs(id, es, N.Other(r), w), Qth.Ls(ps, Sw2.Notes(es, N.Other(r), id)), u, w), wr) : Qh.Wrote(l, g, cs, Qr.Recs(id, es, N.Other(r), w), Qth.Ls(ps, Sw2.Notes(es, N.Other(r), id)), u, w)}
      (Lo.fst(Saves(l, ys, d2, us, w), Qh.Wrote(l, g, cs, Qr.Recs(id, es, N.Other(r), w), Qth.Ls(ps, Sw2.Notes(es, N.Other(r), id)), u, w), wr),
        ((Inl{op}, Qh.rest(g, q, s0, r, e0, wd, l, w0, cs, Qr.Recs(id, es, N.Other(r), w), Qth.Ls(ps, Sw2.Notes(es, N.Other(r), id)), u, w, rw, Qa.many(l, N.Prog.two(g), u, md), ho)), (Qh.sized(l, g, cs, Qr.Recs(id, es, N.Other(r), w), Qth.Ls(ps, Sw2.Notes(es, N.Other(r), id)), u, w, rw), (lf, Qa.ground(l, N.Prog.two(g), u, ck, ba)))))

def Won(+i: N.Far, +t0: N.Turn, +g: N.Prog, +l: Nat, +w0: Nat, +t: S.Task, +xs: Tasks(), +zs: Tasks(), +id: Nat, +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +cs: S.Cells) -> Data:
  Hp.Ex(Vs(), us => Hp.Ex(Mm.Buffers, w => Gc.And(Saves(l, ys, ds, us, w), Ends(i, t0, g, l, w0, t, xs, zs, id, ss, ck, u, w, cs))))

def won(rest: Al.Rest.law(), +ps: Wi.Ps(), +i: N.Far, +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +l: Nat, +w0: Nat, +t: S.Task, +xs: Tasks(), +zs: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +c: Ss.Call, +es: Es(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +sl: List<&2, S.Lane>,
  +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +d2: Mm.Buffers, +mo: U32, +p: U32, +k: U32, +c0: U32, +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), ld: Qa.Loads(g), sz: Gc.And(Gc.Le(1n+l, 64n), Gc.And(Re.Room(N.Prog.two(g)), Gc.And(Et.Longs(N.Prog.two(g), u), M.Whole(u, 1)))), +ob: S.All.once(S.All{Q.Aft(t, xs, zs), ss, ck}),
  +ri: Qc.Right(l, ps, sl), tk: Tv.Done(g, l, S.Cells{m, shown, notes, sl}, ps, id, es, N.Other(r), u, ys, ds, d2), go: Qg.Got(g, l, S.Cells{m, shown, notes, sl}, u, e0), +md: S.Link.is(u, N.Prog.two(g), G.At.mode(), G.Mode.many()), +ho: Qh.Rest(N.Turn{g, q, s0, r, e0, wd}, l, w0, u),
  +body: L.Body.far(Some{i}, N.Turn{g, q, s0, r, e0, wd}, l, S.All{Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, l, c, es), zs), ss, ck}, S.Cells{m, shown, notes, sl}, u, mo, p, k, c0), +reads: Al.Reads(N.Turn{g, q, s0, r, e0, wd}, l, w0, S.All{Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, l, c, es), zs), ss, ck}, S.Cells{m, shown, notes, sl}, u, mo, p, k, c0)) ->
    Won(i, N.Turn{g, q, s0, r, e0, wd}, g, l, w0, t, xs, zs, id, ss, ck, u, ys, d2, S.Cells{m, shown, notes, sl}):
  match ld sz tk go:
    case Tuple{+ly, +wst} Tuple{+hl, Tuple{+ro, Tuple{_, +wh}}} Tuple{+v, Tuple{+us, Tuple{+y, Tuple{+w, +tk1}}}} Tuple{+vu, Tuple{+s, Tuple{+e, Tuple{+nx, +go1}}}}:
      +two = N.Prog.two(g)
      (us, (w, put.in(ps, i, g, q, s0, r, e0, wd, l, w0, t, xs, zs, id, o, fs, c, es, ss, ck, S.Cells{m, shown, notes, sl}, u, ys, ds, d2, v, us, y, w, hl, ro, md, tk1, ho,
        Tt.open(rest, ps, i, g, q, s0, r, e0, wd, l, w0, t, xs, zs, id, o, fs, S.Point.call{c}, es, ss, ck, m, shown, notes, sl, s, e, nx, vu, u, ys, ds, d2, v, us, y, w, mo, p, k, c0, ob, ri, ((hw, (h0, (hr, hl))), ((ro, Td.small(two, ro)), (ly, (wst, wh)))), go1, tk1, body, reads))))

def state.of(rest: Al.Rest.law(), room: Ro2.Room.law(), +ps: Wi.Ps(), +i: N.Far, +d: M.Disp, +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +l: Nat, +w0: Nat, +t: S.Task, +xs: Tasks(), +zs: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +c: Ss.Call, +es: Es(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +sl: List<&2, S.Lane>,
  +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +d2: Mm.Buffers, +jz: U32, +zr: Tv.Zero(jz, ds, d2), +mo: U32, +p: U32, +k: U32, +c0: U32, +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +ld: Qa.Loads(g), +ev: Qa.Env(ps, d, N.Prog.two(g), l, r, wd, vs, bs, yv, u, ys, ds), +ho: Qh.Rest(N.Turn{g, q, s0, r, e0, wd}, l, w0, u),
  +go: N.Task.goes.far(Some{i}, g, e0, S.Said.ids(ss), S.Cells{m, shown, notes, sl}, u, Rt.Work(S.Own{id, o, fs}, l, c, es)),
  +body: L.Body.far(Some{i}, N.Turn{g, q, s0, r, e0, wd}, l, S.All{Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, l, c, es), zs), ss, ck}, S.Cells{m, shown, notes, sl}, u, mo, p, k, c0), +reads: Al.Reads(N.Turn{g, q, s0, r, e0, wd}, l, w0, S.All{Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, l, c, es), zs), ss, ck}, S.Cells{m, shown, notes, sl}, u, mo, p, k, c0)) ->
    Won(i, N.Turn{g, q, s0, r, e0, wd}, g, l, w0, t, xs, zs, id, ss, ck, u, ys, d2, S.Cells{m, shown, notes, sl}):
  +two = N.Prog.two(g)
  +cs = {S.Cells{m, shown, notes, sl} : S.Cells}
  +ts = {Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, l, c, es), zs) : Tasks()}
  +hr = {Qa.first.bank(g, q, s0, r, e0, wd, l, w0, S.All{ts, ss, ck}, cs, u, mo, p, k, c0, reads) : S.Yes(U32.is_lt(r, 2))}
  +sz = {Qa.sizes(ps, d, two, l, r, wd, vs, bs, yv, u, ys, ds, ev) : Gc.And(Gc.Le(1n+l, 64n), Gc.And(Re.Room(two), Gc.And(Et.Longs(two, u), M.Whole(u, 1))))}
  +j = {Qb.mode.of(Some{i}, g, q, s0, r, e0, wd, l, t, xs, Rt.Work(S.Own{id, o, fs}, l, c, es), zs, ss, ck, cs, u, mo, p, k, c0, body) : {mo == G.Mode.many() : U32}}
  +bm = {(%j : L.Body.far(Some{i}, N.Turn{g, q, s0, r, e0, wd}, l, S.All{ts, ss, ck}, cs, u, _, p, k, c0); body) : L.Body.far(Some{i}, N.Turn{g, q, s0, r, e0, wd}, l, S.All{ts, ss, ck}, cs, u, G.Mode.many(), p, k, c0)}
  +fa = {Qb.facts(Some{i}, g, q, s0, r, e0, wd, l, ts, ss, ck, cs, u, G.Mode.many(), p, k, c0, bm) : Qb.Facts(Some{i}, g, q, s0, r, e0, wd, l, ts, ss, ck, cs, u, G.Mode.many(), p, k, c0)}
  +st = {Qb.state(Some{i}, g, q, s0, r, e0, wd, l, ts, ss, ck, cs, u, G.Mode.many(), p, k, c0, fa) : Rr2.Has(g, q, S.All{ts, ss, ck}, cs, u, G.Mode.many())}
  +wh = {Qa.whole.of(l, two, u, sz) : M.Whole(u, 1)}
  +tm = {Qa.told(g, l, Con{t, xs}, id, o, fs, S.Point.call{c}, es, zs, ss, cs, u, Qb.has(Some{i}, g, q, s0, r, e0, wd, l, Con{t, xs}, id, o, fs, S.Point.call{c}, es, zs, ss, ck, cs, u, p, k, c0, wh, fa)) : Gc.And(Qd.Told(N.Prog.layout(g), cs, id, es, u), S.Link.is(u, two, G.At.mode(), G.Mode.many()))}
  +go2 = {Qg.got(room, Some{i}, g, q, e0, l, S.Own{id, o, fs}, c, es, S.Said.ids(ss), S.All{ts, ss, ck}, cs, u, G.Mode.many(), st, go) : Qg.Got(g, l, cs, u, e0)}
  +fr = {Qb.cells(g, q, S.All{ts, ss, ck}, cs, u, G.Mode.many(), st) : Gc.And(S.Cells.fine(N.Prog.layout(g), cs), N.Cells.real(N.Prog.layout(g), u, cs))}
  +ri = {Qa.pair.got(ps, g, l, m, shown, notes, sl, u, e0, ld, wh, fr, go2, Qa.pair.of(ps, d, two, l, r, wd, vs, bs, yv, u, ys, ds, ev)) : Qc.Right(l, ps, sl)}
  +ip = {Qc.own(g, l, ps, cs, Hd.parts(g, m, shown, notes, sl, u, Lo.fst(S.Cells.fine(N.Prog.layout(g), cs), N.Cells.real(N.Prog.layout(g), u, cs), fr), Lo.snd(S.Cells.fine(N.Prog.layout(g), cs), N.Cells.real(N.Prog.layout(g), u, cs), fr)), ri) : Tk.Cells.in(ps, Sa.Spots(Re.Own.spans(N.Cells.lanes(cs), l, N.Prog.layout(g))))}
  won(rest, ps, i, g, q, s0, r, e0, wd, l, w0, t, xs, zs, id, o, fs, c, es, ss, ck, m, shown, notes, sl, u, ys, ds, d2, mo, p, k, c0, hw, h0, hr, ld, sz, Qa.gone(t, xs, Rt.Work(S.Own{id, o, fs}, l, c, es), zs, ss, ck, Qb.once(g, q, S.All{ts, ss, ck}, cs, u, G.Mode.many(), st)), ri,
    Tv.done(g, l, S.Cells{m, shown, notes, sl}, ps, id, es, N.Other(r), u, ys, ds, d2, jz, zr, Qa.done(ps, Some{i}, d, g, l, r, hr, wd, vs, bs, yv, u, ys, ds, cs, id, o, fs, c, es, ev, ip, Lo.fst(Qd.Told(N.Prog.layout(g), cs, id, es, u), S.Link.is(u, two, G.At.mode(), G.Mode.many()), tm), Qt.mine(Some{i}, g, e0, l, S.Said.ids(ss), cs, u, S.Own{id, o, fs}, c, es, go))),
    go2, Lo.snd(Qd.Told(N.Prog.layout(g), cs, id, es, u), S.Link.is(u, two, G.At.mode(), G.Mode.many()), tm), ho, body, reads)

def out(+i: N.Far, +t0: N.Turn, +g: N.Prog, +l: Nat, +w0: Nat, +ts: Tasks(), +t: S.Task, +xs: Tasks(), +zs: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +c: Ss.Call, +es: Es(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +e: {ts == Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, l, c, es), zs) : Tasks()}, oa: S.All.once(S.All{ts, ss, ck}), +cs: S.Cells, h: Won(i, t0, g, l, w0, t, xs, zs, id, ss, ck, u, ys, ds, cs)) -> Out(i, t0, g, l, w0, ts, ss, ck, u, ys, ds, cs):
  match h:
    case Tuple{+us, Tuple{+w, Tuple{a, b}}}:
      (us, (w, (a, (t, (xs, (zs, (id, (o, (fs, (c, (es, (e, (oa, b)))))))))))))

def on.cut(rest: Al.Rest.law(), room: Ro2.Room.law(), +ps: Wi.Ps(), +i: N.Far, +d: M.Disp, +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +l: Nat, +w0: Nat, +ts: Tasks(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +sl: List<&2, S.Lane>,
  +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +d2: Mm.Buffers, +jz: U32, +zr: Tv.Zero(jz, ds, d2), +mo: U32, +p: U32, +k: U32, +c0: U32, +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +ld: Qa.Loads(g), +ev: Qa.Env(ps, d, N.Prog.two(g), l, r, wd, vs, bs, yv, u, ys, ds), +ho: Qh.Asked(N.Turn{g, q, s0, r, e0, wd}, l, w0, S.All{ts, ss, ck}, u),
  +body: L.Body.far(Some{i}, N.Turn{g, q, s0, r, e0, wd}, l, S.All{ts, ss, ck}, S.Cells{m, shown, notes, sl}, u, mo, p, k, c0), +reads: Al.Reads(N.Turn{g, q, s0, r, e0, wd}, l, w0, S.All{ts, ss, ck}, S.Cells{m, shown, notes, sl}, u, mo, p, k, c0),
  +oa: S.All.once(S.All{ts, ss, ck}), cu: Qg.Cut(Some{i}, g, e0, l, S.Said.ids(ss), S.Cells{m, shown, notes, sl}, u, ts)) -> Out(i, N.Turn{g, q, s0, r, e0, wd}, g, l, w0, ts, ss, ck, u, ys, d2, S.Cells{m, shown, notes, sl}):
  match cu:
    case Tuple{+t, Tuple{+xs, Tuple{+zs, Tuple{S.Own{+id, +o, +fs}, Tuple{+c, Tuple{+es, Tuple{+e, +go}}}}}}}:
      +t0 = {N.Turn{g, q, s0, r, e0, wd} : N.Turn}
      +cs = {S.Cells{m, shown, notes, sl} : S.Cells}
      out(i, t0, g, l, w0, ts, t, xs, zs, id, o, fs, c, es, ss, ck, u, ys, d2, e, oa, cs, state.of(rest, room, ps, i, d, g, q, s0, r, e0, wd, l, w0, t, xs, zs, id, o, fs, c, es, ss, ck, m, shown, notes, sl, vs, bs, yv, u, ys, ds, d2, jz, zr, mo, p, k, c0, hw, h0, ld, ev,
        Qh.asked(g, q, s0, r, e0, wd, l, w0, t, xs, Rt.Work(S.Own{id, o, fs}, l, c, es), zs, ss, ck, u, (%e : Qh.Asked(t0, l, w0, S.All{_, ss, ck}, u); ho)), go, (%e : L.Body.far(Some{i}, t0, l, S.All{_, ss, ck}, cs, u, mo, p, k, c0); body), (%e : Al.Reads(t0, l, w0, S.All{_, ss, ck}, cs, u, mo, p, k, c0); reads)))

def on.cells(rest: Al.Rest.law(), room: Ro2.Room.law(), +ps: Wi.Ps(), +i: N.Far, +d: M.Disp, +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +l: Nat, +w0: Nat, +ts: Tasks(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, cs: S.Cells,
  +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +d2: Mm.Buffers, +jz: U32, +zr: Tv.Zero(jz, ds, d2), +mo: U32, +p: U32, +k: U32, +c0: U32, +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +ld: Qa.Loads(g), +ev: Qa.Env(ps, d, N.Prog.two(g), l, r, wd, vs, bs, yv, u, ys, ds), +ho: Qh.Asked(N.Turn{g, q, s0, r, e0, wd}, l, w0, S.All{ts, ss, ck}, u),
  +ep: L.Either.lane(l, Unit, N.Lane.link(u, N.Prog.two(g), l, G.At.epoch(), e0)), +body: L.Body.far(Some{i}, N.Turn{g, q, s0, r, e0, wd}, l, S.All{ts, ss, ck}, cs, u, mo, p, k, c0), +reads: Al.Reads(N.Turn{g, q, s0, r, e0, wd}, l, w0, S.All{ts, ss, ck}, cs, u, mo, p, k, c0)) -> Out(i, N.Turn{g, q, s0, r, e0, wd}, g, l, w0, ts, ss, ck, u, ys, d2, cs):
  match cs body reads:
    case S.Cells{+m, +shown, +notes, +sl} +body +reads:
      +two = N.Prog.two(g)
      +cs = {S.Cells{m, shown, notes, sl} : S.Cells}
      +sz = {Qa.sizes(ps, d, two, l, r, wd, vs, bs, yv, u, ys, ds, ev) : Gc.And(Gc.Le(1n+l, 64n), Gc.And(Re.Room(two), Gc.And(Et.Longs(two, u), M.Whole(u, 1))))}
      +hl = {Lo.fst(Gc.Le(1n+l, 64n), Gc.And(Re.Room(two), Gc.And(Et.Longs(two, u), M.Whole(u, 1))), sz) : Gc.Le(1n+l, 64n)}
      +hr = {Qa.first.bank(g, q, s0, r, e0, wd, l, w0, S.All{ts, ss, ck}, cs, u, mo, p, k, c0, reads) : S.Yes(U32.is_lt(r, 2))}
      +sm = {Qa.small.of(l, two, u, sz) : Sw.Small(two)}
      +on = {Qb.once(g, q, S.All{ts, ss, ck}, cs, u, mo, Qb.state(Some{i}, g, q, s0, r, e0, wd, l, ts, ss, ck, cs, u, mo, p, k, c0, Qb.facts(Some{i}, g, q, s0, r, e0, wd, l, ts, ss, ck, cs, u, mo, p, k, c0, body))) : S.All.once(S.All{ts, ss, ck})}
      on.cut(rest, room, ps, i, d, g, q, s0, r, e0, wd, l, w0, ts, ss, ck, m, shown, notes, sl, vs, bs, yv, u, ys, ds, d2, jz, zr, mo, p, k, c0, hw, h0, ld, ev, ho, body, reads, on,
        Qg.cut.on(l, Some{i}, g, q, s0, r, e0, wd, ts, ss, ck, cs, u, mo, p, k, c0, hl, sm, Qs.At(l, two, u), Qa.view.of(l, two, u, sz), Qa.works(ps, d, two, l, r, hr, wd, vs, bs, yv, u, ys, ds, ev), ep, on, body))

# LEMMA
def on(rest: Al.Rest.law(), room: Ro2.Room.law(), +ps: Wi.Ps(), +i: N.Far, +d: M.Disp, +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +l: Nat, +w0: Nat, +ts: Tasks(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +cs: S.Cells,
  +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +d2: Mm.Buffers, +jz: U32, +zr: Tv.Zero(jz, ds, d2), +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +ld: Qa.Loads(g), +ev: Qa.Env(ps, d, N.Prog.two(g), l, r, wd, vs, bs, yv, u, ys, ds), +ho: Qh.Asked(N.Turn{g, q, s0, r, e0, wd}, l, w0, S.All{ts, ss, ck}, u),
  +ep: L.Either.lane(l, Unit, N.Lane.link(u, N.Prog.two(g), l, G.At.epoch(), e0)), h: Lc.On.with(Some{i}, N.Turn{g, q, s0, r, e0, wd}, l, w0, S.All{ts, ss, ck}, u, cs)) -> Out(i, N.Turn{g, q, s0, r, e0, wd}, g, l, w0, ts, ss, ck, u, ys, d2, cs):
  match h:
    case Tuple{+mo, Tuple{+p, Tuple{+k, Tuple{+c0, Tuple{+body, +reads}}}}}:
      on.cells(rest, room, ps, i, d, g, q, s0, r, e0, wd, l, w0, ts, ss, ck, cs, vs, bs, yv, u, ys, ds, d2, jz, zr, mo, p, k, c0, hw, h0, ld, ev, ho, ep, body, reads)
