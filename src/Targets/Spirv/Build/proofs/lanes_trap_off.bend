# A lane gives its offer back: the state "off" of a helper, with its cells named
# ================================================================================
#
# As ./lanes_quits_off.bend: Out of ./lanes_trap_after.bend says also that the cells behind are one step from those before

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ./lanes_trap_grows.bend as Tg
import ./lanes_trap_save.bend as Tv
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_end_there.bend as Et
import ./lanes_given_up.bend as Gu
import ./lanes_lost.bend as Lo
import ./lanes_rest.bend as Re
import ./lanes_room.bend as Ro2
import ./lanes_room_task.bend as Rt
import ./lanes_saves_writes.bend as Sw2
import ./lanes_quits_base.bend as Qb
import ./lanes_quits_goes.bend as Qg
import ./lanes_quits_host.bend as Qh
import ./lanes_quits_on.bend as Qon
import ./lanes_quits_recs.bend as Qr
import ./lanes_quits_apart.bend as Qap
import ./lanes_quits_state.bend as Q
import ./lanes_quits_task.bend as Qt
import ./lanes_quits_turn.bend as Qu
import ./lanes_quits_went.bend as Qw
import ../../Machine/proofs/writes.bend as W
import ./lanes_fewer_state.bend as Fs
import ./lanes_joins_off.bend as Jo
import ./lanes_lane_call.bend as Lc
import ./lanes_quits_after.bend as Qa
import ./lanes_quits_left.bend as Qg2
import ./lanes_quits_slot.bend as Qsl
import ./lanes_quits_zones.bend as Qz
import ./lanes_rest_off.bend as Ro
import ./lanes_rest_real.bend as Rr
import ./lanes_saved.bend as Sa
import ./lanes_quits_notes.bend as Qn
import ./lanes_turn_keeps.bend as Tk
import ./lanes_links.bend as Ln
import ../../Machine/proofs/group.bend as Sl
import ./lanes_quits_cells.bend as Qc
import ./lanes_quits_thin.bend as Qth
import ./lanes_quits_wide.bend as Wi
import ./lanes_rest_held.bend as Hd
import ./lanes_quits_off.bend as Qo2
import ./lanes_trap_named.bend as Tm
import ./lanes_trap_after.bend as Ta
import ./lanes_jumps.bend as J

def Tasks() -> Data:
  List<&2, S.Task>

def Es() -> Data:
  List<&2, S.Entry>

def Saids() -> Data:
  List<&2, S.Said>

def Lanes() -> Data:
  List<&2, S.Lane>

def Vs() -> Data:
  List<&2, U32>

def Gives(+i: N.Far, +t0: N.Turn, +g: N.Prog, +j: Nat, +w0: Nat, +t: S.Task, +xs: Tasks(), +ys: Tasks(), +id: Nat, +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +u: Mm.Buffers, +w: Mm.Buffers, +cs: S.Cells) -> Data:
  Gc.And(Tm.Off(i, t0, g, 1n+j, w0, S.All{Q.Aft(t, xs, ys), ss, ck}, w, cs), Qw.Left(N.Prog.two(g), id, S.Tasks.wants(Gu.Now(t, xs, ys)), u, w))

def join(off: Ro.Off.law(), +ps: Wi.Ps(), +i: N.Far, +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +j: Nat, +w0: Nat, +t: S.Task, +xs: Tasks(), +ys: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +cx: Ss.Call, +es: Es(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +sl: Lanes(), +s: S.Space, +e: Nat, +nx: Nt.Wd,
  +vu: Mm.Buffers, +u: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +d2: Mm.Buffers, +v: Mm.Buffers, +xv: Vs(), +y: Mm.Buffers, +w: Mm.Buffers, +p: U32, +k: U32, +c: U32, +ob: S.All.once(S.All{Q.Aft(t, xs, ys), ss, ck}),
  +ri: Qc.Right(1n+j, ps, sl), ev: Qo2.Env(g, j, r, wd, w0, u), go: Qo2.Goes(g, j, sl, s, e, nx, vu, u, e0), tk: Tv.Took(g, 1n+j, S.Cells{m, shown, notes, sl}, ps, id, es, N.Other(r), u, us, ds, d2, v, xv, y, w),
  +ha: Qo2.Has(g, S.All{Qr.Bef(Con{t, xs}, id, o, fs, 1n+j, S.Point.call{cx}, es, ys), ss, ck}, S.Cells{m, shown, notes, sl}, u),
  +bf: Fs.But.off(Some{i}, N.Turn{g, q, s0, r, e0, wd}, 1n+j, w0, S.All{Qr.Bef(Con{t, xs}, id, o, fs, 1n+j, S.Point.call{cx}, es, ys), ss, ck}, S.Cells{m, shown, notes, sl}, u, p, k, c),
  +la: Re.Own.lane(N.Turn{g, q, s0, r, e0, wd}, g, e0, 2n+j, Qr.Bef(Con{t, xs}, id, o, fs, 1n+j, S.Point.call{cx}, es, ys), S.Said.ids(ss), S.Cells{m, shown, notes, sl}, u, p, k, c, j)) ->
    Gives(i, N.Turn{g, q, s0, r, e0, wd}, g, j, w0, t, xs, ys, id, ss, ck, u, w, S.Cells{m, shown, notes, sl}):
  match ev go tk:
    case Tuple{Tuple{+hw, Tuple{+h0, Tuple{+hr, +hl}}}, Tuple{Tuple{+ro, +sm}, Tuple{+ws, +wh}}} Tuple{Tuple{+of, Tuple{+en, +ho}}, Tuple{+had, Tuple{+vw, Tuple{+ec, +ep}}}} Tuple{Tuple{+tu, Tuple{+lf, Tuple{Tuple{+kp, +kb}, +th}}}, Tuple{+bt, Tuple{+ds1, +vd}}}:
      +two = N.Prog.two(g)
      +l = {1n+j : Nat}
      +b = N.Other(r)
      +zs = {Con{t, xs} : Tasks()}
      +pt = {S.Point.call{cx} : S.Point}
      +cs = {S.Cells{m, shown, notes, sl} : S.Cells}
      +a = {S.All{Qr.Bef(zs, id, o, fs, l, pt, es, ys), ss, ck} : S.All}
      +rs = {Qr.Recs(id, es, b, w) : Re.Recs()}
      +vy = {Qon.view(l, two, us, v, d2, xv, y, w, tu) : S.View.of(w, l, two, y)}
      +hb = {Qb.bank(r, hr) : Qn.Bank(b)}
      +t0 = {N.Turn{g, q, s0, r, e0, wd} : N.Turn}
      +on = {Qo2.once.of(g, a, cs, u, ha) : Gc.And(S.All.once(a), N.Noted(N.Numbers(a), notes))}
      +oa = {Lo.fst(S.All.once(a), N.Noted(N.Numbers(a), notes), on) : S.All.once(a)}
      +a0 = {S.All{Qr.Bef(zs, id, o, fs, l, pt, Nil{}, ys), ss, ck} : S.All}
      +oz = {Qap.once(t, xs, id, o, fs, l, pt, es, ys, ss, ck, oa) : S.All.once(a0)}
      +h0a = {Qo2.zero(g, t, xs, id, o, fs, l, pt, es, ys, ss, ck, cs, u, ha) : Qo2.Has(g, a0, cs, u)}
      +mv = {Qo2.moves(g, l, zs, id, o, fs, pt, es, ys, ss, ck, cs, b, u, w, v, y, hb, wh, kp, vy, lf, ha, t0, Qon.still(g, q, s0, r, e0, wd, l, S.Tasks.owns(Qr.Bef(zs, id, o, fs, l, pt, es, ys)), cs, id, es, b, u, w, vu, v, y, hb, hl, ro, vw, ep, kp, vy, lf), Qap.apart.all(zs, id, o, fs, l, pt, es, ys, ss, ck, oa)) : Qo2.Moves(g, l, rs, a0, cs, u, w, t0)}
      +lt = {Qo2.stepped(g, j, a0, ps, id, es, b, m, shown, notes, sl, s, e, nx, u, w, hl, ro, ws, of, en, Qon.holds(vu, u, e, Qon.size.view(l, two, vu, u, vw), ho), ri, Qu.counts.seen(g, l, s, e, nx, vu, u, vw, had), kp, kb, t0, mv, h0a) : Qu.Laid(g, l, rs, m, shown, notes, sl, s, e, nx, u, w)}
      +lq = {Lo.fst(Qsl.Laid(g, l, rs, m, shown, notes, sl, s, u, w), Re.Step(g, l, rs, Qz.Links(), Nil{}, cs, Ro2.Now(rs, cs, l, s, e, nx), u, w), lt) : Qsl.Laid(g, l, rs, m, shown, notes, sl, s, u, w)}
      +st = {Lo.snd(Qsl.Laid(g, l, rs, m, shown, notes, sl, s, u, w), Re.Step(g, l, rs, Qz.Links(), Nil{}, cs, Ro2.Now(rs, cs, l, s, e, nx), u, w), lt) : Re.Step(g, l, rs, Qz.Links(), Nil{}, cs, Ro2.Now(rs, cs, l, s, e, nx), u, w)}
      +sz = {Rr.size.keeps(Qz.Zones(g, l, cs, id, es, b, w), u, w, 1, kp, {==}) : {W.Size(w, 1) == W.Size(u, 1) : Maybe<&2, U32>}}
      +no = {Lo.snd(S.All.once(a), N.Noted(N.Numbers(a), notes), on) : N.Noted(N.Numbers(a), notes)}
      +fr = {Qo2.cells.of(g, a, cs, u, ha) : Gc.And(S.Cells.fine(N.Prog.layout(g), cs), N.Cells.real(N.Prog.layout(g), u, cs))}
      (Tm.off(i, t0, g, l, w0, S.All{Q.Aft(t, xs, ys), ss, ck}, rs, Qz.Links(), cs, Ro2.Now(rs, cs, l, s, e, nx), u, w, Tm.quits.off(Some{i}, g, q, s0, r, e0, wd, j, w0, t, xs, ys, id, o, fs, pt, Nil{}, ss, ck, Ro2.Now(rs, cs, l, s, e, nx), w, p, k, c, oz, ob, hr, Qr.back(b, w, id, hb, Qon.said(l, two, y, w, id, U32.add(2, J.Other(b)), 3, vy, Qon.last(Sw2.Calm(two), v, y, two, id, es, b, lf))),
          Qsl.other(g, ps, j, rs, m, shown, notes, sl, s, e, nx, N.Turn{g, q, s0, r, e0, wd}, 2n+j, e0, id, es, b, Qr.Bef(zs, id, o, fs, l, pt, es, ys), S.Said.ids(ss), u, ds, w, vu, v, y, p, k, c, en, sm, vw, vd, vy, th, lf, bt, ep, had, lq, la),
          Qo2.rested(off, i, g, q, s0, r, e0, wd, j, w0, a0, rs, m, shown, notes, sl, s, e, nx, u, w, vu, cx, p, k, c, hw, h0, hr, of, en, vw, Qon.owes(g, l, zs, id, o, fs, pt, es, ys, b, vu, u, w, v, y, hb, vw, ec, vy, lf), sz, mv, h0a, st, Qo2.zero.off(Some{i}, g, q, s0, r, e0, wd, j, w0, t, xs, id, o, fs, pt, es, ys, ss, ck, cs, u, p, k, c, oa, bf))), st, Inl{{==}}),
        Qg2.left(g, l, ps, rs, S.Tasks.wants(Gu.Now(t, xs, ys)), m, shown, notes, sl, es, id, b, u, v, y, w, hb, Lo.fst(S.Cells.fine(N.Prog.layout(g), cs), N.Cells.real(N.Prog.layout(g), u, cs), fr), Lo.snd(S.Cells.fine(N.Prog.layout(g), cs), N.Cells.real(N.Prog.layout(g), u, cs), fr), wh,
          Qb.noted.wants(Qr.Bef(zs, id, o, fs, l, pt, es, ys), ss, ck, S.Entries.ids(es), notes, Qb.own.wants(zs, id, o, fs, l, pt, es, ys), no), Qb.left.noted(t, xs, id, o, fs, l, pt, es, ys, ss, ck, notes, no), ro,
          Qg2.losts(S.Tasks.wants(Gu.Now(t, xs, ys)), g, l, ps, m, shown, notes, sl, u, ds, v, Lo.fst(S.Cells.fine(N.Prog.layout(g), cs), N.Cells.real(N.Prog.layout(g), u, cs), fr),
            Hd.parts(g, m, shown, notes, sl, u, Lo.fst(S.Cells.fine(N.Prog.layout(g), cs), N.Cells.real(N.Prog.layout(g), u, cs), fr), Lo.snd(S.Cells.fine(N.Prog.layout(g), cs), N.Cells.real(N.Prog.layout(g), u, cs), fr)), ri, ds1,
            Tk.same.one(v, ds, Tk.shared.at(v, ds, Ln.Start(l, two), Sl.Slice.size(two), vd)), Qb.left.noted(t, xs, id, o, fs, l, pt, es, ys, ss, ck, notes, no)), Tk.same.one(y, w, Tk.shared.at(y, w, Ln.Start(l, two), Sl.Slice.size(two), vy)), lf, kp, th))

def put.in(+ps: Wi.Ps(), +i: N.Far, +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +j: Nat, +w0: Nat, +t: S.Task, +xs: Tasks(), +zs: Tasks(), +id: Nat, +es: Es(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +d2: Mm.Buffers, +v: Mm.Buffers, +us: Vs(), +y: Mm.Buffers, +w: Mm.Buffers, +hl: Gc.Le(2n+j, 64n), +ro: Re.Room(N.Prog.two(g)),
  +tk: Tv.Took(g, 1n+j, cs, ps, id, es, N.Other(r), u, ys, ds, d2, v, us, y, w), ho: Qh.Rest(N.Turn{g, q, s0, r, e0, wd}, 1n+j, w0, u), gi: Gives(i, N.Turn{g, q, s0, r, e0, wd}, g, j, w0, t, xs, zs, id, ss, ck, u, w, cs)) ->
  Gc.And(Qa.Saves(1n+j, ys, d2, us, w), Ta.Ends(i, N.Turn{g, q, s0, r, e0, wd}, g, 1n+j, w0, t, xs, zs, id, ss, ck, u, w, cs)):
  match gi:
    case Tuple{op, lf}:
      +l = {1n+j : Nat}
      +rs = {Qr.Recs(id, es, N.Other(r), w) : Re.Recs()}
      +ks = {Qth.Ls(ps, Sw2.Notes(es, N.Other(r), id)) : Vs()}
      +wr = {Ta.wrote(g, l, cs, ps, id, es, N.Other(r), u, ys, ds, d2, v, us, y, w, hl, ro, tk) : Gc.And(Qa.Saves(l, ys, d2, us, w), Qh.Wrote(l, g, cs, rs, ks, u, w))}
      +rw = {Lo.snd(Qa.Saves(l, ys, d2, us, w), Qh.Wrote(l, g, cs, rs, ks, u, w), wr) : Qh.Wrote(l, g, cs, rs, ks, u, w)}
      (Lo.fst(Qa.Saves(l, ys, d2, us, w), Qh.Wrote(l, g, cs, rs, ks, u, w), wr), ((Inr{op}, Qh.rest(g, q, s0, r, e0, wd, l, w0, cs, rs, ks, u, w, rw, Unit{}, ho)), (Qh.sized(l, g, cs, rs, ks, u, w, rw), (lf, Unit{}))))

def won(off: Ro.Off.law(), +ps: Wi.Ps(), +i: N.Far, +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +j: Nat, +w0: Nat, +t: S.Task, +xs: Tasks(), +zs: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +c: Ss.Call, +es: Es(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +sl: Lanes(),
  +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +d2: Mm.Buffers, +p: U32, +k: U32, +c0: U32, +ev: Qo2.Env(g, j, r, wd, w0, u), sz: Qa.Sized(1n+j, N.Prog.two(g), u), +ob: S.All.once(S.All{Q.Aft(t, xs, zs), ss, ck}), +ri: Qc.Right(1n+j, ps, sl), tk: Tv.Done(g, 1n+j, S.Cells{m, shown, notes, sl}, ps, id, es, N.Other(r), u, ys, ds, d2), go: Qo2.Got(g, j, sl, u, e0), +ho: Qh.Rest(N.Turn{g, q, s0, r, e0, wd}, 1n+j, w0, u),
  +ha: Qo2.Has(g, S.All{Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+j, c, es), zs), ss, ck}, S.Cells{m, shown, notes, sl}, u), +bf: Fs.But.off(Some{i}, N.Turn{g, q, s0, r, e0, wd}, 1n+j, w0, S.All{Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+j, c, es), zs), ss, ck}, S.Cells{m, shown, notes, sl}, u, p, k, c0),
  +la: Re.Own.lane(N.Turn{g, q, s0, r, e0, wd}, g, e0, 2n+j, Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+j, c, es), zs), S.Said.ids(ss), S.Cells{m, shown, notes, sl}, u, p, k, c0, j)) ->
    Ta.Won(i, N.Turn{g, q, s0, r, e0, wd}, g, 1n+j, w0, t, xs, zs, id, ss, ck, u, ys, d2, S.Cells{m, shown, notes, sl}):
  match sz tk go:
    case Tuple{+hl, Tuple{+ro, _}} Tuple{+v, Tuple{+us, Tuple{+y, Tuple{+w, +tk1}}}} Tuple{+vu, Tuple{+s, Tuple{+e, Tuple{+nx, +go1}}}}:
      (us, (w, put.in(ps, i, g, q, s0, r, e0, wd, j, w0, t, xs, zs, id, es, ss, ck, S.Cells{m, shown, notes, sl}, u, ys, ds, d2, v, us, y, w, hl, ro, tk1, ho,
        join(off, ps, i, g, q, s0, r, e0, wd, j, w0, t, xs, zs, id, o, fs, c, es, ss, ck, m, shown, notes, sl, s, e, nx, vu, u, ys, ds, d2, v, us, y, w, p, k, c0, ob, ri, ev, go1, tk1, ha, bf, la))))

def off.cut(off: Ro.Off.law(), room: Ro2.Room.law(), +ps: Wi.Ps(), +i: N.Far, +d: M.Disp, +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +j: Nat, +w0: Nat, +ts: Tasks(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +sl: Lanes(),
  +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +d2: Mm.Buffers, +jz: U32, +zr: Tv.Zero(jz, ds, d2), +p: U32, +k: U32, +c0: U32, +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +ld: Qa.Loads(g), +ev: Qa.Env(ps, d, N.Prog.two(g), 1n+j, r, wd, vs, bs, yv, u, ys, ds), +ho: Qh.Asked(N.Turn{g, q, s0, r, e0, wd}, 1n+j, w0, S.All{ts, ss, ck}, u),
  +ha: Qo2.Has(g, S.All{ts, ss, ck}, S.Cells{m, shown, notes, sl}, u), bf: Fs.But.off(Some{i}, N.Turn{g, q, s0, r, e0, wd}, 1n+j, w0, S.All{ts, ss, ck}, S.Cells{m, shown, notes, sl}, u, p, k, c0), la: Re.Own.lane(N.Turn{g, q, s0, r, e0, wd}, g, e0, 2n+j, ts, S.Said.ids(ss), S.Cells{m, shown, notes, sl}, u, p, k, c0, j),
  cu: Qg.Cut(None{}, g, e0, 1n+j, S.Said.ids(ss), S.Cells{m, shown, notes, sl}, u, ts)) -> Ta.Out(i, N.Turn{g, q, s0, r, e0, wd}, g, 1n+j, w0, ts, ss, ck, u, ys, d2, S.Cells{m, shown, notes, sl}):
  match cu:
    case Tuple{+t, Tuple{+xs, Tuple{+zs, Tuple{S.Own{+id, +o, +fs}, Tuple{+c, Tuple{+es, Tuple{+e, +go}}}}}}}:
      +l = {1n+j : Nat}
      +t0 = {N.Turn{g, q, s0, r, e0, wd} : N.Turn}
      +cs = {S.Cells{m, shown, notes, sl} : S.Cells}
      +two = N.Prog.two(g)
      +us = {Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, l, c, es), zs) : Tasks()}
      +h1 = {(%e : Qo2.Has(g, S.All{_, ss, ck}, cs, u); ha) : Qo2.Has(g, S.All{us, ss, ck}, cs, u)}
      +sz = {Qa.sizes(ps, d, two, l, r, wd, vs, bs, yv, u, ys, ds, ev) : Qa.Sized(l, two, u)}
      +go2 = {Qo2.got(room, g, q, e0, j, S.Own{id, o, fs}, c, es, S.Said.ids(ss), S.All{us, ss, ck}, cs, u, h1, go) : Qo2.Got(g, j, sl, u, e0)}
      +wh = {Qa.whole.of(l, two, u, sz) : M.Whole(u, 1)}
      +fr = {Qo2.cells.of(g, S.All{us, ss, ck}, cs, u, h1) : Gc.And(S.Cells.fine(N.Prog.layout(g), cs), N.Cells.real(N.Prog.layout(g), u, cs))}
      +ri = {Qo2.pair.got(ps, g, j, m, shown, notes, sl, u, e0, ld, wh, fr, go2, Qa.pair.of(ps, d, two, l, r, wd, vs, bs, yv, u, ys, ds, ev)) : Qc.Right(l, ps, sl)}
      +ip = {Qc.own(g, l, ps, cs, Hd.parts(g, m, shown, notes, sl, u, Lo.fst(S.Cells.fine(N.Prog.layout(g), cs), N.Cells.real(N.Prog.layout(g), u, cs), fr), Lo.snd(S.Cells.fine(N.Prog.layout(g), cs), N.Cells.real(N.Prog.layout(g), u, cs), fr)), ri) : Tk.Cells.in(ps, Sa.Spots(Re.Own.spans(N.Cells.lanes(cs), l, N.Prog.layout(g))))}
      Ta.out(i, t0, g, l, w0, ts, t, xs, zs, id, o, fs, c, es, ss, ck, u, ys, d2, e, Lo.fst(S.All.once(S.All{ts, ss, ck}), N.Noted(N.Numbers(S.All{ts, ss, ck}), notes), Qo2.once.of(g, S.All{ts, ss, ck}, cs, u, ha)), cs,
        won(off, ps, i, g, q, s0, r, e0, wd, j, w0, t, xs, zs, id, o, fs, c, es, ss, ck, m, shown, notes, sl, u, ys, ds, d2, p, k, c0, Qo2.envs(g, j, r, wd, w0, u, hw, h0, hr, ld, sz), sz, Qa.gone(t, xs, Rt.Work(S.Own{id, o, fs}, l, c, es), zs, ss, ck, Lo.fst(S.All.once(S.All{us, ss, ck}), N.Noted(N.Numbers(S.All{us, ss, ck}), notes), Qo2.once.of(g, S.All{us, ss, ck}, cs, u, h1))), ri,
          Tv.done(g, l, S.Cells{m, shown, notes, sl}, ps, id, es, N.Other(r), u, ys, ds, d2, jz, zr, Qa.done(ps, None{}, d, g, l, r, hr, wd, vs, bs, yv, u, ys, ds, cs, id, o, fs, c, es, ev, ip, Qo2.told(g, l, Con{t, xs}, id, o, fs, S.Point.call{c}, es, zs, ss, ck, cs, u, h1), Qt.mine(None{}, g, e0, l, S.Said.ids(ss), cs, u, S.Own{id, o, fs}, c, es, go))),
          go2, Qh.asked(g, q, s0, r, e0, wd, l, w0, t, xs, Rt.Work(S.Own{id, o, fs}, l, c, es), zs, ss, ck, u, (%e : Qh.Asked(t0, l, w0, S.All{_, ss, ck}, u); ho)), h1,
          (%e : Fs.But.off(Some{i}, t0, l, w0, S.All{_, ss, ck}, cs, u, p, k, c0); bf), (%e : Re.Own.lane(t0, g, e0, 2n+j, _, S.Said.ids(ss), cs, u, p, k, c0, j); la)))

def off.cells(off: Ro.Off.law(), room: Ro2.Room.law(), +ps: Wi.Ps(), +i: N.Far, +d: M.Disp, +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +j: Nat, +w0: Nat, +ts: Tasks(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, cs: S.Cells,
  +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +d2: Mm.Buffers, +jz: U32, +zr: Tv.Zero(jz, ds, d2), +p: U32, +k: U32, +c0: U32, +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +ld: Qa.Loads(g), +ev: Qa.Env(ps, d, N.Prog.two(g), 1n+j, r, wd, vs, bs, yv, u, ys, ds), +ho: Qh.Asked(N.Turn{g, q, s0, r, e0, wd}, 1n+j, w0, S.All{ts, ss, ck}, u),
  ha: Qo2.Has(g, S.All{ts, ss, ck}, cs, u), bf: Fs.But.off(Some{i}, N.Turn{g, q, s0, r, e0, wd}, 1n+j, w0, S.All{ts, ss, ck}, cs, u, p, k, c0), la: Re.Own.lane(N.Turn{g, q, s0, r, e0, wd}, g, e0, 2n+j, ts, S.Said.ids(ss), cs, u, p, k, c0, j), hi: Rt.Hit(None{}, g, e0, 1n+j, S.Said.ids(ss), cs, u, S.Tasks.rest(ts))) ->
    Ta.Out(i, N.Turn{g, q, s0, r, e0, wd}, g, 1n+j, w0, ts, ss, ck, u, ys, d2, cs):
  match cs ha bf la hi:
    case S.Cells{+m, +shown, +notes, +sl} ha bf la hi:
      off.cut(off, room, ps, i, d, g, q, s0, r, e0, wd, j, w0, ts, ss, ck, m, shown, notes, sl, vs, bs, yv, u, ys, ds, d2, jz, zr, p, k, c0, hw, h0, hr, ld, ev, ho, ha, bf, la, Qo2.cut.rest(g, e0, 1n+j, S.Said.ids(ss), S.Cells{m, shown, notes, sl}, u, ts, hi))

def off.parts(rule: Ro.Off.law(), room: Ro2.Room.law(), +ps: Wi.Ps(), +i: N.Far, +d: M.Disp, +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +j: Nat, +w0: Nat, +ts: Tasks(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +cs: S.Cells,
  +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +d2: Mm.Buffers, +jz: U32, +zr: Tv.Zero(jz, ds, d2), +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +ld: Qa.Loads(g), +ev: Qa.Env(ps, d, N.Prog.two(g), 1n+j, r, wd, vs, bs, yv, u, ys, ds), +ho: Qh.Asked(N.Turn{g, q, s0, r, e0, wd}, 1n+j, w0, S.All{ts, ss, ck}, u),
  ha: Qo2.Has(g, S.All{ts, ss, ck}, cs, u), hi: Rt.Hit(None{}, g, e0, 1n+j, S.Said.ids(ss), cs, u, S.Tasks.rest(ts)), pa: Jo.Parts(Some{i}, N.Turn{g, q, s0, r, e0, wd}, j, w0, S.All{ts, ss, ck}, u, cs)) -> Ta.Out(i, N.Turn{g, q, s0, r, e0, wd}, g, 1n+j, w0, ts, ss, ck, u, ys, d2, cs):
  match pa:
    case Tuple{+p, Tuple{+k, Tuple{+c0, Tuple{bf, la}}}}:
      off.cells(rule, room, ps, i, d, g, q, s0, r, e0, wd, j, w0, ts, ss, ck, cs, vs, bs, yv, u, ys, ds, d2, jz, zr, p, k, c0, hw, h0, hr, ld, ev, ho, ha, bf, la, hi)

# LEMMA
def off(rule: Ro.Off.law(), room: Ro2.Room.law(), +ps: Wi.Ps(), +i: N.Far, +d: M.Disp, +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +j: Nat, +w0: Nat, +ts: Tasks(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +cs: S.Cells,
  +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +d2: Mm.Buffers, +jz: U32, +zr: Tv.Zero(jz, ds, d2), +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +ld: Qa.Loads(g), +ev: Qa.Env(ps, d, N.Prog.two(g), 1n+j, r, wd, vs, bs, yv, u, ys, ds), +ho: Qh.Asked(N.Turn{g, q, s0, r, e0, wd}, 1n+j, w0, S.All{ts, ss, ck}, u),
  +ep: N.Lane.link(u, N.Prog.two(g), 1n+j, G.At.epoch(), e0), h: Lc.Off.with(Some{i}, N.Turn{g, q, s0, r, e0, wd}, 1n+j, w0, S.All{ts, ss, ck}, u, cs)) -> Ta.Out(i, N.Turn{g, q, s0, r, e0, wd}, g, 1n+j, w0, ts, ss, ck, u, ys, d2, cs):
  match h:
    case Tuple{+p0, Tuple{+k0, Tuple{+c0, Tuple{+ot, Tuple{+x1, Tuple{+x2, Tuple{+x3, Tuple{Tuple{+hr, +x4}, +x5}}}}}}}}:
      +two = N.Prog.two(g)
      +a = {S.All{ts, ss, ck} : S.All}
      +sz = {Qa.sizes(ps, d, two, 1n+j, r, wd, vs, bs, yv, u, ys, ds, ev) : Qa.Sized(1n+j, two, u)}
      +hl = {Lo.fst(Gc.Le(2n+j, 64n), Gc.And(Re.Room(two), Gc.And(Et.Longs(two, u), M.Whole(u, 1))), sz) : Gc.Le(2n+j, 64n)}
      off.parts(rule, room, ps, i, d, g, q, s0, r, e0, wd, j, w0, ts, ss, ck, cs, vs, bs, yv, u, ys, ds, d2, jz, zr, hw, h0, hr, ld, ev, ho, Qo2.has(i, g, q, s0, r, e0, wd, 1n+j, w0, a, u, cs, p0, k0, c0, ot),
        Rt.off(g, q, s0, r, e0, wd, j, a, cs, u, p0, k0, c0, hl, Qa.small.of(1n+j, two, u, sz), Qa.works(ps, d, two, 1n+j, r, hr, wd, vs, bs, yv, u, ys, ds, ev), ep, ot),
        Qo2.part(i, g, q, s0, r, e0, wd, j, w0, a, cs, u, hl, (p0, (k0, (c0, (ot, (x1, (x2, (x3, ((hr, x4), x5))))))))))
