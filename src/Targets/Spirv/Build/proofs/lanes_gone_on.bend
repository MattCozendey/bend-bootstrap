# The state when the work of a lane fails that is no clause of the state
# ======================================================================
#
# As ./lanes_quits_turn.bend: the task of the lane l = 1 + j goes, and the state holds behind the save. New: nothing is asked of that task but its numbers, as it stands in place of one that waited (./lanes_gone_swap.bend). So the clause on the lane is given in its own part, and the rest of the state
# is without the task (Buts.law of ./lanes_rest_all.bend). LEMMA open.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ./lanes_quits_went.bend as Qw
import ./lanes_quits_off.bend as Qo2
import ./lanes_lane_call.bend as Lc
import ./lanes_all_lists.bend as Ls2
import ./lanes_fail_writes.bend as Fw
import ./lanes_failed.bend as Fd
import ./lanes_fewer_state.bend as Fs
import ./lanes_first_step.bend as Fz
import ./lanes_given_up.bend as Gu
import ./lanes_ground.bend as E
import ./lanes_holds.bend as H
import ./lanes_links.bend as Ln
import ./lanes_lost.bend as Lo
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_quits_base.bend as Qb
import ./lanes_quits_cells.bend as Qc
import ./lanes_quits_done.bend as Qd
import ./lanes_quits_left.bend as Qg
import ./lanes_quits_notes.bend as Qn
import ./lanes_quits_on.bend as Qon
import ./lanes_quits_recs.bend as Qr
import ./lanes_quits_room.bend as Qo
import ./lanes_quits_saves.bend as Qs
import ./lanes_quits_slot.bend as Qsl
import ./lanes_quits_state.bend as Q
import ./lanes_quits_thin.bend as Qh
import ./lanes_quits_turn.bend as Qu
import ./lanes_quits_wide.bend as Wi
import ./lanes_quits_zones.bend as Qz
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_rest_held.bend as Hd
import ./lanes_rest_real.bend as Rr
import ./lanes_rest_told_only.bend as To
import ./lanes_room.bend as Ro2
import ./lanes_room_gives.bend as Gi
import ./lanes_room_rest.bend as Rr2
import ./lanes_room_state.bend as Rs
import ./lanes_saved.bend as Sa
import ./lanes_saves_writes.bend as Sw2
import ./lanes_state.bend as S
import ./lanes_turn_keeps.bend as Tk
import ./lanes_went.bend as We
import ./lanes_jumps.bend as J

def Tasks() -> Data:
  List<&2, S.Task>

def Es() -> Data:
  List<&2, S.Entry>

def Nats() -> Data:
  List<&2, Nat>

def Lanes() -> Data:
  List<&2, S.Lane>

def Vs() -> Data:
  List<&2, U32>

# What the state says of the cells and the records
# ------------------------------------------------

def Facts(+g: N.Prog, +q: Ss.Fix, +ts: Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +u: Mm.Buffers) -> Data:
  Gc.And(Rr2.Has(g, q, S.All{ts, ss, ck}, cs, u, G.Mode.many()), Gc.And(N.Records.quiet(S.Tasks.wants(ts), S.Said.ids(ss), u), Gc.And(N.Done.mode(ts, G.Mode.many()), S.Link.is(u, N.Prog.two(g), G.At.mode(), G.Mode.many()))))

def facts(+i: Fs.Far(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +ts: Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +u: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, +em: {m == G.Mode.many() : U32}, h: Al.Body.but(i, N.Turn{g, q, s, r, e, wd}, l, S.All{ts, ss, ck}, cs, u, m, p, k, c)) -> Facts(g, q, ts, ss, ck, cs, u):
  match h:
    case Tuple{Tuple{Tuple{Tuple{f, Tuple{re, _}}, Tuple{Tuple{o, fw}, on}}, Tuple{ta, Tuple{_, Tuple{Tuple{Tuple{rq, n}, _}, _}}}}, Tuple{_, Tuple{Tuple{_, Tuple{dm, _}}, Tuple{me, Tuple{_, Tuple{md, _}}}}}}:
      ((f, (re, (o, (fw, (on, (n, (%em : N.Memory.now(g, q, cs, u, _, ck); me))))))), (rq, ((%em : N.Done.mode(ts, _); dm), (%em : S.Link.is(u, N.Prog.two(g), G.At.mode(), _); md))))

def state(+g: N.Prog, +q: Ss.Fix, +ts: Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +u: Mm.Buffers, h: Facts(g, q, ts, ss, ck, cs, u)) -> Rr2.Has(g, q, S.All{ts, ss, ck}, cs, u, G.Mode.many()):
  match h:
    case Tuple{a, _}:
      a

def has(+g: N.Prog, +q: Ss.Fix, +l: Nat, +zs: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +pt: S.Point, +es: Es(), +ys: Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +u: Mm.Buffers, +wh: M.Whole(u, 1), h: Facts(g, q, Qr.Bef(zs, id, o, fs, l, pt, es, ys), ss, ck, cs, u)) -> Qon.Has(g, l, zs, id, o, fs, pt, es, ys, ss, cs, u):
  match h:
    case Tuple{Tuple{_, Tuple{re, Tuple{_, Tuple{_, Tuple{+on, Tuple{+n, _}}}}}}, Tuple{rq, Tuple{_, md}}}:
      +ts = {Qr.Bef(zs, id, o, fs, l, pt, es, ys) : Tasks()}
      +ow = {Q.once.owns(S.All{ts, ss, ck}, on) : Ls2.Once(Ls2.On(S.Tasks.owns(ts), S.Said.ids(ss)))}
      ((re, wh), ((Q.noted(zs, ys, id, o, fs, l, pt, es, ss, ck, N.Cells.notes(cs), n), Qb.noted.wants(ts, ss, ck, S.Entries.ids(es), N.Cells.notes(cs), Qb.own.wants(zs, id, o, fs, l, pt, es, ys), n)), ((ow, Qb.said.none(zs, id, o, fs, l, pt, es, ys, S.Said.ids(ss), ow)), (rq, md))))

# The step
# --------

def rest.of(rest: Al.Buts.law(), +nr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +e: Nat, +nx: Nt.Wd, +u: Mm.Buffers, +w: Mm.Buffers, +a: S.All, +w0: Nat, +mo: U32, +p: U32, +k: U32, +c: U32,
  +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +lay: Gc.Layout.fine(N.Prog.layout(g)), +ws: Gc.Le(S.Watch.words(), Rl.Layout.start(N.Prog.layout(g))), +hk: Rs.Some.call(N.All.check(a)), up: E.Ends.up(u, w),
  mv: Rr2.Moves(g, l, rs, ls, a, S.Cells{m, shown, notes, ss}, s, e, nx, u, w, N.Turn{g, q, s0, r, e0, wd}), ha: Rr2.Has(g, q, a, S.Cells{m, shown, notes, ss}, u, mo), body: Al.Body.but(nr, N.Turn{g, q, s0, r, e0, wd}, l, a, S.Cells{m, shown, notes, ss}, u, mo, p, k, c), reads: Al.Reads(N.Turn{g, q, s0, r, e0, wd}, l, w0, a, S.Cells{m, shown, notes, ss}, u, mo, p, k, c)) ->
    Gc.And(Al.Body.but(nr, N.Turn{g, q, s0, r, e0, wd}, l, a, Ro2.Now(rs, S.Cells{m, shown, notes, ss}, l, s, e, nx), w, mo, p, k, c), Al.Reads(N.Turn{g, q, s0, r, e0, wd}, l, w0, a, Ro2.Now(rs, S.Cells{m, shown, notes, ss}, l, s, e, nx), w, mo, p, k, c)):
  match mv ha:
    case Tuple{Tuple{+of, Tuple{+en, Tuple{+pa, +ho}}}, Tuple{Tuple{+kp, Tuple{+lf, +mi}}, Tuple{+rn, Tuple{rr, Tuple{ov, Tuple{ba, +mf}}}}}} Tuple{+h, Tuple{+re, Tuple{+od, Tuple{+fw, Tuple{_, Tuple{+no, +me}}}}}}:
      +cs = {S.Cells{m, shown, notes, ss} : S.Cells}
      +c2 = {Ro2.Now(rs, cs, l, s, e, nx) : S.Cells}
      +mz = {S.Puts.on(Ro2.Zeros(Ro2.First(s)), m) : H.Mem()}
      +ck = N.All.check(a)
      +sz = {Rr.size.keeps(Re.Zones(g, l, cs, rs, ls, Nil{}), u, w, 1, kp, {==}) : {W.Size(w, 1) == W.Size(u, 1) : Maybe<&2, U32>}}
      +st = {Rr2.step(g, rs, ls, m, shown, notes, ss, l, s, e, nx, u, w, hl, ro, ws, of, en, ho, kp, lf, rn, mf, h, re, od, fw) : Re.Step(g, l, rs, ls, Nil{}, cs, c2, u, w)}
      rest(nr)(g)(q)(s0)(r)(e0)(wd)(l)(rs)(ls)(Nil{})(cs)(c2)(u)(w)(a)(w0)(mo)(p)(k)(c)(hw)(h0)(hr)(st)(mi)(ba)(ov)(rr)(Rr2.ids(a, cs, no))(Rr2.ids(a, c2, no))(
        Rr2.told(g, rs, m, shown, notes, ss, l, s, e, nx, u, w, sz, To.new(g, rs, S.Cells{mz, shown, notes, ss}, u, w, sz, re, Rr2.recs.mem(rs, m, mz, shown, notes, ss, u, w, rn), Fz.fits.of(u, w, sz, mf))))(
        Rs.grows(g, q, rs, m, shown, notes, ss, l, s, e, nx, u, w, mo, ck, lay, of, en, hk, pa, h, rn, me))(Rr2.alone(l, g, r, rs, cs, s, e, nx, u))(Rs.check(l, g, q, rs, ls, m, shown, notes, ss, s, e, nx, u, w, mo, ck, lay, of, hk, pa, h, rn, st, mi, re, up, me))(body)(reads)

# the state behind it, with its cells named: ds
def Gives.with(+i: N.Far, +t0: N.Turn, +g: N.Prog, +l: Nat, +w0: Nat, +t: S.Task, +xs: Tasks(), +ys: Tasks(), +id: Nat, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +u: Mm.Buffers, +w: Mm.Buffers, +rs: Re.Recs(), +cs: S.Cells, +ds: S.Cells) -> Data:
  Gc.And(Lc.On.with(Some{Qb.Nxt(l, i)}, t0, l, w0, S.All{Q.Aft(t, xs, ys), ss, ck}, w, ds), Gc.And(Qw.Left(N.Prog.two(g), id, S.Tasks.wants(Gu.Now(t, xs, ys)), u, w), Gc.And(Qb.Base(N.Prog.two(g), u, ck), Qo2.Cells(g, l, rs, cs, ds))))

def join(rest: Al.Buts.law(), +ps: Wi.Ps(), +i: N.Far, +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +j: Nat, +w0: Nat, +t: S.Task, +xs: Tasks(), +ys: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +pt: S.Point, +es: Es(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +sl: Lanes(), +s: S.Space, +e: Nat, +nx: Nt.Wd,
  +vu: Mm.Buffers, +u: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +v: Mm.Buffers, +xv: Vs(), +y: Mm.Buffers, +w: Mm.Buffers, +p: U32, +k: U32, +c: U32, +ob: S.All.once(S.All{Q.Aft(t, xs, ys), ss, ck}),
  +en: Ro2.Ends(1n+j, s, e), +had: Qsl.Had(g, s, e, nx, vu), +vw: S.View.of(u, 1n+j, N.Prog.two(g), vu), +ep: S.Link.is(vu, N.Prog.two(g), G.At.epoch(), e0),
  +vy: S.View.of(w, 1n+j, N.Prog.two(g), y), +lf: Sw2.Left(Sw2.Calm(N.Prog.two(g)), v, y, N.Prog.two(g), id, es, N.Other(r)), +th: Qs.Thin(1n+j, N.Prog.two(g), Qh.Ls(ps, Sw2.Notes(es, N.Other(r), id)), u, w), +kp: Sa.Keeps(Qz.Zones(g, 1n+j, S.Cells{m, shown, notes, sl}, id, es, N.Other(r), w), u, w),
  +bt: Fw.Bits(Fw.Spot(Ln.Start(1n+j, N.Prog.two(g)), Fd.Rl(N.Prog.two(g))), u, ds), +ds1: Qd.Shared(1n+j, N.Prog.two(g), ps, u, ds), +ri: Qc.Right(1n+j, ps, sl), +kb: Sa.Keeps(Qz.Plus(g, 1n+j, Qo.Bare(m, shown, notes), id, es, N.Other(r), w, ps), u, w), +vd: S.View.of(ds, 1n+j, N.Prog.two(g), v),
  +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +hl: Gc.Le(2n+j, 64n), +ro: Re.Room(N.Prog.two(g)), +sm: Sw.Small(N.Prog.two(g)), +ly: Gc.Layout.fine(N.Prog.layout(g)), +ws: Gc.Le(S.Watch.words(), Rt.Layout.start(N.Prog.layout(g))), +wh: M.Whole(u, 1),
  mv: Rr2.Moves(g, 1n+j, Qr.Recs(id, es, N.Other(r), w), Qz.Links(), S.All{Qr.Bef(Con{t, xs}, id, o, fs, 1n+j, pt, es, ys), ss, ck}, S.Cells{m, shown, notes, sl}, s, e, nx, u, w, N.Turn{g, q, s0, r, e0, wd}), la: Qu.Laid(g, 1n+j, Qr.Recs(id, es, N.Other(r), w), m, shown, notes, sl, s, e, nx, u, w), fa: Facts(g, q, Qr.Bef(Con{t, xs}, id, o, fs, 1n+j, pt, es, ys), ss, ck, S.Cells{m, shown, notes, sl}, u),
  +body: Al.Body.but(Some{i}, N.Turn{g, q, s0, r, e0, wd}, 1n+j, S.All{Qr.Bef(Con{t, xs}, id, o, fs, 1n+j, pt, es, ys), ss, ck}, S.Cells{m, shown, notes, sl}, u, G.Mode.many(), p, k, c), +reads: Al.Reads(N.Turn{g, q, s0, r, e0, wd}, 1n+j, w0, S.All{Qr.Bef(Con{t, xs}, id, o, fs, 1n+j, pt, es, ys), ss, ck}, S.Cells{m, shown, notes, sl}, u, G.Mode.many(), p, k, c),
  +ln: Re.Own.lane(N.Turn{g, q, s0, r, e0, wd}, g, e0, 2n+j, Qr.Bef(Con{t, xs}, id, o, fs, 1n+j, pt, es, ys), S.Said.ids(ss), S.Cells{m, shown, notes, sl}, u, p, k, c, j)) ->
    Gives.with(i, N.Turn{g, q, s0, r, e0, wd}, g, 1n+j, w0, t, xs, ys, id, ss, ck, u, w, Qr.Recs(id, es, N.Other(r), w), S.Cells{m, shown, notes, sl}, Ro2.Now(Qr.Recs(id, es, N.Other(r), w), S.Cells{m, shown, notes, sl}, 1n+j, s, e, nx)):
  match la fa:
    case Tuple{+ld, +st} Tuple{+ha, Tuple{+rq, Tuple{+dm, +md}}}:
      +two = N.Prog.two(g)
      +b = N.Other(r)
      +zs = {Con{t, xs} : Tasks()}
      +cs = {S.Cells{m, shown, notes, sl} : S.Cells}
      +a = {S.All{Qr.Bef(zs, id, o, fs, 1n+j, pt, es, ys), ss, ck} : S.All}
      +rs = {Qr.Recs(id, es, b, w) : Re.Recs()}
      +t0 = {N.Turn{g, q, s0, r, e0, wd} : N.Turn}
      +me = {Qb.last(g, q, a, cs, u, G.Mode.many(), ha) : N.Memory.now(g, q, cs, u, G.Mode.many(), ck)}
      +oa = {Qb.once(g, q, a, cs, u, G.Mode.many(), ha) : S.All.once(a)}
      +no = {Qb.numbers(g, q, a, cs, u, G.Mode.many(), ha) : N.Noted(N.Numbers(a), notes)}
      +fr = {Qb.cells(g, q, a, cs, u, G.Mode.many(), ha) : Gc.And(S.Cells.fine(N.Prog.layout(g), cs), N.Cells.real(N.Prog.layout(g), u, cs))}
      +gr = {Qb.ground(g, q, cs, u, ck, me) : Qb.Base(two, u, ck)}
      +hb = {Qb.bank(r, hr) : Qn.Bank(b)}
      +ow = {Q.once.owns(a, oa) : Ls2.Once(Ls2.On(S.Tasks.owns(Qr.Bef(zs, id, o, fs, 1n+j, pt, es, ys)), S.Said.ids(ss)))}
      +sn = {Qb.said.none(zs, id, o, fs, 1n+j, pt, es, ys, S.Said.ids(ss), ow) : {S.Nats.has(S.Said.ids(ss), id) == False{} : Bool}}
      +so = {Qsl.other(g, ps, j, rs, m, shown, notes, sl, s, e, nx, t0, 2n+j, e0, id, es, b, Qr.Bef(zs, id, o, fs, 1n+j, pt, es, ys), S.Said.ids(ss), u, ds, w, vu, v, y, p, k, c, en, sm, vw, vd, vy, th, lf, bt, ep, had, ld, ln) : Q.Slot(1n+j, g, e0, b, id, Ro2.Now(rs, cs, 1n+j, s, e, nx), w, p, k, c)}
      +fb = {Gi.but(Some{i}, g, q, s0, r, e0, wd, 1n+j, w0, a, Ro2.Now(rs, cs, 1n+j, s, e, nx), w, G.Mode.many(), p, k, c, rest.of(rest, Some{i}, g, q, s0, r, e0, wd, 1n+j, rs, Qz.Links(), m, shown, notes, sl, s, e, nx, u, w, a, w0, G.Mode.many(), p, k, c, hw, h0, hr, hl, ro, ly, ws, Lo.fst(Rs.Some.call(ck), {We.At.is(two, u, G.At.ground(), 0) == False{} : Bool}, gr), Qon.ends(1n+j, g, rs, Qh.Ls(ps, Sw2.Notes(es, b, id)), cs, u, w, ro, kp, th), mv, ha, body, reads)) :
        Fs.But(Some{i}, t0, 1n+j, w0, a, Ro2.Now(rs, cs, 1n+j, s, e, nx), w, G.Mode.many(), p, k, c)}
      (Q.quits.with(Some{Qb.Nxt(1n+j, i)}, g, q, s0, r, e0, wd, 1n+j, w0, t, xs, ys, id, o, fs, pt, es, ss, ck, Ro2.Now(rs, cs, 1n+j, s, e, nx), w, p, k, c, oa, ob, dm, hr, Unit{}, Qr.back(b, w, id, hb, Qon.said(1n+j, two, y, w, id, U32.add(2, J.Other(b)), 3, vy, Qon.last(Sw2.Calm(two), v, y, two, id, es, b, lf))), so, Qb.nxt(i, t0, 1n+j, w0, a, Ro2.Now(rs, cs, 1n+j, s, e, nx), w, G.Mode.many(), p, k, c, fb)),
        (Qg.left(g, 1n+j, ps, rs, S.Tasks.wants(Gu.Now(t, xs, ys)), m, shown, notes, sl, es, id, b, u, v, y, w, hb, Lo.fst(S.Cells.fine(N.Prog.layout(g), cs), N.Cells.real(N.Prog.layout(g), u, cs), fr), Lo.snd(S.Cells.fine(N.Prog.layout(g), cs), N.Cells.real(N.Prog.layout(g), u, cs), fr), wh,
          Qb.noted.wants(Qr.Bef(zs, id, o, fs, 1n+j, pt, es, ys), ss, ck, S.Entries.ids(es), notes, Qb.own.wants(zs, id, o, fs, 1n+j, pt, es, ys), no), Qb.left.noted(t, xs, id, o, fs, 1n+j, pt, es, ys, ss, ck, notes, no), ro,
          Qg.losts(S.Tasks.wants(Gu.Now(t, xs, ys)), g, 1n+j, ps, m, shown, notes, sl, u, ds, v, Lo.fst(S.Cells.fine(N.Prog.layout(g), cs), N.Cells.real(N.Prog.layout(g), u, cs), fr),
            Hd.parts(g, m, shown, notes, sl, u, Lo.fst(S.Cells.fine(N.Prog.layout(g), cs), N.Cells.real(N.Prog.layout(g), u, cs), fr), Lo.snd(S.Cells.fine(N.Prog.layout(g), cs), N.Cells.real(N.Prog.layout(g), u, cs), fr)), ri, ds1,
            Tk.same.one(v, ds, Tk.shared.at(v, ds, Ln.Start(1n+j, two), Sl.Slice.size(two), vd)), Qb.left.noted(t, xs, id, o, fs, 1n+j, pt, es, ys, ss, ck, notes, no)), Tk.same.one(y, w, Tk.shared.at(y, w, Ln.Start(1n+j, two), Sl.Slice.size(two), vy)), lf, kp, th), (gr, Qo2.cells(g, 1n+j, rs, Qz.Links(), m, shown, notes, sl, s, e, nx, u, w, st))))

# LEMMA
def open(rest: Al.Buts.law(), +ps: Wi.Ps(), +i: N.Far, +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +j: Nat, +w0: Nat, +t: S.Task, +xs: Tasks(), +ys: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +pt: S.Point, +es: Es(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +sl: Lanes(), +s: S.Space, +e: Nat, +nx: Nt.Wd,
  +vu: Mm.Buffers, +u: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +v: Mm.Buffers, +xv: Vs(), +y: Mm.Buffers, +w: Mm.Buffers, +p: U32, +k: U32, +c: U32, +ob: S.All.once(S.All{Q.Aft(t, xs, ys), ss, ck}),
  +ri: Qc.Right(1n+j, ps, sl), ev: Qu.Env(g, 1n+j, r, wd, w0, u), go: Qu.Goes(g, 1n+j, sl, s, e, nx, vu, u, e0), tk: Qu.Took(g, 1n+j, S.Cells{m, shown, notes, sl}, ps, id, es, N.Other(r), u, us, ds, v, xv, y, w),
  +body: Al.Body.but(Some{i}, N.Turn{g, q, s0, r, e0, wd}, 1n+j, S.All{Qr.Bef(Con{t, xs}, id, o, fs, 1n+j, pt, es, ys), ss, ck}, S.Cells{m, shown, notes, sl}, u, G.Mode.many(), p, k, c), +reads: Al.Reads(N.Turn{g, q, s0, r, e0, wd}, 1n+j, w0, S.All{Qr.Bef(Con{t, xs}, id, o, fs, 1n+j, pt, es, ys), ss, ck}, S.Cells{m, shown, notes, sl}, u, G.Mode.many(), p, k, c),
  +ln: Re.Own.lane(N.Turn{g, q, s0, r, e0, wd}, g, e0, 2n+j, Qr.Bef(Con{t, xs}, id, o, fs, 1n+j, pt, es, ys), S.Said.ids(ss), S.Cells{m, shown, notes, sl}, u, p, k, c, j)) ->
    Gives.with(i, N.Turn{g, q, s0, r, e0, wd}, g, 1n+j, w0, t, xs, ys, id, ss, ck, u, w, Qr.Recs(id, es, N.Other(r), w), S.Cells{m, shown, notes, sl}, Ro2.Now(Qr.Recs(id, es, N.Other(r), w), S.Cells{m, shown, notes, sl}, 1n+j, s, e, nx)):
  match ev go tk:
    case Tuple{Tuple{+hw, Tuple{+h0, Tuple{+hr, +hl}}}, Tuple{Tuple{+ro, +sm}, Tuple{+ly, Tuple{+ws, +wh}}}} Tuple{Tuple{+of, Tuple{+en, Tuple{+pg, +ho}}}, Tuple{+had, Tuple{+vw, Tuple{+ec, +ep}}}} Tuple{Tuple{+tu, Tuple{+lf, Tuple{Tuple{+kp, +kb}, +th}}}, Tuple{+bt, Tuple{+ds1, +vd}}}:
      +two = N.Prog.two(g)
      +b = N.Other(r)
      +zs = {Con{t, xs} : Tasks()}
      +cs = {S.Cells{m, shown, notes, sl} : S.Cells}
      +vy = {Qon.view(1n+j, two, us, v, ds, xv, y, w, tu) : S.View.of(w, 1n+j, two, y)}
      +fa = {facts(Some{i}, g, q, s0, r, e0, wd, 1n+j, Qr.Bef(zs, id, o, fs, 1n+j, pt, es, ys), ss, ck, cs, u, G.Mode.many(), p, k, c, {==}, body) : Facts(g, q, Qr.Bef(zs, id, o, fs, 1n+j, pt, es, ys), ss, ck, cs, u)}
      +t0 = {N.Turn{g, q, s0, r, e0, wd} : N.Turn}
      +mv = {Qon.moves(g, 1n+j, zs, id, o, fs, pt, es, ys, ss, ck, cs, b, s, e, nx, vu, u, w, v, y, Qb.bank(r, hr), of, en, pg, ho, vw, ec, kp, vy, lf, has(g, q, 1n+j, zs, id, o, fs, pt, es, ys, ss, ck, cs, u, wh, fa), t0, Qon.still(g, q, s0, r, e0, wd, 1n+j, S.Tasks.owns(Qr.Bef(zs, id, o, fs, 1n+j, pt, es, ys)), cs, id, es, b, u, w, vu, v, y, Qb.bank(r, hr), hl, ro, vw, ep, kp, vy, lf)) : Rr2.Moves(g, 1n+j, Qr.Recs(id, es, b, w), Qz.Links(), S.All{Qr.Bef(zs, id, o, fs, 1n+j, pt, es, ys), ss, ck}, cs, s, e, nx, u, w, t0)}
      join(rest, ps, i, g, q, s0, r, e0, wd, j, w0, t, xs, ys, id, o, fs, pt, es, ss, ck, m, shown, notes, sl, s, e, nx, vu, u, us, ds, v, xv, y, w, p, k, c, ob, en, had, vw, ep, vy, lf, th, kp, bt, ds1, ri, kb, vd, hw, h0, hr, hl, ro, sm, ly, ws, wh, mv,
        Qu.laid(g, q, 1n+j, S.All{Qr.Bef(zs, id, o, fs, 1n+j, pt, es, ys), ss, ck}, ps, id, es, b, m, shown, notes, sl, s, e, nx, u, w, G.Mode.many(), hl, ro, ws, ri, Qu.counts.seen(g, 1n+j, s, e, nx, vu, u, vw, had), kb, t0, mv, state(g, q, Qr.Bef(zs, id, o, fs, 1n+j, pt, es, ys), ss, ck, cs, u, fa)), fa, body, reads, ln)

