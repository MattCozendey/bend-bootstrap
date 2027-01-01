# The state "off" when the work of a helper fails
# ===============================================
#
# In the turn of a helper the first lane can have begun the next epoch already, or have halted (Open.off.far of ./lanes_lane.bend). As the state "on" of ./lanes_quits_after.bend. The first lane says the epoch first, so for it this state does not open.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_sees.bend as Se
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_lane.bend as L
import ./lanes_end_facts.bend as Ef
import ./lanes_end_there.bend as Et
import ./lanes_own_law.bend as Ol
import ./lanes_fails_law.bend as Fa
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
import ./lanes_quits_busy.bend as Qy
import ./lanes_quits_done.bend as Qd
import ./lanes_quits_goes.bend as Qg
import ./lanes_quits_host.bend as Qh
import ./lanes_quits_on.bend as Qon
import ./lanes_quits_recs.bend as Qr
import ./lanes_quits_apart.bend as Qap
import ./lanes_fewer.bend as Fw2
import ./lanes_quits_drop.bend as Qv
import ./lanes_quits_saves.bend as Qs
import ./lanes_quits_state.bend as Q
import ./lanes_quits_task.bend as Qt
import ./lanes_quits_turn.bend as Qu
import ./lanes_quits_went.bend as Qw
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice.bend as Sc
import ./lanes_apart.bend as Ap
import ./lanes_first_step.bend as Fz
import ./lanes_fewer_state.bend as Fs
import ./lanes_joins_off.bend as Jo
import ./lanes_lane_call.bend as Lc
import ./lanes_quits_after.bend as Qa
import ./lanes_quits_left.bend as Qg2
import ./lanes_quits_slot.bend as Qsl
import ./lanes_quits_room.bend as Qo
import ./lanes_quits_zones.bend as Qz
import ./lanes_rest_off.bend as Ro
import ./lanes_rest_told_only.bend as To
import ./lanes_room_state.bend as Rs
import ./lanes_noted_left.bend as Nl
import ./lanes_jumps.bend as J
import ./lanes_all_lists.bend as Ls2
import ./lanes_rest_real.bend as Rr
import ./lanes_saved.bend as Sa
import ./lanes_quits_notes.bend as Qn
import ./lanes_turn_keeps.bend as Tk
import ./lanes_links.bend as Ln
import ./lanes_fail_writes.bend as Fw
import ./lanes_failed.bend as Fd
import ../../Machine/proofs/group.bend as Sl
import ./lanes_quits_cells.bend as Qc
import ./lanes_quits_pair.bend as Qpr
import ./lanes_quits_thin.bend as Qth
import ./lanes_quits_wide.bend as Wi
import ./lanes_rest_held.bend as Hd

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

# The room of the helper, without the memory of the first lane
# ------------------------------------------------------------

def Goes(+g: N.Prog, +j: Nat, +ss: Lanes(), +s: S.Space, +e: Nat, +nx: Nt.Wd, +vu: Mm.Buffers, +u: Mm.Buffers, +ep: U32) -> Data:
  Gc.And(Gc.And(Ap.Of(ss, 1n+j, s), Gc.And(Ro2.Ends(1n+j, s, e), Ro2.Holds(vu, e))), Gc.And(Qsl.Had(g, s, e, nx, vu), Gc.And(S.View.of(u, 1n+j, N.Prog.two(g), vu), Gc.And(S.Link.is(vu, N.Prog.two(g), G.At.echo(), 0), S.Link.is(vu, N.Prog.two(g), G.At.epoch(), ep)))))

def Got(+g: N.Prog, +j: Nat, +ss: Lanes(), +u: Mm.Buffers, +ep: U32) -> Data:
  Hp.Ex(Mm.Buffers, vu => Hp.Ex(S.Space, s => Hp.Ex(Nat, e => Hp.Ex(Nt.Wd, nx => Goes(g, j, ss, s, e, nx, vu, u, ep)))))

def put(+g: N.Prog, +j: Nat, +ss: Lanes(), +u: Mm.Buffers, +ep: U32, +vu: Mm.Buffers, +s: S.Space, of: Ap.Of(ss, 1n+j, s), vw: S.View.of(u, 1n+j, N.Prog.two(g), vu), ec: S.Link.is(vu, N.Prog.two(g), G.At.echo(), 0), en: S.Link.is(vu, N.Prog.two(g), G.At.epoch(), ep), h: Ro2.Moved(g, 1n+j, s, vu)) -> Got(g, j, ss, u, ep):
  match h:
    case Tuple{+e, Tuple{+nx, Tuple{Tuple{a, Tuple{_, b}}, c}}}:
      (vu, (s, (e, (nx, ((of, (a, b)), (c, (vw, (ec, en))))))))

# what the state says of the cells and the records
def Has(+g: N.Prog, +a: S.All, +cs: S.Cells, +u: Mm.Buffers) -> Data:
  Gc.And(Gc.And(S.Cells.fine(N.Prog.layout(g), cs), N.Cells.real(N.Prog.layout(g), u, cs)), Gc.And(Gc.And(N.Spaces.order(N.Cells.lanes(cs), N.Prog.layout(g)), N.Spaces.few(N.Cells.lanes(cs))), Gc.And(Gc.And(S.All.once(a), N.Noted(N.Numbers(a), N.Cells.notes(cs))), N.Records.quiet(S.Tasks.wants(N.All.tasks(a)), S.Said.ids(N.All.said(a)), u))))

def got(room: Ro2.Room.law(), +g: N.Prog, +q: Ss.Fix, +ep: U32, +j: Nat, +o: S.Own, +c: Ss.Call, +es: Es(), +said: List<&2, Nat>, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, st: Has(g, a, cs, u), h: N.Task.goes.far(None{}, g, ep, said, cs, u, Rt.Work(o, 1n+j, c, es))) -> Got(g, j, N.Cells.lanes(cs), u, ep):
  match st h:
    case Tuple{Tuple{fi, re}, Tuple{Tuple{ord, _}, _}} Tuple{_, Tuple{+v, Tuple{+vw, Tuple{en, Tuple{Tuple{_, Tuple{+ec, _}}, Tuple{+s, Tuple{+of, go}}}}}}}:
      put(g, j, N.Cells.lanes(cs), u, ep, v, s, of, vw, ec, en, room(g)(q)(None{})(1n+j)(o)(c)(es)(cs)(s)(u)(v)(0)(None{})(fi)(ord)(re)(Unit{})(vw)(of)(Rt.far(None{}, g, 1n+j, o, c, es, cs, s, v, go)))

def has(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +a: S.All, +u: Mm.Buffers, +cs: S.Cells, +p: U32, +k: U32, +c: U32, h: N.Others.now(N.Turn{g, q, s, r, e, wd}, 1n+l, a, S.Tasks.rest(N.All.tasks(a)), cs, u, p, k, c)) -> Has(g, a, cs, u):
  match h:
    case Tuple{Tuple{Tuple{f, Tuple{re, _}}, Tuple{Tuple{o, w}, on}}, Tuple{_, Tuple{_, Tuple{Tuple{Tuple{rq, n}, _}, _}}}}:
      ((f, re), ((o, w), ((on, n), rq)))

# The step of the cells
# ---------------------

def Moves(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +a: S.All, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +t: N.Turn) -> Data:
  Gc.And(Re.Recs.now(rs, cs, u, w), Gc.And(Al.Recs.right(rs, l, a, u, t, w), Re.Memory.fits(u)))

def once.of(+g: N.Prog, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, h: Has(g, a, cs, u)) -> Gc.And(S.All.once(a), N.Noted(N.Numbers(a), N.Cells.notes(cs))):
  match h:
    case Tuple{_, Tuple{_, Tuple{x, _}}}:
      x

def quiet.of(+g: N.Prog, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, h: Has(g, a, cs, u)) -> N.Records.quiet(S.Tasks.wants(N.All.tasks(a)), S.Said.ids(N.All.said(a)), u):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, x}}}:
      x

def cells.of(+g: N.Prog, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, h: Has(g, a, cs, u)) -> Gc.And(S.Cells.fine(N.Prog.layout(g), cs), N.Cells.real(N.Prog.layout(g), u, cs)):
  match h:
    case Tuple{x, _}:
      x

def told(+g: N.Prog, +l: Nat, +zs: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +p: S.Point, +es: Es(), +ys: Tasks(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +u: Mm.Buffers, +h: Has(g, S.All{Qr.Bef(zs, id, o, fs, l, p, es, ys), ss, ck}, cs, u)) -> Qd.Told(N.Prog.layout(g), cs, id, es, u):
  +a = {S.All{Qr.Bef(zs, id, o, fs, l, p, es, ys), ss, ck} : S.All}
  +n = {Lo.snd(S.All.once(a), N.Noted(N.Numbers(a), N.Cells.notes(cs)), once.of(g, a, cs, u, h)) : N.Noted(N.Numbers(a), N.Cells.notes(cs))}
  (Lo.snd(S.Cells.fine(N.Prog.layout(g), cs), N.Cells.real(N.Prog.layout(g), u, cs), cells.of(g, a, cs, u, h)),
    (Q.noted(zs, ys, id, o, fs, l, p, es, ss, ck, N.Cells.notes(cs), n), Qb.noted.wants(Qr.Bef(zs, id, o, fs, l, p, es, ys), ss, ck, S.Entries.ids(es), N.Cells.notes(cs), Qb.own.wants(zs, id, o, fs, l, p, es, ys), n)))

def now(+g: N.Prog, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +id: Nat, +es: Es(), +b: U32, +sz: {W.Size(w, 1) == W.Size(u, 1) : Maybe<&2, U32>}, +wh: M.Whole(u, 1), +hb: Qn.Bank(b), +mn: S.Note.is(w, id, U32.add(2, J.Other(b)), 3), h: Qd.Told(N.Prog.layout(g), cs, id, es, u)) -> Re.Recs.now(Qr.Recs(id, es, b, w), cs, u, w):
  match h:
    case Tuple{re, Tuple{a, n}}:
      Qr.now(N.Prog.layout(g), cs, u, w, id, es, b, sz, re, wh, hb, a, n, mn)

def moves(+g: N.Prog, +l: Nat, +zs: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +p: S.Point, +es: Es(), +ys: Tasks(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +b: U32, +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +y: Mm.Buffers, +hb: Qn.Bank(b), +wh: M.Whole(u, 1), +kp: Sa.Keeps(Qz.Zones(g, l, cs, id, es, b, w), u, w),
  +vy: S.View.of(w, l, N.Prog.two(g), y), +lf: Sw2.Left(Sw2.Calm(N.Prog.two(g)), v, y, N.Prog.two(g), id, es, b), +h: Has(g, S.All{Qr.Bef(zs, id, o, fs, l, p, es, ys), ss, ck}, cs, u), +t: N.Turn, +fo: N.Fresh.one(t, 1n+l, S.Tasks.owns(Qr.Bef(zs, id, o, fs, l, p, es, ys)), w, id), +ap: Qap.Apart(S.Entries.ids(es), S.Tasks.wants(Qr.Bef(zs, id, o, fs, l, p, Nil{}, ys)))) -> Moves(g, l, Qr.Recs(id, es, b, w), S.All{Qr.Bef(zs, id, o, fs, l, p, Nil{}, ys), ss, ck}, cs, u, w, t):
  +a = {S.All{Qr.Bef(zs, id, o, fs, l, p, es, ys), ss, ck} : S.All}
  +two = N.Prog.two(g)
  +ow = {Q.once.owns(a, Lo.fst(S.All.once(a), N.Noted(N.Numbers(a), N.Cells.notes(cs)), once.of(g, a, cs, u, h))) : Ls2.Once(Ls2.On(S.Tasks.owns(Qr.Bef(zs, id, o, fs, l, p, es, ys)), S.Said.ids(ss)))}
  +sz = {Rr.size.keeps(Qz.Zones(g, l, cs, id, es, b, w), u, w, 1, kp, {==}) : {W.Size(w, 1) == W.Size(u, 1) : Maybe<&2, U32>}}
  (now(g, cs, u, w, id, es, b, sz, wh, hb, Qon.said(l, two, y, w, id, U32.add(2, J.Other(b)), 3, vy, Qon.last(Sw2.Calm(two), v, y, two, id, es, b, lf)), told(g, l, zs, id, o, fs, p, es, ys, ss, ck, cs, u, h)),
    (Qr.rights(zs, id, o, fs, l, p, es, ys, ss, ck, b, w, u, hb, ow, Qb.said.none(zs, id, o, fs, l, p, es, ys, S.Said.ids(ss), ow), quiet.of(g, a, cs, u, h), t, fo, ap), Qon.fits(u, Nl.pages(u, wh))))

# The state without the entries of the lane
# ------------------------------------------

def zero(+g: N.Prog, +t: S.Task, +xs: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +p: S.Point, +es: Es(), +ys: Tasks(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +u: Mm.Buffers, h: Has(g, S.All{Qr.Bef(Con{t, xs}, id, o, fs, l, p, es, ys), ss, ck}, cs, u)) -> Has(g, S.All{Qr.Bef(Con{t, xs}, id, o, fs, l, p, Nil{}, ys), ss, ck}, cs, u):
  match h:
    case Tuple{a, Tuple{b, Tuple{Tuple{+on, n}, rq}}}:
      +zs = {Con{t, xs} : Tasks()}
      (a, (b, ((Qap.once(t, xs, id, o, fs, l, p, es, ys, ss, ck, on), Fw2.noted(N.Numbers(S.All{Qr.Bef(zs, id, o, fs, l, p, Nil{}, ys), ss, ck}), N.Numbers(S.All{Qr.Bef(zs, id, o, fs, l, p, es, ys), ss, ck}), N.Cells.notes(cs), Qap.numbers(zs, id, o, fs, l, p, es, ys, ss, ck), n)),
        Fw2.quiet(S.Tasks.wants(Qr.Bef(zs, id, o, fs, l, p, Nil{}, ys)), S.Tasks.wants(Qr.Bef(zs, id, o, fs, l, p, es, ys)), S.Said.ids(ss), u, Qap.few(zs, id, o, fs, l, p, es, ys), rq))))

def zero.off(+i: Fs.Far(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +j: Nat, +w0: Nat, +t: S.Task, +xs: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +p: S.Point, +es: Es(), +ys: Tasks(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +u: Mm.Buffers, +p0: U32, +k: U32, +c: U32, +on: S.All.once(S.All{Qr.Bef(Con{t, xs}, id, o, fs, 1n+j, p, es, ys), ss, ck}),
  h: Fs.But.off(i, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, S.All{Qr.Bef(Con{t, xs}, id, o, fs, 1n+j, p, es, ys), ss, ck}, cs, u, p0, k, c)) -> Fs.But.off(i, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, S.All{Qr.Bef(Con{t, xs}, id, o, fs, 1n+j, p, Nil{}, ys), ss, ck}, cs, u, p0, k, c):
  Qv.off(i, g, q, s, r, e, wd, j, w0, t, Qr.Bef(xs, id, o, fs, 1n+j, p, es, ys), Qr.Bef(xs, id, o, fs, 1n+j, p, Nil{}, ys), ss, ck, cs, u, p0, k, c, Qap.less(t, xs, id, o, fs, 1n+j, p, es, ys, ss, ck, G.Mode.none(), Q.done.zero(t, Qr.Bef(xs, id, o, fs, 1n+j, p, es, ys)), on), Qap.buts(xs, id, o, fs, 1n+j, p, es, ys), h)

# The state before, without the task of the lane, and the lane
# ------------------------------------------------------------

def Env(+g: N.Prog, +j: Nat, +r: U32, +wd: Nat, +w0: Nat, +u: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Gc.Le(wd, 64n), Gc.And(Gc.Le(w0, 64n), Gc.And(S.Yes(U32.is_lt(r, 2)), Gc.Le(2n+j, 64n)))), Gc.And(Gc.And(Re.Room(N.Prog.two(g)), Sw.Small(N.Prog.two(g))), Gc.And(Gc.Le(S.Watch.words(), Rl.Layout.start(N.Prog.layout(g))), M.Whole(u, 1))))

# the cells and the other lanes behind the save
def rested(off: Ro.Off.law(), +i: N.Far, +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +j: Nat, +w0: Nat, +a: S.All, +rs: Re.Recs(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +sl: Lanes(), +s: S.Space, +e: Nat, +nx: Nt.Wd, +u: Mm.Buffers, +w: Mm.Buffers, +vu: Mm.Buffers, +cx: Ss.Call, +p: U32, +k: U32, +c: U32,
  +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +of: Ap.Of(sl, 1n+j, s), +en: Ro2.Ends(1n+j, s, e), +vw: S.View.of(u, 1n+j, N.Prog.two(g), vu), +ov: Re.Echo.right(g, 1n+j, Qz.Links(), S.Tasks.owns(N.All.tasks(a)), u, w), +sz: {W.Size(w, 1) == W.Size(u, 1) : Maybe<&2, U32>}, mv: Moves(g, 1n+j, rs, a, S.Cells{m, shown, notes, sl}, u, w, N.Turn{g, q, s0, r, e0, wd}),
  +ha: Has(g, a, S.Cells{m, shown, notes, sl}, u), +st: Re.Step(g, 1n+j, rs, Qz.Links(), Nil{}, S.Cells{m, shown, notes, sl}, Ro2.Now(rs, S.Cells{m, shown, notes, sl}, 1n+j, s, e, nx), u, w), +bf: Fs.But.off(Some{i}, N.Turn{g, q, s0, r, e0, wd}, 1n+j, w0, a, S.Cells{m, shown, notes, sl}, u, p, k, c)) ->
    Fs.But.off(Some{i}, N.Turn{g, q, s0, r, e0, wd}, 1n+j, w0, a, Ro2.Now(rs, S.Cells{m, shown, notes, sl}, 1n+j, s, e, nx), w, p, k, c):
  match mv:
    case Tuple{+rn, Tuple{rr, +mf}}:
      +cs = {S.Cells{m, shown, notes, sl} : S.Cells}
      +c2 = {Ro2.Now(rs, cs, 1n+j, s, e, nx) : S.Cells}
      +mz = {S.Puts.on(Ro2.Zeros(Ro2.First(s)), m) : H.Mem()}
      +re = {Lo.snd(S.Cells.fine(N.Prog.layout(g), cs), N.Cells.real(N.Prog.layout(g), u, cs), cells.of(g, a, cs, u, ha)) : N.Cells.real(N.Prog.layout(g), u, cs)}
      +on = {once.of(g, a, cs, u, ha) : Gc.And(S.All.once(a), N.Noted(N.Numbers(a), notes))}
      +oc = {Lo.fst(S.All.once(a), N.Noted(N.Numbers(a), notes), on) : S.All.once(a)}
      +no = {Lo.snd(S.All.once(a), N.Noted(N.Numbers(a), notes), on) : N.Noted(N.Numbers(a), notes)}
      off(Some{i})(g)(q)(s0)(r)(e0)(wd)(j)(rs)(Qz.Links())(Nil{})(cs)(c2)(u)(w)(a)(w0)(p)(k)(c)(hw)(h0)(hr)(st)(Qon.miss())(ov)(rr)(Rr2.ids(a, cs, no))(Rr2.ids(a, c2, no))(
        Rr2.told(g, rs, m, shown, notes, sl, 1n+j, s, e, nx, u, w, sz, To.new(g, rs, S.Cells{mz, shown, notes, sl}, u, w, sz, re, Rr2.recs.mem(rs, m, mz, shown, notes, sl, u, w, rn), Fz.fits.of(u, w, sz, mf))))(
        (Some{cx}, Rs.grows.lane(1n+j, g, q, rs, m, shown, notes, sl, s, e, nx, Some{cx}, of, en, (cx, {==}))))(Inl{{==}})(Inl{{==}})(oc)(bf)

def stepped(+g: N.Prog, +j: Nat, +a: S.All, +ps: Wi.Ps(), +id: Nat, +es: Es(), +b: U32, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +sl: Lanes(), +s: S.Space, +e: Nat, +nx: Nt.Wd, +u: Mm.Buffers, +w: Mm.Buffers, +hl: Gc.Le(2n+j, 64n), +ro: Re.Room(N.Prog.two(g)), +ws: Gc.Le(S.Watch.words(), Rl.Layout.start(N.Prog.layout(g))), +of: Ap.Of(sl, 1n+j, s), +en: Ro2.Ends(1n+j, s, e), +ho: Ro2.Holds(u, e),
  +ri: Qc.Right(1n+j, ps, sl), +co: Ro2.Counts(N.Prog.nums(g), u, s), +kp: Sa.Keeps(Qz.Zones(g, 1n+j, S.Cells{m, shown, notes, sl}, id, es, b, w), u, w), +kb: Sa.Keeps(Qz.Plus(g, 1n+j, Qo.Bare(m, shown, notes), id, es, b, w, ps), u, w), +t: N.Turn, mv: Moves(g, 1n+j, Qr.Recs(id, es, b, w), a, S.Cells{m, shown, notes, sl}, u, w, t), ha: Has(g, a, S.Cells{m, shown, notes, sl}, u)) -> Qu.Laid(g, 1n+j, Qr.Recs(id, es, b, w), m, shown, notes, sl, s, e, nx, u, w):
  match mv ha:
    case Tuple{+rn, Tuple{_, +mf}} Tuple{Tuple{+h, +re}, Tuple{Tuple{+od, +fw}, _}}:
      +cw = {Qc.counts(g, 1n+j, id, es, b, m, shown, notes, sl, s, w, ps, u, w, ws, of, h, Hd.parts(g, m, shown, notes, sl, u, h, re), rn, kb, ri, co) : Ro2.Counts(N.Prog.nums(g), w, s)}
      (((ws, (hl, ro)), (of, (h, (re, (rn, cw))))), Rr2.step(g, Qr.Recs(id, es, b, w), Qz.Links(), m, shown, notes, sl, 1n+j, s, e, nx, u, w, hl, ro, ws, of, en, ho, kp, Qz.fine(), rn, mf, h, re, od, fw))

# Open.off.far behind the save, and what the host reads
def Gives(+i: N.Far, +t0: N.Turn, +g: N.Prog, +j: Nat, +w0: Nat, +t: S.Task, +xs: Tasks(), +ys: Tasks(), +id: Nat, +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(L.Open.off.far(Some{i}, t0, 1n+j, w0, S.All{Q.Aft(t, xs, ys), ss, ck}, w), Qw.Left(N.Prog.two(g), id, S.Tasks.wants(Gu.Now(t, xs, ys)), u, w))

# the cells behind it. rs: the records that it wrote
def Cells(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +cs: S.Cells, +ds: S.Cells) -> Data:
  Gc.And(Re.Cells.step(N.Prog.layout(g), l, rs, Nil{}, cs, ds), {Se.Cells.shown(ds) == Se.Cells.shown(cs) : List<&2, Gc.Spot>})

def cells(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +sl: Lanes(), +s: S.Space, +e: Nat, +nx: Nt.Wd, +u: Mm.Buffers, +w: Mm.Buffers, h: Re.Step(g, l, rs, ls, Nil{}, S.Cells{m, shown, notes, sl}, Ro2.Now(rs, S.Cells{m, shown, notes, sl}, l, s, e, nx), u, w)) -> Cells(g, l, rs, S.Cells{m, shown, notes, sl}, Ro2.Now(rs, S.Cells{m, shown, notes, sl}, l, s, e, nx)):
  match h:
    case Tuple{_, Tuple{_, Tuple{+st, _}}}:
      (st, {==})

def Gives.with(+i: N.Far, +t0: N.Turn, +g: N.Prog, +j: Nat, +w0: Nat, +t: S.Task, +xs: Tasks(), +ys: Tasks(), +id: Nat, +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +u: Mm.Buffers, +w: Mm.Buffers, +rs: Re.Recs(), +cs: S.Cells, +ds: S.Cells) -> Data:
  Gc.And(Lc.Off.with(Some{i}, t0, 1n+j, w0, S.All{Q.Aft(t, xs, ys), ss, ck}, w, ds), Gc.And(Qw.Left(N.Prog.two(g), id, S.Tasks.wants(Gu.Now(t, xs, ys)), u, w), Cells(g, 1n+j, rs, cs, ds)))

def join.with(off: Ro.Off.law(), +ps: Wi.Ps(), +i: N.Far, +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +j: Nat, +w0: Nat, +t: S.Task, +xs: Tasks(), +ys: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +cx: Ss.Call, +es: Es(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +sl: Lanes(), +s: S.Space, +e: Nat, +nx: Nt.Wd,
  +vu: Mm.Buffers, +u: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +v: Mm.Buffers, +xv: Vs(), +y: Mm.Buffers, +w: Mm.Buffers, +p: U32, +k: U32, +c: U32, +ob: S.All.once(S.All{Q.Aft(t, xs, ys), ss, ck}),
  +ri: Qc.Right(1n+j, ps, sl), ev: Env(g, j, r, wd, w0, u), go: Goes(g, j, sl, s, e, nx, vu, u, e0), tk: Qu.Took(g, 1n+j, S.Cells{m, shown, notes, sl}, ps, id, es, N.Other(r), u, us, ds, v, xv, y, w),
  +ha: Has(g, S.All{Qr.Bef(Con{t, xs}, id, o, fs, 1n+j, S.Point.call{cx}, es, ys), ss, ck}, S.Cells{m, shown, notes, sl}, u),
  +bf: Fs.But.off(Some{i}, N.Turn{g, q, s0, r, e0, wd}, 1n+j, w0, S.All{Qr.Bef(Con{t, xs}, id, o, fs, 1n+j, S.Point.call{cx}, es, ys), ss, ck}, S.Cells{m, shown, notes, sl}, u, p, k, c),
  +la: Re.Own.lane(N.Turn{g, q, s0, r, e0, wd}, g, e0, 2n+j, Qr.Bef(Con{t, xs}, id, o, fs, 1n+j, S.Point.call{cx}, es, ys), S.Said.ids(ss), S.Cells{m, shown, notes, sl}, u, p, k, c, j)) ->
    Gives.with(i, N.Turn{g, q, s0, r, e0, wd}, g, j, w0, t, xs, ys, id, ss, ck, u, w, Qr.Recs(id, es, N.Other(r), w), S.Cells{m, shown, notes, sl}, Ro2.Now(Qr.Recs(id, es, N.Other(r), w), S.Cells{m, shown, notes, sl}, 1n+j, s, e, nx)):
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
      +vy = {Qon.view(l, two, us, v, ds, xv, y, w, tu) : S.View.of(w, l, two, y)}
      +hb = {Qb.bank(r, hr) : Qn.Bank(b)}
      +t0 = {N.Turn{g, q, s0, r, e0, wd} : N.Turn}
      +on = {once.of(g, a, cs, u, ha) : Gc.And(S.All.once(a), N.Noted(N.Numbers(a), notes))}
      +oa = {Lo.fst(S.All.once(a), N.Noted(N.Numbers(a), notes), on) : S.All.once(a)}
      +a0 = {S.All{Qr.Bef(zs, id, o, fs, l, pt, Nil{}, ys), ss, ck} : S.All}
      +oz = {Qap.once(t, xs, id, o, fs, l, pt, es, ys, ss, ck, oa) : S.All.once(a0)}
      +h0a = {zero(g, t, xs, id, o, fs, l, pt, es, ys, ss, ck, cs, u, ha) : Has(g, a0, cs, u)}
      +mv = {moves(g, l, zs, id, o, fs, pt, es, ys, ss, ck, cs, b, u, w, v, y, hb, wh, kp, vy, lf, ha, t0, Qon.still(g, q, s0, r, e0, wd, l, S.Tasks.owns(Qr.Bef(zs, id, o, fs, l, pt, es, ys)), cs, id, es, b, u, w, vu, v, y, hb, hl, ro, vw, ep, kp, vy, lf), Qap.apart.all(zs, id, o, fs, l, pt, es, ys, ss, ck, oa)) : Moves(g, l, rs, a0, cs, u, w, t0)}
      +lt = {stepped(g, j, a0, ps, id, es, b, m, shown, notes, sl, s, e, nx, u, w, hl, ro, ws, of, en, Qon.holds(vu, u, e, Qon.size.view(l, two, vu, u, vw), ho), ri, Qu.counts.seen(g, l, s, e, nx, vu, u, vw, had), kp, kb, t0, mv, h0a) : Qu.Laid(g, l, rs, m, shown, notes, sl, s, e, nx, u, w)}
      +lq = {Lo.fst(Qsl.Laid(g, l, rs, m, shown, notes, sl, s, u, w), Re.Step(g, l, rs, Qz.Links(), Nil{}, cs, Ro2.Now(rs, cs, l, s, e, nx), u, w), lt) : Qsl.Laid(g, l, rs, m, shown, notes, sl, s, u, w)}
      +st = {Lo.snd(Qsl.Laid(g, l, rs, m, shown, notes, sl, s, u, w), Re.Step(g, l, rs, Qz.Links(), Nil{}, cs, Ro2.Now(rs, cs, l, s, e, nx), u, w), lt) : Re.Step(g, l, rs, Qz.Links(), Nil{}, cs, Ro2.Now(rs, cs, l, s, e, nx), u, w)}
      +sz = {Rr.size.keeps(Qz.Zones(g, l, cs, id, es, b, w), u, w, 1, kp, {==}) : {W.Size(w, 1) == W.Size(u, 1) : Maybe<&2, U32>}}
      +no = {Lo.snd(S.All.once(a), N.Noted(N.Numbers(a), notes), on) : N.Noted(N.Numbers(a), notes)}
      +fr = {cells.of(g, a, cs, u, ha) : Gc.And(S.Cells.fine(N.Prog.layout(g), cs), N.Cells.real(N.Prog.layout(g), u, cs))}
      (Q.quits.off.with(Some{i}, g, q, s0, r, e0, wd, j, w0, t, xs, ys, id, o, fs, pt, Nil{}, ss, ck, Ro2.Now(rs, cs, l, s, e, nx), w, p, k, c, oz, ob, hr, Qr.back(b, w, id, hb, Qon.said(l, two, y, w, id, U32.add(2, J.Other(b)), 3, vy, Qon.last(Sw2.Calm(two), v, y, two, id, es, b, lf))),
          Qsl.other(g, ps, j, rs, m, shown, notes, sl, s, e, nx, N.Turn{g, q, s0, r, e0, wd}, 2n+j, e0, id, es, b, Qr.Bef(zs, id, o, fs, l, pt, es, ys), S.Said.ids(ss), u, ds, w, vu, v, y, p, k, c, en, sm, vw, vd, vy, th, lf, bt, ep, had, lq, la),
          rested(off, i, g, q, s0, r, e0, wd, j, w0, a0, rs, m, shown, notes, sl, s, e, nx, u, w, vu, cx, p, k, c, hw, h0, hr, of, en, vw, Qon.owes(g, l, zs, id, o, fs, pt, es, ys, b, vu, u, w, v, y, hb, vw, ec, vy, lf), sz, mv, h0a, st, zero.off(Some{i}, g, q, s0, r, e0, wd, j, w0, t, xs, id, o, fs, pt, es, ys, ss, ck, cs, u, p, k, c, oa, bf))),
        (Qg2.left(g, l, ps, rs, S.Tasks.wants(Gu.Now(t, xs, ys)), m, shown, notes, sl, es, id, b, u, v, y, w, hb, Lo.fst(S.Cells.fine(N.Prog.layout(g), cs), N.Cells.real(N.Prog.layout(g), u, cs), fr), Lo.snd(S.Cells.fine(N.Prog.layout(g), cs), N.Cells.real(N.Prog.layout(g), u, cs), fr), wh,
          Qb.noted.wants(Qr.Bef(zs, id, o, fs, l, pt, es, ys), ss, ck, S.Entries.ids(es), notes, Qb.own.wants(zs, id, o, fs, l, pt, es, ys), no), Qb.left.noted(t, xs, id, o, fs, l, pt, es, ys, ss, ck, notes, no), ro,
          Qg2.losts(S.Tasks.wants(Gu.Now(t, xs, ys)), g, l, ps, m, shown, notes, sl, u, ds, v, Lo.fst(S.Cells.fine(N.Prog.layout(g), cs), N.Cells.real(N.Prog.layout(g), u, cs), fr),
            Hd.parts(g, m, shown, notes, sl, u, Lo.fst(S.Cells.fine(N.Prog.layout(g), cs), N.Cells.real(N.Prog.layout(g), u, cs), fr), Lo.snd(S.Cells.fine(N.Prog.layout(g), cs), N.Cells.real(N.Prog.layout(g), u, cs), fr)), ri, ds1,
            Tk.same.one(v, ds, Tk.shared.at(v, ds, Ln.Start(l, two), Sl.Slice.size(two), vd)), Qb.left.noted(t, xs, id, o, fs, l, pt, es, ys, ss, ck, notes, no)), Tk.same.one(y, w, Tk.shared.at(y, w, Ln.Start(l, two), Sl.Slice.size(two), vy)), lf, kp, th), cells(g, l, rs, Qz.Links(), m, shown, notes, sl, s, e, nx, u, w, st)))

def forget(+i: N.Far, +t0: N.Turn, +g: N.Prog, +j: Nat, +w0: Nat, +t: S.Task, +xs: Tasks(), +ys: Tasks(), +id: Nat, +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +u: Mm.Buffers, +w: Mm.Buffers, +rs: Re.Recs(), +cs: S.Cells, +ds: S.Cells, h: Gives.with(i, t0, g, j, w0, t, xs, ys, id, ss, ck, u, w, rs, cs, ds)) -> Gives(i, t0, g, j, w0, t, xs, ys, id, ss, ck, u, w):
  match t0 h:
    case N.Turn{_, _, _, _, _, _} Tuple{+o, Tuple{+x, _}}:
      ((ds, o), x)

def join(off: Ro.Off.law(), +ps: Wi.Ps(), +i: N.Far, +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +j: Nat, +w0: Nat, +t: S.Task, +xs: Tasks(), +ys: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +cx: Ss.Call, +es: Es(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +sl: Lanes(), +s: S.Space, +e: Nat, +nx: Nt.Wd,
  +vu: Mm.Buffers, +u: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +v: Mm.Buffers, +xv: Vs(), +y: Mm.Buffers, +w: Mm.Buffers, +p: U32, +k: U32, +c: U32, +ob: S.All.once(S.All{Q.Aft(t, xs, ys), ss, ck}),
  +ri: Qc.Right(1n+j, ps, sl), ev: Env(g, j, r, wd, w0, u), go: Goes(g, j, sl, s, e, nx, vu, u, e0), tk: Qu.Took(g, 1n+j, S.Cells{m, shown, notes, sl}, ps, id, es, N.Other(r), u, us, ds, v, xv, y, w),
  +ha: Has(g, S.All{Qr.Bef(Con{t, xs}, id, o, fs, 1n+j, S.Point.call{cx}, es, ys), ss, ck}, S.Cells{m, shown, notes, sl}, u),
  +bf: Fs.But.off(Some{i}, N.Turn{g, q, s0, r, e0, wd}, 1n+j, w0, S.All{Qr.Bef(Con{t, xs}, id, o, fs, 1n+j, S.Point.call{cx}, es, ys), ss, ck}, S.Cells{m, shown, notes, sl}, u, p, k, c),
  +la: Re.Own.lane(N.Turn{g, q, s0, r, e0, wd}, g, e0, 2n+j, Qr.Bef(Con{t, xs}, id, o, fs, 1n+j, S.Point.call{cx}, es, ys), S.Said.ids(ss), S.Cells{m, shown, notes, sl}, u, p, k, c, j)) ->
    Gives(i, N.Turn{g, q, s0, r, e0, wd}, g, j, w0, t, xs, ys, id, ss, ck, u, w):
  forget(i, N.Turn{g, q, s0, r, e0, wd}, g, j, w0, t, xs, ys, id, ss, ck, u, w, Qr.Recs(id, es, N.Other(r), w), S.Cells{m, shown, notes, sl}, Ro2.Now(Qr.Recs(id, es, N.Other(r), w), S.Cells{m, shown, notes, sl}, 1n+j, s, e, nx), join.with(off, ps, i, g, q, s0, r, e0, wd, j, w0, t, xs, ys, id, o, fs, cx, es, ss, ck, m, shown, notes, sl, s, e, nx, vu, u, us, ds, v, xv, y, w, p, k, c, ob, ri, ev, go, tk, ha, bf, la))

# The task of the lane
# --------------------

def Nils(ts: Tasks()) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{_, _}:
      Empty

def cut.head(-P: Type, +x: S.Task, +ys: Tasks(), e: {Nil{} == Con{x, ys} : Tasks()}) -> P:
  Empty.absurd(P, (%e : Nils(_); Unit{}))

def cut.none(-P: Type, xs: Tasks(), +w: S.Task, +ys: Tasks(), e: {Nil{} == List.append(&2, S.Task, xs, Con{w, ys}) : Tasks()}) -> P:
  match xs e:
    case Nil{} +e:
      cut.head(P, w, ys, e)
    case Con{+x, +xs2} +e:
      cut.head(P, x, List.append(&2, S.Task, xs2, Con{w, ys}), e)

def cut.rest(+g: N.Prog, +e: U32, +l: Nat, +said: List<&2, Nat>, +cs: S.Cells, +u: Mm.Buffers, ts: Tasks(), h: Rt.Hit(None{}, g, e, l, said, cs, u, S.Tasks.rest(ts))) -> Qg.Cut(None{}, g, e, l, said, cs, u, ts):
  match ts h:
    case Nil{} Tuple{xs, Tuple{+ys, Tuple{+o, Tuple{+c, Tuple{+es, Tuple{e0, _}}}}}}:
      cut.none(Qg.Cut(None{}, g, e, l, said, cs, u, Nil{}), xs, Rt.Work(o, l, c, es), ys, e0)
    case Con{+t, +us} Tuple{+xs, Tuple{+ys, Tuple{+o, Tuple{+c, Tuple{+es, Tuple{+e0, go}}}}}}:
      (t, (xs, (ys, (o, (c, (es, (Equal.cong(Tasks(), Tasks(), z => Con{t, z}, us, List.append(&2, S.Task, xs, Con{Rt.Work(o, l, c, es), ys}), e0), go)))))))

# The join with the pass
# ----------------------

def envs(+g: N.Prog, +j: Nat, +r: U32, +wd: Nat, +w0: Nat, +u: Mm.Buffers, +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), ld: Qa.Loads(g), sz: Qa.Sized(1n+j, N.Prog.two(g), u)) -> Env(g, j, r, wd, w0, u):
  match ld sz:
    case Tuple{_, ws} Tuple{hl, Tuple{+ro, Tuple{_, wh}}}:
      ((hw, (h0, (hr, hl))), ((ro, Td.small(N.Prog.two(g), ro)), (ws, wh)))

def put.in(+ps: Wi.Ps(), +i: N.Far, +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +j: Nat, +w0: Nat, +t: S.Task, +xs: Tasks(), +zs: Tasks(), +id: Nat, +es: Es(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +v: Mm.Buffers, +us: Vs(), +y: Mm.Buffers, +w: Mm.Buffers, +hl: Gc.Le(2n+j, 64n), +ro: Re.Room(N.Prog.two(g)),
  +tk: Qu.Took(g, 1n+j, cs, ps, id, es, N.Other(r), u, ys, ds, v, us, y, w), ho: Qh.Rest(N.Turn{g, q, s0, r, e0, wd}, 1n+j, w0, u), gi: Gives(i, N.Turn{g, q, s0, r, e0, wd}, g, j, w0, t, xs, zs, id, ss, ck, u, w)) ->
  Gc.And(Qa.Saves(1n+j, ys, ds, us, w), Qa.Ends(i, N.Turn{g, q, s0, r, e0, wd}, N.Prog.two(g), 1n+j, w0, t, xs, zs, id, ss, ck, u, w)):
  match gi:
    case Tuple{op, lf}:
      +l = {1n+j : Nat}
      +rs = {Qr.Recs(id, es, N.Other(r), w) : Re.Recs()}
      +ks = {Qth.Ls(ps, Sw2.Notes(es, N.Other(r), id)) : Vs()}
      +wr = {Qa.wrote(g, l, cs, ps, id, es, N.Other(r), u, ys, ds, v, us, y, w, hl, ro, tk) : Gc.And(Qa.Saves(l, ys, ds, us, w), Qh.Wrote(l, g, cs, rs, ks, u, w))}
      +rw = {Lo.snd(Qa.Saves(l, ys, ds, us, w), Qh.Wrote(l, g, cs, rs, ks, u, w), wr) : Qh.Wrote(l, g, cs, rs, ks, u, w)}
      (Lo.fst(Qa.Saves(l, ys, ds, us, w), Qh.Wrote(l, g, cs, rs, ks, u, w), wr), ((Inr{op}, Qh.rest(g, q, s0, r, e0, wd, l, w0, cs, rs, ks, u, w, rw, Unit{}, ho)), (Qh.sized(l, g, cs, rs, ks, u, w, rw), (lf, Unit{}))))

# the words that the turn writes are those of the lane's own frames
def pair.got(+ps: Wi.Ps(), +g: N.Prog, +j: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +sl: Lanes(), +u: Mm.Buffers, +e0: U32, +ly: Qa.Loads(g), +wh: M.Whole(u, 1), +fr: Gc.And(S.Cells.fine(N.Prog.layout(g), S.Cells{m, shown, notes, sl}), N.Cells.real(N.Prog.layout(g), u, S.Cells{m, shown, notes, sl})), go: Got(g, j, sl, u, e0), pr: Qpr.Pr(1n+j, ps, N.Prog.two(g), u)) -> Qc.Right(1n+j, ps, sl):
  match go:
    case Tuple{+vu, Tuple{+s, Tuple{+e, Tuple{+nx, Tuple{Tuple{+of, _}, Tuple{+had, Tuple{+vw, _}}}}}}}:
      Qpr.right(g, 1n+j, ps, m, shown, notes, sl, s, e, nx, vu, u, Lo.snd(Gc.Layout.fine(N.Prog.layout(g)), Gc.Le(S.Watch.words(), Rl.Layout.start(N.Prog.layout(g))), ly), of,
        Lo.fst(S.Cells.fine(N.Prog.layout(g), S.Cells{m, shown, notes, sl}), N.Cells.real(N.Prog.layout(g), u, S.Cells{m, shown, notes, sl}), fr), Lo.snd(S.Cells.fine(N.Prog.layout(g), S.Cells{m, shown, notes, sl}), N.Cells.real(N.Prog.layout(g), u, S.Cells{m, shown, notes, sl}), fr), wh, had, vw, pr)

def won(off: Ro.Off.law(), +ps: Wi.Ps(), +i: N.Far, +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +j: Nat, +w0: Nat, +t: S.Task, +xs: Tasks(), +zs: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +c: Ss.Call, +es: Es(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +sl: Lanes(),
  +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +p: U32, +k: U32, +c0: U32, +ev: Env(g, j, r, wd, w0, u), sz: Qa.Sized(1n+j, N.Prog.two(g), u), +ob: S.All.once(S.All{Q.Aft(t, xs, zs), ss, ck}), +ri: Qc.Right(1n+j, ps, sl), tk: Qa.Done(g, 1n+j, S.Cells{m, shown, notes, sl}, ps, id, es, N.Other(r), u, ys, ds), go: Got(g, j, sl, u, e0), +ho: Qh.Rest(N.Turn{g, q, s0, r, e0, wd}, 1n+j, w0, u),
  +ha: Has(g, S.All{Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+j, c, es), zs), ss, ck}, S.Cells{m, shown, notes, sl}, u), +bf: Fs.But.off(Some{i}, N.Turn{g, q, s0, r, e0, wd}, 1n+j, w0, S.All{Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+j, c, es), zs), ss, ck}, S.Cells{m, shown, notes, sl}, u, p, k, c0),
  +la: Re.Own.lane(N.Turn{g, q, s0, r, e0, wd}, g, e0, 2n+j, Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+j, c, es), zs), S.Said.ids(ss), S.Cells{m, shown, notes, sl}, u, p, k, c0, j)) ->
    Qa.Won(i, N.Turn{g, q, s0, r, e0, wd}, N.Prog.two(g), 1n+j, w0, t, xs, zs, id, ss, ck, u, ys, ds):
  match sz tk go:
    case Tuple{+hl, Tuple{+ro, _}} Tuple{+v, Tuple{+us, Tuple{+y, Tuple{+w, +tk1}}}} Tuple{+vu, Tuple{+s, Tuple{+e, Tuple{+nx, +go1}}}}:
      (us, (w, put.in(ps, i, g, q, s0, r, e0, wd, j, w0, t, xs, zs, id, es, ss, ck, S.Cells{m, shown, notes, sl}, u, ys, ds, v, us, y, w, hl, ro, tk1, ho,
        join(off, ps, i, g, q, s0, r, e0, wd, j, w0, t, xs, zs, id, o, fs, c, es, ss, ck, m, shown, notes, sl, s, e, nx, vu, u, ys, ds, v, us, y, w, p, k, c0, ob, ri, ev, go1, tk1, ha, bf, la))))

def off.cut(off: Ro.Off.law(), room: Ro2.Room.law(), +ps: Wi.Ps(), +i: N.Far, +d: M.Disp, +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +j: Nat, +w0: Nat, +ts: Tasks(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +sl: Lanes(),
  +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +p: U32, +k: U32, +c0: U32, +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +ld: Qa.Loads(g), +ev: Qa.Env(ps, d, N.Prog.two(g), 1n+j, r, wd, vs, bs, yv, u, ys, ds), +ho: Qh.Asked(N.Turn{g, q, s0, r, e0, wd}, 1n+j, w0, S.All{ts, ss, ck}, u),
  +ha: Has(g, S.All{ts, ss, ck}, S.Cells{m, shown, notes, sl}, u), bf: Fs.But.off(Some{i}, N.Turn{g, q, s0, r, e0, wd}, 1n+j, w0, S.All{ts, ss, ck}, S.Cells{m, shown, notes, sl}, u, p, k, c0), la: Re.Own.lane(N.Turn{g, q, s0, r, e0, wd}, g, e0, 2n+j, ts, S.Said.ids(ss), S.Cells{m, shown, notes, sl}, u, p, k, c0, j),
  cu: Qg.Cut(None{}, g, e0, 1n+j, S.Said.ids(ss), S.Cells{m, shown, notes, sl}, u, ts)) -> Qa.Out(i, N.Turn{g, q, s0, r, e0, wd}, N.Prog.two(g), 1n+j, w0, ts, ss, ck, u, ys, ds):
  match cu:
    case Tuple{+t, Tuple{+xs, Tuple{+zs, Tuple{S.Own{+id, +o, +fs}, Tuple{+c, Tuple{+es, Tuple{+e, +go}}}}}}}:
      +l = {1n+j : Nat}
      +t0 = {N.Turn{g, q, s0, r, e0, wd} : N.Turn}
      +cs = {S.Cells{m, shown, notes, sl} : S.Cells}
      +two = N.Prog.two(g)
      +us = {Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, l, c, es), zs) : Tasks()}
      +h1 = {(%e : Has(g, S.All{_, ss, ck}, cs, u); ha) : Has(g, S.All{us, ss, ck}, cs, u)}
      +sz = {Qa.sizes(ps, d, two, l, r, wd, vs, bs, yv, u, ys, ds, ev) : Qa.Sized(l, two, u)}
      +go2 = {got(room, g, q, e0, j, S.Own{id, o, fs}, c, es, S.Said.ids(ss), S.All{us, ss, ck}, cs, u, h1, go) : Got(g, j, sl, u, e0)}
      +wh = {Qa.whole.of(l, two, u, sz) : M.Whole(u, 1)}
      +fr = {cells.of(g, S.All{us, ss, ck}, cs, u, h1) : Gc.And(S.Cells.fine(N.Prog.layout(g), cs), N.Cells.real(N.Prog.layout(g), u, cs))}
      +ri = {pair.got(ps, g, j, m, shown, notes, sl, u, e0, ld, wh, fr, go2, Qa.pair.of(ps, d, two, l, r, wd, vs, bs, yv, u, ys, ds, ev)) : Qc.Right(l, ps, sl)}
      +ip = {Qc.own(g, l, ps, cs, Hd.parts(g, m, shown, notes, sl, u, Lo.fst(S.Cells.fine(N.Prog.layout(g), cs), N.Cells.real(N.Prog.layout(g), u, cs), fr), Lo.snd(S.Cells.fine(N.Prog.layout(g), cs), N.Cells.real(N.Prog.layout(g), u, cs), fr)), ri) : Tk.Cells.in(ps, Sa.Spots(Re.Own.spans(N.Cells.lanes(cs), l, N.Prog.layout(g))))}
      Qa.out(i, t0, two, l, w0, ts, t, xs, zs, id, o, fs, c, es, ss, ck, u, ys, ds, e, Lo.fst(S.All.once(S.All{ts, ss, ck}), N.Noted(N.Numbers(S.All{ts, ss, ck}), notes), once.of(g, S.All{ts, ss, ck}, cs, u, ha)),
        won(off, ps, i, g, q, s0, r, e0, wd, j, w0, t, xs, zs, id, o, fs, c, es, ss, ck, m, shown, notes, sl, u, ys, ds, p, k, c0, envs(g, j, r, wd, w0, u, hw, h0, hr, ld, sz), sz, Qa.gone(t, xs, Rt.Work(S.Own{id, o, fs}, l, c, es), zs, ss, ck, Lo.fst(S.All.once(S.All{us, ss, ck}), N.Noted(N.Numbers(S.All{us, ss, ck}), notes), once.of(g, S.All{us, ss, ck}, cs, u, h1))), ri,
          Qa.done(ps, None{}, d, g, l, r, hr, wd, vs, bs, yv, u, ys, ds, cs, id, o, fs, c, es, ev, ip, told(g, l, Con{t, xs}, id, o, fs, S.Point.call{c}, es, zs, ss, ck, cs, u, h1), Qt.mine(None{}, g, e0, l, S.Said.ids(ss), cs, u, S.Own{id, o, fs}, c, es, go)),
          go2, Qh.asked(g, q, s0, r, e0, wd, l, w0, t, xs, Rt.Work(S.Own{id, o, fs}, l, c, es), zs, ss, ck, u, (%e : Qh.Asked(t0, l, w0, S.All{_, ss, ck}, u); ho)), h1,
          (%e : Fs.But.off(Some{i}, t0, l, w0, S.All{_, ss, ck}, cs, u, p, k, c0); bf), (%e : Re.Own.lane(t0, g, e0, 2n+j, _, S.Said.ids(ss), cs, u, p, k, c0, j); la)))

def off.cells(off: Ro.Off.law(), room: Ro2.Room.law(), +ps: Wi.Ps(), +i: N.Far, +d: M.Disp, +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +j: Nat, +w0: Nat, +ts: Tasks(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, cs: S.Cells,
  +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +p: U32, +k: U32, +c0: U32, +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +ld: Qa.Loads(g), +ev: Qa.Env(ps, d, N.Prog.two(g), 1n+j, r, wd, vs, bs, yv, u, ys, ds), +ho: Qh.Asked(N.Turn{g, q, s0, r, e0, wd}, 1n+j, w0, S.All{ts, ss, ck}, u),
  ha: Has(g, S.All{ts, ss, ck}, cs, u), bf: Fs.But.off(Some{i}, N.Turn{g, q, s0, r, e0, wd}, 1n+j, w0, S.All{ts, ss, ck}, cs, u, p, k, c0), la: Re.Own.lane(N.Turn{g, q, s0, r, e0, wd}, g, e0, 2n+j, ts, S.Said.ids(ss), cs, u, p, k, c0, j), hi: Rt.Hit(None{}, g, e0, 1n+j, S.Said.ids(ss), cs, u, S.Tasks.rest(ts))) ->
    Qa.Out(i, N.Turn{g, q, s0, r, e0, wd}, N.Prog.two(g), 1n+j, w0, ts, ss, ck, u, ys, ds):
  match cs ha bf la hi:
    case S.Cells{+m, +shown, +notes, +sl} ha bf la hi:
      off.cut(off, room, ps, i, d, g, q, s0, r, e0, wd, j, w0, ts, ss, ck, m, shown, notes, sl, vs, bs, yv, u, ys, ds, p, k, c0, hw, h0, hr, ld, ev, ho, ha, bf, la, cut.rest(g, e0, 1n+j, S.Said.ids(ss), S.Cells{m, shown, notes, sl}, u, ts, hi))

def off.parts(rule: Ro.Off.law(), room: Ro2.Room.law(), +ps: Wi.Ps(), +i: N.Far, +d: M.Disp, +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +j: Nat, +w0: Nat, +ts: Tasks(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>, +cs: S.Cells,
  +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +ld: Qa.Loads(g), +ev: Qa.Env(ps, d, N.Prog.two(g), 1n+j, r, wd, vs, bs, yv, u, ys, ds), +ho: Qh.Asked(N.Turn{g, q, s0, r, e0, wd}, 1n+j, w0, S.All{ts, ss, ck}, u),
  ha: Has(g, S.All{ts, ss, ck}, cs, u), hi: Rt.Hit(None{}, g, e0, 1n+j, S.Said.ids(ss), cs, u, S.Tasks.rest(ts)), pa: Jo.Parts(Some{i}, N.Turn{g, q, s0, r, e0, wd}, j, w0, S.All{ts, ss, ck}, u, cs)) -> Qa.Out(i, N.Turn{g, q, s0, r, e0, wd}, N.Prog.two(g), 1n+j, w0, ts, ss, ck, u, ys, ds):
  match pa:
    case Tuple{+p, Tuple{+k, Tuple{+c0, Tuple{bf, la}}}}:
      off.cells(rule, room, ps, i, d, g, q, s0, r, e0, wd, j, w0, ts, ss, ck, cs, vs, bs, yv, u, ys, ds, p, k, c0, hw, h0, hr, ld, ev, ho, ha, bf, la, hi)

def part(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +j: Nat, +w0: Nat, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, +hl: Gc.Le(2n+j, 64n), h: Lc.Off.with(Some{i}, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, a, u, cs)) -> Jo.Parts(Some{i}, N.Turn{g, q, s, r, e, wd}, j, w0, a, u, cs):
  Jo.parts(Some{i}, g, q, s, r, e, wd, j, w0, a, u, cs, hl, h)

# LEMMA
def off(rule: Ro.Off.law(), room: Ro2.Room.law(), +ps: Wi.Ps(), +i: N.Far, +d: M.Disp, +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +j: Nat, +w0: Nat, +ts: Tasks(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>,
  +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +ld: Qa.Loads(g), +ev: Qa.Env(ps, d, N.Prog.two(g), 1n+j, r, wd, vs, bs, yv, u, ys, ds), +ho: Qh.Asked(N.Turn{g, q, s0, r, e0, wd}, 1n+j, w0, S.All{ts, ss, ck}, u),
  +ep: N.Lane.link(u, N.Prog.two(g), 1n+j, G.At.epoch(), e0), h: L.Open.off.far(Some{i}, N.Turn{g, q, s0, r, e0, wd}, 1n+j, w0, S.All{ts, ss, ck}, u)) -> Qa.Out(i, N.Turn{g, q, s0, r, e0, wd}, N.Prog.two(g), 1n+j, w0, ts, ss, ck, u, ys, ds):
  match h:
    case Tuple{+cs, Tuple{+p0, Tuple{+k0, Tuple{+c0, Tuple{+ot, Tuple{+x1, Tuple{+x2, Tuple{+x3, Tuple{Tuple{+hr, +x4}, +x5}}}}}}}}}:
      +two = N.Prog.two(g)
      +a = {S.All{ts, ss, ck} : S.All}
      +sz = {Qa.sizes(ps, d, two, 1n+j, r, wd, vs, bs, yv, u, ys, ds, ev) : Qa.Sized(1n+j, two, u)}
      +hl = {Lo.fst(Gc.Le(2n+j, 64n), Gc.And(Re.Room(two), Gc.And(Et.Longs(two, u), M.Whole(u, 1))), sz) : Gc.Le(2n+j, 64n)}
      off.parts(rule, room, ps, i, d, g, q, s0, r, e0, wd, j, w0, ts, ss, ck, cs, vs, bs, yv, u, ys, ds, hw, h0, hr, ld, ev, ho, has(i, g, q, s0, r, e0, wd, 1n+j, w0, a, u, cs, p0, k0, c0, ot),
        Rt.off(g, q, s0, r, e0, wd, j, a, cs, u, p0, k0, c0, hl, Qa.small.of(1n+j, two, u, sz), Qa.works(ps, d, two, 1n+j, r, hr, wd, vs, bs, yv, u, ys, ds, ev), ep, ot),
        part(i, g, q, s0, r, e0, wd, j, w0, a, cs, u, hl, (p0, (k0, (c0, (ot, (x1, (x2, (x3, ((hr, x4), x5))))))))))
