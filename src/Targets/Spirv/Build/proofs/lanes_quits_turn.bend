# A lane gives its offer back: the state behind the turn
# =======================================================
#
# LEMMA open: the state is open again, with the task of the lane taken away, and what is left of the turn (Left) is known. Env: the bounds of the program. Go: what the lane had, from the room of ./lanes_room.bend. Took: what the pass wrote, from ./lanes_quits_done.bend.
# Al.Rest.law (what the other lanes see stays) is a named premise.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_main.bend as M
import ./lanes_jumps.bend as J
import ./lanes_apart.bend as Ap
import ./lanes_goes.bend as Go
import ./lanes_ground_memory.bend as Mg
import ./lanes_links.bend as Ln
import ./lanes_failed.bend as Fd
import ./lanes_fail_writes.bend as Fw
import ./lanes_fewer_state.bend as Fs
import ./lanes_given_up.bend as Gu
import ./lanes_reads.bend as Rd
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_room.bend as Ro2
import ./lanes_room_rest.bend as Rr2
import ./lanes_room_gives.bend as Gi
import ./lanes_saves_writes.bend as Sw2
import ./lanes_turn_keeps.bend as Tk
import ./lanes_all.bend as Ol
import ./lanes_all_lists.bend as Ls2
import ./lanes_lost.bend as Lo
import ./lanes_room_state.bend as Rs
import ./lanes_saved.bend as Sa
import ./lanes_went.bend as We
import ./lanes_quits_base.bend as Qb
import ./lanes_quits_room.bend as Qo
import ./lanes_quits_first.bend as Qf1
import ./lanes_quits_left.bend as Qg
import ./lanes_quits_notes.bend as Qn
import ./lanes_quits_on.bend as Qon
import ./lanes_quits_parks.bend as Qk
import ./lanes_quits_recs.bend as Qr
import ./lanes_quits_apart.bend as Qa
import ./lanes_quits_drop.bend as Qv
import ./lanes_rest_join.bend as Rj
import ./lanes_quits_saves.bend as Qs
import ./lanes_quits_slot.bend as Qsl
import ./lanes_quits_state.bend as Q
import ./lanes_quits_went.bend as Qw
import ./lanes_quits_zones.bend as Qz
import ./lanes_quits_wide.bend as Wi
import ./lanes_quits_thin.bend as Qh
import ./lanes_quits_cells.bend as Qc
import ./lanes_quits_done.bend as Qd
import ./lanes_rest_held.bend as Hd

def Tasks() -> Data:
  List<&2, S.Task>

def Es() -> Data:
  List<&2, S.Entry>

def Lanes() -> Data:
  List<&2, S.Lane>

def Vs() -> Data:
  List<&2, U32>

# The premises
# ------------

def Env(+g: N.Prog, +l: Nat, +r: U32, +wd: Nat, +w0: Nat, +u: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Gc.Le(wd, 64n), Gc.And(Gc.Le(w0, 64n), Gc.And(S.Yes(U32.is_lt(r, 2)), Gc.Le(1n+l, 64n)))), Gc.And(Gc.And(Re.Room(N.Prog.two(g)), Sw.Small(N.Prog.two(g))), Gc.And(Gc.Layout.fine(N.Prog.layout(g)), Gc.And(Gc.Le(S.Watch.words(), Rt.Layout.start(N.Prog.layout(g))), M.Whole(u, 1)))))

def Goes(+g: N.Prog, +l: Nat, +ss: Lanes(), +s: S.Space, +e: Nat, +nx: Nt.Wd, +vu: Mm.Buffers, +u: Mm.Buffers, +ep: U32) -> Data:
  Gc.And(Gc.And(Ap.Of(ss, l, s), Gc.And(Ro2.Ends(l, s, e), Gc.And(Mg.Paged(N.Prog.layout(g), Go.Space.regs(Ro2.Grown(s, e, nx))), Ro2.Holds(vu, e)))), Gc.And(Qsl.Had(g, s, e, nx, vu), Gc.And(S.View.of(u, l, N.Prog.two(g), vu), Gc.And(S.Link.is(vu, N.Prog.two(g), G.At.echo(), 0), S.Link.is(vu, N.Prog.two(g), G.At.epoch(), ep)))))

def Took(+g: N.Prog, +l: Nat, +cs: S.Cells, +ps: Wi.Ps(), +id: Nat, +es: Es(), +b: U32, +u: Mm.Buffers, +ys: Vs(), +ds: Mm.Buffers, +v: Mm.Buffers, +us: Vs(), +y: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Qs.Saves(g, l, cs, ps, id, es, b, u, ys, ds, v, us, y, w), Gc.And(Fw.Bits(Fw.Spot(Ln.Start(l, N.Prog.two(g)), Fd.Rl(N.Prog.two(g))), u, ds), Gc.And(Qd.Shared(l, N.Prog.two(g), ps, u, ds), S.View.of(ds, l, N.Prog.two(g), v))))

def Gives(+i: N.Far, +t0: N.Turn, +g: N.Prog, +l: Nat, +w0: Nat, +t: S.Task, +xs: Tasks(), +ys: Tasks(), +id: Nat, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(L.Open.on.far(Some{Qb.Nxt(l, i)}, t0, l, w0, S.All{Q.Aft(t, xs, ys), ss, ck}, w), Gc.And(Qw.Left(N.Prog.two(g), id, S.Tasks.wants(Gu.Now(t, xs, ys)), u, w), Qb.Base(N.Prog.two(g), u, ck)))

# Two cases
# ---------

def slot(l: Nat, +g: N.Prog, +ps: Wi.Ps(), +rs: Re.Recs(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +e: Nat, +nx: Nt.Wd, +t: N.Turn, +n0: U32, +id: Nat, +es: Es(), +b: U32, +ts: Tasks(), +sd: List<&2, Nat>, +u: Mm.Buffers, +ds: Mm.Buffers, +w: Mm.Buffers, +vu: Mm.Buffers, +v: Mm.Buffers, +y: Mm.Buffers, +p: U32, +k: U32, +c: U32,
  +en: Ro2.Ends(l, s, e), +sm: Sw.Small(N.Prog.two(g)), +a: S.View.of(u, l, N.Prog.two(g), vu), +vd: S.View.of(ds, l, N.Prog.two(g), v), +vy: S.View.of(w, l, N.Prog.two(g), y), +th: Qs.Thin(l, N.Prog.two(g), Qh.Ls(ps, Sw2.Notes(es, b, id)), u, w), +lf: Sw2.Left(Sw2.Calm(N.Prog.two(g)), v, y, N.Prog.two(g), id, es, b),
  +bt: Fw.Bits(Fw.Spot(Ln.Start(l, N.Prog.two(g)), Fd.Rl(N.Prog.two(g))), u, ds), +ep: S.Link.is(vu, N.Prog.two(g), G.At.epoch(), n0), +ha: Qsl.Had(g, s, e, nx, vu), +st: Qsl.Laid(g, l, rs, m, shown, notes, ss, s, u, w), hl: Gc.Le(1n+l, 64n), la: N.Lanes.now(63n, t, g, n0, 1n+l, ts, sd, S.Cells{m, shown, notes, ss}, u, p, k, c)) ->
  Q.Slot(l, g, n0, b, id, Ro2.Now(rs, S.Cells{m, shown, notes, ss}, l, s, e, nx), w, p, k, c):
  match l en a vd vy th bt st hl la:
    case 0n _ +a _ +vy +th _ +st _ _:
      Qsl.first(g, ps, rs, m, shown, notes, ss, s, e, nx, n0, id, es, b, u, w, vu, v, y, p, k, c, a, vy, th, lf, ha, st)
    case 1n+(+j) +en +a +vd +vy +th +bt +st hl la:
      Qsl.other(g, ps, j, rs, m, shown, notes, ss, s, e, nx, t, 2n+j, n0, id, es, b, ts, sd, u, ds, w, vu, v, y, p, k, c, en, sm, a, vd, vy, th, lf, bt, ep, ha, st, Rd.lane.at(63n, j, t, g, n0, 2n+j, ts, sd, S.Cells{m, shown, notes, ss}, u, p, k, c, la, hl))

def lay(l: Nat, +ps: Wi.Ps(), +t: S.Task, +more: Tasks(), +now: Tasks(), +i: Fs.Far(), +j: Fs.Far(), +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +id: Nat, +eo: Es(), +b: U32, +said: List<&2, Nat>, +ks: Vs(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +e: Nat, +nx: Nt.Wd, +u: Mm.Buffers, +w: Mm.Buffers, +x: Mm.Buffers,
  +ri: Qc.Right(l, ps, ss), +kp: Sa.Keeps(Qz.Plus(g, l, Qo.Bare(m, shown, notes), id, eo, b, w, ps), u, w), +vx: S.View.of(w, l, N.Prog.two(g), x), +hb: Qn.Bank(b), +n: {S.Nats.has(said, id) == False{} : Bool}, +la: Qsl.Laid(g, l, Qr.Recs(id, eo, b, w), m, shown, notes, ss, s, u, w), +th: Qs.Thin(l, N.Prog.two(g), ks, u, w), +st: Re.Step(g, l, Qr.Recs(id, eo, b, w), Qz.Links(), Nil{}, S.Cells{m, shown, notes, ss}, Ro2.Now(Qr.Recs(id, eo, b, w), S.Cells{m, shown, notes, ss}, l, s, e, nx), u, w),
  rq: N.Records.quiet(S.Tasks.wants(Con{t, more}), said, u), le: S.Tasks.lead(Con{t, now}), nl: Q.No(S.Nats.has(S.Tasks.lanes(Con{t, now}), l)), a: N.Tasks.now.far(i, Con{t, more}, N.Turn{g, q, s0, r, e0, wd}, 1n+l, said, S.Cells{m, shown, notes, ss}, u)) ->
    Q.Parked(l, j, N.Turn{g, q, s0, r, e0, wd}, said, Ro2.Now(Qr.Recs(id, eo, b, w), S.Cells{m, shown, notes, ss}, l, s, e, nx), w, t):
  match l ri kp vx la th st nl a:
    case 1n+_ _ _ _ _ _ _ _ _:
      Unit{}
    case 0n Inr{Tuple{+f, _}} _ _ _ _ _ _ _:
      K.ft(Q.Parked(0n, j, N.Turn{g, q, s0, r, e0, wd}, said, Ro2.Now(Qr.Recs(id, eo, b, w), S.Cells{m, shown, notes, ss}, 0n, s, e, nx), w, t), f)
    case 0n Inl{+pe} +kp +vx Tuple{Tuple{+ws, Tuple{_, +ro}}, Tuple{+of, Tuple{+fine, Tuple{+re, Tuple{+rn, _}}}}} +th +st nl a:
      +kb = {(%Qz.plus.none(g, 0n, Qo.Bare(m, shown, notes), id, eo, b, w) : Sa.Keeps(_, u, w); (%pe : Sa.Keeps(Qz.Plus(g, 0n, Qo.Bare(m, shown, notes), id, eo, b, w, _), u, w); kp)) : Sa.Keeps(Qz.Zones(g, 0n, Qo.Bare(m, shown, notes), id, eo, b, w), u, w)}
      Qf1.parked(t, more, now, i, j, g, q, s0, r, e0, wd, id, eo, b, said, ks, m, shown, notes, ss, s, e, nx, u, w, x, vx, hb, n, ((ro, (ws, of)), ((fine, (re, rn)), ((kb, th), st))), rq, le, nl, a)

# The join
# --------

def Laid(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +e: Nat, +nx: Nt.Wd, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Gc.And(Qsl.Laid(g, l, rs, m, shown, notes, ss, s, u, w), Re.Step(g, l, rs, Qz.Links(), Nil{}, S.Cells{m, shown, notes, ss}, Ro2.Now(rs, S.Cells{m, shown, notes, ss}, l, s, e, nx), u, w))

def laid(+g: N.Prog, +q: Ss.Fix, +l: Nat, +a: S.All, +ps: Wi.Ps(), +id: Nat, +es: Es(), +b: U32, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +e: Nat, +nx: Nt.Wd, +u: Mm.Buffers, +w: Mm.Buffers, +mo: U32, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +ws: Gc.Le(S.Watch.words(), Rt.Layout.start(N.Prog.layout(g))),
  +ri: Qc.Right(l, ps, ss), +co: Ro2.Counts(N.Prog.nums(g), u, s), +kb: Sa.Keeps(Qz.Plus(g, l, Qo.Bare(m, shown, notes), id, es, b, w, ps), u, w), +t0: N.Turn, mv: Rr2.Moves(g, l, Qr.Recs(id, es, b, w), Qz.Links(), a, S.Cells{m, shown, notes, ss}, s, e, nx, u, w, t0), ha: Rr2.Has(g, q, a, S.Cells{m, shown, notes, ss}, u, mo)) -> Laid(g, l, Qr.Recs(id, es, b, w), m, shown, notes, ss, s, e, nx, u, w):
  match mv ha:
    case Tuple{Tuple{+of, Tuple{+en, Tuple{_, +ho}}}, Tuple{Tuple{+kp, Tuple{+lf, _}}, Tuple{+rn, Tuple{_, Tuple{_, Tuple{_, +mf}}}}}} Tuple{+h, Tuple{+re, Tuple{+od, Tuple{+fw, _}}}}:
      +cw = {Qc.counts(g, l, id, es, b, m, shown, notes, ss, s, w, ps, u, w, ws, of, h, Hd.parts(g, m, shown, notes, ss, u, h, re), rn, kb, ri, co) : Ro2.Counts(N.Prog.nums(g), w, s)}
      (((ws, (hl, ro)), (of, (h, (re, (rn, cw))))), Rr2.step(g, Qr.Recs(id, es, b, w), Qz.Links(), m, shown, notes, ss, l, s, e, nx, u, w, hl, ro, ws, of, en, ho, kp, lf, rn, mf, h, re, od, fw))

def join(rest: Al.Rest.law(), +ps: Wi.Ps(), +i: N.Far, +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +l: Nat, +w0: Nat, +t: S.Task, +xs: Tasks(), +ys: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +pt: S.Point, +es: Es(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +sl: Lanes(), +s: S.Space, +e: Nat, +nx: Nt.Wd,
  +vu: Mm.Buffers, +u: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +v: Mm.Buffers, +xv: Vs(), +y: Mm.Buffers, +w: Mm.Buffers, +p: U32, +k: U32, +c: U32, +ob: S.All.once(S.All{Q.Aft(t, xs, ys), ss, ck}),
  +en: Ro2.Ends(l, s, e), +had: Qsl.Had(g, s, e, nx, vu), +vw: S.View.of(u, l, N.Prog.two(g), vu), +ep: S.Link.is(vu, N.Prog.two(g), G.At.epoch(), e0),
  +vy: S.View.of(w, l, N.Prog.two(g), y), +lf: Sw2.Left(Sw2.Calm(N.Prog.two(g)), v, y, N.Prog.two(g), id, es, N.Other(r)), +th: Qs.Thin(l, N.Prog.two(g), Qh.Ls(ps, Sw2.Notes(es, N.Other(r), id)), u, w), +kp: Sa.Keeps(Qz.Zones(g, l, S.Cells{m, shown, notes, sl}, id, es, N.Other(r), w), u, w),
  +bt: Fw.Bits(Fw.Spot(Ln.Start(l, N.Prog.two(g)), Fd.Rl(N.Prog.two(g))), u, ds), +ds1: Qd.Shared(l, N.Prog.two(g), ps, u, ds), +ri: Qc.Right(l, ps, sl), +kb: Sa.Keeps(Qz.Plus(g, l, Qo.Bare(m, shown, notes), id, es, N.Other(r), w, ps), u, w), +vd: S.View.of(ds, l, N.Prog.two(g), v),
  +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +sm: Sw.Small(N.Prog.two(g)), +ly: Gc.Layout.fine(N.Prog.layout(g)), +ws: Gc.Le(S.Watch.words(), Rt.Layout.start(N.Prog.layout(g))), +wh: M.Whole(u, 1),
  mv: Rr2.Moves(g, l, Qr.Recs(id, es, N.Other(r), w), Qz.Links(), S.All{Qr.Bef(Con{t, xs}, id, o, fs, l, pt, Nil{}, ys), ss, ck}, S.Cells{m, shown, notes, sl}, s, e, nx, u, w, N.Turn{g, q, s0, r, e0, wd}), la: Laid(g, l, Qr.Recs(id, es, N.Other(r), w), m, shown, notes, sl, s, e, nx, u, w), fa: Qb.Facts(Some{i}, g, q, s0, r, e0, wd, l, Qr.Bef(Con{t, xs}, id, o, fs, l, pt, es, ys), ss, ck, S.Cells{m, shown, notes, sl}, u, G.Mode.many(), p, k, c),
  +body: L.Body.far(Some{i}, N.Turn{g, q, s0, r, e0, wd}, l, S.All{Qr.Bef(Con{t, xs}, id, o, fs, l, pt, es, ys), ss, ck}, S.Cells{m, shown, notes, sl}, u, G.Mode.many(), p, k, c), +reads: Al.Reads(N.Turn{g, q, s0, r, e0, wd}, l, w0, S.All{Qr.Bef(Con{t, xs}, id, o, fs, l, pt, es, ys), ss, ck}, S.Cells{m, shown, notes, sl}, u, G.Mode.many(), p, k, c)) ->
    Gives(i, N.Turn{g, q, s0, r, e0, wd}, g, l, w0, t, xs, ys, id, ss, ck, u, w):
  match la fa:
    case Tuple{+ld, +st} Tuple{+ha, Tuple{Tuple{+rq, +ln}, Tuple{+ta, Tuple{+dm, +md}}}}:
      +two = N.Prog.two(g)
      +b = N.Other(r)
      +zs = {Con{t, xs} : Tasks()}
      +cs = {S.Cells{m, shown, notes, sl} : S.Cells}
      +a = {S.All{Qr.Bef(zs, id, o, fs, l, pt, es, ys), ss, ck} : S.All}
      +rs = {Qr.Recs(id, es, b, w) : Re.Recs()}
      +t0 = {N.Turn{g, q, s0, r, e0, wd} : N.Turn}
      +me = {Qb.last(g, q, a, cs, u, G.Mode.many(), ha) : N.Memory.now(g, q, cs, u, G.Mode.many(), ck)}
      +oa = {Qb.once(g, q, a, cs, u, G.Mode.many(), ha) : S.All.once(a)}
      +no = {Qb.numbers(g, q, a, cs, u, G.Mode.many(), ha) : N.Noted(N.Numbers(a), notes)}
      +fr = {Qb.cells(g, q, a, cs, u, G.Mode.many(), ha) : Gc.And(S.Cells.fine(N.Prog.layout(g), cs), N.Cells.real(N.Prog.layout(g), u, cs))}
      +gr = {Qb.ground(g, q, cs, u, ck, me) : Qb.Base(two, u, ck)}
      +hb = {Qb.bank(r, hr) : Qn.Bank(b)}
      +ow = {Q.once.owns(a, oa) : Ls2.Once(Ls2.On(S.Tasks.owns(Qr.Bef(zs, id, o, fs, l, pt, es, ys)), S.Said.ids(ss)))}
      +sn = {Qb.said.none(zs, id, o, fs, l, pt, es, ys, S.Said.ids(ss), ow) : {S.Nats.has(S.Said.ids(ss), id) == False{} : Bool}}
      +nl = {Q.no.lane(zs, ys, id, o, fs, l, pt, es, Q.once.lanes(a, oa)) : Q.No(S.Nats.has(S.Tasks.lanes(List.append(&2, S.Task, zs, ys)), l))}
      +more = {List.append(&2, S.Task, xs, ys) : Tasks()}
      +so = {slot(l, g, ps, rs, m, shown, notes, sl, s, e, nx, t0, e0, id, es, b, Qr.Bef(zs, id, o, fs, l, pt, es, ys), S.Said.ids(ss), u, ds, w, vu, v, y, p, k, c, en, sm, vw, vd, vy, th, lf, bt, ep, had, ld, hl, ln) : Q.Slot(l, g, e0, b, id, Ro2.Now(rs, cs, l, s, e, nx), w, p, k, c)}
      +pk = {lay(l, ps, t, Ol.Tasks.at(xs, Q.Work(id, o, fs, l, pt, es), ys), more, Some{i}, Some{Qb.Nxt(l, i)}, g, q, s0, r, e0, wd, id, es, b, S.Said.ids(ss), Qh.Ls(ps, Sw2.Notes(es, b, id)), m, shown, notes, sl, s, e, nx, u, w, y, ri, kb, vy, hb, sn, ld, th, st, rq, Lo.fst(S.Tasks.lead(Con{t, more}), S.Tasks.help(more), Q.once.tops(t, more, ss, ck, ob)), nl, ta) : Q.Parked(l, Some{Qb.Nxt(l, i)}, t0, S.Said.ids(ss), Ro2.Now(rs, cs, l, s, e, nx), w, t)}
      +a0 = {S.All{Qr.Bef(zs, id, o, fs, l, pt, Nil{}, ys), ss, ck} : S.All}
      +oz = {Qa.once(t, xs, id, o, fs, l, pt, es, ys, ss, ck, oa) : S.All.once(a0)}
      +fb = {Qv.but(Some{i}, g, q, s0, r, e0, wd, l, rs, Qz.Links(), m, shown, notes, sl, s, e, nx, u, w, t, xs, id, o, fs, pt, es, ys, ss, ck, w0, p, k, c, hw, h0, hr, hl, ro, ly, ws, Lo.fst(Rs.Some.call(ck), {We.At.is(two, u, G.At.ground(), 0) == False{} : Bool}, gr), Qon.ends(l, g, rs, Qh.Ls(ps, Sw2.Notes(es, b, id)), cs, u, w, ro, kp, th), mv, ha, dm, oa, Rj.forget(Some{i}, g, q, s0, r, e0, wd, l, a, cs, u, G.Mode.many(), p, k, c, body), reads) :
        Fs.But(Some{i}, t0, l, w0, a0, Ro2.Now(rs, cs, l, s, e, nx), w, G.Mode.many(), p, k, c)}
      (Q.quits(Some{Qb.Nxt(l, i)}, g, q, s0, r, e0, wd, l, w0, t, xs, ys, id, o, fs, pt, Nil{}, ss, ck, Ro2.Now(rs, cs, l, s, e, nx), w, p, k, c, oz, ob, dm, hr, pk, Qr.back(b, w, id, hb, Qon.said(l, two, y, w, id, U32.add(2, J.Other(b)), 3, vy, Qon.last(Sw2.Calm(two), v, y, two, id, es, b, lf))), so, Qb.nxt(i, t0, l, w0, a0, Ro2.Now(rs, cs, l, s, e, nx), w, G.Mode.many(), p, k, c, fb)),
        (Qg.left(g, l, ps, rs, S.Tasks.wants(Gu.Now(t, xs, ys)), m, shown, notes, sl, es, id, b, u, v, y, w, hb, Lo.fst(S.Cells.fine(N.Prog.layout(g), cs), N.Cells.real(N.Prog.layout(g), u, cs), fr), Lo.snd(S.Cells.fine(N.Prog.layout(g), cs), N.Cells.real(N.Prog.layout(g), u, cs), fr), wh,
          Qb.noted.wants(Qr.Bef(zs, id, o, fs, l, pt, es, ys), ss, ck, S.Entries.ids(es), notes, Qb.own.wants(zs, id, o, fs, l, pt, es, ys), no), Qb.left.noted(t, xs, id, o, fs, l, pt, es, ys, ss, ck, notes, no), ro,
          Qg.losts(S.Tasks.wants(Gu.Now(t, xs, ys)), g, l, ps, m, shown, notes, sl, u, ds, v, Lo.fst(S.Cells.fine(N.Prog.layout(g), cs), N.Cells.real(N.Prog.layout(g), u, cs), fr),
            Hd.parts(g, m, shown, notes, sl, u, Lo.fst(S.Cells.fine(N.Prog.layout(g), cs), N.Cells.real(N.Prog.layout(g), u, cs), fr), Lo.snd(S.Cells.fine(N.Prog.layout(g), cs), N.Cells.real(N.Prog.layout(g), u, cs), fr)), ri, ds1,
            Tk.same.one(v, ds, Tk.shared.at(v, ds, Ln.Start(l, two), Sl.Slice.size(two), vd)), Qb.left.noted(t, xs, id, o, fs, l, pt, es, ys, ss, ck, notes, no)), Tk.same.one(y, w, Tk.shared.at(y, w, Ln.Start(l, two), Sl.Slice.size(two), vy)), lf, kp, th), gr))

# the memory has the counts that the lane sees
def counts.seen(+g: N.Prog, +l: Nat, +s: S.Space, +e: Nat, +nx: Nt.Wd, +vu: Mm.Buffers, +u: Mm.Buffers, +vw: S.View.of(u, l, N.Prog.two(g), vu), h: Qsl.Had(g, s, e, nx, vu)) -> Ro2.Counts(N.Prog.nums(g), u, s):
  match h:
    case Tuple{_, +co}:
      Qo.counts.same(N.Prog.nums(g), s, vu, u, Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(vu, 1), Mm.Buffers.at(u, 1), Tk.same.one(vu, u, Tk.shared.at(vu, u, Ln.Start(l, N.Prog.two(g)), Sl.Slice.size(N.Prog.two(g)), vw))), co)

def open.many(rest: Al.Rest.law(), +ps: Wi.Ps(), +i: N.Far, +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +l: Nat, +w0: Nat, +t: S.Task, +xs: Tasks(), +ys: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +pt: S.Point, +es: Es(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +sl: Lanes(), +s: S.Space, +e: Nat, +nx: Nt.Wd,
  +vu: Mm.Buffers, +u: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +v: Mm.Buffers, +xv: Vs(), +y: Mm.Buffers, +w: Mm.Buffers, +p: U32, +k: U32, +c: U32, +ob: S.All.once(S.All{Q.Aft(t, xs, ys), ss, ck}),
  +ri: Qc.Right(l, ps, sl), ev: Env(g, l, r, wd, w0, u), go: Goes(g, l, sl, s, e, nx, vu, u, e0), tk: Took(g, l, S.Cells{m, shown, notes, sl}, ps, id, es, N.Other(r), u, us, ds, v, xv, y, w),
  +body: L.Body.far(Some{i}, N.Turn{g, q, s0, r, e0, wd}, l, S.All{Qr.Bef(Con{t, xs}, id, o, fs, l, pt, es, ys), ss, ck}, S.Cells{m, shown, notes, sl}, u, G.Mode.many(), p, k, c), +reads: Al.Reads(N.Turn{g, q, s0, r, e0, wd}, l, w0, S.All{Qr.Bef(Con{t, xs}, id, o, fs, l, pt, es, ys), ss, ck}, S.Cells{m, shown, notes, sl}, u, G.Mode.many(), p, k, c)) ->
    Gives(i, N.Turn{g, q, s0, r, e0, wd}, g, l, w0, t, xs, ys, id, ss, ck, u, w):
  match ev go tk:
    case Tuple{Tuple{+hw, Tuple{+h0, Tuple{+hr, +hl}}}, Tuple{Tuple{+ro, +sm}, Tuple{+ly, Tuple{+ws, +wh}}}} Tuple{Tuple{+of, Tuple{+en, Tuple{+pg, +ho}}}, Tuple{+had, Tuple{+vw, Tuple{+ec, +ep}}}} Tuple{Tuple{+tu, Tuple{+lf, Tuple{Tuple{+kp, +kb}, +th}}}, Tuple{+bt, Tuple{+ds1, +vd}}}:
      +two = N.Prog.two(g)
      +b = N.Other(r)
      +zs = {Con{t, xs} : Tasks()}
      +cs = {S.Cells{m, shown, notes, sl} : S.Cells}
      +vy = {Qon.view(l, two, us, v, ds, xv, y, w, tu) : S.View.of(w, l, two, y)}
      +fa = {Qb.facts(Some{i}, g, q, s0, r, e0, wd, l, Qr.Bef(zs, id, o, fs, l, pt, es, ys), ss, ck, cs, u, G.Mode.many(), p, k, c, body) : Qb.Facts(Some{i}, g, q, s0, r, e0, wd, l, Qr.Bef(zs, id, o, fs, l, pt, es, ys), ss, ck, cs, u, G.Mode.many(), p, k, c)}
      +t0 = {N.Turn{g, q, s0, r, e0, wd} : N.Turn}
      +mv = {Qon.moves(g, l, zs, id, o, fs, pt, es, ys, ss, ck, cs, b, s, e, nx, vu, u, w, v, y, Qb.bank(r, hr), of, en, pg, ho, vw, ec, kp, vy, lf, Qb.has(Some{i}, g, q, s0, r, e0, wd, l, zs, id, o, fs, pt, es, ys, ss, ck, cs, u, p, k, c, wh, fa), t0, Qon.still(g, q, s0, r, e0, wd, l, S.Tasks.owns(Qr.Bef(zs, id, o, fs, l, pt, es, ys)), cs, id, es, b, u, w, vu, v, y, Qb.bank(r, hr), hl, ro, vw, ep, kp, vy, lf), Qa.apart.all(zs, id, o, fs, l, pt, es, ys, ss, ck, Qb.once(g, q, S.All{Qr.Bef(zs, id, o, fs, l, pt, es, ys), ss, ck}, cs, u, G.Mode.many(), Qb.state(Some{i}, g, q, s0, r, e0, wd, l, Qr.Bef(zs, id, o, fs, l, pt, es, ys), ss, ck, cs, u, G.Mode.many(), p, k, c, fa)))) : Rr2.Moves(g, l, Qr.Recs(id, es, b, w), Qz.Links(), S.All{Qr.Bef(zs, id, o, fs, l, pt, Nil{}, ys), ss, ck}, cs, s, e, nx, u, w, t0)}
      join(rest, ps, i, g, q, s0, r, e0, wd, l, w0, t, xs, ys, id, o, fs, pt, es, ss, ck, m, shown, notes, sl, s, e, nx, vu, u, us, ds, v, xv, y, w, p, k, c, ob, en, had, vw, ep, vy, lf, th, kp, bt, ds1, ri, kb, vd, hw, h0, hr, hl, ro, sm, ly, ws, wh, mv,
        laid(g, q, l, S.All{Qr.Bef(zs, id, o, fs, l, pt, Nil{}, ys), ss, ck}, ps, id, es, b, m, shown, notes, sl, s, e, nx, u, w, G.Mode.many(), hl, ro, ws, ri, counts.seen(g, l, s, e, nx, vu, u, vw, had), kb, t0, mv, Qv.zero(g, q, t, xs, id, o, fs, l, pt, es, ys, ss, ck, cs, u, G.Mode.many(), Qb.state(Some{i}, g, q, s0, r, e0, wd, l, Qr.Bef(zs, id, o, fs, l, pt, es, ys), ss, ck, cs, u, G.Mode.many(), p, k, c, fa))), fa, body, reads)

# LEMMA
def open(rest: Al.Rest.law(), +ps: Wi.Ps(), +i: N.Far, +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +l: Nat, +w0: Nat, +t: S.Task, +xs: Tasks(), +ys: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +pt: S.Point, +es: Es(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +sl: Lanes(), +s: S.Space, +e: Nat, +nx: Nt.Wd,
  +vu: Mm.Buffers, +u: Mm.Buffers, +us: Vs(), +ds: Mm.Buffers, +v: Mm.Buffers, +xv: Vs(), +y: Mm.Buffers, +w: Mm.Buffers, +mo: U32, +p: U32, +k: U32, +c: U32, +ob: S.All.once(S.All{Q.Aft(t, xs, ys), ss, ck}),
  +ri: Qc.Right(l, ps, sl), +ev: Env(g, l, r, wd, w0, u), +go: Goes(g, l, sl, s, e, nx, vu, u, e0), +tk: Took(g, l, S.Cells{m, shown, notes, sl}, ps, id, es, N.Other(r), u, us, ds, v, xv, y, w),
  +body: L.Body.far(Some{i}, N.Turn{g, q, s0, r, e0, wd}, l, S.All{Qr.Bef(Con{t, xs}, id, o, fs, l, pt, es, ys), ss, ck}, S.Cells{m, shown, notes, sl}, u, mo, p, k, c), +reads: Al.Reads(N.Turn{g, q, s0, r, e0, wd}, l, w0, S.All{Qr.Bef(Con{t, xs}, id, o, fs, l, pt, es, ys), ss, ck}, S.Cells{m, shown, notes, sl}, u, mo, p, k, c)) ->
    Gives(i, N.Turn{g, q, s0, r, e0, wd}, g, l, w0, t, xs, ys, id, ss, ck, u, w):
  +j = {Qb.mode.of(Some{i}, g, q, s0, r, e0, wd, l, t, xs, Q.Work(id, o, fs, l, pt, es), ys, ss, ck, S.Cells{m, shown, notes, sl}, u, mo, p, k, c, body) : {mo == G.Mode.many() : U32}}
  open.many(rest, ps, i, g, q, s0, r, e0, wd, l, w0, t, xs, ys, id, o, fs, pt, es, ss, ck, m, shown, notes, sl, s, e, nx, vu, u, us, ds, v, xv, y, w, p, k, c, ob, ri, ev, go, tk,
    (%j : L.Body.far(Some{i}, N.Turn{g, q, s0, r, e0, wd}, l, S.All{Qr.Bef(Con{t, xs}, id, o, fs, l, pt, es, ys), ss, ck}, S.Cells{m, shown, notes, sl}, u, _, p, k, c); body),
    (%j : Al.Reads(N.Turn{g, q, s0, r, e0, wd}, l, w0, S.All{Qr.Bef(Con{t, xs}, id, o, fs, l, pt, es, ys), ss, ck}, S.Cells{m, shown, notes, sl}, u, _, p, k, c); reads))
