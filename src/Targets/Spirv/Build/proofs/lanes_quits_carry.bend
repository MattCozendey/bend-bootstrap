# The rest of the state over the save of a lane that quits
# ========================================================
#
# The step of ./lanes_gone_on.bend for the bare task of ./lanes_quits_bare.bend. LEMMA carried, LEMMA off.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ./lanes_fewer.bend as Fw
import ./lanes_fewer_state.bend as Fs
import ./lanes_first_step.bend as Fz
import ./lanes_ground.bend as E
import ./lanes_holds.bend as H
import ./lanes_now.bend as N
import ./lanes_quits_bare.bend as Qe
import ./lanes_quits_strip.bend as Qf
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_rest_join.bend as Rj
import ./lanes_rest_real.bend as Rr
import ./lanes_rest_told_only.bend as To
import ./lanes_room.bend as Ro2
import ./lanes_room_gives.bend as Gi
import ./lanes_room_rest.bend as Rr2
import ./lanes_room_state.bend as Rs
import ./lanes_state.bend as S

def Ts() -> Data:
  List<&2, S.Task>

# The bare task
# -------------

def Bare(+t: S.Task, +xs: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +pt: S.Point, +ys: Ts(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>) -> S.All:
  S.All{Qe.At(Con{t, xs}, id, o, fs, l, pt, Nil{}, ys), ss, ck}

def Whole(+t: S.Task, +xs: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +pt: S.Point, +es: Qe.Es(), +ys: Ts(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>) -> S.All:
  S.All{Qe.At(Con{t, xs}, id, o, fs, l, pt, es, ys), ss, ck}

def noted(+t: S.Task, +xs: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +pt: S.Point, +es: Qe.Es(), +ys: Ts(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +notes: H.Spots(), n: N.Noted(N.Numbers(Whole(t, xs, id, o, fs, l, pt, es, ys, ss, ck)), notes)) -> N.Noted(N.Numbers(Bare(t, xs, id, o, fs, l, pt, ys, ss, ck)), notes):
  Fw.noted(N.Numbers(Bare(t, xs, id, o, fs, l, pt, ys, ss, ck)), N.Numbers(Whole(t, xs, id, o, fs, l, pt, es, ys, ss, ck)), notes, Qe.numbers(Con{t, xs}, id, o, fs, l, pt, es, ys, ss, ck), n)

def once(+t: S.Task, +xs: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +pt: S.Point, +es: Qe.Es(), +ys: Ts(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, h: S.All.once(Whole(t, xs, id, o, fs, l, pt, es, ys, ss, ck))) -> S.All.once(Bare(t, xs, id, o, fs, l, pt, ys, ss, ck)):
  Qe.once(t, xs, id, o, fs, l, pt, es, ys, ss, ck, h)

def wanted(a: S.All, h: S.All.once(a)) -> S.Yes(S.Nats.once(S.Tasks.wants(N.All.tasks(a)))):
  match a h:
    case S.All{_, _, _} Tuple{_, Tuple{_, Tuple{_, Tuple{_, x}}}}:
      x

# what the state before says
def has(+g: N.Prog, +q: Ss.Fix, +t: S.Task, +xs: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +pt: S.Point, +es: Qe.Es(), +ys: Ts(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +u: Mm.Buffers, +m: U32, h: Rr2.Has(g, q, Whole(t, xs, id, o, fs, l, pt, es, ys, ss, ck), cs, u, m)) -> Rr2.Has(g, q, Bare(t, xs, id, o, fs, l, pt, ys, ss, ck), cs, u, m):
  match h:
    case Tuple{a, Tuple{b, Tuple{c, Tuple{d, Tuple{on, Tuple{n, me}}}}}}:
      (a, (b, (c, (d, (once(t, xs, id, o, fs, l, pt, es, ys, ss, ck, on), (noted(t, xs, id, o, fs, l, pt, es, ys, ss, ck, N.Cells.notes(cs), n), me))))))

def rest.of(+nr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +e: Nat, +nx: Nt.Wd, +u: Mm.Buffers, +w: Mm.Buffers, +a: S.All, +w0: Nat, +mo: U32, +p: U32, +k: U32, +c: U32,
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
      Rj.rest.but()(nr)(g)(q)(s0)(r)(e0)(wd)(l)(rs)(ls)(Nil{})(cs)(c2)(u)(w)(a)(w0)(mo)(p)(k)(c)(hw)(h0)(hr)(st)(mi)(ba)(ov)(rr)(Rr2.ids(a, cs, no))(Rr2.ids(a, c2, no))(
        Rr2.told(g, rs, m, shown, notes, ss, l, s, e, nx, u, w, sz, To.new(g, rs, S.Cells{mz, shown, notes, ss}, u, w, sz, re, Rr2.recs.mem(rs, m, mz, shown, notes, ss, u, w, rn), Fz.fits.of(u, w, sz, mf))))(
        Rs.grows(g, q, rs, m, shown, notes, ss, l, s, e, nx, u, w, mo, ck, lay, of, en, hk, pa, h, rn, me))(Rr2.alone(l, g, r, rs, cs, s, e, nx, u))(Rs.check(l, g, q, rs, ls, m, shown, notes, ss, s, e, nx, u, w, mo, ck, lay, of, hk, pa, h, rn, st, mi, re, up, me))(body)(reads)

# LEMMA: the state without the task of the lane, over the save. Before it the lane has its entries, and behind it they do not count
def carried(+i: N.Far, +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +sl: List<&2, S.Lane>, +s: S.Space, +e: Nat, +nx: Nt.Wd, +u: Mm.Buffers, +w: Mm.Buffers, +t: S.Task, +xs: Ts(), +ys: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +pt: S.Point, +es: Qe.Es(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +w0: Nat, +p: U32, +k: U32, +c: U32,
  +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +lay: Gc.Layout.fine(N.Prog.layout(g)), +ws: Gc.Le(S.Watch.words(), Rl.Layout.start(N.Prog.layout(g))), +hk: Rs.Some.call(ck), up: E.Ends.up(u, w),
  mv: Rr2.Moves(g, l, rs, ls, Bare(t, xs, id, o, fs, l, pt, ys, ss, ck), S.Cells{m, shown, notes, sl}, s, e, nx, u, w, N.Turn{g, q, s0, r, e0, wd}), ha: Rr2.Has(g, q, Whole(t, xs, id, o, fs, l, pt, es, ys, ss, ck), S.Cells{m, shown, notes, sl}, u, G.Mode.many()),
  +on: S.All.once(Whole(t, xs, id, o, fs, l, pt, es, ys, ss, ck)), +dm: N.Done.mode(Con{t, Nil{}}, G.Mode.many()),
  body: Al.Body.but(Some{i}, N.Turn{g, q, s0, r, e0, wd}, l, Whole(t, xs, id, o, fs, l, pt, es, ys, ss, ck), S.Cells{m, shown, notes, sl}, u, G.Mode.many(), p, k, c), reads: Al.Reads(N.Turn{g, q, s0, r, e0, wd}, l, w0, Whole(t, xs, id, o, fs, l, pt, es, ys, ss, ck), S.Cells{m, shown, notes, sl}, u, G.Mode.many(), p, k, c)) ->
    Fs.But(Some{i}, N.Turn{g, q, s0, r, e0, wd}, l, w0, Bare(t, xs, id, o, fs, l, pt, ys, ss, ck), Ro2.Now(rs, S.Cells{m, shown, notes, sl}, l, s, e, nx), w, G.Mode.many(), p, k, c):
  +cs = {S.Cells{m, shown, notes, sl} : S.Cells}
  +a0 = {Bare(t, xs, id, o, fs, l, pt, ys, ss, ck) : S.All}
  +ts = {Qe.At(Con{t, xs}, id, o, fs, l, pt, es, ys) : Ts()}
  +us = {Qe.At(Con{t, xs}, id, o, fs, l, pt, Nil{}, ys) : Ts()}
  Gi.but(Some{i}, g, q, s0, r, e0, wd, l, w0, a0, Ro2.Now(rs, cs, l, s, e, nx), w, G.Mode.many(), p, k, c, rest.of(Some{i}, g, q, s0, r, e0, wd, l, rs, ls, m, shown, notes, sl, s, e, nx, u, w, a0, w0, G.Mode.many(), p, k, c, hw, h0, hr, hl, ro, lay, ws, hk, up, mv, has(g, q, t, xs, id, o, fs, l, pt, es, ys, ss, ck, cs, u, G.Mode.many(), ha),
    Qf.body(Some{i}, g, q, s0, r, e0, wd, l, ts, us, ss, ck, cs, u, p, k, c, Qe.less(t, xs, id, o, fs, l, pt, es, ys, ss, ck, G.Mode.many(), dm, on), body), Qf.reads(g, q, s0, r, e0, wd, l, w0, ts, us, ss, ck, cs, u, G.Mode.many(), p, k, c, Qe.buts(Con{t, xs}, id, o, fs, l, pt, es, ys), reads)))

# LEMMA: the same before the save, when the first lane has begun the next epoch
def off(+i: Fs.Far(), +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +j: Nat, +w0: Nat, +t: S.Task, +xs: Ts(), +ys: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +pt: S.Point, +es: Qe.Es(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +u: Mm.Buffers, +p: U32, +k: U32, +c: U32, +on: S.All.once(Whole(t, xs, id, o, fs, 1n+j, pt, es, ys, ss, ck)), +dm: N.Done.mode(Con{t, Nil{}}, G.Mode.none()),
  h: Fs.But.off(i, N.Turn{g, q, s0, r, e0, wd}, 1n+j, w0, Whole(t, xs, id, o, fs, 1n+j, pt, es, ys, ss, ck), cs, u, p, k, c)) -> Fs.But.off(i, N.Turn{g, q, s0, r, e0, wd}, 1n+j, w0, Bare(t, xs, id, o, fs, 1n+j, pt, ys, ss, ck), cs, u, p, k, c):
  Qf.off(i, g, q, s0, r, e0, wd, j, w0, t, Qe.At(xs, id, o, fs, 1n+j, pt, es, ys), Qe.At(xs, id, o, fs, 1n+j, pt, Nil{}, ys), ss, ck, cs, u, p, k, c, Qe.less(t, xs, id, o, fs, 1n+j, pt, es, ys, ss, ck, G.Mode.none(), dm, on), Qe.buts(xs, id, o, fs, 1n+j, pt, es, ys), h)
