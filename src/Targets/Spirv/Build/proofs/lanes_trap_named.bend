# A lane gives its offer back, with its cells named
# =================================================
#
# As LEMMA quits of ./lanes_quits_state.bend, for the cells cs and not for some cells: what ./lanes_stay_kind.bend asks of a turn names the cells behind it

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ./lanes_trap_grows.bend as Tg
import ./lanes_lane_call.bend as Lc
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re
import ./lanes_rest_others.bend as Ot
import ./lanes_rest_whole.bend as Wh
import ./lanes_all.bend as Al
import ./lanes_lost.bend as Lo
import ./lanes_fewer_task.bend as Ft
import ./lanes_fewer_state.bend as Fs
import ./lanes_quits_state.bend as Q


# the cells behind the turn are those before after one step
def Stepped(+g: N.Prog, +l: Nat, +cs: S.Cells, +ds: S.Cells) -> Data:
  Hp.Ex(Re.Recs(), rs => Gc.And(Re.Cells.step(N.Prog.layout(g), l, rs, Nil{}, cs, ds), Tg.Grow(N.Prog.layout(g), l, cs, ds)))

# the state, with cells that are one step from cs
def On(+i: N.Far, +t: N.Turn, +g: N.Prog, +l: Nat, +w0: Nat, +a: S.All, +w: Mm.Buffers, +cs: S.Cells) -> Data:
  Hp.Ex(S.Cells, ds => Gc.And(Lc.On.with(Some{i}, t, l, w0, a, w, ds), Stepped(g, l, cs, ds)))

def Off(+i: N.Far, +t: N.Turn, +g: N.Prog, +l: Nat, +w0: Nat, +a: S.All, +w: Mm.Buffers, +cs: S.Cells) -> Data:
  Hp.Ex(S.Cells, ds => Gc.And(Lc.Off.with(Some{i}, t, l, w0, a, w, ds), Stepped(g, l, cs, ds)))

def stepped(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +cs: S.Cells, +ds: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, h: Re.Step(g, l, rs, ls, Nil{}, cs, ds, u, w), +gr: Tg.Grow(N.Prog.layout(g), l, cs, ds)) -> Stepped(g, l, cs, ds):
  match h:
    case Tuple{_, Tuple{_, Tuple{+x, _}}}:
      (rs, (x, gr))

def on(+i: N.Far, +t: N.Turn, +g: N.Prog, +l: Nat, +w0: Nat, +a: S.All, +rs: Re.Recs(), +ls: List<&2, U32>, +cs: S.Cells, +ds: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, h: Lc.On.with(Some{i}, t, l, w0, a, w, ds), st: Re.Step(g, l, rs, ls, Nil{}, cs, ds, u, w), +gr: Tg.Grow(N.Prog.layout(g), l, cs, ds)) -> On(i, t, g, l, w0, a, w, cs):
  (ds, (h, stepped(g, l, rs, ls, cs, ds, u, w, st, gr)))

def off(+i: N.Far, +t: N.Turn, +g: N.Prog, +l: Nat, +w0: Nat, +a: S.All, +rs: Re.Recs(), +ls: List<&2, U32>, +cs: S.Cells, +ds: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, h: Lc.Off.with(Some{i}, t, l, w0, a, w, ds), st: Re.Step(g, l, rs, ls, Nil{}, cs, ds, u, w), +gr: Tg.Grow(N.Prog.layout(g), l, cs, ds)) -> Off(i, t, g, l, w0, a, w, cs):
  (ds, (h, stepped(g, l, rs, ls, cs, ds, u, w, st, gr)))

def Tasks() -> Data:
  List<&2, S.Task>

def fewer(+i: Fs.Far(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +ts: Re.Tasks(), +us: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32, le: Fs.Less(ts, us, ss, ck, l, G.Mode.many()), ow: Fs.Tasks.own(us, i, l, N.Turn{g, q, s, r, e, wd}, S.Said.ids(ss), cs, bs),
  so: Fs.Slot.own(l, N.Turn{g, q, s, r, e, wd}, S.All{us, ss, ck}, cs, bs, p, k, c), h: Fs.But(i, N.Turn{g, q, s, r, e, wd}, l, w0, S.All{ts, ss, ck}, cs, bs, G.Mode.many(), p, k, c)) -> Lc.On.with(i, N.Turn{g, q, s, r, e, wd}, l, w0, S.All{us, ss, ck}, bs, cs):
  match le h:
    case Tuple{Tuple{+y, +f}, Tuple{n, Tuple{+lf, Tuple{dm, on}}}} Tuple{Tuple{c1, c2}, Tuple{ta, Tuple{Tuple{sa, re}, Tuple{Tuple{Tuple{ec, sl}, la}, Tuple{Tuple{Tuple{b1, b2}, b3}, Tuple{Tuple{Tuple{_, me}, Tuple{Tuple{r1, Tuple{r2, r3}}, r4}}, Tuple{Tuple{x1, Tuple{x2, x3}}, x4}}}}}}}:
      +t = {N.Turn{g, q, s, r, e, wd} : N.Turn}
      Fs.close(i, g, q, s, r, e, wd, l, w0, us, ss, ck, cs, bs, p, k, c, ((c1, (c2, on)), Fs.tasks(us, i, l, t, S.Said.ids(ss), cs, bs, ow, (%y : N.Tasks.now.far(i, _, t, 1n+l, S.Said.ids(ss), cs, bs); ta))), sa, Fs.records(g, q, s, r, e, wd, l, ts, us, ss, ck, cs, bs, f, n, lf, re),
        Fs.heads(l, Nat.sub(N.Lanes.most(), 1n), g, q, s, r, e, wd, us, ss, ck, cs, bs, p, k, c, Fs.lanes(Nat.sub(N.Lanes.most(), 1n), ts, us, l, y, f, t, g, e, 1n+l, S.Said.ids(ss), cs, bs, p, k, c, la), Fs.echo.old(l, ts, us, f, t, N.Prog.two(g), bs, N.Cells.notes(cs), S.Said.ids(ss), ec), sl, Fs.idle.old(ts, us, l, g, cs, bs, y, r2), r3, so),
        ((Wh.boards(l, ts, us, l, K.le.refl(l), y, bs, N.Prog.two(g), r, e, b1), b2), b3), (dm, me), (r1, r4), (Fs.read(g, q, s, r, e, wd, l, w0, ts, us, bs, y, x1), (Wh.deal(g, q, s, r, e, wd, l, w0, ts, us, cs, bs, y, x2), x3)), x4)

def fewer.off(+i: Fs.Far(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +j: Nat, +w0: Nat, +t0: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32,
  le: Fs.Less(Con{t0, xs}, Con{t0, ys}, ss, ck, 1n+j, G.Mode.none()), +y1: Wh.Buts(xs, ys, 1n+j), ow: Fs.Tasks.own(ys, None{}, 1n+j, N.Turn{g, q, s, r, e, wd}, S.Said.ids(ss), cs, bs), so: Fs.Slot.own(1n+j, N.Turn{g, q, s, r, e, wd}, S.All{Con{t0, ys}, ss, ck}, cs, bs, p, k, c),
  h: Fs.But.off(i, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, S.All{Con{t0, xs}, ss, ck}, cs, bs, p, k, c)) -> Lc.Off.with(i, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, S.All{Con{t0, ys}, ss, ck}, bs, cs):
  match le h:
    case Tuple{Tuple{+y, +f}, Tuple{n, Tuple{+lf, Tuple{_, on}}}} Tuple{Tuple{c1, Tuple{c2, c3}}, Tuple{ta, Tuple{Tuple{sa, re}, Tuple{Tuple{Tuple{ec, sl}, la}, Tuple{Tuple{Tuple{x1, Tuple{x2, x3}}, Tuple{z1, z2}}, pr}}}}}:
      +t = {N.Turn{g, q, s, r, e, wd} : N.Turn}
      +ts = {Con{t0, xs} : Re.Tasks()}
      +us = {Con{t0, ys} : Re.Tasks()}
      (p, (k, (c, (((c1, ((c2, c3), on)), (Fs.tasks(ys, None{}, 1n+j, t, S.Said.ids(ss), cs, bs, ow, (%y1 : N.Tasks.now.far(None{}, _, t, 2n+j, S.Said.ids(ss), cs, bs); ta)), (sa, (Fs.records(g, q, s, r, e, wd, 1n+j, ts, us, ss, ck, cs, bs, f, n, lf, re), ((Fs.echo.old(1n+j, ts, us, f, t, N.Prog.two(g), bs, N.Cells.notes(cs), S.Said.ids(ss), ec), sl),
        Ot.fill(Nat.sub(N.Lanes.most(), 1n), t, g, e, j, us, S.Said.ids(ss), 2n+j, cs, bs, p, k, c, Fs.lanes(Nat.sub(N.Lanes.most(), 1n), ts, us, 1n+j, y, f, t, g, e, 2n+j, S.Said.ids(ss), cs, bs, p, k, c, la), so)))))),
          ((Fs.read(g, q, s, r, e, wd, 1n+j, w0, ts, us, bs, y, x1), (Wh.deal(g, q, s, r, e, wd, 1n+j, w0, ts, us, cs, bs, y, x2), x3)), ((Fs.program(i, g, q, r, e, t0, xs, ys, ss, ck, cs, bs, pr), z1), z2))))))

# LEMMA
def quits(+i: Fs.Far(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +t: S.Task, +xs: Q.Tasks(), +ys: Q.Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +pt: S.Point, +es: List<&2, S.Entry>, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32,
  +oa: S.All.once(S.All{Q.Bef(t, xs, Q.Work(id, o, fs, l, pt, es), ys), ss, ck}), +ob: S.All.once(S.All{Q.Aft(t, xs, ys), ss, ck}), dm: N.Done.mode(Q.Bef(t, xs, Q.Work(id, o, fs, l, pt, es), ys), G.Mode.many()), hb: S.Yes(U32.is_lt(r, 2)),
  pk: Q.Parked(l, i, N.Turn{g, q, s, r, e, wd}, S.Said.ids(ss), cs, bs, t), +nh: S.Note.is(bs, id, U32.sub(5, U32.add(2, N.Other(r))), 3), so: Q.Slot(l, g, e, N.Other(r), id, cs, bs, p, k, c), +h: Fs.But(i, N.Turn{g, q, s, r, e, wd}, l, w0, S.All{Q.Bef(t, xs, Q.Work(id, o, fs, l, pt, es), ys), ss, ck}, cs, bs, G.Mode.many(), p, k, c)) ->
  Lc.On.with(i, N.Turn{g, q, s, r, e, wd}, l, w0, S.All{Q.Aft(t, xs, ys), ss, ck}, bs, cs):
  +w = {Q.Work(id, o, fs, l, pt, es) : S.Task}
  +zs = {Con{t, xs} : Q.Tasks()}
  +us = {Q.Aft(t, xs, ys) : Q.Tasks()}
  +more = {List.append(&2, S.Task, xs, ys) : Q.Tasks()}
  +fa = Q.facts(i, g, q, s, r, e, wd, l, w0, Q.Bef(t, xs, w, ys), ss, ck, cs, bs, G.Mode.many(), p, k, c, h)
  +op = Lo.fst(N.Opens.now(N.Tasks.open(Q.Bef(t, xs, w, ys)), N.Turn{g, q, s, r, e, wd}, 1n+l, List.append(&2, Nat, S.Tasks.owns(Q.Bef(t, xs, w, ys)), S.Said.ids(ss)), bs), N.Noted(N.Numbers(S.All{Q.Bef(t, xs, w, ys), ss, ck}), N.Cells.notes(cs)), fa)
  +no = Lo.snd(N.Opens.now(N.Tasks.open(Q.Bef(t, xs, w, ys)), N.Turn{g, q, s, r, e, wd}, 1n+l, List.append(&2, Nat, S.Tasks.owns(Q.Bef(t, xs, w, ys)), S.Said.ids(ss)), bs), N.Noted(N.Numbers(S.All{Q.Bef(t, xs, w, ys), ss, ck}), N.Cells.notes(cs)), fa)
  +nl = Q.no.lane(zs, ys, id, o, fs, l, pt, es, Q.once.lanes(S.All{Q.Bef(t, xs, w, ys), ss, ck}, oa))
  fewer(i, g, q, s, r, e, wd, l, w0, Q.Bef(t, xs, w, ys), us, ss, ck, cs, bs, p, k, c, Q.less(t, xs, ys, id, o, fs, l, pt, es, ss, ck, G.Mode.many(), dm, ob),
    Q.own.of(t, l, more, ss, ck, i, N.Turn{g, q, s, r, e, wd}, S.Said.ids(ss), cs, bs, Q.once.tops(t, more, ss, ck, ob), nl, pk),
    Q.slot(l, g, q, s, r, e, wd, zs, ys, id, o, fs, pt, es, ss, ck, cs, bs, p, k, c, Q.once.owns(S.All{Q.Bef(t, xs, w, ys), ss, ck}, oa), Q.bank(r, hb), nl, nh, Q.noted(zs, ys, id, o, fs, l, pt, es, ss, ck, N.Cells.notes(cs), no), op, so), h)

# LEMMA
def quits.off(+i: Fs.Far(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +j: Nat, +w0: Nat, +t: S.Task, +xs: Q.Tasks(), +ys: Q.Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +pt: S.Point, +es: List<&2, S.Entry>, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32,
  +oa: S.All.once(S.All{Q.Bef(t, xs, Q.Work(id, o, fs, 1n+j, pt, es), ys), ss, ck}), +ob: S.All.once(S.All{Q.Aft(t, xs, ys), ss, ck}), hb: S.Yes(U32.is_lt(r, 2)), +nh: S.Note.is(bs, id, U32.sub(5, U32.add(2, N.Other(r))), 3), so: Q.Slot(1n+j, g, e, N.Other(r), id, cs, bs, p, k, c),
  +h: Fs.But.off(i, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, S.All{Q.Bef(t, xs, Q.Work(id, o, fs, 1n+j, pt, es), ys), ss, ck}, cs, bs, p, k, c)) -> Lc.Off.with(i, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, S.All{Q.Aft(t, xs, ys), ss, ck}, bs, cs):
  +l = {1n+j : Nat}
  +w = {Q.Work(id, o, fs, 1n+j, pt, es) : S.Task}
  +zs = {Con{t, xs} : Q.Tasks()}
  +more = {List.append(&2, S.Task, xs, ys) : Q.Tasks()}
  +fa = Q.facts.off(i, g, q, s, r, e, wd, 1n+j, w0, Q.Bef(t, xs, w, ys), ss, ck, cs, bs, p, k, c, h)
  +op = Lo.fst(N.Opens.now(N.Tasks.open(Q.Bef(t, xs, w, ys)), N.Turn{g, q, s, r, e, wd}, 2n+j, List.append(&2, Nat, S.Tasks.owns(Q.Bef(t, xs, w, ys)), S.Said.ids(ss)), bs), N.Noted(N.Numbers(S.All{Q.Bef(t, xs, w, ys), ss, ck}), N.Cells.notes(cs)), fa)
  +no = Lo.snd(N.Opens.now(N.Tasks.open(Q.Bef(t, xs, w, ys)), N.Turn{g, q, s, r, e, wd}, 2n+j, List.append(&2, Nat, S.Tasks.owns(Q.Bef(t, xs, w, ys)), S.Said.ids(ss)), bs), N.Noted(N.Numbers(S.All{Q.Bef(t, xs, w, ys), ss, ck}), N.Cells.notes(cs)), fa)
  +nl = Q.no.lane(zs, ys, id, o, fs, 1n+j, pt, es, Q.once.lanes(S.All{Q.Bef(t, xs, w, ys), ss, ck}, oa))
  fewer.off(i, g, q, s, r, e, wd, j, w0, t, Al.Tasks.at(xs, w, ys), more, ss, ck, cs, bs, p, k, c, Q.less.off(t, xs, ys, id, o, fs, 1n+j, pt, es, ss, ck, ob), Ft.buts(xs, id, o, fs, 1n+j, pt, es, ys),
    Q.none.own(more, None{}, 1n+j, N.Turn{g, q, s, r, e, wd}, S.Said.ids(ss), cs, bs, Lo.snd(S.Tasks.lead(Con{t, more}), S.Tasks.help(more), Q.once.tops(t, more, ss, ck, ob)), Q.rest.once(1n+j, t, more, nl)),
    Q.slot(1n+j, g, q, s, r, e, wd, zs, ys, id, o, fs, pt, es, ss, ck, cs, bs, p, k, c, Q.once.owns(S.All{Q.Bef(t, xs, w, ys), ss, ck}, oa), Q.bank(r, hb), nl, nh, Q.noted(zs, ys, id, o, fs, 1n+j, pt, es, ss, ck, N.Cells.notes(cs), no), op, so), h)
