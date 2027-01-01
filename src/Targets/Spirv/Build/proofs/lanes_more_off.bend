# The state "off" with more offers
# ================================
#
# ./lanes_more_on.bend for a helper that makes its turn when the first lane has ended the epoch.
#
#   off   LEMMA

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_rest_others.bend as Ot
import ./lanes_rest_root.bend as Ro
import ./lanes_rest_off_but.bend as Bu
import ./lanes_rest_off.bend as Of
import ./lanes_rest_join.bend as Rj
import ./lanes_rest_whole.bend as Wh
import ./lanes_lane_call.bend as Lc
import ./lanes_fewer.bend as Fw
import ./lanes_fewer_state.bend as Fs
import ./lanes_more_state.bend as Mo
import ./lanes_more_tasks.bend as Mt
import ./lanes_more_on.bend as Mn

# what the turn did, as Off.law of ./lanes_rest_off.bend asks it
def Turned(t: N.Turn, +j: Nat, +ls: List<&2, U32>, +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +a: S.All) -> Data:
  match t:
    case N.Turn{+g, +q, +s, +r, +e, +wd}:
      Gc.And(Gc.And(Re.Step(g, 1n+j, Nil{}, ls, Nil{}, cs, cs2, u, w), Re.Links.miss(ls)), Gc.And(Gc.And(Re.Echo.right(g, 1n+j, ls, S.Tasks.owns(N.All.tasks(a)), u, w), Al.Told.new(g, Nil{}, cs, cs2, w)),
        Gc.And(Gc.And(Al.Ids.noted(a, cs), Al.Ids.noted(a, cs2)), Gc.And(Bu.Grew(j, g, q, Nil{}, cs, cs2), Ro.Alone.right(1n+j, g, r, Nil{}, cs, cs2, u)))))

# what the state says of the cells, and of the other lanes
def facts(+nr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +j: Nat, +w0: Nat, +t0: S.Task, +xs: Mt.Ts(), +ys: Mt.Ts(), +ow: Maybe<&2, S.Own>, +cl: Ss.Call, +es: Mo.Es(), +ds: Mo.Es(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +ls: List<&2, U32>, +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +p: U32, +k: U32, +c: U32, h: Fs.But.off(nr, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, S.All{Con{t0, Mt.At(xs, 1n+j, ow, cl, es, ys)}, ss, ck}, cs, u, p, k, c)) -> Gc.And(Gc.And(N.Cells.real(N.Prog.layout(g), u, cs), Gc.And(Hp.Ex(U32, m => N.Pieces.are(u, N.Prog.two(g), m, p, k, c, cs)), N.Class.now(u, N.Prog.two(g)))), Mn.Heads(N.Turn{g, q, s, r, e, wd}, 1n+j, Con{t0, Mt.At(xs, 1n+j, ow, cl, es, ys)}, S.Said.ids(ss), cs, u, p, k, c)):
  match h:
    case Tuple{Tuple{Tuple{_, Tuple{re, _}}, _}, Tuple{_, Tuple{_, Tuple{Tuple{ec, la}, Tuple{Tuple{Tuple{_, Tuple{_, Tuple{_, pi}}}, Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{kl, _}}}, _}}}, _}}}}}:
      ((re, (pi, kl)), (ec, la))

# the state whole again: the numbers of both, and all that the turn left
def close(+nr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +j: Nat, +w0: Nat, +t0: S.Task, +xs: Mt.Ts(), +ys: Mt.Ts(), +ow: Maybe<&2, S.Own>, +cl: Ss.Call, +es: Mo.Es(), +ds: Mo.Es(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +ls: List<&2, U32>, +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +p: U32, +k: U32, +c: U32, own: Fs.Tasks.own(Mt.At(xs, 1n+j, ow, cl, Mt.More(es, ds), ys), None{}, 1n+j, N.Turn{g, q, s, r, e, wd}, S.Said.ids(ss), cs2, w), slot: Fs.Slot.own(1n+j, N.Turn{g, q, s, r, e, wd}, S.All{Con{t0, Mt.At(xs, 1n+j, ow, cl, Mt.More(es, ds), ys)}, ss, ck}, cs2, w, p, k, c),
  +y1: Wh.Buts(Mt.At(xs, 1n+j, ow, cl, es, ys), Mt.At(xs, 1n+j, ow, cl, Mt.More(es, ds), ys), 1n+j), +y2: Wh.Buts(Con{t0, Mt.At(xs, 1n+j, ow, cl, es, ys)}, Con{t0, Mt.At(xs, 1n+j, ow, cl, Mt.More(es, ds), ys)}, 1n+j), on: S.All.once(S.All{Con{t0, Mt.At(xs, 1n+j, ow, cl, Mt.More(es, ds), ys)}, ss, ck}), sm: Mt.Same(Mo.Fake(1n+j, ds, Con{t0, Mt.At(xs, 1n+j, ow, cl, es, ys)}), Con{t0, Mt.At(xs, 1n+j, ow, cl, Mt.More(es, ds), ys)}, ss, ck, 1n+j), rc: Fs.Records.but(N.Turn{g, q, s, r, e, wd}, 1n+j, S.All{Mo.Fake(1n+j, ds, Con{t0, Mt.At(xs, 1n+j, ow, cl, es, ys)}), ss, ck}, cs2, w), he: Mn.Heads(N.Turn{g, q, s, r, e, wd}, 1n+j, Mo.Fake(1n+j, ds, Con{t0, Mt.At(xs, 1n+j, ow, cl, es, ys)}), S.Said.ids(ss), cs2, w, p, k, c), h: Fs.But.off(nr, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, S.All{Con{t0, Mt.At(xs, 1n+j, ow, cl, es, ys)}, ss, ck}, cs2, w, p, k, c)) -> Lc.Off.with(nr, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, S.All{Con{t0, Mt.At(xs, 1n+j, ow, cl, Mt.More(es, ds), ys)}, ss, ck}, w, cs2):
  match sm rc he h:
    case Tuple{Tuple{+y, +f}, Tuple{n, +lf}} Tuple{sa, re} Tuple{ec, la} Tuple{Tuple{c1, Tuple{c2, c3}}, Tuple{ta, Tuple{_, Tuple{_, Tuple{Tuple{Tuple{x1, Tuple{x2, x3}}, Tuple{z1, z2}}, pr}}}}}:
      +t = {N.Turn{g, q, s, r, e, wd} : N.Turn}
      +ts = {Con{t0, Mt.At(xs, 1n+j, ow, cl, es, ys)} : Re.Tasks()}
      +rs = {Mt.At(xs, 1n+j, ow, cl, Mt.More(es, ds), ys) : Re.Tasks()}
      +us = {Con{t0, rs} : Re.Tasks()}
      +fk = {Mo.Fake(1n+j, ds, Con{t0, Mt.At(xs, 1n+j, ow, cl, es, ys)}) : Re.Tasks()}
      +sd = S.Said.ids(ss)
      (p, (k, (c, (((c1, ((c2, c3), on)), (Fs.tasks(rs, None{}, 1n+j, t, sd, cs2, w, own, (%y1 : N.Tasks.now.far(None{}, _, t, 2n+j, sd, cs2, w); ta)), (sa, (Fs.records(g, q, s, r, e, wd, 1n+j, fk, us, ss, ck, cs2, w, f, n, lf, re), (Fs.echo.old(1n+j, fk, us, f, t, N.Prog.two(g), w, N.Cells.notes(cs2), sd, ec),
        Ot.fill(Nat.sub(N.Lanes.most(), 1n), t, g, e, j, us, sd, 2n+j, cs2, w, p, k, c, Fs.lanes(Nat.sub(N.Lanes.most(), 1n), fk, us, 1n+j, y, f, t, g, e, 2n+j, sd, cs2, w, p, k, c, la), slot)))))),
          ((Fs.read(g, q, s, r, e, wd, 1n+j, w0, ts, us, w, y2, x1), (Wh.deal(g, q, s, r, e, wd, 1n+j, w0, ts, us, cs2, w, y2, x2), x3)), ((Fs.program(nr, g, q, r, e, t0, Mt.At(xs, 1n+j, ow, cl, es, ys), rs, ss, ck, cs2, w, pr), z1), z2))))))

def recs(+nr: Maybe<&2, N.Far>, +t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32, h: Fs.But.off(nr, t, l, w0, a, cs, bs, p, k, c)) -> Fs.Records.but(t, l, a, cs, bs):
  match h:
    case Tuple{_, Tuple{_, Tuple{x, _}}}:
      x

def others(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +j: Nat, +ls: List<&2, U32>, +ds: Mo.Es(), +ts: Re.Tasks(), +said: Re.Nats(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +p: U32, +k: U32, +c: U32, +hw: Gc.Le(wd, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +st: Re.Step(g, 1n+j, Nil{}, ls, Nil{}, cs, cs2, u, w), +mi: Re.Links.miss(ls), +over: Re.Echo.over(g, 1n+j, ls, u), +od: Mo.Olds(ds, N.Cells.notes(cs)), x: Gc.And(N.Cells.real(N.Prog.layout(g), u, cs), Gc.And(Hp.Ex(U32, m => N.Pieces.are(u, N.Prog.two(g), m, p, k, c, cs)), N.Class.now(u, N.Prog.two(g)))), h: Mn.Heads(N.Turn{g, q, s, r, e, wd}, 1n+j, ts, said, cs, u, p, k, c)) -> Mn.Heads(N.Turn{g, q, s, r, e, wd}, 1n+j, Mo.Fake(1n+j, ds, ts), said, cs2, w, p, k, c):
  match x:
    case Tuple{+re, Tuple{Tuple{+m, pi}, kl}}:
      Mn.heads(g, q, s, r, e, wd, 1n+j, ls, ds, ts, said, cs, cs2, u, w, m, p, k, c, hw, hr, st, mi, over, re, pi, kl, od, h)

def join(+nr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +j: Nat, +w0: Nat, +t0: S.Task, +xs: Mt.Ts(), +ys: Mt.Ts(), +ow: Maybe<&2, S.Own>, +cl: Ss.Call, +es: Mo.Es(), +ds: Mo.Es(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +ls: List<&2, U32>, +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +p: U32, +k: U32, +c: U32, nw: Mo.Recs(ds, Con{t0, Mt.At(xs, 1n+j, ow, cl, es, ys)}, S.Said.ids(ss), N.Turn{g, q, s, r, e, wd}, 1n+j, cs2, w), own: Fs.Tasks.own(Mt.At(xs, 1n+j, ow, cl, Mt.More(es, ds), ys), None{}, 1n+j, N.Turn{g, q, s, r, e, wd}, S.Said.ids(ss), cs2, w), slot: Fs.Slot.own(1n+j, N.Turn{g, q, s, r, e, wd}, S.All{Con{t0, Mt.At(xs, 1n+j, ow, cl, Mt.More(es, ds), ys)}, ss, ck}, cs2, w, p, k, c), on: S.All.once(S.All{Con{t0, Mt.At(xs, 1n+j, ow, cl, Mt.More(es, ds), ys)}, ss, ck}), he: Mn.Heads(N.Turn{g, q, s, r, e, wd}, 1n+j, Mo.Fake(1n+j, ds, Con{t0, Mt.At(xs, 1n+j, ow, cl, es, ys)}), S.Said.ids(ss), cs2, w, p, k, c), +h: Fs.But.off(nr, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, S.All{Con{t0, Mt.At(xs, 1n+j, ow, cl, es, ys)}, ss, ck}, cs2, w, p, k, c)) -> Lc.Off.with(nr, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, S.All{Con{t0, Mt.At(xs, 1n+j, ow, cl, Mt.More(es, ds), ys)}, ss, ck}, w, cs2):
  +more = Mt.More(es, ds)
  close(nr, g, q, s, r, e, wd, j, w0, t0, xs, ys, ow, cl, es, ds, ss, ck, ls, cs, cs2, u, w, p, k, c, own, slot, Mt.but(xs, 1n+j, ow, cl, es, more, ys), Mt.but(Con{t0, xs}, 1n+j, ow, cl, es, more, ys), on, Mt.same(Con{t0, xs}, 1n+j, ow, cl, es, ds, ys, ss, ck),
    Mo.records(g, q, s, r, e, wd, 1n+j, ds, Con{t0, Mt.At(xs, 1n+j, ow, cl, es, ys)}, ss, ck, cs2, w, nw, recs(nr, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, S.All{Con{t0, Mt.At(xs, 1n+j, ow, cl, es, ys)}, ss, ck}, cs2, w, p, k, c, h)), he, h)

def turn(+nr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +j: Nat, +w0: Nat, +t0: S.Task, +xs: Mt.Ts(), +ys: Mt.Ts(), +ow: Maybe<&2, S.Own>, +cl: Ss.Call, +es: Mo.Es(), +ds: Mo.Es(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +ls: List<&2, U32>, +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +p: U32, +k: U32, +c: U32, +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), tu: Turned(N.Turn{g, q, s, r, e, wd}, j, ls, cs, cs2, u, w, S.All{Con{t0, Mt.At(xs, 1n+j, ow, cl, es, ys)}, ss, ck}), x: Gc.And(Gc.And(N.Cells.real(N.Prog.layout(g), u, cs), Gc.And(Hp.Ex(U32, m => N.Pieces.are(u, N.Prog.two(g), m, p, k, c, cs)), N.Class.now(u, N.Prog.two(g)))), Mn.Heads(N.Turn{g, q, s, r, e, wd}, 1n+j, Con{t0, Mt.At(xs, 1n+j, ow, cl, es, ys)}, S.Said.ids(ss), cs, u, p, k, c)), +od: Mo.Olds(ds, N.Cells.notes(cs)), nw: Mo.Recs(ds, Con{t0, Mt.At(xs, 1n+j, ow, cl, es, ys)}, S.Said.ids(ss), N.Turn{g, q, s, r, e, wd}, 1n+j, cs2, w), on: S.All.once(S.All{Con{t0, Mt.At(xs, 1n+j, ow, cl, Mt.More(es, ds), ys)}, ss, ck}), +o0: S.All.once(S.All{Con{t0, Mt.At(xs, 1n+j, ow, cl, es, ys)}, ss, ck}), own: Fs.Tasks.own(Mt.At(xs, 1n+j, ow, cl, Mt.More(es, ds), ys), None{}, 1n+j, N.Turn{g, q, s, r, e, wd}, S.Said.ids(ss), cs2, w), slot: Fs.Slot.own(1n+j, N.Turn{g, q, s, r, e, wd}, S.All{Con{t0, Mt.At(xs, 1n+j, ow, cl, Mt.More(es, ds), ys)}, ss, ck}, cs2, w, p, k, c), h: Fs.But.off(nr, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, S.All{Con{t0, Mt.At(xs, 1n+j, ow, cl, es, ys)}, ss, ck}, cs, u, p, k, c)) -> Lc.Off.with(nr, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, S.All{Con{t0, Mt.At(xs, 1n+j, ow, cl, Mt.More(es, ds), ys)}, ss, ck}, w, cs2):
  ((+st, +mi), ((+over, tn), ((n1, n2), (gr, ar)))) = tu
  (x1, x2) = x
  +ts = {Con{t0, Mt.At(xs, 1n+j, ow, cl, es, ys)} : Re.Tasks()}
  +a = {S.All{Con{t0, Mt.At(xs, 1n+j, ow, cl, es, ys)}, ss, ck} : S.All}
  join(nr, g, q, s, r, e, wd, j, w0, t0, xs, ys, ow, cl, es, ds, ss, ck, ls, cs, cs2, u, w, p, k, c, nw, own, slot, on, others(g, q, s, r, e, wd, j, ls, ds, ts, S.Said.ids(ss), cs, cs2, u, w, p, k, c, hw, hr, st, mi, Re.right.over(g, 1n+j, ls, S.Tasks.owns(ts), u, w, over), od, x1, x2),
    Of.off()(nr)(g)(q)(s)(r)(e)(wd)(j)(Nil{})(ls)(Nil{})(cs)(cs2)(u)(w)(a)(w0)(p)(k)(c)(hw)(h0)(hr)(st)(mi)(over)((Unit{}, ((Unit{}, Unit{}), (Unit{}, (Unit{}, Unit{})))))(n1)(n2)(tn)(gr)(ar)(Inl{{==}})(o0)(h))

# LEMMA
def off(+nr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +j: Nat, +w0: Nat, +t0: S.Task, +xs: Mt.Ts(), +ys: Mt.Ts(), +ow: Maybe<&2, S.Own>, +cl: Ss.Call, +es: Mo.Es(), +ds: Mo.Es(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +ls: List<&2, U32>, +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +p: U32, +k: U32, +c: U32, +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), tu: Turned(N.Turn{g, q, s, r, e, wd}, j, ls, cs, cs2, u, w, S.All{Con{t0, Mt.At(xs, 1n+j, ow, cl, es, ys)}, ss, ck}), +od: Mo.Olds(ds, N.Cells.notes(cs)), nw: Mo.Recs(ds, Con{t0, Mt.At(xs, 1n+j, ow, cl, es, ys)}, S.Said.ids(ss), N.Turn{g, q, s, r, e, wd}, 1n+j, cs2, w), on: S.All.once(S.All{Con{t0, Mt.At(xs, 1n+j, ow, cl, Mt.More(es, ds), ys)}, ss, ck}), +o0: S.All.once(S.All{Con{t0, Mt.At(xs, 1n+j, ow, cl, es, ys)}, ss, ck}), own: Fs.Tasks.own(Mt.At(xs, 1n+j, ow, cl, Mt.More(es, ds), ys), None{}, 1n+j, N.Turn{g, q, s, r, e, wd}, S.Said.ids(ss), cs2, w), slot: Fs.Slot.own(1n+j, N.Turn{g, q, s, r, e, wd}, S.All{Con{t0, Mt.At(xs, 1n+j, ow, cl, Mt.More(es, ds), ys)}, ss, ck}, cs2, w, p, k, c), +h: Fs.But.off(nr, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, S.All{Con{t0, Mt.At(xs, 1n+j, ow, cl, es, ys)}, ss, ck}, cs, u, p, k, c)) -> Lc.Off.with(nr, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, S.All{Con{t0, Mt.At(xs, 1n+j, ow, cl, Mt.More(es, ds), ys)}, ss, ck}, w, cs2):
  turn(nr, g, q, s, r, e, wd, j, w0, t0, xs, ys, ow, cl, es, ds, ss, ck, ls, cs, cs2, u, w, p, k, c, hw, h0, hr, tu, facts(nr, g, q, s, r, e, wd, j, w0, t0, xs, ys, ow, cl, es, ds, ss, ck, ls, cs, cs2, u, w, p, k, c, h), od, nw, on, o0, own, slot, h)
