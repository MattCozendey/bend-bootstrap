import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_holds.bend as H
import ./lanes_lane.bend as L
import ./lanes_first_step.bend as Fz
import ./lanes_ground.bend as E
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_rest_join.bend as Rj
import ./lanes_rest_real.bend as Rr
import ./lanes_rest_told_only.bend as To
import ./lanes_rest_whole.bend as Wh
import ./lanes_fewer.bend as Fw
import ./lanes_fewer_state.bend as Fs
import ./lanes_room.bend as Ro2
import ./lanes_room_gives.bend as Gi
import ./lanes_room_rest.bend as Rr2
import ./lanes_room_state.bend as Rs
import ./lanes_quits_apart.bend as Qa

# The state without the entries of a lane
# =======================================
#
# A lane that gives its work back leaves its entries before it writes in their records (./lanes_quits_apart.bend). LEMMA body, off: the state but for the lane holds without them. LEMMA but: and it holds behind the save.

def Tasks() -> Data:
  List<&2, S.Task>

def Es() -> Data:
  List<&2, S.Entry>

def ground(l: Nat, +ts: Tasks(), +us: Tasks(), +g: N.Prog, +cs: S.Cells, +bs: Mm.Buffers, +r: U32, +y: Wh.Buts(ts, us, l), h: Al.Not.first(l, Gc.And(N.Root.idle(g, ts, cs, bs), N.Echo.first(1n, bs, N.Prog.two(g), r)))) -> Al.Not.first(l, Gc.And(N.Root.idle(g, us, cs, bs), N.Echo.first(1n, bs, N.Prog.two(g), r))):
  match l y h:
    case 0n _ _:
      Unit{}
    case 1n++i +y h:
      %Wh.busy(ts, us, 1n+i, 0n, {==}, y) : Gc.And(Wh.Root.of(g, _, cs, bs), N.Echo.first(1n, bs, N.Prog.two(g), r))
      h

def echo(l: Nat, +ts: Tasks(), +us: Tasks(), +f: Fw.Few(ts, us), +t: N.Turn, +two: Nat, +bs: Mm.Buffers, +notes: Re.Spots(), +said: Re.Nats(), h: Al.Not.first(l, N.Echo.now(t, 1n+l, two, bs, bs, notes, ts, said))) -> Al.Not.first(l, N.Echo.now(t, 1n+l, two, bs, bs, notes, us, said)):
  match l h:
    case 0n _:
      Unit{}
    case 1n+i h:
      Fw.echo(t, 2n+i, two, bs, bs, notes, ts, us, said, f, h)

# LEMMA
def body(+nr: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +ts: Tasks(), +us: Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32, le: Fs.Less(ts, us, ss, ck, l, G.Mode.many()),
  h: Al.Body.but(nr, N.Turn{g, q, s, r, e, wd}, l, S.All{ts, ss, ck}, cs, bs, G.Mode.many(), p, k, c)) -> Al.Body.but(nr, N.Turn{g, q, s, r, e, wd}, l, S.All{us, ss, ck}, cs, bs, G.Mode.many(), p, k, c):
  match le h:
    case Tuple{Tuple{+y, +f}, Tuple{n, Tuple{+lf, Tuple{dm, on}}}} Tuple{Tuple{Tuple{c1, Tuple{c2, _}}, Tuple{ta, Tuple{sa, Tuple{re, Tuple{ec, la}}}}}, Tuple{Tuple{Tuple{b1, b2}, b3}, Tuple{Tuple{_, Tuple{_, as}}, Tuple{me, Tuple{Tuple{r1, r2}, r3}}}}}:
      +t = {N.Turn{g, q, s, r, e, wd} : N.Turn}
      +vs = {S.Said.ids(ss) : Re.Nats()}
      (((c1, (c2, on)), ((%y : N.Tasks.now.far(nr, _, t, 1n+l, vs, cs, bs); ta), (sa, (Fs.records(g, q, s, r, e, wd, l, ts, us, ss, ck, cs, bs, f, n, lf, re),
          (echo(l, ts, us, f, t, N.Prog.two(g), bs, N.Cells.notes(cs), vs, ec), Fs.lanes(Nat.sub(N.Lanes.most(), 1n), ts, us, l, y, f, t, g, e, 1n+l, vs, cs, bs, p, k, c, la)))))),
        (((Wh.boards(l, ts, us, l, K.le.refl(l), y, bs, N.Prog.two(g), r, e, b1), b2), b3), ((Inl{{==}}, (dm, as)), (me, ((r1, ground(l, ts, us, g, cs, bs, r, y, r2)), r3)))))

def reads(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +ts: Tasks(), +us: Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +bs: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, +y: Wh.Buts(ts, us, l),
  h: Al.Reads(N.Turn{g, q, s, r, e, wd}, l, w0, S.All{ts, ss, ck}, cs, bs, m, p, k, c)) -> Al.Reads(N.Turn{g, q, s, r, e, wd}, l, w0, S.All{us, ss, ck}, cs, bs, m, p, k, c):
  match h:
    case Tuple{Tuple{x1, Tuple{x2, x3}}, x4}:
      ((Fs.read(g, q, s, r, e, wd, l, w0, ts, us, bs, y, x1), (Wh.deal(g, q, s, r, e, wd, l, w0, ts, us, cs, bs, y, x2), x3)), x4)

def near(+ts: Tasks(), +us: Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +l: Nat, +m: U32, le: Fs.Less(ts, us, ss, ck, l, m)) -> Wh.Buts(ts, us, l):
  match le:
    case Tuple{Tuple{y, _}, _}:
      y

# LEMMA. The program is the same one
def off(+i: Fs.Far(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +j: Nat, +w0: Nat, +t0: S.Task, +xs: Tasks(), +ys: Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32,
  le: Fs.Less(Con{t0, xs}, Con{t0, ys}, ss, ck, 1n+j, G.Mode.none()), +y1: Wh.Buts(xs, ys, 1n+j), h: Fs.But.off(i, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, S.All{Con{t0, xs}, ss, ck}, cs, bs, p, k, c)) -> Fs.But.off(i, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, S.All{Con{t0, ys}, ss, ck}, cs, bs, p, k, c):
  match le h:
    case Tuple{Tuple{+y, +f}, Tuple{n, Tuple{+lf, Tuple{_, _}}}} Tuple{c1, Tuple{ta, Tuple{Tuple{sa, re}, Tuple{Tuple{ec, la}, Tuple{Tuple{Tuple{x1, Tuple{x2, x3}}, zz}, pr}}}}}:
      +t = {N.Turn{g, q, s, r, e, wd} : N.Turn}
      +ts = {Con{t0, xs} : Tasks()}
      +us = {Con{t0, ys} : Tasks()}
      +vs = {S.Said.ids(ss) : Re.Nats()}
      (c1, ((%y1 : N.Tasks.now.far(None{}, _, t, 2n+j, vs, cs, bs); ta), ((sa, Fs.records(g, q, s, r, e, wd, 1n+j, ts, us, ss, ck, cs, bs, f, n, lf, re)), ((Fs.echo.old(1n+j, ts, us, f, t, N.Prog.two(g), bs, N.Cells.notes(cs), vs, ec), Fs.lanes(Nat.sub(N.Lanes.most(), 1n), ts, us, 1n+j, y, f, t, g, e, 2n+j, vs, cs, bs, p, k, c, la)),
        (((Fs.read(g, q, s, r, e, wd, 1n+j, w0, ts, us, bs, y, x1), (Wh.deal(g, q, s, r, e, wd, 1n+j, w0, ts, us, cs, bs, y, x2), x3)), zz), Fs.program(i, g, q, r, e, t0, xs, ys, ss, ck, cs, bs, pr))))))

def has(+g: N.Prog, +q: Ss.Fix, +ts: Tasks(), +us: Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +u: Mm.Buffers, +l: Nat, +m: U32, le: Fs.Less(ts, us, ss, ck, l, m), h: Rr2.Has(g, q, S.All{ts, ss, ck}, cs, u, m)) -> Rr2.Has(g, q, S.All{us, ss, ck}, cs, u, m):
  match le h:
    case Tuple{_, Tuple{n, Tuple{_, Tuple{_, on}}}} Tuple{f, Tuple{re, Tuple{o, Tuple{fw, Tuple{_, Tuple{no, me}}}}}}:
      (f, (re, (o, (fw, (on, (Fw.noted(N.Numbers(S.All{us, ss, ck}), N.Numbers(S.All{ts, ss, ck}), N.Cells.notes(cs), n, no), me))))))

def zero(+g: N.Prog, +q: Ss.Fix, +t: S.Task, +xs: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +pt: S.Point, +es: Es(), +ys: Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +u: Mm.Buffers, +m: U32, h: Rr2.Has(g, q, S.All{Qa.At(Con{t, xs}, id, o, fs, l, pt, es, ys), ss, ck}, cs, u, m)) ->
  Rr2.Has(g, q, S.All{Qa.At(Con{t, xs}, id, o, fs, l, pt, Nil{}, ys), ss, ck}, cs, u, m):
  match h:
    case Tuple{f, Tuple{re, Tuple{o1, Tuple{fw, Tuple{+on, Tuple{no, me}}}}}}:
      (f, (re, (o1, (fw, (Qa.once(t, xs, id, o, fs, l, pt, es, ys, ss, ck, on), (Fw.noted(N.Numbers(S.All{Qa.At(Con{t, xs}, id, o, fs, l, pt, Nil{}, ys), ss, ck}), N.Numbers(S.All{Qa.At(Con{t, xs}, id, o, fs, l, pt, es, ys), ss, ck}), N.Cells.notes(cs), Qa.numbers(Con{t, xs}, id, o, fs, l, pt, es, ys, ss, ck), no), me))))))

# The step
# --------

# as rest.of of ./lanes_room_rest.bend, when nothing is asked of the lane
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

# LEMMA
def but(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +sl: List<&2, S.Lane>, +s: S.Space, +e: Nat, +nx: Nt.Wd, +u: Mm.Buffers, +w: Mm.Buffers,
  +t: S.Task, +xs: Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +pt: S.Point, +es: Es(), +ys: Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +w0: Nat, +p: U32, +k: U32, +c: U32, +hw: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +hr: S.Yes(U32.is_lt(r, 2)), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)),
  +lay: Gc.Layout.fine(N.Prog.layout(g)), +ws: Gc.Le(S.Watch.words(), Rl.Layout.start(N.Prog.layout(g))), +hk: Rs.Some.call(ck), up: E.Ends.up(u, w), mv: Rr2.Moves(g, l, rs, ls, S.All{Qa.At(Con{t, xs}, id, o, fs, l, pt, Nil{}, ys), ss, ck}, S.Cells{m, shown, notes, sl}, s, e, nx, u, w, N.Turn{g, q, s0, r, e0, wd}),
  +ha: Rr2.Has(g, q, S.All{Qa.At(Con{t, xs}, id, o, fs, l, pt, es, ys), ss, ck}, S.Cells{m, shown, notes, sl}, u, G.Mode.many()), +dm: N.Done.mode(Qa.At(Con{t, xs}, id, o, fs, l, pt, es, ys), G.Mode.many()), +on: S.All.once(S.All{Qa.At(Con{t, xs}, id, o, fs, l, pt, es, ys), ss, ck}),
  bd: Al.Body.but(i, N.Turn{g, q, s0, r, e0, wd}, l, S.All{Qa.At(Con{t, xs}, id, o, fs, l, pt, es, ys), ss, ck}, S.Cells{m, shown, notes, sl}, u, G.Mode.many(), p, k, c), rd: Al.Reads(N.Turn{g, q, s0, r, e0, wd}, l, w0, S.All{Qa.At(Con{t, xs}, id, o, fs, l, pt, es, ys), ss, ck}, S.Cells{m, shown, notes, sl}, u, G.Mode.many(), p, k, c)) ->
    Fs.But(i, N.Turn{g, q, s0, r, e0, wd}, l, w0, S.All{Qa.At(Con{t, xs}, id, o, fs, l, pt, Nil{}, ys), ss, ck}, Ro2.Now(rs, S.Cells{m, shown, notes, sl}, l, s, e, nx), w, G.Mode.many(), p, k, c):
  +cs = {S.Cells{m, shown, notes, sl} : S.Cells}
  +ts = {Qa.At(Con{t, xs}, id, o, fs, l, pt, es, ys) : Tasks()}
  +us = {Qa.At(Con{t, xs}, id, o, fs, l, pt, Nil{}, ys) : Tasks()}
  +le = {Qa.less(t, xs, id, o, fs, l, pt, es, ys, ss, ck, G.Mode.many(), dm, on) : Fs.Less(ts, us, ss, ck, l, G.Mode.many())}
  Gi.but(i, g, q, s0, r, e0, wd, l, w0, S.All{us, ss, ck}, Ro2.Now(rs, cs, l, s, e, nx), w, G.Mode.many(), p, k, c, rest.of(Rj.rest.but(), i, g, q, s0, r, e0, wd, l, rs, ls, m, shown, notes, sl, s, e, nx, u, w, S.All{us, ss, ck}, w0, G.Mode.many(), p, k, c, hw, h0, hr, hl, ro, lay, ws, hk, up, mv,
    has(g, q, ts, us, ss, ck, cs, u, l, G.Mode.many(), le, ha), body(i, g, q, s0, r, e0, wd, l, w0, ts, us, ss, ck, cs, u, p, k, c, le, bd), reads(g, q, s0, r, e0, wd, l, w0, ts, us, ss, ck, cs, u, G.Mode.many(), p, k, c, near(ts, us, ss, ck, l, G.Mode.many(), le), rd)))
