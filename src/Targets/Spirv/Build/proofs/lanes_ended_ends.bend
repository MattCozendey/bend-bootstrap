# The state behind the save of a lane whose work nobody needed any more
# ====================================================================
#
# LEMMA ends: Ends.law of ./lanes_ended_case.bend, from Room.law of ./lanes_room.bend. As ./lanes_gone_many.bend and ./lanes_gone_off.bend: the lane begins (its offers that the boards take are given), and its turn ends.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../Machine/group.bend as G
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_again_step.bend as Sp
import ./lanes_counted.bend as Cn
import ./lanes_decide_counts.bend as Dc
import ./lanes_ended_after.bend as Af
import ./lanes_ended_case.bend as Ec
import ./lanes_fewer_state.bend as Fs
import ./lanes_give.bend as Gv
import ./lanes_given_up.bend as Gu
import ./lanes_gone_closes.bend as Gk
import ./lanes_gone_given.bend as Gi
import ./lanes_gone_off.bend as Gf
import ./lanes_gone_on.bend as Go3
import ./lanes_kept_same.bend as Ks
import ./lanes_left_case.bend as Ca
import ./lanes_lost.bend as Lo
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_quits_after.bend as Qa
import ./lanes_quits_base.bend as Qb
import ./lanes_quits_goes.bend as Qg
import ./lanes_quits_law.bend as Ql
import ./lanes_quits_off.bend as Qo2
import ./lanes_quits_recs.bend as Qr
import ./lanes_quits_state.bend as Q
import ./lanes_quits_turn.bend as Qu
import ./lanes_quits_went.bend as Qw
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_rest_join.bend as Rj
import ./lanes_rest_off.bend as Ro
import ./lanes_room.bend as Ro2
import ./lanes_room_rest.bend as Rr2
import ./lanes_room_task.bend as Rt
import ./lanes_state.bend as S
import ./lanes_used.bend as Us
import ./lanes_waits_off.bend as Wo
import ./lanes_waits_on.bend as On
import ./lanes_waits_open.bend as O
import ./lanes_waits_turn.bend as Tu

def Xs() -> Data:
  List<&2, U32>

def Res(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +k: Nat, +w0: Nat, +j: N.Far, +t: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +id: Nat, +o: S.Offer, +fs: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +cl: S.Cells, +cs: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Hp.Ex(S.Cells, ds => Gc.And(O.Kinds(g, q, s, c, e, wd, k, w0, S.All{Q.Aft(t, xs, ys), ss, ck}, j, w, ds), Gc.And(Qw.Left(N.Prog.two(g), id, S.Tasks.wants(Gu.Now(t, xs, ys)), cs, w), Qo2.Cells(g, 1n+k, Qr.Recs(id, es, N.Other(Me.Bit(c)), w), cl, ds))))

# The state "on"
# --------------

def has.on(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +k: Nat, +w0: Nat, +j: N.Far, +ts: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cl: S.Cells, +cs: Mm.Buffers, +m: U32, +p: U32, +n: U32, +z: U32, h: N.Body.far(Some{j}, N.Turn{g, q, s, Me.Bit(c), e, wd}, 1n+k, S.All{ts, ss, ck}, cl, cs, m, p, n, z)) -> Rr2.Has(g, q, S.All{ts, ss, ck}, cl, cs, m):
  match h:
    case Tuple{Tuple{Tuple{Tuple{f, Tuple{re, _}}, Tuple{Tuple{or, fw}, on}}, Tuple{ta, Tuple{_, Tuple{Tuple{Tuple{rq, no}, _}, _}}}}, Tuple{_, Tuple{_, Tuple{me, _}}}}:
      (f, (re, (or, (fw, (on, (no, me))))))

def mode(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +k: Nat, +w0: Nat, +j: N.Far, +t: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +id: Nat, +o: S.Offer, +fs: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +cl: S.Cells, +cs: Mm.Buffers, +m: U32, +p: U32, +n: U32, +z: U32, h: N.Body.far(Some{j}, N.Turn{g, q, s, Me.Bit(c), e, wd}, 1n+k, S.All{Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es), ys), ss, ck}, cl, cs, m, p, n, z)) -> {m == G.Mode.many() : U32}:
  match h:
    case Tuple{_, Tuple{_, Tuple{Tuple{+x, _}, _}}}:
      Qb.many(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es), ys, cs, N.Prog.two(g), Me.Bit(c), e, 1n+k, m, x)

def out.on(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +k: Nat, +w0: Nat, +j: N.Far, +t: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +id: Nat, +o: S.Offer, +fs: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +cl: S.Cells, +cs: Mm.Buffers, +w: Mm.Buffers, +ds: S.Cells, h: Go3.Gives.with(j, N.Turn{g, q, s, Me.Bit(c), e, wd}, g, 1n+k, w0, t, xs, ys, id, ss, ck, cs, w, Qr.Recs(id, es, N.Other(Me.Bit(c)), w), cl, ds)) -> Res(g, q, s, c, e, wd, k, w0, j, t, xs, ys, ss, ck, id, o, fs, cx, es, cl, cs, w):
  match h:
    case Tuple{+a, Tuple{+b, Tuple{_, +d}}}:
      (ds, (Inl{a}, (b, d)))

def opens.on(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +k: Nat, +w0: Nat, +j: N.Far, +t: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +id: Nat, +o: S.Offer, +fs: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, cl: S.Cells, +cs: Mm.Buffers, +yv: Xs(), +c1: Mm.Buffers, +v2: Mm.Buffers, +zv: Xs(), +y: Mm.Buffers, +w: Mm.Buffers, +m: U32, +p: U32, +n: U32, +z: U32, +em: {m == G.Mode.many() : U32}, +ob: S.All.once(S.All{Q.Aft(t, xs, ys), ss, ck}), +ev: Qu.Env(g, 1n+k, Me.Bit(c), wd, w0, cs), go: Qg.Got(g, 1n+k, cl, cs, e), tk: Qu.Took(g, 1n+k, cl, Nil{}, id, es, N.Other(Me.Bit(c)), cs, yv, c1, v2, zv, y, w),
  bo: Al.Body.but(Some{j}, N.Turn{g, q, s, Me.Bit(c), e, wd}, 1n+k, S.All{Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es), ys), ss, ck}, cl, cs, m, p, n, z), rs: Al.Reads(N.Turn{g, q, s, Me.Bit(c), e, wd}, 1n+k, w0, S.All{Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es), ys), ss, ck}, cl, cs, m, p, n, z), la: Re.Own.lane(N.Turn{g, q, s, Me.Bit(c), e, wd}, g, e, 2n+k, Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es), ys), S.Said.ids(ss), cl, cs, p, n, z, k)) -> Res(g, q, s, c, e, wd, k, w0, j, t, xs, ys, ss, ck, id, o, fs, cx, es, cl, cs, w):
  match cl go tk bo rs la:
    case S.Cells{+m0, +shown, +notes, +sl} Tuple{+vu, Tuple{+s2, Tuple{+en, Tuple{+nx, +gg}}}} +tk +bo +rs +la:
      +ds = {Ro2.Now(Qr.Recs(id, es, N.Other(Me.Bit(c)), w), S.Cells{m0, shown, notes, sl}, 1n+k, s2, en, nx) : S.Cells}
      out.on(g, q, s, c, e, wd, k, w0, j, t, xs, ys, ss, ck, id, o, fs, cx, es, S.Cells{m0, shown, notes, sl}, cs, w, ds,
        Go3.open(Rj.rest.but(), Nil{}, j, g, q, s, Me.Bit(c), e, wd, k, w0, t, xs, ys, id, o, fs, S.Point.call{cx}, es, ss, ck, m0, shown, notes, sl, s2, en, nx, vu, cs, yv, c1, v2, zv, y, w, p, n, z, ob, Inl{{==}}, ev, gg, tk,
          (%em : Al.Body.but(Some{j}, N.Turn{g, q, s, Me.Bit(c), e, wd}, 1n+k, S.All{Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es), ys), ss, ck}, S.Cells{m0, shown, notes, sl}, cs, _, p, n, z); bo), (%em : Al.Reads(N.Turn{g, q, s, Me.Bit(c), e, wd}, 1n+k, w0, S.All{Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es), ys), ss, ck}, S.Cells{m0, shown, notes, sl}, cs, _, p, n, z); rs), la))

def parts.on(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +k: Nat, +w0: Nat, +j: N.Far, +t: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +id: Nat, +o: S.Offer, +fs: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +cl: S.Cells, +cs: Mm.Buffers, +yv: Xs(), +c1: Mm.Buffers, +v2: Mm.Buffers, +zv: Xs(), +y: Mm.Buffers, +w: Mm.Buffers, +m: U32, +p: U32, +n: U32, +z: U32, +em: {m == G.Mode.many() : U32}, +ob: S.All.once(S.All{Q.Aft(t, xs, ys), ss, ck}), +ev: Qu.Env(g, 1n+k, Me.Bit(c), wd, w0, cs), +go: Qg.Got(g, 1n+k, cl, cs, e), +tk: Qu.Took(g, 1n+k, cl, Nil{}, id, es, N.Other(Me.Bit(c)), cs, yv, c1, v2, zv, y, w), +la: Tu.One(g, q, s, Me.Bit(c), e, wd, k, S.All{Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es), ys), ss, ck}, cl, cs, p, n, z), h: Dc.Out(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, 1n+k, S.All{Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es), ys), ss, ck}, cl, cs, m, p, n, z)) -> Res(g, q, s, c, e, wd, k, w0, j, t, xs, ys, ss, ck, id, o, fs, cx, es, cl, cs, w):
  match h:
    case Tuple{+bo, +rs}:
      opens.on(g, q, s, c, e, wd, k, w0, j, t, xs, ys, ss, ck, id, o, fs, cx, es, cl, cs, yv, c1, v2, zv, y, w, m, p, n, z, em, ob, ev, go, tk, bo, rs, la)

# what the lane found, and that it began: es0 before, es behind it
def begun.on(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +k: Nat, +w0: Nat, +j: N.Far, +t: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +id: Nat, +o: S.Offer, +fs: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +cl: S.Cells, +cs: Mm.Buffers, +yv: Xs(), +c1: Mm.Buffers, +v2: Mm.Buffers, +zv: Xs(), +y: Mm.Buffers, +w: Mm.Buffers, +m: U32, +p: U32, +n: U32, +z: U32, +a: S.All, +xv: Xs(), +ea: {Gv.All.give(1n+k, As.Gives(xv, 1n+k), a) == S.All{Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es), ys), ss, ck} : S.All}, +em: {m == G.Mode.many() : U32}, +ob: S.All.once(S.All{Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es), ys), ss, ck}), +ev: Qu.Env(g, 1n+k, Me.Bit(c), wd, w0, cs), +go: Qg.Got(g, 1n+k, cl, cs, e), +tk: Qu.Took(g, 1n+k, cl, Nil{}, id, es, N.Other(Me.Bit(c)), cs, yv, c1, v2, zv, y, w), h: Tu.Begun(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, a, cl, cs, m, p, n, z, xv)) -> Res(g, q, s, c, e, wd, k, w0, j, t, xs, ys, ss, ck, id, o, fs, cx, es, cl, cs, w):
  match h:
    case Tuple{+ou, +la}:
      +ow = {(%ea : Dc.Out(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, 1n+k, _, cl, cs, m, p, n, z); ou) : Dc.Out(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, 1n+k, S.All{Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es), ys), ss, ck}, cl, cs, m, p, n, z)}
      parts.on(g, q, s, c, e, wd, k, w0, j, t, xs, ys, ss, ck, id, o, fs, cx, es, cl, cs, yv, c1, v2, zv, y, w, m, p, n, z, em, Qa.gone(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es), ys, ss, ck, ob), ev, go, tk, (%ea : Tu.One(g, q, s, Me.Bit(c), e, wd, k, _, cl, cs, p, n, z); la), ow)

# The mode "off"
# --------------

def out.off(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +k: Nat, +w0: Nat, +j: N.Far, +t: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +id: Nat, +o: S.Offer, +fs: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +cl: S.Cells, +cs: Mm.Buffers, +w: Mm.Buffers, +ds: S.Cells, h: Qo2.Gives.with(j, N.Turn{g, q, s, Me.Bit(c), e, wd}, g, k, w0, t, xs, ys, id, ss, ck, cs, w, Qr.Recs(id, es, N.Other(Me.Bit(c)), w), cl, ds)) -> Res(g, q, s, c, e, wd, k, w0, j, t, xs, ys, ss, ck, id, o, fs, cx, es, cl, cs, w):
  match h:
    case Tuple{+a, Tuple{+b, +d}}:
      (ds, (Inr{a}, (b, d)))

def opens.off(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +k: Nat, +w0: Nat, +j: N.Far, +t: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +id: Nat, +o: S.Offer, +fs: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, cl: S.Cells, +cs: Mm.Buffers, +yv: Xs(), +c1: Mm.Buffers, +v2: Mm.Buffers, +zv: Xs(), +y: Mm.Buffers, +w: Mm.Buffers, +p: U32, +n: U32, +z: U32, +ob: S.All.once(S.All{Q.Aft(t, xs, ys), ss, ck}), +ev: Qu.Env(g, 1n+k, Me.Bit(c), wd, w0, cs), go: Qo2.Got(g, k, N.Cells.lanes(cl), cs, e), tk: Qu.Took(g, 1n+k, cl, Nil{}, id, es, N.Other(Me.Bit(c)), cs, yv, c1, v2, zv, y, w), ha: Qo2.Has(g, S.All{Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es), ys), ss, ck}, cl, cs),
  bo: Fs.But.off(Some{j}, N.Turn{g, q, s, Me.Bit(c), e, wd}, 1n+k, w0, S.All{Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es), ys), ss, ck}, cl, cs, p, n, z), la: Re.Own.lane(N.Turn{g, q, s, Me.Bit(c), e, wd}, g, e, 2n+k, Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es), ys), S.Said.ids(ss), cl, cs, p, n, z, k)) -> Res(g, q, s, c, e, wd, k, w0, j, t, xs, ys, ss, ck, id, o, fs, cx, es, cl, cs, w):
  match cl go tk ha bo la:
    case S.Cells{+m0, +shown, +notes, +sl} Tuple{+vu, Tuple{+s2, Tuple{+en, Tuple{+nx, +gg}}}} +tk +ha +bo +la:
      +ds = {Ro2.Now(Qr.Recs(id, es, N.Other(Me.Bit(c)), w), S.Cells{m0, shown, notes, sl}, 1n+k, s2, en, nx) : S.Cells}
      out.off(g, q, s, c, e, wd, k, w0, j, t, xs, ys, ss, ck, id, o, fs, cx, es, S.Cells{m0, shown, notes, sl}, cs, w, ds,
        Qo2.join.with(Ro.off(), Nil{}, j, g, q, s, Me.Bit(c), e, wd, k, w0, t, xs, ys, id, o, fs, cx, es, ss, ck, m0, shown, notes, sl, s2, en, nx, vu, cs, yv, c1, v2, zv, y, w, p, n, z, ob, Inl{{==}}, Gf.env(g, k, Me.Bit(c), wd, w0, cs, ev), gg, tk, ha, bo, la))

def begun.off(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +k: Nat, +w0: Nat, +j: N.Far, +t: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +id: Nat, +o: S.Offer, +fs: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +cl: S.Cells, +cs: Mm.Buffers, +yv: Xs(), +c1: Mm.Buffers, +v2: Mm.Buffers, +zv: Xs(), +y: Mm.Buffers, +w: Mm.Buffers, +p: U32, +n: U32, +z: U32, +t9: S.Task, +ts: Re.Tasks(), +xv: Xs(), +ea: {Gv.All.give(1n+k, As.Gives(xv, 1n+k), S.All{Con{t9, ts}, ss, ck}) == S.All{Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es), ys), ss, ck} : S.All}, +ob: S.All.once(S.All{Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es), ys), ss, ck}), +ev: Qu.Env(g, 1n+k, Me.Bit(c), wd, w0, cs), +go: Qo2.Got(g, k, N.Cells.lanes(cl), cs, e), +tk: Qu.Took(g, 1n+k, cl, Nil{}, id, es, N.Other(Me.Bit(c)), cs, yv, c1, v2, zv, y, w), h: Wo.Begun(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, As.Gives(xv, 1n+k), t9, ts, ss, ck, cl, cs, p, n, z)) -> Res(g, q, s, c, e, wd, k, w0, j, t, xs, ys, ss, ck, id, o, fs, cx, es, cl, cs, w):
  match h:
    case Tuple{+bo, Tuple{+la, _}}:
      +bf = {(%ea : Fs.But.off(Some{j}, N.Turn{g, q, s, Me.Bit(c), e, wd}, 1n+k, w0, _, cl, cs, p, n, z); bo) : Fs.But.off(Some{j}, N.Turn{g, q, s, Me.Bit(c), e, wd}, 1n+k, w0, S.All{Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es), ys), ss, ck}, cl, cs, p, n, z)}
      opens.off(g, q, s, c, e, wd, k, w0, j, t, xs, ys, ss, ck, id, o, fs, cx, es, cl, cs, yv, c1, v2, zv, y, w, p, n, z, Qa.gone(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es), ys, ss, ck, ob), ev, go, tk, Gf.has(g, q, s, c, e, wd, k, w0, j, S.All{Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es), ys), ss, ck}, cl, cs, p, n, z, ob, bf), bf, (%ea : Tu.One(g, q, s, Me.Bit(c), e, wd, k, _, cl, cs, p, n, z); la))

# Both
# ----

def eta(a: S.All, +ts: Re.Tasks(), e: {N.All.tasks(a) == ts : Re.Tasks()}) -> {a == S.All{ts, N.All.said(a), N.All.check(a)} : S.All}:
  match a e:
    case S.All{+us, +ss, +ck} e:
      Equal.cong(Re.Tasks(), S.All, z => S.All{z, ss, ck}, us, ts, e)

def env(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +w64: Gc.Le(wd, 64n), +l64: Gc.Le(2n+k, 64n), +ro: Re.Room(N.Prog.two(g)), +sm: Sw.Small(N.Prog.two(g)), +wh: M.Whole(cs, 1), h: O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs)) -> Qu.Env(g, 1n+k, Me.Bit(c), wd, w0, cs):
  match h:
    case Tuple{Tuple{_, +h0}, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+ld, _}}}}}}}}:
      Gk.env.of(g, k, c, wd, w0, cs, w64, h0, l64, ro, sm, wh, Ql.fine(N.Prog.layout(g), Gk.lay(g, q, s, Me.Bit(c), e, wd, cs, ld)))

def many(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +t: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +xv: Xs(), +yv: Xs(), +c1: Mm.Buffers, +v2: Mm.Buffers, +zv: Xs(), +y: Mm.Buffers, +w: Mm.Buffers, +et: {N.All.tasks(a) == Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es), ys) : Re.Tasks()}, +ea: {Gv.All.give(1n+k, As.Gives(xv, 1n+k), a) == S.All{Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, Gv.Give(As.Gives(xv, 1n+k), es)), ys), N.All.said(a), N.All.check(a)} : S.All}, +ob: S.All.once(S.All{Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, Gv.Give(As.Gives(xv, 1n+k), es)), ys), N.All.said(a), N.All.check(a)}), +ev: Qu.Env(g, 1n+k, Me.Bit(c), wd, w0, cs), +sz: Tu.Sizes(g, Me.Bit(c), wd, k, cs), +qu: Cn.Quits(cs, N.Prog.two(g), 1n+k, Me.Bit(c)), +xb: Cn.Boards(xv, g, Me.Bit(c), e, wd, w0, cs), +m: U32, +p: U32, +n: U32, +z: U32,
  room: Ro2.Room.law(), +go: N.Task.goes.far(Some{j}, g, e, S.Said.ids(N.All.said(a)), cl, cs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es)), +tk: Qu.Took(g, 1n+k, cl, Nil{}, id, Gv.Give(As.Gives(xv, 1n+k), es), N.Other(Me.Bit(c)), cs, yv, c1, v2, zv, y, w), h: On.On(g, q, s, c, e, wd, k, w0, a, j, cs, cl, m, p, n, z)) -> Res(g, q, s, c, e, wd, k, w0, j, t, xs, ys, N.All.said(a), N.All.check(a), id, o, fs, cx, Gv.Give(As.Gives(xv, 1n+k), es), cl, cs, w):
  match h:
    case Tuple{+hb, Tuple{Tuple{+rd, Tuple{+dl, Tuple{+aw, +rp}}}, Tuple{+fi, Tuple{+lt, +bn}}}}:
      +a0 = {eta(a, Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es), ys), et) : {a == S.All{Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es), ys), N.All.said(a), N.All.check(a)} : S.All}}
      +h2 = {(%a0 : N.Body.far(Some{j}, N.Turn{g, q, s, Me.Bit(c), e, wd}, 1n+k, _, cl, cs, m, p, n, z); hb) : N.Body.far(Some{j}, N.Turn{g, q, s, Me.Bit(c), e, wd}, 1n+k, S.All{Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es), ys), N.All.said(a), N.All.check(a)}, cl, cs, m, p, n, z)}
      begun.on(g, q, s, c, e, wd, k, w0, j, t, xs, ys, N.All.said(a), N.All.check(a), id, o, fs, cx, Gv.Give(As.Gives(xv, 1n+k), es), cl, cs, yv, c1, v2, zv, y, w, m, p, n, z, a, xv, ea, mode(g, q, s, c, e, wd, k, w0, j, t, xs, ys, N.All.said(a), N.All.check(a), id, o, fs, cx, es, cl, cs, m, p, n, z, h2), ob, ev,
        Qg.got(room, Some{j}, g, q, e, 1n+k, S.Own{id, o, fs}, cx, es, S.Said.ids(N.All.said(a)), S.All{Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es), ys), N.All.said(a), N.All.check(a)}, cl, cs, m, has.on(g, q, s, c, e, wd, k, w0, j, Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es), ys), N.All.said(a), N.All.check(a), cl, cs, m, p, n, z, h2), go), tk,
        Tu.begun(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, a, cl, cs, m, p, n, z, xv, sz, qu, xb, On.others(g, q, s, Me.Bit(c), e, wd, 1n+k, a, Some{j}, cl, cs, m, p, n, z, hb), hb, rd, dl, ((Unit{}, Us.away.less(N.Prog.two(g), wd, cs, N.Cells.lanes(cl), 1n+k, aw)), rp), fi, (lt, bn)))

def others(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +k: Nat, +w0: Nat, +j: N.Far, +a: S.All, +cl: S.Cells, +cs: Mm.Buffers, +p: U32, +n: U32, +z: U32, h: Wo.Mid(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, a, cl, cs, p, n, z)) -> Qo2.Has(g, a, cl, cs):
  match h:
    case Tuple{+ot, _}:
      Qo2.has(j, g, q, s, Me.Bit(c), e, wd, k, w0, a, cs, cl, p, n, z, ot)

def few(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +t: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +xv: Xs(), +yv: Xs(), +c1: Mm.Buffers, +v2: Mm.Buffers, +zv: Xs(), +y: Mm.Buffers, +w: Mm.Buffers, +et: {N.All.tasks(a) == Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es), ys) : Re.Tasks()}, +ea: {Gv.All.give(1n+k, As.Gives(xv, 1n+k), a) == S.All{Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, Gv.Give(As.Gives(xv, 1n+k), es)), ys), N.All.said(a), N.All.check(a)} : S.All}, +ob: S.All.once(S.All{Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, Gv.Give(As.Gives(xv, 1n+k), es)), ys), N.All.said(a), N.All.check(a)}), +ev: Qu.Env(g, 1n+k, Me.Bit(c), wd, w0, cs), +sz: Tu.Sizes(g, Me.Bit(c), wd, k, cs), +qu: Cn.Quits(cs, N.Prog.two(g), 1n+k, Me.Bit(c)), +xb: Cn.Boards(xv, g, Me.Bit(c), e, wd, w0, cs), +p: U32, +n: U32, +z: U32,
  room: Ro2.Room.law(), +go: N.Task.goes.far(None{}, g, e, S.Said.ids(N.All.said(a)), cl, cs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es)), +tk: Qu.Took(g, 1n+k, cl, Nil{}, id, Gv.Give(As.Gives(xv, 1n+k), es), N.Other(Me.Bit(c)), cs, yv, c1, v2, zv, y, w), +h: Wo.Mid(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, a, cl, cs, p, n, z)) -> Res(g, q, s, c, e, wd, k, w0, j, t, xs, ys, N.All.said(a), N.All.check(a), id, o, fs, cx, Gv.Give(As.Gives(xv, 1n+k), es), cl, cs, w):
  +a0 = {eta(a, Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es), ys), et) : {a == S.All{Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es), ys), N.All.said(a), N.All.check(a)} : S.All}}
  +ts = {List.append(&2, S.Task, xs, Con{Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es), ys}) : Re.Tasks()}
  +h2 = {(%a0 : Wo.Mid(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, _, cl, cs, p, n, z); h) : Wo.Mid(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, S.All{Con{t, ts}, N.All.said(a), N.All.check(a)}, cl, cs, p, n, z)}
  begun.off(g, q, s, c, e, wd, k, w0, j, t, xs, ys, N.All.said(a), N.All.check(a), id, o, fs, cx, Gv.Give(As.Gives(xv, 1n+k), es), cl, cs, yv, c1, v2, zv, y, w, p, n, z, t, ts, xv, (%a0 : {Gv.All.give(1n+k, As.Gives(xv, 1n+k), _) == S.All{Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, Gv.Give(As.Gives(xv, 1n+k), es)), ys), N.All.said(a), N.All.check(a)} : S.All}; ea), ob, ev,
    Qo2.got(room, g, q, e, k, S.Own{id, o, fs}, cx, es, S.Said.ids(N.All.said(a)), a, cl, cs, others(g, q, s, c, e, wd, k, w0, j, a, cl, cs, p, n, z, h), go), tk,
    Wo.begun(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, t, ts, N.All.said(a), N.All.check(a), cl, cs, p, n, z, xv, sz, qu, xb, h2))

def both(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +cs: Mm.Buffers, b: Bool, +cl: S.Cells, +t: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +xv: Xs(), +yv: Xs(), +c1: Mm.Buffers, +v2: Mm.Buffers, +zv: Xs(), +y: Mm.Buffers, +w: Mm.Buffers, +et: {N.All.tasks(a) == Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es), ys) : Re.Tasks()}, +ea: {Gv.All.give(1n+k, As.Gives(xv, 1n+k), a) == S.All{Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, Gv.Give(As.Gives(xv, 1n+k), es)), ys), N.All.said(a), N.All.check(a)} : S.All}, +ob: S.All.once(S.All{Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, Gv.Give(As.Gives(xv, 1n+k), es)), ys), N.All.said(a), N.All.check(a)}), +ev: Qu.Env(g, 1n+k, Me.Bit(c), wd, w0, cs), +sz: Tu.Sizes(g, Me.Bit(c), wd, k, cs), +qu: Cn.Quits(cs, N.Prog.two(g), 1n+k, Me.Bit(c)), +xb: Cn.Boards(xv, g, Me.Bit(c), e, wd, w0, cs),
  room: Ro2.Room.law(), go: N.Task.goes.far(Ca.Ix(b, j), g, e, S.Said.ids(N.All.said(a)), cl, cs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es)), +tk: Qu.Took(g, 1n+k, cl, Nil{}, id, Gv.Give(As.Gives(xv, 1n+k), es), N.Other(Me.Bit(c)), cs, yv, c1, v2, zv, y, w), +vs: Xs(), +bs: Mm.Buffers, h: Ca.Mode(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl)) -> Res(g, q, s, c, e, wd, k, w0, j, t, xs, ys, N.All.said(a), N.All.check(a), id, o, fs, cx, Gv.Give(As.Gives(xv, 1n+k), es), cl, cs, w):
  match b go h:
    case True{} +go Tuple{+m, Tuple{+p, Tuple{+n, Tuple{+z, +h}}}}:
      many(g, q, s, c, e, wd, d, k, w0, most, a, j, us, cs, cl, t, xs, ys, id, o, fs, cx, es, xv, yv, c1, v2, zv, y, w, et, ea, ob, ev, sz, qu, xb, m, p, n, z, room, go, tk, h)
    case False{} +go Tuple{+p, Tuple{+n, Tuple{+z, +h}}}:
      few(g, q, s, c, e, wd, d, k, w0, most, a, j, us, cs, cl, t, xs, ys, id, o, fs, cx, es, xv, yv, c1, v2, zv, y, w, et, ea, ob, ev, sz, qu, xb, p, n, z, room, go, tk, h)

def home(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +vx: Hp.Ex(Mm.Buffers, v => S.View.of(cs, 1n+k, N.Prog.two(g), v)), +w64: Gc.Le(wd, 64n), +wh: M.Whole(cs, 1), h: O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs)) -> Gc.And(Tu.Sizes(g, Me.Bit(c), wd, k, cs), Cn.Quits(cs, N.Prog.two(g), 1n+k, Me.Bit(c))):
  match h:
    case Tuple{Tuple{+hw, _}, Tuple{_, Tuple{+tw, Tuple{+ec, _}}}}:
      (((hw, w64), (Sp.bit(c), (wh, sm))), On.quits(N.Prog.two(g), k, c, bs, cs, sm, K.p2.fst(Ks.Same(cs, bs), Sc.Shared.same(cs, bs), tw), vx, ec))

def closes(room: Ro2.Room.law(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +t: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +xv: Xs(), +p: U32, +fc: Nat, +yv: Xs(), +c1: Mm.Buffers, +v2: Mm.Buffers, +zv: Xs(), +y: Mm.Buffers, +w: Mm.Buffers, ca: Ec.Case(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn), mi: Ec.Mine(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, t, xs, ys, id, o, fs, cx, es), re: Ec.Read(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, xv, p, fc, yv, c1), +tk: Ec.Took(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, id, es, xv, p, fc, yv, c1, v2, zv, y, w)) -> Hp.Ex(S.Cells, ds => Ec.Ends(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, t, xs, ys, id, o, fs, cx, es, xv, p, fc, yv, c1, w, ds)):
  match ca mi re:
    case Tuple{Tuple{Tuple{+ro, Tuple{+l64, _}}, Tuple{+ho, Tuple{Tuple{+sm, Tuple{Tuple{+wh, +w64}, Tuple{+wk, _}}}, +mo}}}, _} Tuple{+et, +go} Tuple{Tuple{+xb, _}, _}:
      +on = {Af.once(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, mo) : S.All.once(a)}
      +ea = {Af.give(a, k, As.Gives(xv, 1n+k), t, xs, ys, id, o, fs, cx, es, on, et) : {Gv.All.give(1n+k, As.Gives(xv, 1n+k), a) == S.All{Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, Gv.Give(As.Gives(xv, 1n+k), es)), ys), N.All.said(a), N.All.check(a)} : S.All}}
      +hh = {home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, sm, Af.view(N.Prog.two(g), 1n+k, cs, wk), w64, wh, ho) : Gc.And(Tu.Sizes(g, Me.Bit(c), wd, k, cs), Cn.Quits(cs, N.Prog.two(g), 1n+k, Me.Bit(c)))}
      both(g, q, s, c, e, wd, d, k, w0, most, a, j, us, cs, b, cl, t, xs, ys, id, o, fs, cx, es, xv, yv, c1, v2, zv, y, w, et, ea, (%ea : S.All.once(_); Gi.once.give(a, As.Gives(xv, 1n+k), 1n+k, on)), env(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, w64, l64, ro, sm, wh, ho),
        Lo.fst(Tu.Sizes(g, Me.Bit(c), wd, k, cs), Cn.Quits(cs, N.Prog.two(g), 1n+k, Me.Bit(c)), hh), Lo.snd(Tu.Sizes(g, Me.Bit(c), wd, k, cs), Cn.Quits(cs, N.Prog.two(g), 1n+k, Me.Bit(c)), hh), xb, room, go, tk, vs, bs, mo)

# LEMMA
def ends(room: Ro2.Room.law()) -> Ec.Ends.law():
  +g => +q => +s => +c => +e => +wd => +d => +k => +w0 => +most => +a => +j => +us => +vs => +bs => +cs => +b => +cl => +tn => +t => +xs => +ys => +id => +o => +fs => +cx => +es => +xv => +p => +fc => +yv => +c1 => +v2 => +zv => +y => +w => ca => mi => re => +tk => closes(room, g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, t, xs, ys, id, o, fs, cx, es, xv, p, fc, yv, c1, v2, zv, y, w, ca, mi, re, tk)
