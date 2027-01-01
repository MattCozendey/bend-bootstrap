# A lane that gives its work up when the first lane began a new epoch
# ===================================================================
#
# As ./lanes_gone_many.bend, for the state "off" (./lanes_waits_off.bend), with ./lanes_quits_off.bend behind it. LEMMA off.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_again_off.bend as Af
import ./lanes_again_on.bend as Ao
import ./lanes_again_runs.bend as Ru
import ./lanes_again_step.bend as Sp
import ./lanes_counted.bend as Cn
import ./lanes_decide_rests.bend as Dr
import ./lanes_fewer_state.bend as Fs
import ./lanes_ghost.bend as Gh
import ./lanes_ghost_lane.bend as Gx
import ./lanes_give.bend as Gv
import ./lanes_gone_done.bend as Gn2
import ./lanes_gone_given.bend as Gi
import ./lanes_gone_lists.bend as Gl
import ./lanes_gone_none.bend as Gw3
import ./lanes_gone_swap.bend as Gs
import ./lanes_gone_turn_off.bend as Gu3
import ./lanes_kept_same.bend as Ks
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_quits_after.bend as Qa
import ./lanes_quits_off.bend as Qo2
import ./lanes_quits_recs.bend as Qr
import ./lanes_quits_state.bend as Q
import ./lanes_quits_turn.bend as Qu
import ./lanes_rest.bend as Re
import ./lanes_rest_off.bend as Ro
import ./lanes_room.bend as Ro2
import ./lanes_state.bend as S
import ./lanes_waits_off.bend as Wo
import ./lanes_waits_on.bend as On
import ./lanes_waits_open.bend as O
import ./lanes_waits_turn.bend as Tu

def Xs() -> Data:
  List<&2, U32>

def drop(+t: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +id: Nat, +o: S.Offer, +fs: S.Frames(), +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +k: Nat, +h: S.All.once(S.All{Gl.Real(Con{t, xs}, id, o, fs, 1n+k, i1, o1, r1, f1, cx, es, ys), ss, ck})) -> S.All.once(S.All{Q.Aft(t, xs, ys), ss, ck}):
  Qa.gone(t, xs, Gl.Waits(id, o, fs, 1n+k, i1, o1, r1, f1, es), ys, ss, ck, h)

def ends(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +k: Nat, +w0: Nat, +j: N.Far, +t: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +id: Nat, +o: S.Offer, +fs: S.Frames(), +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +cl: S.Cells, +u: Mm.Buffers, +yv: Xs(), +c1: Mm.Buffers, +v2: Mm.Buffers, +xv: Xs(), +y: Mm.Buffers, +w: Mm.Buffers, +ds: S.Cells, +tk: Qu.Took(g, 1n+k, cl, Nil{}, id, Con{Gl.Last(i1, o1, f1), es}, N.Other(Me.Bit(c)), u, yv, c1, v2, xv, y, w), h: Qo2.Gives.with(j, N.Turn{g, q, s, Me.Bit(c), e, wd}, g, k, w0, t, xs, ys, id, ss, ck, u, w, Qr.Recs(id, Con{Gl.Last(i1, o1, f1), es}, N.Other(Me.Bit(c)), w), cl, ds)) -> Gn2.Ends(g, q, s, c, e, wd, k, w0, j, t, xs, ys, ss, ck, id, o, fs, i1, o1, r1, f1, cx, es, cl, u, yv, c1):
  match h:
    case Tuple{+a, Tuple{+b, +d}}:
      (v2, (xv, (y, (w, (ds, (tk, (Inr{a}, (b, d))))))))

def env(+g: N.Prog, +k: Nat, +r: U32, +wd: Nat, +w0: Nat, +u: Mm.Buffers, h: Qu.Env(g, 1n+k, r, wd, w0, u)) -> Qo2.Env(g, k, r, wd, w0, u):
  match h:
    case Tuple{+a, Tuple{+b, Tuple{_, +d}}}:
      (a, (b, d))

def has(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +k: Nat, +w0: Nat, +j: N.Far, +a: S.All, +cl: S.Cells, +u: Mm.Buffers, +p: U32, +n: U32, +z: U32, +on: S.All.once(a), h: Fs.But.off(Some{j}, N.Turn{g, q, s, Me.Bit(c), e, wd}, 1n+k, w0, a, cl, u, p, n, z)) -> Qo2.Has(g, a, cl, u):
  match h:
    case Tuple{Tuple{Tuple{+f, Tuple{+re, _}}, +y}, Tuple{_, Tuple{Tuple{_, Tuple{Tuple{+qu, +no}, _}}, _}}}:
      ((f, re), (y, ((on, no), qu)))

def opens(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +k: Nat, +w0: Nat, +j: N.Far, +t: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +id: Nat, +o: S.Offer, +fs: S.Frames(), +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, cl: S.Cells, +u: Mm.Buffers, +yv: Xs(), +c1: Mm.Buffers, +p: U32, +n: U32, +z: U32, +ob: S.All.once(S.All{Q.Aft(t, xs, ys), ss, ck}), +ev: Qu.Env(g, 1n+k, Me.Bit(c), wd, w0, u), tu: Gu3.Turn(g, k, cl, id, Con{Gl.Last(i1, o1, f1), es}, N.Other(Me.Bit(c)), u, yv, c1, e), ha: Qo2.Has(g, S.All{Gl.Fake(Con{t, xs}, id, o, fs, 1n+k, i1, o1, r1, f1, cx, es, ys), ss, ck}, cl, u), bo: Fs.But.off(Some{j}, N.Turn{g, q, s, Me.Bit(c), e, wd}, 1n+k, w0, S.All{Gl.Fake(Con{t, xs}, id, o, fs, 1n+k, i1, o1, r1, f1, cx, es, ys), ss, ck}, cl, u, p, n, z), la: Re.Own.lane(N.Turn{g, q, s, Me.Bit(c), e, wd}, g, e, 2n+k, Gl.Fake(Con{t, xs}, id, o, fs, 1n+k, i1, o1, r1, f1, cx, es, ys), S.Said.ids(ss), cl, u, p, n, z, k)) -> Gn2.Ends(g, q, s, c, e, wd, k, w0, j, t, xs, ys, ss, ck, id, o, fs, i1, o1, r1, f1, cx, es, cl, u, yv, c1):
  match cl tu ha bo la:
    case S.Cells{+m0, +shown, +notes, +sl} Tuple{+s2, Tuple{+en, Tuple{+nx, Tuple{+vu, Tuple{+v2, Tuple{+xv, Tuple{+y, Tuple{+w, Tuple{+gg, +tk}}}}}}}}} +ha +bo +la:
      +ds = {Ro2.Now(Qr.Recs(id, Con{Gl.Last(i1, o1, f1), es}, N.Other(Me.Bit(c)), w), S.Cells{m0, shown, notes, sl}, 1n+k, s2, en, nx) : S.Cells}
      ends(g, q, s, c, e, wd, k, w0, j, t, xs, ys, ss, ck, id, o, fs, i1, o1, r1, f1, cx, es, S.Cells{m0, shown, notes, sl}, u, yv, c1, v2, xv, y, w, ds, tk,
        Qo2.join.with(Ro.off(), Nil{}, j, g, q, s, Me.Bit(c), e, wd, k, w0, t, xs, ys, id, o, fs, cx, Con{Gl.Last(i1, o1, f1), es}, ss, ck, m0, shown, notes, sl, s2, en, nx, vu, u, yv, c1, v2, xv, y, w, p, n, z, ob, Inl{{==}}, env(g, k, Me.Bit(c), wd, w0, u, ev), gg, tk, ha, bo, la))

def faked(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +k: Nat, +w0: Nat, +j: N.Far, +t: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +id: Nat, +o: S.Offer, +fs: S.Frames(), +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +cl: S.Cells, +u: Mm.Buffers, +yv: Xs(), +c1: Mm.Buffers, +p: U32, +n: U32, +z: U32, +ob: S.All.once(S.All{Gl.Real(Con{t, xs}, id, o, fs, 1n+k, i1, o1, r1, f1, cx, es, ys), ss, ck}), +ev: Qu.Env(g, 1n+k, Me.Bit(c), wd, w0, u), tu: Gu3.Turn(g, k, cl, id, Con{Gl.Last(i1, o1, f1), es}, N.Other(Me.Bit(c)), u, yv, c1, e), +la: Tu.One(g, q, s, Me.Bit(c), e, wd, k, S.All{Gl.Real(Con{t, xs}, id, o, fs, 1n+k, i1, o1, r1, f1, cx, es, ys), ss, ck}, cl, u, p, n, z), +bo: Fs.But.off(Some{j}, N.Turn{g, q, s, Me.Bit(c), e, wd}, 1n+k, w0, S.All{Gl.Fake(Con{t, xs}, id, o, fs, 1n+k, i1, o1, r1, f1, cx, es, ys), ss, ck}, cl, u, p, n, z)) -> Gn2.Ends(g, q, s, c, e, wd, k, w0, j, t, xs, ys, ss, ck, id, o, fs, i1, o1, r1, f1, cx, es, cl, u, yv, c1):
  opens(g, q, s, c, e, wd, k, w0, j, t, xs, ys, ss, ck, id, o, fs, i1, o1, r1, f1, cx, es, cl, u, yv, c1, p, n, z, drop(t, xs, ys, ss, ck, id, o, fs, i1, o1, r1, f1, cx, es, k, ob), ev, tu,
    has(g, q, s, c, e, wd, k, w0, j, S.All{Gl.Fake(Con{t, xs}, id, o, fs, 1n+k, i1, o1, r1, f1, cx, es, ys), ss, ck}, cl, u, p, n, z, Gl.once(t, xs, id, o, fs, 1n+k, i1, o1, r1, f1, cx, es, ys, ss, ck, ob), bo), bo,
    Gs.lane(g, q, s, Me.Bit(c), e, wd, 2n+k, cl, u, p, n, z, t, xs, id, o, fs, k, i1, o1, r1, f1, cx, es, ys, S.Said.ids(ss), la))

def put(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +k: Nat, +w0: Nat, +j: N.Far, +a: S.All, +id: Nat, +o: S.Offer, +fs: S.Frames(), +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +cl: S.Cells, +u: Mm.Buffers, +yv: Xs(), +c1: Mm.Buffers, +p: U32, +n9: U32, +z: U32, +n: Nat, +on: S.All.once(a), +nw: {S.Nats.has(S.Tasks.owns(N.All.tasks(a)), i1) == False{} : Bool}, +ev: Qu.Env(g, 1n+k, Me.Bit(c), wd, w0, u), +tu: Gu3.Turn(g, k, cl, id, Con{Gl.Last(i1, o1, f1), es}, N.Other(Me.Bit(c)), u, yv, c1, e), +la: Tu.One(g, q, s, Me.Bit(c), e, wd, k, Gv.All.give(1n+k, n, a), cl, u, p, n9, z), +ou: Fs.But.off(Some{j}, N.Turn{g, q, s, Me.Bit(c), e, wd}, 1n+k, w0, Gv.All.give(1n+k, n, a), cl, u, p, n9, z), pl: Gi.Placed(Gv.All.give(1n+k, n, a), id, o, fs, k, i1, o1, r1, f1, cx, es)) -> Gn2.Done(g, q, s, c, e, wd, k, w0, j, a, id, o, fs, i1, o1, r1, f1, cx, es, cl, u, yv, c1):
  match pl:
    case Tuple{+t, Tuple{+xs, Tuple{+ys, +ea}}}:
      +ss = {N.All.said(Gv.All.give(1n+k, n, a)) : List<&2, S.Said>}
      +ck = {N.All.check(Gv.All.give(1n+k, n, a)) : Maybe<&2, Ss.Call>}
      +ob = {(%ea : S.All.once(_); Gi.once.give(a, n, 1n+k, on)) : S.All.once(S.All{Gl.Real(Con{t, xs}, id, o, fs, 1n+k, i1, o1, r1, f1, cx, es, ys), ss, ck})}
      (n, (t, (xs, (ys, (ss, (ck, (ea, faked(g, q, s, c, e, wd, k, w0, j, t, xs, ys, ss, ck, id, o, fs, i1, o1, r1, f1, cx, es, cl, u, yv, c1, p, n9, z, ob, ev, tu,
        (%ea : Tu.One(g, q, s, Me.Bit(c), e, wd, k, _, cl, u, p, n9, z); la),
        Gs.off(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, cl, u, p, n9, z, t, xs, id, o, fs, k, i1, o1, r1, f1, cx, es, ys, ss, ck, Gw3.none(a, n, t, xs, id, o, fs, k, i1, o1, r1, f1, cx, es, ys, ss, ck, ea, ob, nw), (%ea : Fs.But.off(Some{j}, N.Turn{g, q, s, Me.Bit(c), e, wd}, 1n+k, w0, _, cl, u, p, n9, z); ou))))))))))

# The way to U
# ------------

def begun(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +k: Nat, +w0: Nat, +j: N.Far, +t9: S.Task, +ts: Re.Tasks(), +s9: List<&2, S.Said>, +c9: Maybe<&2, Ss.Call>, +cs: Mm.Buffers, +cl: S.Cells, +p: U32, +m: U32, +z: U32, +dd: Mm.Buffer, +sp: S.Space, +hs: {S.Spaces.of(N.Cells.lanes(cl), 1n+k) == Some{sp} : Maybe<&2, S.Space>}, +own: Nat, +hf: U32, +y1: U32, +gh: Gx.Ghost(g, cl, cs, Ru.U(cs, dd), own, hf, y1), +ro: Re.Room(N.Prog.two(g)), +l64: Gc.Le(2n+k, 64n), +w64: Gc.Le(wd, 64n), +oo: Gh.Only(cs, Ru.U(cs, dd)), +h0: Gc.Le(w0, 64n), +n: Nat, +md: Wo.Mid(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, S.All{Con{t9, ts}, s9, c9}, cl, cs, p, m, z), h: Wo.Begun(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, n, t9, ts, s9, c9, cl, cs, p, m, z)) -> Gc.And(Fs.But.off(Some{j}, O.T(g, q, s, c, e, wd), 1n+k, w0, Gv.All.give(1n+k, n, S.All{Con{t9, ts}, s9, c9}), cl, Ru.U(cs, dd), p, m, z), Tu.One(g, q, s, Me.Bit(c), e, wd, k, Gv.All.give(1n+k, n, S.All{Con{t9, ts}, s9, c9}), cl, Ru.U(cs, dd), p, m, z)):
  match h:
    case Tuple{+bo, Tuple{+la, Tuple{+on, +ha}}}:
      +b = {Gv.All.give(1n+k, n, S.All{Con{t9, ts}, s9, c9}) : S.All}
      +wr = {Tu.wrote(g, k, cl, cs, Ru.U(cs, dd), l64, ro, Ao.keep(g, k, cl, cs, dd, sp, oo, hs), K.p2.fst(Re.Memory.fits(cs), Re.Memory.fits(Ru.U(cs, dd)), Ao.fits(g, cl, cs, Ru.U(cs, dd), own, hf, y1, gh))) : Dr.Wrote(g, 1n+k, Nil{}, cl, cs, Ru.U(cs, dd))}
      (Wo.off(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, b, cl, cs, Ru.U(cs, dd), p, m, z, w64, h0, Sp.bit(c), wr, on, ha, bo), Af.one(g, q, s, c, e, wd, w0, k, S.All{Con{t9, ts}, s9, c9}, b, Some{j}, cl, cs, dd, own, hf, y1, p, m, z, w64, l64, gh, la, Af.root(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, S.All{Con{t9, ts}, s9, c9}, cl, cs, p, m, z, md)))

def boards(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +k: Nat, +w0: Nat, +j: N.Far, +t9: S.Task, +ts: Re.Tasks(), +s9: List<&2, S.Said>, +c9: Maybe<&2, Ss.Call>, +id: Nat, +o: S.Offer, +fs: S.Frames(), +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +cs: Mm.Buffers, +cl: S.Cells, +p: U32, +m: U32, +z: U32, +dd: Mm.Buffer, +sp: S.Space, +hs: {S.Spaces.of(N.Cells.lanes(cl), 1n+k) == Some{sp} : Maybe<&2, S.Space>}, +own: Nat, +hf: U32, +y1: U32, +gh: Gx.Ghost(g, cl, cs, Ru.U(cs, dd), own, hf, y1), +yv: Xs(), +c1: Mm.Buffers, +ro: Re.Room(N.Prog.two(g)), +sm: Sw.Small(N.Prog.two(g)), +l64: Gc.Le(2n+k, 64n), +w64: Gc.Le(wd, 64n), +oo: Gh.Only(cs, Ru.U(cs, dd)), +h0: Gc.Le(w0, 64n), +hw: Gc.Le(2n+k, wd), +wh: M.Whole(cs, 1), +qu: Cn.Quits(cs, N.Prog.two(g), 1n+k, Me.Bit(c)), +nw: {S.Nats.has(S.Tasks.owns(N.All.tasks(S.All{Con{t9, ts}, s9, c9})), i1) == False{} : Bool}, +ti: N.Task.in(ts, Gl.Waits(id, o, fs, 1n+k, i1, o1, r1, f1, es)), +ev: Qu.Env(g, 1n+k, Me.Bit(c), wd, w0, Ru.U(cs, dd)), +tu: Gu3.Turn(g, k, cl, id, Con{Gl.Last(i1, o1, f1), es}, N.Other(Me.Bit(c)), Ru.U(cs, dd), yv, c1, e), +md: Wo.Mid(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, S.All{Con{t9, ts}, s9, c9}, cl, cs, p, m, z), +on: S.All.once(S.All{Con{t9, ts}, s9, c9}), x: Hp.Ex(Xs(), xs => Cn.Boards(xs, g, Me.Bit(c), e, wd, w0, cs))) -> Gn2.Done(g, q, s, c, e, wd, k, w0, j, S.All{Con{t9, ts}, s9, c9}, id, o, fs, i1, o1, r1, f1, cx, es, cl, Ru.U(cs, dd), yv, c1):
  match x:
    case Tuple{+xv, +xb}:
      +n = {As.Gives(xv, 1n+k) : Nat}
      +bb = {begun(g, q, s, c, e, wd, k, w0, j, t9, ts, s9, c9, cs, cl, p, m, z, dd, sp, hs, own, hf, y1, gh, ro, l64, w64, oo, h0, n, md, Wo.begun(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, t9, ts, s9, c9, cl, cs, p, m, z, xv, ((hw, w64), (Sp.bit(c), (wh, sm))), qu, xb, md)) : Gc.And(Fs.But.off(Some{j}, O.T(g, q, s, c, e, wd), 1n+k, w0, Gv.All.give(1n+k, n, S.All{Con{t9, ts}, s9, c9}), cl, Ru.U(cs, dd), p, m, z), Tu.One(g, q, s, Me.Bit(c), e, wd, k, Gv.All.give(1n+k, n, S.All{Con{t9, ts}, s9, c9}), cl, Ru.U(cs, dd), p, m, z))}
      put(g, q, s, c, e, wd, k, w0, j, S.All{Con{t9, ts}, s9, c9}, id, o, fs, i1, o1, r1, f1, cx, es, cl, Ru.U(cs, dd), yv, c1, p, m, z, n, on, nw, ev, tu, K.p2.snd(Fs.But.off(Some{j}, O.T(g, q, s, c, e, wd), 1n+k, w0, Gv.All.give(1n+k, n, S.All{Con{t9, ts}, s9, c9}), cl, Ru.U(cs, dd), p, m, z), Tu.One(g, q, s, Me.Bit(c), e, wd, k, Gv.All.give(1n+k, n, S.All{Con{t9, ts}, s9, c9}), cl, Ru.U(cs, dd), p, m, z), bb), K.p2.fst(Fs.But.off(Some{j}, O.T(g, q, s, c, e, wd), 1n+k, w0, Gv.All.give(1n+k, n, S.All{Con{t9, ts}, s9, c9}), cl, Ru.U(cs, dd), p, m, z), Tu.One(g, q, s, Me.Bit(c), e, wd, k, Gv.All.give(1n+k, n, S.All{Con{t9, ts}, s9, c9}), cl, Ru.U(cs, dd), p, m, z), bb), Gi.placed(S.All{Con{t9, ts}, s9, c9}, n, id, o, fs, k, i1, o1, r1, f1, cx, es, on, Inr{ti}))

def parts(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +j: N.Far, +us: Mm.Buffers, +t9: S.Task, +ts: Re.Tasks(), +s9: List<&2, S.Said>, +c9: Maybe<&2, Ss.Call>, +id: Nat, +o: S.Offer, +fs: S.Frames(), +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +p: U32, +m: U32, +z: U32, +dd: Mm.Buffer, +sp: S.Space, +hs: {S.Spaces.of(N.Cells.lanes(cl), 1n+k) == Some{sp} : Maybe<&2, S.Space>}, +own: Nat, +hf: U32, +y1: U32, +gh: Gx.Ghost(g, cl, cs, Ru.U(cs, dd), own, hf, y1), +yv: Xs(), +c1: Mm.Buffers, +ro: Re.Room(N.Prog.two(g)), +sm: Sw.Small(N.Prog.two(g)), +l64: Gc.Le(2n+k, 64n), +w64: Gc.Le(wd, 64n), +oo: Gh.Only(cs, Ru.U(cs, dd)), +wh: M.Whole(cs, 1), +vx: Hp.Ex(Mm.Buffers, v => S.View.of(cs, 1n+k, N.Prog.two(g), v)), +nw: {S.Nats.has(S.Tasks.owns(N.All.tasks(S.All{Con{t9, ts}, s9, c9})), i1) == False{} : Bool}, +ti: N.Task.in(ts, Gl.Waits(id, o, fs, 1n+k, i1, o1, r1, f1, es)), +ev: Qu.Env(g, 1n+k, Me.Bit(c), wd, w0, Ru.U(cs, dd)), +tu: Gu3.Turn(g, k, cl, id, Con{Gl.Last(i1, o1, f1), es}, N.Other(Me.Bit(c)), Ru.U(cs, dd), yv, c1, e), ha: O.Home(g, q, s, c, e, wd, d, k, w0, most, S.All{Con{t9, ts}, s9, c9}, j, us, vs, bs, cs), +md: Wo.Mid(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, S.All{Con{t9, ts}, s9, c9}, cl, cs, p, m, z), hh: Wo.Mid(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, S.All{Con{t9, ts}, s9, c9}, cl, cs, p, m, z)) -> Gn2.Done(g, q, s, c, e, wd, k, w0, j, S.All{Con{t9, ts}, s9, c9}, id, o, fs, i1, o1, r1, f1, cx, es, cl, Ru.U(cs, dd), yv, c1):
  match ha hh:
    case Tuple{Tuple{+hw, +h0}, Tuple{_, Tuple{+tw, Tuple{+ec, _}}}} Tuple{Tuple{Tuple{_, Tuple{_, +on}}, _}, Tuple{Tuple{+rd, _}, _}}:
      boards(g, q, s, c, e, wd, k, w0, j, t9, ts, s9, c9, id, o, fs, i1, o1, r1, f1, cx, es, cs, cl, p, m, z, dd, sp, hs, own, hf, y1, gh, yv, c1, ro, sm, l64, w64, oo, h0, hw, wh, On.quits(N.Prog.two(g), k, c, bs, cs, sm, K.p2.fst(Ks.Same(cs, bs), Sc.Shared.same(cs, bs), tw), vx, ec), nw, ti, ev, tu, md, on, Tu.words(g, q, s, Me.Bit(c), e, wd, w0, 1n+k, Con{t9, ts}, cs, sm, Sp.bit(c), rd))

# LEMMA. yv, c1: what the pass left
def off(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, a: S.All, +j: N.Far, +us: Mm.Buffers, +id: Nat, +o: S.Offer, +fs: S.Frames(), +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +p: U32, +m: U32, +z: U32, +dd: Mm.Buffer, +sp: S.Space, +hs: {S.Spaces.of(N.Cells.lanes(cl), 1n+k) == Some{sp} : Maybe<&2, S.Space>}, +own: Nat, +hf: U32, +y1: U32, +gh: Gx.Ghost(g, cl, cs, Ru.U(cs, dd), own, hf, y1), +yv: Xs(), +c1: Mm.Buffers, +ro: Re.Room(N.Prog.two(g)), +sm: Sw.Small(N.Prog.two(g)), +l64: Gc.Le(2n+k, 64n), +w64: Gc.Le(wd, 64n), +oo: Gh.Only(cs, Ru.U(cs, dd)), +wh: M.Whole(cs, 1), +vx: Hp.Ex(Mm.Buffers, v => S.View.of(cs, 1n+k, N.Prog.two(g), v)), +nw: {S.Nats.has(S.Tasks.owns(N.All.tasks(a)), i1) == False{} : Bool}, +ti: N.Task.in(S.Tasks.rest(N.All.tasks(a)), Gl.Waits(id, o, fs, 1n+k, i1, o1, r1, f1, es)), +ev: Qu.Env(g, 1n+k, Me.Bit(c), wd, w0, Ru.U(cs, dd)), +tu: Gu3.Turn(g, k, cl, id, Con{Gl.Last(i1, o1, f1), es}, N.Other(Me.Bit(c)), Ru.U(cs, dd), yv, c1, e), ha: O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs), +md: Wo.Mid(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, a, cl, cs, p, m, z)) -> Gn2.Done(g, q, s, c, e, wd, k, w0, j, a, id, o, fs, i1, o1, r1, f1, cx, es, cl, Ru.U(cs, dd), yv, c1):
  match a nw ti ha md:
    case S.All{Nil{}, +ss, +ck} _ +ti _ _:
      Empty.absurd(Gn2.Done(g, q, s, c, e, wd, k, w0, j, S.All{Nil{}, ss, ck}, id, o, fs, i1, o1, r1, f1, cx, es, cl, Ru.U(cs, dd), yv, c1), ti)
    case S.All{Con{+t9, +ts}, +s9, +c9} +nw +ti ha +md:
      parts(g, q, s, c, e, wd, d, k, w0, most, j, us, t9, ts, s9, c9, id, o, fs, i1, o1, r1, f1, cx, es, vs, bs, cs, cl, p, m, z, dd, sp, hs, own, hf, y1, gh, yv, c1, ro, sm, l64, w64, oo, wh, vx, nw, ti, ev, tu, ha, md, md)
