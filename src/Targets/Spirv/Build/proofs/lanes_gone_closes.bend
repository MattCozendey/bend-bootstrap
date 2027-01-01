# The state behind the save of a lane that gives its work up, from its parts
# ==========================================================================
#
# What both modes need (./lanes_gone_many.bend, ./lanes_gone_off.bend). LEMMA closes: ./lanes_gone_after.bend, for the save of ./lanes_gone_turn.bend. u: the memory of the pass.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../tuning.bend as Tn
import ./lanes_after_at.bend as Aa
import ./lanes_again_step.bend as Sp
import ./lanes_give.bend as Gv
import ./lanes_given_up.bend as Gu
import ./lanes_gone_after.bend as Ga
import ./lanes_gone_given.bend as Gi
import ./lanes_gone_lists.bend as Gl
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_quits_after.bend as Qa
import ./lanes_quits_host.bend as Qh
import ./lanes_quits_law.bend as Ql
import ./lanes_quits_off.bend as Qo2
import ./lanes_quits_recs.bend as Qr
import ./lanes_quits_state.bend as Q
import ./lanes_quits_thin.bend as Qth
import ./lanes_quits_turn.bend as Qu
import ./lanes_quits_went.bend as Qw
import ./lanes_rest.bend as Re
import ./lanes_saves_writes.bend as Sw2
import ./lanes_state.bend as S
import ./lanes_waits_open.bend as O

def Xs() -> Data:
  List<&2, U32>

def lay(g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +u: Mm.Buffers, h: N.Loaded(N.Turn{g, q, s, r, e, wd}, u)) -> {N.Prog.layout(g) == Tn.layout() : Rt.Layout}:
  match g h:
    case N.Prog{+ps, +n, +y, +top, +two, +ms} Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+ly, _}}}}}:
      ly

def loaded(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +u: Mm.Buffers, h: O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, u, u)) -> N.Loaded(O.T(g, q, s, c, e, wd), u):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+ld, _}}}}}}}}:
      ld

def env.of(+g: N.Prog, +k: Nat, +c: Bool, +wd: Nat, +w0: Nat, +u: Mm.Buffers, +w64: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +l64: Gc.Le(2n+k, 64n), +ro: Re.Room(N.Prog.two(g)), +sm: Sw.Small(N.Prog.two(g)), +wh: M.Whole(u, 1), h: Gc.And(Gc.Layout.fine(N.Prog.layout(g)), Gc.Le(S.Watch.words(), Rt.Layout.start(N.Prog.layout(g))))) -> Qu.Env(g, 1n+k, Me.Bit(c), wd, w0, u):
  match h:
    case Tuple{+ly, +ws}:
      ((w64, (h0, (Sp.bit(c), l64))), ((ro, sm), (ly, (ws, wh))))

# LEMMA
def env(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +u: Mm.Buffers, +w64: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +l64: Gc.Le(2n+k, 64n), +ro: Re.Room(N.Prog.two(g)), +sm: Sw.Small(N.Prog.two(g)), +wh: M.Whole(u, 1), +hu: O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, u, u)) -> Qu.Env(g, 1n+k, Me.Bit(c), wd, w0, u):
  env.of(g, k, c, wd, w0, u, w64, h0, l64, ro, sm, wh, Ql.fine(N.Prog.layout(g), lay(g, q, s, Me.Bit(c), e, wd, u, loaded(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, u, hu))))

def closes.at(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +t: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +id: Nat, +o: S.Offer, +fs: S.Frames(), +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +n: Nat, +cl: S.Cells, +cs: Mm.Buffers, +u: Mm.Buffers, +vs: Xs(), +yv: Xs(), +c1: Mm.Buffers, +s2: S.Space, +en: Nat, +nx: Nt.Wd, +vu: Mm.Buffers, +v2: Mm.Buffers, +xv: Xs(), +y: Mm.Buffers, +w: Mm.Buffers, +ds: S.Cells, +hl: Gc.Le(2n+k, 64n), +ro: Re.Room(N.Prog.two(g)), +ea: {Gv.All.give(1n+k, n, a) == S.All{Gl.Real(Con{t, xs}, id, o, fs, 1n+k, i1, o1, r1, f1, cx, es, ys), ss, ck} : S.All}, +on: S.All.once(a), +st: O.Kinds(g, q, s, c, e, wd, k, w0, S.All{Q.Aft(t, xs, ys), ss, ck}, j, w, ds), +lf: Qw.Left(N.Prog.two(g), id, S.Tasks.wants(Gu.Now(t, xs, ys)), u, w),
  ce: Qo2.Cells(g, 1n+k, Qr.Recs(id, Con{Gl.Last(i1, o1, f1), es}, N.Other(Me.Bit(c)), w), cl, ds), wr: Gc.And(Qa.Saves(1n+k, yv, c1, xv, w), Qh.Wrote(1n+k, g, cl, Qr.Recs(id, Con{Gl.Last(i1, o1, f1), es}, N.Other(Me.Bit(c)), w), Qth.Ls(Nil{}, Sw2.Notes(Con{Gl.Last(i1, o1, f1), es}, N.Other(Me.Bit(c)), id)), u, w)), m1: N.Means(O.T(g, q, s, c, e, wd), a), +hu: O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, u, u)) -> Aa.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Some{cl}, cs, w):
  match ce wr:
    case Tuple{+sc, +sh} Tuple{_, +wo}:
      Ga.after(g, q, s, c, e, wd, d, k, w0, most, a, j, us, t, xs, ys, id, o, fs, S.Point.waits{i1, o1, r1, f1}, es, ss, ck, n, cl, cs, u, vs, w, ds, cl, Qr.Recs(id, Con{Gl.Last(i1, o1, f1), es}, N.Other(Me.Bit(c)), w), Qth.Ls(Nil{}, Sw2.Notes(Con{Gl.Last(i1, o1, f1), es}, N.Other(Me.Bit(c)), id)), ea, on, (%ea : S.All.once(_); Gi.once.give(a, n, 1n+k, on)), st, Aa.moved(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), cs, cl, ds, Qr.Recs(id, Con{Gl.Last(i1, o1, f1), es}, N.Other(Me.Bit(c)), w), sc, sh), lf, wo, m1, hu)

# LEMMA
def closes(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +t: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +id: Nat, +o: S.Offer, +fs: S.Frames(), +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +n: Nat, +cl: S.Cells, +cs: Mm.Buffers, +u: Mm.Buffers, +vs: Xs(), +yv: Xs(), +c1: Mm.Buffers, +s2: S.Space, +en: Nat, +nx: Nt.Wd, +vu: Mm.Buffers, +v2: Mm.Buffers, +xv: Xs(), +y: Mm.Buffers, +w: Mm.Buffers, +ds: S.Cells, +hl: Gc.Le(2n+k, 64n), +ro: Re.Room(N.Prog.two(g)), +ea: {Gv.All.give(1n+k, n, a) == S.All{Gl.Real(Con{t, xs}, id, o, fs, 1n+k, i1, o1, r1, f1, cx, es, ys), ss, ck} : S.All}, +on: S.All.once(a), +st: O.Kinds(g, q, s, c, e, wd, k, w0, S.All{Q.Aft(t, xs, ys), ss, ck}, j, w, ds), +lf: Qw.Left(N.Prog.two(g), id, S.Tasks.wants(Gu.Now(t, xs, ys)), u, w),
  ce: Qo2.Cells(g, 1n+k, Qr.Recs(id, Con{Gl.Last(i1, o1, f1), es}, N.Other(Me.Bit(c)), w), cl, ds), tk: Qu.Took(g, 1n+k, cl, Nil{}, id, Con{Gl.Last(i1, o1, f1), es}, N.Other(Me.Bit(c)), u, yv, c1, v2, xv, y, w), m1: N.Means(O.T(g, q, s, c, e, wd), a), +hu: O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, u, u)) -> Aa.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Some{cl}, cs, w):
  closes.at(g, q, s, c, e, wd, d, k, w0, most, a, j, us, t, xs, ys, ss, ck, id, o, fs, i1, o1, r1, f1, cx, es, n, cl, cs, u, vs, yv, c1, s2, en, nx, vu, v2, xv, y, w, ds, hl, ro, ea, on, st, lf, ce, Qa.wrote(g, 1n+k, cl, Nil{}, id, Con{Gl.Last(i1, o1, f1), es}, N.Other(Me.Bit(c)), u, yv, c1, v2, xv, y, w, hl, ro, tk), m1, hu)
