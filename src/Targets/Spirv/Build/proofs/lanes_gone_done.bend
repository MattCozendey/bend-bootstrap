# What a lane leaves that gives its work up, in both modes
# ========================================================
#
# Done: the task had its place (the list Real of ./lanes_gone_lists.bend) after n of its offers were given, the turn of ./lanes_quits_turn.bend went from u to w, and the state without the task is there with the cells ds. LEMMA after: ./lanes_gone_closes.bend for it.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_after_at.bend as Aa
import ./lanes_give.bend as Gv
import ./lanes_given_up.bend as Gu
import ./lanes_gone_closes.bend as Gk
import ./lanes_gone_lists.bend as Gl
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_quits_after.bend as Qa
import ./lanes_quits_host.bend as Qh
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

def Ends(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +k: Nat, +w0: Nat, +j: N.Far, +t: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +id: Nat, +o: S.Offer, +fs: S.Frames(), +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +cl: S.Cells, +u: Mm.Buffers, +yv: Xs(), +c1: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, v2 => Hp.Ex(Xs(), xv => Hp.Ex(Mm.Buffers, y => Hp.Ex(Mm.Buffers, w => Hp.Ex(S.Cells, ds => Gc.And(Qu.Took(g, 1n+k, cl, Nil{}, id, Con{Gl.Last(i1, o1, f1), es}, N.Other(Me.Bit(c)), u, yv, c1, v2, xv, y, w), Gc.And(O.Kinds(g, q, s, c, e, wd, k, w0, S.All{Q.Aft(t, xs, ys), ss, ck}, j, w, ds), Gc.And(Qw.Left(N.Prog.two(g), id, S.Tasks.wants(Gu.Now(t, xs, ys)), u, w), Qo2.Cells(g, 1n+k, Qr.Recs(id, Con{Gl.Last(i1, o1, f1), es}, N.Other(Me.Bit(c)), w), cl, ds)))))))))

def Done(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +k: Nat, +w0: Nat, +j: N.Far, +a: S.All, +id: Nat, +o: S.Offer, +fs: S.Frames(), +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +cl: S.Cells, +u: Mm.Buffers, +yv: Xs(), +c1: Mm.Buffers) -> Data:
  Hp.Ex(Nat, n => Hp.Ex(S.Task, t => Hp.Ex(Re.Tasks(), xs => Hp.Ex(Re.Tasks(), ys => Hp.Ex(List<&2, S.Said>, ss => Hp.Ex(Maybe<&2, Ss.Call>, ck => Gc.And({Gv.All.give(1n+k, n, a) == S.All{Gl.Real(Con{t, xs}, id, o, fs, 1n+k, i1, o1, r1, f1, cx, es, ys), ss, ck} : S.All}, Ends(g, q, s, c, e, wd, k, w0, j, t, xs, ys, ss, ck, id, o, fs, i1, o1, r1, f1, cx, es, cl, u, yv, c1))))))))

# LEMMA
def after(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +id: Nat, +o: S.Offer, +fs: S.Frames(), +i1: Nat, +o1: S.Offer, +r1: Nc.Beside, +f1: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +cl: S.Cells, +cs: Mm.Buffers, +u: Mm.Buffers, +vs: Xs(), +yv: Xs(), +c1: Mm.Buffers, -R: Type, +hl: Gc.Le(2n+k, 64n), +ro: Re.Room(N.Prog.two(g)), +on: S.All.once(a), h: Done(g, q, s, c, e, wd, k, w0, j, a, id, o, fs, i1, o1, r1, f1, cx, es, cl, u, yv, c1), m1: N.Means(O.T(g, q, s, c, e, wd), a), +hu: O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, u, u), f: @+xv: Xs() -> @+w: Mm.Buffers -> @+sv: Qa.Saves(1n+k, yv, c1, xv, w) -> @af: Aa.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Some{cl}, cs, w) -> R) -> R:
  match h:
    case Tuple{+n, Tuple{+t, Tuple{+xs, Tuple{+ys, Tuple{+ss, Tuple{+ck, Tuple{+ea, Tuple{+v2, Tuple{+xv, Tuple{+y, Tuple{+w, Tuple{+ds, Tuple{+tk, Tuple{+st, Tuple{+lf, +ce}}}}}}}}}}}}}}}:
      f(xv, w, K.p2.fst(Qa.Saves(1n+k, yv, c1, xv, w), Qh.Wrote(1n+k, g, cl, Qr.Recs(id, Con{Gl.Last(i1, o1, f1), es}, N.Other(Me.Bit(c)), w), Qth.Ls(Nil{}, Sw2.Notes(Con{Gl.Last(i1, o1, f1), es}, N.Other(Me.Bit(c)), id)), u, w), Qa.wrote(g, 1n+k, cl, Nil{}, id, Con{Gl.Last(i1, o1, f1), es}, N.Other(Me.Bit(c)), u, yv, c1, v2, xv, y, w, hl, ro, tk)),
        Gk.closes(g, q, s, c, e, wd, d, k, w0, most, a, j, us, t, xs, ys, ss, ck, id, o, fs, i1, o1, r1, f1, cx, es, n, cl, cs, u, vs, yv, c1, v2, xv, y, w, ds, hl, ro, ea, on, st, lf, ce, tk, m1, hu))
