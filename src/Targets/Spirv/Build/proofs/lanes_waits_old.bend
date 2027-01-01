# A lane that found no result, when the first lane began a new epoch: from the save to After.open
# ================================================================================================
#
# As ./lanes_waits_on.bend, for the state "off" (./lanes_waits_off.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_after_at.bend as At
import ./lanes_counted.bend as Cn
import ./lanes_give.bend as Gv
import ./lanes_kept_same.bend as Ks
import ./lanes_lane.bend as La
import ./lanes_main.bend as M
import ./lanes_noted_left.bend as Nl
import ./lanes_now.bend as N
import ./lanes_quits_on.bend as Qo
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_rests_first.bend as F
import ./lanes_rests_slot.bend as Mw
import ./lanes_state.bend as S
import ./lanes_waits_off.bend as Wo
import ./lanes_waits_on.bend as Wn
import ./lanes_waits_open.bend as O
import ./lanes_waits_turn.bend as Tu

def Xs() -> Data:
  List<&2, U32>

def join(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +t0: S.Task, +ts: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +p: U32, +m: U32, +z: U32, +w: Mm.Buffers, +n: Nat, +l64: Gc.Le(2n+k, 64n), +h0: Gc.Le(w0, 64n), +lt: S.Yes(U32.is_lt(Me.Bit(c), 2)), +ro: Re.Room(N.Prog.two(g)), +sm: Sw.Small(N.Prog.two(g)), +wh: Gc.And(M.Whole(cs, 1), Gc.Le(wd, 64n)), +vx: Hp.Ex(Mm.Buffers, v => S.View.of(cs, 1n+k, N.Prog.two(g), v)), +mv: Mw.Moved(N.Prog.two(g), 1n+k, cs, w), +kp: F.Keep(g, k, cl, cs, w),
  ow: @+n: Nat -> Al.Tasks.own(None{}, Gv.Tasks.give(1n+k, n, ts), 1n+k, O.T(g, q, s, c, e, wd), S.Said.ids(ss), cl, w), m1: N.Means(O.T(g, q, s, c, e, wd), S.All{Con{t0, ts}, ss, ck}), +ho: O.Home(g, q, s, c, e, wd, d, k, w0, most, S.All{Con{t0, ts}, ss, ck}, j, us, vs, bs, cs), +h: Wo.Begun(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, n, t0, ts, ss, ck, cl, cs, p, m, z), +on: S.All.once(S.All{Con{t0, ts}, ss, ck})) -> At.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, S.All{Con{t0, ts}, ss, ck}, j, us), Some{cl}, cs, w):
  O.opens(g, q, s, c, e, wd, d, k, w0, most, S.All{Con{t0, ts}, ss, ck}, j, us, vs, bs, cs, n, w, cl, cl, At.same(O.H(g, q, s, c, e, wd, d, k, w0, most, S.All{Con{t0, ts}, ss, ck}, j, us), cs, cl, Wo.cells(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, n, t0, ts, ss, ck, cl, cs, p, m, z, h)), sm, vx, on, mv, F.rest(g, k, cl, cs, w, ro, kp, mv),
    Inr{Wo.closes(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, n, t0, ts, ss, ck, cl, cs, w, p, m, z, l64, K.p2.snd(M.Whole(cs, 1), Gc.Le(wd, 64n), wh), h0, lt, ro, kp, Qo.fits(cs, Nl.pages(cs, K.p2.fst(M.Whole(cs, 1), Gc.Le(wd, 64n), wh))), mv, ow(n), h)}, m1, ho)

def boards(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +t0: S.Task, +ts: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +p: U32, +m: U32, +z: U32, +w: Mm.Buffers, +hw: Gc.Le(2n+k, wd), +h0: Gc.Le(w0, 64n), +lt: S.Yes(U32.is_lt(Me.Bit(c), 2)), +qu: Cn.Quits(cs, N.Prog.two(g), 1n+k, Me.Bit(c)), +ro: Re.Room(N.Prog.two(g)), +sm: Sw.Small(N.Prog.two(g)), +wh: Gc.And(M.Whole(cs, 1), Gc.Le(wd, 64n)), +vx: Hp.Ex(Mm.Buffers, v => S.View.of(cs, 1n+k, N.Prog.two(g), v)), +mv: Mw.Moved(N.Prog.two(g), 1n+k, cs, w), +kp: F.Keep(g, k, cl, cs, w),
  ow: @+n: Nat -> Al.Tasks.own(None{}, Gv.Tasks.give(1n+k, n, ts), 1n+k, O.T(g, q, s, c, e, wd), S.Said.ids(ss), cl, w), m1: N.Means(O.T(g, q, s, c, e, wd), S.All{Con{t0, ts}, ss, ck}), +ho: O.Home(g, q, s, c, e, wd, d, k, w0, most, S.All{Con{t0, ts}, ss, ck}, j, us, vs, bs, cs), +h: Wo.Mid(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, S.All{Con{t0, ts}, ss, ck}, cl, cs, p, m, z), +on: S.All.once(S.All{Con{t0, ts}, ss, ck}), x: Hp.Ex(Xs(), xs => Cn.Boards(xs, g, Me.Bit(c), e, wd, w0, cs))) -> At.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, S.All{Con{t0, ts}, ss, ck}, j, us), Some{cl}, cs, w):
  match x:
    case Tuple{+xs, +xb}:
      +w64 = {K.p2.snd(M.Whole(cs, 1), Gc.Le(wd, 64n), wh) : Gc.Le(wd, 64n)}
      join(g, q, s, c, e, wd, d, k, w0, most, t0, ts, ss, ck, j, us, vs, bs, cs, cl, p, m, z, w, As.Gives(xs, 1n+k), K.le.trans(2n+k, wd, 64n, hw, w64), h0, lt, ro, sm, wh, vx, mv, kp, ow, m1, ho, Wo.begun(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, t0, ts, ss, ck, cl, cs, p, m, z, xs, ((hw, w64), (lt, (K.p2.fst(M.Whole(cs, 1), Gc.Le(wd, 64n), wh), sm))), qu, xb, h), on)

def parts(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +t0: S.Task, +ts: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +p: U32, +m: U32, +z: U32, +w: Mm.Buffers, +ro: Re.Room(N.Prog.two(g)), +sm: Sw.Small(N.Prog.two(g)), +wh: Gc.And(M.Whole(cs, 1), Gc.Le(wd, 64n)), +vx: Hp.Ex(Mm.Buffers, v => S.View.of(cs, 1n+k, N.Prog.two(g), v)), +mv: Mw.Moved(N.Prog.two(g), 1n+k, cs, w), +kp: F.Keep(g, k, cl, cs, w), ow: @+n: Nat -> Al.Tasks.own(None{}, Gv.Tasks.give(1n+k, n, ts), 1n+k, O.T(g, q, s, c, e, wd), S.Said.ids(ss), cl, w), m1: N.Means(O.T(g, q, s, c, e, wd), S.All{Con{t0, ts}, ss, ck}), +ho: O.Home(g, q, s, c, e, wd, d, k, w0, most, S.All{Con{t0, ts}, ss, ck}, j, us, vs, bs, cs), ha: O.Home(g, q, s, c, e, wd, d, k, w0, most, S.All{Con{t0, ts}, ss, ck}, j, us, vs, bs, cs), +h: Wo.Mid(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, S.All{Con{t0, ts}, ss, ck}, cl, cs, p, m, z), hh: Wo.Mid(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, S.All{Con{t0, ts}, ss, ck}, cl, cs, p, m, z)) -> At.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, S.All{Con{t0, ts}, ss, ck}, j, us), Some{cl}, cs, w):
  match ha hh:
    case Tuple{Tuple{+hw, +h0}, Tuple{_, Tuple{+tw, Tuple{+ec, _}}}} Tuple{Tuple{Tuple{_, Tuple{_, +on}}, _}, Tuple{Tuple{+rd, _}, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{+lt, _}, _}}}}}}}:
      boards(g, q, s, c, e, wd, d, k, w0, most, t0, ts, ss, ck, j, us, vs, bs, cs, cl, p, m, z, w, hw, h0, lt, Wn.quits(N.Prog.two(g), k, c, bs, cs, sm, K.p2.fst(Ks.Same(cs, bs), Sc.Shared.same(cs, bs), tw), vx, ec), ro, sm, wh, vx, mv, kp, ow, m1, ho, h, on, Tu.words(g, q, s, Me.Bit(c), e, wd, w0, 1n+k, Con{t0, ts}, cs, sm, lt, rd))

def none(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +p: U32, +m: U32, +z: U32, +w: Mm.Buffers, h: Wo.Mid(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, S.All{Nil{}, ss, ck}, cl, cs, p, m, z)) -> Empty:
  match h:
    case Tuple{Tuple{Tuple{_, Tuple{_, Tuple{+x, _}}}, _}, _}:
      x

# LEMMA. w: the memory after the save
def saves(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +p: U32, +m: U32, +z: U32, +w: Mm.Buffers, +ro: Re.Room(N.Prog.two(g)), +sm: Sw.Small(N.Prog.two(g)), +wh: Gc.And(M.Whole(cs, 1), Gc.Le(wd, 64n)), +vx: Hp.Ex(Mm.Buffers, v => S.View.of(cs, 1n+k, N.Prog.two(g), v)), +mv: Mw.Moved(N.Prog.two(g), 1n+k, cs, w), +kp: F.Keep(g, k, cl, cs, w), ow: @+n: Nat -> Al.Tasks.own(None{}, Gv.Tasks.give(1n+k, n, S.Tasks.rest(N.All.tasks(a))), 1n+k, O.T(g, q, s, c, e, wd), S.Said.ids(N.All.said(a)), cl, w), m1: N.Means(O.T(g, q, s, c, e, wd), a), +ho: O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs), +h: Wo.Mid(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, a, cl, cs, p, m, z)) -> At.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Some{cl}, cs, w):
  match a ow m1 ho h:
    case S.All{Nil{}, +ss, +ck} ow m1 +ho +h:
      Empty.absurd(At.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, S.All{Nil{}, ss, ck}, j, us), Some{cl}, cs, w), none(g, q, s, c, e, wd, d, k, w0, most, ss, ck, j, us, vs, bs, cs, cl, p, m, z, w, h))
    case S.All{Con{+t0, +ts}, +ss, +ck} ow m1 +ho +h:
      parts(g, q, s, c, e, wd, d, k, w0, most, t0, ts, ss, ck, j, us, vs, bs, cs, cl, p, m, z, w, ro, sm, wh, vx, mv, kp, ow, m1, ho, ho, h, h)
