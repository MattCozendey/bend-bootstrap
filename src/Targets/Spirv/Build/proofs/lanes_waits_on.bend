# A lane that found no result, while all lanes work
# =================================================
#
# LEMMA saves: from Mid.on of ./lanes_now.bend and what the save leaves to After.open. LEMMA mine: Now of ./lanes_left_law.bend for a lane with a task that it is about to leave, when its record has no result and its offer was not
# given up by others. LEMMA gone: the same for a lane without a task, whose record nobody needs.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/max.bend as Mx
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/again.bend as Ag
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/leave_end_text.bend as Et
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/search.bend as Sr
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_after_at.bend as At
import ./lanes_counted.bend as Cn
import ./lanes_counted_proof.bend as Cp
import ./lanes_decide_rests.bend as Dr
import ./lanes_give.bend as Gv
import ./lanes_kept_same.bend as Ks
import ./lanes_known_on.bend as Ko
import ./lanes_lane.bend as La
import ./lanes_lane_vars.bend as Lv
import ./lanes_left_facts.bend as Fa
import ./lanes_left_found.bend as Lx
import ./lanes_left_law.bend as Ll
import ./lanes_left_pass.bend as Lp
import ./lanes_left_reads.bend as Ld
import ./lanes_left_shared.bend as Sh
import ./lanes_left_state.bend as Lt
import ./lanes_left_which.bend as Lh
import ./lanes_left_ways_join.bend as Lw
import ./lanes_main.bend as M
import ./lanes_marks_shown.bend as Mk
import ./lanes_noted_left.bend as Nl
import ./lanes_now.bend as N
import ./lanes_quits_on.bend as Qo
import ./lanes_quits_saves.bend as Qs
import ./lanes_reads.bend as Lr
import ./lanes_ready_moved.bend as Mv
import ./lanes_ready_save.bend as Sv
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_rests_first.bend as F
import ./lanes_rests_regs.bend as Rr
import ./lanes_rests_slot.bend as Mw
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_waits_found.bend as Wf
import ./lanes_waits_now.bend as Wn
import ./lanes_waits_open.bend as O
import ./lanes_waits_rds.bend as Rd
import ./lanes_waits_ready.bend as Wr
import ./lanes_waits_save.bend as Ws
import ./lanes_waits_turn.bend as Tu
import ./lanes_used.bend as Us

def Xs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Out() -> Data:
  Maybe<&2, Me.St>

# The turn
# --------

# Mid.on, with its witnesses
def On(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +k: Nat, +w0: Nat, +a: S.All, +j: N.Far, +cs: Mm.Buffers, +cl: S.Cells, +m: U32, +p: U32, +n: U32, +z: U32) -> Data:
  Gc.And(N.Body.far(Some{j}, O.T(g, q, s, c, e, wd), 1n+k, a, cl, cs, m, p, n, z), Gc.And(Gc.And(N.Read.now(O.T(g, q, s, c, e, wd), 1n+k, w0, N.All.tasks(a), cs), Gc.And(N.Deal.now(O.T(g, q, s, c, e, wd), 1n+k, w0, N.All.tasks(a), cl, cs), Gc.And(N.Heard.pages(1n+k, w0, wd, cs, N.Prog.two(g), N.Other(Me.Bit(c)), e, cl, p, n, z), N.Read.pieces(cs, N.Prog.two(g), N.Other(Me.Bit(c)), p, n, z, cl)))),
    Gc.And(N.Said.first(1n+k, N.Firsts(cs, N.Prog.two(g), Me.Bit(c), e, wd, m, p, n, z)), N.Banks.now(cs, N.Prog.two(g), Me.Bit(c), 1n+k, wd))))

def Own(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +k: Nat, +a: S.All, +j: N.Far, +cl: S.Cells, +w: Mm.Buffers, +n: Nat) -> Data:
  Al.Tasks.own(Some{j}, Gv.Tasks.give(1n+k, n, N.All.tasks(a)), 1n+k, O.T(g, q, s, c, e, wd), S.Said.ids(N.All.said(a)), cl, w)

def own.of(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +k: Nat, a: S.All, +j: N.Far, +cl: S.Cells, +w: Mm.Buffers, +n: Nat, h: Own(g, q, s, c, e, wd, k, a, j, cl, w, n)) -> Al.Tasks.own(Some{j}, N.All.tasks(Gv.All.give(1n+k, n, a)), 1n+k, O.T(g, q, s, c, e, wd), S.Said.ids(N.All.said(Gv.All.give(1n+k, n, a))), cl, w):
  match a h:
    case S.All{_, _, _} h:
      h

def quits(+two: Nat, +k: Nat, +c: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, +sm: Sw.Small(two), +ks: Ks.Same(cs, bs), +vx: Hp.Ex(Mm.Buffers, v => S.View.of(cs, 1n+k, two, v)), h: Cn.Quits(bs, two, 1n+k, Me.Bit(c))) -> Cn.Quits(cs, two, 1n+k, Me.Bit(c)):
  match h:
    case Inl{+a}:
      Inl{Sh.link(two, 1n+k, bs, cs, 104n, G.At.echo(), 0, sm, ks, {==}, {==}, vx, a)}
    case Inr{Tuple{+id, +a}}:
      Inr{(id, Sh.link(two, 1n+k, bs, cs, 104n, G.At.echo(), U32.add(S.Bytes(id), U32.shln(U32.add(2, N.Other(Me.Bit(c))), 2n)), sm, ks, {==}, {==}, vx, a))}

def wide(+n: Nat) -> Gc.Le(M.Wide(n), 64n):
  Mx.min.l(N.Lanes.most(), Nat.pow(2n, U32.log2(Gr.U(n))))

def whole.of(d: M.Disp, +two: Nat, +wd: Nat, +bs: Mm.Buffers, h: M.Fits(d, two, wd, bs)) -> Gc.And(M.Whole(bs, 1), Gc.Le(wd, 64n)):
  match d h:
    case M.Disp{+n, +size, +kk} Tuple{+ew, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+a, _}}}}}}}:
      (a, (%Equal.sym(Nat, wd, M.Wide(n), ew) : Gc.Le(_, 64n); wide(n)))

def once.of(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +o: Nat, +a: S.All, +us: List<&2, S.Task>, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32, h: N.Others.now.far(i, N.Turn{g, q, s, r, e, w}, o, a, us, cs, bs, p, k, c)) -> S.All.once(a):
  match h:
    case Tuple{Tuple{_, Tuple{_, a1}}, _}:
      a1

def join(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +m: U32, +p: U32, +n: U32, +z: U32, +xs: Xs(), +w: Mm.Buffers, +l64: Gc.Le(2n+k, 64n), +w64: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +lt: S.Yes(U32.is_lt(Me.Bit(c), 2)), +ro: Re.Room(N.Prog.two(g)), +sm: Sw.Small(N.Prog.two(g)), +mf: Re.Memory.fits(cs),
  +vx: Hp.Ex(Mm.Buffers, v => S.View.of(cs, 1n+k, N.Prog.two(g), v)), +on: S.All.once(a), +mv: Mw.Moved(N.Prog.two(g), 1n+k, cs, w), +kp: F.Keep(g, k, cl, cs, w), ow: @+i: Nat -> Own(g, q, s, c, e, wd, k, a, j, cl, w, i), m1: N.Means(O.T(g, q, s, c, e, wd), a), +ho: O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs),
  +ca: Tu.Calm(m, cs, N.Prog.two(g), e, k), h: Tu.Begun(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, a, cl, cs, m, p, n, z, xs)) -> At.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Some{cl}, cs, w):
  match h:
    case Tuple{+out, +one}:
      +i = As.Gives(xs, 1n+k)
      O.opens(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, i, w, cl, cl, At.same(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), cs, cl, K.p2.fst(Dr.Cells(g, cl, cs), N.Noted(N.Numbers(Tu.Given(xs, k, a)), N.Cells.notes(cl)), Dr.seen(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, 1n+k, Tu.Given(xs, k, a), cl, cs, m, p, n, z, out))), sm, vx, on, mv, F.rest(g, k, cl, cs, w, ro, kp, mv),
        Inl{Tu.closes(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, Tu.Given(xs, k, a), cl, cs, w, m, p, n, z, l64, w64, h0, lt, ro, kp, mf, mv, one, own.of(g, q, s, c, e, wd, k, a, j, cl, w, i, ow(i)), ca, out)}, m1, ho)

# the boards of the last dispatch
def boards(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +m: U32, +p: U32, +n: U32, +z: U32, +w: Mm.Buffers, +hw: Gc.Le(2n+k, wd), +w64: Gc.Le(wd, 64n), +h0: Gc.Le(w0, 64n), +lt: S.Yes(U32.is_lt(Me.Bit(c), 2)), +ro: Re.Room(N.Prog.two(g)), +sm: Sw.Small(N.Prog.two(g)), +wh: M.Whole(cs, 1),
  +vx: Hp.Ex(Mm.Buffers, v => S.View.of(cs, 1n+k, N.Prog.two(g), v)), +qu: Cn.Quits(cs, N.Prog.two(g), 1n+k, Me.Bit(c)), +mv: Mw.Moved(N.Prog.two(g), 1n+k, cs, w), +kp: F.Keep(g, k, cl, cs, w), ow: @+i: Nat -> Own(g, q, s, c, e, wd, k, a, j, cl, w, i), m1: N.Means(O.T(g, q, s, c, e, wd), a), +ho: O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs),
  +ot: N.Others.now.far(Some{j}, O.T(g, q, s, c, e, wd), 1n+k, a, N.All.tasks(a), cl, cs, p, n, z), +hb: N.Body.far(Some{j}, O.T(g, q, s, c, e, wd), 1n+k, a, cl, cs, m, p, n, z), +rd: N.Read.now(O.T(g, q, s, c, e, wd), 1n+k, w0, N.All.tasks(a), cs), +dl: N.Deal.now(O.T(g, q, s, c, e, wd), 1n+k, w0, N.All.tasks(a), cl, cs), +rp: Gc.And(La.Heard.now(1n+k, cs, N.Prog.two(g), wd, cl, m, p, n, z), N.Read.pieces(cs, N.Prog.two(g), N.Other(Me.Bit(c)), p, n, z, cl)),
  +fi: N.Said.first(1n+k, N.Firsts(cs, N.Prog.two(g), Me.Bit(c), e, wd, m, p, n, z)), +ba: N.Banks.now(cs, N.Prog.two(g), Me.Bit(c), 1n+k, wd), h: Hp.Ex(Xs(), xs => Cn.Boards(xs, g, Me.Bit(c), e, wd, w0, cs))) -> At.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Some{cl}, cs, w):
  match h:
    case Tuple{+xs, +xb}:
      join(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, cl, m, p, n, z, xs, w, K.le.trans(2n+k, wd, 64n, hw, w64), w64, h0, lt, ro, sm, Qo.fits(cs, Nl.pages(cs, wh)), vx, once.of(Some{j}, g, q, s, Me.Bit(c), e, wd, 1n+k, a, N.All.tasks(a), cl, cs, p, n, z, ot), mv, kp, ow, m1, ho,
        Tu.calm(Some{j}, g, q, s, Me.Bit(c), e, wd, k, a, cl, cs, m, p, n, z, K.le.trans(2n+k, wd, 64n, hw, w64), hb),
        Tu.begun(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, a, cl, cs, m, p, n, z, xs, ((hw, w64), (lt, (wh, sm))), qu, xb, ot, hb, rd, dl, rp, fi, ba))

def others(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +l: Nat, +a: S.All, +ix: Maybe<&2, N.Far>, +cs: S.Cells, +bs: Mm.Buffers, +m: U32, +p: U32, +n: U32, +z: U32, h: N.Body.far(ix, N.Turn{g, q, s, r, e, w}, l, a, cs, bs, m, p, n, z)) -> N.Others.now.far(ix, N.Turn{g, q, s, r, e, w}, l, a, N.All.tasks(a), cs, bs, p, n, z):
  match h:
    case Tuple{a1, _}:
      a1

# LEMMA. w: the memory after the save
def saves(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +m: U32, +p: U32, +n: U32, +z: U32, +w: Mm.Buffers, +ro: Re.Room(N.Prog.two(g)), +sm: Sw.Small(N.Prog.two(g)), +wh: Gc.And(M.Whole(cs, 1), Gc.Le(wd, 64n)), +vx: Hp.Ex(Mm.Buffers, v => S.View.of(cs, 1n+k, N.Prog.two(g), v)),
  +mv: Mw.Moved(N.Prog.two(g), 1n+k, cs, w), +kp: F.Keep(g, k, cl, cs, w), ow: @+i: Nat -> Own(g, q, s, c, e, wd, k, a, j, cl, w, i), m1: N.Means(O.T(g, q, s, c, e, wd), a), +ho: O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs), ha: O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs), h: On(g, q, s, c, e, wd, k, w0, a, j, cs, cl, m, p, n, z)) -> At.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Some{cl}, cs, w):
  match ha h:
    case Tuple{Tuple{+hw, +h0}, Tuple{_, Tuple{+tw, Tuple{+ec, _}}}} Tuple{+hb, Tuple{Tuple{+rd, Tuple{+dl, Tuple{+aw, +rp}}}, Tuple{+fi, Tuple{+lt, +bn}}}}:
      +two = N.Prog.two(g)
      boards(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, cl, m, p, n, z, w, hw, K.p2.snd(M.Whole(cs, 1), Gc.Le(wd, 64n), wh), h0, lt, ro, sm, K.p2.fst(M.Whole(cs, 1), Gc.Le(wd, 64n), wh), vx, quits(two, k, c, bs, cs, sm, K.p2.fst(Ks.Same(cs, bs), Sc.Shared.same(cs, bs), tw), vx, ec), mv, kp, ow, m1, ho,
        others(g, q, s, Me.Bit(c), e, wd, 1n+k, a, Some{j}, cl, cs, m, p, n, z, hb), hb, rd, dl, ((Unit{}, Us.away.less(two, wd, cs, N.Cells.lanes(cl), 1n+k, aw)), rp), fi, (lt, bn), Tu.words(g, q, s, Me.Bit(c), e, wd, w0, 1n+k, N.All.tasks(a), cs, sm, lt, rd))
