# A lane whose work nobody needs any more: what is known, and the laws that are left
# =================================================================================
#
# As ./lanes_left_case.bend, for the way ended. Case: what Decides gives, the state opened, and the words that the lane reads. Mine: its task. Passed: the pass ran, and what it left: first it marked gv of its offers as given (from the entry fc on),
# then it wrote 5 at the link 17.
#
#   Reads.law   PREMISE: the state says what the lane reads, so the pass runs as ./lanes_ended_pass.bend says
#   Took.law    PREMISE: the save behind the pass writes what the save of a lane that fails writes, for the entries as they are marked
#   Ends.law    PREMISE: the state behind the save, without the task, in both modes
#   Facts.law   PREMISE: what the lane knows behind the pass
#   Room.law    PREMISE of ./lanes_room.bend: the room of a lane in a call

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_after_at.bend as Aa
import ./lanes_counted.bend as Cn
import ./lanes_ended_pass.bend as Ep
import ./lanes_ended_way.bend as Wy
import ./lanes_give.bend as Gv
import ./lanes_given_up.bend as Gu
import ./lanes_gone_pass.bend as Gp
import ./lanes_inside_find.bend as If
import ./lanes_lane.bend as La
import ./lanes_left_case.bend as Ca
import ./lanes_left_facts.bend as Fa
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_quits_off.bend as Qo2
import ./lanes_quits_recs.bend as Qr
import ./lanes_quits_state.bend as Q
import ./lanes_quits_turn.bend as Qu
import ./lanes_quits_went.bend as Qw
import ./lanes_ready_save.bend as Sv
import ./lanes_rest.bend as Re
import ./lanes_room_task.bend as Rt
import ./lanes_state.bend as S
import ./lanes_waits_open.bend as O
import ./lanes_waits_rds.bend as Rd
import ./lanes_works_marks.bend as Wm

def Xs() -> Data:
  List<&2, U32>


def Pre(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells) -> Data:
  Gc.And(Gc.And(Re.Room(N.Prog.two(g)), Gc.And(Gc.Le(2n+k, 64n), Gc.And(Sv.Twin(cs, bs), Gc.And(N.Lane.link(bs, N.Prog.two(g), 1n+k, G.At.epoch(), e), La.Known(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{vs, bs}))))),
    Gc.And(O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs), Gc.And(Gc.And(Sw.Small(N.Prog.two(g)), Gc.And(Gc.And(M.Whole(cs, 1), Gc.Le(wd, 64n)), Gc.And(If.Works(1n+k, N.Prog.two(g), cs), Rd.State(a, g, cl, cs)))), Ca.Mode(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl))))

def Case(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32) -> Data:
  Gc.And(Pre(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl), Gc.And(Fa.Decided(k, N.Prog.two(g), tn, Bool.not(c), vs, bs), Gc.And(Wy.Says(Gr.U(1n+k), Me.St{vs, bs}), Wm.Read(k, N.Prog.two(g), Bool.not(c), e, Nat.min(wd, w0), vs, bs))))

# the task that it works for
def Mine(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +t: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>) -> Data:
  Gc.And({N.All.tasks(a) == Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es), ys) : Re.Tasks()}, N.Task.goes.far(Ca.Ix(b, j), g, e, S.Said.ids(N.All.said(a)), cl, cs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es)))

def Some.mine(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells) -> Data:
  Hp.Ex(S.Task, t => Hp.Ex(Re.Tasks(), xs => Hp.Ex(Re.Tasks(), ys => Hp.Ex(Nat, id => Hp.Ex(S.Offer, o => Hp.Ex(S.Frames(), fs => Hp.Ex(Ss.Call, cx => Hp.Ex(List<&2, S.Entry>, es => Mine(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, t, xs, ys, id, o, fs, cx, es)))))))))

# yv, c1: what the pass left. m1: the memory when the offers are marked. rv: which results are there
def Passed(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +fc: Nat, +gv: Nat, +vs: Xs(), +bs: Mm.Buffers, +yv: Xs(), +c1: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, m1 => Hp.Ex(U32, rv => Gc.And(Gc.And({La.Run(Pa.Pass(), Gr.U(1n+k), Me.St{vs, bs}) == Some{Me.St{yv, c1}} : Maybe<&2, Me.St>}, {Bt.Marked(gv, fc, bs, two, 1n+k) == Some{m1} : Maybe<&2, Mm.Buffers>}),
    Gc.And({c1 == Ep.Five(two, 1n+k, m1) : Mm.Buffers}, Gc.And(L.Has.all(Gp.Stay(1n+k, two, tn, b, p, Nat.add(fc, gv), rv, vs), yv), Gc.And(Bt.Vars.has(yv, Ma.Run(), 0), Bt.Vars.has(yv, G.Fail(), 1)))))))

# the boards that the state says, and the pass with them. fc: the word 44
def Read(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +xv: Xs(), +p: U32, +fc: Nat, +yv: Xs(), +c1: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Cn.Boards(xv, g, Me.Bit(c), e, wd, w0, cs), S.Link.is(cs, N.Prog.two(g), U32.add(G.At.pieces(), Me.Bit(Bool.not(c))), p)), Gc.And(Gc.And(N.Lane.link(cs, N.Prog.two(g), 1n+k, 44, Gr.U(fc)), Gc.Le(Nat.add(fc, As.Gives(xv, 1n+k)), 8n)), Passed(k, N.Prog.two(g), tn, Bool.not(c), p, fc, As.Gives(xv, 1n+k), vs, bs, yv, c1)))

def Some.read(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32) -> Data:
  Hp.Ex(Xs(), xv => Hp.Ex(U32, p => Hp.Ex(Nat, fc => Hp.Ex(Xs(), yv => Hp.Ex(Mm.Buffers, c1 => Read(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, xv, p, fc, yv, c1))))))

# The save
# --------

def Took(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +id: Nat, +es: List<&2, S.Entry>, +xv: Xs(), +p: U32, +fc: Nat, +yv: Xs(), +c1: Mm.Buffers, +v2: Mm.Buffers, +zv: Xs(), +y: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Qu.Took(g, 1n+k, cl, Nil{}, id, Gv.Give(As.Gives(xv, 1n+k), es), N.Other(Me.Bit(c)), cs, yv, c1, v2, zv, y, w)

def Some.took(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +id: Nat, +es: List<&2, S.Entry>, +xv: Xs(), +p: U32, +fc: Nat, +yv: Xs(), +c1: Mm.Buffers) -> Data:
  Hp.Ex(Mm.Buffers, v2 => Hp.Ex(Xs(), zv => Hp.Ex(Mm.Buffers, y => Hp.Ex(Mm.Buffers, w => Took(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, id, es, xv, p, fc, yv, c1, v2, zv, y, w)))))

# the state without the task
def Ends(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +t: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +xv: Xs(), +p: U32, +fc: Nat, +yv: Xs(), +c1: Mm.Buffers, +w: Mm.Buffers, +ds: S.Cells) -> Data:
  Gc.And(O.Kinds(g, q, s, c, e, wd, k, w0, S.All{Q.Aft(t, xs, ys), N.All.said(a), N.All.check(a)}, j, w, ds), Gc.And(Qw.Left(N.Prog.two(g), id, S.Tasks.wants(Gu.Now(t, xs, ys)), cs, w), Qo2.Cells(g, 1n+k, Qr.Recs(id, Gv.Give(As.Gives(xv, 1n+k), es), N.Other(Me.Bit(c)), w), cl, ds)))

# The premises
# ------------

def Reads.law() -> Type:
  @+g: N.Prog -> @+q: Ss.Fix -> @+s: Fl.Step -> @+c: Bool -> @+e: U32 -> @+wd: Nat -> @+d: M.Disp -> @+k: Nat -> @+w0: Nat -> @+most: Nat -> @+a: S.All -> @+j: N.Far -> @+us: Mm.Buffers -> @+vs: Xs() -> @+bs: Mm.Buffers -> @+cs: Mm.Buffers -> @+b: Bool -> @+cl: S.Cells -> @+tn: U32 -> @+t: S.Task -> @+xs: Re.Tasks() -> @+ys: Re.Tasks() -> @+id: Nat -> @+o: S.Offer -> @+fs: S.Frames() -> @+cx: Ss.Call -> @+es: List<&2, S.Entry> -> Case(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn) -> Mine(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, t, xs, ys, id, o, fs, cx, es) -> Some.read(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn)

def Took.law() -> Type:
  @+g: N.Prog -> @+q: Ss.Fix -> @+s: Fl.Step -> @+c: Bool -> @+e: U32 -> @+wd: Nat -> @+d: M.Disp -> @+k: Nat -> @+w0: Nat -> @+most: Nat -> @+a: S.All -> @+j: N.Far -> @+us: Mm.Buffers -> @+vs: Xs() -> @+bs: Mm.Buffers -> @+cs: Mm.Buffers -> @+b: Bool -> @+cl: S.Cells -> @+tn: U32 -> @+t: S.Task -> @+xs: Re.Tasks() -> @+ys: Re.Tasks() -> @+id: Nat -> @+o: S.Offer -> @+fs: S.Frames() -> @+cx: Ss.Call -> @+es: List<&2, S.Entry> -> @+xv: Xs() -> @+p: U32 -> @+fc: Nat -> @+yv: Xs() -> @+c1: Mm.Buffers -> Case(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn) -> Mine(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, t, xs, ys, id, o, fs, cx, es) -> Read(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, xv, p, fc, yv, c1) -> Some.took(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, id, es, xv, p, fc, yv, c1)

def Ends.law() -> Type:
  @+g: N.Prog -> @+q: Ss.Fix -> @+s: Fl.Step -> @+c: Bool -> @+e: U32 -> @+wd: Nat -> @+d: M.Disp -> @+k: Nat -> @+w0: Nat -> @+most: Nat -> @+a: S.All -> @+j: N.Far -> @+us: Mm.Buffers -> @+vs: Xs() -> @+bs: Mm.Buffers -> @+cs: Mm.Buffers -> @+b: Bool -> @+cl: S.Cells -> @+tn: U32 -> @+t: S.Task -> @+xs: Re.Tasks() -> @+ys: Re.Tasks() -> @+id: Nat -> @+o: S.Offer -> @+fs: S.Frames() -> @+cx: Ss.Call -> @+es: List<&2, S.Entry> -> @+xv: Xs() -> @+p: U32 -> @+fc: Nat -> @+yv: Xs() -> @+c1: Mm.Buffers -> @+v2: Mm.Buffers -> @+zv: Xs() -> @+y: Mm.Buffers -> @+w: Mm.Buffers -> Case(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn) -> Mine(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, t, xs, ys, id, o, fs, cx, es) -> Read(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, xv, p, fc, yv, c1) -> Took(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, id, es, xv, p, fc, yv, c1, v2, zv, y, w) -> Hp.Ex(S.Cells, ds => Ends(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, t, xs, ys, id, o, fs, cx, es, xv, p, fc, yv, c1, w, ds))

def Facts.law() -> Type:
  @+g: N.Prog -> @+q: Ss.Fix -> @+s: Fl.Step -> @+c: Bool -> @+e: U32 -> @+wd: Nat -> @+d: M.Disp -> @+k: Nat -> @+w0: Nat -> @+most: Nat -> @+a: S.All -> @+j: N.Far -> @+us: Mm.Buffers -> @+vs: Xs() -> @+bs: Mm.Buffers -> @+cs: Mm.Buffers -> @+b: Bool -> @+cl: S.Cells -> @+tn: U32 -> @+t: S.Task -> @+xs: Re.Tasks() -> @+ys: Re.Tasks() -> @+id: Nat -> @+o: S.Offer -> @+fs: S.Frames() -> @+cx: Ss.Call -> @+es: List<&2, S.Entry> -> @+xv: Xs() -> @+p: U32 -> @+fc: Nat -> @+yv: Xs() -> @+c1: Mm.Buffers -> @+zv: Xs() -> @+w: Mm.Buffers -> Case(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn) -> Mine(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, t, xs, ys, id, o, fs, cx, es) -> Read(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn, xv, p, fc, yv, c1) -> {La.Does(La.Save.code(), Gr.U(1n+k), Me.St{yv, c1}) == Some{Me.St{zv, w}} : Maybe<&2, Me.St>} -> Aa.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Some{cl}, cs, w) -> Aa.Saved(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Some{cl}, cs, Me.St{yv, c1})
