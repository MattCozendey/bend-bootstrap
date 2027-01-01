# A lane that takes an offer: what is known, and the laws that are left
# =====================================================================
#
# As ./lanes_ended_case.bend, for the way enters. The task of the offer is in the list before the lane takes it, with the hand of this lane (S.Task.new): so a taken offer leaves the tasks as they are, and only the clause of the task changes, from
# N.Task.due to N.Task.goes.far. An offer that the pass dropped goes out of the list, as the task of ./lanes_ended_case.bend.
#
#   Pre      what Decides gives, the state opened, and the words that the lane reads
#   Taken    the lane is at the entry of the offer, in a room of its own, and has turns
#   Dropped  the offer was given up before the lane took it, and the lane rests with 5 at the link 17
#
#   Ends.law    PREMISE, MINE: the pass ends in one of the two, from the two runs of ./lanes_enters_piece.bend
#   Board.law   PREMISE, MINE: the state behind the save of a taken offer, in both modes
#   Rest.law    PREMISE, MINE: the words of the dispatch behind that save
#   Gone.law    PREMISE, MINE: the state behind the save of a dropped offer, without its task

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_boots.bend as Bo
import ./lanes_enter_runs.bend as Rn
import ./lanes_enter_way.bend as Wy
import ./lanes_enters_seen.bend as Es
import ./lanes_home.bend as Ho
import ./lanes_kept_back.bend as Kb
import ./lanes_lane.bend as La
import ./lanes_left_law.bend as Ll
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_quits_host.bend as Qh
import ./lanes_quits_state.bend as Q
import ./lanes_rest.bend as Re
import ./lanes_sees.bend as Se
import ./lanes_state.bend as S
import ./lanes_stay_ways.bend as Wz
import ./lanes_waits_off.bend as Wo
import ./lanes_waits_on.bend as Wn
import ./lanes_waits_open.bend as O
import ./lanes_went.bend as We

def Xs() -> Data:
  List<&2, U32>

def St1() -> Data:
  Maybe<&2, Me.St>

# the state between two lanes, opened. m0, p0, k0, c0: the words of the first lane
def Mode(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +m0: U32, +p0: U32, +k0: U32, +c0: U32) -> Data:
  match b:
    case True{}:
      Wn.On(g, q, s, c, e, wd, k, w0, a, j, cs, cl, m0, p0, k0, c0)
    case False{}:
      Wo.Mid(Some{j}, g, q, s, Me.Bit(c), e, wd, w0, k, a, cl, cs, p0, k0, c0)

def Ix(b: Bool, +j: N.Far) -> Maybe<&2, N.Far>:
  Bool.pick(Maybe<&2, N.Far>, b, Some{j}, None{})

# what the lane has: its words (v) and the boards that it reads (xv)
def Words(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +v: Mm.Buffers, +ws: Xs(), +xv: Xs(), +tn: U32, +m0: U32, +p0: U32, +k0: U32, +c0: U32) -> Data:
  Gc.And(Gc.And(Kb.Saves(1n+k, N.Prog.two(g), Gr.U(1n+k), vs, bs, v, ws, cs), S.View.of(bs, 1n+k, N.Prog.two(g), v)), Rn.Basis(k, N.Prog.two(g), N.Prog.nums(g), N.Prog.layout(g), Ho.Prog.top(g), N.Prog.marks(g), wd, tn, e, Me.Bit(c), w0, v, vs, bs, xv))

# the dispatch
def Turn(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells) -> Data:
  Gc.And(Gc.And(Gc.Le(2n+k, wd), Gc.And(Gc.Le(wd, 64n), Gc.Le(w0, 64n))), Gc.And(Gc.And(M.Fits(d, N.Prog.two(g), wd, bs), We.Near(most, j)), Gc.And(Gc.And(La.Known(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{vs, bs}), Gc.And(La.Echoed(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{vs, bs}), La.Since(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), cs))),
    Gc.And(N.Loaded(O.T(g, q, s, c, e, wd), cs), Gc.And(N.Question.now(cs, N.Prog.two(g)), N.Asks.fit(N.Stuck(g, s), N.Prog.two(g), a, cs))))))

def Pre(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +v: Mm.Buffers, +ws: Xs(), +xv: Xs(), +tn: U32, +m0: U32, +p0: U32, +k0: U32, +c0: U32) -> Data:
  Gc.And(Gc.And(Wy.Says(Gr.U(1n+k), Me.St{vs, bs}), Words(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, ws, xv, tn, m0, p0, k0, c0)), Gc.And(Turn(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl), Mode(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, m0, p0, k0, c0)))

# the pass ran to yv and c1, and the save behind it gives w
def Ran(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +yv: Xs(), +c1: Mm.Buffers, +zv: Xs(), +w: Mm.Buffers, +r: Bool) -> Data:
  Gc.And(Gc.And({La.Run(Pa.Pass(), Gr.U(1n+k), Me.St{vs, bs}) == Some{Me.St{yv, c1}} : St1()}, Bt.Vars.has(yv, Ma.Run(), Me.Bit(r))), Gc.And({La.Does(La.Save.code(), Gr.U(1n+k), Me.St{yv, c1}) == Some{Me.St{zv, w}} : St1()},
    Gc.And(Gc.And(N.Lane.link(c1, N.Prog.two(g), 1n+k, G.At.epoch(), e), Gc.And(La.Sound(Gr.U(1n+k), Me.St{yv, c1}), Ll.Begun(r, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{yv, c1}))), Gc.And(La.Known(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{yv, c1}), La.Stays(La.Lo.code(1n+k), Gr.U(1n+k), Me.St{yv, c1})))))

# ds: the cells with the room of the lane. rs: the records that it writes. ls: the links of other lanes, none. gone: the piece, when it was a note
def Taken(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +id: Nat, +o: S.Offer, +fs: S.Frames(), +yv: Xs(), +c1: Mm.Buffers, +zv: Xs(), +w: Mm.Buffers, +rs: Re.Recs(), +ls: Xs(), +gone: Re.Spots(), +ds: S.Cells) -> Data:
  Gc.And(Ran(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, yv, c1, zv, w, True{}), Gc.And(Gc.And(N.Task.in(N.All.tasks(a), S.Task.new(id, o, fs, 1n+k)), Re.Step(g, 1n+k, rs, ls, gone, cl, ds, cs, w)),
    N.Task.goes.far(Ix(b, j), g, e, S.Said.ids(N.All.said(a)), ds, w, S.Task.new(id, o, fs, 1n+k))))

def Dropped(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +t: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +yv: Xs(), +c1: Mm.Buffers, +zv: Xs(), +w: Mm.Buffers) -> Data:
  Gc.And(Ran(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, yv, c1, zv, w, False{}), Gc.And({N.All.tasks(a) == Q.Bef(t, xs, S.Task.new(id, o, fs, 1n+k), ys) : Re.Tasks()}, N.Lane.link(c1, N.Prog.two(g), 1n+k, 17, 5)))

def Some.taken(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells) -> Data:
  Hp.Ex(Nat, id => Hp.Ex(S.Offer, o => Hp.Ex(S.Frames(), fs => Hp.Ex(Xs(), yv => Hp.Ex(Mm.Buffers, c1 => Hp.Ex(Xs(), zv => Hp.Ex(Mm.Buffers, w => Hp.Ex(Re.Recs(), rs => Hp.Ex(Xs(), ls => Hp.Ex(Re.Spots(), gone => Hp.Ex(S.Cells, ds => Taken(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, id, o, fs, yv, c1, zv, w, rs, ls, gone, ds))))))))))))

def Some.dropped(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells) -> Data:
  Hp.Ex(S.Task, t => Hp.Ex(Re.Tasks(), xs => Hp.Ex(Re.Tasks(), ys => Hp.Ex(Nat, id => Hp.Ex(S.Offer, o => Hp.Ex(S.Frames(), fs => Hp.Ex(Xs(), yv => Hp.Ex(Mm.Buffers, c1 => Hp.Ex(Xs(), zv => Hp.Ex(Mm.Buffers, w => Dropped(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, t, xs, ys, id, o, fs, yv, c1, zv, w)))))))))))

# the state with the cells ds. a taken offer leaves the tasks
def Here(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +w: Mm.Buffers, +ds: S.Cells) -> Data:
  Gc.And(O.Kinds(g, q, s, c, e, wd, k, w0, a, j, w, ds), Wz.Moved(Some{cl}, Some{ds}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), cs))

# nothing of the dispatch moved. mv: the lane moved on. a1: the tasks
def Stays(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +w: Mm.Buffers, +mv: Bool, +a1: S.All) -> Data:
  Gc.And(Gc.And(Qh.Rest(O.T(g, q, s, c, e, wd), 1n+k, w0, w), N.Asks.fit(N.Stuck(g, s), N.Prog.two(g), a1, w)), Gc.And(M.Fits(d, N.Prog.two(g), wd, w), Gc.And(Bo.Sizes(us, w), La.Went.now(mv, O.T(g, q, s, c, e, wd), 1n+k, We.Seen(N.Prog.two(g), a, us), We.Left(most, j), us, We.Seen(N.Prog.two(g), a1, w), We.Left(most, j), w))))

def Gone(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +t: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +w: Mm.Buffers, +ds: S.Cells) -> Data:
  Gc.And(Gc.And(O.Kinds(g, q, s, c, e, wd, k, w0, S.All{Q.Aft(t, xs, ys), N.All.said(a), N.All.check(a)}, j, w, ds), Wz.Moved(Some{cl}, Some{ds}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), cs)), Stays(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, w, True{}, S.All{Q.Aft(t, xs, ys), N.All.said(a), N.All.check(a)}))

# The premises
# ------------

def Ends.law() -> Type:
  @+g: N.Prog -> @+q: Ss.Fix -> @+s: Fl.Step -> @+c: Bool -> @+e: U32 -> @+wd: Nat -> @+d: M.Disp -> @+k: Nat -> @+w0: Nat -> @+most: Nat -> @+a: S.All -> @+j: N.Far -> @+us: Mm.Buffers -> @+vs: Xs() -> @+bs: Mm.Buffers -> @+cs: Mm.Buffers -> @+b: Bool -> @+cl: S.Cells -> @+v: Mm.Buffers -> @+ws: Xs() -> @+xv: Xs() -> @+tn: U32 -> @+m0: U32 -> @+p0: U32 -> @+k0: U32 -> @+c0: U32 -> Pre(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, ws, xv, tn, m0, p0, k0, c0) -> Es.Goal(k, N.Prog.nums(g), N.Prog.marks(g), N.Prog.two(g), Ho.Prog.top(g), v, bs, S.Cells.mem(cl), Se.Cells.shown(cl), N.Cells.notes(cl), N.Cells.lanes(cl), e, vs, U32.is_eq(N.Other(Me.Bit(c)), 1), p0, c0, N.All.tasks(a)) -> Gc.Alt(Some.taken(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl), Some.dropped(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl))

def Board.law() -> Type:
  @+g: N.Prog -> @+q: Ss.Fix -> @+s: Fl.Step -> @+c: Bool -> @+e: U32 -> @+wd: Nat -> @+d: M.Disp -> @+k: Nat -> @+w0: Nat -> @+most: Nat -> @+a: S.All -> @+j: N.Far -> @+us: Mm.Buffers -> @+vs: Xs() -> @+bs: Mm.Buffers -> @+cs: Mm.Buffers -> @+b: Bool -> @+cl: S.Cells -> @+v: Mm.Buffers -> @+ws: Xs() -> @+xv: Xs() -> @+tn: U32 -> @+m0: U32 -> @+p0: U32 -> @+k0: U32 -> @+c0: U32 -> @+id: Nat -> @+o: S.Offer -> @+fs: S.Frames() -> @+yv: Xs() -> @+c1: Mm.Buffers -> @+zv: Xs() -> @+w: Mm.Buffers -> @+rs: Re.Recs() -> @+ls: Xs() -> @+gone: Re.Spots() -> @+ds: S.Cells -> Pre(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, ws, xv, tn, m0, p0, k0, c0) -> Taken(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, id, o, fs, yv, c1, zv, w, rs, ls, gone, ds) -> Here(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, w, ds)

def Rest.law() -> Type:
  @+g: N.Prog -> @+q: Ss.Fix -> @+s: Fl.Step -> @+c: Bool -> @+e: U32 -> @+wd: Nat -> @+d: M.Disp -> @+k: Nat -> @+w0: Nat -> @+most: Nat -> @+a: S.All -> @+j: N.Far -> @+us: Mm.Buffers -> @+vs: Xs() -> @+bs: Mm.Buffers -> @+cs: Mm.Buffers -> @+b: Bool -> @+cl: S.Cells -> @+v: Mm.Buffers -> @+ws: Xs() -> @+xv: Xs() -> @+tn: U32 -> @+m0: U32 -> @+p0: U32 -> @+k0: U32 -> @+c0: U32 -> @+id: Nat -> @+o: S.Offer -> @+fs: S.Frames() -> @+yv: Xs() -> @+c1: Mm.Buffers -> @+zv: Xs() -> @+w: Mm.Buffers -> @+rs: Re.Recs() -> @+ls: Xs() -> @+gone: Re.Spots() -> @+ds: S.Cells -> Pre(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, ws, xv, tn, m0, p0, k0, c0) -> Taken(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, id, o, fs, yv, c1, zv, w, rs, ls, gone, ds) -> Stays(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, w, False{}, a)

def Gone.law() -> Type:
  @+g: N.Prog -> @+q: Ss.Fix -> @+s: Fl.Step -> @+c: Bool -> @+e: U32 -> @+wd: Nat -> @+d: M.Disp -> @+k: Nat -> @+w0: Nat -> @+most: Nat -> @+a: S.All -> @+j: N.Far -> @+us: Mm.Buffers -> @+vs: Xs() -> @+bs: Mm.Buffers -> @+cs: Mm.Buffers -> @+b: Bool -> @+cl: S.Cells -> @+v: Mm.Buffers -> @+ws: Xs() -> @+xv: Xs() -> @+tn: U32 -> @+m0: U32 -> @+p0: U32 -> @+k0: U32 -> @+c0: U32 -> @+t: S.Task -> @+xs: Re.Tasks() -> @+ys: Re.Tasks() -> @+id: Nat -> @+o: S.Offer -> @+fs: S.Frames() -> @+yv: Xs() -> @+c1: Mm.Buffers -> @+zv: Xs() -> @+w: Mm.Buffers -> Pre(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, ws, xv, tn, m0, p0, k0, c0) -> Dropped(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, t, xs, ys, id, o, fs, yv, c1, zv, w) -> Hp.Ex(S.Cells, ds => Gone(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, t, xs, ys, w, ds))
