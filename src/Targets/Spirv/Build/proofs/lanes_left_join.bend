import Base
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/writes.bend as W
import ./lanes_kept_same.bend as Ks
import ./lanes_left_board.bend as Lb
import ./lanes_left_facts.bend as Fa
import ./lanes_left_found.bend as Lx
import ./lanes_left_given.bend as Gv
import ./lanes_left_offers.bend as Lf
import ./lanes_left_outcome.bend as Lo
import ./lanes_left_reads.bend as Ld
import ./lanes_left_records.bend as Re
import ./lanes_left_shared.bend as Sh
import ./lanes_left_state.bend as Lt
import ./lanes_left_way.bend as Lw
import ./lanes_left_which.bend as Lh
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_reads.bend as Lr
import ./lanes_state.bend as S

# What a lane that leaves reads, from the state after some lanes
# ==============================================================
#
# From Shared of ./lanes_left_shared.bend to an outcome: the lane 1 + k has a task that it is about to leave, or its offer was given up. cs: the memory of the state; bs: the one that the lane reads.

def Xs() -> Data:
  List<&2, U32>

# Its offer was given up
# ----------------------

def gone.of(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +w: Nat, +k: Nat, +w0: Nat, +a: S.All, +us: List<&2, S.Task>, +cl: S.Cells, +cs: Mm.Buffers, +p: U32, +m: U32, +dd: U32, +tn: U32, +vs: Xs(), +bs: Mm.Buffers, +ks: Ks.Same(cs, bs), +dc: Fa.Decided(k, N.Prog.two(g), tn, Bool.not(c), vs, bs), +wh: M.Whole(cs, 1), +ot: N.Others.now.far(i, N.Turn{g, q, s, Me.Bit(c), e, w}, 1n+k, a, us, cl, cs, p, m, dd), +fi: Sh.Firsts(N.Prog.two(g), Bool.not(c), cs), +bo: Sh.Boards(k, N.Prog.two(g), Bool.not(c), e, vs, bs), +v: Mm.Buffers, +vw: S.View.of(cs, 1n+k, N.Prog.two(g), v), h: Hp.Ex(Nat, j => Hp.Ex(Nat, id => Gc.And(Lx.Left(cs, v, N.Prog.two(g), N.Cells.notes(cl), j, id), Lt.Nothing(cs, id))))) -> Ld.Some.reads(k, vs, bs):
  match ot fi bo h:
    case Tuple{Tuple{Tuple{+fine, Tuple{+re, _}}, _}, _} Tuple{+p1, Tuple{+f1, Tuple{+w1, +fs}}} Tuple{+bw, Tuple{+xs, +bd}} Tuple{+j, Tuple{+id, Tuple{+le, Tuple{+h2, +h3}}}}:
      Lo.gone(k, N.Prog.two(g), tn, Bool.not(c), p1, f1, w1, j, id, bw, e, xs, vs, bs, cs, v, N.Prog.layout(g), cl, Ks.flip(cs, bs, ks), dc, fs, bd, (vw, (le, (re, (wh, fine)))), h2, h3)

def gone(+i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +w: Nat, +k: Nat, +w0: Nat, +a: S.All, +us: List<&2, S.Task>, +cl: S.Cells, +cs: Mm.Buffers, +p: U32, +m: U32, +dd: U32, +tn: U32, +vs: Xs(), +bs: Mm.Buffers, +ks: Ks.Same(cs, bs), +dc: Fa.Decided(k, N.Prog.two(g), tn, Bool.not(c), vs, bs), +wh: M.Whole(cs, 1), +ot: N.Others.now.far(i, N.Turn{g, q, s, Me.Bit(c), e, w}, 1n+k, a, us, cl, cs, p, m, dd), +fi: Sh.Firsts(N.Prog.two(g), Bool.not(c), cs), +bo: Sh.Boards(k, N.Prog.two(g), Bool.not(c), e, vs, bs), h: Lh.Gone(g, e, N.All.tasks(a), S.Said.ids(N.All.said(a)), cl, cs, 1n+k)) -> Ld.Some.reads(k, vs, bs):
  match h:
    case Tuple{+v, Tuple{+vw, Tuple{_, +z}}}:
      gone.of(i, g, q, s, c, e, w, k, w0, a, us, cl, cs, p, m, dd, tn, vs, bs, ks, dc, wh, ot, fi, bo, v, vw, Lt.gone(N.Prog.two(g), v, cs, N.Cells.notes(cl), S.Tasks.owns(N.All.tasks(a)), S.Tasks.wants(N.All.tasks(a)), S.Said.ids(N.All.said(a)), z))

# It is about to leave
# --------------------

def Task(+own: Maybe<&2, S.Own>, +k: Nat, +id: Nat, +o: S.Offer, +r: Nc.Beside, +fs: S.Frames(), +es: List<&2, S.Entry>) -> S.Task:
  S.Task{own, S.Hand.leaves{1n+k}, S.Point.waits{id, o, r, fs}, es}

def note(+cs: Mm.Buffers, +v: Mm.Buffers, +two: Nat, +notes: List<&2, Gc.Spot>, +j: Nat, +id: Nat, h: Lx.Left(cs, v, two, notes, j, id)) -> Gc.Spots.has(notes, id, S.Record.words()):
  (_, (_, (_, (a, _)))) = h
  a

def mine(owed: Re.Owed.law(), +i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +w: Nat, +k: Nat, +w0: Nat, +a: S.All, +us: List<&2, S.Task>, +cl: S.Cells, +cs: Mm.Buffers, +p: U32, +m: U32, +dd: U32, +tn: U32, +vs: Xs(), +bs: Mm.Buffers, +ks: Ks.Same(cs, bs), +dc: Fa.Decided(k, N.Prog.two(g), tn, Bool.not(c), vs, bs), +wh: M.Whole(cs, 1), +ot: N.Others.now.far(i, N.Turn{g, q, s, Me.Bit(c), e, w}, 1n+k, a, us, cl, cs, p, m, dd), +fi: Sh.Firsts(N.Prog.two(g), Bool.not(c), cs), +bo: Sh.Boards(k, N.Prog.two(g), Bool.not(c), e, vs, bs), +own: Maybe<&2, S.Own>, +id: Nat, +o: S.Offer, +r: Nc.Beside, +fr: S.Frames(), +es: List<&2, S.Entry>, +it: N.Task.in(N.All.tasks(a), Task(own, k, id, o, r, fr, es)), +v: Mm.Buffers, +vw: S.View.of(cs, 1n+k, N.Prog.two(g), v), +le: Lx.Left(cs, v, N.Prog.two(g), N.Cells.notes(cl), 1n+List.length(&2, S.Entry, es), id), h: Lt.Mine(g, own, 1n+k, id, cl, v)) -> Ld.Some.reads(k, vs, bs):
  match ot fi bo h:
    case Tuple{Tuple{Tuple{+fine, Tuple{+re, _}}, _}, _} Tuple{+p1, Tuple{+f1, Tuple{+w1, +fs}}} Tuple{+bw, Tuple{+xs, +bd}} Tuple{+y, Tuple{+o1, Tuple{+g1, Tuple{+sp, Tuple{+eo, Tuple{+lk, Tuple{+ne, Tuple{+so, +rg}}}}}}}}:
      +ow = {Re.owns(N.All.tasks(a), y, o1, g1, S.Hand.leaves{1n+k}, S.Point.waits{id, o, r, fr}, es, (%eo : N.Task.in(N.All.tasks(a), Task(_, k, id, o, r, fr, es)); it)) : Re.Has(S.Tasks.owns(N.All.tasks(a)), y)}
      Lo.works(k, N.Prog.two(g), tn, Bool.not(c), p1, f1, w1, 1n+List.length(&2, S.Entry, es), id, bw, e, xs, vs, bs, cs, v, N.Prog.layout(g), cl, y, N.Prog.nums(g), sp, Ks.flip(cs, bs, ks), dc, fs, bd, (vw, (le, (re, (wh, fine)))), (lk, (Re.noted(i, g, q, s, Me.Bit(c), e, w, 1n+k, a, us, cl, cs, p, m, dd, y, ow, ot), (ne, (so, rg)))),
        Re.heard(owed, i, g, q, s, c, e, w, 1n+k, a, us, cl, cs, p, m, dd, id, wh, note(cs, v, N.Prog.two(g), N.Cells.notes(cl), 1n+List.length(&2, S.Entry, es), id, le), Re.wants(N.All.tasks(a), own, S.Hand.leaves{1n+k}, id, o, r, fr, es, it), ot))

def leaves.of(owed: Re.Owed.law(), +i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +w: Nat, +k: Nat, +w0: Nat, +a: S.All, +us: List<&2, S.Task>, +cl: S.Cells, +cs: Mm.Buffers, +p: U32, +m: U32, +dd: U32, +tn: U32, +vs: Xs(), +bs: Mm.Buffers, +ks: Ks.Same(cs, bs), +dc: Fa.Decided(k, N.Prog.two(g), tn, Bool.not(c), vs, bs), +wh: M.Whole(cs, 1), +ot: N.Others.now.far(i, N.Turn{g, q, s, Me.Bit(c), e, w}, 1n+k, a, us, cl, cs, p, m, dd), +fi: Sh.Firsts(N.Prog.two(g), Bool.not(c), cs), +bo: Sh.Boards(k, N.Prog.two(g), Bool.not(c), e, vs, bs), +own: Maybe<&2, S.Own>, +id: Nat, +o: S.Offer, +r: Nc.Beside, +fr: S.Frames(), +es: List<&2, S.Entry>, +it: N.Task.in(N.All.tasks(a), Task(own, k, id, o, r, fr, es)), h: Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(cs, 1n+k, N.Prog.two(g), v), Gc.And(Lx.Left(cs, v, N.Prog.two(g), N.Cells.notes(cl), 1n+List.length(&2, S.Entry, es), id), Lt.Mine(g, own, 1n+k, id, cl, v))))) -> Ld.Some.reads(k, vs, bs):
  match h:
    case Tuple{+v, Tuple{+vw, Tuple{+le, +mi}}}:
      mine(owed, i, g, q, s, c, e, w, k, w0, a, us, cl, cs, p, m, dd, tn, vs, bs, ks, dc, wh, ot, fi, bo, own, id, o, r, fr, es, it, v, vw, le, mi)

def leaves(regs: Lt.Regs.law(), owed: Re.Owed.law(), +i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +w: Nat, +k: Nat, +w0: Nat, +a: S.All, +us: List<&2, S.Task>, +cl: S.Cells, +cs: Mm.Buffers, +p: U32, +m: U32, +dd: U32, +tn: U32, +vs: Xs(), +bs: Mm.Buffers, +ks: Ks.Same(cs, bs), +dc: Fa.Decided(k, N.Prog.two(g), tn, Bool.not(c), vs, bs), +wh: M.Whole(cs, 1), +ot: N.Others.now.far(i, N.Turn{g, q, s, Me.Bit(c), e, w}, 1n+k, a, us, cl, cs, p, m, dd), +fi: Sh.Firsts(N.Prog.two(g), Bool.not(c), cs), +bo: Sh.Boards(k, N.Prog.two(g), Bool.not(c), e, vs, bs), +pt: Lh.Part(us, N.All.tasks(a)), h: Lh.Leaving.in(us, g, e, S.Said.ids(N.All.said(a)), cl, cs, 1n+k)) -> Ld.Some.reads(k, vs, bs):
  match h:
    case Tuple{+z, Tuple{+iz, Tuple{+b, Tuple{+own, Tuple{+id, Tuple{+o, Tuple{+r, Tuple{+fr, Tuple{+es, Tuple{+ez, +lv}}}}}}}}}}:
      leaves.of(owed, i, g, q, s, c, e, w, k, w0, a, us, cl, cs, p, m, dd, tn, vs, bs, ks, dc, wh, ot, fi, bo, own, id, o, r, fr, es, Re.part.in(us, N.All.tasks(a), Task(own, k, id, o, r, fr, es), pt, (%ez : N.Task.in(us, _); iz)), Lt.there(regs, g, b, e, S.Said.ids(N.All.said(a)), cl, cs, own, 1n+k, id, o, r, fr, es, lv))

# LEMMA
# -----

def way(regs: Lt.Regs.law(), owed: Re.Owed.law(), +i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +w: Nat, +k: Nat, +w0: Nat, +a: S.All, +us: List<&2, S.Task>, +cl: S.Cells, +cs: Mm.Buffers, +p: U32, +m: U32, +dd: U32, +tn: U32, +vs: Xs(), +bs: Mm.Buffers, +ks: Ks.Same(cs, bs), +dc: Fa.Decided(k, N.Prog.two(g), tn, Bool.not(c), vs, bs), +wh: M.Whole(cs, 1), +ot: N.Others.now.far(i, N.Turn{g, q, s, Me.Bit(c), e, w}, 1n+k, a, us, cl, cs, p, m, dd), +fi: Sh.Firsts(N.Prog.two(g), Bool.not(c), cs), +bo: Sh.Boards(k, N.Prog.two(g), Bool.not(c), e, vs, bs), +pt: Lh.Part(us, N.All.tasks(a)), h: Lh.Either.way(g, Me.Bit(c), e, w, us, N.All.tasks(a), S.Said.ids(N.All.said(a)), cl, cs, 1n+k)) -> Ld.Some.reads(k, vs, bs):
  match h:
    case Inl{+x}:
      leaves(regs, owed, i, g, q, s, c, e, w, k, w0, a, us, cl, cs, p, m, dd, tn, vs, bs, ks, dc, wh, ot, fi, bo, pt, x)
    case Inr{+x}:
      gone(i, g, q, s, c, e, w, k, w0, a, us, cl, cs, p, m, dd, tn, vs, bs, ks, dc, wh, ot, fi, bo, x)

def whole.of(+bs: Mm.Buffers, +cs: Mm.Buffers, +e: {W.Size(cs, 1) == W.Size(bs, 1) : Maybe<&2, U32>}, h: M.Whole(bs, 1)) -> M.Whole(cs, 1):
  match h:
    case Tuple{+n, Tuple{+a, +b}}:
      (n, (Equal.trans(Maybe<&2, U32>, W.Size(cs, 1), W.Size(bs, 1), Some{n}, e, a), b))

def whole(+two: Nat, +w: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +ks: Ks.Same(cs, bs), h: Gv.Given(two, w, bs)) -> M.Whole(cs, 1):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+x, _}}}}}:
      whole.of(bs, cs, Ks.size(bs, cs, 1, Ks.flip(cs, bs, ks)), x)

def firsts(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +w: Nat, +k: Nat, +w0: Nat, +ts: List<&2, S.Task>, +cs: Mm.Buffers, h: N.Read.now(N.Turn{g, q, s, Me.Bit(c), e, w}, 1n+k, w0, ts, cs)) -> Hp.Ex(U32, m => Hp.Ex(U32, p => Hp.Ex(U32, k => Hp.Ex(U32, d => N.Firsts(cs, N.Prog.two(g), N.Other(Me.Bit(c)), e, w0, m, p, k, d))))):
  (_, (a, _)) = h
  a

# all but the way: the lane in cs, the boards and the first lane
def seen(regs: Lt.Regs.law(), owed: Re.Owed.law(), +i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +w: Nat, +k: Nat, +w0: Nat, +a: S.All, +us: List<&2, S.Task>, +cl: S.Cells, +cs: Mm.Buffers, +p: U32, +m: U32, +dd: U32, +tn: U32, +vs: Xs(), +bs: Mm.Buffers, +hw: Gc.Le(2n+k, w), +l64: Gc.Le(2n+k, 64n), +n64: Gc.Le(w0, 64n), +sm: Sw.Small(N.Prog.two(g)), +ks: Ks.Same(cs, bs), +gv: Gv.Given(N.Prog.two(g), w, bs), +dc: Fa.Decided(k, N.Prog.two(g), tn, Bool.not(c), vs, bs), +sy: Lw.Says(Gr.U(1n+k), Me.St{vs, bs}), +ep: N.Lane.link(bs, N.Prog.two(g), 1n+k, G.At.epoch(), e), +rd: Lb.Read(k, N.Prog.two(g), Bool.not(c), e, vs, bs, w0),
    +pt: Lh.Part(us, N.All.tasks(a)), +ot: N.Others.now.far(i, N.Turn{g, q, s, Me.Bit(c), e, w}, 1n+k, a, us, cl, cs, p, m, dd), +rn: N.Read.now(N.Turn{g, q, s, Me.Bit(c), e, w}, 1n+k, w0, N.All.tasks(a), cs), +sc: Lh.Says(cs, N.Prog.two(g), 1n+k), +ec: N.Lane.link(cs, N.Prog.two(g), 1n+k, G.At.epoch(), e),
    +ta: N.Tasks.now.far(i, us, N.Turn{g, q, s, Me.Bit(c), e, w}, 1n+k, S.Said.ids(N.All.said(a)), cl, cs), +ln: N.Lanes.now(63n, N.Turn{g, q, s, Me.Bit(c), e, w}, g, e, 1n+k, N.All.tasks(a), S.Said.ids(N.All.said(a)), cl, cs, p, m, dd)) -> Ld.Some.reads(k, vs, bs):
  +no = Sh.none.part(us, N.All.tasks(a), k, pt, Lf.none(i, us, 1n+k, g, q, s, Me.Bit(c), e, w, 1n+k, S.Said.ids(N.All.said(a)), cl, cs, sm, sc, ta))
  +bo = Sh.boards(g, q, s, c, e, w, k, w0, tn, vs, bs, cs, N.All.tasks(a), hw, l64, n64, sm, ks, sy, rd, no, ep, dc, rn)
  +fi = Sh.firsts(g, c, e, w, w0, bs, cs, ks, gv, firsts(g, q, s, c, e, w, k, w0, N.All.tasks(a), cs, rn))
  way(regs, owed, i, g, q, s, c, e, w, k, w0, a, us, cl, cs, p, m, dd, tn, vs, bs, ks, dc, whole(N.Prog.two(g), w, bs, cs, ks, gv), ot, fi, bo, pt, Lh.which(i, k, g, q, s, c, e, w, 1n+k, us, N.All.tasks(a), S.Said.ids(N.All.said(a)), cl, cs, p, m, dd, l64, sm, sc, ec, pt, ta, ln))

# LEMMA
def reads(regs: Lt.Regs.law(), owed: Re.Owed.law(), +i: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +w: Nat, +k: Nat, +w0: Nat, +a: S.All, +us: List<&2, S.Task>, +cl: S.Cells, +cs: Mm.Buffers, +p: U32, +m: U32, +dd: U32, +tn: U32, +vs: Xs(), +bs: Mm.Buffers, +hw: Gc.Le(2n+k, w), +l64: Gc.Le(2n+k, 64n), +n64: Gc.Le(w0, 64n), +sm: Sw.Small(N.Prog.two(g)), +ks: Ks.Same(cs, bs), +gv: Gv.Given(N.Prog.two(g), w, bs), +dc: Fa.Decided(k, N.Prog.two(g), tn, Bool.not(c), vs, bs), +sy: Lw.Says(Gr.U(1n+k), Me.St{vs, bs}), +sa: Lh.Says(bs, N.Prog.two(g), 1n+k), +ep: N.Lane.link(bs, N.Prog.two(g), 1n+k, G.At.epoch(), e), +rd: Lb.Read(k, N.Prog.two(g), Bool.not(c), e, vs, bs, w0), h: Sh.Shared(i, g, q, s, c, e, w, w0, k, a, us, cl, cs, p, m, dd)) -> Ld.Some.reads(k, vs, bs):
  match h:
    case Tuple{+pt, Tuple{Tuple{+x1, Tuple{+ta, Tuple{+x3, Tuple{+x4, Tuple{+x5, +ln}}}}}, +rn}}:
      +vx = Sh.view(k, g, q, s, c, e, w, N.All.tasks(a), S.Said.ids(N.All.said(a)), cl, cs, p, m, dd, Lr.lane.at(63n, k, N.Turn{g, q, s, Me.Bit(c), e, w}, g, e, 1n+k, N.All.tasks(a), S.Said.ids(N.All.said(a)), cl, cs, p, m, dd, ln, l64))
      seen(regs, owed, i, g, q, s, c, e, w, k, w0, a, us, cl, cs, p, m, dd, tn, vs, bs, hw, l64, n64, sm, ks, gv, dc, sy, ep, rd, pt, (x1, (ta, (x3, (x4, (x5, ln))))), rn, Sh.link(N.Prog.two(g), 1n+k, bs, cs, 17n, 17, 4, sm, ks, {==}, {==}, vx, sa), Sh.link(N.Prog.two(g), 1n+k, bs, cs, 47n, G.At.epoch(), e, sm, ks, {==}, {==}, vx, ep), ta, ln)
