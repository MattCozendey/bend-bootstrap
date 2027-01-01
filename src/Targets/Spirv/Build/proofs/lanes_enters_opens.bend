# The way of a lane that takes an offer, from the laws that are left
# ==================================================================
#
# LEMMA after: After.law of ./lanes_enter_decides.bend, whole, from the premises of ./lanes_enters_case.bend: Ends.law, Board.law, Rest.law and Gone.law. The state is opened as in ./lanes_ended_opens.bend.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/max.bend as Mx
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Link/proofs/rel.bend as Lr
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/takes_text.bend as X
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_after_at.bend as Aa
import ./lanes_bridge.bend as Br
import ./lanes_ended_after.bend as Af
import ./lanes_enter_decides.bend as De
import ./lanes_enter_fn.bend as Fnp
import ./lanes_enter_join.bend as Ej
import ./lanes_enter_links.bend as Lk
import ./lanes_enter_runs.bend as Rn
import ./lanes_enter_seen.bend as Sn
import ./lanes_enter_vars.bend as Ev
import ./lanes_enter_way.bend as Wy
import ./lanes_enters_case.bend as Ec
import ./lanes_enters_seen.bend as Es
import ./lanes_home.bend as Ho
import ./lanes_kept_back.bend as Kb
import ./lanes_lane.bend as La
import ./lanes_lane_vars.bend as Lv
import ./lanes_left_given.bend as Gv
import ./lanes_left_law.bend as Ll
import ./lanes_left_read_law.bend as Rl
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_quits_state.bend as Q
import ./lanes_rest.bend as Re
import ./lanes_sees.bend as Se
import ./lanes_state.bend as S
import ./lanes_stay_ways.bend as Wz
import ./lanes_waits_now.bend as Wn2
import ./lanes_waits_open.bend as O
import ./lanes_went.bend as We
import ./lanes_words.bend as Lw

def Xs() -> Data:
  List<&2, U32>

def Ms() -> Data:
  Maybe<&2, Me.St>

# A taken offer
# -------------

def near(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +v: Mm.Buffers, +ws: Xs(), +xv: Xs(), +tn: U32, +m0: U32, +p0: U32, +k0: U32, +c0: U32, pr: Ec.Pre(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, ws, xv, tn, m0, p0, k0, c0)) -> We.Near(most, j):
  (_, ((_, ((_, n), _)), _)) = pr
  n

def loaded(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +v: Mm.Buffers, +ws: Xs(), +xv: Xs(), +tn: U32, +m0: U32, +p0: U32, +k0: U32, +c0: U32, pr: Ec.Pre(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, ws, xv, tn, m0, p0, k0, c0)) -> N.Loaded(O.T(g, q, s, c, e, wd), cs):
  (_, ((_, (_, (_, (l, _)))), _)) = pr
  l

def words(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +v: Mm.Buffers, +ws: Xs(), +xv: Xs(), +tn: U32, +m0: U32, +p0: U32, +k0: U32, +c0: U32, pr: Ec.Pre(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, ws, xv, tn, m0, p0, k0, c0)) -> Ec.Words(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, ws, xv, tn, m0, p0, k0, c0):
  ((_, x), _) = pr
  x

def mode(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +v: Mm.Buffers, +ws: Xs(), +xv: Xs(), +tn: U32, +m0: U32, +p0: U32, +k0: U32, +c0: U32, pr: Ec.Pre(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, ws, xv, tn, m0, p0, k0, c0)) -> Ec.Mode(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, m0, p0, k0, c0):
  (_, (_, x)) = pr
  x

def once.at(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, b: Bool, +cl: S.Cells, +v: Mm.Buffers, +ws: Xs(), +xv: Xs(), +tn: U32, +m0: U32, +p0: U32, +k0: U32, +c0: U32, h: Ec.Mode(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, m0, p0, k0, c0)) -> S.All.once(a):
  match b h:
    case True{} +h:
      Af.once.on(g, q, s, c, e, wd, d, k, w0, most, a, j, us, cs, cl, m0, p0, k0, c0, h)
    case False{} Tuple{Tuple{Tuple{_, Tuple{_, +on}}, _}, _}:
      on

def once(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +v: Mm.Buffers, +ws: Xs(), +xv: Xs(), +tn: U32, +m0: U32, +p0: U32, +k0: U32, +c0: U32, +pr: Ec.Pre(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, ws, xv, tn, m0, p0, k0, c0)) -> S.All.once(a):
  once.at(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, ws, xv, tn, m0, p0, k0, c0, mode(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, ws, xv, tn, m0, p0, k0, c0, pr))

def all(ts: Re.Tasks(), +l: Nat) -> Wz.Handed(ts, l, ts):
  match ts:
    case Nil{}:
      Unit{}
    case Con{+t, +rest}:
      Aa.put(l, t, t, rest, rest, Inl{{==}}, all(rest, l))

def bit(r: Bool, q: Bool, +zs: Xs(), +a: Bt.Vars.has(zs, Ma.Run(), Me.Bit(r)), h: Bt.Vars.has(zs, Ma.Run(), Me.Bit(q))) -> {r == q : Bool}:
  match r q a h:
    case True{} True{} _ _:
      {==}
    case False{} False{} _ _:
      {==}
    case True{} False{} +a h:
      K.ft({True{} == False{} : Bool}, Equal.cong(U32, Bool, x => U32.is_eq(x, 1), 1, 0, K.some.inj(U32, 1, 0, Equal.trans(Maybe<&2, U32>, Some{1}, Me.At(U32, zs, Ma.Run(), 0), Some{0}, Equal.sym(Maybe<&2, U32>, Me.At(U32, zs, Ma.Run(), 0), Some{1}, a), h))))
    case False{} True{} +a h:
      K.ff({False{} == True{} : Bool}, Equal.cong(U32, Bool, x => U32.is_eq(x, 1), 0, 1, K.some.inj(U32, 0, 1, Equal.trans(Maybe<&2, U32>, Some{0}, Me.At(U32, zs, Ma.Run(), 0), Some{1}, Equal.sym(Maybe<&2, U32>, Me.At(U32, zs, Ma.Run(), 0), Some{0}, a), h))))

def same(a: S.All, +cs: S.Cells, +l: Nat) -> Wz.Tasked(Some{cs}, l, N.All.tasks(a), N.All.tasks(a)):
  match a:
    case S.All{+ts, +ss, +ck}:
      all(ts, l)

# the end of the pass is the one that the run gives
def ends.at(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +yv: Xs(), +c1: Mm.Buffers, +zv: Xs(), +w: Mm.Buffers, +r: Bool, +wc: Wz.Cells(), +yy: Me.St, +run: {La.Run(Pa.Pass(), Gr.U(1n+k), Me.St{vs, bs}) == Some{yy} : Ms()}, +q1: Bool, +va: La.Var(yy, Ma.Run(), Me.Bit(q1)), h: Ec.Ran(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, yv, c1, zv, w, r), af: Aa.After(Bool.not(r), O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), wc, cs, w)) -> Ll.Goes.now(q1, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), yy, wc, cs):
  match h:
    case Tuple{Tuple{+go, +r1}, Tuple{+sv, Tuple{+bg, +kn}}}:
      +ey = {Wn2.one.of(La.Run(Pa.Pass(), Gr.U(1n+k), Me.St{vs, bs}), Me.St{yv, c1}, yy, go, run) : {Me.St{yv, c1} == yy : Me.St}}
      %ey : Ll.Goes.now(q1, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), _, wc, cs)
      %bit(r, q1, yv, r1, (%Equal.sym(Me.St, Me.St{yv, c1}, yy, ey) : La.Var(_, Ma.Run(), Me.Bit(q1)); va)) : Ll.Goes.now(_, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{yv, c1}, wc, cs)
      (bg, (kn, (Me.St{zv, w}, (sv, af))))

def taken.join(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +w: Mm.Buffers, +ds: S.Cells, +nr: We.Near(most, j), m: N.Means(O.T(g, q, s, c, e, wd), a), he: Ec.Here(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, w, ds), st: Ec.Stays(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, w, False{}, a)) -> Aa.After(False{}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Some{cl}, cs, w):
  match he st:
    case Tuple{+ki, +mo} Tuple{Tuple{Tuple{Tuple{+qn, _}, +lk}, +ak}, Tuple{+fi, Tuple{+sz, +we}}}:
      (a, (j, (m, ((((O.kinds(g, q, s, c, e, wd, k, w0, a, j, w, ds, ki), (qn, ak)), lk), (fi, (sz, ((nr, Unit{}), we)))), (Some{ds}, ((ki, mo), same(a, cl, 1n+k)))))))

def ran(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +id: Nat, +o: S.Offer, +fs: S.Frames(), +yv: Xs(), +c1: Mm.Buffers, +zv: Xs(), +w: Mm.Buffers, +rs: Re.Recs(), +ls: Xs(), +gone: Re.Spots(), +ds: S.Cells, h: Ec.Taken(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, id, o, fs, yv, c1, zv, w, rs, ls, gone, ds)) -> Ec.Ran(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, yv, c1, zv, w, True{}):
  (x, _) = h
  x

def taken(board: Ec.Board.law(), rest: Ec.Rest.law(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +v: Mm.Buffers, +ws: Xs(), +xv: Xs(), +tn: U32, +m0: U32, +p0: U32, +k0: U32, +c0: U32, +id: Nat, +o: S.Offer, +fs: S.Frames(), +yv: Xs(), +c1: Mm.Buffers, +zv: Xs(), +w: Mm.Buffers, +rs: Re.Recs(), +ls: Xs(), +gone: Re.Spots(), +ds: S.Cells, +pr: Ec.Pre(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, ws, xv, tn, m0, p0, k0, c0), +yy: Me.St, +run: {La.Run(Pa.Pass(), Gr.U(1n+k), Me.St{vs, bs}) == Some{yy} : Ms()}, +q1: Bool, +va: La.Var(yy, Ma.Run(), Me.Bit(q1)), m: N.Means(O.T(g, q, s, c, e, wd), a), +h: Ec.Taken(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, id, o, fs, yv, c1, zv, w, rs, ls, gone, ds)) -> Ll.Goes.now(q1, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), yy, Some{cl}, cs):
  ends.at(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, yv, c1, zv, w, True{}, Some{cl}, yy, run, q1, va, ran(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, id, o, fs, yv, c1, zv, w, rs, ls, gone, ds, h), taken.join(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, w, ds, near(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, ws, xv, tn, m0, p0, k0, c0, pr), m, board(g)(q)(s)(c)(e)(wd)(d)(k)(w0)(most)(a)(j)(us)(vs)(bs)(cs)(b)(cl)(v)(ws)(xv)(tn)(m0)(p0)(k0)(c0)(id)(o)(fs)(yv)(c1)(zv)(w)(rs)(ls)(gone)(ds)(pr)(h), rest(g)(q)(s)(c)(e)(wd)(d)(k)(w0)(most)(a)(j)(us)(vs)(bs)(cs)(b)(cl)(v)(ws)(xv)(tn)(m0)(p0)(k0)(c0)(id)(o)(fs)(yv)(c1)(zv)(w)(rs)(ls)(gone)(ds)(pr)(h)))

# A dropped offer
# ---------------

def gone.join(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +t: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +w: Mm.Buffers, +ds: S.Cells, +nr: We.Near(most, j), +on: S.All.once(a), +et: {N.All.tasks(a) == Q.Bef(t, xs, S.Task.new(id, o, fs, 1n+k), ys) : Re.Tasks()}, m: N.Means(O.T(g, q, s, c, e, wd), a), h: Ec.Gone(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, t, xs, ys, w, ds)) -> Aa.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Some{cl}, cs, w):
  match h:
    case Tuple{Tuple{+ki, +mo}, Tuple{Tuple{Tuple{Tuple{+qn, _}, +lk}, +ak}, Tuple{+fi, Tuple{+sz, +we}}}}:
      Af.join(g, q, s, c, e, wd, d, k, w0, most, a, j, us, t, xs, ys, id, o, fs, S.Point.call{S.Offer.enter(o, fs)}, Nil{}, N.All.said(a), N.All.check(a), 0n, cl, cs, w, ds, Af.give(a, k, 0n, t, xs, ys, id, o, fs, S.Offer.enter(o, fs), Nil{}, on, et), ki, mo, m, ((O.kinds(g, q, s, c, e, wd, k, w0, S.All{Q.Aft(t, xs, ys), N.All.said(a), N.All.check(a)}, j, w, ds, ki), (qn, ak)), lk), fi, nr, (sz, we))

def dropped.at(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +v: Mm.Buffers, +ws: Xs(), +xv: Xs(), +tn: U32, +m0: U32, +p0: U32, +k0: U32, +c0: U32, +t: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +yv: Xs(), +c1: Mm.Buffers, +zv: Xs(), +w: Mm.Buffers, +pr: Ec.Pre(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, ws, xv, tn, m0, p0, k0, c0), +yy: Me.St, +run: {La.Run(Pa.Pass(), Gr.U(1n+k), Me.St{vs, bs}) == Some{yy} : Ms()}, +q1: Bool, +va: La.Var(yy, Ma.Run(), Me.Bit(q1)), m: N.Means(O.T(g, q, s, c, e, wd), a), h: Ec.Dropped(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, t, xs, ys, id, o, fs, yv, c1, zv, w), g1: Hp.Ex(S.Cells, ds => Ec.Gone(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, t, xs, ys, w, ds))) -> Ll.Goes.now(q1, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), yy, Some{cl}, cs):
  match h g1:
    case Tuple{+ra, Tuple{+et, _}} Tuple{+ds, +go}:
      ends.at(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, yv, c1, zv, w, False{}, Some{cl}, yy, run, q1, va, ra, gone.join(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, t, xs, ys, id, o, fs, w, ds, near(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, ws, xv, tn, m0, p0, k0, c0, pr), once(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, ws, xv, tn, m0, p0, k0, c0, pr), et, m, go))

def dropped(gone: Ec.Gone.law(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +v: Mm.Buffers, +ws: Xs(), +xv: Xs(), +tn: U32, +m0: U32, +p0: U32, +k0: U32, +c0: U32, +t: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +yv: Xs(), +c1: Mm.Buffers, +zv: Xs(), +w: Mm.Buffers, +pr: Ec.Pre(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, ws, xv, tn, m0, p0, k0, c0), +yy: Me.St, +run: {La.Run(Pa.Pass(), Gr.U(1n+k), Me.St{vs, bs}) == Some{yy} : Ms()}, +q1: Bool, +va: La.Var(yy, Ma.Run(), Me.Bit(q1)), m: N.Means(O.T(g, q, s, c, e, wd), a), +h: Ec.Dropped(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, t, xs, ys, id, o, fs, yv, c1, zv, w)) -> Ll.Goes.now(q1, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), yy, Some{cl}, cs):
  dropped.at(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, ws, xv, tn, m0, p0, k0, c0, t, xs, ys, id, o, fs, yv, c1, zv, w, pr, yy, run, q1, va, m, h, gone(g)(q)(s)(c)(e)(wd)(d)(k)(w0)(most)(a)(j)(us)(vs)(bs)(cs)(b)(cl)(v)(ws)(xv)(tn)(m0)(p0)(k0)(c0)(t)(xs)(ys)(id)(o)(fs)(yv)(c1)(zv)(w)(pr)(h))

# both
def split(board: Ec.Board.law(), rest: Ec.Rest.law(), gone: Ec.Gone.law(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +v: Mm.Buffers, +ws: Xs(), +xv: Xs(), +tn: U32, +m0: U32, +p0: U32, +k0: U32, +c0: U32, +pr: Ec.Pre(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, ws, xv, tn, m0, p0, k0, c0), +yy: Me.St, +run: {La.Run(Pa.Pass(), Gr.U(1n+k), Me.St{vs, bs}) == Some{yy} : Ms()}, +q1: Bool, +va: La.Var(yy, Ma.Run(), Me.Bit(q1)), m: N.Means(O.T(g, q, s, c, e, wd), a), h: Gc.Alt(Ec.Some.taken(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl), Ec.Some.dropped(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl))) -> Ll.Goes.now(q1, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), yy, Some{cl}, cs):
  match h:
    case Inl{Tuple{+id, Tuple{+o, Tuple{+fs, Tuple{+yv, Tuple{+c1, Tuple{+zv, Tuple{+w, Tuple{+rs, Tuple{+ls, Tuple{+gone, Tuple{+ds, +h1}}}}}}}}}}}}:
      taken(board, rest, g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, ws, xv, tn, m0, p0, k0, c0, id, o, fs, yv, c1, zv, w, rs, ls, gone, ds, pr, yy, run, q1, va, m, h1)
    case Inr{Tuple{+t, Tuple{+xs, Tuple{+ys, Tuple{+id, Tuple{+o, Tuple{+fs, Tuple{+yv, Tuple{+c1, Tuple{+zv, Tuple{+w, +h1}}}}}}}}}}}:
      dropped(gone, g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, ws, xv, tn, m0, p0, k0, c0, t, xs, ys, id, o, fs, yv, c1, zv, w, pr, yy, run, q1, va, m, h1)

# The state, opened
# -----------------

# the offer that the lane has found, and both runs
def seen(g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, b: Bool, cl: S.Cells, +v: Mm.Buffers, +ws: Xs(), +xv: Xs(), +tn: U32, +m0: U32, +p0: U32, +k0: U32, +c0: U32,
  rl: Rn.Real(O.T(g, q, s, c, e, wd), a), ld: N.Loaded(O.T(g, q, s, c, e, wd), cs), wo: Ec.Words(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, ws, xv, tn, m0, p0, k0, c0), mo: Ec.Mode(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, m0, p0, k0, c0)) -> Es.Goal(k, N.Prog.nums(g), N.Prog.marks(g), N.Prog.two(g), Ho.Prog.top(g), v, bs, S.Cells.mem(cl), Se.Cells.shown(cl), N.Cells.notes(cl), N.Cells.lanes(cl), e, vs, U32.is_eq(N.Other(Me.Bit(c)), 1), p0, c0, N.All.tasks(a)):
  match g b cl rl ld wo mo:
    case N.Prog{+pb, +n, +y, +top, +two, +ms} True{} S.Cells{+m, +shown, +notes, +ss} +rl Tuple{_, Tuple{+pl, _}} Tuple{Tuple{+sa, +vw}, +ba} Tuple{Tuple{+ot, _}, Tuple{Tuple{+rn, Tuple{+dn, Tuple{_, +rp}}}, _}}:
      Es.by(pb, n, y, top, two, ms, q, s, Me.Bit(c), e, wd, k, Gr.U(1n+k), vs, bs, v, ws, cs, sa, vw, w0, a, N.All.tasks(a), Some{j}, xv, tn, m, shown, notes, ss, p0, k0, c0, ba, ot, rn, dn, rp, +id => +o => +fs => +in => Fnp.place()(q)(pb)(n)(y)(top)(two)(ms)(cs)(pl)(o)(Rn.owned(N.All.tasks(a), id, o, fs, 1n+k, pb, rl, in)))
    case N.Prog{+pb, +n, +y, +top, +two, +ms} False{} S.Cells{+m, +shown, +notes, +ss} +rl Tuple{_, Tuple{+pl, _}} Tuple{Tuple{+sa, +vw}, +ba} Tuple{+ot, Tuple{Tuple{+rn, +dn}, Tuple{_, Tuple{Tuple{+rp, _}, _}}}}:
      Es.by(pb, n, y, top, two, ms, q, s, Me.Bit(c), e, wd, k, Gr.U(1n+k), vs, bs, v, ws, cs, sa, vw, w0, a, S.Tasks.rest(N.All.tasks(a)), None{}, xv, tn, m, shown, notes, ss, p0, k0, c0, ba, ot, rn, dn, rp, +id => +o => +fs => +in => Fnp.place()(q)(pb)(n)(y)(top)(two)(ms)(cs)(pl)(o)(Rn.owned(N.All.tasks(a), id, o, fs, 1n+k, pb, rl, in)))

def open(ends: Ec.Ends.law(), board: Ec.Board.law(), rest: Ec.Rest.law(), gone: Ec.Gone.law(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +v: Mm.Buffers, +ws: Xs(), +xv: Xs(), +tn: U32, +m0: U32, +p0: U32, +k0: U32, +c0: U32, +pr: Ec.Pre(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, ws, xv, tn, m0, p0, k0, c0), +yy: Me.St, +run: {La.Run(Pa.Pass(), Gr.U(1n+k), Me.St{vs, bs}) == Some{yy} : Ms()}, +q1: Bool, +va: La.Var(yy, Ma.Run(), Me.Bit(q1)), rl: Rn.Real(O.T(g, q, s, c, e, wd), a), m: N.Means(O.T(g, q, s, c, e, wd), a)) -> Ll.Goes.now(q1, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), yy, Some{cl}, cs):
  split(board, rest, gone, g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, ws, xv, tn, m0, p0, k0, c0, pr, yy, run, q1, va, m, ends(g)(q)(s)(c)(e)(wd)(d)(k)(w0)(most)(a)(j)(us)(vs)(bs)(cs)(b)(cl)(v)(ws)(xv)(tn)(m0)(p0)(k0)(c0)(pr)(seen(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, ws, xv, tn, m0, p0, k0, c0, rl, loaded(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, ws, xv, tn, m0, p0, k0, c0, pr), words(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, ws, xv, tn, m0, p0, k0, c0, pr), mode(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, ws, xv, tn, m0, p0, k0, c0, pr))))

def refuses(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +v: Mm.Buffers, +ws: Xs(), +xv: Xs(), +tn: U32, +m0: U32, +p0: U32, +k0: U32, +c0: U32, +h0: Gc.Le(w0, 64n), wo: Ec.Words(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, v, ws, xv, tn, m0, p0, k0, c0), h: N.Mid.stop.far(Some{j}, O.T(g, q, s, c, e, wd), 1n+k, w0, a, cs)) -> Empty:
  match wo h:
    case Tuple{Tuple{+sa, _}, Tuple{Tuple{+fx, _}, Tuple{Tuple{_, +eb}, Tuple{Tuple{+nx, _}, Tuple{Tuple{+sx, +g1}, _}}}}} Tuple{_, Tuple{Tuple{_, +qt}, _}}:
      Rn.quiet.not(Empty, k, N.Prog.two(g), Gr.U(1n+k), vs, bs, v, ws, cs, sa, Rn.small.lanes(k, N.Prog.two(g), N.Prog.nums(g), N.Prog.layout(g), Ho.Prog.top(g), N.Prog.marks(g), wd, tn, bs, fx), Rn.near(k, N.Prog.two(g), N.Prog.nums(g), N.Prog.layout(g), Ho.Prog.top(g), N.Prog.marks(g), wd, tn, bs, fx), U32.is_eq(N.Other(Me.Bit(c)), 1), e, w0, h0, xv, (%Equal.sym(Nat, Rn.Len(xv), Nat.min(wd, w0), nx) : Gc.Le(_, w0); Mx.min.r(wd, w0)), sx, g1, (%Equal.sym(U32, Me.Bit(U32.is_eq(N.Other(Me.Bit(c)), 1)), N.Other(Me.Bit(c)), eb) : N.Boards.quiet(w0, cs, N.Prog.two(g), _, e); qt))

# The words of the lane
# ---------------------

def Has(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +xv: Xs(), +tn: U32) -> Data:
  Ec.Words(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, True{}, S.Cells{Nil{}, Nil{}, Nil{}, Nil{}}, v, ws, xv, tn, 0, 0, 0, 0)

def Some.has(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ws: Xs()) -> Data:
  Hp.Ex(Mm.Buffers, v => Hp.Ex(Xs(), xv => Hp.Ex(U32, tn => Has(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, v, ws, xv, tn))))

def under(c: Bool) -> S.Yes(U32.is_lt(Me.Bit(c), 2)):
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def read(g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +sy: Wy.Says(Gr.U(1n+k), Me.St{vs, bs}), h: La.Boarded(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{vs, bs})) -> Rn.Read(N.Prog.two(g), Me.Bit(c), e, wd, w0, vs, bs):
  match g h:
    case N.Prog{+pb, +n, +y, +top, +two, +ms} h:
      Rn.read.of(pb, n, y, top, two, ms, q, s, Me.Bit(c), e, wd, k, d, w0, most, a, j, us, vs, bs, sy, h)

def basis(g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ws: Xs(), +lw: Gc.Le(2n+k, wd), +sy: Wy.Says(Gr.U(1n+k), Me.St{vs, bs}), +dk: {La.Does(La.Kept.code(), Gr.U(1n+k), Me.St{vs, bs}) == Some{Me.St{ws, cs}} : Ms()}, se: Gc.And(Gc.And(La.Var(Me.St{vs, bs}, G.Stage(), 9), Gc.And(La.Var(Me.St{vs, bs}, Ma.Run(), 1), La.Fresh(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{vs, bs}))), La.Known(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{vs, bs})), ld: N.Loaded(O.T(g, q, s, c, e, wd), cs),
  gv: Gv.Given(N.Prog.two(g), wd, bs), +gv0: Gv.Given(N.Prog.two(g), wd, bs), lk: N.Lane.link(bs, N.Prog.two(g), 1n+k, G.At.epoch(), e), rd: Rn.Read(N.Prog.two(g), Me.Bit(c), e, wd, w0, vs, bs), +ff: Kb.Fits(N.Prog.two(g))) -> Some.has(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, ws):
  match g se ld gv gv0 lk rd ff:
    case N.Prog{+pb, +n, +y, +top, +two, +ms} Tuple{Tuple{+hs, Tuple{+rn, Tuple{_, Tuple{_, +zs}}}}, Tuple{+hf, Tuple{+hw, Tuple{+bk, Tuple{_, +ln}}}}} Tuple{_, Tuple{+pl, Tuple{_, Tuple{_, Tuple{+ey, _}}}}} Tuple{+sm, Tuple{+hwd, Tuple{+c4, Tuple{Tuple{+tn, +c2}, Tuple{+wh, _}}}}} +gv1 Tuple{+v, Tuple{+vw, +ep}} Tuple{+xs, Tuple{+sx, Tuple{+nx, +br}}} +ff:
      +r = Me.Bit(c)
      +i = k
      +w = wd
      +b = U32.is_eq(N.Other(r), 1)
      +nn = Gr.U(1n+i)
      +fi = {((hs, rn), ((hf, hw), ((bk, ln), zs))) : Rn.First(pb, n, y, top, two, ms, q, s, r, e, w, i, d, w0, vs, bs)}
      +pr = {Rn.program(q, pb, n, y, top, two, ms, cs, pl) : Rn.Programs(n, top, two, ms)}
      +hl = {K.le.trans(2n+i, w, 64n, lw, hwd) : Gc.Le(2n+i, 64n)}
      +eb = {Ev.other(r, under(c)) : {Me.Bit(b) == N.Other(r) : U32}}
      +va = {Rn.first.vars(pb, n, y, top, two, ms, q, s, r, e, w, i, d, w0, vs, bs, eb, fi) : Sn.Vars(i, two, b, vs, bs)}
      +ro = {Sn.room.of(vs, Rn.vars.len(i, two, b, vs, bs, va)) : Le.Room(vs)}
      +wr = {Lv.placed(1n+i, vs, bs, two, tn, K.le.trans(1n+i, 64n, 448n, K.le.trans(1n+i, 2n+i, 64n, K.le.right(1n, 1n+i), hl), {==}), ro, c2, c4, Rn.vars.fixed(i, two, b, vs, bs, va)) : Rn.Where(i, two, tn, vs)}
      +sa = {Rn.saves(i, two, tn, vs, bs, v, ws, cs, sm, vw, ro, dk, wr) : Kb.Saves(1n+i, two, nn, vs, bs, v, ws, cs)}
      +s47 = {Sw.link.slot(bs, 1n+i, two, v, 47n, e, K.p2.fst(Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), Sc.Yes(Nu.fits(Nm.n30(), Sl.Slice.size(two))), sm), vw, ep) : Bt.Slot.is(bs, two, 1n+i, 47n, e)}
      +g1 = {Wy.goes(1n+i, vs, bs, xs, two, b, e, ro, Sn.few.of(w, w0, Rn.Len(xs), nx, hwd), K.le.lt(1n+i, 64n, hl), Rn.knows(i, two, tn, b, e, vs, bs, ro, s47, Rn.vars.bank(i, two, b, vs, bs, va), wr), br, Rn.me.of(i, two, tn, vs, wr), sy) : {X.Goes(xs, 1n+i, 0) == True{} : Bool}}
      +fx = {((ff, (hwd, lw)), ((c2, c4), (K.p2.fst({n == Lw.Marked(n, ms) : Lr.Nums}, Ej.Top(two, top), pr), (ey, K.p2.snd({n == Lw.Marked(n, ms) : Lr.Nums}, Ej.Top(two, top), pr))))) : Sn.Fixed(i, two, n, y, top, ms, w, tn, bs)}
      (v, (xs, (tn, ((sa, vw), ((fx, Lk.pages.of(bs, wh)), ((ep, eb), ((nx, br), ((sx, g1), (va, Gv.free(two, w, bs, b, gv1))))))))))

# The modes
# ---------

def TurnOf(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Ec.Turn(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, True{}, S.Cells{Nil{}, Nil{}, Nil{}, Nil{}})

def modes(ends: Ec.Ends.law(), board: Ec.Board.law(), rest: Ec.Rest.law(), gone: Ec.Gone.law(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, wc: Wz.Cells(), +v: Mm.Buffers, +ws: Xs(), +xv: Xs(), +tn: U32, +sy: Wy.Says(Gr.U(1n+k), Me.St{vs, bs}), +wo: Has(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, v, ws, xv, tn), +tu: TurnOf(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs), +h0: Gc.Le(w0, 64n), h: Wz.Mid.cells(wc, Some{j}, O.T(g, q, s, c, e, wd), 1n+k, w0, a, cs), +yy: Me.St, +run: {La.Run(Pa.Pass(), Gr.U(1n+k), Me.St{vs, bs}) == Some{yy} : Ms()}, +q1: Bool, +va: La.Var(yy, Ma.Run(), Me.Bit(q1)), rl: Rn.Real(O.T(g, q, s, c, e, wd), a), m: N.Means(O.T(g, q, s, c, e, wd), a)) -> Ll.Goes.now(q1, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), yy, wc, cs):
  match wc h:
    case Some{+cl} Inl{Tuple{+m0, Tuple{+p0, Tuple{+k0, Tuple{+c0, Tuple{+bo, Tuple{+re, +fb}}}}}}}:
      open(ends, board, rest, gone, g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, True{}, cl, v, ws, xv, tn, m0, p0, k0, c0, ((sy, wo), (tu, (bo, (re, fb)))), yy, run, q1, va, rl, m)
    case Some{+cl} Inr{Tuple{+p0, Tuple{+k0, Tuple{+c0, Tuple{_, Tuple{+ot, Tuple{Tuple{+bk, +bq}, Tuple{Tuple{+rn, Tuple{+dl, +op}}, Tuple{+st, Tuple{+er, Tuple{+ft, Tuple{+ba, Tuple{+lt, +ls}}}}}}}}}}}}}:
      open(ends, board, rest, gone, g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, False{}, cl, v, ws, xv, tn, 0, p0, k0, c0, ((sy, wo), (tu, (ot, ((rn, dl), (((bk, bq), ft), (op, (st, (er, (ba, (lt, ls)))))))))), yy, run, q1, va, rl, m)
    case None{} +x:
      Empty.absurd(Ll.Goes.now(q1, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), yy, None{}, cs), refuses(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, True{}, S.Cells{Nil{}, Nil{}, Nil{}, Nil{}}, v, ws, xv, tn, 0, 0, 0, 0, h0, wo, x))

def with(ends: Ec.Ends.law(), board: Ec.Board.law(), rest: Ec.Rest.law(), gone: Ec.Gone.law(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +wc: Wz.Cells(), +ws: Xs(), +sy: Wy.Says(Gr.U(1n+k), Me.St{vs, bs}), +tu: TurnOf(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs), +h0: Gc.Le(w0, 64n), +h: Wz.Mid.cells(wc, Some{j}, O.T(g, q, s, c, e, wd), 1n+k, w0, a, cs), +yy: Me.St, +run: {La.Run(Pa.Pass(), Gr.U(1n+k), Me.St{vs, bs}) == Some{yy} : Ms()}, +q1: Bool, +va: La.Var(yy, Ma.Run(), Me.Bit(q1)), rl: Rn.Real(O.T(g, q, s, c, e, wd), a), m: N.Means(O.T(g, q, s, c, e, wd), a), ha: Some.has(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, ws)) -> Ll.Goes.now(q1, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), yy, wc, cs):
  match ha:
    case Tuple{+v, Tuple{+xv, Tuple{+tn, +wo}}}:
      modes(ends, board, rest, gone, g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, wc, v, ws, xv, tn, sy, wo, tu, h0, h, yy, run, q1, va, rl, m)

# What Decides gives
# ------------------

def Hh(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers) -> La.Here:
  La.Here{N.Turn{g, q, s, r, e, wd}, d, l, w0, most, a, j, us}

def Given(+wc: Wz.Cells(), +h: La.Here, +x: Me.St, +u: Me.St) -> Data:
  Gc.And({La.Way.of(h, x) == La.Way.enters{} : La.Way}, Wz.Decides(wc, h, x, u))

def decided(ends: Ec.Ends.law(), board: Ec.Board.law(), rest: Ec.Rest.law(), gone: Ec.Gone.law(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +wc: Wz.Cells(), +le: Gc.Le(2n+k, wd), h: Given(wc, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{vs, bs}, Me.St{ws, cs}), +yy: Me.St, +run: {La.Run(Pa.Pass(), Gr.U(1n+k), Me.St{vs, bs}) == Some{yy} : Ms()}, +q1: Bool, +va: La.Var(yy, Ma.Run(), Me.Bit(q1)), rl: Rn.Real(O.T(g, q, s, c, e, wd), a), m: N.Means(O.T(g, q, s, c, e, wd), a)) -> Ll.Goes.now(q1, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), yy, wc, cs):
  match h:
    case Tuple{+way, Tuple{Tuple{+st, Tuple{+kn, Tuple{_, Tuple{+bd, Tuple{+ec, Tuple{+ep, Tuple{+ft, _}}}}}}}, Tuple{+dk, Tuple{Tuple{Tuple{+md, Inr{Tuple{+qs, +ak}}}, Tuple{+n64, +ld}}, Tuple{+nr, +si}}}}}:
      +two = N.Prog.two(g)
      +gv = {Gv.given(d, two, wd, bs, ft) : Gv.Given(two, wd, bs)}
      +sy = {Wy.says(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Me.St{vs, bs}, way) : Wy.Says(Gr.U(1n+k), Me.St{vs, bs})}
      with(ends, board, rest, gone, g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, wc, ws, sy, ((le, (Rl.width(two, wd, bs, gv), n64)), ((ft, nr), ((kn, (ec, si)), (ld, (qs, ak))))), n64, md, yy, run, q1, va, rl, m,
        basis(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, ws, le, sy, dk, (st, kn), ld, gv, gv, ep, read(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, sy, bd), Rn.fits(d, two, wd, bs, ft)))
    case Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{Tuple{_, Inl{+no}}, _}, _}}}}:
      K.ft(Ll.Goes.now(q1, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), yy, wc, cs), Equal.cong(Nat, Bool, x => Nat.is_eq(x, 0n), 0n, 1n+k, Equal.sym(Nat, 1n+k, 0n, no)))

def nobody(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +u: Me.St, +wc: Wz.Cells(), h: Given(wc, Hh(g, q, s, Me.Bit(c), e, wd, d, 0n, w0, most, a, j, us), Me.St{vs, bs}, u)) -> Empty:
  match h:
    case Tuple{+way, Tuple{Tuple{_, Tuple{Tuple{+hf, Tuple{_, Tuple{_, Tuple{_, +ln}}}}, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+ft, _}}}}}}}, _}}:
      Rn.first.not(Empty, d, N.Prog.two(g), wd, vs, bs, Gv.given(d, N.Prog.two(g), wd, bs, ft), ln, hf, K.p2.fst({La.Is(G.V(G.Me()), Gr.U(0n), Me.St{vs, bs}) == True{} : Bool}, K.P2({La.Is(Ma.And(G.Board(G.V(G.Me()), G.K(0)), G.K(29)), Gr.U(0n), Me.St{vs, bs}) == True{} : Bool}, {La.Is(La.Given.exp(), Gr.U(0n), Me.St{vs, bs}) == True{} : Bool}), Wy.says(Hh(g, q, s, Me.Bit(c), e, wd, d, 0n, w0, most, a, j, us), Me.St{vs, bs}, way)))

def lane(ends: Ec.Ends.law(), board: Ec.Board.law(), rest: Ec.Rest.law(), gone: Ec.Gone.law(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, l: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +wc: Wz.Cells(), +le: Gc.Le(1n+l, wd), h: Given(wc, Hh(g, q, s, Me.Bit(c), e, wd, d, l, w0, most, a, j, us), Me.St{vs, bs}, Me.St{ws, cs}), +yy: Me.St, +run: {La.Run(Pa.Pass(), Gr.U(l), Me.St{vs, bs}) == Some{yy} : Ms()}, +q1: Bool, +va: La.Var(yy, Ma.Run(), Me.Bit(q1)), rl: Rn.Real(O.T(g, q, s, c, e, wd), a), m: N.Means(O.T(g, q, s, c, e, wd), a)) -> Ll.Goes.now(q1, Hh(g, q, s, Me.Bit(c), e, wd, d, l, w0, most, a, j, us), yy, wc, cs):
  match l le h run:
    case 0n _ +h _:
      Empty.absurd(Ll.Goes.now(q1, Hh(g, q, s, Me.Bit(c), e, wd, d, 0n, w0, most, a, j, us), yy, wc, cs), nobody(g, q, s, c, e, wd, d, w0, most, a, j, us, vs, bs, Me.St{ws, cs}, wc, h))
    case 1n+(+k) +le +h +run:
      decided(ends, board, rest, gone, g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, ws, cs, wc, le, h, yy, run, q1, va, rl, m)

def Both(+wc: Wz.Cells(), +h: La.Here, +x: Me.St, +u: Me.St, +yy: Me.St) -> Type:
  Gc.And(Given(wc, h, x, u), Gc.And({La.Run(Pa.Pass(), La.Here.n(h), x) == Some{yy} : Ms()}, Rn.Real(La.Here.t(h), La.Here.a(h)))) & N.Means(La.Here.t(h), La.Here.a(h))

def both(ends: Ec.Ends.law(), board: Ec.Board.law(), rest: Ec.Rest.law(), gone: Ec.Gone.law(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +ws: Xs(), +cs: Mm.Buffers, +wc: Wz.Cells(), +le: Gc.Le(1n+l, wd), +yy: Me.St, +q1: Bool, +va: La.Var(yy, Ma.Run(), Me.Bit(q1)), h: Both(wc, Hh(g, q, s, Me.Bit(c), e, wd, d, l, w0, most, a, j, us), Me.St{vs, bs}, Me.St{ws, cs}, yy)) -> Ll.Goes.now(q1, Hh(g, q, s, Me.Bit(c), e, wd, d, l, w0, most, a, j, us), yy, wc, cs):
  match h:
    case Tuple{Tuple{+x, Tuple{+run, +rl}}, m}:
      lane(ends, board, rest, gone, g, q, s, c, e, wd, d, l, w0, most, a, j, us, vs, bs, ws, cs, wc, le, x, yy, run, q1, va, rl, m)

def go(ends: Ec.Ends.law(), board: Ec.Board.law(), rest: Ec.Rest.law(), gone: Ec.Gone.law(), h: La.Here, x: Me.St, u: Me.St, +wc: Wz.Cells(), +le: Gc.Le(1n+La.Here.l(h), M.Turn.w(La.Here.t(h))), +k: Given(wc, h, x, u), +yy: Me.St, +run: {La.Run(Pa.Pass(), La.Here.n(h), x) == Some{yy} : Ms()}, +q1: Bool, +va: La.Var(yy, Ma.Run(), Me.Bit(q1)), m: Rn.Real(La.Here.t(h), La.Here.a(h)) & N.Means(La.Here.t(h), La.Here.a(h))) -> Ll.Goes.now(q1, h, yy, wc, C.St.bs(u)):
  match h x u le k run m:
    case La.Here{N.Turn{+g, +q, +s, +r, +e, +w}, +d, +l, +w0, +most, +a, +j, +us} Me.St{+vs, +bs} Me.St{+ws, +cs} +le Tuple{+way, +sn} +run Tuple{+rl, m}:
      +c = U32.is_eq(r, 1)
      +hh = {Hh(g, q, s, r, e, w, d, l, w0, most, a, j, us) : La.Here}
      +er = {Br.bit.of(r, Rl.banks(hh, Me.St{vs, bs}, g, q, s, r, e, w, {==}, Ll.seen(hh, Me.St{vs, bs}, Me.St{ws, cs}, wc, sn))) : {Me.Bit(c) == r : U32}}
      %er : Ll.Goes.now(q1, Hh(g, q, s, _, e, w, d, l, w0, most, a, j, us), yy, wc, cs)
      both(ends, board, rest, gone, g, q, s, c, e, w, d, l, w0, most, a, j, us, vs, bs, ws, cs, wc, le, yy, q1, va, (%Equal.sym(U32, Me.Bit(c), r, er) : Both(wc, Hh(g, q, s, _, e, w, d, l, w0, most, a, j, us), Me.St{vs, bs}, Me.St{ws, cs}, yy); (((way, sn), (run, rl)), m)))

# LEMMA
def after(ends: Ec.Ends.law(), board: Ec.Board.law(), rest: Ec.Rest.law(), gone: Ec.Gone.law()) -> De.After.law():
  +h => +x => +u => +wc => right => +le => +way => m => +d => +y => +run => +q => +va => go(ends, board, rest, gone, h, x, u, wc, le, (way, d), y, run, q, va, Rn.real.of(La.Here.t(h), La.Here.a(h), m))

# LEMMA
def enters(ends: Ec.Ends.law(), board: Ec.Board.law(), rest: Ec.Rest.law(), gone: Ec.Gone.law()) -> Wz.Way.at(La.Way.enters{}):
  De.enters(after(ends, board, rest, gone))
