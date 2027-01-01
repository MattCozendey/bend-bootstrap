# The state after a lane that left gave its work up
# =================================================
#
# The lane had a task (Real of ./lanes_gone_lists.bend, in zs), and now it has none. u: the memory that the save started from, w: the memory behind it. LEMMA after: After of ./lanes_after_at.bend, when the state behind it is there with its cells (ds). n: how many of its offers were given before, as the boards say it.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../Machine/group.bend as G
import ../../Machine/proofs/slice.bend as Sc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_after_at.bend as At
import ./lanes_boots.bend as Bo
import ./lanes_ghost_home.bend as Gho
import ./lanes_give.bend as Gv
import ./lanes_given_up.bend as Gu
import ./lanes_kept_same.bend as Ks
import ./lanes_lane.bend as La
import ./lanes_lost.bend as Lo
import ./lanes_main.bend as M
import ./lanes_next_call.bend as Nc
import ./lanes_now.bend as N
import ./lanes_quits_after.bend as Qa
import ./lanes_quits_host.bend as Qh
import ./lanes_quits_state.bend as Q
import ./lanes_quits_went.bend as Qw
import ./lanes_rest.bend as Re
import ./lanes_rests_first.bend as F
import ./lanes_run_sizes.bend as Ra
import ./lanes_sizes_on.bend as Sz
import ./lanes_state.bend as S
import ./lanes_stay_ways.bend as Wy
import ./lanes_waits_open.bend as O
import ./lanes_went.bend as We

def Ts() -> Data:
  List<&2, S.Task>

def Es() -> Data:
  List<&2, S.Entry>

def Ss2() -> Data:
  List<&2, S.Said>

def Xs() -> Data:
  List<&2, U32>

# What the lanes did
# ------------------

def Bef(+t: S.Task, +xs: Ts(), +wk: S.Task, +ys: Ts(), +ss: Ss2(), +ck: Maybe<&2, Ss.Call>) -> S.All:
  Lo.Bef(t, xs, wk, ys, ss, ck)

def Aft(+t: S.Task, +xs: Ts(), +ys: Ts(), +ss: Ss2(), +ck: Maybe<&2, Ss.Call>) -> S.All:
  Lo.Aft(t, xs, ys, ss, ck)

def other(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +b: U32, +e: U32, +wd: Nat, +k: Nat, +t: S.Task, +xs: Ts(), +ys: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +p: S.Point, +es: Es(), +ss: Ss2(), +ck: Maybe<&2, Ss.Call>, +r: Nat, +u: Mm.Buffers, +v: Mm.Buffers,
  on: S.All.once(Aft(t, xs, ys, ss, ck)), h: Qw.Left(N.Prog.two(g), id, S.Tasks.wants(Gu.Now(t, xs, ys)), u, v)) -> We.Went(N.Turn{g, q, s, b, e, wd}, 1n+k, Bef(t, xs, Gu.Work(id, o, fs, S.Hand.leaves{1n+k}, p, es), ys, ss, ck), r, u, Aft(t, xs, ys, ss, ck), r, v):
  match h:
    case Tuple{Tuple{lo, ma}, Tuple{+qu, _}}:
      We.one(False{}, N.Turn{g, q, s, b, e, wd}, Bef(t, xs, Gu.Work(id, o, fs, S.Hand.leaves{1n+k}, p, es), ys, ss, ck), r, u, Aft(t, xs, ys, ss, ck), r, v, Lo.step.other(g, q, s, b, e, wd, t, xs, ys, id, o, fs, S.Hand.leaves{1n+k}, p, es, ss, ck, u, v, r, lo, ma, on,
        Lo.other.went(N.Prog.two(g), t, xs, Gu.Work(id, o, fs, S.Hand.leaves{1n+k}, p, es), ys, ss, ck, u, v, r, {==}, qu)))

def went.if(x: Bool, ck: Maybe<&2, Ss.Call>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +b: U32, +e: U32, +wd: Nat, +k: Nat, +t: S.Task, +xs: Ts(), +ys: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +p: S.Point, +es: Es(), +ss: Ss2(), +r: Nat, +u: Mm.Buffers, +v: Mm.Buffers, on: S.All.once(Aft(t, xs, ys, ss, ck)), +h: Qw.Left(N.Prog.two(g), id, S.Tasks.wants(Gu.Now(t, xs, ys)), u, v)) ->
    We.Went(N.Turn{g, q, s, b, e, wd}, 1n+k, Qw.Sees(x, Bef(t, xs, Gu.Work(id, o, fs, S.Hand.leaves{1n+k}, p, es), ys, ss, ck)), r, u, Qw.Sees(x, Aft(t, xs, ys, ss, ck)), r, v):
  match x ck on:
    case False{} +ck on:
      other(g, q, s, b, e, wd, k, t, xs, ys, id, o, fs, p, es, ss, ck, r, u, v, on, h)
    case True{} None{} on:
      other(g, q, s, b, e, wd, k, t, xs, ys, id, o, fs, p, es, ss, None{}, r, u, v, on, h)
    case True{} Some{+c} _:
      Qw.alone(g, q, s, b, e, wd, k, c, r, u, v, Qw.quiet.of(N.Prog.two(g), id, S.Tasks.wants(Gu.Now(t, xs, ys)), u, v, h))

def went(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +b: U32, +e: U32, +wd: Nat, +k: Nat, +t: S.Task, +xs: Ts(), +ys: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +p: S.Point, +es: Es(), +ss: Ss2(), +ck: Maybe<&2, Ss.Call>, +r: Nat, +u: Mm.Buffers, +v: Mm.Buffers, on: S.All.once(Aft(t, xs, ys, ss, ck)), +h: Qw.Left(N.Prog.two(g), id, S.Tasks.wants(Gu.Now(t, xs, ys)), u, v)) ->
    We.Went(N.Turn{g, q, s, b, e, wd}, 1n+k, We.Seen(N.Prog.two(g), Bef(t, xs, Gu.Work(id, o, fs, S.Hand.leaves{1n+k}, p, es), ys, ss, ck), u), r, u, We.Seen(N.Prog.two(g), Aft(t, xs, ys, ss, ck), v), r, v):
  +two = {N.Prog.two(g) : Nat}
  %Lo.at.same(two, u, v, G.At.ground(), Qw.ground.of(two, id, S.Tasks.wants(Gu.Now(t, xs, ys)), u, v, h)) :
    We.Went(N.Turn{g, q, s, b, e, wd}, 1n+k, We.Seen(two, Bef(t, xs, Gu.Work(id, o, fs, S.Hand.leaves{1n+k}, p, es), ys, ss, ck), u), r, u, Qw.Sees(Nat.is_eq(_, U32.to_nat(0)), Aft(t, xs, ys, ss, ck)), r, v)
  went.if(We.At.is(two, u, G.At.ground(), 0), ck, g, q, s, b, e, wd, k, t, xs, ys, id, o, fs, p, es, ss, r, u, v, on, h)

# The tasks
# ---------

# one task fewer
def fewer(xs: Ts(), +wk: S.Task, +ys: Ts(), +l: Nat, +ts: Ts(), h: Wy.Handed(List.append(&2, S.Task, xs, Con{wk, ys}), l, ts)) -> Wy.Handed(List.append(&2, S.Task, xs, ys), l, ts):
  match xs h:
    case Nil{} Tuple{_, r}:
      r
    case Con{+x, +rest} Tuple{a, r}:
      (a, fewer(rest, wk, ys, l, ts, r))

def tasked(+cl: S.Cells, +l: Nat, +us: Ts(), +t: S.Task, +xs: Ts(), +wk: S.Task, +ys: Ts(), h: Wy.Tasked(Some{cl}, l, us, Gu.Before(t, xs, wk, ys))) -> Wy.Tasked(Some{cl}, l, us, Gu.Now(t, xs, ys)):
  match h:
    case Tuple{a, r}:
      (a, fewer(xs, wk, ys, l, us, r))

# The same memory
# ---------------

def still(+two: Nat, +u: Mm.Buffers) -> F.Rest(two, u, u):
  (O.twin(two, u, u, Gho.twin(u)), ({==}, K.p2.snd(Ks.Same(u, u), Sc.Shared.same(u, u), Gho.twin(u))))

# The state
# ---------


def open(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +t: S.Task, +xs: Ts(), +ys: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +p: S.Point, +es: Es(), +ss: Ss2(), +ck: Maybe<&2, Ss.Call>, +w: Mm.Buffers, +ds: S.Cells, st: O.Kinds(g, q, s, c, e, wd, k, w0, S.All{Q.Aft(t, xs, ys), ss, ck}, j, w, ds), h: Qh.Rest(O.T(g, q, s, c, e, wd), 1n+k, w0, w)) -> La.Open.far(Some{j}, O.T(g, q, s, c, e, wd), 1n+k, w0, S.All{Q.Aft(t, xs, ys), ss, ck}, w):
  match h:
    case Tuple{Tuple{x, y}, z}:
      ((O.kinds(g, q, s, c, e, wd, k, w0, S.All{Q.Aft(t, xs, ys), ss, ck}, j, w, ds, st), (x, Inl{y})), z)

def sits(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +t: S.Task, +xs: Ts(), +ys: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +p: S.Point, +es: Es(), +ss: Ss2(), +ck: Maybe<&2, Ss.Call>, +n: Nat, +u: Mm.Buffers, +xv: Xs(), +ea: {Gv.All.give(1n+k, n, a) == S.All{Gu.Before(t, xs, Gu.Work(id, o, fs, S.Hand.leaves{1n+k}, p, es), ys), ss, ck} : S.All}, h: O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, xv, u, u)) -> Qh.Rest(O.T(g, q, s, c, e, wd), 1n+k, w0, u):
  match h:
    case Tuple{Tuple{_, +h0}, Tuple{_, Tuple{_, Tuple{_, Tuple{+ep, Tuple{_, Tuple{_, Tuple{+ld, Tuple{+qs, +ak}}}}}}}}}:
      ((qs, Qh.fit(N.Stuck(g, s), N.Prog.two(g), t, xs, Gu.Work(id, o, fs, S.Hand.leaves{1n+k}, p, es), ys, ss, ck, u, (%ea : N.Asks.fit(N.Stuck(g, s), N.Prog.two(g), _, u); O.asks(N.Stuck(g, s), N.Prog.two(g), a, k, n, u, ak)))), (ep, (h0, ld)))

def moved(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +t: S.Task, +xs: Ts(), +ys: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +p: S.Point, +es: Es(), +ss: Ss2(), +ck: Maybe<&2, Ss.Call>, +n: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +ea: {Gv.All.give(1n+k, n, a) == S.All{Gu.Before(t, xs, Gu.Work(id, o, fs, S.Hand.leaves{1n+k}, p, es), ys), ss, ck} : S.All}, +on: S.All.once(a), +ob: S.All.once(S.All{Gu.Before(t, xs, Gu.Work(id, o, fs, S.Hand.leaves{1n+k}, p, es), ys), ss, ck}), +lf: Qw.Left(N.Prog.two(g), id, S.Tasks.wants(Gu.Now(t, xs, ys)), u, w), +kp: Ra.Kept(True{}, u, w), h: O.Left(g, q, s, c, e, wd, d, k, w0, most, a, j, us, n, u)) ->
    Gc.And(Bo.Sizes(us, w), La.Went.now(True{}, O.T(g, q, s, c, e, wd), 1n+k, We.Seen(N.Prog.two(g), a, us), We.Left(most, j), us, We.Seen(N.Prog.two(g), S.All{Q.Aft(t, xs, ys), ss, ck}, w), We.Left(most, j), w)):
  match h:
    case Tuple{+sz, +wt}:
      +two = N.Prog.two(g)
      (Nc.sizes(us, u, w, sz, K.p2.fst(Bo.Sizes(u, w), Gc.And(Sc.Buffer.same(w, u, 3), Ra.Two.same(True{}, u, w)), kp)),
        Qw.then(1n+k, O.T(g, q, s, c, e, wd), We.Seen(two, a, us), We.Left(most, j), us, We.Seen(two, S.All{Gu.Before(t, xs, Gu.Work(id, o, fs, S.Hand.leaves{1n+k}, p, es), ys), ss, ck}, u), We.Left(most, j), u, We.Seen(two, S.All{Q.Aft(t, xs, ys), ss, ck}, w), We.Left(most, j), w, Inl{(%ea : We.Went(O.T(g, q, s, c, e, wd), 1n+k, We.Seen(two, a, us), We.Left(most, j), us, We.Seen(two, _, u), We.Left(most, j), u); wt)},
          went(g, q, s, Me.Bit(c), e, wd, k, t, xs, ys, id, o, fs, p, es, ss, ck, We.Left(most, j), u, w, Qa.gone(t, xs, Gu.Work(id, o, fs, S.Hand.leaves{1n+k}, p, es), ys, ss, ck, ob), lf)))

def join(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +t: S.Task, +xs: Ts(), +ys: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +p: S.Point, +es: Es(), +ss: Ss2(), +ck: Maybe<&2, Ss.Call>, +n: Nat, +cl: S.Cells, +cs: Mm.Buffers, +w: Mm.Buffers, +ds: S.Cells, +ea: {Gv.All.give(1n+k, n, a) == S.All{Gu.Before(t, xs, Gu.Work(id, o, fs, S.Hand.leaves{1n+k}, p, es), ys), ss, ck} : S.All}, +st: O.Kinds(g, q, s, c, e, wd, k, w0, S.All{Q.Aft(t, xs, ys), ss, ck}, j, w, ds), +mc: Wy.Moved(Some{cl}, Some{ds}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), cs), m: N.Means(O.T(g, q, s, c, e, wd), a), fa: La.Open.far(Some{j}, O.T(g, q, s, c, e, wd), 1n+k, w0, S.All{Q.Aft(t, xs, ys), ss, ck}, w), fi: M.Fits(d, N.Prog.two(g), wd, w), nr: We.Near(most, j),
  l: Gc.And(Bo.Sizes(us, w), La.Went.now(True{}, O.T(g, q, s, c, e, wd), 1n+k, We.Seen(N.Prog.two(g), a, us), We.Left(most, j), us, We.Seen(N.Prog.two(g), S.All{Q.Aft(t, xs, ys), ss, ck}, w), We.Left(most, j), w))) -> At.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Some{cl}, cs, w):
  match l:
    case Tuple{sz, we}:
      (S.All{Q.Aft(t, xs, ys), ss, ck}, (j, (Gu.means()(O.T(g, q, s, c, e, wd))(t)(xs)(Gu.Work(id, o, fs, S.Hand.leaves{1n+k}, p, es))(ys)(ss)(ck)(%ea : N.Means(O.T(g, q, s, c, e, wd), _); Gv.means(O.T(g, q, s, c, e, wd), a, 1n+k, n, m)), ((fa, (fi, (sz, ((nr, Unit{}), we)))), (Some{ds}, ((st, mc), tasked(cl, 1n+k, N.All.tasks(a), t, xs, Gu.Work(id, o, fs, S.Hand.leaves{1n+k}, p, es), ys, (%ea : Wy.Tasked(Some{cl}, 1n+k, N.All.tasks(a), N.All.tasks(_)); At.gives(a, cl, 1n+k, n)))))))))

def near(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +u: Mm.Buffers, +xv: Xs(), h: O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, xv, u, u)) -> Gc.And(Gc.And(M.Fits(d, N.Prog.two(g), wd, u), We.Near(most, j)), La.Since(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), u)):
  match h:
    case Tuple{_, Tuple{+fi, Tuple{_, Tuple{_, Tuple{_, Tuple{+nr, Tuple{+si, _}}}}}}}:
      ((fi, nr), si)

def ends(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +t: S.Task, +xs: Ts(), +ys: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +p: S.Point, +es: Es(), +ss: Ss2(), +ck: Maybe<&2, Ss.Call>, +n: Nat, +cl: S.Cells, +cs: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, +ds: S.Cells, +cz: S.Cells, +rs: Re.Recs(), +ks: Xs(), +ea: {Gv.All.give(1n+k, n, a) == S.All{Gu.Before(t, xs, Gu.Work(id, o, fs, S.Hand.leaves{1n+k}, p, es), ys), ss, ck} : S.All}, +on: S.All.once(a), +ob: S.All.once(S.All{Gu.Before(t, xs, Gu.Work(id, o, fs, S.Hand.leaves{1n+k}, p, es), ys), ss, ck}), +st: O.Kinds(g, q, s, c, e, wd, k, w0, S.All{Q.Aft(t, xs, ys), ss, ck}, j, w, ds), +mc: Wy.Moved(Some{cl}, Some{ds}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), cs), +lf: Qw.Left(N.Prog.two(g), id, S.Tasks.wants(Gu.Now(t, xs, ys)), u, w), +wr: Qh.Wrote(1n+k, g, cz, rs, ks, u, w),
  m: N.Means(O.T(g, q, s, c, e, wd), a), re: Qh.Rest(O.T(g, q, s, c, e, wd), 1n+k, w0, u), h: Gc.And(Gc.And(M.Fits(d, N.Prog.two(g), wd, u), We.Near(most, j)), La.Since(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), u))) -> At.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Some{cl}, cs, w):
  match h:
    case Tuple{Tuple{+fi, +nr}, +si}:
      +two = N.Prog.two(g)
      +kp = {Qh.sized(1n+k, g, cz, rs, ks, u, w, wr) : Ra.Kept(True{}, u, w)}
      +z = {still(two, u) : F.Rest(two, u, u)}
      join(g, q, s, c, e, wd, d, k, w0, most, a, j, us, t, xs, ys, id, o, fs, p, es, ss, ck, n, cl, cs, w, ds, ea, st, mc, m, open(g, q, s, c, e, wd, d, k, w0, most, a, j, us, t, xs, ys, id, o, fs, p, es, ss, ck, w, ds, st, Qh.rest(g, q, s, Me.Bit(c), e, wd, 1n+k, w0, cz, rs, ks, u, w, wr, Unit{}, re)), Sz.fits.on(d, two, wd, u, w, kp, fi), nr,
        moved(g, q, s, c, e, wd, d, k, w0, most, a, j, us, t, xs, ys, id, o, fs, p, es, ss, ck, n, u, w, ea, on, ob, lf, kp, O.went(g, q, s, c, e, wd, d, k, w0, most, a, j, us, n, u, u, on, z, z, si)))

# LEMMA. cs: the memory of the state before the pass. cz, rs, ks: what the save wrote
def after(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +t: S.Task, +xs: Ts(), +ys: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +p: S.Point, +es: Es(), +ss: Ss2(), +ck: Maybe<&2, Ss.Call>, +n: Nat, +cl: S.Cells, +cs: Mm.Buffers, +u: Mm.Buffers, +xv: Xs(), +w: Mm.Buffers, +ds: S.Cells, +cz: S.Cells, +rs: Re.Recs(), +ks: Xs(), +ea: {Gv.All.give(1n+k, n, a) == S.All{Gu.Before(t, xs, Gu.Work(id, o, fs, S.Hand.leaves{1n+k}, p, es), ys), ss, ck} : S.All}, +on: S.All.once(a), +ob: S.All.once(S.All{Gu.Before(t, xs, Gu.Work(id, o, fs, S.Hand.leaves{1n+k}, p, es), ys), ss, ck}), +st: O.Kinds(g, q, s, c, e, wd, k, w0, S.All{Q.Aft(t, xs, ys), ss, ck}, j, w, ds), +mc: Wy.Moved(Some{cl}, Some{ds}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), cs), +lf: Qw.Left(N.Prog.two(g), id, S.Tasks.wants(Gu.Now(t, xs, ys)), u, w), +wr: Qh.Wrote(1n+k, g, cz, rs, ks, u, w),
  m: N.Means(O.T(g, q, s, c, e, wd), a), +h: O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, xv, u, u)) -> At.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Some{cl}, cs, w):
  ends(g, q, s, c, e, wd, d, k, w0, most, a, j, us, t, xs, ys, id, o, fs, p, es, ss, ck, n, cl, cs, u, w, ds, cz, rs, ks, ea, on, ob, st, mc, lf, wr, m, sits(g, q, s, c, e, wd, d, k, w0, most, a, j, us, t, xs, ys, id, o, fs, p, es, ss, ck, n, u, xv, ea, h), near(g, q, s, c, e, wd, d, k, w0, most, a, j, us, u, xv, h))
