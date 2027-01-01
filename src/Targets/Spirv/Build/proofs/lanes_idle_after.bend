import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../Machine/group.bend as G
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_after_at.bend as At
import ./lanes_give.bend as Gv
import ./lanes_idle_mid.bend as Mi
import ./lanes_idle_stop.bend as St1
import ./lanes_lane.bend as La
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_rests_first.bend as F
import ./lanes_rests_slot.bend as Mw
import ./lanes_state.bend as S
import ./lanes_stay_ways.bend as Wz
import ./lanes_still_end.bend as Se
import ./lanes_waits_done.bend as Do
import ./lanes_waits_old.bend as Wl
import ./lanes_waits_on.bend as Wn
import ./lanes_waits_open.bend as O
import ./lanes_went.bend as We

# The state after the save of a lane with nothing to do
# =====================================================
#
# LEMMA after: for each kind of state before it (Mid.cells of ./lanes_stay_ways.bend). us, w: the memory before and after the save. The lane has no task, so it gives none of its offers and owes nothing for a task (Mi.Has).

def Xs() -> Data:
  List<&2, U32>

# the cells that the lane leaves as they are. A stop has none
def Cl(wc: Wz.Cells()) -> S.Cells:
  match wc:
    case None{}:
      St1.None.cells()
    case Some{+cl}:
      cl

def own(+ix: Maybe<&2, N.Far>, +ts: Re.Tasks(), +t: N.Turn, +k: Nat, +said: Re.Nats(), +cl: S.Cells, +w: Mm.Buffers, +h: {S.Nats.has(S.Tasks.lanes(ts), 1n+k) == False{} : Bool}) -> (@+n: Nat -> Al.Tasks.own(ix, Gv.Tasks.give(1n+k, n, ts), 1n+k, t, said, cl, w)):
  +n => Do.none.own(ts, ix, t, k, n, said, cl, w, h)

# A stop
# ------

def alone.once(+c: Ss.Call, +ck: Maybe<&2, Ss.Call>) -> S.All.once(N.Alone(c, ck)):
  ({==}, (Unit{}, ({==}, ({==}, {==}))))

def alone.gives(+k: Nat, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>) -> {Gv.All.give(1n+k, 0n, N.Alone(c, ck)) == N.Alone(c, ck) : S.All}:
  {==}

def alone(+a: S.All, +k: Nat, +g: N.Prog, h: Hp.Ex(Ss.Call, c => Hp.Ex(Maybe<&2, Ss.Call>, ck => {a == N.Alone(c, ck) : S.All}))) -> Gc.And(S.All.once(a), {Gv.All.give(1n+k, 0n, a) == a : S.All}):
  match h:
    case Tuple{+c, Tuple{+ck, +e}}:
      %Equal.sym(S.All, a, N.Alone(c, ck), e) : Gc.And(S.All.once(_), {Gv.All.give(1n+k, 0n, _) == _ : S.All})
      (alone.once(c, ck), alone.gives(k, c, ck))

def alone.of(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +w0: Nat, +k: Nat, +a: S.All, +u: Mm.Buffers, h: N.Mid.stop.far(ix, O.T(g, q, s, c, e, wd), 1n+k, w0, a, u)) -> Gc.And(S.All.once(a), {Gv.All.give(1n+k, 0n, a) == a : S.All}):
  match h:
    case Tuple{Tuple{Tuple{+cc, Tuple{+ck, Tuple{+x1, _}}}, _}, _}:
      alone(a, k, g, (cc, (ck, x1)))

def turn.lt(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +w0: Nat, +k: Nat, +a: S.All, +u: Mm.Buffers, h: N.Mid.stop.far(ix, O.T(g, q, s, c, e, wd), 1n+k, w0, a, u)) -> S.Yes(U32.is_lt(Me.Bit(c), 2)):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{+r, _}}}}:
      r

def other.lt(c: Bool) -> S.Yes(U32.is_lt(N.Other(Me.Bit(c)), 2)):
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def stop.far(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +k: Nat, +w0: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +w: Mm.Buffers, +h0: Gc.Le(w0, 64n), +ep: N.Lane.link(w, N.Prog.two(g), 1n+k, G.At.epoch(), e), +ld: N.Loaded(O.T(g, q, s, c, e, wd), us), +qs: N.Question.now(us, N.Prog.two(g)), +ak: N.Asks.fit(N.Stuck(g, s), N.Prog.two(g), a, us), r: F.Rest(N.Prog.two(g), us, w),
  +st: La.Open.stop.far(Some{j}, O.T(g, q, s, c, e, wd), 1n+k, w0, a, w)) -> La.Open.far(Some{j}, O.T(g, q, s, c, e, wd), 1n+k, w0, a, w):
  match r:
    case Tuple{+m, Tuple{_, +sh}}:
      ((Inr{Inr{st}}, (Se.question(False{}, N.Prog.two(g), us, w, m, qs), Se.fit(N.Stuck(g, s), False{}, N.Prog.two(g), us, w, a, m, ak))), (ep, (h0, F.loaded(g, q, s, Me.Bit(c), e, wd, us, w, m, sh, ld))))

def stop.join(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +b0: Mm.Buffers, +us: Mm.Buffers, +w: Mm.Buffers, me: N.Means(O.T(g, q, s, c, e, wd), a), +st: La.Open.stop.far(Some{j}, O.T(g, q, s, c, e, wd), 1n+k, w0, a, w), +fa: La.Open.far(Some{j}, O.T(g, q, s, c, e, wd), 1n+k, w0, a, w), +fi: M.Fits(d, N.Prog.two(g), wd, w), +nr: We.Near(most, j), +eq: {Gv.All.give(1n+k, 0n, a) == a : S.All}, l: O.Left(g, q, s, c, e, wd, d, k, w0, most, a, j, b0, 0n, w)) -> At.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, b0), None{}, us, w):
  match l:
    case Tuple{+sz, +we}:
      (a, (j, (me, ((fa, (fi, (sz, ((nr, Unit{}), (%eq : La.Went.now(True{}, O.T(g, q, s, c, e, wd), 1n+k, We.Seen(N.Prog.two(g), a, b0), We.Left(most, j), b0, We.Seen(N.Prog.two(g), _, w), We.Left(most, j), w); we))))), (None{}, ((st, Unit{}), Unit{}))))))

def stop(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +b0: Mm.Buffers, +vs: Xs(), +us: Mm.Buffers, +w: Mm.Buffers, +ro: Re.Room(N.Prog.two(g)), +w64: Gc.Le(wd, 64n), +mv: Mw.Moved(N.Prog.two(g), 1n+k, us, w), +kp: F.Keep(g, k, St1.None.cells(), us, w), me: N.Means(O.T(g, q, s, c, e, wd), a), ha: O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, b0, vs, us, us), +h: N.Mid.stop.far(Some{j}, O.T(g, q, s, c, e, wd), 1n+k, w0, a, us)) -> At.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, b0), None{}, us, w):
  match ha:
    case Tuple{Tuple{+hw, +h0}, Tuple{+fi, Tuple{_, Tuple{_, Tuple{+ep, Tuple{+nr, Tuple{+si, Tuple{+ld, Tuple{+qs, +ak}}}}}}}}}:
      +two = N.Prog.two(g)
      +r = {F.rest(g, k, St1.None.cells(), us, w, ro, kp, mv) : F.Rest(two, us, w)}
      +l64 = {K.le.trans(2n+k, wd, 64n, hw, w64) : Gc.Le(2n+k, 64n)}
      +al = {alone.of(Some{j}, g, q, s, c, e, wd, w0, k, a, us, h) : Gc.And(S.All.once(a), {Gv.All.give(1n+k, 0n, a) == a : S.All})}
      +st = {St1.stop(Some{j}, g, q, s, c, e, wd, w0, k, a, us, w, l64, l64, w64, h0, turn.lt(Some{j}, g, q, s, c, e, wd, w0, k, a, us, h), other.lt(c), ro, kp, mv, h) : La.Open.stop.far(Some{j}, O.T(g, q, s, c, e, wd), 1n+k, w0, a, w)}
      stop.join(g, q, s, c, e, wd, d, k, w0, most, a, j, b0, us, w, me, st, stop.far(g, q, s, c, e, wd, k, w0, a, j, us, w, h0, O.epoch(two, 1n+k, e, us, w, mv, ep), ld, qs, ak, r, st), O.fits(d, two, wd, us, w, r, fi), nr, K.p2.snd(S.All.once(a), {Gv.All.give(1n+k, 0n, a) == a : S.All}, al), O.went(g, q, s, c, e, wd, d, k, w0, most, a, j, b0, 0n, us, w, K.p2.fst(S.All.once(a), {Gv.All.give(1n+k, 0n, a) == a : S.All}, al), r, r, si))

# All three
# ---------

# LEMMA
def after(wc: Wz.Cells(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +b0: Mm.Buffers, +vs: Xs(), +us: Mm.Buffers, +w: Mm.Buffers, +ro: Re.Room(N.Prog.two(g)), +sm: Sw.Small(N.Prog.two(g)), +wh: Gc.And(M.Whole(us, 1), Gc.Le(wd, 64n)), +vx: Hp.Ex(Mm.Buffers, v => S.View.of(us, 1n+k, N.Prog.two(g), v)), +mv: Mw.Moved(N.Prog.two(g), 1n+k, us, w), kp: F.Keep(g, k, Cl(wc), us, w), me: N.Means(O.T(g, q, s, c, e, wd), a), +ho: O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, b0, vs, us, us),
    hs: Mi.Has(wc, a, k), h: Wz.Mid.cells(wc, Some{j}, O.T(g, q, s, c, e, wd), 1n+k, w0, a, us)) -> At.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, b0), wc, us, w):
  match wc kp hs h:
    case None{} +kp _ +h:
      stop(g, q, s, c, e, wd, d, k, w0, most, a, j, b0, vs, us, w, ro, K.p2.snd(M.Whole(us, 1), Gc.Le(wd, 64n), wh), mv, kp, me, ho, h)
    case Some{+cl} +kp Tuple{+no, _} Inl{Tuple{+m, Tuple{+p, Tuple{+n, Tuple{+z, +h}}}}}:
      Wn.saves(g, q, s, c, e, wd, d, k, w0, most, a, j, b0, vs, us, us, cl, m, p, n, z, w, ro, sm, wh, vx, mv, kp, own(Some{j}, N.All.tasks(a), O.T(g, q, s, c, e, wd), k, S.Said.ids(N.All.said(a)), cl, w, no), me, ho, ho, h)
    case Some{+cl} +kp Tuple{_, +no} Inr{Tuple{+p, Tuple{+m, Tuple{+z, Tuple{_, Tuple{+ot, Tuple{+bo, Tuple{Tuple{+rd, Tuple{+dl, +ol}}, Tuple{+rt, Tuple{+en, Tuple{+fs, Tuple{+bn, +xy}}}}}}}}}}}}:
      Wl.saves(g, q, s, c, e, wd, d, k, w0, most, a, j, b0, vs, us, us, cl, p, m, z, w, ro, sm, wh, vx, mv, kp, own(None{}, S.Tasks.rest(N.All.tasks(a)), O.T(g, q, s, c, e, wd), k, S.Said.ids(N.All.said(a)), cl, w, no), me, ho, (ot, ((rd, dl), ((bo, fs), (ol, (rt, (en, (bn, xy))))))))
