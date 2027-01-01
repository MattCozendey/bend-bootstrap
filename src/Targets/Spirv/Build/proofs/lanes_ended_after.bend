# The state after a lane whose work nobody needed any more, and that gave it up
# =============================================================================
#
# As ./lanes_gone_after.bend, for a task that runs. Between the state and the save the pass marked n offers of the lane as given. LEMMA give: these are the offers of its own task, and no other task changes. LEMMA closes: After of ./lanes_after_at.bend,
# from Ends of ./lanes_ended_case.bend.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/group.bend as G
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lane_funs.bend as Lf2
import ./lanes_after_at.bend as At
import ./lanes_boots.bend as Bo
import ./lanes_ended_case.bend as Ec
import ./lanes_ghost_home.bend as Gho
import ./lanes_give.bend as Gv
import ./lanes_given_up.bend as Gu
import ./lanes_gone_given.bend as Gi
import ./lanes_inside_find.bend as If
import ./lanes_kept_same.bend as Ks
import ./lanes_lane.bend as La
import ./lanes_left_case.bend as Ca
import ./lanes_left_shared.bend as Sh
import ./lanes_lost.bend as Lo
import ./lanes_main.bend as M
import ./lanes_next_call.bend as Nc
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
import ./lanes_rests_first.bend as F
import ./lanes_room_task.bend as Rt
import ./lanes_run_sizes.bend as Ra
import ./lanes_saves_writes.bend as Sw2
import ./lanes_sizes_on.bend as Sz
import ./lanes_state.bend as S
import ./lanes_stay_ways.bend as Wy
import ./lanes_waits_on.bend as On
import ./lanes_waits_open.bend as O
import ./lanes_went.bend as We

def Xs() -> Data:
  List<&2, U32>

def Ts() -> Data:
  List<&2, S.Task>

def Es() -> Data:
  List<&2, S.Entry>

def Ss2() -> Data:
  List<&2, S.Said>

# The offers of the lane are given
# --------------------------------

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def split(a: Bool, +b: Bool, h: No(Bool.or(a, b))) -> Gc.And(No(a), No(b)):
  match a h:
    case False{} h:
      ({==}, h)
    case True{} h:
      Empty.absurd(Gc.And(No(True{}), No(b)), K.ft(Empty, h))

def swap(+k: Nat, +l: Nat, +h: No(Nat.is_eq(l, k))) -> No(Nat.is_eq(k, l)):
  Equal.trans(Bool, Nat.is_eq(k, l), Nat.is_eq(l, k), False{}, Lf2.eq.swap(k, l), h)

# no lane l in the first task
def one(u: S.Task, +rest: Ts(), +l: Nat, +n: Nat, h: No(S.Nats.has(S.Tasks.lanes(Con{u, rest}), l))) -> Gc.And({Gv.Task.give(l, n, u) == u : S.Task}, No(S.Nats.has(S.Tasks.lanes(rest), l))):
  match u h:
    case S.Task{+own, S.Hand.runs{+m}, +p, +es} h:
      +q = {split(Nat.is_eq(l, m), S.Nats.has(S.Tasks.lanes(rest), l), h) : Gc.And(No(Nat.is_eq(l, m)), No(S.Nats.has(S.Tasks.lanes(rest), l)))}
      (Equal.cong(Bool, S.Task, z => S.Task{own, S.Hand.runs{m}, p, Gv.Give.if(z, n, es)}, Nat.is_eq(m, l), False{}, swap(m, l, Lo.fst(No(Nat.is_eq(l, m)), No(S.Nats.has(S.Tasks.lanes(rest), l)), q))), Lo.snd(No(Nat.is_eq(l, m)), No(S.Nats.has(S.Tasks.lanes(rest), l)), q))
    case S.Task{+own, S.Hand.parks{}, +p, +es} h:
      ({==}, h)
    case S.Task{+own, S.Hand.leaves{+m}, +p, +es} h:
      ({==}, Lo.snd(No(Nat.is_eq(l, m)), No(S.Nats.has(S.Tasks.lanes(rest), l)), split(Nat.is_eq(l, m), S.Nats.has(S.Tasks.lanes(rest), l), h)))
    case S.Task{+own, S.Hand.left{}, +p, +es} h:
      ({==}, h)

def two(+u: S.Task, +u2: S.Task, +r: Ts(), +r2: Ts(), +a: {u2 == u : S.Task}, +b: {r2 == r : Ts()}) -> {Con{u2, r2} == Con{u, r} : Ts()}:
  Equal.trans(Ts(), Con{u2, r2}, Con{u, r2}, Con{u, r}, Equal.cong(S.Task, Ts(), z => Con{z, r2}, u2, u, a), Equal.cong(Ts(), Ts(), z => Con{u, z}, r2, r, b))

def none(ts: Ts(), +l: Nat, +n: Nat, h: No(S.Nats.has(S.Tasks.lanes(ts), l))) -> {Gv.Tasks.give(l, n, ts) == ts : Ts()}:
  match ts h:
    case Nil{} _:
      {==}
    case Con{+u, +rest} h:
      +q = {one(u, rest, l, n, h) : Gc.And({Gv.Task.give(l, n, u) == u : S.Task}, No(S.Nats.has(S.Tasks.lanes(rest), l)))}
      two(u, Gv.Task.give(l, n, u), rest, Gv.Tasks.give(l, n, rest), Lo.fst({Gv.Task.give(l, n, u) == u : S.Task}, No(S.Nats.has(S.Tasks.lanes(rest), l)), q), none(rest, l, n, Lo.snd({Gv.Task.give(l, n, u) == u : S.Task}, No(S.Nats.has(S.Tasks.lanes(rest), l)), q)))

def own(+k: Nat, +n: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +cx: Ss.Call, +es: Es()) -> {Gv.Task.give(1n+k, n, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es)) == Rt.Work(S.Own{id, o, fs}, 1n+k, cx, Gv.Give(n, es)) : S.Task}:
  Equal.cong(Bool, S.Task, z => Rt.Work(S.Own{id, o, fs}, 1n+k, cx, Gv.Give.if(z, n, es)), Nat.is_eq(1n+k, 1n+k), True{}, K.eq.refl(1n+k))

def at(xs: Ts(), +ys: Ts(), +k: Nat, +n: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +cx: Ss.Call, +es: Es(), h: No(S.Nats.has(S.Tasks.lanes(List.append(&2, S.Task, xs, ys)), 1n+k))) -> {Gv.Tasks.give(1n+k, n, List.append(&2, S.Task, xs, Con{Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es), ys})) == List.append(&2, S.Task, xs, Con{Rt.Work(S.Own{id, o, fs}, 1n+k, cx, Gv.Give(n, es)), ys}) : Ts()}:
  match xs h:
    case Nil{} +h:
      two(Rt.Work(S.Own{id, o, fs}, 1n+k, cx, Gv.Give(n, es)), Gv.Task.give(1n+k, n, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es)), ys, Gv.Tasks.give(1n+k, n, ys), own(k, n, id, o, fs, cx, es), none(ys, 1n+k, n, h))
    case Con{+u, +rest} +h:
      +q = {one(u, List.append(&2, S.Task, rest, ys), 1n+k, n, h) : Gc.And({Gv.Task.give(1n+k, n, u) == u : S.Task}, No(S.Nats.has(S.Tasks.lanes(List.append(&2, S.Task, rest, ys)), 1n+k)))}
      two(u, Gv.Task.give(1n+k, n, u), List.append(&2, S.Task, rest, Con{Rt.Work(S.Own{id, o, fs}, 1n+k, cx, Gv.Give(n, es)), ys}), Gv.Tasks.give(1n+k, n, List.append(&2, S.Task, rest, Con{Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es), ys})), Lo.fst({Gv.Task.give(1n+k, n, u) == u : S.Task}, No(S.Nats.has(S.Tasks.lanes(List.append(&2, S.Task, rest, ys)), 1n+k)), q),
        at(rest, ys, k, n, id, o, fs, cx, es, Lo.snd({Gv.Task.give(1n+k, n, u) == u : S.Task}, No(S.Nats.has(S.Tasks.lanes(List.append(&2, S.Task, rest, ys)), 1n+k)), q)))

# LEMMA. a: the state before
def give(a: S.All, +k: Nat, +n: Nat, +t: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +on: S.All.once(a), +e: {N.All.tasks(a) == Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es), ys) : Ts()}) -> {Gv.All.give(1n+k, n, a) == S.All{Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, Gv.Give(n, es)), ys), N.All.said(a), N.All.check(a)} : S.All}:
  match a on e:
    case S.All{+ts, +ss, +ck} +on +e:
      +o1 = {(%e : S.Yes(S.Nats.once(S.Tasks.lanes(_))); Q.once.lanes(S.All{ts, ss, ck}, on)) : S.Yes(S.Nats.once(S.Tasks.lanes(Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es), ys))))}
      Equal.cong(Ts(), S.All, z => S.All{z, ss, ck}, Gv.Tasks.give(1n+k, n, ts), Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, Gv.Give(n, es)), ys),
        (%Equal.sym(Ts(), ts, Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, es), ys), e) : {Gv.Tasks.give(1n+k, n, _) == Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, Gv.Give(n, es)), ys) : Ts()}; at(Con{t, xs}, ys, k, n, id, o, fs, cx, es, Q.no.lane(Con{t, xs}, ys, id, o, fs, 1n+k, S.Point.call{cx}, es, o1))))

# The state behind it
# -------------------

def Bef(+t: S.Task, +xs: Ts(), +wk: S.Task, +ys: Ts(), +ss: Ss2(), +ck: Maybe<&2, Ss.Call>) -> S.All:
  Lo.Bef(t, xs, wk, ys, ss, ck)

def Aft(+t: S.Task, +xs: Ts(), +ys: Ts(), +ss: Ss2(), +ck: Maybe<&2, Ss.Call>) -> S.All:
  Lo.Aft(t, xs, ys, ss, ck)

def other(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +b: U32, +e: U32, +wd: Nat, +k: Nat, +t: S.Task, +xs: Ts(), +ys: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +p: S.Point, +es: Es(), +ss: Ss2(), +ck: Maybe<&2, Ss.Call>, +r: Nat, +u: Mm.Buffers, +v: Mm.Buffers,
  on: S.All.once(Aft(t, xs, ys, ss, ck)), h: Qw.Left(N.Prog.two(g), id, S.Tasks.wants(Gu.Now(t, xs, ys)), u, v)) -> We.Went(N.Turn{g, q, s, b, e, wd}, 1n+k, Bef(t, xs, Gu.Work(id, o, fs, S.Hand.runs{1n+k}, p, es), ys, ss, ck), r, u, Aft(t, xs, ys, ss, ck), r, v):
  match h:
    case Tuple{Tuple{lo, ma}, Tuple{+qu, _}}:
      We.one(False{}, N.Turn{g, q, s, b, e, wd}, Bef(t, xs, Gu.Work(id, o, fs, S.Hand.runs{1n+k}, p, es), ys, ss, ck), r, u, Aft(t, xs, ys, ss, ck), r, v, Lo.step.other(g, q, s, b, e, wd, t, xs, ys, id, o, fs, S.Hand.runs{1n+k}, p, es, ss, ck, u, v, r, lo, ma, on,
        Lo.other.went(N.Prog.two(g), t, xs, Gu.Work(id, o, fs, S.Hand.runs{1n+k}, p, es), ys, ss, ck, u, v, r, {==}, qu)))

def went.if(x: Bool, ck: Maybe<&2, Ss.Call>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +b: U32, +e: U32, +wd: Nat, +k: Nat, +t: S.Task, +xs: Ts(), +ys: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +p: S.Point, +es: Es(), +ss: Ss2(), +r: Nat, +u: Mm.Buffers, +v: Mm.Buffers, on: S.All.once(Aft(t, xs, ys, ss, ck)), +h: Qw.Left(N.Prog.two(g), id, S.Tasks.wants(Gu.Now(t, xs, ys)), u, v)) ->
    We.Went(N.Turn{g, q, s, b, e, wd}, 1n+k, Qw.Sees(x, Bef(t, xs, Gu.Work(id, o, fs, S.Hand.runs{1n+k}, p, es), ys, ss, ck)), r, u, Qw.Sees(x, Aft(t, xs, ys, ss, ck)), r, v):
  match x ck on:
    case False{} +ck on:
      other(g, q, s, b, e, wd, k, t, xs, ys, id, o, fs, p, es, ss, ck, r, u, v, on, h)
    case True{} None{} on:
      other(g, q, s, b, e, wd, k, t, xs, ys, id, o, fs, p, es, ss, None{}, r, u, v, on, h)
    case True{} Some{+c} _:
      Qw.alone(g, q, s, b, e, wd, k, c, r, u, v, Qw.quiet.of(N.Prog.two(g), id, S.Tasks.wants(Gu.Now(t, xs, ys)), u, v, h))

def went(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +b: U32, +e: U32, +wd: Nat, +k: Nat, +t: S.Task, +xs: Ts(), +ys: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +p: S.Point, +es: Es(), +ss: Ss2(), +ck: Maybe<&2, Ss.Call>, +r: Nat, +u: Mm.Buffers, +v: Mm.Buffers, on: S.All.once(Aft(t, xs, ys, ss, ck)), +h: Qw.Left(N.Prog.two(g), id, S.Tasks.wants(Gu.Now(t, xs, ys)), u, v)) ->
    We.Went(N.Turn{g, q, s, b, e, wd}, 1n+k, We.Seen(N.Prog.two(g), Bef(t, xs, Gu.Work(id, o, fs, S.Hand.runs{1n+k}, p, es), ys, ss, ck), u), r, u, We.Seen(N.Prog.two(g), Aft(t, xs, ys, ss, ck), v), r, v):
  +two = {N.Prog.two(g) : Nat}
  %Lo.at.same(two, u, v, G.At.ground(), Qw.ground.of(two, id, S.Tasks.wants(Gu.Now(t, xs, ys)), u, v, h)) :
    We.Went(N.Turn{g, q, s, b, e, wd}, 1n+k, We.Seen(two, Bef(t, xs, Gu.Work(id, o, fs, S.Hand.runs{1n+k}, p, es), ys, ss, ck), u), r, u, Qw.Sees(Nat.is_eq(_, U32.to_nat(0)), Aft(t, xs, ys, ss, ck)), r, v)
  went.if(We.At.is(two, u, G.At.ground(), 0), ck, g, q, s, b, e, wd, k, t, xs, ys, id, o, fs, p, es, ss, r, u, v, on, h)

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

def still(+two: Nat, +u: Mm.Buffers) -> F.Rest(two, u, u):
  (O.twin(two, u, u, Gho.twin(u)), ({==}, K.p2.snd(Ks.Same(u, u), Sc.Shared.same(u, u), Gho.twin(u))))

def open(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +t: S.Task, +xs: Ts(), +ys: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +p: S.Point, +es: Es(), +ss: Ss2(), +ck: Maybe<&2, Ss.Call>, +w: Mm.Buffers, +ds: S.Cells, st: O.Kinds(g, q, s, c, e, wd, k, w0, S.All{Q.Aft(t, xs, ys), ss, ck}, j, w, ds), h: Qh.Rest(O.T(g, q, s, c, e, wd), 1n+k, w0, w)) -> La.Open.far(Some{j}, O.T(g, q, s, c, e, wd), 1n+k, w0, S.All{Q.Aft(t, xs, ys), ss, ck}, w):
  match h:
    case Tuple{Tuple{x, y}, z}:
      ((O.kinds(g, q, s, c, e, wd, k, w0, S.All{Q.Aft(t, xs, ys), ss, ck}, j, w, ds, st), (x, Inl{y})), z)

def moved(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +t: S.Task, +xs: Ts(), +ys: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +p: S.Point, +es: Es(), +ss: Ss2(), +ck: Maybe<&2, Ss.Call>, +n: Nat, +u: Mm.Buffers, +w: Mm.Buffers, +ea: {Gv.All.give(1n+k, n, a) == S.All{Gu.Before(t, xs, Gu.Work(id, o, fs, S.Hand.runs{1n+k}, p, es), ys), ss, ck} : S.All}, +on: S.All.once(a), +ob: S.All.once(S.All{Gu.Before(t, xs, Gu.Work(id, o, fs, S.Hand.runs{1n+k}, p, es), ys), ss, ck}), +lf: Qw.Left(N.Prog.two(g), id, S.Tasks.wants(Gu.Now(t, xs, ys)), u, w), +kp: Ra.Kept(True{}, u, w), h: O.Left(g, q, s, c, e, wd, d, k, w0, most, a, j, us, n, u)) ->
    Gc.And(Bo.Sizes(us, w), La.Went.now(True{}, O.T(g, q, s, c, e, wd), 1n+k, We.Seen(N.Prog.two(g), a, us), We.Left(most, j), us, We.Seen(N.Prog.two(g), S.All{Q.Aft(t, xs, ys), ss, ck}, w), We.Left(most, j), w)):
  match h:
    case Tuple{+sz, +wt}:
      +two = N.Prog.two(g)
      (Nc.sizes(us, u, w, sz, K.p2.fst(Bo.Sizes(u, w), Gc.And(Sc.Buffer.same(w, u, 3), Ra.Two.same(True{}, u, w)), kp)),
        Qw.then(1n+k, O.T(g, q, s, c, e, wd), We.Seen(two, a, us), We.Left(most, j), us, We.Seen(two, S.All{Gu.Before(t, xs, Gu.Work(id, o, fs, S.Hand.runs{1n+k}, p, es), ys), ss, ck}, u), We.Left(most, j), u, We.Seen(two, S.All{Q.Aft(t, xs, ys), ss, ck}, w), We.Left(most, j), w, Inl{(%ea : We.Went(O.T(g, q, s, c, e, wd), 1n+k, We.Seen(two, a, us), We.Left(most, j), us, We.Seen(two, _, u), We.Left(most, j), u); wt)},
          went(g, q, s, Me.Bit(c), e, wd, k, t, xs, ys, id, o, fs, p, es, ss, ck, We.Left(most, j), u, w, Qa.gone(t, xs, Gu.Work(id, o, fs, S.Hand.runs{1n+k}, p, es), ys, ss, ck, ob), lf)))

def join(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +t: S.Task, +xs: Ts(), +ys: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +p: S.Point, +es: Es(), +ss: Ss2(), +ck: Maybe<&2, Ss.Call>, +n: Nat, +cl: S.Cells, +cs: Mm.Buffers, +w: Mm.Buffers, +ds: S.Cells, +ea: {Gv.All.give(1n+k, n, a) == S.All{Gu.Before(t, xs, Gu.Work(id, o, fs, S.Hand.runs{1n+k}, p, es), ys), ss, ck} : S.All}, +st: O.Kinds(g, q, s, c, e, wd, k, w0, S.All{Q.Aft(t, xs, ys), ss, ck}, j, w, ds), +mc: Wy.Moved(Some{cl}, Some{ds}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), cs), m: N.Means(O.T(g, q, s, c, e, wd), a), fa: La.Open.far(Some{j}, O.T(g, q, s, c, e, wd), 1n+k, w0, S.All{Q.Aft(t, xs, ys), ss, ck}, w), fi: M.Fits(d, N.Prog.two(g), wd, w), nr: We.Near(most, j),
  l: Gc.And(Bo.Sizes(us, w), La.Went.now(True{}, O.T(g, q, s, c, e, wd), 1n+k, We.Seen(N.Prog.two(g), a, us), We.Left(most, j), us, We.Seen(N.Prog.two(g), S.All{Q.Aft(t, xs, ys), ss, ck}, w), We.Left(most, j), w))) -> At.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Some{cl}, cs, w):
  match l:
    case Tuple{sz, we}:
      (S.All{Q.Aft(t, xs, ys), ss, ck}, (j, (Gu.means()(O.T(g, q, s, c, e, wd))(t)(xs)(Gu.Work(id, o, fs, S.Hand.runs{1n+k}, p, es))(ys)(ss)(ck)(%ea : N.Means(O.T(g, q, s, c, e, wd), _); Gv.means(O.T(g, q, s, c, e, wd), a, 1n+k, n, m)), ((fa, (fi, (sz, ((nr, Unit{}), we)))), (Some{ds}, ((st, mc), tasked(cl, 1n+k, N.All.tasks(a), t, xs, Gu.Work(id, o, fs, S.Hand.runs{1n+k}, p, es), ys, (%ea : Wy.Tasked(Some{cl}, 1n+k, N.All.tasks(a), N.All.tasks(_)); At.gives(a, cl, 1n+k, n)))))))))

def ends(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +t: S.Task, +xs: Ts(), +ys: Ts(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +p: S.Point, +es: Es(), +ss: Ss2(), +ck: Maybe<&2, Ss.Call>, +n: Nat, +cl: S.Cells, +cs: Mm.Buffers, +u: Mm.Buffers, +w: Mm.Buffers, +ds: S.Cells, +cz: S.Cells, +rs: Re.Recs(), +ks: Xs(), +ea: {Gv.All.give(1n+k, n, a) == S.All{Gu.Before(t, xs, Gu.Work(id, o, fs, S.Hand.runs{1n+k}, p, es), ys), ss, ck} : S.All}, +on: S.All.once(a), +ob: S.All.once(S.All{Gu.Before(t, xs, Gu.Work(id, o, fs, S.Hand.runs{1n+k}, p, es), ys), ss, ck}), +st: O.Kinds(g, q, s, c, e, wd, k, w0, S.All{Q.Aft(t, xs, ys), ss, ck}, j, w, ds), +mc: Wy.Moved(Some{cl}, Some{ds}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), cs), +lf: Qw.Left(N.Prog.two(g), id, S.Tasks.wants(Gu.Now(t, xs, ys)), u, w), +wr: Qh.Wrote(1n+k, g, cz, rs, ks, u, w),
  m: N.Means(O.T(g, q, s, c, e, wd), a), re: Qh.Rest(O.T(g, q, s, c, e, wd), 1n+k, w0, u), h: Gc.And(Gc.And(M.Fits(d, N.Prog.two(g), wd, u), We.Near(most, j)), La.Since(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), u))) -> At.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Some{cl}, cs, w):
  match h:
    case Tuple{Tuple{+fi, +nr}, +si}:
      +two = N.Prog.two(g)
      +kp = {Qh.sized(1n+k, g, cz, rs, ks, u, w, wr) : Ra.Kept(True{}, u, w)}
      +z = {still(two, u) : F.Rest(two, u, u)}
      join(g, q, s, c, e, wd, d, k, w0, most, a, j, us, t, xs, ys, id, o, fs, p, es, ss, ck, n, cl, cs, w, ds, ea, st, mc, m, open(g, q, s, c, e, wd, d, k, w0, most, a, j, us, t, xs, ys, id, o, fs, p, es, ss, ck, w, ds, st, Qh.rest(g, q, s, Me.Bit(c), e, wd, 1n+k, w0, cz, rs, ks, u, w, wr, Unit{}, re)), Sz.fits.on(d, two, wd, u, w, kp, fi), nr,
        moved(g, q, s, c, e, wd, d, k, w0, most, a, j, us, t, xs, ys, id, o, fs, p, es, ss, ck, n, u, w, ea, on, ob, lf, kp, O.went(g, q, s, c, e, wd, d, k, w0, most, a, j, us, n, u, u, on, z, z, si)))

# the state before, in its own memory
def sits(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +t: S.Task, +xs: Ts(), +wk: S.Task, +ys: Ts(), +ss: Ss2(), +ck: Maybe<&2, Ss.Call>, +n: Nat, +ea: {Gv.All.give(1n+k, n, a) == S.All{Gu.Before(t, xs, wk, ys), ss, ck} : S.All}, +sm: Sw.Small(N.Prog.two(g)), +vx: Hp.Ex(Mm.Buffers, v => S.View.of(cs, 1n+k, N.Prog.two(g), v)), h: O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs)) -> Qh.Rest(O.T(g, q, s, c, e, wd), 1n+k, w0, cs):
  match h:
    case Tuple{Tuple{_, +h0}, Tuple{_, Tuple{+tw, Tuple{_, Tuple{+ep, Tuple{_, Tuple{_, Tuple{+ld, Tuple{+qs, +ak}}}}}}}}}:
      ((qs, Qh.fit(N.Stuck(g, s), N.Prog.two(g), t, xs, wk, ys, ss, ck, cs, (%ea : N.Asks.fit(N.Stuck(g, s), N.Prog.two(g), _, cs); O.asks(N.Stuck(g, s), N.Prog.two(g), a, k, n, cs, ak)))), (Sh.link(N.Prog.two(g), 1n+k, bs, cs, 47n, G.At.epoch(), e, sm, K.p2.fst(Ks.Same(cs, bs), Sc.Shared.same(cs, bs), tw), {==}, {==}, vx, ep), (h0, ld)))

def near(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, h: O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs)) -> Gc.And(Gc.And(M.Fits(d, N.Prog.two(g), wd, cs), We.Near(most, j)), La.Since(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), cs)):
  match h:
    case Tuple{_, Tuple{+fi, Tuple{+tw, Tuple{_, Tuple{_, Tuple{+nr, Tuple{+si, _}}}}}}}:
      ((O.fits.cs(d, N.Prog.two(g), wd, bs, cs, tw, fi), nr), si)

def after(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +t: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +n: Nat, +ks: Xs(), +rs: Re.Recs(), +w: Mm.Buffers, +ds: S.Cells, +ea: {Gv.All.give(1n+k, n, a) == S.All{Q.Bef(t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, Gv.Give(n, es)), ys), N.All.said(a), N.All.check(a)} : S.All}, +on: S.All.once(a), +sm: Sw.Small(N.Prog.two(g)), +vx: Hp.Ex(Mm.Buffers, v => S.View.of(cs, 1n+k, N.Prog.two(g), v)), +ho: O.Home(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs),
  +st: O.Kinds(g, q, s, c, e, wd, k, w0, S.All{Q.Aft(t, xs, ys), N.All.said(a), N.All.check(a)}, j, w, ds), +lf: Qw.Left(N.Prog.two(g), id, S.Tasks.wants(Gu.Now(t, xs, ys)), cs, w), ce: Qo2.Cells(g, 1n+k, rs, cl, ds), +wr: Qh.Wrote(1n+k, g, cl, rs, ks, cs, w), m: N.Means(O.T(g, q, s, c, e, wd), a)) -> At.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Some{cl}, cs, w):
  match ce:
    case Tuple{+sc, +sh}:
      ends(g, q, s, c, e, wd, d, k, w0, most, a, j, us, t, xs, ys, id, o, fs, S.Point.call{cx}, Gv.Give(n, es), N.All.said(a), N.All.check(a), n, cl, cs, cs, w, ds, cl, rs, ks, ea, on, (%ea : S.All.once(_); Gi.once.give(a, n, 1n+k, on)), st, At.moved(O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), cs, cl, ds, rs, sc, sh, Inl{{==}}), lf, wr, m,
        sits(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, t, xs, Rt.Work(S.Own{id, o, fs}, 1n+k, cx, Gv.Give(n, es)), ys, N.All.said(a), N.All.check(a), n, ea, sm, vx, ho), near(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, ho))

# From the laws
# -------------

def saves(+g: N.Prog, +k: Nat, +cl: S.Cells, +id: Nat, +es: Es(), +n: Nat, +c: Bool, +cs: Mm.Buffers, +yv: Xs(), +c1: Mm.Buffers, +v2: Mm.Buffers, +zv: Xs(), +y: Mm.Buffers, +w: Mm.Buffers, tk: Qu.Took(g, 1n+k, cl, Nil{}, id, Gv.Give(n, es), N.Other(Me.Bit(c)), cs, yv, c1, v2, zv, y, w)) -> {La.Does(La.Save.code(), Gr.U(1n+k), Me.St{yv, c1}) == Some{Me.St{zv, w}} : Maybe<&2, Me.St>}:
  match tk:
    case Tuple{Tuple{Tuple{_, Tuple{_, Tuple{_, +run}}}, _}, _}:
      run

def once.on(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +cs: Mm.Buffers, +cl: S.Cells, +m0: U32, +p0: U32, +n0: U32, +z0: U32, h: On.On(g, q, s, c, e, wd, k, w0, a, j, cs, cl, m0, p0, n0, z0)) -> S.All.once(a):
  match h:
    case Tuple{+hb, _}:
      On.once.of(Some{j}, g, q, s, Me.Bit(c), e, wd, 1n+k, a, N.All.tasks(a), cl, cs, p0, n0, z0, On.others(g, q, s, Me.Bit(c), e, wd, 1n+k, a, Some{j}, cl, cs, m0, p0, n0, z0, hb))

def once(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, b: Bool, +cl: S.Cells, h: Ca.Mode(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl)) -> S.All.once(a):
  match b h:
    case True{} Tuple{+m0, Tuple{+p0, Tuple{+n0, Tuple{+z0, +h}}}}:
      once.on(g, q, s, c, e, wd, d, k, w0, most, a, j, us, cs, cl, m0, p0, n0, z0, h)
    case False{} Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{Tuple{_, Tuple{_, +on}}, _}, _}}}}:
      on

def view(+two: Nat, +l: Nat, +cs: Mm.Buffers, h: If.Works(l, two, cs)) -> Hp.Ex(Mm.Buffers, v => S.View.of(cs, l, two, v)):
  match h:
    case Tuple{+v, Tuple{+vw, _}}:
      (v, vw)

# LEMMA
def closes(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +wd: Nat, +d: M.Disp, +k: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +us: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +cl: S.Cells, +tn: U32, +t: S.Task, +xs: Re.Tasks(), +ys: Re.Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +cx: Ss.Call, +es: List<&2, S.Entry>, +xv: Xs(), +p: U32, +fc: Nat, +yv: Xs(), +c1: Mm.Buffers, +v2: Mm.Buffers, +zv: Xs(), +y: Mm.Buffers, +w: Mm.Buffers, +ds: S.Cells, ca: Ec.Case(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, tn), mi: Ec.Mine(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, t, xs, ys, id, o, fs, cx, es), +st: O.Kinds(g, q, s, c, e, wd, k, w0, S.All{Q.Aft(t, xs, ys), N.All.said(a), N.All.check(a)}, j, w, ds), +lf: Qw.Left(N.Prog.two(g), id, S.Tasks.wants(Gu.Now(t, xs, ys)), cs, w),
  +ce: Qo2.Cells(g, 1n+k, Qr.Recs(id, Gv.Give(As.Gives(xv, 1n+k), es), N.Other(Me.Bit(c)), w), cl, ds), +tk: Ec.Took(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, id, es, xv, p, fc, yv, c1, v2, zv, y, w), m: N.Means(O.T(g, q, s, c, e, wd), a)) -> At.After(True{}, O.H(g, q, s, c, e, wd, d, k, w0, most, a, j, us), Some{cl}, cs, w):
  match ca mi:
    case Tuple{Tuple{Tuple{+ro, Tuple{+l64, _}}, Tuple{+ho, Tuple{Tuple{+sm, Tuple{_, Tuple{+wk, _}}}, +mo}}}, _} Tuple{+et, _}:
      +on = {once(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, b, cl, mo) : S.All.once(a)}
      +rs = {Qr.Recs(id, Gv.Give(As.Gives(xv, 1n+k), es), N.Other(Me.Bit(c)), w) : Re.Recs()}
      +ks = {Qth.Ls(Nil{}, Sw2.Notes(Gv.Give(As.Gives(xv, 1n+k), es), N.Other(Me.Bit(c)), id)) : Xs()}
      after(g, q, s, c, e, wd, d, k, w0, most, a, j, us, vs, bs, cs, cl, t, xs, ys, id, o, fs, cx, es, As.Gives(xv, 1n+k), ks, rs, w, ds, give(a, k, As.Gives(xv, 1n+k), t, xs, ys, id, o, fs, cx, es, on, et), on, sm, view(N.Prog.two(g), 1n+k, cs, wk), ho, st, lf, ce,
        K.p2.snd(Qa.Saves(1n+k, yv, c1, zv, w), Qh.Wrote(1n+k, g, cl, rs, ks, cs, w), Qa.wrote(g, 1n+k, cl, Nil{}, id, Gv.Give(As.Gives(xv, 1n+k), es), N.Other(Me.Bit(c)), cs, yv, c1, v2, zv, y, w, l64, ro, tk)), m)
