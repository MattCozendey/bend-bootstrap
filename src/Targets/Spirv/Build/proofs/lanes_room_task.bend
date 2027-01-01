# The task of a lane that works for an offer
# ==========================================
#
# yb: the buffers, where the word 17 of the lane l says 1 (Works.word; Busy of ./lanes_lane.bend). Then the state has a task of the lane: it is at a call and it has an own work (Hit), with the clause of that task.
# on, root: the state is at the epoch of the lane. off: the first lane has begun an epoch, so its task is not among those of the clause. stop: this lane is not there when the program has stopped.
# far: such a task goes on, it neither comes nor gathers. For each kind of turn where a lane gives its task away.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Nt
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_sees.bend as Se
import ./lanes_end_lead.bend as Le
import ../../../../Compiler/Native/calls.bend as Nc
import ./lanes_end_few.bend as F
import ./lanes_end_other.bend as Ot
import ./lanes_end_root.bend as Ro
import ./lanes_end_tasks.bend as Ta
import ../../Machine/proofs/board_text.bend as Bt
import ./lanes_links.bend as Ln
import ./lanes_end_ids.bend as Id

def Ts() -> Data:
  List<&2, S.Task>

def Work(+o: S.Own, +l: Nat, +c: Ss.Call, +es: Le.Es()) -> S.Task:
  S.Task{Some{o}, S.Hand.runs{l}, S.Point.call{c}, es}

def Far() -> Data:
  Maybe<&2, N.Far>

def Hit(+ix: Far(), +g: N.Prog, +e: U32, +l: Nat, +said: Le.Ids(), +cs: S.Cells, +yb: Mm.Buffers, +ts: Ts()) -> Data:
  Hp.Ex(Ts(), xs => Hp.Ex(Ts(), ys => Hp.Ex(S.Own, o => Hp.Ex(Ss.Call, c => Hp.Ex(Le.Es(), es => Gc.And({ts == List.append(&2, S.Task, xs, Con{Work(o, l, c, es), ys}) : Ts()}, N.Task.goes.far(ix, g, e, said, cs, yb, Work(o, l, c, es))))))))

# The word 17
# -----------

def Works.word(+l: Nat, +two: Nat, +yb: Mm.Buffers) -> Data:
  Bt.Slot.is(yb, two, l, 17n, 1)

def no(-P: Type, +l: Nat, +two: Nat, +yb: Mm.Buffers, +v: Mm.Buffers, +x: U32, +sm: Sw.Small(two), +vw: S.View.of(yb, l, two, v), h: Works.word(l, two, yb), a: S.Link.is(v, two, 17, x), n: {U32.is_eq(x, 1) == False{} : Bool}) -> P:
  +q = {Id.link.one(v, two, 17, 1, x, Sw.slot.link(yb, l, two, v, 17n, 1, Ln.fits(two, sm), {==}, vw, h), a) : {1 == x : U32}}
  K.ft(P, Equal.trans(Bool, True{}, U32.is_eq(x, 1), False{}, (%q : {True{} == U32.is_eq(_, 1) : Bool}; {==}), n))

# A task of the lane
# ------------------

def goes(+ix: Far(), +g: N.Prog, +e: U32, +l: Nat, own: Maybe<&2, S.Own>, pt: S.Point, +es: Le.Es(), +rest: Ts(), +said: Le.Ids(), +cs: S.Cells, +yb: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +w: Works.word(l, N.Prog.two(g), yb), h: N.Task.goes.far(ix, g, e, said, cs, yb, S.Task{own, S.Hand.runs{l}, pt, es})) -> Hit(ix, g, e, l, said, cs, yb, Con{S.Task{own, S.Hand.runs{l}, pt, es}, rest}):
  match own pt h:
    case None{} S.Point.call{+c} Tuple{_, Tuple{+v, Tuple{+vw, Tuple{_, Tuple{Tuple{a, _}, _}}}}}:
      no(Hit(ix, g, e, l, said, cs, yb, Con{S.Task{None{}, S.Hand.runs{l}, S.Point.call{c}, es}, rest}), l, N.Prog.two(g), yb, v, 0, sm, vw, w, a, {==})
    case Some{+o} S.Point.call{+c} h:
      (Nil{}, (rest, (o, (c, (es, ({==}, h))))))
    case +own1 S.Point.waits{+a1, +a2, +a3, +a4} a:
      Empty.absurd(Hit(ix, g, e, l, said, cs, yb, Con{S.Task{own1, S.Hand.runs{l}, S.Point.waits{a1, a2, a3, a4}, es}, rest}), a)

def runs(+ix: Far(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +l: Nat, own: Maybe<&2, S.Own>, +pt: S.Point, +es: Le.Es(), +rest: Ts(), +said: Le.Ids(), +cs: S.Cells, +yb: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +wk: Works.word(l, N.Prog.two(g), yb), h: N.Task.now.far(ix, N.Turn{g, q, s, r, e, w}, 1n+l, said, cs, yb, S.Task{own, S.Hand.runs{l}, pt, es})) -> Hit(ix, g, e, l, said, cs, yb, Con{S.Task{own, S.Hand.runs{l}, pt, es}, rest}):
  match own h:
    case +own Inl{a}:
      goes(ix, g, e, l, own, pt, es, rest, said, cs, yb, sm, wk, a)
    case None{} Inr{Inl{a}}:
      Empty.absurd(Hit(ix, g, e, l, said, cs, yb, Con{S.Task{None{}, S.Hand.runs{l}, pt, es}, rest}), a)
    case Some{S.Own{+i, +f, +fs}} Inr{Inl{Tuple{Tuple{Tuple{a, _}, _}, _}}}:
      Ta.not.due(Hit(ix, g, e, l, said, cs, yb, Con{S.Task{Some{S.Own{i, f, fs}}, S.Hand.runs{l}, pt, es}, rest}), l, a)
    case +o1 Inr{Inr{Inl{a}}}:
      Empty.absurd(Hit(ix, g, e, l, said, cs, yb, Con{S.Task{o1, S.Hand.runs{l}, pt, es}, rest}), a)
    case +o1 Inr{Inr{Inr{Inl{a}}}}:
      Empty.absurd(Hit(ix, g, e, l, said, cs, yb, Con{S.Task{o1, S.Hand.runs{l}, pt, es}, rest}), a)
    case +o1 Inr{Inr{Inr{Inr{Inl{Tuple{a, _}}}}}}:
      Empty.absurd(Hit(ix, g, e, l, said, cs, yb, Con{S.Task{o1, S.Hand.runs{l}, pt, es}, rest}), a)
    case None{} Inr{Inr{Inr{Inr{Inr{a}}}}}:
      Empty.absurd(Hit(ix, g, e, l, said, cs, yb, Con{S.Task{None{}, S.Hand.runs{l}, pt, es}, rest}), a)
    case Some{+o1} Inr{Inr{Inr{Inr{Inr{a}}}}}:
      Empty.absurd(Hit(ix, g, e, l, said, cs, yb, Con{S.Task{Some{o1}, S.Hand.runs{l}, pt, es}, rest}), a)

# who leaves has the word 4
def four(+g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +es: Le.Es(), +r: Nc.Beside, +fs: S.Frames(), +id: Nat, +cs: S.Cells, +p: S.Space, +v: Mm.Buffers, h: N.Lane.leaves(g, l, own, es, r, fs, id, cs, p, v)) -> S.Link.is(v, N.Prog.two(g), 17, 4):
  match h:
    case (_, (_, (_, (_, (_, (_, (_, (_, ((a, _), _))))))))):
      a

def leaves.at(-P: Type, +g: N.Prog, +b: U32, +e: U32, +l: Nat, +own: Maybe<&2, S.Own>, pt: S.Point, +es: Le.Es(), +said: Le.Ids(), +cs: S.Cells, +yb: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +w: Works.word(l, N.Prog.two(g), yb), h: N.Task.leaves(g, b, e, said, cs, yb, S.Task{own, S.Hand.leaves{l}, pt, es})) -> P:
  match pt h:
    case S.Point.waits{+id, +f, +r, +fs} Tuple{_, Tuple{_, Tuple{+v, Tuple{+vw, Tuple{_, Tuple{_, Tuple{+p, Tuple{_, a}}}}}}}}:
      no(P, l, N.Prog.two(g), yb, v, 4, sm, vw, w, four(g, l, own, es, r, fs, id, cs, p, v, a), {==})
    case S.Point.call{_} x:
      Empty.absurd(P, x)

def leaves(-P: Type, +ix: Far(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +l: Nat, own: Maybe<&2, S.Own>, +pt: S.Point, +es: Le.Es(), +said: Le.Ids(), +cs: S.Cells, +yb: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +wk: Works.word(l, N.Prog.two(g), yb), h: N.Task.now.far(ix, N.Turn{g, q, s, r, e, w}, 1n+l, said, cs, yb, S.Task{own, S.Hand.leaves{l}, pt, es})) -> P:
  match own h:
    case _ Inl{a}:
      Empty.absurd(P, a)
    case None{} Inr{Inl{a}}:
      Empty.absurd(P, a)
    case Some{S.Own{_, _, _}} Inr{Inl{a}}:
      Empty.absurd(P, a)
    case +own Inr{Inr{Inl{a}}}:
      leaves.at(P, g, r, e, l, own, pt, es, said, cs, yb, sm, wk, a)
    case +own Inr{Inr{Inr{Inl{a}}}}:
      leaves.at(P, g, N.Other(r), e, l, own, pt, es, said, cs, yb, sm, wk, a)
    case _ Inr{Inr{Inr{Inr{Inl{Tuple{a, _}}}}}}:
      Empty.absurd(P, a)
    case None{} Inr{Inr{Inr{Inr{Inr{a}}}}}:
      Empty.absurd(P, a)
    case Some{_} Inr{Inr{Inr{Inr{Inr{a}}}}}:
      Empty.absurd(P, a)

# The list
# --------

def next(+ix: Far(), +g: N.Prog, +e: U32, +l: Nat, +said: Le.Ids(), +cs: S.Cells, +yb: Mm.Buffers, +t: S.Task, +rest: Ts(), h: Hit(ix, g, e, l, said, cs, yb, rest)) -> Hit(ix, g, e, l, said, cs, yb, Con{t, rest}):
  match h:
    case (+xs, (+ys, (+o, (+c, (+es, (+eq, a)))))):
      (Con{t, xs}, (ys, (o, (c, (es, (Equal.cong(Ts(), Ts(), x => Con{t, x}, rest, List.append(&2, S.Task, xs, Con{Work(o, l, c, es), ys}), eq), a))))))

def runs.if(+ix: Far(), b: Bool, +k: Nat, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +l: Nat, +own: Maybe<&2, S.Own>, +pt: S.Point, +es: Le.Es(), +rest: Ts(), +said: Le.Ids(), +cs: S.Cells, +yb: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +wk: Works.word(l, N.Prog.two(g), yb), +eb: {Nat.is_eq(l, k) == b : Bool}, a: N.Task.now.far(ix, N.Turn{g, q, s, r, e, w}, 1n+l, said, cs, yb, S.Task{own, S.Hand.runs{k}, pt, es}), h: {b || S.Nats.has(S.Tasks.lanes(rest), l) == True{} : Bool},
  more: F.Had(rest, l) -> Hit(ix, g, e, l, said, cs, yb, rest)) -> Hit(ix, g, e, l, said, cs, yb, Con{S.Task{own, S.Hand.runs{k}, pt, es}, rest}):
  match b:
    case True{}:
      +q0 = {K.eq.nat(l, k, eb) : {l == k : Nat}}
      %q0 : Hit(ix, g, e, l, said, cs, yb, Con{S.Task{own, S.Hand.runs{_}, pt, es}, rest})
      runs(ix, g, q, s, r, e, w, l, own, pt, es, rest, said, cs, yb, sm, wk, (%Equal.sym(Nat, l, k, q0) : N.Task.now.far(ix, N.Turn{g, q, s, r, e, w}, 1n+l, said, cs, yb, S.Task{own, S.Hand.runs{_}, pt, es}); a))
    case False{}:
      next(ix, g, e, l, said, cs, yb, S.Task{own, S.Hand.runs{k}, pt, es}, rest, more(h))

def leaves.if(+ix: Far(), b: Bool, +k: Nat, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +l: Nat, +own: Maybe<&2, S.Own>, +pt: S.Point, +es: Le.Es(), +rest: Ts(), +said: Le.Ids(), +cs: S.Cells, +yb: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +wk: Works.word(l, N.Prog.two(g), yb), +eb: {Nat.is_eq(l, k) == b : Bool}, a: N.Task.now.far(ix, N.Turn{g, q, s, r, e, w}, 1n+l, said, cs, yb, S.Task{own, S.Hand.leaves{k}, pt, es}), h: {b || S.Nats.has(S.Tasks.lanes(rest), l) == True{} : Bool},
  more: F.Had(rest, l) -> Hit(ix, g, e, l, said, cs, yb, rest)) -> Hit(ix, g, e, l, said, cs, yb, Con{S.Task{own, S.Hand.leaves{k}, pt, es}, rest}):
  match b:
    case True{}:
      leaves(Hit(ix, g, e, l, said, cs, yb, Con{S.Task{own, S.Hand.leaves{k}, pt, es}, rest}), ix, g, q, s, r, e, w, l, own, pt, es, said, cs, yb, sm, wk, (%Equal.sym(Nat, l, k, K.eq.nat(l, k, eb)) : N.Task.now.far(ix, N.Turn{g, q, s, r, e, w}, 1n+l, said, cs, yb, S.Task{own, S.Hand.leaves{_}, pt, es}); a))
    case False{}:
      next(ix, g, e, l, said, cs, yb, S.Task{own, S.Hand.leaves{k}, pt, es}, rest, more(h))

def tasks(+ix: Far(), ts: Ts(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +l: Nat, +said: Le.Ids(), +cs: S.Cells, +yb: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +wk: Works.word(l, N.Prog.two(g), yb), a: N.Tasks.now.far(ix, ts, N.Turn{g, q, s, r, e, w}, 1n+l, said, cs, yb), h: F.Had(ts, l)) -> Hit(ix, g, e, l, said, cs, yb, ts):
  match ts a h:
    case Nil{} _ h:
      K.ff(Hit(ix, g, e, l, said, cs, yb, Nil{}), h)
    case Con{S.Task{+own, S.Hand.runs{+k}, +pt, +es}, +rest} Tuple{a, +b} h:
      runs.if(ix, Nat.is_eq(l, k), k, g, q, s, r, e, w, l, own, pt, es, rest, said, cs, yb, sm, wk, {==}, a, h, h => tasks(ix, rest, g, q, s, r, e, w, l, said, cs, yb, sm, wk, b, h))
    case Con{S.Task{+own, S.Hand.leaves{+k}, +pt, +es}, +rest} Tuple{a, +b} h:
      leaves.if(ix, Nat.is_eq(l, k), k, g, q, s, r, e, w, l, own, pt, es, rest, said, cs, yb, sm, wk, {==}, a, h, h => tasks(ix, rest, g, q, s, r, e, w, l, said, cs, yb, sm, wk, b, h))
    case Con{S.Task{+own, S.Hand.parks{}, +pt, +es}, +rest} Tuple{_, b} h:
      next(ix, g, e, l, said, cs, yb, S.Task{own, S.Hand.parks{}, pt, es}, rest, tasks(ix, rest, g, q, s, r, e, w, l, said, cs, yb, sm, wk, b, h))
    case Con{S.Task{+own, S.Hand.left{}, +pt, +es}, +rest} Tuple{_, b} h:
      next(ix, g, e, l, said, cs, yb, S.Task{own, S.Hand.left{}, pt, es}, rest, tasks(ix, rest, g, q, s, r, e, w, l, said, cs, yb, sm, wk, b, h))

# A lane from 1 on
# ----------------

def lane(-P: Type, +t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +ts: Ts(), +said: Le.Ids(), +cs: S.Cells, +yb: Mm.Buffers, +p: U32, +k: U32, +c: U32, +i: Nat, +sm: Sw.Small(N.Prog.two(g)), +wk: Works.word(1n+i, N.Prog.two(g), yb), more: F.Had(ts, 1n+i) -> P, h: Ot.Now(t, g, e, o, ts, said, cs, yb, p, k, c, i)) -> P:
  match h:
    case Tuple{+v, Tuple{+vw, Tuple{_, Tuple{_, Tuple{_, Tuple{Inl{a}, _}}}}}}:
      more(a)
    case Tuple{+v, Tuple{+vw, Tuple{_, Tuple{_, Tuple{_, Tuple{Inr{Inl{Tuple{a, _}}}, _}}}}}}:
      no(P, 1n+i, N.Prog.two(g), yb, v, 0, sm, vw, wk, a, {==})
    case Tuple{+v, Tuple{+vw, Tuple{_, Tuple{_, Tuple{_, Tuple{Inr{Inr{Tuple{a, _}}}, _}}}}}}:
      no(P, 1n+i, N.Prog.two(g), yb, v, 4, sm, vw, wk, a, {==})

def lanes(-P: Type, +t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +ts: Ts(), +said: Le.Ids(), +cs: S.Cells, +yb: Mm.Buffers, +p: U32, +k: U32, +c: U32, +i: Nat, +hi: Gc.Le(2n+i, 64n), +sm: Sw.Small(N.Prog.two(g)), +wk: Works.word(1n+i, N.Prog.two(g), yb), more: F.Had(ts, 1n+i) -> P, +ep: N.Lane.link(yb, N.Prog.two(g), 1n+i, G.At.epoch(), e), la: N.Lanes.now(63n, t, g, e, o, ts, said, cs, yb, p, k, c)) -> P:
  lane(P, t, g, e, o, ts, said, cs, yb, p, k, c, i, sm, wk, more, Ot.now.of(t, g, e, o, ts, said, cs, yb, p, k, c, i, sm, Ot.at(63n, i, t, g, e, o, ts, said, cs, yb, p, k, c, K.le.lt(i, 63n, hi), la), ep))

# LEMMA
def on(+ix: Far(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +i: Nat, +a: S.All, +cs: S.Cells, +yb: Mm.Buffers, +p: U32, +k: U32, +c: U32, +hi: Gc.Le(2n+i, 64n), +sm: Sw.Small(N.Prog.two(g)), +wk: Works.word(1n+i, N.Prog.two(g), yb), +ep: N.Lane.link(yb, N.Prog.two(g), 1n+i, G.At.epoch(), e), h: N.Others.now.far(ix, N.Turn{g, q, s, r, e, w}, 2n+i, a, N.All.tasks(a), cs, yb, p, k, c)) ->
  Hit(ix, g, e, 1n+i, S.Said.ids(N.All.said(a)), cs, yb, N.All.tasks(a)):
  match h:
    case (_, (+ta, (_, (_, (_, la))))):
      lanes(Hit(ix, g, e, 1n+i, S.Said.ids(N.All.said(a)), cs, yb, N.All.tasks(a)), N.Turn{g, q, s, r, e, w}, g, e, 2n+i, N.All.tasks(a), S.Said.ids(N.All.said(a)), cs, yb, p, k, c, i, hi, sm, wk, x => tasks(ix, N.All.tasks(a), g, q, s, r, e, w, 1n+i, S.Said.ids(N.All.said(a)), cs, yb, sm, wk, ta, x), ep, la)

# LEMMA
def off(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +i: Nat, +a: S.All, +cs: S.Cells, +yb: Mm.Buffers, +p: U32, +k: U32, +c: U32, +hi: Gc.Le(2n+i, 64n), +sm: Sw.Small(N.Prog.two(g)), +wk: Works.word(1n+i, N.Prog.two(g), yb), +ep: N.Lane.link(yb, N.Prog.two(g), 1n+i, G.At.epoch(), e), h: N.Others.now.far(None{}, N.Turn{g, q, s, r, e, w}, 2n+i, a, S.Tasks.rest(N.All.tasks(a)), cs, yb, p, k, c)) ->
  Hit(None{}, g, e, 1n+i, S.Said.ids(N.All.said(a)), cs, yb, S.Tasks.rest(N.All.tasks(a))):
  match h:
    case ((_, (_, +on)), (+ta, (_, (_, (_, la))))):
      +ts = {N.All.tasks(a) : Ts()}
      lanes(Hit(None{}, g, e, 1n+i, S.Said.ids(N.All.said(a)), cs, yb, S.Tasks.rest(ts)), N.Turn{g, q, s, r, e, w}, g, e, 2n+i, ts, S.Said.ids(N.All.said(a)), cs, yb, p, k, c, i, hi, sm, wk,
        x => tasks(None{}, S.Tasks.rest(ts), g, q, s, r, e, w, 1n+i, S.Said.ids(N.All.said(a)), cs, yb, sm, wk, ta, F.behind(ts, i, F.once.lead(a, on), x)), ep, la)

# LEMMA
def stop(-P: Type, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +i: Nat, +yb: Mm.Buffers, +hi: Gc.Le(2n+i, 64n), +sm: Sw.Small(N.Prog.two(g)), +wk: Works.word(1n+i, N.Prog.two(g), yb), +ep: N.Lane.link(yb, N.Prog.two(g), 1n+i, G.At.epoch(), e), h: N.Lanes.now(63n, N.Turn{g, q, s, r, e, w}, g, e, 2n+i, Nil{}, Nil{}, S.Cells{Nil{}, Nil{}, Nil{}, Nil{}}, yb, 0, 0, 0)) -> P:
  lanes(P, N.Turn{g, q, s, r, e, w}, g, e, 2n+i, Nil{}, Nil{}, S.Cells{Nil{}, Nil{}, Nil{}, Nil{}}, yb, 0, 0, 0, i, hi, sm, wk, x => K.ff(P, x), ep, h)

# The first lane
# --------------

# LEMMA
def root(+ix: Far(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +a: S.All, +cs: S.Cells, +yb: Mm.Buffers, +p: U32, +k: U32, +c: U32, +v: Mm.Buffers, +vw: S.View.of(yb, 0n, N.Prog.two(g), v), +sm: Sw.Small(N.Prog.two(g)), +wk: Works.word(0n, N.Prog.two(g), yb), i: N.Root.idle(g, N.All.tasks(a), cs, yb), h: N.Others.now.far(ix, N.Turn{g, q, s, r, e, w}, 1n, a, N.All.tasks(a), cs, yb, p, k, c)) ->
  Hit(ix, g, e, 0n, S.Said.ids(N.All.said(a)), cs, yb, N.All.tasks(a)):
  match i h:
    case Inl{x} Tuple{_, Tuple{ta, _}}:
      tasks(ix, N.All.tasks(a), g, q, s, r, e, w, 0n, S.Said.ids(N.All.said(a)), cs, yb, sm, wk, ta, x)
    case Inr{Tuple{Tuple{no0, _}, _}} _:
      no(Hit(ix, g, e, 0n, S.Said.ids(N.All.said(a)), cs, yb, N.All.tasks(a)), 0n, N.Prog.two(g), yb, v, 0, sm, vw, wk, Ro.link.in(yb, N.Prog.two(g), v, 17n, 0, sm, {==}, vw, no0), {==})

# The clause
# ----------

def own.no(-P: Type, +o: S.Own, e: {Some{o} == None{} : Maybe<&2, S.Own>}) -> P:
  K.ft(P, Equal.cong(Maybe<&2, S.Own>, Bool, m => Maybe.is_some(&2, S.Own, m), Some{o}, None{}, e))

def comes.no(-P: Type, +ix: Far(), g: N.Prog, +l: Nat, +o: S.Own, +c: Ss.Call, +es: Le.Es(), +cs: S.Cells, +s: S.Space, +v: Mm.Buffers, h: N.Lane.comes.far(ix, g, l, Some{o}, c, es, cs, s, v)) -> P:
  match g h:
    case N.Prog{_, _, _, _, _, _} Tuple{Tuple{_, Tuple{a, _}}, _}:
      own.no(P, o, a)

def gathers.no(-P: Type, +ix: Far(), g: N.Prog, +l: Nat, +o: S.Own, +c: Ss.Call, +es: Le.Es(), +cs: S.Cells, +s: S.Space, +v: Mm.Buffers, h: N.Lane.gathers.far(ix, g, l, Some{o}, c, es, cs, s, v)) -> P:
  match g h:
    case N.Prog{_, _, _, _, _, _} Tuple{Tuple{_, a}, _}:
      own.no(P, o, a)

# LEMMA
def far(+ix: Far(), +g: N.Prog, +l: Nat, +o: S.Own, +c: Ss.Call, +es: Le.Es(), +cs: S.Cells, +s: S.Space, +v: Mm.Buffers, h: Gc.Alt(N.Lane.goes.far(ix, g, l, Some{o}, c, es, cs, s, v), Gc.Alt(N.Lane.comes.far(ix, g, l, Some{o}, c, es, cs, s, v), N.Lane.gathers.far(ix, g, l, Some{o}, c, es, cs, s, v)))) -> N.Lane.goes.far(ix, g, l, Some{o}, c, es, cs, s, v):
  match h:
    case Inl{a}:
      a
    case Inr{Inl{a}}:
      comes.no(N.Lane.goes.far(ix, g, l, Some{o}, c, es, cs, s, v), ix, g, l, o, c, es, cs, s, v, a)
    case Inr{Inr{a}}:
      gathers.no(N.Lane.goes.far(ix, g, l, Some{o}, c, es, cs, s, v), ix, g, l, o, c, es, cs, s, v, a)
