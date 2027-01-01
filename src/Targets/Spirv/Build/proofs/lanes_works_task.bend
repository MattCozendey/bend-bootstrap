# The task of a lane that works, whoever is done
# ==============================================
#
# ./lanes_inside_find.bend looks where the lane is done already (N.Turn at 1n+l). Here at any place o of the turn: a task that waits for its lane is not this one, since such a lane has the word 17 at 0. LEMMAS `on` and `off`, for the lane 1n+i.

import Base
import ../../../../Shared/proofs/kit.bend as K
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
import ./lanes_all.bend as Al
import ./lanes_next_call.bend as Nc
import ./lanes_end_few.bend as F
import ./lanes_end_ids.bend as Id
import ./lanes_end_other.bend as Ot
import ./lanes_end_root.bend as Ro
import ./lanes_end_tasks.bend as Ta
import ./lanes_joins_parked.bend as Pk
import ./lanes_inside_find.bend as If

def Ts() -> Data:
  List<&2, S.Task>

def Nats() -> Data:
  List<&2, Nat>

# what the task is not
def due(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +o: Nat, +i: Nat, +d: S.Own, +pt: S.Point, +es: List<&2, S.Entry>, +cs: S.Cells, +u: Mm.Buffers, -G: Type, +sm: Sw.Small(N.Prog.two(g)), +wk: If.Works(1n+i, N.Prog.two(g), u), h: N.Task.due(N.Turn{g, q, s, r, e, w}, o, cs, u, S.Task{Some{d}, S.Hand.runs{1n+i}, pt, es})) -> G:
  match d h:
    case S.Own{_, _, _} Tuple{Tuple{_, Tuple{Tuple{+v, Tuple{+vw, Tuple{+a, _}}}, _}}, _}:
      If.one(0, 1n+i, N.Prog.two(g), u, v, G, sm, vw, wk, a, {==})

def runs(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +o: Nat, +i: Nat, own: Maybe<&2, S.Own>, +pt: S.Point, +es: List<&2, S.Entry>, +rest: Ts(), +said: Nats(), +cs: S.Cells, +u: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +wk: If.Works(1n+i, N.Prog.two(g), u), h: N.Task.now.far(ix, N.Turn{g, q, s, r, e, w}, o, said, cs, u, S.Task{own, S.Hand.runs{1n+i}, pt, es})) -> If.Found(ix, Con{S.Task{own, S.Hand.runs{1n+i}, pt, es}, rest}, 1n+i, g, e, said, cs, u):
  match own h:
    case +own Inl{a}:
      If.goes(ix, g, e, 1n+i, own, pt, es, rest, said, cs, u, a)
    case None{} Inr{Inl{a}}:
      Empty.absurd(If.Found(ix, Con{S.Task{None{}, S.Hand.runs{1n+i}, pt, es}, rest}, 1n+i, g, e, said, cs, u), a)
    case Some{+d} Inr{Inl{a}}:
      due(g, q, s, r, e, w, o, i, d, pt, es, cs, u, If.Found(ix, Con{S.Task{Some{d}, S.Hand.runs{1n+i}, pt, es}, rest}, 1n+i, g, e, said, cs, u), sm, wk, a)
    case +o1 Inr{Inr{Inl{a}}}:
      Empty.absurd(If.Found(ix, Con{S.Task{o1, S.Hand.runs{1n+i}, pt, es}, rest}, 1n+i, g, e, said, cs, u), a)
    case +o1 Inr{Inr{Inr{Inl{a}}}}:
      Empty.absurd(If.Found(ix, Con{S.Task{o1, S.Hand.runs{1n+i}, pt, es}, rest}, 1n+i, g, e, said, cs, u), a)
    case +o1 Inr{Inr{Inr{Inr{Inl{Tuple{a, _}}}}}}:
      Empty.absurd(If.Found(ix, Con{S.Task{o1, S.Hand.runs{1n+i}, pt, es}, rest}, 1n+i, g, e, said, cs, u), a)
    case None{} Inr{Inr{Inr{Inr{Inr{a}}}}}:
      Empty.absurd(If.Found(ix, Con{S.Task{None{}, S.Hand.runs{1n+i}, pt, es}, rest}, 1n+i, g, e, said, cs, u), a)
    case Some{+o1} Inr{Inr{Inr{Inr{Inr{a}}}}}:
      Empty.absurd(If.Found(ix, Con{S.Task{Some{o1}, S.Hand.runs{1n+i}, pt, es}, rest}, 1n+i, g, e, said, cs, u), a)

def leaves(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +o: Nat, +i: Nat, own: Maybe<&2, S.Own>, +pt: S.Point, +es: List<&2, S.Entry>, +said: Nats(), +cs: S.Cells, +u: Mm.Buffers, -G: Type, +sm: Sw.Small(N.Prog.two(g)), +k: If.Works(1n+i, N.Prog.two(g), u), h: N.Task.now.far(ix, N.Turn{g, q, s, r, e, w}, o, said, cs, u, S.Task{own, S.Hand.leaves{1n+i}, pt, es})) -> G:
  match own h:
    case _ Inl{a}:
      Empty.absurd(G, a)
    case None{} Inr{Inl{a}}:
      Empty.absurd(G, a)
    case Some{S.Own{_, _, _}} Inr{Inl{a}}:
      Empty.absurd(G, a)
    case +own Inr{Inr{Inl{a}}}:
      If.leaves.at(g, r, e, 1n+i, own, pt, es, said, cs, u, G, sm, k, a)
    case +own Inr{Inr{Inr{Inl{a}}}}:
      If.leaves.at(g, N.Other(r), e, 1n+i, own, pt, es, said, cs, u, G, sm, k, a)
    case _ Inr{Inr{Inr{Inr{Inl{Tuple{a, _}}}}}}:
      Empty.absurd(G, a)
    case None{} Inr{Inr{Inr{Inr{Inr{a}}}}}:
      Empty.absurd(G, a)
    case Some{_} Inr{Inr{Inr{Inr{Inr{a}}}}}:
      Empty.absurd(G, a)

def runs.if(+ix: Maybe<&2, N.Far>, b: Bool, +k: Nat, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +o: Nat, +i: Nat, +own: Maybe<&2, S.Own>, +pt: S.Point, +es: List<&2, S.Entry>, +rest: Ts(), +said: Nats(), +cs: S.Cells, +u: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +wk: If.Works(1n+i, N.Prog.two(g), u), +eb: {Nat.is_eq(1n+i, k) == b : Bool}, a: N.Task.now.far(ix, N.Turn{g, q, s, r, e, w}, o, said, cs, u, S.Task{own, S.Hand.runs{k}, pt, es}), h: {b || S.Nats.has(S.Tasks.lanes(rest), 1n+i) == True{} : Bool}, more: F.Had(rest, 1n+i) -> If.Found(ix, rest, 1n+i, g, e, said, cs, u)) ->
  If.Found(ix, Con{S.Task{own, S.Hand.runs{k}, pt, es}, rest}, 1n+i, g, e, said, cs, u):
  match b:
    case True{}:
      %K.eq.nat(1n+i, k, eb) : If.Found(ix, Con{S.Task{own, S.Hand.runs{_}, pt, es}, rest}, 1n+i, g, e, said, cs, u)
      runs(ix, g, q, s, r, e, w, o, i, own, pt, es, rest, said, cs, u, sm, wk, (%Equal.sym(Nat, 1n+i, k, K.eq.nat(1n+i, k, eb)) : N.Task.now.far(ix, N.Turn{g, q, s, r, e, w}, o, said, cs, u, S.Task{own, S.Hand.runs{_}, pt, es}); a))
    case False{}:
      If.next(S.Task{own, S.Hand.runs{k}, pt, es}, ix, rest, 1n+i, g, e, said, cs, u, more(h))

def leaves.if(+ix: Maybe<&2, N.Far>, b: Bool, +k: Nat, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +o: Nat, +i: Nat, +own: Maybe<&2, S.Own>, +pt: S.Point, +es: List<&2, S.Entry>, +rest: Ts(), +said: Nats(), +cs: S.Cells, +u: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +wk: If.Works(1n+i, N.Prog.two(g), u), +eb: {Nat.is_eq(1n+i, k) == b : Bool}, a: N.Task.now.far(ix, N.Turn{g, q, s, r, e, w}, o, said, cs, u, S.Task{own, S.Hand.leaves{k}, pt, es}), h: {b || S.Nats.has(S.Tasks.lanes(rest), 1n+i) == True{} : Bool}, more: F.Had(rest, 1n+i) -> If.Found(ix, rest, 1n+i, g, e, said, cs, u)) ->
  If.Found(ix, Con{S.Task{own, S.Hand.leaves{k}, pt, es}, rest}, 1n+i, g, e, said, cs, u):
  match b:
    case True{}:
      leaves(ix, g, q, s, r, e, w, o, i, own, pt, es, said, cs, u, If.Found(ix, Con{S.Task{own, S.Hand.leaves{k}, pt, es}, rest}, 1n+i, g, e, said, cs, u), sm, wk, (%Equal.sym(Nat, 1n+i, k, K.eq.nat(1n+i, k, eb)) : N.Task.now.far(ix, N.Turn{g, q, s, r, e, w}, o, said, cs, u, S.Task{own, S.Hand.leaves{_}, pt, es}); a))
    case False{}:
      If.next(S.Task{own, S.Hand.leaves{k}, pt, es}, ix, rest, 1n+i, g, e, said, cs, u, more(h))

def tasks(+ix: Maybe<&2, N.Far>, ts: Ts(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +o: Nat, +i: Nat, +said: Nats(), +cs: S.Cells, +u: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +wk: If.Works(1n+i, N.Prog.two(g), u), a: N.Tasks.now.far(ix, ts, N.Turn{g, q, s, r, e, w}, o, said, cs, u), h: F.Had(ts, 1n+i)) -> If.Found(ix, ts, 1n+i, g, e, said, cs, u):
  match ts a h:
    case Nil{} _ h:
      K.ff(If.Found(ix, Nil{}, 1n+i, g, e, said, cs, u), h)
    case Con{S.Task{+own, S.Hand.runs{+k}, +pt, +es}, +rest} Tuple{a, +b} h:
      runs.if(ix, Nat.is_eq(1n+i, k), k, g, q, s, r, e, w, o, i, own, pt, es, rest, said, cs, u, sm, wk, {==}, a, h, h => tasks(ix, rest, g, q, s, r, e, w, o, i, said, cs, u, sm, wk, b, h))
    case Con{S.Task{+own, S.Hand.leaves{+k}, +pt, +es}, +rest} Tuple{a, +b} h:
      leaves.if(ix, Nat.is_eq(1n+i, k), k, g, q, s, r, e, w, o, i, own, pt, es, rest, said, cs, u, sm, wk, {==}, a, h, h => tasks(ix, rest, g, q, s, r, e, w, o, i, said, cs, u, sm, wk, b, h))
    case Con{S.Task{+own, S.Hand.parks{}, +pt, +es}, +rest} Tuple{_, b} h:
      If.next(S.Task{own, S.Hand.parks{}, pt, es}, ix, rest, 1n+i, g, e, said, cs, u, tasks(ix, rest, g, q, s, r, e, w, o, i, said, cs, u, sm, wk, b, h))
    case Con{S.Task{+own, S.Hand.left{}, +pt, +es}, +rest} Tuple{_, b} h:
      If.next(S.Task{own, S.Hand.left{}, pt, es}, ix, rest, 1n+i, g, e, said, cs, u, tasks(ix, rest, g, q, s, r, e, w, o, i, said, cs, u, sm, wk, b, h))

# LEMMA
def on(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +o: Nat, +i: Nat, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, +p: U32, +k: U32, +c: U32, +hi: Gc.Le(2n+i, 64n), +sm: Sw.Small(N.Prog.two(g)), +ep: N.Lane.link(u, N.Prog.two(g), 1n+i, G.At.epoch(), e), +wk: If.Works(1n+i, N.Prog.two(g), u), h: N.Others.now.far(ix, N.Turn{g, q, s, r, e, w}, o, a, N.All.tasks(a), cs, u, p, k, c)) -> If.Found(ix, N.All.tasks(a), 1n+i, g, e, S.Said.ids(N.All.said(a)), cs, u):
  match h:
    case (_, (+ta, (_, (_, (_, la))))):
      tasks(ix, N.All.tasks(a), g, q, s, r, e, w, o, i, S.Said.ids(N.All.said(a)), cs, u, sm, wk, ta, If.had(N.Turn{g, q, s, r, e, w}, g, e, o, N.All.tasks(a), S.Said.ids(N.All.said(a)), cs, u, p, k, c, i, hi, sm, ep, wk, la))

# LEMMA
def off(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +o: Nat, +i: Nat, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, +p: U32, +k: U32, +c: U32, +hi: Gc.Le(2n+i, 64n), +sm: Sw.Small(N.Prog.two(g)), +ep: N.Lane.link(u, N.Prog.two(g), 1n+i, G.At.epoch(), e), +wk: If.Works(1n+i, N.Prog.two(g), u), h: N.Others.now.far(None{}, N.Turn{g, q, s, r, e, w}, o, a, S.Tasks.rest(N.All.tasks(a)), cs, u, p, k, c)) -> If.Found(None{}, S.Tasks.rest(N.All.tasks(a)), 1n+i, g, e, S.Said.ids(N.All.said(a)), cs, u):
  match h:
    case ((_, (_, +on)), (+ta, (_, (_, (_, la))))):
      +ts = {N.All.tasks(a) : Ts()}
      tasks(None{}, S.Tasks.rest(ts), g, q, s, r, e, w, o, i, S.Said.ids(N.All.said(a)), cs, u, sm, wk, ta, F.behind(ts, i, F.once.lead(a, on), If.had(N.Turn{g, q, s, r, e, w}, g, e, o, ts, S.Said.ids(N.All.said(a)), cs, u, p, k, c, i, hi, sm, ep, wk, la)))
