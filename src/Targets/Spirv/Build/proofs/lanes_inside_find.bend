# The task that a working lane has
# ================================
#
# A lane that works has the word 17 at 1, or it is the first lane and its place is not parked. LEMMAS `other` (a lane from 1 on) and `first`: then the state has a task of the lane at a call, and the clause of that task is Task.goes (Found).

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

def Ts() -> Data:
  List<&2, S.Task>

def Nats() -> Data:
  List<&2, Nat>

def Found(+ix: Maybe<&2, N.Far>, +ts: Ts(), +l: Nat, +g: N.Prog, +e: U32, +said: Nats(), +cs: S.Cells, +u: Mm.Buffers) -> Data:
  Hp.Ex(Ts(), xs => Hp.Ex(Ts(), ys => Hp.Ex(Maybe<&2, S.Own>, own => Hp.Ex(Ss.Call, c => Hp.Ex(List<&2, S.Entry>, es =>
    Gc.And({ts == Al.Tasks.at(xs, Nc.Runs(l, own, c, es), ys) : Ts()}, N.Task.goes.far(ix, g, e, said, cs, u, Nc.Runs(l, own, c, es))))))))

def Works(+l: Nat, +two: Nat, +u: Mm.Buffers) -> Data:
  N.Lane.link(u, two, l, 17, 1)

# the word 17 has one value
def one(+x: U32, +l: Nat, +two: Nat, +u: Mm.Buffers, +v: Mm.Buffers, -G: Type, +sm: Sw.Small(two), +vw: S.View.of(u, l, two, v), h: Works(l, two, u), a: S.Link.is(v, two, 17, x), +ne: {U32.is_eq(1, x) == False{} : Bool}) -> G:
  match h:
    case Tuple{+z, Tuple{+zw, b}}:
      K.ft(G, Equal.trans(Bool, True{}, U32.is_eq(1, x), False{}, Equal.cong(U32, Bool, y => U32.is_eq(1, y), 1, x, Id.link.one(v, two, 17, 1, x, Ot.link.move(u, l, two, z, v, 17n, 1, sm, {==}, zw, vw, b), a)), ne))

# The task of the lane
# --------------------

def next(+t: S.Task, +ix: Maybe<&2, N.Far>, +rest: Ts(), +l: Nat, +g: N.Prog, +e: U32, +said: Nats(), +cs: S.Cells, +u: Mm.Buffers, h: Found(ix, rest, l, g, e, said, cs, u)) -> Found(ix, Con{t, rest}, l, g, e, said, cs, u):
  match h:
    case Tuple{+xs, Tuple{+ys, Tuple{+own, Tuple{+c, Tuple{+es, Tuple{q, a}}}}}}:
      (Con{t, xs}, (ys, (own, (c, (es, (Equal.cong(Ts(), Ts(), x => Con{t, x}, rest, Al.Tasks.at(xs, Nc.Runs(l, own, c, es), ys), q), a))))))

def goes(+ix: Maybe<&2, N.Far>, +g: N.Prog, +e: U32, +l: Nat, +own: Maybe<&2, S.Own>, pt: S.Point, +es: List<&2, S.Entry>, +rest: Ts(), +said: Nats(), +cs: S.Cells, +u: Mm.Buffers, h: N.Task.goes.far(ix, g, e, said, cs, u, S.Task{own, S.Hand.runs{l}, pt, es})) -> Found(ix, Con{S.Task{own, S.Hand.runs{l}, pt, es}, rest}, l, g, e, said, cs, u):
  match pt h:
    case S.Point.call{+c} h:
      (Nil{}, (rest, (own, (c, (es, ({==}, h))))))
    case S.Point.waits{+a1, +a2, +a3, +a4} h:
      Empty.absurd(Found(ix, Con{S.Task{own, S.Hand.runs{l}, S.Point.waits{a1, a2, a3, a4}, es}, rest}, l, g, e, said, cs, u), h)

def runs(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +l: Nat, own: Maybe<&2, S.Own>, +pt: S.Point, +es: List<&2, S.Entry>, +rest: Ts(), +said: Nats(), +cs: S.Cells, +u: Mm.Buffers, h: N.Task.now.far(ix, N.Turn{g, q, s, r, e, w}, 1n+l, said, cs, u, S.Task{own, S.Hand.runs{l}, pt, es})) -> Found(ix, Con{S.Task{own, S.Hand.runs{l}, pt, es}, rest}, l, g, e, said, cs, u):
  match own h:
    case +own Inl{a}:
      goes(ix, g, e, l, own, pt, es, rest, said, cs, u, a)
    case None{} Inr{Inl{a}}:
      Empty.absurd(Found(ix, Con{S.Task{None{}, S.Hand.runs{l}, pt, es}, rest}, l, g, e, said, cs, u), a)
    case Some{S.Own{+i, +f, +fs}} Inr{Inl{Tuple{Tuple{Tuple{a, _}, _}, _}}}:
      Ta.not.due(Found(ix, Con{S.Task{Some{S.Own{i, f, fs}}, S.Hand.runs{l}, pt, es}, rest}, l, g, e, said, cs, u), l, a)
    case +o1 Inr{Inr{Inl{a}}}:
      Empty.absurd(Found(ix, Con{S.Task{o1, S.Hand.runs{l}, pt, es}, rest}, l, g, e, said, cs, u), a)
    case +o1 Inr{Inr{Inr{Inl{a}}}}:
      Empty.absurd(Found(ix, Con{S.Task{o1, S.Hand.runs{l}, pt, es}, rest}, l, g, e, said, cs, u), a)
    case +o1 Inr{Inr{Inr{Inr{Inl{Tuple{a, _}}}}}}:
      Empty.absurd(Found(ix, Con{S.Task{o1, S.Hand.runs{l}, pt, es}, rest}, l, g, e, said, cs, u), a)
    case None{} Inr{Inr{Inr{Inr{Inr{a}}}}}:
      Empty.absurd(Found(ix, Con{S.Task{None{}, S.Hand.runs{l}, pt, es}, rest}, l, g, e, said, cs, u), a)
    case Some{+o1} Inr{Inr{Inr{Inr{Inr{a}}}}}:
      Empty.absurd(Found(ix, Con{S.Task{Some{o1}, S.Hand.runs{l}, pt, es}, rest}, l, g, e, said, cs, u), a)

# a lane that leaves its task has the word 17 at 4
def leaves.at(+g: N.Prog, +b: U32, +e: U32, +l: Nat, +own: Maybe<&2, S.Own>, pt: S.Point, +es: List<&2, S.Entry>, +said: Nats(), +cs: S.Cells, +u: Mm.Buffers, -G: Type, +sm: Sw.Small(N.Prog.two(g)), k: Works(l, N.Prog.two(g), u), h: N.Task.leaves(g, b, e, said, cs, u, S.Task{own, S.Hand.leaves{l}, pt, es})) -> G:
  match pt h:
    case S.Point.waits{+id, +f, +r, +fs} Tuple{_, Tuple{_, Tuple{+v, Tuple{+vw, Tuple{_, Tuple{_, Tuple{+p, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{+a, _}, _}}}}}}}}}}}}}}}}}:
      one(4, l, N.Prog.two(g), u, v, G, sm, vw, k, a, {==})
    case S.Point.call{+c} x:
      Empty.absurd(G, x)

def leaves(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +l: Nat, own: Maybe<&2, S.Own>, +pt: S.Point, +es: List<&2, S.Entry>, +said: Nats(), +cs: S.Cells, +u: Mm.Buffers, -G: Type, +sm: Sw.Small(N.Prog.two(g)), +k: Works(l, N.Prog.two(g), u), h: N.Task.now.far(ix, N.Turn{g, q, s, r, e, w}, 1n+l, said, cs, u, S.Task{own, S.Hand.leaves{l}, pt, es})) -> G:
  match own h:
    case _ Inl{a}:
      Empty.absurd(G, a)
    case None{} Inr{Inl{a}}:
      Empty.absurd(G, a)
    case Some{S.Own{_, _, _}} Inr{Inl{a}}:
      Empty.absurd(G, a)
    case +own Inr{Inr{Inl{a}}}:
      leaves.at(g, r, e, l, own, pt, es, said, cs, u, G, sm, k, a)
    case +own Inr{Inr{Inr{Inl{a}}}}:
      leaves.at(g, N.Other(r), e, l, own, pt, es, said, cs, u, G, sm, k, a)
    case _ Inr{Inr{Inr{Inr{Inl{Tuple{a, _}}}}}}:
      Empty.absurd(G, a)
    case None{} Inr{Inr{Inr{Inr{Inr{a}}}}}:
      Empty.absurd(G, a)
    case Some{_} Inr{Inr{Inr{Inr{Inr{a}}}}}:
      Empty.absurd(G, a)

# The list
# --------

def runs.if(+ix: Maybe<&2, N.Far>, b: Bool, +k: Nat, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +l: Nat, +own: Maybe<&2, S.Own>, +pt: S.Point, +es: List<&2, S.Entry>, +rest: Ts(), +said: Nats(), +cs: S.Cells, +u: Mm.Buffers, +eb: {Nat.is_eq(l, k) == b : Bool}, a: N.Task.now.far(ix, N.Turn{g, q, s, r, e, w}, 1n+l, said, cs, u, S.Task{own, S.Hand.runs{k}, pt, es}), h: {b || S.Nats.has(S.Tasks.lanes(rest), l) == True{} : Bool}, more: F.Had(rest, l) -> Found(ix, rest, l, g, e, said, cs, u)) ->
  Found(ix, Con{S.Task{own, S.Hand.runs{k}, pt, es}, rest}, l, g, e, said, cs, u):
  match b:
    case True{}:
      %K.eq.nat(l, k, eb) : Found(ix, Con{S.Task{own, S.Hand.runs{_}, pt, es}, rest}, l, g, e, said, cs, u)
      runs(ix, g, q, s, r, e, w, l, own, pt, es, rest, said, cs, u, (%Equal.sym(Nat, l, k, K.eq.nat(l, k, eb)) : N.Task.now.far(ix, N.Turn{g, q, s, r, e, w}, 1n+l, said, cs, u, S.Task{own, S.Hand.runs{_}, pt, es}); a))
    case False{}:
      next(S.Task{own, S.Hand.runs{k}, pt, es}, ix, rest, l, g, e, said, cs, u, more(h))

def leaves.if(+ix: Maybe<&2, N.Far>, b: Bool, +k: Nat, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +l: Nat, +own: Maybe<&2, S.Own>, +pt: S.Point, +es: List<&2, S.Entry>, +rest: Ts(), +said: Nats(), +cs: S.Cells, +u: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +wk: Works(l, N.Prog.two(g), u), +eb: {Nat.is_eq(l, k) == b : Bool}, a: N.Task.now.far(ix, N.Turn{g, q, s, r, e, w}, 1n+l, said, cs, u, S.Task{own, S.Hand.leaves{k}, pt, es}), h: {b || S.Nats.has(S.Tasks.lanes(rest), l) == True{} : Bool}, more: F.Had(rest, l) -> Found(ix, rest, l, g, e, said, cs, u)) ->
  Found(ix, Con{S.Task{own, S.Hand.leaves{k}, pt, es}, rest}, l, g, e, said, cs, u):
  match b:
    case True{}:
      leaves(ix, g, q, s, r, e, w, l, own, pt, es, said, cs, u, Found(ix, Con{S.Task{own, S.Hand.leaves{k}, pt, es}, rest}, l, g, e, said, cs, u), sm, wk, (%Equal.sym(Nat, l, k, K.eq.nat(l, k, eb)) : N.Task.now.far(ix, N.Turn{g, q, s, r, e, w}, 1n+l, said, cs, u, S.Task{own, S.Hand.leaves{_}, pt, es}); a))
    case False{}:
      next(S.Task{own, S.Hand.leaves{k}, pt, es}, ix, rest, l, g, e, said, cs, u, more(h))

def tasks(+ix: Maybe<&2, N.Far>, ts: Ts(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +l: Nat, +said: Nats(), +cs: S.Cells, +u: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +wk: Works(l, N.Prog.two(g), u), a: N.Tasks.now.far(ix, ts, N.Turn{g, q, s, r, e, w}, 1n+l, said, cs, u), h: F.Had(ts, l)) -> Found(ix, ts, l, g, e, said, cs, u):
  match ts a h:
    case Nil{} _ h:
      K.ff(Found(ix, Nil{}, l, g, e, said, cs, u), h)
    case Con{S.Task{+own, S.Hand.runs{+k}, +pt, +es}, +rest} Tuple{a, +b} h:
      runs.if(ix, Nat.is_eq(l, k), k, g, q, s, r, e, w, l, own, pt, es, rest, said, cs, u, {==}, a, h, h => tasks(ix, rest, g, q, s, r, e, w, l, said, cs, u, sm, wk, b, h))
    case Con{S.Task{+own, S.Hand.leaves{+k}, +pt, +es}, +rest} Tuple{a, +b} h:
      leaves.if(ix, Nat.is_eq(l, k), k, g, q, s, r, e, w, l, own, pt, es, rest, said, cs, u, sm, wk, {==}, a, h, h => tasks(ix, rest, g, q, s, r, e, w, l, said, cs, u, sm, wk, b, h))
    case Con{S.Task{+own, S.Hand.parks{}, +pt, +es}, +rest} Tuple{_, b} h:
      next(S.Task{own, S.Hand.parks{}, pt, es}, ix, rest, l, g, e, said, cs, u, tasks(ix, rest, g, q, s, r, e, w, l, said, cs, u, sm, wk, b, h))
    case Con{S.Task{+own, S.Hand.left{}, +pt, +es}, +rest} Tuple{_, b} h:
      next(S.Task{own, S.Hand.left{}, pt, es}, ix, rest, l, g, e, said, cs, u, tasks(ix, rest, g, q, s, r, e, w, l, said, cs, u, sm, wk, b, h))

# A lane from 1 on
# ----------------

def free(+l: Nat, +two: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +bs: Mm.Buffers, +ns: List<&2, Gc.Spot>, +owns: Nats(), +wants: Nats(), +said: Nats(), -G: Type, +sm: Sw.Small(two), +vw: S.View.of(u, l, two, v), +wk: Works(l, two, u), h: N.Lane.free(two, v, bs, ns, owns, wants, said)) -> G:
  match h:
    case Inl{Tuple{+a, _}}:
      one(0, l, two, u, v, G, sm, vw, wk, a, {==})
    case Inr{Tuple{+a, _}}:
      one(4, l, two, u, v, G, sm, vw, wk, a, {==})

def lane(+t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +ts: Ts(), +said: Nats(), +cs: S.Cells, +u: Mm.Buffers, +p: U32, +k: U32, +c: U32, +i: Nat, +sm: Sw.Small(N.Prog.two(g)), +wk: Works(1n+i, N.Prog.two(g), u), h: Ot.Now(t, g, e, o, ts, said, cs, u, p, k, c, i)) -> F.Had(ts, 1n+i):
  match h:
    case Tuple{+v, Tuple{+vw, Tuple{_, Tuple{_, Tuple{_, Tuple{Inl{a}, _}}}}}}:
      a
    case Tuple{+v, Tuple{+vw, Tuple{_, Tuple{_, Tuple{_, Tuple{Inr{a}, _}}}}}}:
      free(1n+i, N.Prog.two(g), u, v, u, N.Cells.notes(cs), S.Tasks.owns(ts), S.Tasks.wants(ts), said, F.Had(ts, 1n+i), sm, vw, wk, a)

# LEMMA had
def had(+t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +ts: Ts(), +said: Nats(), +cs: S.Cells, +u: Mm.Buffers, +p: U32, +k: U32, +c: U32, +i: Nat, +hi: Gc.Le(2n+i, 64n), +sm: Sw.Small(N.Prog.two(g)), +ep: N.Lane.link(u, N.Prog.two(g), 1n+i, G.At.epoch(), e), +wk: Works(1n+i, N.Prog.two(g), u), la: N.Lanes.now(63n, t, g, e, o, ts, said, cs, u, p, k, c)) -> F.Had(ts, 1n+i):
  lane(t, g, e, o, ts, said, cs, u, p, k, c, i, sm, wk, Ot.now.of(t, g, e, o, ts, said, cs, u, p, k, c, i, sm, Ot.at(63n, i, t, g, e, o, ts, said, cs, u, p, k, c, K.le.lt(i, 63n, hi), la), ep))

# LEMMA on
def on(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +i: Nat, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, +p: U32, +k: U32, +c: U32, +hi: Gc.Le(2n+i, 64n), +sm: Sw.Small(N.Prog.two(g)), +ep: N.Lane.link(u, N.Prog.two(g), 1n+i, G.At.epoch(), e), +wk: Works(1n+i, N.Prog.two(g), u), h: N.Others.now.far(ix, N.Turn{g, q, s, r, e, w}, 2n+i, a, N.All.tasks(a), cs, u, p, k, c)) -> Found(ix, N.All.tasks(a), 1n+i, g, e, S.Said.ids(N.All.said(a)), cs, u):
  match h:
    case (_, (+ta, (_, (_, (_, la))))):
      tasks(ix, N.All.tasks(a), g, q, s, r, e, w, 1n+i, S.Said.ids(N.All.said(a)), cs, u, sm, wk, ta, had(N.Turn{g, q, s, r, e, w}, g, e, 2n+i, N.All.tasks(a), S.Said.ids(N.All.said(a)), cs, u, p, k, c, i, hi, sm, ep, wk, la))

# LEMMA off
def off(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +i: Nat, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, +p: U32, +k: U32, +c: U32, +hi: Gc.Le(2n+i, 64n), +sm: Sw.Small(N.Prog.two(g)), +ep: N.Lane.link(u, N.Prog.two(g), 1n+i, G.At.epoch(), e), +wk: Works(1n+i, N.Prog.two(g), u), h: N.Others.now.far(None{}, N.Turn{g, q, s, r, e, w}, 2n+i, a, S.Tasks.rest(N.All.tasks(a)), cs, u, p, k, c)) -> Found(None{}, S.Tasks.rest(N.All.tasks(a)), 1n+i, g, e, S.Said.ids(N.All.said(a)), cs, u):
  match h:
    case ((_, (_, +on)), (+ta, (_, (_, (_, la))))):
      +ts = {N.All.tasks(a) : Ts()}
      tasks(None{}, S.Tasks.rest(ts), g, q, s, r, e, w, 1n+i, S.Said.ids(N.All.said(a)), cs, u, sm, wk, ta, F.behind(ts, i, F.once.lead(a, on), had(N.Turn{g, q, s, r, e, w}, g, e, 2n+i, ts, S.Said.ids(N.All.said(a)), cs, u, p, k, c, i, hi, sm, ep, wk, la)))

# LEMMA stop. In a stop only the first lane works
def stop(+t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +cs: S.Cells, +u: Mm.Buffers, +p: U32, +k: U32, +c: U32, +i: Nat, -G: Type, +hi: Gc.Le(2n+i, 64n), +sm: Sw.Small(N.Prog.two(g)), +ep: N.Lane.link(u, N.Prog.two(g), 1n+i, G.At.epoch(), e), +wk: Works(1n+i, N.Prog.two(g), u), la: N.Lanes.now(63n, t, g, e, o, Nil{}, Nil{}, cs, u, p, k, c)) -> G:
  K.ff(G, had(t, g, e, o, Nil{}, Nil{}, cs, u, p, k, c, i, hi, sm, ep, wk, la))

# The first lane
# --------------

def Mu() -> Data:
  Maybe<&2, U32>

# its place is not parked, or it works for an offer
def Free(+two: Nat, +u: Mm.Buffers) -> Data:
  Gc.Alt(S.Link.is(u, two, G.At.park(), 0), S.Link.is(u, two, 17, 1))

def parks(+g: N.Prog, +u: Mm.Buffers, +es: List<&2, S.Entry>, own: Maybe<&2, S.Own>, pt: S.Point, +said: Nats(), +cs: S.Cells, -G: Type, +sm: Sw.Small(N.Prog.two(g)), +so: Id.Notes.some(N.Cells.notes(cs)), +z: S.Link.is(u, N.Prog.two(g), G.At.park(), 0), h: N.Task.parks(g, said, cs, u, S.Task{own, S.Hand.parks{}, pt, es})) -> G:
  match own pt h:
    case None{} S.Point.waits{+id, +o, +r, +fs} Tuple{_, Tuple{_, Tuple{+v, Tuple{+vw, Tuple{+p, Tuple{_, Tuple{+a, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+pk, Tuple{_, Tuple{Tuple{+hs, _}, _}}}}}}}}}}}}}}}:
      +two = {N.Prog.two(g) : Nat}
      +e0 = {Id.link.one(v, two, G.At.park(), S.Bytes(a), 0, pk, Ro.link.in(u, two, v, U32.to_nat(G.At.park()), 0, sm, {==}, vw, z)) : {S.Bytes(a) == 0 : U32}}
      K.ft(G, Equal.trans(Bool, True{}, U32.is_eq(S.Bytes(a), 0), False{}, (%Equal.sym(U32, S.Bytes(a), 0, e0) : {True{} == U32.is_eq(_, 0) : Bool}; {==}), Id.some.of(N.Cells.notes(cs), a, Nat.add(24n, two), so, hs)))
    case None{} S.Point.call{_} h:
      Empty.absurd(G, h)
    case Some{_} _ h:
      Empty.absurd(G, h)

# the program is at the head
def head(+ix: Maybe<&2, N.Far>, ts: Ts(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +said: Nats(), +cs: S.Cells, +u: Mm.Buffers, +sm: Sw.Small(N.Prog.two(g)), +so: Id.Notes.some(N.Cells.notes(cs)), +z: S.Link.is(u, N.Prog.two(g), G.At.park(), 0), le: S.Tasks.lead(ts), a: N.Tasks.now.far(ix, ts, N.Turn{g, q, s, r, e, w}, 1n, said, cs, u)) -> Found(ix, ts, 0n, g, e, said, cs, u):
  match ts le a:
    case Nil{} le _:
      Empty.absurd(Found(ix, Nil{}, 0n, g, e, said, cs, u), le)
    case Con{S.Task{None{}, S.Hand.runs{+k}, +pt, +es}, +rest} +le Tuple{a, _}:
      %Equal.sym(Nat, k, 0n, le) : Found(ix, Con{S.Task{None{}, S.Hand.runs{_}, pt, es}, rest}, 0n, g, e, said, cs, u)
      runs(ix, g, q, s, r, e, w, 0n, None{}, pt, es, rest, said, cs, u, (%le : N.Task.now.far(ix, N.Turn{g, q, s, r, e, w}, 1n, said, cs, u, S.Task{None{}, S.Hand.runs{_}, pt, es}); a))
    case Con{S.Task{None{}, S.Hand.parks{}, +pt, +es}, +rest} _ Tuple{a, _}:
      parks(g, u, es, None{}, pt, said, cs, Found(ix, Con{S.Task{None{}, S.Hand.parks{}, pt, es}, rest}, 0n, g, e, said, cs, u), sm, so, z, Pk.only(ix, g, q, s, r, e, w, 1n, said, cs, u, None{}, pt, es, a))
    case Con{S.Task{None{}, S.Hand.leaves{+k}, +pt, +es}, +rest} le _:
      Empty.absurd(Found(ix, Con{S.Task{None{}, S.Hand.leaves{k}, pt, es}, rest}, 0n, g, e, said, cs, u), le)
    case Con{S.Task{None{}, S.Hand.left{}, +pt, +es}, +rest} le _:
      Empty.absurd(Found(ix, Con{S.Task{None{}, S.Hand.left{}, pt, es}, rest}, 0n, g, e, said, cs, u), le)
    case Con{S.Task{Some{+y}, +k, +pt, +es}, +rest} le _:
      Empty.absurd(Found(ix, Con{S.Task{Some{y}, k, pt, es}, rest}, 0n, g, e, said, cs, u), le)

def zero.link(+two: Nat, +u: Mm.Buffers, +sm: Sw.Small(two), vs: Ro.View(two, u), +h: S.Link.is(u, two, 17, 1)) -> Works(0n, two, u):
  match vs:
    case Tuple{+v, +vw}:
      (v, (vw, Ro.link.in(u, two, v, 17n, 1, sm, {==}, vw, h)))

def idle(+g: N.Prog, +ts: Ts(), +cs: S.Cells, +u: Mm.Buffers, +k: S.Link.is(u, N.Prog.two(g), 17, 1), h: N.Root.idle(g, ts, cs, u)) -> F.Had(ts, 0n):
  match h:
    case Inl{a}:
      a
    case Inr{Tuple{Tuple{+a, _}, _}}:
      K.ff(F.Had(ts, 0n), Equal.cong(U32, Bool, x => U32.is_eq(x, 1), 0, 1, Id.link.one(u, N.Prog.two(g), 17, 0, 1, a, k)))

# LEMMA
def first(+ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +a: S.All, +cs: S.Cells, +u: Mm.Buffers, +p: U32, +k: U32, +c: U32, +sm: Sw.Small(N.Prog.two(g)), vs: Ro.View(N.Prog.two(g), u), +so: Id.Notes.some(N.Cells.notes(cs)), fr: Free(N.Prog.two(g), u), i: N.Root.idle(g, N.All.tasks(a), cs, u), h: N.Others.now.far(ix, N.Turn{g, q, s, r, e, w}, 1n, a, N.All.tasks(a), cs, u, p, k, c)) -> Found(ix, N.All.tasks(a), 0n, g, e, S.Said.ids(N.All.said(a)), cs, u):
  match fr h:
    case Inl{+z} Tuple{Tuple{_, Tuple{_, +on}}, Tuple{ta, _}}:
      head(ix, N.All.tasks(a), g, q, s, r, e, w, S.Said.ids(N.All.said(a)), cs, u, sm, so, z, F.once.lead(a, on), ta)
    case Inr{+k1} Tuple{_, Tuple{ta, _}}:
      tasks(ix, N.All.tasks(a), g, q, s, r, e, w, 0n, S.Said.ids(N.All.said(a)), cs, u, sm, zero.link(N.Prog.two(g), u, sm, vs, k1), ta, idle(g, N.All.tasks(a), cs, u, k1, i))
