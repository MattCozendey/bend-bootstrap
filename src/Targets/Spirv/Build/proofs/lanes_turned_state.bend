# A task that the lane l leaves waits for anybody: the state
# ==========================================================
#
# a: what the lanes stand for before the lane l gave its offer up, b: after it (Tasks of ./lanes_turned.bend). Only the task in the hand of the lane l is different. LEMMA turned: when all that is not of the lane l holds with the tasks of
# a, and the task holds as one that waits for anybody, and what is of the lane l holds with b, then the state holds with b. There are many lanes, as somebody works for an offer. LEMMA turned.off: the same, when the first lane has begun an
# epoch.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Machine/group.bend as G
import ../../Model/shared/memory.bend as Mm
import ./lanes_fewer.bend as Fw
import ./lanes_fewer_state.bend as Fs
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re
import ./lanes_rest_boards.bend as Bo
import ./lanes_rest_others.bend as Ot
import ./lanes_rest_whole.bend as Wh
import ./lanes_state.bend as S
import ./lanes_turned.bend as T

def No(b: Bool) -> Data:
  {b == False{} : Bool}

# The task of another lane
# ------------------------

def keep.if(b: Bool, +l: Nat, +j: Nat, +k: Nat, +own: Maybe<&2, S.Own>, +p: S.Point, +es: List<&2, S.Entry>, +e: {Nat.is_eq(l, k) == b : Bool}, +ne: No(Nat.is_eq(j, l)), +o: {[k] == [j] : List<&2, Nat>}) -> {S.Task{own, T.Hand.if(b, k), p, es} == S.Task{own, S.Hand.leaves{k}, p, es} : S.Task}:
  match b:
    case True{}:
      +f = {Equal.cong(List<&2, Nat>, Nat, x => Wh.first(x), [k], [j], o) : {k == j : Nat}}
      K.ft({S.Task{own, S.Hand.left{}, p, es} == S.Task{own, S.Hand.leaves{k}, p, es} : S.Task}, (%ne : {True{} == _ : Bool}; Equal.sym(Bool, Nat.is_eq(j, l), True{}, (%f : {Nat.is_eq(_, l) == True{} : Bool}; (%K.eq.nat(l, k, e) : {Nat.is_eq(_, l) == True{} : Bool}; K.eq.refl(l))))))
    case False{}:
      {==}

# the lane j has the task u, so nothing happens to it
def keep(u: S.Task, +l: Nat, +j: Nat, +ne: No(Nat.is_eq(j, l)), +o: {S.Tasks.lanes([u]) == [j] : List<&2, Nat>}) -> {T.Task(l, u) == u : S.Task}:
  match u o:
    case S.Task{_, S.Hand.runs{_}, _, _} _:
      {==}
    case S.Task{_, S.Hand.parks{}, _, _} _:
      {==}
    case S.Task{+own, S.Hand.leaves{+k}, +p, +es} +o:
      keep.if(Nat.is_eq(l, k), l, j, k, own, p, es, {==}, ne, o)
    case S.Task{_, S.Hand.left{}, _, _} _:
      {==}

def in.of(ts: T.Ts(), +l: Nat, +u: S.Task, h: N.Task.in(ts, u)) -> N.Task.in(T.Tasks(l, ts), T.Task(l, u)):
  match ts h:
    case Nil{} no:
      Empty.absurd(N.Task.in(T.Tasks(l, Nil{}), T.Task(l, u)), no)
    case Con{+x, +rest} Inl{e}:
      Inl{Equal.cong(S.Task, S.Task, z => T.Task(l, z), x, u, e)}
    case Con{+x, +rest} Inr{y}:
      Inr{in.of(rest, l, u, y)}

def in.new(+ts: T.Ts(), +l: Nat, +j: Nat, +u: S.Task, +ne: No(Nat.is_eq(j, l)), +o: {S.Tasks.lanes([u]) == [j] : List<&2, Nat>}, h: N.Task.in(ts, u)) -> N.Task.in(T.Tasks(l, ts), u):
  %keep(u, l, j, ne, o) : N.Task.in(T.Tasks(l, ts), _)
  in.of(ts, l, u, h)

# All tasks
# ---------

# the tasks that the lane l leaves hold as such that wait for anybody
def Own(ts: T.Ts(), +i: Fs.Far(), +l: Nat, +t: N.Turn, +o: Nat, +said: Re.Nats(), +cs: S.Cells, +bs: Mm.Buffers) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{S.Task{+own, S.Hand.leaves{+k}, +p, +es}, rest}:
      Gc.And(Gc.Alt(No(Nat.is_eq(l, k)), N.Task.now.far(i, t, o, said, cs, bs, S.Task{own, S.Hand.left{}, p, es})), Own(rest, i, l, t, o, said, cs, bs))
    case Con{_, rest}:
      Own(rest, i, l, t, o, said, cs, bs)

def own.none(ts: T.Ts(), +i: Fs.Far(), +l: Nat, +t: N.Turn, +o: Nat, +said: Re.Nats(), +cs: S.Cells, +bs: Mm.Buffers, +h: S.Yes(Bool.not(T.Busy(ts, l)))) -> Own(ts, i, l, t, o, said, cs, bs):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{S.Task{_, S.Hand.runs{+k}, _, _}, +rest} +h:
      own.none(rest, i, l, t, o, said, cs, bs, T.not.rest(Nat.is_eq(l, k), T.Busy(rest, l), h))
    case Con{S.Task{_, S.Hand.leaves{+k}, _, _}, +rest} +h:
      (Inl{T.not.or(Nat.is_eq(l, k), T.Busy(rest, l), h)}, own.none(rest, i, l, t, o, said, cs, bs, T.not.rest(Nat.is_eq(l, k), T.Busy(rest, l), h)))
    case Con{S.Task{_, S.Hand.parks{}, _, _}, +rest} +h:
      own.none(rest, i, l, t, o, said, cs, bs, h)
    case Con{S.Task{_, S.Hand.left{}, _, _}, +rest} +h:
      own.none(rest, i, l, t, o, said, cs, bs, h)

def own.here(+u: S.Task, +rest: T.Ts(), +i: Fs.Far(), +l: Nat, +t: N.Turn, +o: Nat, +said: Re.Nats(), +cs: S.Cells, +bs: Mm.Buffers, +ow: Maybe<&2, S.Own>, +p: S.Point, +es: List<&2, S.Entry>, +e: {u == T.Leaves(ow, l, p, es) : S.Task}, +n: S.Yes(S.Nats.once(S.Tasks.lanes(Con{u, rest}))), x: N.Task.now.far(i, t, o, said, cs, bs, S.Task{ow, S.Hand.left{}, p, es})) -> Own(Con{u, rest}, i, l, t, o, said, cs, bs):
  %Equal.sym(S.Task, u, T.Leaves(ow, l, p, es), e) : Own(Con{_, rest}, i, l, t, o, said, cs, bs)
  (Inr{x}, own.none(rest, i, l, t, o, said, cs, bs, T.and.left(Bool.not(T.Busy(rest, l)), S.Nats.once(S.Tasks.lanes(rest)), (%e : S.Yes(S.Nats.once(S.Tasks.lanes(Con{_, rest}))); n))))

# LEMMA: there is one such task, so its clause is enough
def own.one(ts: T.Ts(), +i: Fs.Far(), +l: Nat, +t: N.Turn, +o: Nat, +said: Re.Nats(), +cs: S.Cells, +bs: Mm.Buffers, +ow: Maybe<&2, S.Own>, +p: S.Point, +es: List<&2, S.Entry>, +n: S.Yes(S.Nats.once(S.Tasks.lanes(ts))), h: N.Task.in(ts, T.Leaves(ow, l, p, es)), x: N.Task.now.far(i, t, o, said, cs, bs, S.Task{ow, S.Hand.left{}, p, es})) -> Own(ts, i, l, t, o, said, cs, bs):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{+u, +rest} Inl{+e}:
      own.here(u, rest, i, l, t, o, said, cs, bs, ow, p, es, e, n, x)
    case Con{S.Task{_, S.Hand.runs{+k}, _, _}, +rest} Inr{+y}:
      own.one(rest, i, l, t, o, said, cs, bs, ow, p, es, T.and.right(Bool.not(T.Busy(rest, k)), S.Nats.once(S.Tasks.lanes(rest)), n), y, x)
    case Con{S.Task{_, S.Hand.leaves{+k}, _, _}, +rest} Inr{+y}:
      (Inl{T.other(k, l, S.Tasks.lanes(rest), T.has(rest, l, ow, p, es, y), T.and.left(Bool.not(T.Busy(rest, k)), S.Nats.once(S.Tasks.lanes(rest)), n))}, own.one(rest, i, l, t, o, said, cs, bs, ow, p, es, T.and.right(Bool.not(T.Busy(rest, k)), S.Nats.once(S.Tasks.lanes(rest)), n), y, x))
    case Con{S.Task{_, S.Hand.parks{}, _, _}, +rest} Inr{+y}:
      own.one(rest, i, l, t, o, said, cs, bs, ow, p, es, n, y, x)
    case Con{S.Task{_, S.Hand.left{}, _, _}, +rest} Inr{+y}:
      own.one(rest, i, l, t, o, said, cs, bs, ow, p, es, n, y, x)

def tasks.runs(b: Bool, +i: Fs.Far(), +k: Nat, +own: Maybe<&2, S.Own>, +p: S.Point, +es: List<&2, S.Entry>, +less: T.Ts(), +t: N.Turn, +o: Nat, +said: Re.Nats(), +cs: S.Cells, +bs: Mm.Buffers, +e: No(b), h: N.Tasks.now.far(i, Bool.pick(T.Ts(), Bool.not(Bool.or(b, False{})), Con{S.Task{own, S.Hand.runs{k}, p, es}, less}, less), t, o, said, cs, bs)) ->
  Gc.And(N.Task.now.far(i, t, o, said, cs, bs, S.Task{own, S.Hand.runs{k}, p, es}), N.Tasks.now.far(i, less, t, o, said, cs, bs)):
  match b h:
    case True{} _:
      K.ft(Gc.And(N.Task.now.far(i, t, o, said, cs, bs, S.Task{own, S.Hand.runs{k}, p, es}), N.Tasks.now.far(i, less, t, o, said, cs, bs)), e)
    case False{} h:
      h

def tasks.leaves(b: Bool, +i: Fs.Far(), +k: Nat, +own: Maybe<&2, S.Own>, +p: S.Point, +es: List<&2, S.Entry>, +less: T.Ts(), +t: N.Turn, +o: Nat, +said: Re.Nats(), +cs: S.Cells, +bs: Mm.Buffers, x: Gc.Alt(No(b), N.Task.now.far(i, t, o, said, cs, bs, S.Task{own, S.Hand.left{}, p, es})), h: N.Tasks.now.far(i, Bool.pick(T.Ts(), Bool.not(Bool.or(b, False{})), Con{S.Task{own, S.Hand.leaves{k}, p, es}, less}, less), t, o, said, cs, bs)) ->
  Gc.And(N.Task.now.far(i, t, o, said, cs, bs, S.Task{own, T.Hand.if(b, k), p, es}), N.Tasks.now.far(i, less, t, o, said, cs, bs)):
  match b x h:
    case False{} _ h:
      h
    case True{} Inl{e} _:
      K.ft(Gc.And(N.Task.now.far(i, t, o, said, cs, bs, S.Task{own, S.Hand.left{}, p, es}), N.Tasks.now.far(i, less, t, o, said, cs, bs)), e)
    case True{} Inr{x} h:
      (x, h)

def tasks.con(+i: Fs.Far(), +x: S.Task, +less: T.Ts(), +rest: T.Ts(), +t: N.Turn, +o: Nat, +said: Re.Nats(), +cs: S.Cells, +bs: Mm.Buffers, ih: N.Tasks.now.far(i, less, t, o, said, cs, bs) -> N.Tasks.now.far(i, rest, t, o, said, cs, bs), h: Gc.And(N.Task.now.far(i, t, o, said, cs, bs, x), N.Tasks.now.far(i, less, t, o, said, cs, bs))) ->
  N.Tasks.now.far(i, Con{x, rest}, t, o, said, cs, bs):
  match h:
    case Tuple{a, b}:
      (a, ih(b))

# LEMMA
def tasks(ts: T.Ts(), +i: Fs.Far(), +k: Nat, +t: N.Turn, +o: Nat, +said: Re.Nats(), +cs: S.Cells, +bs: Mm.Buffers, on: T.Only(ts, 1n+k), own: Own(ts, i, 1n+k, t, o, said, cs, bs), h: N.Tasks.now.far(i, Re.Tasks.but(ts, 1n+k), t, o, said, cs, bs)) -> N.Tasks.now.far(i, T.Tasks(1n+k, ts), t, o, said, cs, bs):
  match ts on own h:
    case Nil{} _ _ _:
      Unit{}
    case Con{S.Task{+ow, S.Hand.runs{+j}, +p, +es}, +rest} Tuple{a, r} ot h:
      tasks.con(i, S.Task{ow, S.Hand.runs{j}, p, es}, Re.Tasks.but(rest, 1n+k), T.Tasks(1n+k, rest), t, o, said, cs, bs, y => tasks(rest, i, k, t, o, said, cs, bs, r, ot, y), tasks.runs(Nat.is_eq(1n+k, j), i, j, ow, p, es, Re.Tasks.but(rest, 1n+k), t, o, said, cs, bs, a, h))
    case Con{S.Task{+ow, S.Hand.leaves{+j}, +p, +es}, +rest} r Tuple{x, ot} h:
      tasks.con(i, S.Task{ow, T.Hand.if(Nat.is_eq(1n+k, j), j), p, es}, Re.Tasks.but(rest, 1n+k), T.Tasks(1n+k, rest), t, o, said, cs, bs, y => tasks(rest, i, k, t, o, said, cs, bs, r, ot, y), tasks.leaves(Nat.is_eq(1n+k, j), i, j, ow, p, es, Re.Tasks.but(rest, 1n+k), t, o, said, cs, bs, x, h))
    case Con{S.Task{+ow, S.Hand.parks{}, +p, +es}, +rest} r ot h:
      tasks.con(i, S.Task{ow, S.Hand.parks{}, p, es}, Re.Tasks.but(rest, 1n+k), T.Tasks(1n+k, rest), t, o, said, cs, bs, y => tasks(rest, i, k, t, o, said, cs, bs, r, ot, y), h)
    case Con{S.Task{+ow, S.Hand.left{}, +p, +es}, +rest} r ot h:
      tasks.con(i, S.Task{ow, S.Hand.left{}, p, es}, Re.Tasks.but(rest, 1n+k), T.Tasks(1n+k, rest), t, o, said, cs, bs, y => tasks(rest, i, k, t, o, said, cs, bs, r, ot, y), h)

# What another lane says
# ----------------------

def few(+ts: T.Ts(), +l: Nat) -> Fw.Few(ts, T.Tasks(l, ts)):
  ((%T.owns(ts, l) : Fw.Fewer(_, S.Tasks.owns(ts)); Fw.self(S.Tasks.owns(ts))), ((%T.wants(ts, l) : Fw.Fewer(_, S.Tasks.wants(ts)); Fw.self(S.Tasks.wants(ts))), (%T.open(ts, l) : Fw.Fewer(_, N.Tasks.open(ts)); Fw.self(N.Tasks.open(ts)))))

def fewer(+ts: T.Ts(), +l: Nat, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>) -> Fw.Fewer(N.Numbers(S.All{T.Tasks(l, ts), ss, ck}), N.Numbers(S.All{ts, ss, ck})):
  %T.owns(ts, l) : Fw.Fewer(List.append(&2, Nat, _, List.append(&2, Nat, S.Tasks.wants(T.Tasks(l, ts)), S.Said.ids(ss))), N.Numbers(S.All{ts, ss, ck}))
  %T.wants(ts, l) : Fw.Fewer(List.append(&2, Nat, S.Tasks.owns(ts), List.append(&2, Nat, _, S.Said.ids(ss))), N.Numbers(S.All{ts, ss, ck}))
  Fw.self(N.Numbers(S.All{ts, ss, ck}))

def own.lane(+ts: Re.Tasks(), +l: Nat, +i: Nat, +ne: No(Nat.is_eq(1n+i, l)), +f: Fw.Few(ts, T.Tasks(l, ts)), +t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +said: Re.Nats(), +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +n: U32, +c: U32, h: Re.Own.lane(t, g, e, o, ts, said, cs, bs, p, n, c, i)) -> Re.Own.lane(t, g, e, o, T.Tasks(l, ts), said, cs, bs, p, n, c, i):
  match h:
    case Tuple{+v, Tuple{a, Inl{b}}}:
      (v, (a, Inl{b}))
    case Tuple{+v, Tuple{a, Inr{Tuple{b, d}}}}:
      (v, (a, Inr{(b, Fw.lane(t, g, e, o, ts, T.Tasks(l, ts), said, cs, bs, v, p, n, c, i, f, T.busy(ts, l, 1n+i, ne), d))}))

def lane.if(b: Bool, +ts: Re.Tasks(), +l: Nat, +i: Nat, +q: {Nat.is_eq(1n+i, l) == b : Bool}, +f: Fw.Few(ts, T.Tasks(l, ts)), +t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +said: Re.Nats(), +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +n: U32, +c: U32, h: Gc.Alt({1n+i == l : Nat}, Re.Own.lane(t, g, e, o, ts, said, cs, bs, p, n, c, i))) ->
  Gc.Alt({1n+i == l : Nat}, Re.Own.lane(t, g, e, o, T.Tasks(l, ts), said, cs, bs, p, n, c, i)):
  match b h:
    case True{} _:
      Inl{K.eq.nat(1n+i, l, q)}
    case False{} Inl{x}:
      Inl{x}
    case False{} Inr{x}:
      Inr{own.lane(ts, l, i, q, f, t, g, e, o, said, cs, bs, p, n, c, x)}

def lanes(k: Nat, +ts: Re.Tasks(), +l: Nat, +f: Fw.Few(ts, T.Tasks(l, ts)), +t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +said: Re.Nats(), +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +n: U32, +c: U32, h: Re.Lanes.but(k, l, t, g, e, o, ts, said, cs, bs, p, n, c)) -> Re.Lanes.but(k, l, t, g, e, o, T.Tasks(l, ts), said, cs, bs, p, n, c):
  match k h:
    case 0n _:
      Unit{}
    case 1n++i Tuple{a, r}:
      (lane.if(Nat.is_eq(1n+i, l), ts, l, i, {==}, f, t, g, e, o, said, cs, bs, p, n, c, a), lanes(i, ts, l, f, t, g, e, o, said, cs, bs, p, n, c, r))

# What the lanes after l read
# ---------------------------

def reads(n: Nat, +o: Nat, +ts: Re.Tasks(), +l: Nat, +ho: Gc.Le(1n+l, o), +ts0: Re.Tasks(), h: N.Offers.same(n, o, ts0, ts)) -> N.Offers.same(n, o, ts0, T.Tasks(l, ts)):
  match n h:
    case 0n _:
      Unit{}
    case 1n+k Tuple{a, b}:
      (Equal.trans(T.Ns(), S.Tasks.offers(ts0, o), S.Tasks.offers(ts, o), S.Tasks.offers(T.Tasks(l, ts), o), a, T.offers(ts, l, o)), reads(k, 1n+o, ts, l, K.le.succ(1n+l, o, ho), ts0, b))

def read(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +ts: Re.Tasks(), +bs: Mm.Buffers, h: N.Read.now(N.Turn{g, q, s, r, e, wd}, 1n+l, w0, ts, bs)) -> N.Read.now(N.Turn{g, q, s, r, e, wd}, 1n+l, w0, T.Tasks(l, ts), bs):
  match h:
    case Tuple{a, Tuple{f, Tuple{+ts0, Tuple{b, c}}}}:
      (a, (f, (ts0, (b, reads(Nat.sub(wd, 1n+l), 1n+l, ts, l, K.le.refl(1n+l), ts0, c)))))

def taker(+t: N.Turn, +o: Nat, +cs: S.Cells, +bs: Mm.Buffers, +xs: List<&2, U32>, +ts: Re.Tasks(), +l: Nat, +j: Nat, +ne: No(Nat.is_eq(j, l)), h: N.Taker.now(t, o, cs, bs, xs, ts, j)) -> N.Taker.now(t, o, cs, bs, xs, T.Tasks(l, ts), j):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Inl{a}}:
      Inr{Inl{a}}
    case Inr{Inr{Tuple{+u, Tuple{a, Tuple{+b, c}}}}}:
      Inr{Inr{(u, (in.new(ts, l, j, u, ne, b, a), (b, c)))}}

def takers(n: Nat, +j: Nat, +t: N.Turn, +o: Nat, +cs: S.Cells, +bs: Mm.Buffers, +xs: List<&2, U32>, +ts: Re.Tasks(), +l: Nat, +hj: Gc.Le(1n+l, j), h: N.Takers.now(n, j, t, o, cs, bs, xs, ts)) -> N.Takers.now(n, j, t, o, cs, bs, xs, T.Tasks(l, ts)):
  match n h:
    case 0n _:
      Unit{}
    case 1n+k Tuple{a, b}:
      (taker(t, o, cs, bs, xs, ts, l, j, Wh.after(l, j, hj), a), takers(k, 1n+j, t, o, cs, bs, xs, ts, l, K.le.succ(1n+l, j, hj), b))

def deal(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +l: Nat, +w0: Nat, +ts: Re.Tasks(), +cs: S.Cells, +bs: Mm.Buffers, h: N.Deal.now(N.Turn{g, q, s, r, e, wd}, 1n+l, w0, ts, cs, bs)) -> N.Deal.now(N.Turn{g, q, s, r, e, wd}, 1n+l, w0, T.Tasks(l, ts), cs, bs):
  match h:
    case Tuple{+xs, Tuple{a, Tuple{b, c}}}:
      (xs, (a, (b, takers(Nat.sub(wd, 1n+l), 1n+l, N.Turn{g, q, s, r, e, wd}, 1n+l, cs, bs, xs, ts, l, K.le.refl(1n+l), c))))

# The boards, and the first lane
# ------------------------------

def board(+ts: Re.Tasks(), +l: Nat, +j: Nat, +ne: No(Nat.is_eq(j, l)), +bs: Mm.Buffers, +two: Nat, +r: U32, +e: U32, h: N.Board.now(bs, two, r, e, ts, j)) -> N.Board.now(bs, two, r, e, T.Tasks(l, ts), j):
  match h:
    case Tuple{+v, Tuple{vw, Tuple{+w, Tuple{a, Inl{b}}}}}:
      (v, (vw, (w, (a, Inl{b}))))
    case Tuple{+v, Tuple{vw, Tuple{+w, Tuple{a, Inr{Tuple{b, Tuple{+x, Tuple{c, Tuple{Tuple{d, f}, y}}}}}}}}}:
      (v, (vw, (w, (a, Inr{(b, (x, (c, ((Wh.ids.fine(x, ts, T.Tasks(l, ts), j, T.offers(ts, l, j), T.busy(ts, l, j, ne), d), f), y))))}))))

def boards(k: Nat, +ts: Re.Tasks(), +l: Nat, +hk: Gc.Le(k, l), +bs: Mm.Buffers, +two: Nat, +r: U32, +e: U32, h: N.Boards.now(k, bs, two, r, e, ts)) -> N.Boards.now(k, bs, two, r, e, T.Tasks(l, ts)):
  match k hk h:
    case 0n _ _:
      Unit{}
    case 1n++j +hk Tuple{a, b}:
      (board(ts, l, j, Bo.before(j, l, hk), bs, two, r, e, a), boards(j, ts, l, K.le.trans(j, 1n+j, l, K.le.succ(j, j, K.le.refl(j)), hk), bs, two, r, e, b))

def idle.old(+ts: T.Ts(), +i: Nat, +g: N.Prog, +cs: S.Cells, +bs: Mm.Buffers, h: N.Root.idle(g, ts, cs, bs)) -> N.Root.idle(g, T.Tasks(1n+i, ts), cs, bs):
  %T.busy(ts, 1n+i, 0n, {==}) : Fs.Idle.of(g, _, cs, bs)
  h

def done.mode(ts: T.Ts(), +l: Nat, +m: U32, h: N.Done.mode(ts, m)) -> N.Done.mode(T.Tasks(l, ts), m):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{S.Task{_, S.Hand.runs{_}, _, _}, _} h:
      h
    case Con{S.Task{_, S.Hand.parks{}, _, _}, _} h:
      h
    case Con{S.Task{_, S.Hand.leaves{_}, S.Point.waits{_, _, _, _}, _}, _} h:
      h
    case Con{S.Task{_, S.Hand.leaves{_}, S.Point.call{Ss.Call.done{_}}, _}, _} h:
      h
    case Con{S.Task{_, S.Hand.leaves{_}, S.Point.call{Ss.Call.block{_, _, _, _}}, _}, _} h:
      h
    case Con{S.Task{_, S.Hand.leaves{_}, S.Point.call{Ss.Call.eval{_, _}}, _}, _} h:
      h
    case Con{S.Task{_, S.Hand.leaves{_}, S.Point.call{Ss.Call.apply{_, _, _, _}}, _}, _} h:
      h
    case Con{S.Task{_, S.Hand.leaves{_}, S.Point.call{Ss.Call.call{_, _, _, _, _}}, _}, _} h:
      h
    case Con{S.Task{_, S.Hand.left{}, _, _}, _} h:
      h

# The state
# ---------

def turned(+i: Fs.Far(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +j: Nat, +w0: Nat, +ts: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32, +on: S.All.once(S.All{ts, ss, ck}), ly: T.Only(ts, 1n+j), ow: Own(ts, i, 1n+j, N.Turn{g, q, s, r, e, wd}, 2n+j, S.Said.ids(ss), cs, bs),
  so: Fs.Slot.own(1n+j, N.Turn{g, q, s, r, e, wd}, S.All{T.Tasks(1n+j, ts), ss, ck}, cs, bs, p, k, c), h: Fs.But(i, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, S.All{ts, ss, ck}, cs, bs, G.Mode.many(), p, k, c)) -> Lc.On.with(i, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, S.All{T.Tasks(1n+j, ts), ss, ck}, bs, cs):
  match h:
    case Tuple{Tuple{c1, c2}, Tuple{ta, Tuple{Tuple{sa, re}, Tuple{Tuple{ec, la}, Tuple{Tuple{Tuple{b1, b2}, b3}, Tuple{Tuple{Tuple{dm, me}, Tuple{Tuple{r1, Tuple{r2, r3}}, r4}}, Tuple{Tuple{x1, Tuple{x2, x3}}, x4}}}}}}}:
      +l = {1n+j : Nat}
      +f = {few(ts, l) : Fw.Few(ts, T.Tasks(l, ts))}
      +t = {N.Turn{g, q, s, r, e, wd} : N.Turn}
      Fs.close(i, g, q, s, r, e, wd, l, w0, T.Tasks(l, ts), ss, ck, cs, bs, p, k, c, ((c1, (c2, T.once(ts, ss, ck, l, on))), tasks(ts, i, j, t, 2n+j, S.Said.ids(ss), cs, bs, ly, ow, ta)), sa, Fs.records(g, q, s, r, e, wd, l, ts, T.Tasks(l, ts), ss, ck, cs, bs, f, fewer(ts, l, ss, ck), T.lefts(ts, l), re),
        Fs.heads(l, Nat.sub(N.Lanes.most(), 1n), g, q, s, r, e, wd, T.Tasks(l, ts), ss, ck, cs, bs, p, k, c, lanes(Nat.sub(N.Lanes.most(), 1n), ts, l, f, t, g, e, 1n+l, S.Said.ids(ss), cs, bs, p, k, c, la), Fs.echo.old(l, ts, T.Tasks(l, ts), f, t, N.Prog.two(g), bs, N.Cells.notes(cs), S.Said.ids(ss), ec), idle.old(ts, j, g, cs, bs, r2), r3, so),
        ((boards(l, ts, l, K.le.refl(l), bs, N.Prog.two(g), r, e, b1), b2), b3), (done.mode(ts, l, G.Mode.many(), dm), me), (r1, r4), (read(g, q, s, r, e, wd, l, w0, ts, bs, x1), (deal(g, q, s, r, e, wd, l, w0, ts, cs, bs, x2), x3)), x4)

def turned.off(+i: Fs.Far(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +wd: Nat, +j: Nat, +w0: Nat, +t0: S.Task, +xs: Re.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32,
  +on: S.All.once(S.All{Con{t0, xs}, ss, ck}), +ze: {T.Task(1n+j, t0) == t0 : S.Task}, ly: T.Only(xs, 1n+j), ow: Own(xs, None{}, 1n+j, N.Turn{g, q, s, r, e, wd}, 2n+j, S.Said.ids(ss), cs, bs), so: Fs.Slot.own(1n+j, N.Turn{g, q, s, r, e, wd}, S.All{T.Tasks(1n+j, Con{t0, xs}), ss, ck}, cs, bs, p, k, c),
  h: Fs.But.off(i, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, S.All{Con{t0, xs}, ss, ck}, cs, bs, p, k, c)) -> Lc.Off.with(i, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, S.All{T.Tasks(1n+j, Con{t0, xs}), ss, ck}, bs, cs):
  match h:
    case Tuple{Tuple{c1, Tuple{c2, c3}}, Tuple{ta, Tuple{Tuple{sa, re}, Tuple{Tuple{ec, la}, Tuple{Tuple{Tuple{x1, Tuple{x2, x3}}, Tuple{z1, z2}}, pr}}}}}:
      +t = {N.Turn{g, q, s, r, e, wd} : N.Turn}
      +ts = {Con{t0, xs} : Re.Tasks()}
      +l = {1n+j : Nat}
      +f = {few(ts, l) : Fw.Few(ts, T.Tasks(l, ts))}
      (p, (k, (c, (((c1, ((c2, c3), T.once(ts, ss, ck, l, on))), (tasks(xs, None{}, j, t, 2n+j, S.Said.ids(ss), cs, bs, ly, ow, ta), (sa, (Fs.records(g, q, s, r, e, wd, 1n+j, ts, T.Tasks(l, ts), ss, ck, cs, bs, f, fewer(ts, l, ss, ck), T.lefts(ts, l), re), (Fs.echo.old(1n+j, ts, T.Tasks(l, ts), f, t, N.Prog.two(g), bs, N.Cells.notes(cs), S.Said.ids(ss), ec),
        Ot.fill(Nat.sub(N.Lanes.most(), 1n), t, g, e, j, T.Tasks(l, ts), S.Said.ids(ss), 2n+j, cs, bs, p, k, c, lanes(Nat.sub(N.Lanes.most(), 1n), ts, 1n+j, f, t, g, e, 2n+j, S.Said.ids(ss), cs, bs, p, k, c, la), so)))))),
          ((read(g, q, s, r, e, wd, 1n+j, w0, ts, bs, x1), (deal(g, q, s, r, e, wd, 1n+j, w0, ts, cs, bs, x2), x3)), (((%Equal.sym(S.Task, T.Task(l, t0), t0, ze) : N.Root.stood.far(i, g, q, r, e, S.All{Con{_, T.Tasks(l, xs)}, ss, ck}, cs, bs); Fs.program(i, g, q, r, e, t0, xs, T.Tasks(l, xs), ss, ck, cs, bs, pr)), z1), z2))))))
