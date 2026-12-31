# The turns of the first lane count for its own task only
# =======================================================
#
# The state with the number i of the first lane (Asked of ./lanes_now.bend) says i of the task that the first lane runs. So all that is not of the first lane holds for each number, and what is not of another lane l holds when
# the number stays: it changes only when l is the first lane (Far.next of ./lanes_next_call.bend).
#
#   buts          LEMMA: Body.but of ./lanes_rest_all.bend, with the number behind a jump of the lane l

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_next_call.bend as Nc

def goes(+i: N.Far, +j: N.Far, g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +s: S.Space, +v: Mm.Buffers, h: N.Lane.goes.far(Some{i}, g, 1n+l, own, c, es, cs, s, v)) -> N.Lane.goes.far(Some{j}, g, 1n+l, own, c, es, cs, s, v):
  match g h:
    case N.Prog{_, _, _, _, _, _} h:
      h

def comes(+i: N.Far, +j: N.Far, g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +s: S.Space, +v: Mm.Buffers, h: N.Lane.comes.far(Some{i}, g, 1n+l, own, c, es, cs, s, v)) -> N.Lane.comes.far(Some{j}, g, 1n+l, own, c, es, cs, s, v):
  match g h:
    case N.Prog{_, _, _, _, _, _} h:
      h

def gathers(+i: N.Far, +j: N.Far, g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +s: S.Space, +v: Mm.Buffers, h: N.Lane.gathers.far(Some{i}, g, 1n+l, own, c, es, cs, s, v)) -> N.Lane.gathers.far(Some{j}, g, 1n+l, own, c, es, cs, s, v):
  match g h:
    case N.Prog{_, _, _, _, _, _} h:
      h

def ways(+i: N.Far, +j: N.Far, +g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +s: S.Space, +v: Mm.Buffers,
  h: Gc.Alt(N.Lane.goes.far(Some{i}, g, 1n+l, own, c, es, cs, s, v), Gc.Alt(N.Lane.comes.far(Some{i}, g, 1n+l, own, c, es, cs, s, v), N.Lane.gathers.far(Some{i}, g, 1n+l, own, c, es, cs, s, v)))) ->
    Gc.Alt(N.Lane.goes.far(Some{j}, g, 1n+l, own, c, es, cs, s, v), Gc.Alt(N.Lane.comes.far(Some{j}, g, 1n+l, own, c, es, cs, s, v), N.Lane.gathers.far(Some{j}, g, 1n+l, own, c, es, cs, s, v))):
  match h:
    case Inl{x}:
      Inl{goes(i, j, g, l, own, c, es, cs, s, v, x)}
    case Inr{Inl{x}}:
      Inr{Inl{comes(i, j, g, l, own, c, es, cs, s, v, x)}}
    case Inr{Inr{x}}:
      Inr{Inr{gathers(i, j, g, l, own, c, es, cs, s, v, x)}}

def Kept(+h: S.Hand) -> Data:
  {Re.Hand.not(Re.Hand.lanes(h), 0n) == True{} : Bool}

# LEMMA: a task that the first lane has not
def task(+i: N.Far, +j: N.Far, +g: N.Prog, +e: U32, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +own: Maybe<&2, S.Own>, h: S.Hand, p: S.Point, +es: List<&2, S.Entry>, k: Kept(h), a: N.Task.goes.far(Some{i}, g, e, said, cs, bs, S.Task{own, h, p, es})) -> N.Task.goes.far(Some{j}, g, e, said, cs, bs, S.Task{own, h, p, es}):
  match h p k a:
    case S.Hand.runs{0n} _ k _:
      K.ff(N.Task.goes.far(Some{j}, g, e, said, cs, bs, S.Task{own, S.Hand.runs{0n}, p, es}), k)
    case S.Hand.runs{1n+(+l)} S.Point.call{+c} _ Tuple{a, Tuple{+v, Tuple{b, Tuple{d, Tuple{f, Tuple{+s, Tuple{o, w}}}}}}}:
      (a, (v, (b, (d, (f, (s, (o, ways(i, j, g, l, own, c, es, cs, s, v, w))))))))
    case S.Hand.runs{1n+_} S.Point.waits{_, _, _, _} _ a:
      a
    case S.Hand.leaves{_} _ _ a:
      a
    case S.Hand.parks{} _ _ a:
      a
    case S.Hand.left{} _ _ a:
      a

def now(+i: N.Far, +j: N.Far, t: N.Turn, +o: Nat, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +own: Maybe<&2, S.Own>, +h: S.Hand, +p: S.Point, +es: List<&2, S.Entry>, k: Kept(h), a: N.Task.now.far(Some{i}, t, o, said, cs, bs, S.Task{own, h, p, es})) -> N.Task.now.far(Some{j}, t, o, said, cs, bs, S.Task{own, h, p, es}):
  match t a:
    case N.Turn{+g, _, _, _, +e, _} Inl{x}:
      Inl{task(i, j, g, e, said, cs, bs, own, h, p, es, k, x)}
    case N.Turn{_, _, _, _, _, _} Inr{x}:
      Inr{x}

def tasks.if(b: Bool, +i: N.Far, +j: N.Far, +t: N.Turn, +o: Nat, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +own: Maybe<&2, S.Own>, +h: S.Hand, +p: S.Point, +es: List<&2, S.Entry>, +rest: Re.Tasks(), +q: {Re.Hand.not(Re.Hand.lanes(h), 0n) == b : Bool}, f: N.Tasks.now.far(Some{i}, rest, t, o, said, cs, bs) -> N.Tasks.now.far(Some{j}, rest, t, o, said, cs, bs),
  a: N.Tasks.now.far(Some{i}, Bool.pick(Re.Tasks(), b, Con{S.Task{own, h, p, es}, rest}, rest), t, o, said, cs, bs)) -> N.Tasks.now.far(Some{j}, Bool.pick(Re.Tasks(), b, Con{S.Task{own, h, p, es}, rest}, rest), t, o, said, cs, bs):
  match b a:
    case True{} Tuple{x, y}:
      (now(i, j, t, o, said, cs, bs, own, h, p, es, q, x), f(y))
    case False{} a:
      f(a)

# LEMMA: all tasks that the first lane has not
def tasks(ts: Re.Tasks(), +i: N.Far, +j: N.Far, +t: N.Turn, +o: Nat, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, a: N.Tasks.now.far(Some{i}, Re.Tasks.but(ts, 0n), t, o, said, cs, bs)) -> N.Tasks.now.far(Some{j}, Re.Tasks.but(ts, 0n), t, o, said, cs, bs):
  match ts a:
    case Nil{} _:
      Unit{}
    case Con{S.Task{+own, +h, +p, +es}, +rest} a:
      tasks.if(Re.Hand.not(Re.Hand.lanes(h), 0n), i, j, t, o, said, cs, bs, own, h, p, es, Re.Tasks.but(rest, 0n), {==}, x => tasks(rest, i, j, t, o, said, cs, bs, x), a)

def others(t: N.Turn, +i: N.Far, +j: N.Far, +a: S.All, +us: Re.Tasks(), +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32, h: Al.Others.but(Some{i}, t, 0n, a, us, cs, bs, p, k, c)) -> Al.Others.but(Some{j}, t, 0n, a, us, cs, bs, p, k, c):
  match t h:
    case N.Turn{+g, +q, +s, +r, +e, +w} Tuple{x, Tuple{ts, y}}:
      (x, (tasks(us, i, j, N.Turn{g, q, s, r, e, w}, 1n, S.Said.ids(N.All.said(a)), cs, bs, ts), y))

# LEMMA
def buts(l: Nat, +i: N.Far, t: N.Turn, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, h: Al.Body.but(Some{i}, t, l, a, cs, bs, m, p, k, c)) -> Al.Body.but(Some{Nc.Far.next(l, i)}, t, l, a, cs, bs, m, p, k, c):
  match l t h:
    case 0n N.Turn{+g, +q, +s, +r, +e, +w} Tuple{o, x}:
      (others(N.Turn{g, q, s, r, e, w}, i, Nc.Far.next(0n, i), a, N.All.tasks(a), cs, bs, p, k, c, o), x)
    case 1n+_ _ h:
      h
