# A state has a number for its first lane
# =======================================
#
# ./lanes_far_plain.bend goes from a state with a number (N.Far) to the plain state. This is the way back: in a plain state the first lane is somewhere in its call, so there is a number. LEMMA some. The number is near for some most (We.Near), which is its own count if need be.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_went.bend as We

# the same number, and what it says goes on
def map(-A: (N.Far -> Data), -B: (N.Far -> Data), f: (@+i: N.Far -> A(i) -> B(i)), h: Hp.Ex(N.Far, i => A(i))) -> Hp.Ex(N.Far, i => B(i)):
  match h:
    case Tuple{+i, x}:
      (i, f(i)(x))

# A lane that is not the first
# ----------------------------

def goes.any(+i: Maybe<&2, N.Far>, g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +s: S.Space, +v: Mm.Buffers, h: N.Lane.goes(g, 1n+l, own, c, es, cs, s, v)) -> N.Lane.goes.far(i, g, 1n+l, own, c, es, cs, s, v):
  match i g h:
    case None{} N.Prog{+bs, +n, +y, +top, +two, +ms} h:
      h
    case Some{_} N.Prog{+bs, +n, +y, +top, +two, +ms} Tuple{+x, Tuple{+z, Tuple{+u, Tuple{+w, Tuple{+m, Tuple{+ks, Tuple{+j, Tuple{+hs, Tuple{+k, Tuple{+last, r}}}}}}}}}}:
      (x, (z, (u, (w, (m, (ks, (j, (hs, (k, (last, r))))))))))

def one.zero(-G: Type, +l: Nat, +e: {1n+l == 0n : Nat}) -> G:
  K.ft(G, Equal.sym(Bool, False{}, True{}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 1n+l, 0n, e)))

def comes.any(+i: Maybe<&2, N.Far>, g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +s: S.Space, +v: Mm.Buffers, h: N.Lane.comes(g, 1n+l, own, c, es, cs, s, v)) -> N.Lane.comes.far(i, g, 1n+l, own, c, es, cs, s, v):
  match g h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} Tuple{Tuple{+e, _}, _}:
      one.zero(N.Lane.comes.far(i, N.Prog{bs, n, y, top, two, ms}, 1n+l, own, c, es, cs, s, v), l, e)

def gathers.any(+i: Maybe<&2, N.Far>, g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +s: S.Space, +v: Mm.Buffers, h: N.Lane.gathers(g, 1n+l, own, c, es, cs, s, v)) -> N.Lane.gathers.far(i, g, 1n+l, own, c, es, cs, s, v):
  match g h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} Tuple{Tuple{+e, _}, _}:
      one.zero(N.Lane.gathers.far(i, N.Prog{bs, n, y, top, two, ms}, 1n+l, own, c, es, cs, s, v), l, e)

def lanes.any(+i: Maybe<&2, N.Far>, +g: N.Prog, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +s: S.Space, +v: Mm.Buffers, h: Gc.Alt(N.Lane.goes(g, 1n+l, own, c, es, cs, s, v), Gc.Alt(N.Lane.comes(g, 1n+l, own, c, es, cs, s, v), N.Lane.gathers(g, 1n+l, own, c, es, cs, s, v)))) -> Gc.Alt(N.Lane.goes.far(i, g, 1n+l, own, c, es, cs, s, v), Gc.Alt(N.Lane.comes.far(i, g, 1n+l, own, c, es, cs, s, v), N.Lane.gathers.far(i, g, 1n+l, own, c, es, cs, s, v))):
  match h:
    case Inl{r}:
      Inl{goes.any(i, g, l, own, c, es, cs, s, v, r)}
    case Inr{Inl{r}}:
      Inr{Inl{comes.any(i, g, l, own, c, es, cs, s, v, r)}}
    case Inr{Inr{r}}:
      Inr{Inr{gathers.any(i, g, l, own, c, es, cs, s, v, r)}}

# the first lane is not one of them
def Away(ls: List<&2, Nat>) -> Data:
  {S.Nats.has(ls, 0n) == False{} : Bool}

def task.any(+i: Maybe<&2, N.Far>, +g: N.Prog, +e: U32, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, u: S.Task, a: Away(S.Tasks.lanes([u])), h: N.Task.goes(g, e, said, cs, bs, u)) -> N.Task.goes.far(i, g, e, said, cs, bs, u):
  match u a h:
    case S.Task{_, S.Hand.runs{0n}, S.Point.call{_}, _} a _:
      K.ft(N.Task.goes.far(i, g, e, said, cs, bs, u), a)
    case S.Task{+own, S.Hand.runs{1n++l}, S.Point.call{+c}, +es} _ Tuple{a, Tuple{+v, Tuple{b, Tuple{d, Tuple{f, Tuple{+s, Tuple{x, r}}}}}}}:
      (a, (v, (b, (d, (f, (s, (x, lanes.any(i, g, l, own, c, es, cs, s, v, r))))))))
    case S.Task{_, S.Hand.runs{_}, S.Point.waits{_, _, _, _}, _} _ h:
      h
    case S.Task{_, S.Hand.parks{}, _, _} _ h:
      h
    case S.Task{_, S.Hand.leaves{_}, _, _} _ h:
      h
    case S.Task{_, S.Hand.left{}, _, _} _ h:
      h

def now.any(+i: Maybe<&2, N.Far>, t: N.Turn, +o: Nat, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +u: S.Task, +a: Away(S.Tasks.lanes([u])), h: N.Task.now(t, o, said, cs, bs, u)) -> N.Task.now.far(i, t, o, said, cs, bs, u):
  match t h:
    case N.Turn{+g, +q, +s, +r, +e, +w} Inl{x}:
      Inl{task.any(i, g, e, said, cs, bs, u, a, x)}
    case N.Turn{+g, +q, +s, +r, +e, +w} Inr{x}:
      Inr{x}

def away.parts(h: S.Hand, +ls: List<&2, Nat>, a: {S.Nats.has(List.append(&2, Nat, S.Hand.lane(h), ls), 0n) == False{} : Bool}) -> Gc.And(Away(List.append(&2, Nat, S.Hand.lane(h), Nil{})), Away(ls)):
  match h a:
    case S.Hand.runs{0n} a:
      K.ft(Gc.And(Away([0n]), Away(ls)), a)
    case S.Hand.runs{1n+_} a:
      ({==}, a)
    case S.Hand.leaves{0n} a:
      K.ft(Gc.And(Away([0n]), Away(ls)), a)
    case S.Hand.leaves{1n+_} a:
      ({==}, a)
    case S.Hand.parks{} a:
      ({==}, a)
    case S.Hand.left{} a:
      ({==}, a)

def tasks.any(+i: Maybe<&2, N.Far>, ts: List<&2, S.Task>, +t: N.Turn, +o: Nat, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, a: Away(S.Tasks.lanes(ts)), h: N.Tasks.now(ts, t, o, said, cs, bs)) -> N.Tasks.now.far(i, ts, t, o, said, cs, bs):
  match ts a h:
    case Nil{} _ _:
      Unit{}
    case Con{S.Task{+own, +hd, +p, +es}, +rest} a Tuple{x, y}:
      +a = {a : Away(S.Tasks.lanes(Con{S.Task{own, hd, p, es}, rest}))}
      (now.any(i, t, o, said, cs, bs, S.Task{own, hd, p, es}, K.p2.fst(Away(S.Tasks.lanes([S.Task{own, hd, p, es}])), Away(S.Tasks.lanes(rest)), away.parts(hd, S.Tasks.lanes(rest), a)), x), tasks.any(i, rest, t, o, said, cs, bs, K.p2.snd(Away(S.Tasks.lanes([S.Task{own, hd, p, es}])), Away(S.Tasks.lanes(rest)), away.parts(hd, S.Tasks.lanes(rest), a)), y))

# The first lane
# --------------

def goes.some(g: N.Prog, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +s: S.Space, +v: Mm.Buffers, h: N.Lane.goes(g, 0n, own, c, es, cs, s, v)) -> Hp.Ex(N.Far, f => N.Lane.goes.far(Some{f}, g, 0n, own, c, es, cs, s, v)):
  match g h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} Tuple{+x, Tuple{+z, Tuple{+u, Tuple{+w, Tuple{+m, Tuple{+ks, Tuple{+j, Tuple{+hs, Tuple{+k, Tuple{+last, Tuple{+ag, r}}}}}}}}}}}:
      (N.Far.on{ag, j, last}, (x, (z, (u, (w, (m, (ks, (j, (hs, (k, (last, (ag, ({==}, r)))))))))))))

def comes.some(g: N.Prog, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +s: S.Space, +v: Mm.Buffers, h: N.Lane.comes(g, 0n, own, c, es, cs, s, v)) -> Hp.Ex(N.Far, f => N.Lane.comes.far(Some{f}, g, 0n, own, c, es, cs, s, v)):
  match g h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} Tuple{a, Tuple{+x, Tuple{+u, Tuple{+j, Tuple{+k, r}}}}}:
      (N.Far.to{j}, (a, (x, (u, (j, (k, ({==}, r)))))))

def gathers.some(g: N.Prog, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +s: S.Space, +v: Mm.Buffers, h: N.Lane.gathers(g, 0n, own, c, es, cs, s, v)) -> Hp.Ex(N.Far, f => N.Lane.gathers.far(Some{f}, g, 0n, own, c, es, cs, s, v)):
  match g h:
    case N.Prog{+bs, +n, +y, +top, +two, +ms} Tuple{a, Tuple{b, Tuple{+x0, Tuple{+x, Tuple{+z, Tuple{+u, Tuple{+w, Tuple{+m, Tuple{+ks, Tuple{+j, Tuple{+k, Tuple{+last, r}}}}}}}}}}}}:
      (N.Far.gathers{j, last}, (a, (b, (x0, (x, (z, (u, (w, (m, (ks, (j, (k, (last, ({==}, r))))))))))))))

def lanes.some(+g: N.Prog, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +cs: S.Cells, +s: S.Space, +v: Mm.Buffers, h: Gc.Alt(N.Lane.goes(g, 0n, own, c, es, cs, s, v), Gc.Alt(N.Lane.comes(g, 0n, own, c, es, cs, s, v), N.Lane.gathers(g, 0n, own, c, es, cs, s, v)))) -> Hp.Ex(N.Far, f => Gc.Alt(N.Lane.goes.far(Some{f}, g, 0n, own, c, es, cs, s, v), Gc.Alt(N.Lane.comes.far(Some{f}, g, 0n, own, c, es, cs, s, v), N.Lane.gathers.far(Some{f}, g, 0n, own, c, es, cs, s, v)))):
  match h:
    case Inl{r}:
      map(i => N.Lane.goes.far(Some{i}, g, 0n, own, c, es, cs, s, v), i => Gc.Alt(N.Lane.goes.far(Some{i}, g, 0n, own, c, es, cs, s, v), Gc.Alt(N.Lane.comes.far(Some{i}, g, 0n, own, c, es, cs, s, v), N.Lane.gathers.far(Some{i}, g, 0n, own, c, es, cs, s, v))), +i => x => Inl{x}, goes.some(g, own, c, es, cs, s, v, r))
    case Inr{Inl{r}}:
      map(i => N.Lane.comes.far(Some{i}, g, 0n, own, c, es, cs, s, v), i => Gc.Alt(N.Lane.goes.far(Some{i}, g, 0n, own, c, es, cs, s, v), Gc.Alt(N.Lane.comes.far(Some{i}, g, 0n, own, c, es, cs, s, v), N.Lane.gathers.far(Some{i}, g, 0n, own, c, es, cs, s, v))), +i => x => Inr{Inl{x}}, comes.some(g, own, c, es, cs, s, v, r))
    case Inr{Inr{r}}:
      map(i => N.Lane.gathers.far(Some{i}, g, 0n, own, c, es, cs, s, v), i => Gc.Alt(N.Lane.goes.far(Some{i}, g, 0n, own, c, es, cs, s, v), Gc.Alt(N.Lane.comes.far(Some{i}, g, 0n, own, c, es, cs, s, v), N.Lane.gathers.far(Some{i}, g, 0n, own, c, es, cs, s, v))), +i => x => Inr{Inr{x}}, gathers.some(g, own, c, es, cs, s, v, r))

def task.some(+g: N.Prog, +e: U32, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, u: S.Task, h: N.Task.goes(g, e, said, cs, bs, u)) -> Hp.Ex(N.Far, f => N.Task.goes.far(Some{f}, g, e, said, cs, bs, u)):
  match u h:
    case S.Task{+own, S.Hand.runs{0n}, S.Point.call{+c}, +es} Tuple{a, Tuple{+v, Tuple{b, Tuple{d, Tuple{f, Tuple{+s, Tuple{x, r}}}}}}}:
      map(i => Gc.Alt(N.Lane.goes.far(Some{i}, g, 0n, own, c, es, cs, s, v), Gc.Alt(N.Lane.comes.far(Some{i}, g, 0n, own, c, es, cs, s, v), N.Lane.gathers.far(Some{i}, g, 0n, own, c, es, cs, s, v))), i => N.Task.goes.far(Some{i}, g, e, said, cs, bs, S.Task{own, S.Hand.runs{0n}, S.Point.call{c}, es}), +i => y => (a, (v, (b, (d, (f, (s, (x, y))))))), lanes.some(g, own, c, es, cs, s, v, r))
    case S.Task{+own, S.Hand.runs{1n++l}, S.Point.call{+c}, +es} Tuple{a, Tuple{+v, Tuple{b, Tuple{d, Tuple{f, Tuple{+s, Tuple{x, r}}}}}}}:
      (N.Far.to{0n}, (a, (v, (b, (d, (f, (s, (x, lanes.any(Some{N.Far.to{0n}}, g, l, own, c, es, cs, s, v, r)))))))))
    case S.Task{_, S.Hand.runs{_}, S.Point.waits{_, _, _, _}, _} h:
      (N.Far.to{0n}, h)
    case S.Task{_, S.Hand.parks{}, _, _} h:
      (N.Far.to{0n}, h)
    case S.Task{_, S.Hand.leaves{_}, _, _} h:
      (N.Far.to{0n}, h)
    case S.Task{_, S.Hand.left{}, _, _} h:
      (N.Far.to{0n}, h)

def now.some(t: N.Turn, +o: Nat, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +u: S.Task, h: N.Task.now(t, o, said, cs, bs, u)) -> Hp.Ex(N.Far, f => N.Task.now.far(Some{f}, t, o, said, cs, bs, u)):
  match t h:
    case N.Turn{+g, +q, +s, +r, +e, +w} Inl{x}:
      map(i => N.Task.goes.far(Some{i}, g, e, said, cs, bs, u), i => N.Task.now.far(Some{i}, N.Turn{g, q, s, r, e, w}, o, said, cs, bs, u), +i => y => Inl{y}, task.some(g, e, said, cs, bs, u, x))
    case N.Turn{+g, +q, +s, +r, +e, +w} Inr{x}:
      (N.Far.to{0n}, Inr{x})

# the first lane has this task, and then none of the rest; or the task is of another lane
def split(h: S.Hand, +ls: List<&2, Nat>, o: S.Yes(S.Nats.once(List.append(&2, Nat, S.Hand.lane(h), ls)))) -> Gc.Alt(Away(ls), Gc.And(Away(List.append(&2, Nat, S.Hand.lane(h), Nil{})), S.Yes(S.Nats.once(ls)))):
  match h o:
    case S.Hand.runs{0n} o:
      Inl{K.not.t(S.Nats.has(ls, 0n), K.and.l(Bool.not(S.Nats.has(ls, 0n)), S.Nats.once(ls), o))}
    case S.Hand.runs{1n++l} o:
      Inr{({==}, K.and.r(Bool.not(S.Nats.has(ls, 1n+l)), S.Nats.once(ls), o))}
    case S.Hand.leaves{0n} o:
      Inl{K.not.t(S.Nats.has(ls, 0n), K.and.l(Bool.not(S.Nats.has(ls, 0n)), S.Nats.once(ls), o))}
    case S.Hand.leaves{1n++l} o:
      Inr{({==}, K.and.r(Bool.not(S.Nats.has(ls, 1n+l)), S.Nats.once(ls), o))}
    case S.Hand.parks{} o:
      Inr{({==}, o)}
    case S.Hand.left{} o:
      Inr{({==}, o)}

def Tasks.some(+ts: List<&2, S.Task>, +t: N.Turn, +o: Nat, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers) -> Data:
  Hp.Ex(N.Far, f => N.Tasks.now.far(Some{f}, ts, t, o, said, cs, bs))

def tasks.head(+u: S.Task, +rest: List<&2, S.Task>, +t: N.Turn, +o: Nat, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, a: Away(S.Tasks.lanes(rest)), x: Hp.Ex(N.Far, f => N.Task.now.far(Some{f}, t, o, said, cs, bs, u)), y: N.Tasks.now(rest, t, o, said, cs, bs)) -> Tasks.some(Con{u, rest}, t, o, said, cs, bs):
  match x:
    case Tuple{+f, x}:
      (f, (x, tasks.any(Some{f}, rest, t, o, said, cs, bs, a, y)))

def tasks.tail(+u: S.Task, +rest: List<&2, S.Task>, +t: N.Turn, +o: Nat, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, +a: Away(S.Tasks.lanes([u])), x: N.Task.now(t, o, said, cs, bs, u), y: Tasks.some(rest, t, o, said, cs, bs)) -> Tasks.some(Con{u, rest}, t, o, said, cs, bs):
  match y:
    case Tuple{+f, y}:
      (f, (now.any(Some{f}, t, o, said, cs, bs, u, a, x), y))

def tasks.or(+u: S.Task, +rest: List<&2, S.Task>, +t: N.Turn, +o: Nat, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, x: N.Task.now(t, o, said, cs, bs, u), y: N.Tasks.now(rest, t, o, said, cs, bs), z: (S.Yes(S.Nats.once(S.Tasks.lanes(rest))) -> N.Tasks.now(rest, t, o, said, cs, bs) -> Tasks.some(rest, t, o, said, cs, bs)),
  k: Gc.Alt(Away(S.Tasks.lanes(rest)), Gc.And(Away(S.Tasks.lanes([u])), S.Yes(S.Nats.once(S.Tasks.lanes(rest)))))) -> Tasks.some(Con{u, rest}, t, o, said, cs, bs):
  match k:
    case Inl{a}:
      tasks.head(u, rest, t, o, said, cs, bs, a, now.some(t, o, said, cs, bs, u, x), y)
    case Inr{Tuple{+a, b}}:
      tasks.tail(u, rest, t, o, said, cs, bs, a, x, z(b)(y))

def tasks.some(ts: List<&2, S.Task>, +t: N.Turn, +o: Nat, +said: List<&2, Nat>, +cs: S.Cells, +bs: Mm.Buffers, on: S.Yes(S.Nats.once(S.Tasks.lanes(ts))), h: N.Tasks.now(ts, t, o, said, cs, bs)) -> Tasks.some(ts, t, o, said, cs, bs):
  match ts on h:
    case Nil{} _ _:
      (N.Far.to{0n}, Unit{})
    case Con{S.Task{+own, +hd, +p, +es}, +rest} on Tuple{x, y}:
      tasks.or(S.Task{own, hd, p, es}, rest, t, o, said, cs, bs, x, y, b => k => tasks.some(rest, t, o, said, cs, bs, b, k), split(hd, S.Tasks.lanes(rest), on))

# The state
# ---------

def others(t: N.Turn, +o: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +p: U32, +k: U32, +c: U32, h: N.Others.now(t, o, a, N.All.tasks(a), cs, bs, p, k, c)) -> Hp.Ex(N.Far, f => N.Others.now.far(Some{f}, t, o, a, N.All.tasks(a), cs, bs, p, k, c)):
  match t a h:
    case N.Turn{+g, +q, +s, +r, +e, +w} S.All{+ts, +ss, +ck} Tuple{Tuple{+x0, Tuple{+x1, Tuple{+y0, Tuple{+y1, Tuple{+on, +y2}}}}}, Tuple{y, z}}:
      map(i => N.Tasks.now.far(Some{i}, ts, N.Turn{g, q, s, r, e, w}, o, S.Said.ids(ss), cs, bs), i => N.Others.now.far(Some{i}, N.Turn{g, q, s, r, e, w}, o, S.All{ts, ss, ck}, ts, cs, bs, p, k, c), +i => y3 => ((x0, (x1, (y0, (y1, (on, y2))))), (y3, z)), tasks.some(ts, N.Turn{g, q, s, r, e, w}, o, S.Said.ids(ss), cs, bs, on, y))

def body(t: N.Turn, +o: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +m: U32, +p: U32, +k: U32, +c: U32, h: N.Body(t, o, a, cs, bs, m, p, k, c)) -> Hp.Ex(N.Far, f => N.Body.far(Some{f}, t, o, a, cs, bs, m, p, k, c)):
  match t h:
    case N.Turn{+g, +q, +s, +r, +e, +w} Tuple{x, y}:
      map(i => N.Others.now.far(Some{i}, N.Turn{g, q, s, r, e, w}, o, a, N.All.tasks(a), cs, bs, p, k, c), i => N.Body.far(Some{i}, N.Turn{g, q, s, r, e, w}, o, a, cs, bs, m, p, k, c), +i => z => (z, y), others(N.Turn{g, q, s, r, e, w}, o, a, cs, bs, p, k, c, x))

def works(t: N.Turn, +a: S.All, +bs: Mm.Buffers, h: N.Works.now(t, a, bs)) -> Hp.Ex(N.Far, f => N.Works.now.far(Some{f}, t, a, bs)):
  match t h:
    case N.Turn{+g, +q, +s, +r, +e, +w} Tuple{+cs, Tuple{+m, Tuple{+p, Tuple{+k, Tuple{+c, Tuple{x, y}}}}}}:
      map(i => N.Body.far(Some{i}, N.Turn{g, q, s, r, e, w}, w, a, cs, bs, m, p, k, c), i => N.Works.now.far(Some{i}, N.Turn{g, q, s, r, e, w}, a, bs), +i => z => (cs, (m, (p, (k, (c, (z, y)))))), body(N.Turn{g, q, s, r, e, w}, w, a, cs, bs, m, p, k, c, x))

def halts(+g: N.Prog, +q: Ss.Fix, +c: Ss.Call, +ck: Maybe<&2, Ss.Call>, +v: Mm.Buffers, h: N.Halts.at(g, q, c, ck, v)) -> Hp.Ex(N.Far, f => N.Halts.at.far(Some{f}, g, q, c, ck, v)):
  match h:
    case Tuple{+x, Tuple{+z, Tuple{+u, Tuple{+w, Tuple{+j, Tuple{+last, Tuple{+ps, r}}}}}}}:
      (N.Far.on{False{}, j, last}, (x, (z, (u, (w, (j, (last, (ps, ({==}, r)))))))))

def stops(t: N.Turn, +a: S.All, +bs: Mm.Buffers, h: N.Stops.now(t, a, bs)) -> Hp.Ex(N.Far, f => N.Stops.now.far(Some{f}, t, a, bs)):
  match t h:
    case N.Turn{+g, +q, +s, +r, +e, +w} Tuple{Tuple{Tuple{+c, Tuple{+ck, Tuple{x, Tuple{+v, Tuple{y, z}}}}}, rest}, k}:
      map(i => N.Halts.at.far(Some{i}, g, q, c, ck, v), i => N.Stops.now.far(Some{i}, N.Turn{g, q, s, r, e, w}, a, bs), +i => z2 => (((c, (ck, (x, (v, (y, z2))))), rest), k), halts(g, q, c, ck, v, z))

# LEMMA
def some(+t: N.Turn, +a: S.All, +bs: Mm.Buffers, h: N.Between(t, a, bs)) -> Hp.Ex(N.Far, f => N.Between.far(Some{f}, t, a, bs)):
  match h:
    case Tuple{Inl{x}, k}:
      map(i => N.Works.now.far(Some{i}, t, a, bs), i => N.Between.far(Some{i}, t, a, bs), +i => y => (Inl{y}, k), works(t, a, bs, x))
    case Tuple{Inr{x}, k}:
      map(i => N.Stops.now.far(Some{i}, t, a, bs), i => N.Between.far(Some{i}, t, a, bs), +i => y => (Inr{y}, k), stops(t, a, bs, x))

# the count is near for itself
def Self(f: N.Far) -> Nat:
  match f:
    case N.Far.on{_, +n, _}:
      n
    case N.Far.to{+n}:
      n
    case N.Far.gathers{+n, _}:
      n

def near(f: N.Far) -> We.Near(Self(f), f):
  match f:
    case N.Far.on{+ag, +n, +a}:
      We.near.on(ag, n, n, a)
    case N.Far.to{+n}:
      We.near.to(n, n, K.le.refl(n))
    case N.Far.gathers{+n, +a}:
      We.near.gathers(n, n, a)
