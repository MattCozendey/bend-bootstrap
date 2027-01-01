# Tasked over the two parts of a pass
# ===================================
#
# A jump brings the lane to the call e of its own task, and then the rest of the pass may do more. LEMMA tasked: Tasked of ./lanes_stay_kind.bend from behind the jump gives Tasked from before it, when the notes and the entries stay

import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ./lanes_all.bend as Tl
import ./lanes_next_call.bend as Nc
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_stay_kind.bend as Sk

def Ts() -> Data:
  List<&2, S.Task>

def Es() -> Data:
  List<&2, S.Entry>

def Own() -> Data:
  Maybe<&2, S.Own>

def Nats() -> Data:
  List<&2, Nat>

def At(+xs: Ts(), +t: S.Task, +ys: Ts()) -> Ts():
  Tl.Tasks.at(xs, t, ys)

# What is in a list
# -----------------

def has.mid(xs: Ts(), +t: S.Task, +ys: Ts()) -> Sk.Has(At(xs, t, ys), t):
  match xs:
    case Nil{}:
      Inl{{==}}
    case Con{+x, rest}:
      Inr{has.mid(rest, t, ys)}

def has.back(xs: Ts(), +q: S.Task, +ys: Ts(), +t: S.Task, h: Sk.Has(ys, t)) -> Sk.Has(At(xs, q, ys), t):
  match xs:
    case Nil{}:
      Inr{h}
    case Con{+x, rest}:
      Inr{has.back(rest, q, ys, t, h)}

def has.front(xs: Ts(), +q: S.Task, +ys: Ts(), +t: S.Task, h: Sk.Has(xs, t)) -> Sk.Has(At(xs, q, ys), t):
  match xs h:
    case Nil{} h:
      Empty.absurd(Sk.Has(At(Nil{}, q, ys), t), h)
    case Con{+x, rest} Inl{e}:
      Inl{e}
    case Con{+x, rest} Inr{h}:
      Inr{has.front(rest, q, ys, t, h)}

def Sides(+xs: Ts(), +ys: Ts(), +t: S.Task) -> Data:
  Gc.Alt(Sk.Has(xs, t), Sk.Has(ys, t))

def sides(+xs: Ts(), +q: S.Task, +ys: Ts(), +t: S.Task, h: Sides(xs, ys, t)) -> Sk.Has(At(xs, q, ys), t):
  match h:
    case Inl{a}:
      has.front(xs, q, ys, t, a)
    case Inr{b}:
      has.back(xs, q, ys, t, b)

def split.more(+x: S.Task, +rest: Ts(), +r: S.Task, +ys: Ts(), +t: S.Task, h: Gc.Alt({r == t : S.Task}, Sides(rest, ys, t))) -> Gc.Alt({r == t : S.Task}, Sides(Con{x, rest}, ys, t)):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{Inl{a}}:
      Inr{Inl{Inr{a}}}
    case Inr{Inr{b}}:
      Inr{Inr{b}}

def split(xs: Ts(), +r: S.Task, +ys: Ts(), +t: S.Task, h: Sk.Has(At(xs, r, ys), t)) -> Gc.Alt({r == t : S.Task}, Sides(xs, ys, t)):
  match xs h:
    case Nil{} Inl{e}:
      Inl{e}
    case Nil{} Inr{b}:
      Inr{Inr{b}}
    case Con{+x, +rest} Inl{e}:
      Inr{Inl{Inl{e}}}
    case Con{+x, +rest} Inr{h}:
      split.more(x, rest, r, ys, t, split(rest, r, ys, t, h))

# The lane has one task
# ---------------------

def Lanes(+ts: Ts(), +l: Nat) -> Data:
  S.Yes(S.Nats.has(S.Tasks.lanes(ts), l))

def or.left(+a: Bool, +b: Bool, h: S.Yes(a)) -> S.Yes(Bool.or(a, b)):
  %Equal.sym(Bool, a, True{}, h) : S.Yes(Bool.or(_, b))
  {==}

def or.right(a: Bool, +b: Bool, h: S.Yes(b)) -> S.Yes(Bool.or(a, b)):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def eq.self(n: Nat) -> S.Yes(Nat.is_eq(n, n)):
  match n:
    case 0n:
      {==}
    case 1n+m:
      eq.self(m)

def in.more(ls: Nats(), +rest: Nats(), +l: Nat, h: S.Yes(S.Nats.has(rest, l))) -> S.Yes(S.Nats.has(List.append(&2, Nat, ls, rest), l)):
  match ls:
    case Nil{}:
      h
    case Con{+x, +more}:
      or.right(Nat.is_eq(l, x), S.Nats.has(List.append(&2, Nat, more, rest), l), in.more(more, rest, l, h))

def lanes.one(+own: Own(), +p: S.Point, +es: Es(), +rest: Ts(), +l: Nat) -> Lanes(Con{S.Task{own, S.Hand.runs{l}, p, es}, rest}, l):
  or.left(Nat.is_eq(l, l), S.Nats.has(S.Tasks.lanes(rest), l), eq.self(l))

def lanes.task(t: S.Task, +rest: Ts(), +l: Nat, h: Lanes(rest, l)) -> Lanes(Con{t, rest}, l):
  match t:
    case S.Task{+own, +k, +p, +es}:
      in.more(S.Hand.lane(k), S.Tasks.lanes(rest), l, h)

def lanes.at(xs: Ts(), +own: Own(), +p: S.Point, +es: Es(), +ys: Ts(), +l: Nat) -> Lanes(At(xs, S.Task{own, S.Hand.runs{l}, p, es}, ys), l):
  match xs:
    case Nil{}:
      lanes.one(own, p, es, ys, l)
    case Con{+x, +rest}:
      lanes.task(x, At(rest, S.Task{own, S.Hand.runs{l}, p, es}, ys), l, lanes.at(rest, own, p, es, ys, l))

def lanes.has(ys: Ts(), +own: Own(), +p: S.Point, +es: Es(), +l: Nat, h: Sk.Has(ys, S.Task{own, S.Hand.runs{l}, p, es})) -> Lanes(ys, l):
  match ys h:
    case Nil{} h:
      Empty.absurd(Lanes(Nil{}, l), h)
    case Con{+x, +rest} Inl{e}:
      %Equal.sym(S.Task, x, S.Task{own, S.Hand.runs{l}, p, es}, e) : Lanes(Con{_, rest}, l)
      lanes.one(own, p, es, rest, l)
    case Con{+x, +rest} Inr{h}:
      lanes.task(x, rest, l, lanes.has(rest, own, p, es, l, h))

def Once(+ts: Ts()) -> Data:
  S.Yes(S.Nats.once(S.Tasks.lanes(ts)))

def first(a: Bool, +b: Bool, h: S.Yes(a && b)) -> Gc.And(S.Yes(a), S.Yes(b)):
  match a h:
    case True{} h:
      ({==}, h)
    case False{} h:
      K.ff(Gc.And(S.Yes(False{}), S.Yes(b)), h)

def head.not(+l: Nat, +rest: Ts(), +i: Lanes(rest, l), h: S.Yes(Bool.not(S.Nats.has(S.Tasks.lanes(rest), l)))) -> Empty:
  K.ff(Empty, (%i : S.Yes(Bool.not(_)); h))

def head(+own: Own(), +l: Nat, +p: S.Point, +es: Es(), +rest: Ts(), +i: Lanes(rest, l), o: Once(Con{S.Task{own, S.Hand.runs{l}, p, es}, rest})) -> Empty:
  head.not(l, rest, i, K.p2.fst(S.Yes(Bool.not(S.Nats.has(S.Tasks.lanes(rest), l))), Once(rest), first(Bool.not(S.Nats.has(S.Tasks.lanes(rest), l)), S.Nats.once(S.Tasks.lanes(rest)), o)))

def once.drop(ls: Nats(), +rest: Nats(), o: S.Yes(S.Nats.once(List.append(&2, Nat, ls, rest)))) -> S.Yes(S.Nats.once(rest)):
  match ls:
    case Nil{}:
      o
    case Con{+x, +more}:
      once.drop(more, rest, K.p2.snd(S.Yes(Bool.not(S.Nats.has(List.append(&2, Nat, more, rest), x))), S.Yes(S.Nats.once(List.append(&2, Nat, more, rest))), first(Bool.not(S.Nats.has(List.append(&2, Nat, more, rest), x)), S.Nats.once(List.append(&2, Nat, more, rest)), o)))

def once.rest(t: S.Task, +rest: Ts(), o: Once(Con{t, rest})) -> Once(rest):
  match t:
    case S.Task{+own, +k, +p, +es}:
      once.drop(S.Hand.lane(k), S.Tasks.lanes(rest), o)

def not.front(xs: Ts(), +own: Own(), +p: S.Point, +es: Es(), +ys: Ts(), +l: Nat, +own1: Own(), +p1: S.Point, +es1: Es(), o: Once(At(xs, S.Task{own, S.Hand.runs{l}, p, es}, ys)), h: Sk.Has(xs, S.Task{own1, S.Hand.runs{l}, p1, es1})) -> Empty:
  match xs h:
    case Nil{} h:
      h
    case Con{+x, +rest} Inl{+e}:
      head(own1, l, p1, es1, At(rest, S.Task{own, S.Hand.runs{l}, p, es}, ys), lanes.at(rest, own, p, es, ys, l), (%e : Once(Con{_, At(rest, S.Task{own, S.Hand.runs{l}, p, es}, ys)}); o))
    case Con{+x, +rest} Inr{h}:
      not.front(rest, own, p, es, ys, l, own1, p1, es1, once.rest(x, At(rest, S.Task{own, S.Hand.runs{l}, p, es}, ys), o), h)

def not.back(xs: Ts(), +own: Own(), +p: S.Point, +es: Es(), +ys: Ts(), +l: Nat, +own1: Own(), +p1: S.Point, +es1: Es(), o: Once(At(xs, S.Task{own, S.Hand.runs{l}, p, es}, ys)), h: Sk.Has(ys, S.Task{own1, S.Hand.runs{l}, p1, es1})) -> Empty:
  match xs:
    case Nil{}:
      head(own, l, p, es, ys, lanes.has(ys, own1, p1, es1, l, h), o)
    case Con{+x, +rest}:
      not.back(rest, own, p, es, ys, l, own1, p1, es1, once.rest(x, At(rest, S.Task{own, S.Hand.runs{l}, p, es}, ys), o), h)

def one.of(+xs: Ts(), +own: Own(), +p: S.Point, +es: Es(), +ys: Ts(), +l: Nat, +own1: Own(), +p1: S.Point, +es1: Es(), o: Once(At(xs, S.Task{own, S.Hand.runs{l}, p, es}, ys)), h: Gc.Alt({S.Task{own, S.Hand.runs{l}, p, es} == S.Task{own1, S.Hand.runs{l}, p1, es1} : S.Task}, Sides(xs, ys, S.Task{own1, S.Hand.runs{l}, p1, es1}))) ->
  {S.Task{own, S.Hand.runs{l}, p, es} == S.Task{own1, S.Hand.runs{l}, p1, es1} : S.Task}:
  match h:
    case Inl{e}:
      e
    case Inr{Inl{a}}:
      Empty.absurd({S.Task{own, S.Hand.runs{l}, p, es} == S.Task{own1, S.Hand.runs{l}, p1, es1} : S.Task}, not.front(xs, own, p, es, ys, l, own1, p1, es1, o, a))
    case Inr{Inr{b}}:
      Empty.absurd({S.Task{own, S.Hand.runs{l}, p, es} == S.Task{own1, S.Hand.runs{l}, p1, es1} : S.Task}, not.back(xs, own, p, es, ys, l, own1, p1, es1, o, b))

# The parts
# ---------

def old.more(ids: Nats(), +y: Nat, +js: Nats(), +cs: S.Cells, h: Sk.Old(ids, js, cs)) -> Sk.Old(ids, Con{y, js}, cs):
  match ids h:
    case Nil{} _:
      Unit{}
    case Con{+id, rest} Tuple{Inl{a}, h}:
      (Inl{or.right(Nat.is_eq(id, y), S.Nats.has(js, id), a)}, old.more(rest, y, js, cs, h))
    case Con{+id, rest} Tuple{Inr{b}, h}:
      (Inr{b}, old.more(rest, y, js, cs, h))

def old.self(ids: Nats(), +cs: S.Cells) -> Sk.Old(ids, ids, cs):
  match ids:
    case Nil{}:
      Unit{}
    case Con{+id, +rest}:
      (Inl{or.left(Nat.is_eq(id, id), S.Nats.has(rest, id), eq.self(id))}, old.more(rest, id, rest, cs, old.self(rest, cs)))

def old.cells(ids: Nats(), +js: Nats(), +cs: S.Cells, +ds: S.Cells, +e: {N.Cells.notes(ds) == N.Cells.notes(cs) : List<&2, Gc.Spot>}, h: Sk.Old(ids, js, ds)) -> Sk.Old(ids, js, cs):
  match ids h:
    case Nil{} _:
      Unit{}
    case Con{+id, rest} Tuple{Inl{a}, h}:
      (Inl{a}, old.cells(rest, js, cs, ds, e, h))
    case Con{+id, rest} Tuple{Inr{b}, h}:
      (Inr{(%e : S.Yes(S.Spots.miss(_, Gc.Spot{id, S.Record.words()})); b)}, old.cells(rest, js, cs, ds, e, h))

def own.at(+l: Nat, +own: Own(), +c: Ss.Call, +e: Ss.Call, +es: Es(), +xs: Ts(), +ys: Ts(), +x: S.Task, h: Gc.Alt({Nc.Runs(l, own, e, es) == x : S.Task}, Sides(xs, ys, x))) -> Gc.Alt({Tl.Task.hand(x) == S.Hand.runs{l} : S.Hand}, Sk.Has(At(xs, Nc.Runs(l, own, c, es), ys), x)):
  match h:
    case Inl{q}:
      Inl{Equal.cong(S.Task, S.Hand, t => Tl.Task.hand(t), x, Nc.Runs(l, own, e, es), Equal.sym(S.Task, Nc.Runs(l, own, e, es), x, q))}
    case Inr{k}:
      Inr{sides(xs, Nc.Runs(l, own, c, es), ys, x, k)}

def others(vs: Ts(), +l: Nat, +own: Own(), +c: Ss.Call, +e: Ss.Call, +es: Es(), +xs: Ts(), +ys: Ts(), h: Sk.Others(vs, l, At(xs, Nc.Runs(l, own, e, es), ys))) -> Sk.Others(vs, l, At(xs, Nc.Runs(l, own, c, es), ys)):
  match vs h:
    case Nil{} _:
      Unit{}
    case Con{+x, rest} Tuple{Inl{a}, h}:
      (Inl{a}, others(rest, l, own, c, e, es, xs, ys, h))
    case Con{+x, rest} Tuple{Inr{b}, h}:
      (own.at(l, own, c, e, es, xs, ys, x, split(xs, Nc.Runs(l, own, e, es), ys, x, b)), others(rest, l, own, c, e, es, xs, ys, h))

def others.more(vs: Ts(), +l: Nat, +x: S.Task, +ts: Ts(), h: Sk.Others(vs, l, ts)) -> Sk.Others(vs, l, Con{x, ts}):
  match vs h:
    case Nil{} _:
      Unit{}
    case Con{+y, rest} Tuple{Inl{a}, h}:
      (Inl{a}, others.more(rest, l, x, ts, h))
    case Con{+y, rest} Tuple{Inr{b}, h}:
      (Inr{Inr{b}}, others.more(rest, l, x, ts, h))

def others.self(ts: Ts(), +l: Nat) -> Sk.Others(ts, l, ts):
  match ts:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      (Inr{Inl{{==}}}, others.more(rest, l, x, rest, others.self(rest, l)))

def took.not(own: Own(), +l: Nat, +e: Ss.Call, +es: Es(), +own2: Own(), +fs: Es(), k: Sk.Took(own, Nc.Runs(l, own, e, es), own2, fs)) -> Empty:
  match own k:
    case None{} k:
      k
    case Some{S.Own{_, _, _}} k:
      k

def took.at(+xs: Ts(), +ys: Ts(), +l: Nat, +own: Own(), +c: Ss.Call, +e: Ss.Call, +es: Es(), +own2: Own(), +fs: Es(), +t: S.Task, k: Sk.Took(own, t, own2, fs), h: Gc.Alt({Nc.Runs(l, own, e, es) == t : S.Task}, Sides(xs, ys, t))) -> Gc.And(Sk.Has(At(xs, Nc.Runs(l, own, c, es), ys), t), Sk.Took(own, t, own2, fs)):
  match h:
    case Inl{q}:
      Empty.absurd(Gc.And(Sk.Has(At(xs, Nc.Runs(l, own, c, es), ys), t), Sk.Took(own, t, own2, fs)), took.not(own, l, e, es, own2, fs, (%Equal.sym(S.Task, Nc.Runs(l, own, e, es), t, q) : Sk.Took(own, _, own2, fs); k)))
    case Inr{s}:
      (sides(xs, Nc.Runs(l, own, c, es), ys, t, s), k)

def Kept(+own: Own(), +es: Es(), +own2: Own(), +fs: Es(), +cs: S.Cells, +ts: Ts()) -> Data:
  Gc.Alt(Sk.Same(own, es, own2, fs, cs), Hp.Ex(S.Task, t => Gc.And(Sk.Has(ts, t), Sk.Took(own, t, own2, fs))))

def kept(+xs: Ts(), +ys: Ts(), +l: Nat, +own: Own(), +c: Ss.Call, +e: Ss.Call, +es: Es(), +own2: Own(), +fs: Es(), +cs: S.Cells, +ds: S.Cells, +nt: {N.Cells.notes(ds) == N.Cells.notes(cs) : List<&2, Gc.Spot>}, h: Kept(own, es, own2, fs, ds, At(xs, Nc.Runs(l, own, e, es), ys))) -> Kept(own, es, own2, fs, cs, At(xs, Nc.Runs(l, own, c, es), ys)):
  match h:
    case Inl{Tuple{a, b}}:
      Inl{(a, old.cells(S.Entries.ids(fs), S.Entries.ids(es), cs, ds, nt, b))}
    case Inr{Tuple{+t, Tuple{a, b}}}:
      Inr{(t, took.at(xs, ys, l, own, c, e, es, own2, fs, t, b, split(xs, Nc.Runs(l, own, e, es), ys, t, a)))}

def Task.own(t: S.Task) -> Own():
  match t:
    case S.Task{o, _, _, _}:
      o

def Task.entries(t: S.Task) -> Es():
  match t:
    case S.Task{_, _, _, es}:
      es

def on(+xs: Ts(), +ys: Ts(), +l: Nat, +own: Own(), +c: Ss.Call, +e: Ss.Call, +es: Es(), +cs: S.Cells, +ds: S.Cells, +vs: Ts(), +nt: {N.Cells.notes(ds) == N.Cells.notes(cs) : List<&2, Gc.Spot>}, +own1: Own(), +c1: Ss.Call, +es1: Es(), +own2: Own(), +e2: Ss.Call, +fs: Es(), h2: Sk.Has(vs, Nc.Runs(l, own2, e2, fs)),
  o: Sk.Others(vs, l, At(xs, Nc.Runs(l, own, e, es), ys)), k: Kept(own1, es1, own2, fs, ds, At(xs, Nc.Runs(l, own, e, es), ys)), +q: {Nc.Runs(l, own, e, es) == Nc.Runs(l, own1, c1, es1) : S.Task}) -> Sk.Tasked.on(l, cs, At(xs, Nc.Runs(l, own, c, es), ys), vs):
  +qo = {Equal.cong(S.Task, Own(), t => Task.own(t), Nc.Runs(l, own1, c1, es1), Nc.Runs(l, own, e, es), Equal.sym(S.Task, Nc.Runs(l, own, e, es), Nc.Runs(l, own1, c1, es1), q)) : {own1 == own : Own()}}
  +qe = {Equal.cong(S.Task, Es(), t => Task.entries(t), Nc.Runs(l, own1, c1, es1), Nc.Runs(l, own, e, es), Equal.sym(S.Task, Nc.Runs(l, own, e, es), Nc.Runs(l, own1, c1, es1), q)) : {es1 == es : Es()}}
  (own, (c, (es, (own2, (e2, (fs, ((has.mid(xs, Nc.Runs(l, own, c, es), ys), h2), (others(vs, l, own, c, e, es, xs, ys, o), kept(xs, ys, l, own, c, e, es, own2, fs, cs, ds, nt,
    (%qo : Kept(_, es, own2, fs, ds, At(xs, Nc.Runs(l, own, e, es), ys)); (%qe : Kept(own1, _, own2, fs, ds, At(xs, Nc.Runs(l, own, e, es), ys)); k)))))))))))

# the jump alone
def jump(+xs: Ts(), +ys: Ts(), +l: Nat, +own: Own(), +c: Ss.Call, +e: Ss.Call, +es: Es(), +cs: S.Cells) -> Sk.Tasked.on(l, cs, At(xs, Nc.Runs(l, own, c, es), ys), At(xs, Nc.Runs(l, own, e, es), ys)):
  (own, (c, (es, (own, (e, (es, ((has.mid(xs, Nc.Runs(l, own, c, es), ys), has.mid(xs, Nc.Runs(l, own, e, es), ys)),
    (others(At(xs, Nc.Runs(l, own, e, es), ys), l, own, c, e, es, xs, ys, others.self(At(xs, Nc.Runs(l, own, e, es), ys), l)), Inl{({==}, old.self(S.Entries.ids(es), cs))}))))))))

# LEMMA
def tasked(+xs: Ts(), +ys: Ts(), +l: Nat, +own: Own(), +c: Ss.Call, +e: Ss.Call, +es: Es(), +cs: S.Cells, +ds: S.Cells, +vs: Ts(), +nt: {N.Cells.notes(ds) == N.Cells.notes(cs) : List<&2, Gc.Spot>}, +o: Once(At(xs, Nc.Runs(l, own, e, es), ys)), h: Sk.Tasked(Some{ds}, l, At(xs, Nc.Runs(l, own, e, es), ys), vs)) ->
  Sk.Tasked(Some{cs}, l, At(xs, Nc.Runs(l, own, c, es), ys), vs):
  match h:
    case Inl{q}:
      Inr{(%Equal.sym(Ts(), vs, At(xs, Nc.Runs(l, own, e, es), ys), q) : Sk.Tasked.on(l, cs, At(xs, Nc.Runs(l, own, c, es), ys), _); jump(xs, ys, l, own, c, e, es, cs))}
    case Inr{Tuple{+own1, Tuple{+c1, Tuple{+es1, Tuple{+own2, Tuple{+e2, Tuple{+fs, Tuple{Tuple{h1, h2}, Tuple{ot, k}}}}}}}}}:
      Inr{on(xs, ys, l, own, c, e, es, cs, ds, vs, nt, own1, c1, es1, own2, e2, fs, h2, ot, k, one.of(xs, own, S.Point.call{e}, es, ys, l, own1, S.Point.call{c1}, es1, o, split(xs, Nc.Runs(l, own, e, es), ys, Nc.Runs(l, own1, c1, es1), h1)))}
