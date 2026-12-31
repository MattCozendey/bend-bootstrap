# One task among all, at a jump: who has what
# ===========================================
#
# Nice is the part of T.All.fine that is about numbers and names. It is Data. Each jump keeps it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_state.bend as T
import ./lanes_tasks.bend as Tk
import ./lanes_all.bend as S
import ./lanes_all_lists.bend as L
import ./lanes_all_proof.bend as P
import ./lanes_all_more.bend as M
import ./lanes_jump_tasks.bend as J

def Nice(+ts: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>) -> Data:
  Gc.And(T.All.once(T.All{ts, ss, ck}), T.Named.agree(P.Named(ts, ss)))

# one task becomes another one for the same work
def nice.put(+xs: P.Ts(), +t: T.Task, +u: T.Task, +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, h: Nice(S.Tasks.at(xs, t, ys), ss, ck), +e: {S.Task.own(u) == S.Task.own(t) : Maybe<&2, T.Own>}, +b: S.Hand.suits(S.Task.own(u), S.Task.hand(u)),
  l: L.Once(T.Tasks.lanes(S.Tasks.at(xs, u, ys))), w: L.Once(T.Tasks.wants(S.Tasks.at(xs, u, ys))), +a: S.All.has(S.Task.names(u), S.Task.names(t))) -> Nice(S.Tasks.at(xs, u, ys), ss, ck):
  ((c1, (c2, (_, (c4, _)))), h4) = h
  ((P.lead.swap(xs, t, u, ys, e, b, c1), (P.help.rest(xs, t, u, ys, e, b, c2), (l, ((%P.owns.swap(xs, t, u, ys, e) : L.Once(L.On(_, T.Said.ids(ss))); c4), w)))),
    L.one.sub(P.Named(S.Tasks.at(xs, u, ys), ss), P.Named(S.Tasks.at(xs, t, ys), ss), P.named.swap(xs, t, u, ys, ss, a), h4))

def nice.lanes(-ts: P.Ts(), -ss: J.Saids(), -ck: Maybe<&2, Ss.Call>, h: Nice(ts, ss, ck)) -> L.Once(T.Tasks.lanes(ts)):
  ((_, (_, (c, _))), _) = h
  c

def nice.wants(-ts: P.Ts(), -ss: J.Saids(), -ck: Maybe<&2, Ss.Call>, h: Nice(ts, ss, ck)) -> L.Once(T.Tasks.wants(ts)):
  ((_, (_, (_, (_, c)))), _) = h
  c

def nice.named(-ts: P.Ts(), -ss: J.Saids(), -ck: Maybe<&2, Ss.Call>, h: Nice(ts, ss, ck)) -> T.Named.agree(P.Named(ts, ss)):
  (_, c) = h
  c

# Whose hand a task can have
# --------------------------

def suits.lead(own: Maybe<&2, T.Own>, h: T.Hand, +p: T.Point, +es: J.Entries(), +ys: P.Ts(), a: T.Tasks.lead(Con{T.Task{own, h, p, es}, ys})) -> S.Hand.suits(own, h):
  match own h:
    case None{} T.Hand.runs{+l}:
      a
    case None{} T.Hand.parks{}:
      Unit{}
    case None{} T.Hand.leaves{+l}:
      a
    case None{} T.Hand.left{}:
      a
    case Some{+o} T.Hand.runs{+l}:
      Unit{}
    case Some{+o} T.Hand.parks{}:
      a
    case Some{+o} T.Hand.leaves{+l}:
      Unit{}
    case Some{+o} T.Hand.left{}:
      Unit{}

def suits.help(-own: Maybe<&2, T.Own>, -h: T.Hand, -p: T.Point, -es: J.Entries(), -ys: P.Ts(), a: Gc.And(P.Helper(T.Task{own, h, p, es}), T.Tasks.help(ys))) -> S.Hand.suits(own, h):
  ((_, b), _) = a
  b

def suits.tail(-x: T.Task, -rest: P.Ts(), -own: Maybe<&2, T.Own>, -h: T.Hand, -p: T.Point, -es: J.Entries(), -ys: P.Ts(), a: Gc.And(P.Helper(x), T.Tasks.help(S.Tasks.at(rest, T.Task{own, h, p, es}, ys))), f: T.Tasks.help(S.Tasks.at(rest, T.Task{own, h, p, es}, ys)) -> S.Hand.suits(own, h)) -> S.Hand.suits(own, h):
  (_, b) = a
  f(b)

def suits.in(xs: P.Ts(), +own: Maybe<&2, T.Own>, +h: T.Hand, +p: T.Point, +es: J.Entries(), +ys: P.Ts(), a: T.Tasks.help(S.Tasks.at(xs, T.Task{own, h, p, es}, ys))) -> S.Hand.suits(own, h):
  match xs:
    case Nil{}:
      suits.help(own, h, p, es, ys, P.help.con(T.Task{own, h, p, es}, ys, a))
    case Con{+x, +rest}:
      suits.tail(x, rest, own, h, p, es, ys, P.help.con(x, S.Tasks.at(rest, T.Task{own, h, p, es}, ys), a), k => suits.in(rest, own, h, p, es, ys, k))

def suits.at(xs: P.Ts(), +own: Maybe<&2, T.Own>, +h: T.Hand, +p: T.Point, +es: J.Entries(), +ys: P.Ts(), a: T.Tasks.lead(S.Tasks.at(xs, T.Task{own, h, p, es}, ys)), b: T.Tasks.help(T.Tasks.rest(S.Tasks.at(xs, T.Task{own, h, p, es}, ys)))) -> S.Hand.suits(own, h):
  match xs:
    case Nil{}:
      suits.lead(own, h, p, es, ys, a)
    case Con{+x, +rest}:
      suits.in(rest, own, h, p, es, ys, b)

def suits(+xs: P.Ts(), +own: Maybe<&2, T.Own>, +h: T.Hand, +p: T.Point, +es: J.Entries(), +ys: P.Ts(), -ss: J.Saids(), -ck: Maybe<&2, Ss.Call>, a: Nice(S.Tasks.at(xs, T.Task{own, h, p, es}, ys), ss, ck)) -> S.Hand.suits(own, h):
  ((c1, (c2, _)), _) = a
  suits.at(xs, own, h, p, es, ys, c1, c2)

# The lanes
# ---------

def few.one(+l: Nat) -> S.Few([l], [l]):
  K.and.i(Nat.is_le(S.Count([l], l), S.Count([l], l)), True{}, K.le.refl(S.Count([l], l)), {==})

def few.lane(h: T.Hand) -> S.Few(T.Hand.lane(h), T.Hand.lane(h)):
  match h:
    case T.Hand.runs{+l}:
      few.one(l)
    case T.Hand.leaves{+l}:
      few.one(l)
    case T.Hand.parks{}:
      {==}
    case T.Hand.left{}:
      {==}

def few.waits(own: Maybe<&2, T.Own>, +l: Nat) -> S.Few(T.Hand.lane(J.Hand.waits(own, l)), [l]):
  match own:
    case None{}:
      {==}
    case Some{_}:
      few.one(l)

def suits.waits(own: Maybe<&2, T.Own>, +l: Nat) -> S.Hand.suits(own, J.Hand.waits(own, l)):
  match own:
    case None{}:
      Unit{}
    case Some{_}:
      Unit{}

def suits.runs(own: Maybe<&2, T.Own>, +l: Nat, a: J.Lane.suits(own, l)) -> S.Hand.suits(own, T.Hand.runs{l}):
  match own:
    case None{}:
      a
    case Some{_}:
      Unit{}

def suits.left(own: Maybe<&2, T.Own>, +l: Nat, a: S.Hand.suits(own, T.Hand.leaves{l})) -> S.Hand.suits(own, T.Hand.left{}):
  match own:
    case None{}:
      a
    case Some{_}:
      Unit{}

# the hand stays
def lanes.stay(+xs: P.Ts(), +own: Maybe<&2, T.Own>, +h: T.Hand, +p: T.Point, +es: J.Entries(), +q: T.Point, +us: J.Entries(), +ys: P.Ts(), a: L.Once(T.Tasks.lanes(S.Tasks.at(xs, T.Task{own, h, p, es}, ys)))) -> L.Once(T.Tasks.lanes(S.Tasks.at(xs, T.Task{own, h, q, us}, ys))):
  P.lanes.once(xs, T.Task{own, h, p, es}, T.Task{own, h, q, us}, ys, few.lane(h), a)

# the lane l goes on with it
def lanes.goes(+xs: P.Ts(), +own: Maybe<&2, T.Own>, +h: T.Hand, +p: T.Point, +es: J.Entries(), +l: Nat, +q: T.Point, +us: J.Entries(), +ys: P.Ts(), b: J.Lane.goes(h, S.Tasks.at(xs, T.Task{own, h, p, es}, ys), l), +a: L.Once(T.Tasks.lanes(S.Tasks.at(xs, T.Task{own, h, p, es}, ys)))) ->
  L.Once(T.Tasks.lanes(S.Tasks.at(xs, T.Task{own, T.Hand.runs{l}, q, us}, ys))):
  match b:
    case Inl{+e}:
      P.lanes.once(xs, T.Task{own, h, p, es}, T.Task{own, T.Hand.runs{l}, q, us}, ys, (%Equal.sym(T.Hand, h, T.Hand.leaves{l}, e) : S.Few([l], T.Hand.lane(_)); few.one(l)), a)
    case Inr{+n}:
      P.lanes.take(xs, T.Task{own, h, p, es}, T.Task{own, T.Hand.runs{l}, q, us}, ys, l, {==}, L.has.none(T.Tasks.lanes(S.Tasks.at(xs, T.Task{own, h, p, es}, ys)), l, n), a)

# a lane that is there once is not there without its task
def lane.gone(+xs: P.Ts(), +w: T.Task, +ys: P.Ts(), +l: Nat, +e: {T.Hand.lane(S.Task.hand(w)) == [l] : L.Nums()}, a: L.Once(T.Tasks.lanes(S.Tasks.at(xs, w, ys)))) -> M.Zero(L.On(T.Tasks.lanes(xs), T.Tasks.lanes(ys)), l):
  L.rest.none(T.Tasks.lanes(xs), l, T.Tasks.lanes(ys), (%e : L.Once(L.On(T.Tasks.lanes(xs), L.On(_, T.Tasks.lanes(ys)))); %P.lanes.at(xs, w, ys) : L.Once(_); a))

def lane.free(+xs: P.Ts(), +w: T.Task, +ys: P.Ts(), +l: Nat, +e: {T.Hand.lane(S.Task.hand(w)) == [l] : L.Nums()}, a: L.Once(T.Tasks.lanes(S.Tasks.at(xs, w, ys)))) -> J.Lane.none(P.Join(xs, ys), l):
  L.none.has(T.Tasks.lanes(P.Join(xs, ys)), l, (%Equal.sym(L.Nums(), T.Tasks.lanes(P.Join(xs, ys)), L.On(T.Tasks.lanes(xs), T.Tasks.lanes(ys)), P.lanes.app(xs, ys)) : M.Zero(_, l); lane.gone(xs, w, ys, l, e, a)))

# nor when the task has no lane any more
def lane.away(+xs: P.Ts(), +w: T.Task, +u: T.Task, +ys: P.Ts(), +l: Nat, +e: {T.Hand.lane(S.Task.hand(w)) == [l] : L.Nums()}, +f: {T.Hand.lane(S.Task.hand(u)) == Nil{} : L.Nums()}, a: L.Once(T.Tasks.lanes(S.Tasks.at(xs, w, ys)))) -> J.Lane.none(S.Tasks.at(xs, u, ys), l):
  L.none.has(T.Tasks.lanes(S.Tasks.at(xs, u, ys)), l, (%Equal.sym(L.Nums(), T.Tasks.lanes(S.Tasks.at(xs, u, ys)), L.On(T.Tasks.lanes(xs), L.On(T.Hand.lane(S.Task.hand(u)), T.Tasks.lanes(ys))), P.lanes.at(xs, u, ys)) : M.Zero(_, l);
    %Equal.sym(L.Nums(), T.Hand.lane(S.Task.hand(u)), Nil{}, f) : M.Zero(L.On(T.Tasks.lanes(xs), L.On(_, T.Tasks.lanes(ys))), l); lane.gone(xs, w, ys, l, e, a)))

# The offers that a task wants
# ----------------------------

def ids.app(es: J.Entries(), +us: J.Entries()) -> {T.Entries.ids(List.append(&2, T.Entry, es, us)) == L.On(T.Entries.ids(es), T.Entries.ids(us)) : L.Nums()}:
  match es:
    case Nil{}:
      {==}
    case Con{T.Entry.closed{_, _}, +rest}:
      ids.app(rest, us)
    case Con{T.Entry{+id, _, _, _}, +rest}:
      Equal.cong(L.Nums(), L.Nums(), z => Con{id, z}, T.Entries.ids(List.append(&2, T.Entry, rest, us)), L.On(T.Entries.ids(rest), T.Entries.ids(us)), ids.app(rest, us))

def names.app(es: J.Entries(), +us: J.Entries()) -> {S.Entries.names(List.append(&2, T.Entry, es, us)) == L.Join(S.Entries.names(es), S.Entries.names(us)) : L.Names()}:
  match es:
    case Nil{}:
      {==}
    case Con{T.Entry.closed{_, _}, +rest}:
      names.app(rest, us)
    case Con{T.Entry{+id, +o, _, _}, +rest}:
      Equal.cong(L.Names(), L.Names(), z => Con{T.Named{id, o}, z}, S.Entries.names(List.append(&2, T.Entry, rest, us)), L.Join(S.Entries.names(rest), S.Entries.names(us)), names.app(rest, us))

def few.first(+a: L.Nums(), +b: L.Nums()) -> S.Few(a, L.On(a, b)):
  %K.app.nil(Nat, b) : S.Few(a, L.On(a, _))
  %K.app.nil(Nat, a) : {S.Each.few(a, _, L.On(a, L.On(b, Nil{}))) == True{} : Bool}
  L.part.each(a, a, Nil{}, b, Nil{}, {==})

# what a task wants is ws
def wants.eq(+xs: P.Ts(), +t: T.Task, +ys: P.Ts(), +ws: L.Nums(), +e: {S.Task.wants(t) == ws : L.Nums()}, a: L.Once(T.Tasks.wants(S.Tasks.at(xs, t, ys)))) -> L.Once(L.On(T.Tasks.wants(xs), L.On(ws, T.Tasks.wants(ys)))):
  %e : L.Once(L.On(T.Tasks.wants(xs), L.On(_, T.Tasks.wants(ys))))
  %P.wants.at(xs, t, ys) : L.Once(_)
  a

def wants.of(+xs: P.Ts(), +t: T.Task, +ys: P.Ts(), +ws: L.Nums(), +e: {S.Task.wants(t) == ws : L.Nums()}, a: L.Once(L.On(T.Tasks.wants(xs), L.On(ws, T.Tasks.wants(ys))))) -> L.Once(T.Tasks.wants(S.Tasks.at(xs, t, ys))):
  %Equal.sym(L.Nums(), T.Tasks.wants(S.Tasks.at(xs, t, ys)), L.On(T.Tasks.wants(xs), L.On(S.Task.wants(t), T.Tasks.wants(ys))), P.wants.at(xs, t, ys)) : L.Once(_)
  %Equal.sym(L.Nums(), S.Task.wants(t), ws, e) : L.Once(L.On(T.Tasks.wants(xs), L.On(_, T.Tasks.wants(ys))))
  a

# the last number of w comes first, and back
def once.front(+a: L.Nums(), +w: L.Nums(), +id: Nat, +b: L.Nums(), +h: L.Once(L.On(a, L.On(L.On(w, [id]), b)))) -> L.Once(L.On(a, L.On(Con{id, w}, b))):
  +k = {(%M.last.shift(a, w, id, b) : L.Once(_); h) : L.Once(L.On(L.On(a, w), Con{id, b}))}
  L.more.once(a, id, L.On(w, b), (%L.on.on(a, w, b) : M.Zero(_, id); L.rest.none(L.On(a, w), id, b, k)), (%L.on.on(a, w, b) : L.Once(_); L.less.once(L.On(a, w), id, b, k)))

def once.back(+a: L.Nums(), +w: L.Nums(), +id: Nat, +b: L.Nums(), +h: L.Once(L.On(a, L.On(Con{id, w}, b)))) -> L.Once(L.On(a, L.On(L.On(w, [id]), b))):
  +e = {L.on.on(a, w, b) : {L.On(L.On(a, w), b) == L.On(a, L.On(w, b)) : L.Nums()}}
  %Equal.sym(L.Nums(), L.On(a, L.On(L.On(w, [id]), b)), L.On(L.On(a, w), Con{id, b}), M.last.shift(a, w, id, b)) : L.Once(_)
  L.more.once(L.On(a, w), id, b, (%Equal.sym(L.Nums(), L.On(L.On(a, w), b), L.On(a, L.On(w, b)), e) : M.Zero(_, id); L.rest.none(a, id, L.On(w, b), h)), (%Equal.sym(L.Nums(), L.On(L.On(a, w), b), L.On(a, L.On(w, b)), e) : L.Once(_); L.less.once(a, id, L.On(w, b), h)))

# What a task names
# -----------------

def names.with(+own: Maybe<&2, T.Own>, +as: L.Names(), +bs: L.Names(), +h: S.All.has(as, bs)) -> S.All.has(L.Join(S.Own.names(own), as), L.Join(S.Own.names(own), bs)):
  L.all.join(S.Own.names(own), as, L.Join(S.Own.names(own), bs), L.all.l(S.Own.names(own), bs), L.all.trans(as, bs, L.Join(S.Own.names(own), bs), h, L.all.r(S.Own.names(own), bs)))

# The kinds
# ---------

# the hand and the frames that wait stay, or some of the last ones go
def nice.runs(+xs: P.Ts(), +own: Maybe<&2, T.Own>, +l: Nat, +c: Ss.Call, +d: Ss.Call, +es: J.Entries(), +more: J.Entries(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +h: Nice(S.Tasks.at(xs, T.Task{own, T.Hand.runs{l}, T.Point.call{c}, List.append(&2, T.Entry, es, more)}, ys), ss, ck)) ->
  Nice(S.Tasks.at(xs, T.Task{own, T.Hand.runs{l}, T.Point.call{d}, es}, ys), ss, ck):
  +t : T.Task = T.Task{own, T.Hand.runs{l}, T.Point.call{c}, List.append(&2, T.Entry, es, more)}
  +u : T.Task = T.Task{own, T.Hand.runs{l}, T.Point.call{d}, es}
  nice.put(xs, t, u, ys, ss, ck, h, {==}, suits(xs, own, T.Hand.runs{l}, T.Point.call{c}, List.append(&2, T.Entry, es, more), ys, ss, ck, h), lanes.stay(xs, own, T.Hand.runs{l}, T.Point.call{c}, List.append(&2, T.Entry, es, more), T.Point.call{d}, es, ys, nice.lanes(S.Tasks.at(xs, t, ys), ss, ck, h)),
    P.wants.once(xs, t, u, ys, (%Equal.sym(L.Nums(), T.Entries.ids(List.append(&2, T.Entry, es, more)), L.On(T.Entries.ids(es), T.Entries.ids(more)), ids.app(es, more)) : S.Few(T.Entries.ids(es), _); few.first(T.Entries.ids(es), T.Entries.ids(more))), nice.wants(S.Tasks.at(xs, t, ys), ss, ck, h)),
    names.with(own, S.Entries.names(es), S.Entries.names(List.append(&2, T.Entry, es, more)), (%Equal.sym(L.Names(), S.Entries.names(List.append(&2, T.Entry, es, more)), L.Join(S.Entries.names(es), S.Entries.names(more)), names.app(es, more)) : S.All.has(S.Entries.names(es), _); L.all.l(S.Entries.names(es), S.Entries.names(more)))))

def nice.waits(+xs: P.Ts(), +own: Maybe<&2, T.Own>, +l: Nat, +c: Ss.Call, +id: Nat, +o: T.Offer, +q: T.Phase, +r: Nc.Beside, +fs: T.Frames(), +es: J.Entries(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>,
  +h: Nice(S.Tasks.at(xs, T.Task{own, T.Hand.runs{l}, T.Point.call{c}, List.append(&2, T.Entry, es, [T.Entry{id, o, q, fs}])}, ys), ss, ck)) -> Nice(S.Tasks.at(xs, T.Task{own, J.Hand.waits(own, l), T.Point.waits{id, o, r, fs}, es}, ys), ss, ck):
  +e1 = List.append(&2, T.Entry, es, [T.Entry{id, o, q, fs}])
  +t : T.Task = T.Task{own, T.Hand.runs{l}, T.Point.call{c}, e1}
  +u : T.Task = T.Task{own, J.Hand.waits(own, l), T.Point.waits{id, o, r, fs}, es}
  nice.put(xs, t, u, ys, ss, ck, h, {==}, suits.waits(own, l), P.lanes.once(xs, t, u, ys, few.waits(own, l), nice.lanes(S.Tasks.at(xs, t, ys), ss, ck, h)),
    wants.of(xs, u, ys, Con{id, T.Entries.ids(es)}, {==}, once.front(T.Tasks.wants(xs), T.Entries.ids(es), id, T.Tasks.wants(ys), wants.eq(xs, t, ys, L.On(T.Entries.ids(es), [id]), ids.app(es, [T.Entry{id, o, q, fs}]), nice.wants(S.Tasks.at(xs, t, ys), ss, ck, h)))),
    names.with(own, Con{T.Named{id, o}, S.Entries.names(es)}, S.Entries.names(e1), (%Equal.sym(L.Names(), S.Entries.names(e1), L.Join(S.Entries.names(es), [T.Named{id, o}]), names.app(es, [T.Entry{id, o, q, fs}])) : S.All.has(Con{T.Named{id, o}, S.Entries.names(es)}, _);
      (L.has.r(S.Entries.names(es), [T.Named{id, o}], T.Named{id, o}, Inl{{==}}), L.all.l(S.Entries.names(es), [T.Named{id, o}])))))

def nice.gets(+xs: P.Ts(), +own: Maybe<&2, T.Own>, +h0: T.Hand, +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: T.Frames(), +es: J.Entries(), +l: Nat, +d: Ss.Call, +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>,
  +h: Nice(S.Tasks.at(xs, T.Task{own, h0, T.Point.waits{id, o, r, fs}, es}, ys), ss, ck), +a: J.Lane.suits(own, l), +b: J.Lane.goes(h0, S.Tasks.at(xs, T.Task{own, h0, T.Point.waits{id, o, r, fs}, es}, ys), l)) -> Nice(S.Tasks.at(xs, T.Task{own, T.Hand.runs{l}, T.Point.call{d}, es}, ys), ss, ck):
  +t : T.Task = T.Task{own, h0, T.Point.waits{id, o, r, fs}, es}
  +u : T.Task = T.Task{own, T.Hand.runs{l}, T.Point.call{d}, es}
  nice.put(xs, t, u, ys, ss, ck, h, {==}, suits.runs(own, l, a), lanes.goes(xs, own, h0, T.Point.waits{id, o, r, fs}, es, l, T.Point.call{d}, es, ys, b, nice.lanes(S.Tasks.at(xs, t, ys), ss, ck, h)),
    wants.of(xs, u, ys, T.Entries.ids(es), {==}, L.less.once(T.Tasks.wants(xs), id, L.On(T.Entries.ids(es), T.Tasks.wants(ys)), wants.eq(xs, t, ys, Con{id, T.Entries.ids(es)}, {==}, nice.wants(S.Tasks.at(xs, t, ys), ss, ck, h)))),
    names.with(own, S.Entries.names(es), Con{T.Named{id, o}, S.Entries.names(es)}, L.all.weak(S.Entries.names(es), T.Named{id, o}, S.Entries.names(es), L.all.refl(S.Entries.names(es)))))

def nice.alone(+xs: P.Ts(), +h0: T.Hand, +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: T.Frames(), +es: J.Entries(), +d: Ss.Call, +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>,
  +h: Nice(S.Tasks.at(xs, T.Task{None{}, h0, T.Point.waits{id, o, r, fs}, es}, ys), ss, ck), +b: J.Lane.none(S.Tasks.at(xs, T.Task{None{}, h0, T.Point.waits{id, o, r, fs}, es}, ys), 0n)) -> Nice(S.Tasks.at(xs, T.Task{None{}, T.Hand.runs{0n}, T.Point.call{d}, List.append(&2, T.Entry, es, [T.Entry{id, o, T.Phase.self{r}, fs}])}, ys), ss, ck):
  +e1 = List.append(&2, T.Entry, es, [T.Entry{id, o, T.Phase.self{r}, fs}])
  +t : T.Task = T.Task{None{}, h0, T.Point.waits{id, o, r, fs}, es}
  +u : T.Task = T.Task{None{}, T.Hand.runs{0n}, T.Point.call{d}, e1}
  nice.put(xs, t, u, ys, ss, ck, h, {==}, {==}, lanes.goes(xs, None{}, h0, T.Point.waits{id, o, r, fs}, es, 0n, T.Point.call{d}, e1, ys, Inr{b}, nice.lanes(S.Tasks.at(xs, t, ys), ss, ck, h)),
    wants.of(xs, u, ys, L.On(T.Entries.ids(es), [id]), ids.app(es, [T.Entry{id, o, T.Phase.self{r}, fs}]), once.back(T.Tasks.wants(xs), T.Entries.ids(es), id, T.Tasks.wants(ys), wants.eq(xs, t, ys, Con{id, T.Entries.ids(es)}, {==}, nice.wants(S.Tasks.at(xs, t, ys), ss, ck, h)))),
    (%Equal.sym(L.Names(), S.Entries.names(e1), L.Join(S.Entries.names(es), [T.Named{id, o}]), names.app(es, [T.Entry{id, o, T.Phase.self{r}, fs}])) : S.All.has(_, Con{T.Named{id, o}, S.Entries.names(es)});
      L.all.join(S.Entries.names(es), [T.Named{id, o}], Con{T.Named{id, o}, S.Entries.names(es)}, L.all.weak(S.Entries.names(es), T.Named{id, o}, S.Entries.names(es), L.all.refl(S.Entries.names(es))), (Inl{{==}}, Unit{}))))

# other entries with the same numbers and names
def nice.same(+xs: P.Ts(), +own: Maybe<&2, T.Own>, +h0: T.Hand, +p: T.Point, +es: J.Entries(), +us: J.Entries(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +h: Nice(S.Tasks.at(xs, T.Task{own, h0, p, es}, ys), ss, ck),
  +a: {T.Entries.ids(us) == T.Entries.ids(es) : L.Nums()}, +b: {S.Entries.names(us) == S.Entries.names(es) : L.Names()}) -> Nice(S.Tasks.at(xs, T.Task{own, h0, p, us}, ys), ss, ck):
  +t : T.Task = T.Task{own, h0, p, es}
  +u : T.Task = T.Task{own, h0, p, us}
  nice.put(xs, t, u, ys, ss, ck, h, {==}, suits(xs, own, h0, p, es, ys, ss, ck, h), lanes.stay(xs, own, h0, p, es, p, us, ys, nice.lanes(S.Tasks.at(xs, t, ys), ss, ck, h)),
    wants.of(xs, u, ys, L.On(T.Point.ids(p), T.Entries.ids(es)), Equal.cong(L.Nums(), L.Nums(), z => L.On(T.Point.ids(p), z), T.Entries.ids(us), T.Entries.ids(es), a), wants.eq(xs, t, ys, L.On(T.Point.ids(p), T.Entries.ids(es)), {==}, nice.wants(S.Tasks.at(xs, t, ys), ss, ck, h))),
    (%Equal.sym(L.Names(), S.Entries.names(us), S.Entries.names(es), b) : S.All.has(L.Join(S.Own.names(own), L.Join(S.Point.names(p), _)), S.Task.names(t)); L.all.refl(S.Task.names(t))))

def nice.closes(+xs: P.Ts(), +own: Maybe<&2, T.Own>, +h0: T.Hand, +p: T.Point, +es: J.Entries(), +f: Fl.Frame, +fs: T.Frames(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +h: Nice(S.Tasks.at(xs, T.Task{own, h0, p, es}, ys), ss, ck)) ->
  Nice(S.Tasks.at(xs, T.Task{own, h0, p, List.append(&2, T.Entry, es, [T.Entry.closed{f, fs}])}, ys), ss, ck):
  nice.same(xs, own, h0, p, es, List.append(&2, T.Entry, es, [T.Entry.closed{f, fs}]), ys, ss, ck, h,
    Equal.trans(L.Nums(), T.Entries.ids(List.append(&2, T.Entry, es, [T.Entry.closed{f, fs}])), L.On(T.Entries.ids(es), Nil{}), T.Entries.ids(es), ids.app(es, [T.Entry.closed{f, fs}]), K.app.nil(Nat, T.Entries.ids(es))),
    Equal.trans(L.Names(), S.Entries.names(List.append(&2, T.Entry, es, [T.Entry.closed{f, fs}])), L.Join(S.Entries.names(es), Nil{}), S.Entries.names(es), names.app(es, [T.Entry.closed{f, fs}]), K.app.nil(T.Named, S.Entries.names(es))))

def nice.given(+xs: P.Ts(), +own: Maybe<&2, T.Own>, +h0: T.Hand, +p: T.Point, +es: J.Entries(), +id: Nat, +o: T.Offer, +q: T.Phase, +z: T.Phase, +fs: T.Frames(), +more: J.Entries(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>,
  +h: Nice(S.Tasks.at(xs, T.Task{own, h0, p, List.append(&2, T.Entry, es, Con{T.Entry{id, o, q, fs}, more})}, ys), ss, ck)) -> Nice(S.Tasks.at(xs, T.Task{own, h0, p, List.append(&2, T.Entry, es, Con{T.Entry{id, o, z, fs}, more})}, ys), ss, ck):
  nice.same(xs, own, h0, p, List.append(&2, T.Entry, es, Con{T.Entry{id, o, q, fs}, more}), List.append(&2, T.Entry, es, Con{T.Entry{id, o, z, fs}, more}), ys, ss, ck, h,
    Equal.trans(L.Nums(), T.Entries.ids(List.append(&2, T.Entry, es, Con{T.Entry{id, o, z, fs}, more})), L.On(T.Entries.ids(es), Con{id, T.Entries.ids(more)}), T.Entries.ids(List.append(&2, T.Entry, es, Con{T.Entry{id, o, q, fs}, more})), ids.app(es, Con{T.Entry{id, o, z, fs}, more}),
      Equal.sym(L.Nums(), T.Entries.ids(List.append(&2, T.Entry, es, Con{T.Entry{id, o, q, fs}, more})), L.On(T.Entries.ids(es), Con{id, T.Entries.ids(more)}), ids.app(es, Con{T.Entry{id, o, q, fs}, more}))),
    Equal.trans(L.Names(), S.Entries.names(List.append(&2, T.Entry, es, Con{T.Entry{id, o, z, fs}, more})), L.Join(S.Entries.names(es), Con{T.Named{id, o}, S.Entries.names(more)}), S.Entries.names(List.append(&2, T.Entry, es, Con{T.Entry{id, o, q, fs}, more})), names.app(es, Con{T.Entry{id, o, z, fs}, more}),
      Equal.sym(L.Names(), S.Entries.names(List.append(&2, T.Entry, es, Con{T.Entry{id, o, q, fs}, more})), L.Join(S.Entries.names(es), Con{T.Named{id, o}, S.Entries.names(more)}), names.app(es, Con{T.Entry{id, o, q, fs}, more}))))

def nice.left(+xs: P.Ts(), +own: Maybe<&2, T.Own>, +l: Nat, +p: T.Point, +es: J.Entries(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +h: Nice(S.Tasks.at(xs, T.Task{own, T.Hand.leaves{l}, p, es}, ys), ss, ck)) -> Nice(S.Tasks.at(xs, T.Task{own, T.Hand.left{}, p, es}, ys), ss, ck):
  +t : T.Task = T.Task{own, T.Hand.leaves{l}, p, es}
  +u : T.Task = T.Task{own, T.Hand.left{}, p, es}
  nice.put(xs, t, u, ys, ss, ck, h, {==}, suits.left(own, l, suits(xs, own, T.Hand.leaves{l}, p, es, ys, ss, ck, h)), P.lanes.once(xs, t, u, ys, {==}, nice.lanes(S.Tasks.at(xs, t, ys), ss, ck, h)),
    wants.of(xs, u, ys, S.Task.wants(t), {==}, wants.eq(xs, t, ys, S.Task.wants(t), {==}, nice.wants(S.Tasks.at(xs, t, ys), ss, ck, h))), L.all.refl(S.Task.names(t)))

def nice.offers(+xs: P.Ts(), +own: Maybe<&2, T.Own>, +h0: T.Hand, +p: T.Point, +es: J.Entries(), +id: Nat, +o: T.Offer, +q: T.Phase, +fs: T.Frames(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, h: Nice(S.Tasks.at(xs, T.Task{own, h0, p, es}, ys), ss, ck),
  +n: M.Zero(S.Names.ids(P.Named(S.Tasks.at(xs, T.Task{own, h0, p, es}, ys), ss)), id)) -> Nice(S.Tasks.at(xs, T.Task{own, h0, p, List.append(&2, T.Entry, es, [T.Entry{id, o, q, fs}])}, ys), ss, ck):
  ((c1, (c2, (c3, (c4, c5)))), h4) = h
  +w = List.append(&2, T.Entry, es, [T.Entry{id, o, q, fs}])
  ((M.lead.at(xs, own, h0, p, es, w, ys, c1), (M.help.rest(xs, own, h0, p, es, w, ys, c2), ((%M.lanes.same(xs, own, h0, p, es, w, ys) : L.Once(_); c3),
    ((%P.owns.swap(xs, T.Task{own, h0, p, es}, T.Task{own, h0, p, w}, ys, {==}) : L.Once(L.On(_, T.Said.ids(ss))); c4), M.offer.wants(xs, own, h0, p, es, ys, id, o, q, fs, M.wants.none(S.Tasks.at(xs, T.Task{own, h0, p, es}, ys), id, M.zero.join.l(S.Tasks.names(S.Tasks.at(xs, T.Task{own, h0, p, es}, ys)), T.Saids.named(ss), id, n)), c5))))),
    L.one.sub(P.Named(S.Tasks.at(xs, T.Task{own, h0, p, w}, ys), ss), Con{T.Named{id, o}, P.Named(S.Tasks.at(xs, T.Task{own, h0, p, es}, ys), ss)}, M.offer.named(xs, own, h0, p, es, ys, ss, id, o, q, fs), L.one.more(P.Named(S.Tasks.at(xs, T.Task{own, h0, p, es}, ys), ss), id, o, n, h4)))

# a new task
def nice.add(+t: T.Task, +ts: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +id: Nat, +o: T.Offer, +fs: T.Frames(), +l: Nat, a: Nice(Con{t, ts}, ss, ck), h: S.Has(S.Tasks.names(Con{t, ts}), T.Named{id, o}), +n: M.Zero(T.Tasks.lanes(Con{t, ts}), l), +m: M.Zero(L.On(T.Tasks.owns(Con{t, ts}), T.Said.ids(ss)), id)) ->
  Nice(Con{t, Con{T.Task.new(id, o, fs, l), ts}}, ss, ck):
  ((c1, (c2, (c3, (c4, c5)))), h4) = a
  ((P.lead.task(t, ts, Con{T.Task.new(id, o, fs, l), ts}, c1), (c2, (M.add.lanes(t, ts, id, o, fs, l, n, c3), (M.add.owns(t, ts, ss, id, o, fs, l, m, c4), M.add.wants(t, ts, id, o, fs, l, c5))))),
    L.one.sub(P.Named(Con{t, Con{T.Task.new(id, o, fs, l), ts}}, ss), P.Named(Con{t, ts}, ss), M.add.named(t, ts, ss, id, o, fs, l, h), h4))

# the task is gone, with a value or without
def nice.said(+t: T.Task, +xs: P.Ts(), +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, +id: Nat, +o: T.Offer, +fs: T.Frames(), +h: T.Hand, +p: T.Point, +es: J.Entries(), +y: Fl.Val, a: Nice(Con{t, S.Tasks.at(xs, T.Task{Some{T.Own{id, o, fs}}, h, p, es}, ys)}, ss, ck)) -> Nice(Con{t, P.Join(xs, ys)}, Con{T.Said{id, o, y}, ss}, ck):
  ((c1, (c2, (c3, (c4, c5)))), h4) = a
  +w : T.Task = T.Task{Some{T.Own{id, o, fs}}, h, p, es}
  ((P.lead.task(t, S.Tasks.at(xs, w, ys), P.Join(xs, ys), c1), (P.help.less(xs, w, ys, c2), (M.lanes.gone(Con{t, xs}, w, ys, c3), (M.owns.said(Con{t, xs}, id, o, fs, h, p, es, ys, T.Said.ids(ss), c4), M.wants.gone(Con{t, xs}, w, ys, c5))))),
    L.one.sub(P.Named(P.Join(Con{t, xs}, ys), Con{T.Said{id, o, y}, ss}), P.Named(S.Tasks.at(Con{t, xs}, w, ys), ss), M.named.gone(Con{t, xs}, w, ys, ss, Con{T.Named{id, o}, T.Saids.named(ss)}, (P.named.of(Con{t, xs}, w, ys, ss, T.Named{id, o}, Inl{{==}}), M.saids.in(Con{t, xs}, w, ys, ss))), h4))

def nice.drop(+t: T.Task, +xs: P.Ts(), +w: T.Task, +ys: P.Ts(), +ss: J.Saids(), +ck: Maybe<&2, Ss.Call>, a: Nice(Con{t, S.Tasks.at(xs, w, ys)}, ss, ck)) -> Nice(Con{t, P.Join(xs, ys)}, ss, ck):
  ((c1, (c2, (c3, (c4, c5)))), h4) = a
  ((P.lead.task(t, S.Tasks.at(xs, w, ys), P.Join(xs, ys), c1), (P.help.less(xs, w, ys, c2), (M.lanes.gone(Con{t, xs}, w, ys, c3), (M.owns.gone(Con{t, xs}, w, ys, T.Said.ids(ss), c4), M.wants.gone(Con{t, xs}, w, ys, c5))))),
    L.one.sub(P.Named(P.Join(Con{t, xs}, ys), ss), P.Named(S.Tasks.at(Con{t, xs}, w, ys), ss), M.named.gone(Con{t, xs}, w, ys, ss, T.Saids.named(ss), M.saids.in(Con{t, xs}, w, ys, ss)), h4))

# A value that is used up
# -----------------------

def said.ids(vs: J.Saids(), +ws: J.Saids()) -> {T.Said.ids(List.append(&2, T.Said, vs, ws)) == L.On(T.Said.ids(vs), T.Said.ids(ws)) : L.Nums()}:
  match vs:
    case Nil{}:
      {==}
    case Con{T.Said{+id, _, _}, +rest}:
      Equal.cong(L.Nums(), L.Nums(), z => Con{id, z}, T.Said.ids(List.append(&2, T.Said, rest, ws)), L.On(T.Said.ids(rest), T.Said.ids(ws)), said.ids(rest, ws))

def said.names(vs: J.Saids(), +ws: J.Saids()) -> {T.Saids.named(List.append(&2, T.Said, vs, ws)) == L.Join(T.Saids.named(vs), T.Saids.named(ws)) : L.Names()}:
  match vs:
    case Nil{}:
      {==}
    case Con{T.Said{+id, +o, _}, +rest}:
      Equal.cong(L.Names(), L.Names(), z => Con{T.Named{id, o}, z}, T.Saids.named(List.append(&2, T.Said, rest, ws)), L.Join(T.Saids.named(rest), T.Saids.named(ws)), said.names(rest, ws))

def said.once(+a: L.Nums(), +vs: J.Saids(), +id: Nat, +q: T.Offer, +y: Fl.Val, +ws: J.Saids(), h: L.Once(L.On(a, T.Said.ids(J.Saids.at(vs, T.Said{id, q, y}, ws))))) -> L.Once(L.On(a, T.Said.ids(List.append(&2, T.Said, vs, ws)))):
  +v = T.Said.ids(vs)
  +w = T.Said.ids(ws)
  %Equal.sym(L.Nums(), T.Said.ids(List.append(&2, T.Said, vs, ws)), L.On(v, w), said.ids(vs, ws)) : L.Once(L.On(a, _))
  %L.on.on(a, v, w) : L.Once(_)
  L.less.once(L.On(a, v), id, w, (%Equal.sym(L.Nums(), L.On(L.On(a, v), Con{id, w}), L.On(a, L.On(v, Con{id, w})), L.on.on(a, v, Con{id, w})) : L.Once(_); %said.ids(vs, Con{T.Said{id, q, y}, ws}) : L.Once(L.On(a, _)); h))

def said.has(+ns: L.Names(), +vs: J.Saids(), +id: Nat, +q: T.Offer, +y: Fl.Val, +ws: J.Saids()) -> S.All.has(L.Join(ns, T.Saids.named(List.append(&2, T.Said, vs, ws))), L.Join(ns, T.Saids.named(J.Saids.at(vs, T.Said{id, q, y}, ws)))):
  +v = T.Saids.named(vs)
  +w = T.Saids.named(ws)
  +n : T.Named = T.Named{id, q}
  %Equal.sym(L.Names(), T.Saids.named(List.append(&2, T.Said, vs, ws)), L.Join(v, w), said.names(vs, ws)) : S.All.has(L.Join(ns, _), L.Join(ns, T.Saids.named(J.Saids.at(vs, T.Said{id, q, y}, ws))))
  %Equal.sym(L.Names(), T.Saids.named(J.Saids.at(vs, T.Said{id, q, y}, ws)), L.Join(v, Con{n, w}), said.names(vs, Con{T.Said{id, q, y}, ws})) : S.All.has(L.Join(ns, L.Join(v, w)), L.Join(ns, _))
  L.all.join(ns, L.Join(v, w), L.Join(ns, L.Join(v, Con{n, w})), L.all.l(ns, L.Join(v, Con{n, w})), L.all.trans(L.Join(v, w), L.Join(v, Con{n, w}), L.Join(ns, L.Join(v, Con{n, w})),
    L.all.join(v, w, L.Join(v, Con{n, w}), L.all.l(v, Con{n, w}), L.all.trans(w, Con{n, w}, L.Join(v, Con{n, w}), L.all.weak(w, n, w, L.all.refl(w)), L.all.r(v, Con{n, w}))), L.all.r(ns, L.Join(v, Con{n, w}))))

def nice.used(+ts: P.Ts(), +vs: J.Saids(), +id: Nat, +q: T.Offer, +y: Fl.Val, +ws: J.Saids(), +ck: Maybe<&2, Ss.Call>, h: Nice(ts, J.Saids.at(vs, T.Said{id, q, y}, ws), ck)) -> Nice(ts, List.append(&2, T.Said, vs, ws), ck):
  ((c1, (c2, (c3, (c4, c5)))), h4) = h
  ((c1, (c2, (c3, (said.once(T.Tasks.owns(ts), vs, id, q, y, ws, c4), c5)))), L.one.sub(P.Named(ts, List.append(&2, T.Said, vs, ws)), P.Named(ts, J.Saids.at(vs, T.Said{id, q, y}, ws)), said.has(S.Tasks.names(ts), vs, id, q, y, ws), h4))

# the value is of the offer that the task speaks of
def same(+xs: P.Ts(), +t: T.Task, +ys: P.Ts(), +vs: J.Saids(), +id: Nat, +o: T.Offer, +q: T.Offer, +y: Fl.Val, +ws: J.Saids(), -ck: Maybe<&2, Ss.Call>, a: S.Has(S.Task.names(t), T.Named{id, o}), h: Nice(S.Tasks.at(xs, t, ys), J.Saids.at(vs, T.Said{id, q, y}, ws), ck)) -> {o == q : T.Offer}:
  +ss = J.Saids.at(vs, T.Said{id, q, y}, ws)
  L.agree.at(P.Named(S.Tasks.at(xs, t, ys), ss), id, o, q, nice.named(S.Tasks.at(xs, t, ys), ss, ck, h), P.named.of(xs, t, ys, ss, T.Named{id, o}, a),
    L.has.r(S.Tasks.names(S.Tasks.at(xs, t, ys)), T.Saids.named(ss), T.Named{id, q}, (%Equal.sym(L.Names(), T.Saids.named(ss), L.Join(T.Saids.named(vs), Con{T.Named{id, q}, T.Saids.named(ws)}), said.names(vs, Con{T.Said{id, q, y}, ws})) : S.Has(_, T.Named{id, q}); L.has.r(T.Saids.named(vs), Con{T.Named{id, q}, T.Saids.named(ws)}, T.Named{id, q}, Inl{{==}}))))

# a number that a task wanted, and does not want any more, is wanted by nobody
def wanted.not(+xs: P.Ts(), +t: T.Task, +u: T.Task, +ys: P.Ts(), +id: Nat, +as: L.Nums(), +bs: L.Nums(), +e: {S.Task.wants(t) == L.On(as, Con{id, bs}) : L.Nums()}, +f: S.Few(S.Task.wants(u), L.On(as, bs)), +h: L.Once(T.Tasks.wants(S.Tasks.at(xs, t, ys)))) -> J.Ids.none(T.Tasks.wants(S.Tasks.at(xs, u, ys)), id):
  +x = T.Tasks.wants(xs)
  +z = T.Tasks.wants(ys)
  +k = {(%Equal.sym(L.Nums(), L.On(L.On(x, as), Con{id, L.On(bs, z)}), L.On(x, L.On(as, Con{id, L.On(bs, z)})), L.on.on(x, as, Con{id, L.On(bs, z)})) : L.Once(_); %L.on.on(as, Con{id, bs}, z) : L.Once(L.On(x, _)); wants.eq(xs, t, ys, L.On(as, Con{id, bs}), e, h)) : L.Once(L.On(L.On(x, as), Con{id, L.On(bs, z)}))}
  +n = {(%Equal.sym(L.Nums(), L.On(L.On(as, bs), z), L.On(as, L.On(bs, z)), L.on.on(as, bs, z)) : M.Zero(L.On(x, _), id); %L.on.on(x, as, L.On(bs, z)) : M.Zero(_, id); L.rest.none(L.On(x, as), id, L.On(bs, z), k)) : M.Zero(L.On(x, L.On(L.On(as, bs), z)), id)}
  L.none.has(T.Tasks.wants(S.Tasks.at(xs, u, ys)), id, (%Equal.sym(L.Nums(), T.Tasks.wants(S.Tasks.at(xs, u, ys)), L.On(x, L.On(S.Task.wants(u), z)), P.wants.at(xs, u, ys)) : M.Zero(_, id);
    K.le.zero(S.Count(L.On(x, L.On(S.Task.wants(u), z)), id), (%n : Gc.Le(S.Count(L.On(x, L.On(S.Task.wants(u), z)), id), _); L.part.at(x, S.Task.wants(u), L.On(as, bs), z, id, f)))))

def few.refl(+a: L.Nums()) -> S.Few(a, a):
  %K.app.nil(Nat, a) : {S.Each.few(a, a, _) == True{} : Bool}
  few.first(a, Nil{})
