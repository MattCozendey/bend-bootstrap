# All tasks of the lanes: a new offer, a new task, a value, and work that is given up
# ===================================================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_state.bend as T
import ./lanes_tasks.bend as Tk
import ./lanes_all.bend as S
import ./lanes_all_lists.bend as L
import ./lanes_all_proof.bend as P

def Zero(+xs: L.Nums(), +x: Nat) -> Data:
  {S.Count(xs, x) == 0n : Nat}

def zero.l(+xs: L.Nums(), +ys: L.Nums(), +x: Nat, +h: Zero(L.On(xs, ys), x)) -> Zero(xs, x):
  K.le.zero(S.Count(xs, x), (%h : Gc.Le(S.Count(xs, x), _); %Equal.sym(Nat, S.Count(L.On(xs, ys), x), Nat.add(S.Count(xs, x), S.Count(ys, x)), L.count.app(xs, ys, x)) : Gc.Le(S.Count(xs, x), _); K.le.add(S.Count(xs, x), S.Count(ys, x))))

def zero.r(+xs: L.Nums(), +ys: L.Nums(), +x: Nat, +h: Zero(L.On(xs, ys), x)) -> Zero(ys, x):
  K.le.zero(S.Count(ys, x), (%h : Gc.Le(S.Count(ys, x), _); %Equal.sym(Nat, S.Count(L.On(xs, ys), x), Nat.add(S.Count(xs, x), S.Count(ys, x)), L.count.app(xs, ys, x)) : Gc.Le(S.Count(ys, x), _); K.le.right(S.Count(xs, x), S.Count(ys, x))))

def zero.on(+xs: L.Nums(), +ys: L.Nums(), +x: Nat, h: Zero(xs, x), k: Zero(ys, x)) -> Zero(L.On(xs, ys), x):
  %Equal.sym(Nat, S.Count(L.On(xs, ys), x), Nat.add(S.Count(xs, x), S.Count(ys, x)), L.count.app(xs, ys, x)) : {_ == 0n : Nat}
  %Equal.sym(Nat, S.Count(xs, x), 0n, h) : {Nat.add(_, S.Count(ys, x)) == 0n : Nat}
  k

# The numbers that are named
# --------------------------

def ids.join(xs: L.Names(), +ys: L.Names()) -> {S.Names.ids(L.Join(xs, ys)) == L.On(S.Names.ids(xs), S.Names.ids(ys)) : L.Nums()}:
  match xs:
    case Nil{}:
      {==}
    case Con{T.Named{+id, _}, +rest}:
      Equal.cong(L.Nums(), L.Nums(), z => Con{id, z}, S.Names.ids(L.Join(rest, ys)), L.On(S.Names.ids(rest), S.Names.ids(ys)), ids.join(rest, ys))

def ids.entries(es: List<&2, T.Entry>) -> {S.Names.ids(S.Entries.names(es)) == T.Entries.ids(es) : L.Nums()}:
  match es:
    case Nil{}:
      {==}
    case Con{T.Entry.closed{_, _}, +rest}:
      ids.entries(rest)
    case Con{T.Entry{+id, _, _, _}, +rest}:
      Equal.cong(L.Nums(), L.Nums(), z => Con{id, z}, S.Names.ids(S.Entries.names(rest)), T.Entries.ids(rest), ids.entries(rest))

def ids.point(p: T.Point) -> {S.Names.ids(S.Point.names(p)) == T.Point.ids(p) : L.Nums()}:
  match p:
    case T.Point.call{_}:
      {==}
    case T.Point.waits{_, _, _, _}:
      {==}

def zero.join.l(+xs: L.Names(), +ys: L.Names(), +x: Nat, +h: Zero(S.Names.ids(L.Join(xs, ys)), x)) -> Zero(S.Names.ids(xs), x):
  zero.l(S.Names.ids(xs), S.Names.ids(ys), x, (%ids.join(xs, ys) : Zero(_, x); h))

def zero.join.r(+xs: L.Names(), +ys: L.Names(), +x: Nat, +h: Zero(S.Names.ids(L.Join(xs, ys)), x)) -> Zero(S.Names.ids(ys), x):
  zero.r(S.Names.ids(xs), S.Names.ids(ys), x, (%ids.join(xs, ys) : Zero(_, x); h))

def task.none(t: T.Task, +x: Nat, +h: Zero(S.Names.ids(S.Task.names(t)), x)) -> Zero(S.Task.wants(t), x):
  match t:
    case T.Task{+own, _, +p, +es}:
      +k = {zero.join.r(S.Own.names(own), L.Join(S.Point.names(p), S.Entries.names(es)), x, h) : Zero(S.Names.ids(L.Join(S.Point.names(p), S.Entries.names(es))), x)}
      zero.on(T.Point.ids(p), T.Entries.ids(es), x, (%ids.point(p) : Zero(_, x); zero.join.l(S.Point.names(p), S.Entries.names(es), x, k)), (%ids.entries(es) : Zero(_, x); zero.join.r(S.Point.names(p), S.Entries.names(es), x, k)))

# nobody wants what nobody names
def wants.none(ts: P.Ts(), +x: Nat, +h: Zero(S.Names.ids(S.Tasks.names(ts)), x)) -> Zero(T.Tasks.wants(ts), x):
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      %Equal.sym(L.Nums(), T.Tasks.wants(Con{t, rest}), L.On(S.Task.wants(t), T.Tasks.wants(rest)), P.wants.con(t, rest)) : Zero(_, x)
      zero.on(S.Task.wants(t), T.Tasks.wants(rest), x, task.none(t, x, zero.join.l(S.Task.names(t), S.Tasks.names(rest), x, h)), wants.none(rest, x, zero.join.r(S.Task.names(t), S.Tasks.names(rest), x, h)))

# A NEW OFFER
# -----------

def ids.last(es: List<&2, T.Entry>, +id: Nat, +o: T.Offer, +q: T.Phase, +fs: T.Frames()) -> {T.Entries.ids(List.append(&2, T.Entry, es, [T.Entry{id, o, q, fs}])) == L.On(T.Entries.ids(es), [id]) : L.Nums()}:
  match es:
    case Nil{}:
      {==}
    case Con{T.Entry.closed{_, _}, +rest}:
      ids.last(rest, id, o, q, fs)
    case Con{T.Entry{+j, _, _, _}, +rest}:
      Equal.cong(L.Nums(), L.Nums(), z => Con{j, z}, T.Entries.ids(List.append(&2, T.Entry, rest, [T.Entry{id, o, q, fs}])), L.On(T.Entries.ids(rest), [id]), ids.last(rest, id, o, q, fs))

def names.last(es: List<&2, T.Entry>, +id: Nat, +o: T.Offer, +q: T.Phase, +fs: T.Frames()) -> {S.Entries.names(List.append(&2, T.Entry, es, [T.Entry{id, o, q, fs}])) == L.Join(S.Entries.names(es), [T.Named{id, o}]) : L.Names()}:
  match es:
    case Nil{}:
      {==}
    case Con{T.Entry.closed{_, _}, +rest}:
      names.last(rest, id, o, q, fs)
    case Con{T.Entry{+j, +p, _, _}, +rest}:
      Equal.cong(L.Names(), L.Names(), z => Con{T.Named{j, p}, z}, S.Entries.names(List.append(&2, T.Entry, rest, [T.Entry{id, o, q, fs}])), L.Join(S.Entries.names(rest), [T.Named{id, o}]), names.last(rest, id, o, q, fs))

# a ++ ((w ++ [id]) ++ b) is (a ++ w) ++ (id : b)
def last.shift(+a: L.Nums(), +w: L.Nums(), +id: Nat, +b: L.Nums()) -> {L.On(a, L.On(L.On(w, [id]), b)) == L.On(L.On(a, w), Con{id, b}) : L.Nums()}:
  %Equal.sym(L.Nums(), L.On(L.On(w, [id]), b), L.On(w, Con{id, b}), L.on.on(w, [id], b)) : {L.On(a, _) == L.On(L.On(a, w), Con{id, b}) : L.Nums()}
  Equal.sym(L.Nums(), L.On(L.On(a, w), Con{id, b}), L.On(a, L.On(w, Con{id, b})), L.on.on(a, w, Con{id, b}))

def With(+es: List<&2, T.Entry>, +id: Nat, +o: T.Offer, +q: T.Phase, +fs: T.Frames()) -> List<&2, T.Entry>:
  List.append(&2, T.Entry, es, [T.Entry{id, o, q, fs}])

def offer.wants(+xs: P.Ts(), +own: Maybe<&2, T.Own>, +h: T.Hand, +p: T.Point, +es: List<&2, T.Entry>, +ys: P.Ts(), +id: Nat, +o: T.Offer, +q: T.Phase, +fs: T.Frames(), +n: Zero(T.Tasks.wants(S.Tasks.at(xs, T.Task{own, h, p, es}, ys)), id), +k: L.Once(T.Tasks.wants(S.Tasks.at(xs, T.Task{own, h, p, es}, ys)))) ->
  L.Once(T.Tasks.wants(S.Tasks.at(xs, T.Task{own, h, p, With(es, id, o, q, fs)}, ys))):
  +w = L.On(T.Point.ids(p), T.Entries.ids(es))
  +a = T.Tasks.wants(xs)
  +b = T.Tasks.wants(ys)
  +e = {Equal.trans(L.Nums(), T.Tasks.wants(S.Tasks.at(xs, T.Task{own, h, p, es}, ys)), L.On(a, L.On(w, b)), L.On(L.On(a, w), b), P.wants.at(xs, T.Task{own, h, p, es}, ys), Equal.sym(L.Nums(), L.On(L.On(a, w), b), L.On(a, L.On(w, b)), L.on.on(a, w, b))) : {T.Tasks.wants(S.Tasks.at(xs, T.Task{own, h, p, es}, ys)) == L.On(L.On(a, w), b) : L.Nums()}}
  %Equal.sym(L.Nums(), T.Tasks.wants(S.Tasks.at(xs, T.Task{own, h, p, With(es, id, o, q, fs)}, ys)), L.On(a, L.On(L.On(T.Point.ids(p), T.Entries.ids(With(es, id, o, q, fs))), b)), P.wants.at(xs, T.Task{own, h, p, With(es, id, o, q, fs)}, ys)) : L.Once(_)
  %Equal.sym(L.Nums(), T.Entries.ids(With(es, id, o, q, fs)), L.On(T.Entries.ids(es), [id]), ids.last(es, id, o, q, fs)) : L.Once(L.On(a, L.On(L.On(T.Point.ids(p), _), b)))
  %L.on.on(T.Point.ids(p), T.Entries.ids(es), [id]) : L.Once(L.On(a, L.On(_, b)))
  %Equal.sym(L.Nums(), L.On(a, L.On(L.On(w, [id]), b)), L.On(L.On(a, w), Con{id, b}), last.shift(a, w, id, b)) : L.Once(_)
  L.more.once(L.On(a, w), id, b, (%e : Zero(_, id); n), (%e : L.Once(_); k))

# all that a list of tasks names is in zs, when it is so for each part
def named.all(+xs: P.Ts(), +t: T.Task, +ys: P.Ts(), +ss: List<&2, T.Said>, +zs: L.Names(), a: S.All.has(S.Tasks.names(xs), zs), b: S.All.has(S.Task.names(t), zs), c: S.All.has(P.Named(ys, ss), zs)) -> S.All.has(P.Named(S.Tasks.at(xs, t, ys), ss), zs):
  %Equal.sym(L.Names(), P.Named(S.Tasks.at(xs, t, ys), ss), L.Join(S.Tasks.names(xs), L.Join(S.Task.names(t), P.Named(ys, ss))), P.named.at(xs, t, ys, ss)) : S.All.has(_, zs)
  L.all.join(S.Tasks.names(xs), L.Join(S.Task.names(t), P.Named(ys, ss)), zs, a, L.all.join(S.Task.names(t), P.Named(ys, ss), zs, b, c))

# the parts of all that is named
def part.a(+xs: P.Ts(), +t: T.Task, +ys: P.Ts(), +ss: List<&2, T.Said>) -> S.All.has(S.Tasks.names(xs), P.Named(S.Tasks.at(xs, t, ys), ss)):
  %Equal.sym(L.Names(), P.Named(S.Tasks.at(xs, t, ys), ss), L.Join(S.Tasks.names(xs), L.Join(S.Task.names(t), P.Named(ys, ss))), P.named.at(xs, t, ys, ss)) : S.All.has(S.Tasks.names(xs), _)
  L.all.l(S.Tasks.names(xs), L.Join(S.Task.names(t), P.Named(ys, ss)))

def part.b(+xs: P.Ts(), +t: T.Task, +ys: P.Ts(), +ss: List<&2, T.Said>) -> S.All.has(S.Task.names(t), P.Named(S.Tasks.at(xs, t, ys), ss)):
  %Equal.sym(L.Names(), P.Named(S.Tasks.at(xs, t, ys), ss), L.Join(S.Tasks.names(xs), L.Join(S.Task.names(t), P.Named(ys, ss))), P.named.at(xs, t, ys, ss)) : S.All.has(S.Task.names(t), _)
  L.all.trans(S.Task.names(t), L.Join(S.Task.names(t), P.Named(ys, ss)), L.Join(S.Tasks.names(xs), L.Join(S.Task.names(t), P.Named(ys, ss))), L.all.l(S.Task.names(t), P.Named(ys, ss)), L.all.r(S.Tasks.names(xs), L.Join(S.Task.names(t), P.Named(ys, ss))))

def part.c(+xs: P.Ts(), +t: T.Task, +ys: P.Ts(), +ss: List<&2, T.Said>) -> S.All.has(P.Named(ys, ss), P.Named(S.Tasks.at(xs, t, ys), ss)):
  %Equal.sym(L.Names(), P.Named(S.Tasks.at(xs, t, ys), ss), L.Join(S.Tasks.names(xs), L.Join(S.Task.names(t), P.Named(ys, ss))), P.named.at(xs, t, ys, ss)) : S.All.has(P.Named(ys, ss), _)
  L.all.trans(P.Named(ys, ss), L.Join(S.Task.names(t), P.Named(ys, ss)), L.Join(S.Tasks.names(xs), L.Join(S.Task.names(t), P.Named(ys, ss))), L.all.r(S.Task.names(t), P.Named(ys, ss)), L.all.r(S.Tasks.names(xs), L.Join(S.Task.names(t), P.Named(ys, ss))))

def one.has(+n: T.Named, +zs: L.Names(), h: S.Has(zs, n)) -> S.All.has([n], zs):
  (h, Unit{})

def offer.names(+own: Maybe<&2, T.Own>, +h: T.Hand, +p: T.Point, +es: List<&2, T.Entry>, +id: Nat, +o: T.Offer, +q: T.Phase, +fs: T.Frames(), +zs: L.Names(), +a: S.All.has(S.Task.names(T.Task{own, h, p, es}), zs)) -> S.All.has(S.Task.names(T.Task{own, h, p, With(es, id, o, q, fs)}), Con{T.Named{id, o}, zs}):
  +b = {L.all.weak(S.Task.names(T.Task{own, h, p, es}), T.Named{id, o}, zs, a) : S.All.has(S.Task.names(T.Task{own, h, p, es}), Con{T.Named{id, o}, zs})}
  +c = {L.all.trans(L.Join(S.Point.names(p), S.Entries.names(es)), S.Task.names(T.Task{own, h, p, es}), Con{T.Named{id, o}, zs}, L.all.r(S.Own.names(own), L.Join(S.Point.names(p), S.Entries.names(es))), b) : S.All.has(L.Join(S.Point.names(p), S.Entries.names(es)), Con{T.Named{id, o}, zs})}
  %Equal.sym(L.Names(), S.Entries.names(With(es, id, o, q, fs)), L.Join(S.Entries.names(es), [T.Named{id, o}]), names.last(es, id, o, q, fs)) : S.All.has(L.Join(S.Own.names(own), L.Join(S.Point.names(p), _)), Con{T.Named{id, o}, zs})
  L.all.join(S.Own.names(own), L.Join(S.Point.names(p), L.Join(S.Entries.names(es), [T.Named{id, o}])), Con{T.Named{id, o}, zs}, L.all.trans(S.Own.names(own), S.Task.names(T.Task{own, h, p, es}), Con{T.Named{id, o}, zs}, L.all.l(S.Own.names(own), L.Join(S.Point.names(p), S.Entries.names(es))), b),
    L.all.join(S.Point.names(p), L.Join(S.Entries.names(es), [T.Named{id, o}]), Con{T.Named{id, o}, zs}, L.all.trans(S.Point.names(p), L.Join(S.Point.names(p), S.Entries.names(es)), Con{T.Named{id, o}, zs}, L.all.l(S.Point.names(p), S.Entries.names(es)), c),
      L.all.join(S.Entries.names(es), [T.Named{id, o}], Con{T.Named{id, o}, zs}, L.all.trans(S.Entries.names(es), L.Join(S.Point.names(p), S.Entries.names(es)), Con{T.Named{id, o}, zs}, L.all.r(S.Point.names(p), S.Entries.names(es)), c), (Inl{{==}}, Unit{}))))

def offer.named(+xs: P.Ts(), +own: Maybe<&2, T.Own>, +h: T.Hand, +p: T.Point, +es: List<&2, T.Entry>, +ys: P.Ts(), +ss: List<&2, T.Said>, +id: Nat, +o: T.Offer, +q: T.Phase, +fs: T.Frames()) ->
  S.All.has(P.Named(S.Tasks.at(xs, T.Task{own, h, p, With(es, id, o, q, fs)}, ys), ss), Con{T.Named{id, o}, P.Named(S.Tasks.at(xs, T.Task{own, h, p, es}, ys), ss)}):
  +t : T.Task = T.Task{own, h, p, es}
  +zs = P.Named(S.Tasks.at(xs, t, ys), ss)
  named.all(xs, T.Task{own, h, p, With(es, id, o, q, fs)}, ys, ss, Con{T.Named{id, o}, zs}, L.all.weak(S.Tasks.names(xs), T.Named{id, o}, zs, part.a(xs, t, ys, ss)), offer.names(own, h, p, es, id, o, q, fs, zs, part.b(xs, t, ys, ss)), L.all.weak(P.Named(ys, ss), T.Named{id, o}, zs, part.c(xs, t, ys, ss)))

def lead.entries(own: Maybe<&2, T.Own>, h: T.Hand, +p: T.Point, +es: List<&2, T.Entry>, +us: List<&2, T.Entry>, +ys: P.Ts(), a: T.Tasks.lead(Con{T.Task{own, h, p, es}, ys})) -> T.Tasks.lead(Con{T.Task{own, h, p, us}, ys}):
  match own h:
    case None{} T.Hand.runs{+l}:
      a
    case None{} T.Hand.parks{}:
      a
    case None{} T.Hand.leaves{+l}:
      a
    case None{} T.Hand.left{}:
      a
    case Some{+o} T.Hand.runs{+l}:
      a
    case Some{+o} T.Hand.parks{}:
      a
    case Some{+o} T.Hand.leaves{+l}:
      a
    case Some{+o} T.Hand.left{}:
      a

def lead.at(xs: P.Ts(), +own: Maybe<&2, T.Own>, +h: T.Hand, +p: T.Point, +es: List<&2, T.Entry>, +us: List<&2, T.Entry>, +ys: P.Ts(), a: T.Tasks.lead(S.Tasks.at(xs, T.Task{own, h, p, es}, ys))) -> T.Tasks.lead(S.Tasks.at(xs, T.Task{own, h, p, us}, ys)):
  match xs:
    case Nil{}:
      lead.entries(own, h, p, es, us, ys, a)
    case Con{+x, +rest}:
      P.lead.task(x, S.Tasks.at(rest, T.Task{own, h, p, es}, ys), S.Tasks.at(rest, T.Task{own, h, p, us}, ys), a)

def help.entries(+own: Maybe<&2, T.Own>, +h: T.Hand, +p: T.Point, +es: List<&2, T.Entry>, +us: List<&2, T.Entry>, +ys: P.Ts(), a: Gc.And(P.Helper(T.Task{own, h, p, es}), T.Tasks.help(ys))) -> T.Tasks.help(Con{T.Task{own, h, p, us}, ys}):
  (b, c) = a
  P.help.of(T.Task{own, h, p, us}, ys, b, c)

def help.at(xs: P.Ts(), +own: Maybe<&2, T.Own>, +h: T.Hand, +p: T.Point, +es: List<&2, T.Entry>, +us: List<&2, T.Entry>, +ys: P.Ts(), a: T.Tasks.help(S.Tasks.at(xs, T.Task{own, h, p, es}, ys))) -> T.Tasks.help(S.Tasks.at(xs, T.Task{own, h, p, us}, ys)):
  match xs:
    case Nil{}:
      help.entries(own, h, p, es, us, ys, P.help.con(T.Task{own, h, p, es}, ys, a))
    case Con{+x, +rest}:
      P.help.if(x, S.Tasks.at(rest, T.Task{own, h, p, es}, ys), S.Tasks.at(rest, T.Task{own, h, p, us}, ys), P.help.con(x, S.Tasks.at(rest, T.Task{own, h, p, es}, ys), a), k => help.at(rest, own, h, p, es, us, ys, k))

def help.rest(xs: P.Ts(), +own: Maybe<&2, T.Own>, +h: T.Hand, +p: T.Point, +es: List<&2, T.Entry>, +us: List<&2, T.Entry>, +ys: P.Ts(), a: T.Tasks.help(T.Tasks.rest(S.Tasks.at(xs, T.Task{own, h, p, es}, ys)))) -> T.Tasks.help(T.Tasks.rest(S.Tasks.at(xs, T.Task{own, h, p, us}, ys))):
  match xs:
    case Nil{}:
      a
    case Con{+x, +rest}:
      help.at(rest, own, h, p, es, us, ys, a)

def lanes.same(+xs: P.Ts(), +own: Maybe<&2, T.Own>, +h: T.Hand, +p: T.Point, +es: List<&2, T.Entry>, +us: List<&2, T.Entry>, +ys: P.Ts()) -> {T.Tasks.lanes(S.Tasks.at(xs, T.Task{own, h, p, es}, ys)) == T.Tasks.lanes(S.Tasks.at(xs, T.Task{own, h, p, us}, ys)) : L.Nums()}:
  Equal.trans(L.Nums(), T.Tasks.lanes(S.Tasks.at(xs, T.Task{own, h, p, es}, ys)), L.On(T.Tasks.lanes(xs), L.On(T.Hand.lane(h), T.Tasks.lanes(ys))), T.Tasks.lanes(S.Tasks.at(xs, T.Task{own, h, p, us}, ys)), P.lanes.at(xs, T.Task{own, h, p, es}, ys),
    Equal.sym(L.Nums(), T.Tasks.lanes(S.Tasks.at(xs, T.Task{own, h, p, us}, ys)), L.On(T.Tasks.lanes(xs), L.On(T.Hand.lane(h), T.Tasks.lanes(ys))), P.lanes.at(xs, T.Task{own, h, p, us}, ys)))

def offer.whole(+bs: T.Blocks(), +s: Fl.Step, +xs: P.Ts(), +own: Maybe<&2, T.Own>, +h: T.Hand, +p: T.Point, +es: List<&2, T.Entry>, +ys: P.Ts(), +ss: List<&2, T.Said>, +ck: Maybe<&2, Ss.Call>, +id: Nat, +o: T.Offer, +q: T.Phase, +fs: T.Frames(),
  a: T.All.fine(bs, s, T.All{S.Tasks.at(xs, T.Task{own, h, p, es}, ys), ss, ck}), +n: Zero(S.Names.ids(P.Named(S.Tasks.at(xs, T.Task{own, h, p, es}, ys), ss)), id), k: T.Task.fine(bs, s, T.Task{own, h, p, With(es, id, o, q, fs)})) -> T.All.fine(bs, s, T.All{S.Tasks.at(xs, T.Task{own, h, p, With(es, id, o, q, fs)}, ys), ss, ck}):
  (h1, (h2, ((c1, (c2, (c3, (c4, c5)))), (h4, h5)))) = a
  +w = With(es, id, o, q, fs)
  (P.fine.swap(xs, T.Task{own, h, p, es}, T.Task{own, h, p, w}, ys, bs, s, h1, k), (h2, ((lead.at(xs, own, h, p, es, w, ys, c1), (help.rest(xs, own, h, p, es, w, ys, c2), ((%lanes.same(xs, own, h, p, es, w, ys) : L.Once(_); c3),
      ((%P.owns.swap(xs, T.Task{own, h, p, es}, T.Task{own, h, p, w}, ys, {==}) : L.Once(L.On(_, T.Said.ids(ss))); c4), offer.wants(xs, own, h, p, es, ys, id, o, q, fs, wants.none(S.Tasks.at(xs, T.Task{own, h, p, es}, ys), id, zero.join.l(S.Tasks.names(S.Tasks.at(xs, T.Task{own, h, p, es}, ys)), T.Saids.named(ss), id, n)), c5))))),
    (P.text.to(S.Tasks.at(xs, T.Task{own, h, p, w}, ys), ss, L.one.sub(P.Named(S.Tasks.at(xs, T.Task{own, h, p, w}, ys), ss), Con{T.Named{id, o}, P.Named(S.Tasks.at(xs, T.Task{own, h, p, es}, ys), ss)}, offer.named(xs, own, h, p, es, ys, ss, id, o, q, fs), L.one.more(P.Named(S.Tasks.at(xs, T.Task{own, h, p, es}, ys), ss), id, o, n, P.text.of(S.Tasks.at(xs, T.Task{own, h, p, es}, ys), ss, h4)))), h5))))

def offer() -> S.Offer.fine():
  +bs => +s => +xs => +own => +h => +p => +es => +ys => +ss => +ck => +id => +o => +q => +fs => a => +n => k => offer.whole(bs, s, xs, own, h, p, es, ys, ss, ck, id, o, q, fs, a, n, k)

# A NEW TASK
# ----------

def add.owns(+t: T.Task, +ts: P.Ts(), +ss: List<&2, T.Said>, +id: Nat, +o: T.Offer, +fs: T.Frames(), +l: Nat, +n: Zero(L.On(T.Tasks.owns(Con{t, ts}), T.Said.ids(ss)), id), +h: L.Once(L.On(T.Tasks.owns(Con{t, ts}), T.Said.ids(ss)))) -> L.Once(L.On(T.Tasks.owns(Con{t, Con{T.Task.new(id, o, fs, l), ts}}), T.Said.ids(ss))):
  +a = P.Own.ids(S.Task.own(t))
  +e = {(%Equal.sym(L.Nums(), T.Tasks.owns(Con{t, ts}), L.On(a, T.Tasks.owns(ts)), P.owns.con(t, ts)) : {L.On(_, T.Said.ids(ss)) == L.On(a, L.On(T.Tasks.owns(ts), T.Said.ids(ss))) : L.Nums()}; L.on.on(a, T.Tasks.owns(ts), T.Said.ids(ss))) : {L.On(T.Tasks.owns(Con{t, ts}), T.Said.ids(ss)) == L.On(a, L.On(T.Tasks.owns(ts), T.Said.ids(ss))) : L.Nums()}}
  %Equal.sym(L.Nums(), T.Tasks.owns(Con{t, Con{T.Task.new(id, o, fs, l), ts}}), L.On(a, Con{id, T.Tasks.owns(ts)}), P.owns.con(t, Con{T.Task.new(id, o, fs, l), ts})) : L.Once(L.On(_, T.Said.ids(ss)))
  %Equal.sym(L.Nums(), L.On(L.On(a, Con{id, T.Tasks.owns(ts)}), T.Said.ids(ss)), L.On(a, Con{id, L.On(T.Tasks.owns(ts), T.Said.ids(ss))}), L.on.on(a, Con{id, T.Tasks.owns(ts)}, T.Said.ids(ss))) : L.Once(_)
  L.more.once(a, id, L.On(T.Tasks.owns(ts), T.Said.ids(ss)), (%e : Zero(_, id); n), (%e : L.Once(_); h))

def add.lanes(+t: T.Task, +ts: P.Ts(), +id: Nat, +o: T.Offer, +fs: T.Frames(), +l: Nat, +n: Zero(T.Tasks.lanes(Con{t, ts}), l), +h: L.Once(T.Tasks.lanes(Con{t, ts}))) -> L.Once(T.Tasks.lanes(Con{t, Con{T.Task.new(id, o, fs, l), ts}})):
  %Equal.sym(L.Nums(), T.Tasks.lanes(Con{t, Con{T.Task.new(id, o, fs, l), ts}}), L.On(T.Hand.lane(S.Task.hand(t)), Con{l, T.Tasks.lanes(ts)}), P.lanes.con(t, Con{T.Task.new(id, o, fs, l), ts})) : L.Once(_)
  L.more.once(T.Hand.lane(S.Task.hand(t)), l, T.Tasks.lanes(ts), (%P.lanes.con(t, ts) : Zero(_, l); n), (%P.lanes.con(t, ts) : L.Once(_); h))

def add.wants(+t: T.Task, +ts: P.Ts(), +id: Nat, +o: T.Offer, +fs: T.Frames(), +l: Nat, h: L.Once(T.Tasks.wants(Con{t, ts}))) -> L.Once(T.Tasks.wants(Con{t, Con{T.Task.new(id, o, fs, l), ts}})):
  %Equal.sym(L.Nums(), T.Tasks.wants(Con{t, Con{T.Task.new(id, o, fs, l), ts}}), L.On(S.Task.wants(t), T.Tasks.wants(ts)), P.wants.con(t, Con{T.Task.new(id, o, fs, l), ts})) : L.Once(_)
  %P.wants.con(t, ts) : L.Once(_)
  h

def add.named(+t: T.Task, +ts: P.Ts(), +ss: List<&2, T.Said>, +id: Nat, +o: T.Offer, +fs: T.Frames(), +l: Nat, h: S.Has(S.Tasks.names(Con{t, ts}), T.Named{id, o})) -> S.All.has(P.Named(Con{t, Con{T.Task.new(id, o, fs, l), ts}}, ss), P.Named(Con{t, ts}, ss)):
  +zs = P.Named(Con{t, ts}, ss)
  named.all([t], T.Task.new(id, o, fs, l), ts, ss, zs, L.all.join(S.Task.names(t), Nil{}, zs, part.b(Nil{}, t, ts, ss), Unit{}), (L.has.l(S.Tasks.names(Con{t, ts}), T.Saids.named(ss), T.Named{id, o}, h), Unit{}), part.c(Nil{}, t, ts, ss))

def add.whole(+bs: T.Blocks(), +s: Fl.Step, +t: T.Task, +ts: P.Ts(), +ss: List<&2, T.Said>, +ck: Maybe<&2, Ss.Call>, +id: Nat, +o: T.Offer, +fs: T.Frames(), +l: Nat, a: T.All.fine(bs, s, T.All{Con{t, ts}, ss, ck}), h: S.Has(S.Tasks.names(Con{t, ts}), T.Named{id, o}), k: T.Task.fine(bs, s, T.Task.new(id, o, fs, l)),
  +n: Zero(T.Tasks.lanes(Con{t, ts}), l), +m: Zero(L.On(T.Tasks.owns(Con{t, ts}), T.Said.ids(ss)), id)) -> T.All.fine(bs, s, T.All{Con{t, Con{T.Task.new(id, o, fs, l), ts}}, ss, ck}):
  ((h0, h1), (h2, ((c1, (c2, (c3, (c4, c5)))), (h4, h5)))) = a
  ((h0, (k, h1)), (h2, ((P.lead.task(t, ts, Con{T.Task.new(id, o, fs, l), ts}, c1), (c2, (add.lanes(t, ts, id, o, fs, l, n, c3), (add.owns(t, ts, ss, id, o, fs, l, m, c4), add.wants(t, ts, id, o, fs, l, c5))))),
    (P.text.to(Con{t, Con{T.Task.new(id, o, fs, l), ts}}, ss, L.one.sub(P.Named(Con{t, Con{T.Task.new(id, o, fs, l), ts}}, ss), P.Named(Con{t, ts}, ss), add.named(t, ts, ss, id, o, fs, l, h), P.text.of(Con{t, ts}, ss, h4))), h5))))

def add() -> S.Add.fine():
  +bs => +s => +t => +ts => +ss => +ck => +id => +o => +fs => +l => a => h => k => +n => +m => add.whole(bs, s, t, ts, ss, ck, id, o, fs, l, a, h, k, n, m)

# A TASK IS GONE
# --------------

def lanes.gone(+xs: P.Ts(), +w: T.Task, +ys: P.Ts(), +h: L.Once(T.Tasks.lanes(S.Tasks.at(xs, w, ys)))) -> L.Once(T.Tasks.lanes(P.Join(xs, ys))):
  %Equal.sym(L.Nums(), T.Tasks.lanes(P.Join(xs, ys)), L.On(T.Tasks.lanes(xs), T.Tasks.lanes(ys)), P.lanes.app(xs, ys)) : L.Once(_)
  L.part.once(T.Tasks.lanes(xs), Nil{}, T.Hand.lane(S.Task.hand(w)), T.Tasks.lanes(ys), {==}, (%P.lanes.at(xs, w, ys) : L.Once(_); h))

def wants.gone(+xs: P.Ts(), +w: T.Task, +ys: P.Ts(), +h: L.Once(T.Tasks.wants(S.Tasks.at(xs, w, ys)))) -> L.Once(T.Tasks.wants(P.Join(xs, ys))):
  %Equal.sym(L.Nums(), T.Tasks.wants(P.Join(xs, ys)), L.On(T.Tasks.wants(xs), T.Tasks.wants(ys)), P.wants.app(xs, ys)) : L.Once(_)
  L.part.once(T.Tasks.wants(xs), Nil{}, S.Task.wants(w), T.Tasks.wants(ys), {==}, (%P.wants.at(xs, w, ys) : L.Once(_); h))

# the owners with the values r, around the task w
def owns.around(+xs: P.Ts(), +w: T.Task, +ys: P.Ts(), +r: L.Nums(), h: L.Once(L.On(T.Tasks.owns(S.Tasks.at(xs, w, ys)), r))) -> L.Once(L.On(T.Tasks.owns(xs), L.On(P.Own.ids(S.Task.own(w)), L.On(T.Tasks.owns(ys), r)))):
  %L.on.on(P.Own.ids(S.Task.own(w)), T.Tasks.owns(ys), r) : L.Once(L.On(T.Tasks.owns(xs), _))
  %L.on.on(T.Tasks.owns(xs), L.On(P.Own.ids(S.Task.own(w)), T.Tasks.owns(ys)), r) : L.Once(_)
  %P.owns.at(xs, w, ys) : L.Once(L.On(_, r))
  h

def owns.gone(+xs: P.Ts(), +w: T.Task, +ys: P.Ts(), +r: L.Nums(), +h: L.Once(L.On(T.Tasks.owns(S.Tasks.at(xs, w, ys)), r))) -> L.Once(L.On(T.Tasks.owns(P.Join(xs, ys)), r)):
  %Equal.sym(L.Nums(), T.Tasks.owns(P.Join(xs, ys)), L.On(T.Tasks.owns(xs), T.Tasks.owns(ys)), P.owns.app(xs, ys)) : L.Once(L.On(_, r))
  %Equal.sym(L.Nums(), L.On(L.On(T.Tasks.owns(xs), T.Tasks.owns(ys)), r), L.On(T.Tasks.owns(xs), L.On(T.Tasks.owns(ys), r)), L.on.on(T.Tasks.owns(xs), T.Tasks.owns(ys), r)) : L.Once(_)
  L.part.once(T.Tasks.owns(xs), Nil{}, P.Own.ids(S.Task.own(w)), L.On(T.Tasks.owns(ys), r), {==}, owns.around(xs, w, ys, r, h))

# and its number goes to the values
def owns.said(+xs: P.Ts(), +id: Nat, +o: T.Offer, +fs: T.Frames(), +h: T.Hand, +p: T.Point, +es: List<&2, T.Entry>, +ys: P.Ts(), +r: L.Nums(), +k: L.Once(L.On(T.Tasks.owns(S.Tasks.at(xs, T.Task{Some{T.Own{id, o, fs}}, h, p, es}, ys)), r))) -> L.Once(L.On(T.Tasks.owns(P.Join(xs, ys)), Con{id, r})):
  +a = T.Tasks.owns(xs)
  +b = T.Tasks.owns(ys)
  +e = {L.on.on(a, b, r) : {L.On(L.On(a, b), r) == L.On(a, L.On(b, r)) : L.Nums()}}
  +c = {owns.around(xs, T.Task{Some{T.Own{id, o, fs}}, h, p, es}, ys, r, k) : L.Once(L.On(a, Con{id, L.On(b, r)}))}
  %Equal.sym(L.Nums(), T.Tasks.owns(P.Join(xs, ys)), L.On(a, b), P.owns.app(xs, ys)) : L.Once(L.On(_, Con{id, r}))
  L.more.once(L.On(a, b), id, r, (%Equal.sym(L.Nums(), L.On(L.On(a, b), r), L.On(a, L.On(b, r)), e) : Zero(_, id); L.rest.none(a, id, L.On(b, r), c)), (%Equal.sym(L.Nums(), L.On(L.On(a, b), r), L.On(a, L.On(b, r)), e) : L.Once(_); L.less.once(a, id, L.On(b, r), c)))

# what the others name, with more values
def named.gone(+xs: P.Ts(), +w: T.Task, +ys: P.Ts(), +ss: List<&2, T.Said>, +us: L.Names(), +a: S.All.has(us, P.Named(S.Tasks.at(xs, w, ys), ss))) -> S.All.has(L.Join(S.Tasks.names(P.Join(xs, ys)), us), P.Named(S.Tasks.at(xs, w, ys), ss)):
  +zs = P.Named(S.Tasks.at(xs, w, ys), ss)
  %Equal.sym(L.Names(), S.Tasks.names(P.Join(xs, ys)), L.Join(S.Tasks.names(xs), S.Tasks.names(ys)), P.names.app(xs, ys)) : S.All.has(L.Join(_, us), zs)
  L.all.join(L.Join(S.Tasks.names(xs), S.Tasks.names(ys)), us, zs, L.all.join(S.Tasks.names(xs), S.Tasks.names(ys), zs, part.a(xs, w, ys, ss), L.all.trans(S.Tasks.names(ys), P.Named(ys, ss), zs, L.all.l(S.Tasks.names(ys), T.Saids.named(ss)), part.c(xs, w, ys, ss))), a)

def saids.in(+xs: P.Ts(), +w: T.Task, +ys: P.Ts(), +ss: List<&2, T.Said>) -> S.All.has(T.Saids.named(ss), P.Named(S.Tasks.at(xs, w, ys), ss)):
  L.all.trans(T.Saids.named(ss), P.Named(ys, ss), P.Named(S.Tasks.at(xs, w, ys), ss), L.all.r(S.Tasks.names(ys), T.Saids.named(ss)), part.c(xs, w, ys, ss))

def end.whole(+bs: T.Blocks(), +s: Fl.Step, +t: T.Task, +xs: P.Ts(), +ys: P.Ts(), +ss: List<&2, T.Said>, +ck: Maybe<&2, Ss.Call>, +id: Nat, +o: T.Offer, +fs: T.Frames(), +h: T.Hand, +p: T.Point, +es: List<&2, T.Entry>, +y: Fl.Val,
  a: T.All.fine(bs, s, T.All{Con{t, S.Tasks.at(xs, T.Task{Some{T.Own{id, o, fs}}, h, p, es}, ys)}, ss, ck}), k: T.Said.one(bs, o, y)) -> T.All.fine(bs, s, T.All{Con{t, P.Join(xs, ys)}, Con{T.Said{id, o, y}, ss}, ck}):
  ((h0, h1), (h2, ((c1, (c2, (c3, (c4, c5)))), (h4, h5)))) = a
  +w : T.Task = T.Task{Some{T.Own{id, o, fs}}, h, p, es}
  ((h0, P.fine.less(xs, w, ys, bs, s, h1)), ((k, h2), ((P.lead.task(t, S.Tasks.at(xs, w, ys), P.Join(xs, ys), c1), (P.help.less(xs, w, ys, c2), (lanes.gone(Con{t, xs}, w, ys, c3), (owns.said(Con{t, xs}, id, o, fs, h, p, es, ys, T.Said.ids(ss), c4), wants.gone(Con{t, xs}, w, ys, c5))))),
    (P.text.to(Con{t, P.Join(xs, ys)}, Con{T.Said{id, o, y}, ss}, L.one.sub(P.Named(P.Join(Con{t, xs}, ys), Con{T.Said{id, o, y}, ss}), P.Named(S.Tasks.at(Con{t, xs}, w, ys), ss), named.gone(Con{t, xs}, w, ys, ss, Con{T.Named{id, o}, T.Saids.named(ss)}, (P.named.of(Con{t, xs}, w, ys, ss, T.Named{id, o}, Inl{{==}}), saids.in(Con{t, xs}, w, ys, ss))), P.text.of(Con{t, S.Tasks.at(xs, w, ys)}, ss, h4))), h5))))

def end() -> S.End.fine():
  +bs => +s => +t => +xs => +ys => +ss => +ck => +id => +o => +fs => +h => +p => +es => +y => a => k => end.whole(bs, s, t, xs, ys, ss, ck, id, o, fs, h, p, es, y, a, k)

def drop.whole(+bs: T.Blocks(), +s: Fl.Step, +t: T.Task, +xs: P.Ts(), +w: T.Task, +ys: P.Ts(), +ss: List<&2, T.Said>, +ck: Maybe<&2, Ss.Call>, a: T.All.fine(bs, s, T.All{Con{t, S.Tasks.at(xs, w, ys)}, ss, ck})) -> T.All.fine(bs, s, T.All{Con{t, P.Join(xs, ys)}, ss, ck}):
  ((h0, h1), (h2, ((c1, (c2, (c3, (c4, c5)))), (h4, h5)))) = a
  ((h0, P.fine.less(xs, w, ys, bs, s, h1)), (h2, ((P.lead.task(t, S.Tasks.at(xs, w, ys), P.Join(xs, ys), c1), (P.help.less(xs, w, ys, c2), (lanes.gone(Con{t, xs}, w, ys, c3), (owns.gone(Con{t, xs}, w, ys, T.Said.ids(ss), c4), wants.gone(Con{t, xs}, w, ys, c5))))),
    (P.text.to(Con{t, P.Join(xs, ys)}, ss, L.one.sub(P.Named(P.Join(Con{t, xs}, ys), ss), P.Named(S.Tasks.at(Con{t, xs}, w, ys), ss), named.gone(Con{t, xs}, w, ys, ss, T.Saids.named(ss), saids.in(Con{t, xs}, w, ys, ss)), P.text.of(Con{t, S.Tasks.at(xs, w, ys)}, ss, h4))), h5))))

def drop() -> S.Drop.fine():
  +bs => +s => +t => +xs => +w => +ys => +ss => +ck => a => drop.whole(bs, s, t, xs, w, ys, ss, ck, a)
