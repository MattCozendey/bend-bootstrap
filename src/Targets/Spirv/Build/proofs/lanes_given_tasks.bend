# The tasks of the lanes that get an offer
# ========================================
#
# For Open.law (lanes_open.bend). The offers that lanes_taken.bend deals out become tasks. They stand behind the task of the program: what the lanes stand for stays, and each of them works
# for an offer of the program.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ./lanes_state.bend as S
import ./lanes_all.bend as Al
import ./lanes_all_lists.bend as L
import ./lanes_all_proof.bend as P
import ./lanes_all_more.bend as Mo
import ./lanes_tasks_above.bend as Ab
import ./lanes_tasks_entries.bend as En
import ../../../../Compiler/Select/proofs/sim_path.bend as Ph
import ./lanes_blank.bend as Bl
import ./lanes_tasks_steps.bend as Ts
import ./lanes_offer_real.bend as Of
import ./lanes_owners.bend as O
import ./lanes_now.bend as N
import ./lanes_taken.bend as T

# The new tasks
# -------------

def News(gs: T.Gots()) -> T.Tasks():
  match gs:
    case Nil{}:
      Nil{}
    case Con{T.Got{l, id, +o, +fs}, rest}:
      Con{S.Task.new(id, o, fs, l), News(rest)}

def And(xs: T.Tasks(), ys: T.Tasks()) -> T.Tasks():
  List.append(&2, S.Task, xs, ys)

# the tasks t and rest, with those of gs behind t
def With(t: S.Task, gs: T.Gots(), rest: T.Tasks()) -> T.Tasks():
  Con{t, And(News(gs), rest)}

# Their numbers
# -------------

def or.none(a: Bool, b: Bool, h: T.No(a), g: T.No(b)) -> T.No(Bool.or(a, b)):
  match a:
    case True{}:
      h
    case False{}:
      g

def or.swap(a: Bool, n: Bool, +r: Bool) -> {Bool.or(a, Bool.or(n, r)) == Bool.or(n, Bool.or(a, r)) : Bool}:
  match a n:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def has.three(+a: T.Nats(), +n: T.Nats(), +r: T.Nats(), +x: Nat) -> {S.Nats.has(L.On(a, L.On(n, r)), x) == Bool.or(S.Nats.has(n, x), S.Nats.has(L.On(a, r), x)) : Bool}:
  %Equal.sym(Bool, S.Nats.has(L.On(a, r), x), Bool.or(S.Nats.has(a, x), S.Nats.has(r, x)), O.has.and(a, r, x)) : {S.Nats.has(L.On(a, L.On(n, r)), x) == Bool.or(S.Nats.has(n, x), _) : Bool}
  %Equal.sym(Bool, S.Nats.has(L.On(a, L.On(n, r)), x), Bool.or(S.Nats.has(a, x), S.Nats.has(L.On(n, r), x)), O.has.and(a, L.On(n, r), x)) : {_ == Bool.or(S.Nats.has(n, x), Bool.or(S.Nats.has(a, x), S.Nats.has(r, x))) : Bool}
  %Equal.sym(Bool, S.Nats.has(L.On(n, r), x), Bool.or(S.Nats.has(n, x), S.Nats.has(r, x)), O.has.and(n, r, x)) : {Bool.or(S.Nats.has(a, x), _) == Bool.or(S.Nats.has(n, x), Bool.or(S.Nats.has(a, x), S.Nats.has(r, x))) : Bool}
  or.swap(S.Nats.has(a, x), S.Nats.has(n, x), S.Nats.has(r, x))

def lanes.with(+t: S.Task, +gs: T.Gots(), +rest: T.Tasks(), +x: Nat) -> {S.Nats.has(S.Tasks.lanes(With(t, gs, rest)), x) == Bool.or(S.Nats.has(S.Tasks.lanes(News(gs)), x), S.Nats.has(S.Tasks.lanes(Con{t, rest}), x)) : Bool}:
  +a = S.Hand.lane(Al.Task.hand(t))
  %Equal.sym(T.Nats(), S.Tasks.lanes(Con{t, rest}), L.On(a, S.Tasks.lanes(rest)), P.lanes.con(t, rest)) : {S.Nats.has(S.Tasks.lanes(With(t, gs, rest)), x) == Bool.or(S.Nats.has(S.Tasks.lanes(News(gs)), x), S.Nats.has(_, x)) : Bool}
  %Equal.sym(T.Nats(), S.Tasks.lanes(With(t, gs, rest)), L.On(a, S.Tasks.lanes(And(News(gs), rest))), P.lanes.con(t, And(News(gs), rest))) : {S.Nats.has(_, x) == Bool.or(S.Nats.has(S.Tasks.lanes(News(gs)), x), S.Nats.has(L.On(a, S.Tasks.lanes(rest)), x)) : Bool}
  %Equal.sym(T.Nats(), S.Tasks.lanes(And(News(gs), rest)), L.On(S.Tasks.lanes(News(gs)), S.Tasks.lanes(rest)), P.lanes.app(News(gs), rest)) : {S.Nats.has(L.On(a, _), x) == Bool.or(S.Nats.has(S.Tasks.lanes(News(gs)), x), S.Nats.has(L.On(a, S.Tasks.lanes(rest)), x)) : Bool}
  has.three(a, S.Tasks.lanes(News(gs)), S.Tasks.lanes(rest), x)

def owns.with(+t: S.Task, +gs: T.Gots(), +rest: T.Tasks(), +x: Nat) -> {S.Nats.has(S.Tasks.owns(With(t, gs, rest)), x) == Bool.or(S.Nats.has(S.Tasks.owns(News(gs)), x), S.Nats.has(S.Tasks.owns(Con{t, rest}), x)) : Bool}:
  +a = P.Own.ids(Al.Task.own(t))
  %Equal.sym(T.Nats(), S.Tasks.owns(Con{t, rest}), L.On(a, S.Tasks.owns(rest)), P.owns.con(t, rest)) : {S.Nats.has(S.Tasks.owns(With(t, gs, rest)), x) == Bool.or(S.Nats.has(S.Tasks.owns(News(gs)), x), S.Nats.has(_, x)) : Bool}
  %Equal.sym(T.Nats(), S.Tasks.owns(With(t, gs, rest)), L.On(a, S.Tasks.owns(And(News(gs), rest))), P.owns.con(t, And(News(gs), rest))) : {S.Nats.has(_, x) == Bool.or(S.Nats.has(S.Tasks.owns(News(gs)), x), S.Nats.has(L.On(a, S.Tasks.owns(rest)), x)) : Bool}
  %Equal.sym(T.Nats(), S.Tasks.owns(And(News(gs), rest)), L.On(S.Tasks.owns(News(gs)), S.Tasks.owns(rest)), P.owns.app(News(gs), rest)) : {S.Nats.has(L.On(a, _), x) == Bool.or(S.Nats.has(S.Tasks.owns(News(gs)), x), S.Nats.has(L.On(a, S.Tasks.owns(rest)), x)) : Bool}
  has.three(a, S.Tasks.owns(News(gs)), S.Tasks.owns(rest), x)

def wants.news(gs: T.Gots(), +rest: T.Tasks()) -> {S.Tasks.wants(And(News(gs), rest)) == S.Tasks.wants(rest) : T.Nats()}:
  match gs:
    case Nil{}:
      {==}
    case Con{T.Got{_, _, _, _}, +more}:
      wants.news(more, rest)

def wants.with(t: S.Task, +gs: T.Gots(), +rest: T.Tasks()) -> {S.Tasks.wants(With(t, gs, rest)) == S.Tasks.wants(Con{t, rest}) : T.Nats()}:
  match t:
    case S.Task{_, _, +p, +es}:
      Equal.cong(T.Nats(), T.Nats(), z => L.On(S.Point.ids(p), L.On(S.Entries.ids(es), z)), S.Tasks.wants(And(News(gs), rest)), S.Tasks.wants(rest), wants.news(gs, rest))

def open.news(gs: T.Gots(), +rest: T.Tasks()) -> {N.Tasks.open(And(News(gs), rest)) == N.Tasks.open(rest) : T.Nats()}:
  match gs:
    case Nil{}:
      {==}
    case Con{T.Got{_, _, _, _}, +more}:
      open.news(more, rest)

def open.with(t: S.Task, +gs: T.Gots(), +rest: T.Tasks()) -> {N.Tasks.open(With(t, gs, rest)) == N.Tasks.open(Con{t, rest}) : T.Nats()}:
  match t:
    case S.Task{_, _, _, +es}:
      Equal.cong(T.Nats(), T.Nats(), z => L.On(S.Entries.open(es), z), N.Tasks.open(And(News(gs), rest)), N.Tasks.open(rest), open.news(gs, rest))

def pick.nil(b: Bool) -> {Bool.pick(T.Nats(), b, Nil{}, Nil{}) == Nil{} : T.Nats()}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def offers.news(gs: T.Gots(), +rest: T.Tasks(), +j: Nat) -> {S.Tasks.offers(And(News(gs), rest), j) == S.Tasks.offers(rest, j) : T.Nats()}:
  match gs:
    case Nil{}:
      {==}
    case Con{T.Got{+l, _, _, _}, +more}:
      %Equal.sym(T.Nats(), Bool.pick(T.Nats(), Nat.is_eq(l, j), Nil{}, Nil{}), Nil{}, pick.nil(Nat.is_eq(l, j))) : {L.On(_, S.Tasks.offers(And(News(more), rest), j)) == S.Tasks.offers(rest, j) : T.Nats()}
      offers.news(more, rest, j)

def offers.with(+t: S.Task, +gs: T.Gots(), +rest: T.Tasks(), +j: Nat) -> {S.Tasks.offers(Con{t, rest}, j) == S.Tasks.offers(With(t, gs, rest), j) : T.Nats()}:
  Equal.cong(T.Nats(), T.Nats(), z => L.On(S.Task.offers(t, j), z), S.Tasks.offers(rest, j), S.Tasks.offers(And(News(gs), rest), j), Equal.sym(T.Nats(), S.Tasks.offers(And(News(gs), rest), j), S.Tasks.offers(rest, j), offers.news(gs, rest, j)))

# a lane before lo is none of them
def lanes.news(gs: T.Gots(), +v: T.See, +lo: Nat, +hi: Nat, +x: Nat, f: T.Facts(gs, v, lo, hi), +b: Gc.Le(1n+x, lo)) -> T.No(S.Nats.has(S.Tasks.lanes(News(gs)), x)):
  match gs f:
    case Nil{} _:
      {==}
    case Con{T.Got{+l, _, _, _}, +more} Tuple{(+a, _), (_, r)}:
      +c = {K.le.trans(1n+x, lo, l, b, a) : Gc.Le(1n+x, l)}
      or.none(Nat.is_eq(x, l), S.Nats.has(S.Tasks.lanes(News(more)), x), K.lt.ne(x, l, K.le.lt(x, l, c)), lanes.news(more, v, 1n+l, hi, x, r, K.le.trans(1n+x, l, 1n+l, c, K.le.right(1n, l))))

def owns.if(c: Bool, +v: T.See, +l: Nat, +m: Nat, +id: Nat, +i: Nat, +o: S.Offer, +fs: S.Frames(), +u: S.Offer, +gs: S.Frames(), +once: L.Once(S.Tasks.wants(T.See.ts(v))), +e: {Nat.is_eq(id, i) == c : Bool}, a: T.Fact(v, l, id, o, fs), b: T.Fact(v, m, i, u, gs), +lt: Gc.Le(1n+l, m)) -> T.No(c):
  match c:
    case True{}:
      +s = T.one.got(v, l, m, id, o, fs, u, gs, once, a, (%Equal.sym(Nat, id, i, K.eq.nat(id, i, e)) : T.Fact(v, m, _, u, gs); b))
      K.lt.zero(T.No(True{}), 0n, T.no.less(m, (%s : Gc.Le(1n+_, m); lt)))
    case False{}:
      {==}

# and nobody of them gets the offer of a lane before lo
def owns.news(gs: T.Gots(), +v: T.See, +lo: Nat, +hi: Nat, +l: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +once: L.Once(S.Tasks.wants(T.See.ts(v))), +a: T.Fact(v, l, id, o, fs), f: T.Facts(gs, v, lo, hi), +b: Gc.Le(1n+l, lo)) -> T.No(S.Nats.has(S.Tasks.owns(News(gs)), id)):
  match gs f:
    case Nil{} _:
      {==}
    case Con{T.Got{+m, +i, +u, +gs1}, +more} Tuple{(+le, _), (+c, r)}:
      +d = {K.le.trans(1n+l, lo, m, b, le) : Gc.Le(1n+l, m)}
      or.none(Nat.is_eq(id, i), S.Nats.has(S.Tasks.owns(News(more)), id), owns.if(Nat.is_eq(id, i), v, l, m, id, i, o, fs, u, gs1, once, {==}, a, c, d),
        owns.news(more, v, 1n+m, hi, l, id, o, fs, once, a, r, K.le.trans(1n+l, m, 1n+m, d, K.le.right(1n, m))))

# What the task that offers has
# -----------------------------
#
# S.Task.fine is a Type, so a proof has it once. Here a task gives what a new one needs, and stays

def Two(-A: Type) -> Type:
  A & A

# the open offer o at the frame of o on fs, n frames up or more
def Waiting(+bs: S.Blocks(), +p: S.Point, +o: S.Offer, +fs: S.Frames(), +n: Nat) -> Type:
  Gc.Le(n, En.Len(fs)) & (S.Offer.fine(bs, o) & S.On(S.Point.stay(p), Con{S.Offer.frame(o), fs}))

def entry.two(o: S.Offer, +bs: S.Blocks(), +f: S.Frames(), +p: S.Point, h: S.Offer.fine(bs, o) & S.On(S.Point.stay(p), f)) -> Two(S.Offer.fine(bs, o) & S.On(S.Point.stay(p), f)):
  (+f0, (+us, +q)) = h
  ((f0, (us, q)), (f0, (us, q)))

def pull.first(+bs: S.Blocks(), +s: Fl.Step, +p: S.Point, +id: Nat, +o: S.Offer, +fs: S.Frames(), +more: T.Entries(), +n: Nat, +a: Gc.Le(n, En.Len(fs)), b: Two(S.Offer.fine(bs, o) & S.On(S.Point.stay(p), Con{S.Offer.frame(o), fs})), c: S.Entries.fine(more, bs, s, p, S.Entry.depth(S.Entry{id, o, S.Phase.open{}, fs}))) ->
  S.Entries.fine(Con{S.Entry{id, o, S.Phase.open{}, fs}, more}, bs, s, p, n) & Waiting(bs, p, o, fs, n):
  (x, y) = b
  ((a, (x, c)), (a, y))

def pull.next(+bs: S.Blocks(), +s: Fl.Step, +p: S.Point, +o: S.Offer, +fs: S.Frames(), +x: S.Entry, +rest: T.Entries(), +n: Nat, +a: Gc.Le(n, En.Len(S.Entry.under(x))), b: S.Entry.fine(bs, s, p, x), r: S.Entries.fine(rest, bs, s, p, S.Entry.depth(x)) & Waiting(bs, p, o, fs, S.Entry.depth(x))) ->
  S.Entries.fine(Con{x, rest}, bs, s, p, n) & Waiting(bs, p, o, fs, n):
  (c, (m, w)) = r
  ((a, (b, c)), (K.le.trans(n, S.Entry.depth(x), En.Len(fs), K.le.trans(n, En.Len(S.Entry.under(x)), S.Entry.depth(x), a, K.le.trans(En.Len(S.Entry.under(x)), 1n+En.Len(S.Entry.under(x)), S.Entry.depth(x), K.le.right(1n, En.Len(S.Entry.under(x))), En.under.depth(x))), m), w))

def pull(as: T.Entries(), +bs: S.Blocks(), +s: Fl.Step, +p: S.Point, +id: Nat, +o: S.Offer, +fs: S.Frames(), +more: T.Entries(), +n: Nat, h: S.Entries.fine(List.append(&2, S.Entry, as, Con{S.Entry{id, o, S.Phase.open{}, fs}, more}), bs, s, p, n)) ->
  S.Entries.fine(List.append(&2, S.Entry, as, Con{S.Entry{id, o, S.Phase.open{}, fs}, more}), bs, s, p, n) & Waiting(bs, p, o, fs, n):
  match as:
    case Nil{}:
      (+a, (b, c)) = h
      pull.first(bs, s, p, id, o, fs, more, n, a, entry.two(o, bs, Con{S.Offer.frame(o), fs}, p, b), c)
    case Con{+x, +rest}:
      (+a, (b, c)) = h
      pull.next(bs, s, p, o, fs, x, List.append(&2, S.Entry, rest, Con{S.Entry{id, o, S.Phase.open{}, fs}, more}), n, a, b, pull(rest, bs, s, p, id, o, fs, more, S.Entry.depth(x), c))

# the new task, and that its offer is one of the program
def New(+bs: S.Blocks(), +s: Fl.Step, +l: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames()) -> Type:
  S.Task.fine(bs, s, S.Task.new(id, o, fs, l)) & Of.Task.real(bs, s, S.Task.new(id, o, fs, l))

def make.new(+bs: S.Blocks(), +s: Fl.Step, +own: Maybe<&2, S.Own>, +p: S.Point, +l: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +n: Gc.Le(S.Own.depth(own), En.Len(fs)), +g: Ts.Good(S.Point.stay(p)), w: Two(S.Offer.fine(bs, o) & S.On(S.Point.stay(p), Con{S.Offer.frame(o), fs})), +c: Bl.Sure(own, bs), r: Gc.And(Of.Own.real(bs, s, own), Gc.And(Of.Held(Of.Point.all(p), own, bs, s), Of.Small.at(own, p, bs, s)))) -> New(bs, s, l, id, o, fs):
  ((a, b), y) = w
  (r1, (r2, _)) = r
  (Ts.new.with(o, bs, s, id, fs, l, a, Ts.good.over(S.Point.stay(p), Con{S.Offer.frame(o), fs}, g, Ab.on.over(S.Point.stay(p), Con{S.Offer.frame(o), fs}, b))), Of.new()(bs)(s)(l)(id)(o)(fs)(Of.parts(own, bs, s, p, o, fs, n, y, c, (r1, r2))))

def gives.sure(+bs: S.Blocks(), +s: Fl.Step, +own: Maybe<&2, S.Own>, +j: Nat, +c0: Ss.Call, +es: T.Entries(), +l: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +g: S.Call.suits(bs, c0), c: S.Task.comes(bs, s, own, S.Point.call{c0}) & Bl.Sure(own, bs),
  e1: S.Entries.fine(es, bs, S.Task.start(bs, s, own), S.Point.call{c0}, S.Own.depth(own)), +n: Gc.Le(S.Own.depth(own), En.Len(fs)), +f: S.Offer.fine(bs, o), +v: Ph.Over(S.Call.frames(c0), Con{S.Offer.frame(o), fs}),
  +r: Gc.And(Of.Own.real(bs, s, own), Gc.And(Of.Held(Of.Point.all(S.Point.call{c0}), own, bs, s), Of.Small.at(own, S.Point.call{c0}, bs, s)))) ->
  (S.Task.fine(bs, s, S.Task{own, S.Hand.runs{j}, S.Point.call{c0}, es}) & Gc.And(Of.Own.real(bs, s, own), Gc.And(Of.Held(Of.Point.all(S.Point.call{c0}), own, bs, s), Of.Small.at(own, S.Point.call{c0}, bs, s)))) & New(bs, s, l, id, o, fs):
  (c1, +c2) = c
  (((c1, (g, e1)), r), make.new(bs, s, own, S.Point.call{c0}, l, id, o, fs, n, Ts.suits.good(S.Point.call{c0}, S.Hand.runs{j}, bs, g), ((f, Ab.over.on(S.Call.frames(c0), Con{S.Offer.frame(o), fs}, v)), (f, Ab.over.on(S.Call.frames(c0), Con{S.Offer.frame(o), fs}, v))), c2, r))

def gives.join(+bs: S.Blocks(), +s: Fl.Step, +own: Maybe<&2, S.Own>, +j: Nat, +c0: Ss.Call, +es: T.Entries(), +l: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +g: S.Call.suits(bs, c0), c1: S.Task.comes(bs, s, own, S.Point.call{c0}), e: S.Entries.fine(es, bs, S.Task.start(bs, s, own), S.Point.call{c0}, S.Own.depth(own)) & Waiting(bs, S.Point.call{c0}, o, fs, S.Own.depth(own)), +r: Gc.And(Of.Own.real(bs, s, own), Gc.And(Of.Held(Of.Point.all(S.Point.call{c0}), own, bs, s), Of.Small.at(own, S.Point.call{c0}, bs, s)))) ->
  (S.Task.fine(bs, s, S.Task{own, S.Hand.runs{j}, S.Point.call{c0}, es}) & Gc.And(Of.Own.real(bs, s, own), Gc.And(Of.Held(Of.Point.all(S.Point.call{c0}), own, bs, s), Of.Small.at(own, S.Point.call{c0}, bs, s)))) & New(bs, s, l, id, o, fs):
  (e1, (+n, (+f, (+us, +q)))) = e
  +v = {(us, q) : Ph.Over(S.Call.frames(c0), Con{S.Offer.frame(o), fs})}
  gives.sure(bs, s, own, j, c0, es, l, id, o, fs, g, Bl.sure(own, bs, s, S.Point.call{c0}, Bl.deep(S.Point.call{c0}, S.Offer.frame(o), fs, S.Own.depth(own), n, v), c1), e1, n, f, v, r)

# LEMMA: a task that a lane runs gives a new task for each of its open offers, and stays
def gives(+bs: S.Blocks(), +s: Fl.Step, +own: Maybe<&2, S.Own>, +j: Nat, p: S.Point, +as: T.Entries(), +more: T.Entries(), +l: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), h: S.Task.fine(bs, s, S.Task{own, S.Hand.runs{j}, p, List.append(&2, S.Entry, as, Con{S.Entry{id, o, S.Phase.open{}, fs}, more})}), +r: Gc.And(Of.Own.real(bs, s, own), Gc.And(Of.Held(Of.Point.all(p), own, bs, s), Of.Small.at(own, p, bs, s)))) ->
  (S.Task.fine(bs, s, S.Task{own, S.Hand.runs{j}, p, List.append(&2, S.Entry, as, Con{S.Entry{id, o, S.Phase.open{}, fs}, more})}) & Gc.And(Of.Own.real(bs, s, own), Gc.And(Of.Held(Of.Point.all(p), own, bs, s), Of.Small.at(own, p, bs, s)))) & New(bs, s, l, id, o, fs):
  match p:
    case S.Point.call{+c0}:
      (c, (+g, e)) = h
      gives.join(bs, s, own, j, c0, List.append(&2, S.Entry, as, Con{S.Entry{id, o, S.Phase.open{}, fs}, more}), l, id, o, fs, g, c, pull(as, bs, S.Task.start(bs, s, own), S.Point.call{c0}, id, o, fs, more, S.Own.depth(own), e), r)
    case S.Point.waits{+i, +u, +b, +gs}:
      (_, (z, _)) = h
      Empty.absurd((S.Task.fine(bs, s, S.Task{own, S.Hand.runs{j}, S.Point.waits{i, u, b, gs}, List.append(&2, S.Entry, as, Con{S.Entry{id, o, S.Phase.open{}, fs}, more})}) & Gc.And(Of.Own.real(bs, s, own), Gc.And(Of.Held(Of.Point.all(S.Point.waits{i, u, b, gs}), own, bs, s), Of.Small.at(own, S.Point.waits{i, u, b, gs}, bs, s)))) & New(bs, s, l, id, o, fs), z)

# all tasks, and that they work for offers of the program
def Fine(+ts: T.Tasks(), +bs: S.Blocks(), +s: Fl.Step) -> Type:
  S.Tasks.fine(ts, bs, s) & N.Owns.real(ts, bs, s)

def tasks.first(+bs: S.Blocks(), +s: Fl.Step, +own: Maybe<&2, S.Own>, +h: S.Hand, +p: S.Point, +es: T.Entries(), +rest: T.Tasks(), -G: Type, a: (S.Task.fine(bs, s, S.Task{own, h, p, es}) & Gc.And(Of.Own.real(bs, s, own), Gc.And(Of.Held(Of.Point.all(p), own, bs, s), Of.Small.at(own, p, bs, s)))) & G, b: S.Tasks.fine(rest, bs, s), c: N.Owns.real(rest, bs, s)) -> Fine(Con{S.Task{own, h, p, es}, rest}, bs, s) & G:
  ((x, y), g) = a
  (((x, b), (y, c)), g)

def tasks.rest(+bs: S.Blocks(), +s: Fl.Step, +own: Maybe<&2, S.Own>, +h: S.Hand, +p: S.Point, +es: T.Entries(), +rest: T.Tasks(), -G: Type, x: S.Task.fine(bs, s, S.Task{own, h, p, es}), y: Gc.And(Of.Own.real(bs, s, own), Gc.And(Of.Held(Of.Point.all(p), own, bs, s), Of.Small.at(own, p, bs, s))), a: Fine(rest, bs, s) & G) -> Fine(Con{S.Task{own, h, p, es}, rest}, bs, s) & G:
  ((b, c), g) = a
  (((x, b), (y, c)), g)

def tasks.moved(+x: S.Task, +u: S.Task, +rest: T.Tasks(), +bs: S.Blocks(), +s: Fl.Step, -G: Type, +e: {x == u : S.Task}, f: Fine(Con{u, rest}, bs, s) -> Fine(Con{u, rest}, bs, s) & G, h: Fine(Con{x, rest}, bs, s)) -> Fine(Con{x, rest}, bs, s) & G:
  %Equal.sym(S.Task, x, u, e) : Fine(Con{_, rest}, bs, s) & G
  f((%e : Fine(Con{_, rest}, bs, s); h))

def tasks.head(+bs: S.Blocks(), +s: Fl.Step, +own: Maybe<&2, S.Own>, +j: Nat, +p: S.Point, +as: T.Entries(), +more: T.Entries(), +l: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +rest: T.Tasks(), h: Fine(Con{S.Task{own, S.Hand.runs{j}, p, List.append(&2, S.Entry, as, Con{S.Entry{id, o, S.Phase.open{}, fs}, more})}, rest}, bs, s)) ->
  Fine(Con{S.Task{own, S.Hand.runs{j}, p, List.append(&2, S.Entry, as, Con{S.Entry{id, o, S.Phase.open{}, fs}, more})}, rest}, bs, s) & New(bs, s, l, id, o, fs):
  ((a, b), (c, d)) = h
  tasks.first(bs, s, own, S.Hand.runs{j}, p, List.append(&2, S.Entry, as, Con{S.Entry{id, o, S.Phase.open{}, fs}, more}), rest, New(bs, s, l, id, o, fs), gives(bs, s, own, j, p, as, more, l, id, o, fs, a, c), b, d)

def tasks.give(ts: T.Tasks(), +bs: S.Blocks(), +s: Fl.Step, +own: Maybe<&2, S.Own>, +j: Nat, +p: S.Point, +as: T.Entries(), +more: T.Entries(), +l: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), i: O.Has(ts, S.Task{own, S.Hand.runs{j}, p, List.append(&2, S.Entry, as, Con{S.Entry{id, o, S.Phase.open{}, fs}, more})}), h: Fine(ts, bs, s)) ->
  Fine(ts, bs, s) & New(bs, s, l, id, o, fs):
  match ts i:
    case Nil{} z:
      Empty.absurd(Fine(Nil{}, bs, s) & New(bs, s, l, id, o, fs), z)
    case Con{+x, +rest} Inl{+e}:
      +u = {S.Task{own, S.Hand.runs{j}, p, List.append(&2, S.Entry, as, Con{S.Entry{id, o, S.Phase.open{}, fs}, more})} : S.Task}
      tasks.moved(x, u, rest, bs, s, New(bs, s, l, id, o, fs), e, z => tasks.head(bs, s, own, j, p, as, more, l, id, o, fs, rest, z), h)
    case Con{S.Task{+w, +g, +q, +es}, +rest} Inr{k}:
      ((a, b), (c, d)) = h
      tasks.rest(bs, s, w, g, q, es, rest, New(bs, s, l, id, o, fs), a, c, tasks.give(rest, bs, s, own, j, p, as, more, l, id, o, fs, k, (b, d)))

# One more task, and all of them
# ------------------------------

def names.entries(as: T.Entries(), +more: T.Entries(), +id: Nat, +o: S.Offer, +fs: S.Frames()) -> Al.Has(Al.Entries.names(List.append(&2, S.Entry, as, Con{S.Entry{id, o, S.Phase.open{}, fs}, more})), S.Named{id, o}):
  match as:
    case Nil{}:
      Inl{{==}}
    case Con{S.Entry{_, _, _, _}, +rest}:
      Inr{names.entries(rest, more, id, o, fs)}
    case Con{S.Entry.closed{_, _}, +rest}:
      names.entries(rest, more, id, o, fs)

# the offer of the task u has its name among the tasks
def names.in(ts: T.Tasks(), +u: S.Task, +n: S.Named, i: O.Has(ts, u), h: Al.Has(Al.Task.names(u), n)) -> Al.Has(Al.Tasks.names(ts), n):
  match ts i:
    case Nil{} z:
      Empty.absurd(Al.Has(Nil{}, n), z)
    case Con{+x, +rest} Inl{e}:
      %Equal.sym(S.Task, x, u, e) : Al.Has(L.Join(Al.Task.names(_), Al.Tasks.names(rest)), n)
      L.has.l(Al.Task.names(u), Al.Tasks.names(rest), n, h)
    case Con{+x, +rest} Inr{k}:
      L.has.r(Al.Task.names(x), Al.Tasks.names(rest), n, names.in(rest, u, n, k, h))

def has.right(xs: T.Tasks(), +ys: T.Tasks(), +u: S.Task, i: O.Has(ys, u)) -> O.Has(And(xs, ys), u):
  match xs:
    case Nil{}:
      i
    case Con{_, +rest}:
      Inr{has.right(rest, ys, u, i)}

def has.with(+t: S.Task, +gs: T.Gots(), +rest: T.Tasks(), +u: S.Task, i: O.Has(Con{t, rest}, u)) -> O.Has(With(t, gs, rest), u):
  match i:
    case Inl{e}:
      Inl{e}
    case Inr{k}:
      Inr{has.right(News(gs), rest, u, k)}

# what the lanes stand for, and that they work for offers of the program
def Means(+ts: T.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +bs: S.Blocks(), +s: Fl.Step) -> Type:
  S.All.fine(bs, s, S.All{ts, ss, ck}) & N.All.real(S.All{ts, ss, ck}, bs, s)

def owns.more(t: S.Task, +ys: T.Tasks(), +bs: S.Blocks(), +s: Fl.Step, +l: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), r: N.Owns.real(Con{t, ys}, bs, s), q: Of.Task.real(bs, s, S.Task.new(id, o, fs, l))) -> N.Owns.real(Con{t, Con{S.Task.new(id, o, fs, l), ys}}, bs, s):
  (a, b) = r
  (a, (q, b))

def one.join(+bs: S.Blocks(), +s: Fl.Step, +t: S.Task, +ys: T.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +l: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +nm: Al.Has(Al.Tasks.names(Con{t, ys}), S.Named{id, o}), +n: {Al.Count(S.Tasks.lanes(Con{t, ys}), l) == 0n : Nat}, +m: {Al.Count(L.On(S.Tasks.owns(Con{t, ys}), S.Said.ids(ss)), id) == 0n : Nat},
  b: S.Said.fine(ss, bs) & (S.All.once(S.All{Con{t, ys}, ss, ck}) & (S.Named.agree(S.Tasks.named(Con{t, ys}, S.Saids.named(ss))) & S.Check.comes(bs, s, ck))), kr: Of.Check.real(bs, s, ck), a: Fine(Con{t, ys}, bs, s) & New(bs, s, l, id, o, fs)) -> Means(Con{t, Con{S.Task.new(id, o, fs, l), ys}}, ss, ck, bs, s):
  ((f, r), (k, q)) = a
  (Mo.add()(bs, s, t, ys, ss, ck, id, o, fs, l, (f, b), nm, k, n, m), (owns.more(t, ys, bs, s, l, id, o, fs, r, q), kr))

def one.more(+bs: S.Blocks(), +s: Fl.Step, +t: S.Task, +ys: T.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +l: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +own: Maybe<&2, S.Own>, +j: Nat, +p: S.Point, +as: T.Entries(), +more: T.Entries(), +i: O.Has(Con{t, ys}, S.Task{own, S.Hand.runs{j}, p, List.append(&2, S.Entry, as, Con{S.Entry{id, o, S.Phase.open{}, fs}, more})}),
  +n: T.No(S.Nats.has(S.Tasks.lanes(Con{t, ys}), l)), +m: T.No(S.Nats.has(L.On(S.Tasks.owns(Con{t, ys}), S.Said.ids(ss)), id)), h: Means(Con{t, ys}, ss, ck, bs, s)) -> Means(Con{t, Con{S.Task.new(id, o, fs, l), ys}}, ss, ck, bs, s):
  ((f, b), (r, kr)) = h
  +es = {List.append(&2, S.Entry, as, Con{S.Entry{id, o, S.Phase.open{}, fs}, more}) : T.Entries()}
  one.join(bs, s, t, ys, ss, ck, l, id, o, fs,
    names.in(Con{t, ys}, S.Task{own, S.Hand.runs{j}, p, es}, S.Named{id, o}, i, L.has.r(Al.Own.names(own), L.Join(Al.Point.names(p), Al.Entries.names(es)), S.Named{id, o}, L.has.r(Al.Point.names(p), Al.Entries.names(es), S.Named{id, o}, names.entries(as, more, id, o, fs)))),
    L.has.none(S.Tasks.lanes(Con{t, ys}), l, n), L.has.none(L.On(S.Tasks.owns(Con{t, ys}), S.Said.ids(ss)), id, m), b, kr, tasks.give(Con{t, ys}, bs, s, own, j, p, as, more, l, id, o, fs, i, (f, r)))

def none.either(a: Bool, b: Bool, h: T.No(Bool.or(a, b))) -> Gc.And(T.No(a), T.No(b)):
  match a:
    case True{}:
      K.ft(Gc.And(T.No(True{}), T.No(b)), h)
    case False{}:
      ({==}, h)

def none.right(a: Bool, b: Bool, h: T.No(Bool.or(a, b))) -> T.No(b):
  match a:
    case True{}:
      K.ft(T.No(b), h)
    case False{}:
      h

def owns.none(+t: S.Task, +gs: T.Gots(), +rest: T.Tasks(), +vs: T.Nats(), +id: Nat, +a: T.No(S.Nats.has(S.Tasks.owns(News(gs)), id)), h: Gc.And(T.No(S.Nats.has(S.Tasks.owns(Con{t, rest}), id)), T.No(S.Nats.has(vs, id)))) -> T.No(S.Nats.has(L.On(S.Tasks.owns(With(t, gs, rest)), vs), id)):
  (b, c) = h
  %Equal.sym(Bool, S.Nats.has(L.On(S.Tasks.owns(With(t, gs, rest)), vs), id), Bool.or(S.Nats.has(S.Tasks.owns(With(t, gs, rest)), id), S.Nats.has(vs, id)), O.has.and(S.Tasks.owns(With(t, gs, rest)), vs, id)) : T.No(_)
  or.none(S.Nats.has(S.Tasks.owns(With(t, gs, rest)), id), S.Nats.has(vs, id), (%Equal.sym(Bool, S.Nats.has(S.Tasks.owns(With(t, gs, rest)), id), Bool.or(S.Nats.has(S.Tasks.owns(News(gs)), id), S.Nats.has(S.Tasks.owns(Con{t, rest}), id)), owns.with(t, gs, rest, id)) : T.No(_);
    or.none(S.Nats.has(S.Tasks.owns(News(gs)), id), S.Nats.has(S.Tasks.owns(Con{t, rest}), id), a, b)), c)

def step(+xs: List<&2, U32>, +cs: S.Cells, +mb: Mm.Buffers, +two: Nat, +b: Bool, +bs: S.Blocks(), +s: Fl.Step, +t: S.Task, +rest: T.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +l: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +gs: T.Gots(), +hi: Nat, +once: L.Once(S.Tasks.wants(Con{t, rest})),
  +f: T.Fact(T.See{xs, Con{t, rest}, cs, mb, two, b, S.Said.ids(ss)}, l, id, o, fs), +r: T.Facts(gs, T.See{xs, Con{t, rest}, cs, mb, two, b, S.Said.ids(ss)}, 1n+l, hi), h: Means(With(t, gs, rest), ss, ck, bs, s)) -> Means(With(t, Con{T.Got{l, id, o, fs}, gs}, rest), ss, ck, bs, s):
  match f:
    case ((+j, (+k, (_, (_, (_, (+own, (+p, (+as, (+more, +i))))))))), (_, (+nl, +no))):
      +v = {T.See{xs, Con{t, rest}, cs, mb, two, b, S.Said.ids(ss)} : T.See}
      one.more(bs, s, t, And(News(gs), rest), ss, ck, l, id, o, fs, own, j, p, as, more, has.with(t, gs, rest, S.Task{own, S.Hand.runs{j}, p, List.append(&2, S.Entry, as, Con{S.Entry{id, o, S.Phase.open{}, fs}, more})}, i),
        (%Equal.sym(Bool, S.Nats.has(S.Tasks.lanes(With(t, gs, rest)), l), Bool.or(S.Nats.has(S.Tasks.lanes(News(gs)), l), S.Nats.has(S.Tasks.lanes(Con{t, rest}), l)), lanes.with(t, gs, rest, l)) : T.No(_);
          or.none(S.Nats.has(S.Tasks.lanes(News(gs)), l), S.Nats.has(S.Tasks.lanes(Con{t, rest}), l), lanes.news(gs, v, 1n+l, hi, l, r, K.le.refl(l)), nl)),
        owns.none(t, gs, rest, S.Said.ids(ss), id, owns.news(gs, v, 1n+l, hi, l, id, o, fs, once, f, r, K.le.refl(l)),
          none.either(S.Nats.has(S.Tasks.owns(Con{t, rest}), id), S.Nats.has(S.Said.ids(ss), id), (%O.has.and(S.Tasks.owns(Con{t, rest}), S.Said.ids(ss), id) : T.No(_); no))), h)

# LEMMA: the new tasks keep what the lanes stand for
def all(gs: T.Gots(), +xs: List<&2, U32>, +cs: S.Cells, +mb: Mm.Buffers, +two: Nat, +b: Bool, +bs: S.Blocks(), +s: Fl.Step, +t: S.Task, +rest: T.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +lo: Nat, +hi: Nat, +once: L.Once(S.Tasks.wants(Con{t, rest})),
  f: T.Facts(gs, T.See{xs, Con{t, rest}, cs, mb, two, b, S.Said.ids(ss)}, lo, hi), h: Means(Con{t, rest}, ss, ck, bs, s)) -> Means(With(t, gs, rest), ss, ck, bs, s):
  match gs f:
    case Nil{} _:
      h
    case Con{T.Got{+l, +id, +o, +fs}, +more} Tuple{_, Tuple{+a, +r}}:
      step(xs, cs, mb, two, b, bs, s, t, rest, ss, ck, l, id, o, fs, more, hi, once, a, r, all(more, xs, cs, mb, two, b, bs, s, t, rest, ss, ck, 1n+l, hi, once, r, h))
