# What all tasks of the lanes do keeps what they stand for
# ========================================================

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

def Ts() -> Data:
  S.Tasks()

def Join(xs: Ts(), ys: Ts()) -> Ts():
  List.append(&2, T.Task, xs, ys)

# The numbers of a list of tasks
# ------------------------------

def Own.ids(own: Maybe<&2, T.Own>) -> L.Nums():
  match own:
    case None{}:
      Nil{}
    case Some{T.Own{id, _, _}}:
      [id]

def lanes.con(t: T.Task, +ts: Ts()) -> {T.Tasks.lanes(Con{t, ts}) == L.On(T.Hand.lane(S.Task.hand(t)), T.Tasks.lanes(ts)) : L.Nums()}:
  match t:
    case T.Task{_, _, _, _}:
      {==}

def lanes.app(xs: Ts(), +ys: Ts()) -> {T.Tasks.lanes(Join(xs, ys)) == L.On(T.Tasks.lanes(xs), T.Tasks.lanes(ys)) : L.Nums()}:
  match xs:
    case Nil{}:
      {==}
    case Con{T.Task{+o, +h, +p, +es}, +rest}:
      %Equal.sym(L.Nums(), T.Tasks.lanes(Join(rest, ys)), L.On(T.Tasks.lanes(rest), T.Tasks.lanes(ys)), lanes.app(rest, ys)) : {L.On(T.Hand.lane(h), _) == L.On(L.On(T.Hand.lane(h), T.Tasks.lanes(rest)), T.Tasks.lanes(ys)) : L.Nums()}
      Equal.sym(L.Nums(), L.On(L.On(T.Hand.lane(h), T.Tasks.lanes(rest)), T.Tasks.lanes(ys)), L.On(T.Hand.lane(h), L.On(T.Tasks.lanes(rest), T.Tasks.lanes(ys))), L.on.on(T.Hand.lane(h), T.Tasks.lanes(rest), T.Tasks.lanes(ys)))

def lanes.at(+xs: Ts(), +t: T.Task, +ys: Ts()) -> {T.Tasks.lanes(S.Tasks.at(xs, t, ys)) == L.On(T.Tasks.lanes(xs), L.On(T.Hand.lane(S.Task.hand(t)), T.Tasks.lanes(ys))) : L.Nums()}:
  %lanes.con(t, ys) : {T.Tasks.lanes(S.Tasks.at(xs, t, ys)) == L.On(T.Tasks.lanes(xs), _) : L.Nums()}
  lanes.app(xs, Con{t, ys})

def owns.con(t: T.Task, +ts: Ts()) -> {T.Tasks.owns(Con{t, ts}) == L.On(Own.ids(S.Task.own(t)), T.Tasks.owns(ts)) : L.Nums()}:
  match t:
    case T.Task{None{}, _, _, _}:
      {==}
    case T.Task{Some{T.Own{_, _, _}}, _, _, _}:
      {==}

def owns.app(xs: Ts(), +ys: Ts()) -> {T.Tasks.owns(Join(xs, ys)) == L.On(T.Tasks.owns(xs), T.Tasks.owns(ys)) : L.Nums()}:
  match xs:
    case Nil{}:
      {==}
    case Con{T.Task{None{}, _, _, _}, +rest}:
      owns.app(rest, ys)
    case Con{T.Task{Some{T.Own{+id, _, _}}, _, _, _}, +rest}:
      Equal.cong(L.Nums(), L.Nums(), z => Con{id, z}, T.Tasks.owns(Join(rest, ys)), L.On(T.Tasks.owns(rest), T.Tasks.owns(ys)), owns.app(rest, ys))

def owns.at(+xs: Ts(), +t: T.Task, +ys: Ts()) -> {T.Tasks.owns(S.Tasks.at(xs, t, ys)) == L.On(T.Tasks.owns(xs), L.On(Own.ids(S.Task.own(t)), T.Tasks.owns(ys))) : L.Nums()}:
  %owns.con(t, ys) : {T.Tasks.owns(S.Tasks.at(xs, t, ys)) == L.On(T.Tasks.owns(xs), _) : L.Nums()}
  owns.app(xs, Con{t, ys})

def wants.con(t: T.Task, +ts: Ts()) -> {T.Tasks.wants(Con{t, ts}) == L.On(S.Task.wants(t), T.Tasks.wants(ts)) : L.Nums()}:
  match t:
    case T.Task{_, _, +p, +es}:
      Equal.sym(L.Nums(), L.On(L.On(T.Point.ids(p), T.Entries.ids(es)), T.Tasks.wants(ts)), L.On(T.Point.ids(p), L.On(T.Entries.ids(es), T.Tasks.wants(ts))), L.on.on(T.Point.ids(p), T.Entries.ids(es), T.Tasks.wants(ts)))

def wants.app(xs: Ts(), +ys: Ts()) -> {T.Tasks.wants(Join(xs, ys)) == L.On(T.Tasks.wants(xs), T.Tasks.wants(ys)) : L.Nums()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      %Equal.sym(L.Nums(), T.Tasks.wants(Con{t, Join(rest, ys)}), L.On(S.Task.wants(t), T.Tasks.wants(Join(rest, ys))), wants.con(t, Join(rest, ys))) : {_ == L.On(T.Tasks.wants(Con{t, rest}), T.Tasks.wants(ys)) : L.Nums()}
      %Equal.sym(L.Nums(), T.Tasks.wants(Con{t, rest}), L.On(S.Task.wants(t), T.Tasks.wants(rest)), wants.con(t, rest)) : {L.On(S.Task.wants(t), T.Tasks.wants(Join(rest, ys))) == L.On(_, T.Tasks.wants(ys)) : L.Nums()}
      %Equal.sym(L.Nums(), T.Tasks.wants(Join(rest, ys)), L.On(T.Tasks.wants(rest), T.Tasks.wants(ys)), wants.app(rest, ys)) : {L.On(S.Task.wants(t), _) == L.On(L.On(S.Task.wants(t), T.Tasks.wants(rest)), T.Tasks.wants(ys)) : L.Nums()}
      Equal.sym(L.Nums(), L.On(L.On(S.Task.wants(t), T.Tasks.wants(rest)), T.Tasks.wants(ys)), L.On(S.Task.wants(t), L.On(T.Tasks.wants(rest), T.Tasks.wants(ys))), L.on.on(S.Task.wants(t), T.Tasks.wants(rest), T.Tasks.wants(ys)))

def wants.at(+xs: Ts(), +t: T.Task, +ys: Ts()) -> {T.Tasks.wants(S.Tasks.at(xs, t, ys)) == L.On(T.Tasks.wants(xs), L.On(S.Task.wants(t), T.Tasks.wants(ys))) : L.Nums()}:
  %wants.con(t, ys) : {T.Tasks.wants(S.Tasks.at(xs, t, ys)) == L.On(T.Tasks.wants(xs), _) : L.Nums()}
  wants.app(xs, Con{t, ys})

def join.join(xs: L.Names(), +ys: L.Names(), +zs: L.Names()) -> {L.Join(L.Join(xs, ys), zs) == L.Join(xs, L.Join(ys, zs)) : L.Names()}:
  K.app.assoc(T.Named, xs, ys, zs)

def names.app(xs: Ts(), +ys: Ts()) -> {S.Tasks.names(Join(xs, ys)) == L.Join(S.Tasks.names(xs), S.Tasks.names(ys)) : L.Names()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      %Equal.sym(L.Names(), S.Tasks.names(Join(rest, ys)), L.Join(S.Tasks.names(rest), S.Tasks.names(ys)), names.app(rest, ys)) : {L.Join(S.Task.names(t), _) == L.Join(L.Join(S.Task.names(t), S.Tasks.names(rest)), S.Tasks.names(ys)) : L.Names()}
      Equal.sym(L.Names(), L.Join(L.Join(S.Task.names(t), S.Tasks.names(rest)), S.Tasks.names(ys)), L.Join(S.Task.names(t), L.Join(S.Tasks.names(rest), S.Tasks.names(ys))), join.join(S.Task.names(t), S.Tasks.names(rest), S.Tasks.names(ys)))

def own.text(own: Maybe<&2, T.Own>, +r: L.Names()) -> {T.Own.named(own, r) == L.Join(S.Own.names(own), r) : L.Names()}:
  match own:
    case None{}:
      {==}
    case Some{T.Own{_, _, _}}:
      {==}

def point.text(p: T.Point, +r: L.Names()) -> {T.Point.named(p, r) == L.Join(S.Point.names(p), r) : L.Names()}:
  match p:
    case T.Point.call{_}:
      {==}
    case T.Point.waits{_, _, _, _}:
      {==}

def entries.text(es: List<&2, T.Entry>, +r: L.Names()) -> {T.Entries.named(es, r) == L.Join(S.Entries.names(es), r) : L.Names()}:
  match es:
    case Nil{}:
      {==}
    case Con{T.Entry.closed{_, _}, +rest}:
      entries.text(rest, r)
    case Con{T.Entry{+id, +o, _, _}, +rest}:
      Equal.cong(L.Names(), L.Names(), z => Con{T.Named{id, o}, z}, T.Entries.named(rest, r), L.Join(S.Entries.names(rest), r), entries.text(rest, r))

def task.text(+own: Maybe<&2, T.Own>, +h: T.Hand, +p: T.Point, +es: List<&2, T.Entry>, +r: L.Names()) -> {T.Own.named(own, T.Point.named(p, T.Entries.named(es, r))) == L.Join(S.Task.names(T.Task{own, h, p, es}), r) : L.Names()}:
  %Equal.sym(L.Names(), T.Entries.named(es, r), L.Join(S.Entries.names(es), r), entries.text(es, r)) : {T.Own.named(own, T.Point.named(p, _)) == L.Join(S.Task.names(T.Task{own, h, p, es}), r) : L.Names()}
  %Equal.sym(L.Names(), T.Point.named(p, L.Join(S.Entries.names(es), r)), L.Join(S.Point.names(p), L.Join(S.Entries.names(es), r)), point.text(p, L.Join(S.Entries.names(es), r))) : {T.Own.named(own, _) == L.Join(S.Task.names(T.Task{own, h, p, es}), r) : L.Names()}
  %join.join(S.Point.names(p), S.Entries.names(es), r) : {T.Own.named(own, _) == L.Join(S.Task.names(T.Task{own, h, p, es}), r) : L.Names()}
  Equal.trans(L.Names(), T.Own.named(own, L.Join(L.Join(S.Point.names(p), S.Entries.names(es)), r)), L.Join(S.Own.names(own), L.Join(L.Join(S.Point.names(p), S.Entries.names(es)), r)), L.Join(S.Task.names(T.Task{own, h, p, es}), r), own.text(own, L.Join(L.Join(S.Point.names(p), S.Entries.names(es)), r)),
    Equal.sym(L.Names(), L.Join(S.Task.names(T.Task{own, h, p, es}), r), L.Join(S.Own.names(own), L.Join(L.Join(S.Point.names(p), S.Entries.names(es)), r)), join.join(S.Own.names(own), L.Join(S.Point.names(p), S.Entries.names(es)), r)))

# the list of the text, and the one in parts
def tasks.text(ts: Ts(), +r: L.Names()) -> {T.Tasks.named(ts, r) == L.Join(S.Tasks.names(ts), r) : L.Names()}:
  match ts:
    case Nil{}:
      {==}
    case Con{T.Task{+own, +h, +p, +es}, +rest}:
      %Equal.sym(L.Names(), T.Tasks.named(rest, r), L.Join(S.Tasks.names(rest), r), tasks.text(rest, r)) : {T.Own.named(own, T.Point.named(p, T.Entries.named(es, _))) == L.Join(L.Join(S.Task.names(T.Task{own, h, p, es}), S.Tasks.names(rest)), r) : L.Names()}
      %Equal.sym(L.Names(), L.Join(L.Join(S.Task.names(T.Task{own, h, p, es}), S.Tasks.names(rest)), r), L.Join(S.Task.names(T.Task{own, h, p, es}), L.Join(S.Tasks.names(rest), r)), join.join(S.Task.names(T.Task{own, h, p, es}), S.Tasks.names(rest), r)) : {T.Own.named(own, T.Point.named(p, T.Entries.named(es, L.Join(S.Tasks.names(rest), r)))) == _ : L.Names()}
      task.text(own, h, p, es, L.Join(S.Tasks.names(rest), r))

# all that is named: that of the tasks before t, that of t, and all the rest
def Named(+ts: Ts(), +ss: List<&2, T.Said>) -> L.Names():
  L.Join(S.Tasks.names(ts), T.Saids.named(ss))

def text.of(+ts: Ts(), +ss: List<&2, T.Said>, h: T.Named.agree(T.Tasks.named(ts, T.Saids.named(ss)))) -> T.Named.agree(Named(ts, ss)):
  %tasks.text(ts, T.Saids.named(ss)) : T.Named.agree(_)
  h

def text.to(+ts: Ts(), +ss: List<&2, T.Said>, h: T.Named.agree(Named(ts, ss))) -> T.Named.agree(T.Tasks.named(ts, T.Saids.named(ss))):
  %Equal.sym(L.Names(), T.Tasks.named(ts, T.Saids.named(ss)), Named(ts, ss), tasks.text(ts, T.Saids.named(ss))) : T.Named.agree(_)
  h

def named.at(+xs: Ts(), +t: T.Task, +ys: Ts(), +ss: List<&2, T.Said>) -> {Named(S.Tasks.at(xs, t, ys), ss) == L.Join(S.Tasks.names(xs), L.Join(S.Task.names(t), Named(ys, ss))) : L.Names()}:
  %Equal.sym(L.Names(), S.Tasks.names(S.Tasks.at(xs, t, ys)), L.Join(S.Tasks.names(xs), L.Join(S.Task.names(t), S.Tasks.names(ys))), names.app(xs, Con{t, ys})) : {L.Join(_, T.Saids.named(ss)) == L.Join(S.Tasks.names(xs), L.Join(S.Task.names(t), Named(ys, ss))) : L.Names()}
  %Equal.sym(L.Names(), L.Join(L.Join(S.Tasks.names(xs), L.Join(S.Task.names(t), S.Tasks.names(ys))), T.Saids.named(ss)), L.Join(S.Tasks.names(xs), L.Join(L.Join(S.Task.names(t), S.Tasks.names(ys)), T.Saids.named(ss))), join.join(S.Tasks.names(xs), L.Join(S.Task.names(t), S.Tasks.names(ys)), T.Saids.named(ss))) : {_ == L.Join(S.Tasks.names(xs), L.Join(S.Task.names(t), Named(ys, ss))) : L.Names()}
  Equal.cong(L.Names(), L.Names(), z => L.Join(S.Tasks.names(xs), z), L.Join(L.Join(S.Task.names(t), S.Tasks.names(ys)), T.Saids.named(ss)), L.Join(S.Task.names(t), Named(ys, ss)), join.join(S.Task.names(t), S.Tasks.names(ys), T.Saids.named(ss)))

def named.swap(+xs: Ts(), +t: T.Task, +u: T.Task, +ys: Ts(), +ss: List<&2, T.Said>, +a: S.All.has(S.Task.names(u), S.Task.names(t))) -> S.All.has(Named(S.Tasks.at(xs, u, ys), ss), Named(S.Tasks.at(xs, t, ys), ss)):
  %Equal.sym(L.Names(), Named(S.Tasks.at(xs, u, ys), ss), L.Join(S.Tasks.names(xs), L.Join(S.Task.names(u), Named(ys, ss))), named.at(xs, u, ys, ss)) : S.All.has(_, Named(S.Tasks.at(xs, t, ys), ss))
  %Equal.sym(L.Names(), Named(S.Tasks.at(xs, t, ys), ss), L.Join(S.Tasks.names(xs), L.Join(S.Task.names(t), Named(ys, ss))), named.at(xs, t, ys, ss)) : S.All.has(L.Join(S.Tasks.names(xs), L.Join(S.Task.names(u), Named(ys, ss))), _)
  L.all.part(S.Tasks.names(xs), S.Task.names(u), S.Task.names(t), Named(ys, ss), a)

def is_none(own: Maybe<&2, T.Own>) -> Bool:
  match own:
    case None{}:
      True{}
    case Some{_}:
      False{}

# Which task is that of the program
# ---------------------------------

def suits.lead(own: Maybe<&2, T.Own>, h: T.Hand, +p: T.Point, +es: List<&2, T.Entry>, +ys: Ts(), +n: {is_none(own) == True{} : Bool}, a: S.Hand.suits(own, h)) -> T.Tasks.lead(Con{T.Task{own, h, p, es}, ys}):
  match own h:
    case None{} T.Hand.runs{+l}:
      a
    case None{} T.Hand.parks{}:
      Unit{}
    case None{} T.Hand.leaves{+l}:
      Empty.absurd(Empty, a)
    case None{} T.Hand.left{}:
      Empty.absurd(Empty, a)
    case Some{+o} T.Hand.runs{+l}:
      K.ft(Empty, Equal.sym(Bool, False{}, True{}, n))
    case Some{+o} T.Hand.parks{}:
      K.ft(Empty, Equal.sym(Bool, False{}, True{}, n))
    case Some{+o} T.Hand.leaves{+l}:
      K.ft(Empty, Equal.sym(Bool, False{}, True{}, n))
    case Some{+o} T.Hand.left{}:
      K.ft(Empty, Equal.sym(Bool, False{}, True{}, n))

def lead.none(own: Maybe<&2, T.Own>, h: T.Hand, +p: T.Point, +es: List<&2, T.Entry>, +ys: Ts(), a: T.Tasks.lead(Con{T.Task{own, h, p, es}, ys})) -> {is_none(own) == True{} : Bool}:
  match own h:
    case None{} +k:
      {==}
    case Some{+o} T.Hand.runs{+l}:
      Empty.absurd({False{} == True{} : Bool}, a)
    case Some{+o} T.Hand.parks{}:
      Empty.absurd({False{} == True{} : Bool}, a)
    case Some{+o} T.Hand.leaves{+l}:
      Empty.absurd({False{} == True{} : Bool}, a)
    case Some{+o} T.Hand.left{}:
      Empty.absurd({False{} == True{} : Bool}, a)

# the first task alone decides
def lead.any(own: Maybe<&2, T.Own>, h: T.Hand, +p: T.Point, +es: List<&2, T.Entry>, +ys: Ts(), +zs: Ts(), a: T.Tasks.lead(Con{T.Task{own, h, p, es}, ys})) -> T.Tasks.lead(Con{T.Task{own, h, p, es}, zs}):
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

def lead.task(t: T.Task, +ys: Ts(), +zs: Ts(), a: T.Tasks.lead(Con{t, ys})) -> T.Tasks.lead(Con{t, zs}):
  match t:
    case T.Task{+own, +h, +p, +es}:
      lead.any(own, h, p, es, ys, zs, a)

def lead.first(t: T.Task, u: T.Task, +ys: Ts(), +e: {S.Task.own(u) == S.Task.own(t) : Maybe<&2, T.Own>}, a: S.Hand.suits(S.Task.own(u), S.Task.hand(u)), h: T.Tasks.lead(Con{t, ys})) -> T.Tasks.lead(Con{u, ys}):
  match t u:
    case T.Task{+o1, +h1, +p1, +e1} T.Task{+o2, +h2, +p2, +e2}:
      suits.lead(o2, h2, p2, e2, ys, (%Equal.sym(Maybe<&2, T.Own>, o2, o1, e) : {is_none(_) == True{} : Bool}; lead.none(o1, h1, p1, e1, ys, h)), a)

def lead.swap(xs: Ts(), +t: T.Task, +u: T.Task, +ys: Ts(), +e: {S.Task.own(u) == S.Task.own(t) : Maybe<&2, T.Own>}, a: S.Hand.suits(S.Task.own(u), S.Task.hand(u)), h: T.Tasks.lead(S.Tasks.at(xs, t, ys))) -> T.Tasks.lead(S.Tasks.at(xs, u, ys)):
  match xs:
    case Nil{}:
      lead.first(t, u, ys, e, a, h)
    case Con{+x, +rest}:
      lead.task(x, S.Tasks.at(rest, t, ys), S.Tasks.at(rest, u, ys), h)

# the others are helpers
def help.own(own: Maybe<&2, T.Own>, h: T.Hand, +p: T.Point, +es: List<&2, T.Entry>, +ys: Ts(), a: T.Tasks.help(Con{T.Task{own, h, p, es}, ys})) -> Gc.And({is_none(own) == False{} : Bool}, Gc.And(S.Hand.suits(own, h), T.Tasks.help(ys))):
  match own h:
    case None{} T.Hand.runs{+l}:
      Empty.absurd(Gc.And({True{} == False{} : Bool}, Gc.And(S.Hand.suits(None{}, T.Hand.runs{l}), T.Tasks.help(ys))), a)
    case None{} T.Hand.parks{}:
      Empty.absurd(Gc.And({True{} == False{} : Bool}, Gc.And(S.Hand.suits(None{}, T.Hand.parks{}), T.Tasks.help(ys))), a)
    case None{} T.Hand.leaves{+l}:
      Empty.absurd(Gc.And({True{} == False{} : Bool}, Gc.And(S.Hand.suits(None{}, T.Hand.leaves{l}), T.Tasks.help(ys))), a)
    case None{} T.Hand.left{}:
      Empty.absurd(Gc.And({True{} == False{} : Bool}, Gc.And(S.Hand.suits(None{}, T.Hand.left{}), T.Tasks.help(ys))), a)
    case Some{+o} T.Hand.runs{+l}:
      ({==}, (Unit{}, a))
    case Some{+o} T.Hand.parks{}:
      Empty.absurd(Gc.And({False{} == False{} : Bool}, Gc.And(S.Hand.suits(Some{o}, T.Hand.parks{}), T.Tasks.help(ys))), a)
    case Some{+o} T.Hand.leaves{+l}:
      ({==}, (Unit{}, a))
    case Some{+o} T.Hand.left{}:
      ({==}, (Unit{}, a))

def help.make(own: Maybe<&2, T.Own>, h: T.Hand, +p: T.Point, +es: List<&2, T.Entry>, +ys: Ts(), +n: {is_none(own) == False{} : Bool}, b: S.Hand.suits(own, h), a: T.Tasks.help(ys)) -> T.Tasks.help(Con{T.Task{own, h, p, es}, ys}):
  match own h:
    case None{} T.Hand.runs{+l}:
      K.ft(Empty, n)
    case None{} T.Hand.parks{}:
      K.ft(Empty, n)
    case None{} T.Hand.leaves{+l}:
      K.ft(Empty, n)
    case None{} T.Hand.left{}:
      K.ft(Empty, n)
    case Some{+o} T.Hand.runs{+l}:
      a
    case Some{+o} T.Hand.parks{}:
      b
    case Some{+o} T.Hand.leaves{+l}:
      a
    case Some{+o} T.Hand.left{}:
      a

def Helper(+t: T.Task) -> Data:
  Gc.And({is_none(S.Task.own(t)) == False{} : Bool}, S.Hand.suits(S.Task.own(t), S.Task.hand(t)))

def helper.pair(-own: Maybe<&2, T.Own>, -h: T.Hand, -ys: Ts(), a: Gc.And({is_none(own) == False{} : Bool}, Gc.And(S.Hand.suits(own, h), T.Tasks.help(ys)))) -> Gc.And(Gc.And({is_none(own) == False{} : Bool}, S.Hand.suits(own, h)), T.Tasks.help(ys)):
  (n, (b, c)) = a
  ((n, b), c)

def help.con(t: T.Task, +ys: Ts(), a: T.Tasks.help(Con{t, ys})) -> Gc.And(Helper(t), T.Tasks.help(ys)):
  match t:
    case T.Task{+own, +h, +p, +es}:
      helper.pair(own, h, ys, help.own(own, h, p, es, ys, a))

def help.of(t: T.Task, +ys: Ts(), a: Helper(t), b: T.Tasks.help(ys)) -> T.Tasks.help(Con{t, ys}):
  match t:
    case T.Task{+own, +h, +p, +es}:
      (n, c) = a
      help.make(own, h, p, es, ys, n, c, b)

def help.if(+t: T.Task, +ys: Ts(), +zs: Ts(), a: Gc.And(Helper(t), T.Tasks.help(ys)), f: T.Tasks.help(ys) -> T.Tasks.help(zs)) -> T.Tasks.help(Con{t, zs}):
  (b, c) = a
  help.of(t, zs, b, f(c))

def help.new(+t: T.Task, +u: T.Task, +ys: Ts(), +e: {S.Task.own(u) == S.Task.own(t) : Maybe<&2, T.Own>}, b: S.Hand.suits(S.Task.own(u), S.Task.hand(u)), a: Gc.And(Helper(t), T.Tasks.help(ys))) -> T.Tasks.help(Con{u, ys}):
  ((n, _), c) = a
  help.of(u, ys, ((%Equal.sym(Maybe<&2, T.Own>, S.Task.own(u), S.Task.own(t), e) : {is_none(_) == False{} : Bool}; n), b), c)

def help.swap(xs: Ts(), +t: T.Task, +u: T.Task, +ys: Ts(), +e: {S.Task.own(u) == S.Task.own(t) : Maybe<&2, T.Own>}, b: S.Hand.suits(S.Task.own(u), S.Task.hand(u)), a: T.Tasks.help(S.Tasks.at(xs, t, ys))) -> T.Tasks.help(S.Tasks.at(xs, u, ys)):
  match xs:
    case Nil{}:
      help.new(t, u, ys, e, b, help.con(t, ys, a))
    case Con{+x, +rest}:
      help.if(x, S.Tasks.at(rest, t, ys), S.Tasks.at(rest, u, ys), help.con(x, S.Tasks.at(rest, t, ys), a), k => help.swap(rest, t, u, ys, e, b, k))

def help.rest(xs: Ts(), +t: T.Task, +u: T.Task, +ys: Ts(), +e: {S.Task.own(u) == S.Task.own(t) : Maybe<&2, T.Own>}, b: S.Hand.suits(S.Task.own(u), S.Task.hand(u)), a: T.Tasks.help(T.Tasks.rest(S.Tasks.at(xs, t, ys)))) -> T.Tasks.help(T.Tasks.rest(S.Tasks.at(xs, u, ys))):
  match xs:
    case Nil{}:
      a
    case Con{+x, +rest}:
      help.swap(rest, t, u, ys, e, b, a)

def help.tail(+t: T.Task, +ys: Ts(), a: Gc.And(Helper(t), T.Tasks.help(ys))) -> T.Tasks.help(ys):
  (_, b) = a
  b

def help.less(xs: Ts(), +t: T.Task, +ys: Ts(), a: T.Tasks.help(S.Tasks.at(xs, t, ys))) -> T.Tasks.help(Join(xs, ys)):
  match xs:
    case Nil{}:
      help.tail(t, ys, help.con(t, ys, a))
    case Con{+x, +rest}:
      help.if(x, S.Tasks.at(rest, t, ys), Join(rest, ys), help.con(x, S.Tasks.at(rest, t, ys), a), k => help.less(rest, t, ys, k))

# Each task alone
# ---------------

def fine.swap(xs: Ts(), +t: T.Task, +u: T.Task, +ys: Ts(), +bs: T.Blocks(), +s: Fl.Step, h: T.Tasks.fine(S.Tasks.at(xs, t, ys), bs, s), k: T.Task.fine(bs, s, u)) -> T.Tasks.fine(S.Tasks.at(xs, u, ys), bs, s):
  match xs:
    case Nil{}:
      (_, b) = h
      (k, b)
    case Con{+x, +rest}:
      (a, b) = h
      (a, fine.swap(rest, t, u, ys, bs, s, b, k))

def fine.less(xs: Ts(), +t: T.Task, +ys: Ts(), +bs: T.Blocks(), +s: Fl.Step, h: T.Tasks.fine(S.Tasks.at(xs, t, ys), bs, s)) -> T.Tasks.fine(Join(xs, ys), bs, s):
  match xs:
    case Nil{}:
      (_, b) = h
      b
    case Con{+x, +rest}:
      (a, b) = h
      (a, fine.less(rest, t, ys, bs, s, b))

# ONE TASK CHANGES
# ----------------

def owns.swap(+xs: Ts(), +t: T.Task, +u: T.Task, +ys: Ts(), +e: {S.Task.own(u) == S.Task.own(t) : Maybe<&2, T.Own>}) -> {T.Tasks.owns(S.Tasks.at(xs, t, ys)) == T.Tasks.owns(S.Tasks.at(xs, u, ys)) : L.Nums()}:
  %Equal.sym(L.Nums(), T.Tasks.owns(S.Tasks.at(xs, u, ys)), L.On(T.Tasks.owns(xs), L.On(Own.ids(S.Task.own(u)), T.Tasks.owns(ys))), owns.at(xs, u, ys)) : {T.Tasks.owns(S.Tasks.at(xs, t, ys)) == _ : L.Nums()}
  %Equal.sym(Maybe<&2, T.Own>, S.Task.own(u), S.Task.own(t), e) : {T.Tasks.owns(S.Tasks.at(xs, t, ys)) == L.On(T.Tasks.owns(xs), L.On(Own.ids(_), T.Tasks.owns(ys))) : L.Nums()}
  owns.at(xs, t, ys)

def wants.once(+xs: Ts(), +t: T.Task, +u: T.Task, +ys: Ts(), +f: S.Few(S.Task.wants(u), S.Task.wants(t)), +h: L.Once(T.Tasks.wants(S.Tasks.at(xs, t, ys)))) -> L.Once(T.Tasks.wants(S.Tasks.at(xs, u, ys))):
  %Equal.sym(L.Nums(), T.Tasks.wants(S.Tasks.at(xs, u, ys)), L.On(T.Tasks.wants(xs), L.On(S.Task.wants(u), T.Tasks.wants(ys))), wants.at(xs, u, ys)) : L.Once(_)
  L.part.once(T.Tasks.wants(xs), S.Task.wants(u), S.Task.wants(t), T.Tasks.wants(ys), f, (%wants.at(xs, t, ys) : L.Once(_); h))

def lanes.once(+xs: Ts(), +t: T.Task, +u: T.Task, +ys: Ts(), +f: S.Few(T.Hand.lane(S.Task.hand(u)), T.Hand.lane(S.Task.hand(t))), +h: L.Once(T.Tasks.lanes(S.Tasks.at(xs, t, ys)))) -> L.Once(T.Tasks.lanes(S.Tasks.at(xs, u, ys))):
  %Equal.sym(L.Nums(), T.Tasks.lanes(S.Tasks.at(xs, u, ys)), L.On(T.Tasks.lanes(xs), L.On(T.Hand.lane(S.Task.hand(u)), T.Tasks.lanes(ys))), lanes.at(xs, u, ys)) : L.Once(_)
  L.part.once(T.Tasks.lanes(xs), T.Hand.lane(S.Task.hand(u)), T.Hand.lane(S.Task.hand(t)), T.Tasks.lanes(ys), f, (%lanes.at(xs, t, ys) : L.Once(_); h))

# all but the lanes of the tasks
def swap.with(+bs: T.Blocks(), +s: Fl.Step, +xs: Ts(), +t: T.Task, +u: T.Task, +ys: Ts(), +ss: List<&2, T.Said>, +ck: Maybe<&2, Ss.Call>, h: T.All.fine(bs, s, T.All{S.Tasks.at(xs, t, ys), ss, ck}), b: S.Keeps(t, u), k: T.Task.fine(bs, s, u),
  g: L.Once(T.Tasks.lanes(S.Tasks.at(xs, t, ys))) -> L.Once(T.Tasks.lanes(S.Tasks.at(xs, u, ys)))) -> T.All.fine(bs, s, T.All{S.Tasks.at(xs, u, ys), ss, ck}):
  (h1, (h2, ((c1, (c2, (c3, (c4, c5)))), (h4, h5)))) = h
  (+b1, (+b2, (b3, b4))) = b
  (fine.swap(xs, t, u, ys, bs, s, h1, k), (h2, ((lead.swap(xs, t, u, ys, b1, b2, c1), (help.rest(xs, t, u, ys, b1, b2, c2), (g(c3), ((%owns.swap(xs, t, u, ys, b1) : L.Once(L.On(_, T.Said.ids(ss))); c4), wants.once(xs, t, u, ys, b3, c5))))),
    (text.to(S.Tasks.at(xs, u, ys), ss, L.one.sub(Named(S.Tasks.at(xs, u, ys), ss), Named(S.Tasks.at(xs, t, ys), ss), named.swap(xs, t, u, ys, ss, b4), text.of(S.Tasks.at(xs, t, ys), ss, h4))), h5))))

def swap.whole(+bs: T.Blocks(), +s: Fl.Step, +xs: Ts(), +t: T.Task, +u: T.Task, +ys: Ts(), +ss: List<&2, T.Said>, +ck: Maybe<&2, Ss.Call>, h: T.All.fine(bs, s, T.All{S.Tasks.at(xs, t, ys), ss, ck}), b: S.Becomes(t, u), k: T.Task.fine(bs, s, u)) -> T.All.fine(bs, s, T.All{S.Tasks.at(xs, u, ys), ss, ck}):
  (a, +f) = b
  swap.with(bs, s, xs, t, u, ys, ss, ck, h, a, k, g => lanes.once(xs, t, u, ys, f, g))

def swap() -> S.Swap.fine():
  +bs => +s => +xs => +t => +u => +ys => +ss => +ck => h => b => k => swap.whole(bs, s, xs, t, u, ys, ss, ck, h, b, k)

# A lane takes a task that was left
# ---------------------------------

def none.part(+a: L.Nums(), +t: L.Nums(), +b: L.Nums(), +l: Nat, h: {S.Count(L.On(a, L.On(t, b)), l) == 0n : Nat}) -> {S.Count(L.On(a, b), l) == 0n : Nat}:
  K.le.zero(S.Count(L.On(a, b), l), (%h : Gc.Le(S.Count(L.On(a, b), l), _); L.part.at(a, Nil{}, t, b, l, {==})))

def lanes.take(+xs: Ts(), +t: T.Task, +u: T.Task, +ys: Ts(), +l: Nat, +e: {S.Task.hand(u) == T.Hand.runs{l} : T.Hand}, +n: {S.Count(T.Tasks.lanes(S.Tasks.at(xs, t, ys)), l) == 0n : Nat}, +h: L.Once(T.Tasks.lanes(S.Tasks.at(xs, t, ys)))) -> L.Once(T.Tasks.lanes(S.Tasks.at(xs, u, ys))):
  %Equal.sym(L.Nums(), T.Tasks.lanes(S.Tasks.at(xs, u, ys)), L.On(T.Tasks.lanes(xs), L.On(T.Hand.lane(S.Task.hand(u)), T.Tasks.lanes(ys))), lanes.at(xs, u, ys)) : L.Once(_)
  %Equal.sym(T.Hand, S.Task.hand(u), T.Hand.runs{l}, e) : L.Once(L.On(T.Tasks.lanes(xs), L.On(T.Hand.lane(_), T.Tasks.lanes(ys))))
  L.more.once(T.Tasks.lanes(xs), l, T.Tasks.lanes(ys), none.part(T.Tasks.lanes(xs), T.Hand.lane(S.Task.hand(t)), T.Tasks.lanes(ys), l, (%lanes.at(xs, t, ys) : {S.Count(_, l) == 0n : Nat}; n)),
    L.part.once(T.Tasks.lanes(xs), Nil{}, T.Hand.lane(S.Task.hand(t)), T.Tasks.lanes(ys), {==}, (%lanes.at(xs, t, ys) : L.Once(_); h)))

def take() -> S.Take.fine():
  +bs => +s => +xs => +t => +u => +ys => +ss => +ck => +l => h => b => +e => +n => k => swap.with(bs, s, xs, t, u, ys, ss, ck, h, b, k, g => lanes.take(xs, t, u, ys, l, e, n, g))

# What is said under a number
# ---------------------------

def waits.name(+own: Maybe<&2, T.Own>, +h: T.Hand, +id: Nat, +o: T.Offer, +r: Nc.Beside, +fs: T.Frames(), +es: List<&2, T.Entry>) -> S.Has(S.Task.names(T.Task{own, h, T.Point.waits{id, o, r, fs}, es}), T.Named{id, o}):
  L.has.r(S.Own.names(own), Con{T.Named{id, o}, S.Entries.names(es)}, T.Named{id, o}, Inl{{==}})

def named.of(+xs: Ts(), +t: T.Task, +ys: Ts(), +ss: List<&2, T.Said>, +n: T.Named, h: S.Has(S.Task.names(t), n)) -> S.Has(Named(S.Tasks.at(xs, t, ys), ss), n):
  %Equal.sym(L.Names(), Named(S.Tasks.at(xs, t, ys), ss), L.Join(S.Tasks.names(xs), L.Join(S.Task.names(t), Named(ys, ss))), named.at(xs, t, ys, ss)) : S.Has(_, n)
  L.has.r(S.Tasks.names(xs), L.Join(S.Task.names(t), Named(ys, ss)), n, L.has.l(S.Task.names(t), Named(ys, ss), n, h))

def same.of(+bs: T.Blocks(), +s: Fl.Step, +ts: Ts(), +ss: List<&2, T.Said>, +ck: Maybe<&2, Ss.Call>, +id: Nat, +o: T.Offer, +q: T.Offer, h: T.All.fine(bs, s, T.All{ts, ss, ck}), a: S.Has(Named(ts, ss), T.Named{id, o}), b: S.Has(Named(ts, ss), T.Named{id, q})) -> {o == q : T.Offer}:
  (_, (_, (_, (f, _)))) = h
  L.agree.at(Named(ts, ss), id, o, q, text.of(ts, ss, f), a, b)

def same() -> S.Same.offer():
  +bs => +s => +xs => +own => +h => +id => +o => +r => +fs => +es => +ys => +ss => +ck => +q => k => a =>
    same.of(bs, s, S.Tasks.at(xs, T.Task{own, h, T.Point.waits{id, o, r, fs}, es}, ys), ss, ck, id, o, q, k, named.of(xs, T.Task{own, h, T.Point.waits{id, o, r, fs}, es}, ys, ss, T.Named{id, o}, waits.name(own, h, id, o, r, fs, es)),
      L.has.r(S.Tasks.names(S.Tasks.at(xs, T.Task{own, h, T.Point.waits{id, o, r, fs}, es}, ys)), T.Saids.named(ss), T.Named{id, q}, a))

# A stop, the way back, a checkpoint
# ----------------------------------

def lane.once(h: T.Hand) -> L.Once(L.On(T.Hand.lane(h), Nil{})):
  match h:
    case T.Hand.runs{_}:
      {==}
    case T.Hand.parks{}:
      {==}
    case T.Hand.leaves{_}:
      {==}
    case T.Hand.left{}:
      {==}

def point.once(p: T.Point) -> L.Once(L.On(T.Point.ids(p), Nil{})):
  match p:
    case T.Point.call{_}:
      {==}
    case T.Point.waits{_, _, _, _}:
      {==}

def own.once(own: Maybe<&2, T.Own>, +h: T.Hand, +p: T.Point) -> L.Once(L.On(T.Tasks.owns([T.Task{own, h, p, Nil{}}]), Nil{})):
  match own:
    case None{}:
      {==}
    case Some{T.Own{_, _, _}}:
      {==}

def stop.names(+own: Maybe<&2, T.Own>, +h: T.Hand, +p: T.Point, +es: List<&2, T.Entry>, +rest: Ts(), +ss: List<&2, T.Said>) -> S.All.has(Named([T.Task{own, h, p, Nil{}}], Nil{}), Named(Con{T.Task{own, h, p, es}, rest}, ss)):
  +zs = Named(Con{T.Task{own, h, p, es}, rest}, ss)
  +a = {(%Equal.sym(L.Names(), zs, L.Join(S.Task.names(T.Task{own, h, p, es}), Named(rest, ss)), named.at(Nil{}, T.Task{own, h, p, es}, rest, ss)) : S.All.has(S.Task.names(T.Task{own, h, p, es}), _); L.all.l(S.Task.names(T.Task{own, h, p, es}), Named(rest, ss))) : S.All.has(S.Task.names(T.Task{own, h, p, es}), zs)}
  +b = {L.all.trans(L.Join(S.Own.names(own), L.Join(S.Point.names(p), Nil{})), S.Task.names(T.Task{own, h, p, es}), zs,
    L.all.join(S.Own.names(own), L.Join(S.Point.names(p), Nil{}), S.Task.names(T.Task{own, h, p, es}), L.all.l(S.Own.names(own), L.Join(S.Point.names(p), S.Entries.names(es))),
      L.all.trans(L.Join(S.Point.names(p), Nil{}), L.Join(S.Point.names(p), S.Entries.names(es)), S.Task.names(T.Task{own, h, p, es}), L.all.join(S.Point.names(p), Nil{}, L.Join(S.Point.names(p), S.Entries.names(es)), L.all.l(S.Point.names(p), S.Entries.names(es)), Unit{}), L.all.r(S.Own.names(own), L.Join(S.Point.names(p), S.Entries.names(es))))), a) :
    S.All.has(L.Join(S.Own.names(own), L.Join(S.Point.names(p), Nil{})), zs)}
  L.all.join(L.Join(L.Join(S.Own.names(own), L.Join(S.Point.names(p), Nil{})), Nil{}), Nil{}, zs, L.all.join(L.Join(S.Own.names(own), L.Join(S.Point.names(p), Nil{})), Nil{}, zs, b, Unit{}), Unit{})

def stop.task(+bs: T.Blocks(), +s: Fl.Step, +own: Maybe<&2, T.Own>, +h: T.Hand, +p: T.Point, +es: List<&2, T.Entry>, k: T.Task.fine(bs, s, T.Task{own, h, p, es})) -> T.Task.fine(bs, s, T.Task{own, h, p, Nil{}}):
  (a, (b, _)) = k
  (a, (b, Unit{}))

def lead.less(own: Maybe<&2, T.Own>, h: T.Hand, +p: T.Point, +es: List<&2, T.Entry>, +rest: Ts(), a: T.Tasks.lead(Con{T.Task{own, h, p, es}, rest})) -> T.Tasks.lead([T.Task{own, h, p, Nil{}}]):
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

def stop.fine(+bs: T.Blocks(), +s: Fl.Step, a: T.All, h: T.All.fine(bs, s, a)) -> T.All.fine(bs, s, T.All.stop(a)):
  match a:
    case T.All{Nil{}, +ss, +ck}:
      h
    case T.All{Con{T.Task{+own, +hd, +p, +es}, +rest}, +ss, +ck}:
      ((h0, _), (_, ((c1, _), (h4, _)))) = h
      ((stop.task(bs, s, own, hd, p, es, h0), Unit{}), (Unit{}, ((lead.less(own, hd, p, es, rest, c1), (Unit{}, (lane.once(hd), (own.once(own, hd, p), point.once(p))))),
        (text.to([T.Task{own, hd, p, Nil{}}], Nil{}, L.one.sub(Named([T.Task{own, hd, p, Nil{}}], Nil{}), Named(Con{T.Task{own, hd, p, es}, rest}, ss), stop.names(own, hd, p, es, rest, ss), text.of(Con{T.Task{own, hd, p, es}, rest}, ss, h4))), Unit{}))))

def stop() -> S.Stop.fine():
  +bs => +s => +a => h => stop.fine(bs, s, a, h)

def back.of(+bs: T.Blocks(), +s: Fl.Step, +c: Ss.Call, k: T.Check.comes(bs, s, Some{c})) -> T.All.fine(bs, s, T.All{[T.Task{None{}, T.Hand.runs{0n}, T.Point.call{c}, Nil{}}], Nil{}, None{}}):
  (a, b) = k
  (((a, (b, Unit{})), Unit{}), (Unit{}, (({==}, (Unit{}, ({==}, ({==}, {==})))), (Unit{}, Unit{}))))

def back.fine(+bs: T.Blocks(), +s: Fl.Step, a: T.All, h: T.All.fine(bs, s, a)) -> T.All.fine(bs, s, T.All.back(a)):
  match a:
    case T.All{+ts, +ss, None{}}:
      h
    case T.All{+ts, +ss, Some{+c}}:
      (_, (_, (_, (_, k)))) = h
      back.of(bs, s, c, k)

def back() -> S.Back.fine():
  +bs => +s => +a => h => back.fine(bs, s, a, h)

def check.of(+bs: T.Blocks(), +s: Fl.Step, +l: Nat, +c: Ss.Call, +es: List<&2, T.Entry>, +ts: Ts(), +ss: List<&2, T.Said>, +ck: Maybe<&2, Ss.Call>, h: T.All.fine(bs, s, T.All{Con{T.Task{None{}, T.Hand.runs{l}, T.Point.call{c}, es}, ts}, ss, ck})) -> T.All.fine(bs, s, T.All{Con{T.Task{None{}, T.Hand.runs{l}, T.Point.call{c}, es}, ts}, ss, Some{c}}):
  ((((+n, +q), (+b, d)), h1), (h2, (h3, (h4, _)))) = h
  ((((n, q), (b, d)), h1), (h2, (h3, (h4, ((n, q), b)))))

def check() -> S.Check.fine():
  +bs => +s => +l => +c => +es => +ts => +ss => +ck => h => check.of(bs, s, l, c, es, ts, ss, ck, h)
