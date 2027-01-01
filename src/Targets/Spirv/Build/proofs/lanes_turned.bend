# A task that the lane l leaves waits for anybody: the tasks
# ==========================================================
#
# When the lane l gave its offer up in both banks, its task is in nobody's hand any more (Hand.left). Tasks is what this does to the tasks, without any memory: the numbers stay, what the tasks stand for stays, each other lane has what it
# had, and the lane l has nothing. ./lanes_turned_state.bend has the clauses of the state.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_all.bend as Al
import ./lanes_fewer.bend as Fw
import ./lanes_now.bend as N
import ./lanes_offer_real.bend as Of
import ./lanes_state.bend as S

def Ts() -> Data:
  List<&2, S.Task>

def Ns() -> Data:
  List<&2, Nat>

def No(b: Bool) -> Data:
  {b == False{} : Bool}

# The step
# --------

def Hand.if(b: Bool, k: Nat) -> S.Hand:
  match b:
    case True{}:
      S.Hand.left{}
    case False{}:
      S.Hand.leaves{k}

def Task(+l: Nat, u: S.Task) -> S.Task:
  match u:
    case S.Task{own, S.Hand.leaves{+k}, p, es}:
      S.Task{own, Hand.if(Nat.is_eq(l, k), k), p, es}
    case u0:
      u0

def Tasks(+l: Nat, ts: Ts()) -> Ts():
  match ts:
    case Nil{}:
      Nil{}
    case Con{u, rest}:
      Con{Task(l, u), Tasks(l, rest)}

def All(+l: Nat, a: S.All) -> S.All:
  match a:
    case S.All{ts, ss, ck}:
      S.All{Tasks(l, ts), ss, ck}

# The numbers stay
# ----------------

def owns(ts: Ts(), +l: Nat) -> {S.Tasks.owns(ts) == S.Tasks.owns(Tasks(l, ts)) : Ns()}:
  match ts:
    case Nil{}:
      {==}
    case Con{S.Task{None{}, S.Hand.runs{+k}, _, _}, +rest}:
      owns(rest, l)
    case Con{S.Task{Some{S.Own{+id, _, _}}, S.Hand.runs{+k}, _, _}, +rest}:
      Equal.cong(Ns(), Ns(), x => Con{id, x}, S.Tasks.owns(rest), S.Tasks.owns(Tasks(l, rest)), owns(rest, l))
    case Con{S.Task{None{}, S.Hand.parks{}, _, _}, +rest}:
      owns(rest, l)
    case Con{S.Task{Some{S.Own{+id, _, _}}, S.Hand.parks{}, _, _}, +rest}:
      Equal.cong(Ns(), Ns(), x => Con{id, x}, S.Tasks.owns(rest), S.Tasks.owns(Tasks(l, rest)), owns(rest, l))
    case Con{S.Task{None{}, S.Hand.leaves{+k}, _, _}, +rest}:
      owns(rest, l)
    case Con{S.Task{Some{S.Own{+id, _, _}}, S.Hand.leaves{+k}, _, _}, +rest}:
      Equal.cong(Ns(), Ns(), x => Con{id, x}, S.Tasks.owns(rest), S.Tasks.owns(Tasks(l, rest)), owns(rest, l))
    case Con{S.Task{None{}, S.Hand.left{}, _, _}, +rest}:
      owns(rest, l)
    case Con{S.Task{Some{S.Own{+id, _, _}}, S.Hand.left{}, _, _}, +rest}:
      Equal.cong(Ns(), Ns(), x => Con{id, x}, S.Tasks.owns(rest), S.Tasks.owns(Tasks(l, rest)), owns(rest, l))

def wants(ts: Ts(), +l: Nat) -> {S.Tasks.wants(ts) == S.Tasks.wants(Tasks(l, ts)) : Ns()}:
  match ts:
    case Nil{}:
      {==}
    case Con{S.Task{_, S.Hand.runs{+k}, +p, +es}, +rest}:
      Equal.cong(Ns(), Ns(), x => List.append(&2, Nat, S.Point.ids(p), List.append(&2, Nat, S.Entries.ids(es), x)), S.Tasks.wants(rest), S.Tasks.wants(Tasks(l, rest)), wants(rest, l))
    case Con{S.Task{_, S.Hand.parks{}, +p, +es}, +rest}:
      Equal.cong(Ns(), Ns(), x => List.append(&2, Nat, S.Point.ids(p), List.append(&2, Nat, S.Entries.ids(es), x)), S.Tasks.wants(rest), S.Tasks.wants(Tasks(l, rest)), wants(rest, l))
    case Con{S.Task{_, S.Hand.leaves{+k}, +p, +es}, +rest}:
      Equal.cong(Ns(), Ns(), x => List.append(&2, Nat, S.Point.ids(p), List.append(&2, Nat, S.Entries.ids(es), x)), S.Tasks.wants(rest), S.Tasks.wants(Tasks(l, rest)), wants(rest, l))
    case Con{S.Task{_, S.Hand.left{}, +p, +es}, +rest}:
      Equal.cong(Ns(), Ns(), x => List.append(&2, Nat, S.Point.ids(p), List.append(&2, Nat, S.Entries.ids(es), x)), S.Tasks.wants(rest), S.Tasks.wants(Tasks(l, rest)), wants(rest, l))

def open(ts: Ts(), +l: Nat) -> {N.Tasks.open(ts) == N.Tasks.open(Tasks(l, ts)) : Ns()}:
  match ts:
    case Nil{}:
      {==}
    case Con{S.Task{_, S.Hand.runs{+k}, _, +es}, +rest}:
      Equal.cong(Ns(), Ns(), x => List.append(&2, Nat, S.Entries.open(es), x), N.Tasks.open(rest), N.Tasks.open(Tasks(l, rest)), open(rest, l))
    case Con{S.Task{_, S.Hand.parks{}, _, +es}, +rest}:
      Equal.cong(Ns(), Ns(), x => List.append(&2, Nat, S.Entries.open(es), x), N.Tasks.open(rest), N.Tasks.open(Tasks(l, rest)), open(rest, l))
    case Con{S.Task{_, S.Hand.leaves{+k}, _, +es}, +rest}:
      Equal.cong(Ns(), Ns(), x => List.append(&2, Nat, S.Entries.open(es), x), N.Tasks.open(rest), N.Tasks.open(Tasks(l, rest)), open(rest, l))
    case Con{S.Task{_, S.Hand.left{}, _, +es}, +rest}:
      Equal.cong(Ns(), Ns(), x => List.append(&2, Nat, S.Entries.open(es), x), N.Tasks.open(rest), N.Tasks.open(Tasks(l, rest)), open(rest, l))

def lefts.if(b: Bool, p: S.Point, +own: Maybe<&2, S.Own>, +k: Nat, +es: List<&2, S.Entry>, +xs: Ts(), +ys: Ts(), +ih: {N.Tasks.lefts(xs) == N.Tasks.lefts(ys) : Ns()}) -> {N.Tasks.lefts(Con{S.Task{own, S.Hand.leaves{k}, p, es}, xs}) == N.Tasks.lefts(Con{S.Task{own, Hand.if(b, k), p, es}, ys}) : Ns()}:
  match b p:
    case True{} S.Point.waits{+id, _, _, _}:
      Equal.cong(Ns(), Ns(), x => Con{id, x}, N.Tasks.lefts(xs), N.Tasks.lefts(ys), ih)
    case False{} S.Point.waits{+id, _, _, _}:
      Equal.cong(Ns(), Ns(), x => Con{id, x}, N.Tasks.lefts(xs), N.Tasks.lefts(ys), ih)
    case True{} S.Point.call{_}:
      ih
    case False{} S.Point.call{_}:
      ih

def lefts.left(p: S.Point, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +xs: Ts(), +ys: Ts(), +ih: {N.Tasks.lefts(xs) == N.Tasks.lefts(ys) : Ns()}) -> {N.Tasks.lefts(Con{S.Task{own, S.Hand.left{}, p, es}, xs}) == N.Tasks.lefts(Con{S.Task{own, S.Hand.left{}, p, es}, ys}) : Ns()}:
  match p:
    case S.Point.waits{+id, _, _, _}:
      Equal.cong(Ns(), Ns(), x => Con{id, x}, N.Tasks.lefts(xs), N.Tasks.lefts(ys), ih)
    case S.Point.call{_}:
      ih

def lefts(ts: Ts(), +l: Nat) -> {N.Tasks.lefts(ts) == N.Tasks.lefts(Tasks(l, ts)) : Ns()}:
  match ts:
    case Nil{}:
      {==}
    case Con{S.Task{_, S.Hand.runs{_}, _, _}, +rest}:
      lefts(rest, l)
    case Con{S.Task{_, S.Hand.parks{}, _, _}, +rest}:
      lefts(rest, l)
    case Con{S.Task{+own, S.Hand.leaves{+k}, +p, +es}, +rest}:
      lefts.if(Nat.is_eq(l, k), p, own, k, es, rest, Tasks(l, rest), lefts(rest, l))
    case Con{S.Task{+own, S.Hand.left{}, +p, +es}, +rest}:
      lefts.left(p, own, es, rest, Tasks(l, rest), lefts(rest, l))

# A lane offers what it runs
# --------------------------

def offers.if(b: Bool, +own: Maybe<&2, S.Own>, +k: Nat, +p: S.Point, +es: List<&2, S.Entry>, +xs: Ts(), +ys: Ts(), +j: Nat, +ih: {S.Tasks.offers(xs, j) == S.Tasks.offers(ys, j) : Ns()}) -> {S.Tasks.offers(Con{S.Task{own, S.Hand.leaves{k}, p, es}, xs}, j) == S.Tasks.offers(Con{S.Task{own, Hand.if(b, k), p, es}, ys}, j) : Ns()}:
  match b:
    case True{}:
      ih
    case False{}:
      ih

def offers(ts: Ts(), +l: Nat, +j: Nat) -> {S.Tasks.offers(ts, j) == S.Tasks.offers(Tasks(l, ts), j) : Ns()}:
  match ts:
    case Nil{}:
      {==}
    case Con{S.Task{_, S.Hand.runs{+k}, _, +es}, +rest}:
      Equal.cong(Ns(), Ns(), x => List.append(&2, Nat, Bool.pick(Ns(), Nat.is_eq(k, j), S.Entries.open(es), Nil{}), x), S.Tasks.offers(rest, j), S.Tasks.offers(Tasks(l, rest), j), offers(rest, l, j))
    case Con{S.Task{_, S.Hand.parks{}, _, _}, +rest}:
      offers(rest, l, j)
    case Con{S.Task{+own, S.Hand.leaves{+k}, +p, +es}, +rest}:
      offers.if(Nat.is_eq(l, k), own, k, p, es, rest, Tasks(l, rest), j, offers(rest, l, j))
    case Con{S.Task{_, S.Hand.left{}, _, _}, +rest}:
      offers(rest, l, j)

# Who has a task
# --------------

def Busy(+ts: Ts(), +j: Nat) -> Bool:
  S.Nats.has(S.Tasks.lanes(ts), j)

# the lane j is not l, and l is the lane k: so j is not k
def not.mine(+l: Nat, +j: Nat, +k: Nat, +e: S.Yes(Nat.is_eq(l, k)), +ne: No(Nat.is_eq(j, l))) -> No(Nat.is_eq(j, k)):
  %K.eq.nat(l, k, e) : No(Nat.is_eq(j, _))
  ne

def busy.if(b: Bool, +l: Nat, +j: Nat, +k: Nat, +own: Maybe<&2, S.Own>, +p: S.Point, +es: List<&2, S.Entry>, +xs: Ts(), +ys: Ts(), +e: {Nat.is_eq(l, k) == b : Bool}, +ne: No(Nat.is_eq(j, l)), +ih: {Busy(xs, j) == Busy(ys, j) : Bool}) -> {Busy(Con{S.Task{own, S.Hand.leaves{k}, p, es}, xs}, j) == Busy(Con{S.Task{own, Hand.if(b, k), p, es}, ys}, j) : Bool}:
  match b:
    case True{}:
      %Equal.sym(Bool, Nat.is_eq(j, k), False{}, not.mine(l, j, k, e, ne)) : {Bool.or(_, Busy(xs, j)) == Busy(ys, j) : Bool}
      ih
    case False{}:
      Equal.cong(Bool, Bool, x => Bool.or(Nat.is_eq(j, k), x), Busy(xs, j), Busy(ys, j), ih)

# LEMMA
def busy(ts: Ts(), +l: Nat, +j: Nat, +ne: No(Nat.is_eq(j, l))) -> {Busy(ts, j) == Busy(Tasks(l, ts), j) : Bool}:
  match ts:
    case Nil{}:
      {==}
    case Con{S.Task{_, S.Hand.runs{+k}, _, _}, +rest}:
      Equal.cong(Bool, Bool, x => Bool.or(Nat.is_eq(j, k), x), Busy(rest, j), Busy(Tasks(l, rest), j), busy(rest, l, j, ne))
    case Con{S.Task{_, S.Hand.parks{}, _, _}, +rest}:
      busy(rest, l, j, ne)
    case Con{S.Task{+own, S.Hand.leaves{+k}, +p, +es}, +rest}:
      busy.if(Nat.is_eq(l, k), l, j, k, own, p, es, rest, Tasks(l, rest), {==}, ne, busy(rest, l, j, ne))
    case Con{S.Task{_, S.Hand.left{}, _, _}, +rest}:
      busy(rest, l, j, ne)

# the lane l runs no task: what it has in its hand it leaves
def Only(ts: Ts(), +l: Nat) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{S.Task{_, S.Hand.runs{k}, _, _}, rest}:
      Gc.And(No(Nat.is_eq(l, k)), Only(rest, l))
    case Con{_, rest}:
      Only(rest, l)

def none.if(b: Bool, +l: Nat, +k: Nat, +own: Maybe<&2, S.Own>, +p: S.Point, +es: List<&2, S.Entry>, +ys: Ts(), +e: {Nat.is_eq(l, k) == b : Bool}, +ih: No(Busy(ys, l))) -> No(Busy(Con{S.Task{own, Hand.if(b, k), p, es}, ys}, l)):
  match b:
    case True{}:
      ih
    case False{}:
      %Equal.sym(Bool, Nat.is_eq(l, k), False{}, e) : No(Bool.or(_, Busy(ys, l)))
      ih

# LEMMA: then it has none
def none(ts: Ts(), +l: Nat, h: Only(ts, l)) -> No(Busy(Tasks(l, ts), l)):
  match ts h:
    case Nil{} _:
      {==}
    case Con{S.Task{_, S.Hand.runs{+k}, _, _}, +rest} Tuple{a, r}:
      %Equal.sym(Bool, Nat.is_eq(l, k), False{}, a) : No(Bool.or(_, Busy(Tasks(l, rest), l)))
      none(rest, l, r)
    case Con{S.Task{_, S.Hand.parks{}, _, _}, +rest} r:
      none(rest, l, r)
    case Con{S.Task{+own, S.Hand.leaves{+k}, +p, +es}, +rest} r:
      none.if(Nat.is_eq(l, k), l, k, own, p, es, Tasks(l, rest), {==}, none(rest, l, r))
    case Con{S.Task{_, S.Hand.left{}, _, _}, +rest} r:
      none(rest, l, r)

# a lane that leaves a task runs no other one
def Leaves(+own: Maybe<&2, S.Own>, +l: Nat, +p: S.Point, +es: List<&2, S.Entry>) -> S.Task:
  S.Task{own, S.Hand.leaves{l}, p, es}

def or.right(a: Bool, +b: Bool, h: S.Yes(b)) -> S.Yes(Bool.or(a, b)):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def has(ts: Ts(), +l: Nat, +own: Maybe<&2, S.Own>, +p: S.Point, +es: List<&2, S.Entry>, h: N.Task.in(ts, Leaves(own, l, p, es))) -> S.Yes(Busy(ts, l)):
  match ts h:
    case Nil{} no:
      Empty.absurd(S.Yes(Busy(Nil{}, l)), no)
    case Con{+u, +rest} Inl{e}:
      %Equal.sym(S.Task, u, Leaves(own, l, p, es), e) : S.Yes(Busy(Con{_, rest}, l))
      %Equal.sym(Bool, Nat.is_eq(l, l), True{}, K.eq.refl(l)) : S.Yes(Bool.or(_, Busy(rest, l)))
      {==}
    case Con{S.Task{_, S.Hand.runs{+k}, _, _}, +rest} Inr{x}:
      or.right(Nat.is_eq(l, k), Busy(rest, l), has(rest, l, own, p, es, x))
    case Con{S.Task{_, S.Hand.leaves{+k}, _, _}, +rest} Inr{x}:
      or.right(Nat.is_eq(l, k), Busy(rest, l), has(rest, l, own, p, es, x))
    case Con{S.Task{_, S.Hand.parks{}, _, _}, +rest} Inr{x}:
      has(rest, l, own, p, es, x)
    case Con{S.Task{_, S.Hand.left{}, _, _}, +rest} Inr{x}:
      has(rest, l, own, p, es, x)

def and.left(a: Bool, +b: Bool, h: S.Yes(a && b)) -> S.Yes(a):
  match a h:
    case True{} _:
      {==}
    case False{} h:
      h

def and.right(a: Bool, +b: Bool, h: S.Yes(a && b)) -> S.Yes(b):
  match a h:
    case True{} h:
      h
    case False{} h:
      K.ff(S.Yes(b), h)

def other.if(b: Bool, +k: Nat, +l: Nat, +xs: Ns(), +e: {Nat.is_eq(l, k) == b : Bool}, +h: S.Yes(S.Nats.has(xs, l)), +o: S.Yes(Bool.not(S.Nats.has(xs, k)))) -> No(b):
  match b:
    case True{}:
      K.ff(No(True{}), (%h : S.Yes(Bool.not(_)); (%Equal.sym(Nat, l, k, K.eq.nat(l, k, e)) : S.Yes(Bool.not(S.Nats.has(xs, _))); o)))
    case False{}:
      {==}

# nobody has l twice, and it is in xs: so the one before is another one
def other(+k: Nat, +l: Nat, +xs: Ns(), +h: S.Yes(S.Nats.has(xs, l)), +o: S.Yes(Bool.not(S.Nats.has(xs, k)))) -> No(Nat.is_eq(l, k)):
  other.if(Nat.is_eq(l, k), k, l, xs, {==}, h, o)

def not.or(a: Bool, +b: Bool, h: S.Yes(Bool.not(Bool.or(a, b)))) -> No(a):
  match a h:
    case True{} h:
      K.ff(No(True{}), h)
    case False{} _:
      {==}

def not.rest(a: Bool, +b: Bool, h: S.Yes(Bool.not(Bool.or(a, b)))) -> S.Yes(Bool.not(b)):
  match a h:
    case True{} h:
      K.ff(S.Yes(Bool.not(b)), h)
    case False{} h:
      h

def only.none(ts: Ts(), +l: Nat, +h: S.Yes(Bool.not(Busy(ts, l)))) -> Only(ts, l):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{S.Task{_, S.Hand.runs{+k}, _, _}, +rest} +h:
      (not.or(Nat.is_eq(l, k), Busy(rest, l), h), only.none(rest, l, not.rest(Nat.is_eq(l, k), Busy(rest, l), h)))
    case Con{S.Task{_, S.Hand.leaves{+k}, _, _}, +rest} +h:
      only.none(rest, l, not.rest(Nat.is_eq(l, k), Busy(rest, l), h))
    case Con{S.Task{_, S.Hand.parks{}, _, _}, +rest} +h:
      only.none(rest, l, h)
    case Con{S.Task{_, S.Hand.left{}, _, _}, +rest} +h:
      only.none(rest, l, h)

def only.here(+u: S.Task, +rest: Ts(), +l: Nat, +own: Maybe<&2, S.Own>, +p: S.Point, +es: List<&2, S.Entry>, +e: {u == Leaves(own, l, p, es) : S.Task}, +o: S.Yes(S.Nats.once(S.Tasks.lanes(Con{u, rest})))) -> Only(Con{u, rest}, l):
  %Equal.sym(S.Task, u, Leaves(own, l, p, es), e) : Only(Con{_, rest}, l)
  only.none(rest, l, and.left(Bool.not(Busy(rest, l)), S.Nats.once(S.Tasks.lanes(rest)), (%e : S.Yes(S.Nats.once(S.Tasks.lanes(Con{_, rest}))); o)))

# LEMMA
def only(ts: Ts(), +l: Nat, +own: Maybe<&2, S.Own>, +p: S.Point, +es: List<&2, S.Entry>, +o: S.Yes(S.Nats.once(S.Tasks.lanes(ts))), h: N.Task.in(ts, Leaves(own, l, p, es))) -> Only(ts, l):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{+u, +rest} Inl{+e}:
      only.here(u, rest, l, own, p, es, e, o)
    case Con{S.Task{_, S.Hand.runs{+k}, _, _}, +rest} Inr{+x}:
      (other(k, l, S.Tasks.lanes(rest), has(rest, l, own, p, es, x), and.left(Bool.not(Busy(rest, k)), S.Nats.once(S.Tasks.lanes(rest)), o)), only(rest, l, own, p, es, and.right(Bool.not(Busy(rest, k)), S.Nats.once(S.Tasks.lanes(rest)), o), x))
    case Con{S.Task{_, S.Hand.leaves{+k}, _, _}, +rest} Inr{+x}:
      only(rest, l, own, p, es, and.right(Bool.not(Busy(rest, k)), S.Nats.once(S.Tasks.lanes(rest)), o), x)
    case Con{S.Task{_, S.Hand.parks{}, _, _}, +rest} Inr{+x}:
      only(rest, l, own, p, es, o, x)
    case Con{S.Task{_, S.Hand.left{}, _, _}, +rest} Inr{+x}:
      only(rest, l, own, p, es, o, x)

# What the tasks stand for
# ------------------------

def lead(ts: Ts(), +l: Nat, h: S.Tasks.lead(ts)) -> S.Tasks.lead(Tasks(l, ts)):
  match ts h:
    case Nil{} h0:
      h0
    case Con{S.Task{None{}, S.Hand.runs{+k}, _, _}, _} h0:
      h0
    case Con{S.Task{None{}, S.Hand.parks{}, _, _}, _} h0:
      h0
    case Con{S.Task{None{}, S.Hand.leaves{+k}, +p, +es}, +rest} h0:
      Empty.absurd(S.Tasks.lead(Tasks(l, Con{S.Task{None{}, S.Hand.leaves{k}, p, es}, rest})), h0)
    case Con{S.Task{None{}, S.Hand.left{}, _, _}, _} h0:
      h0
    case Con{S.Task{Some{+o}, +h, +p, +es}, +rest} h0:
      Empty.absurd(S.Tasks.lead(Tasks(l, Con{S.Task{Some{o}, h, p, es}, rest})), h0)

def help.if(b: Bool, +k: Nat, +o: S.Own, +p: S.Point, +es: List<&2, S.Entry>, +ys: Ts(), h: S.Tasks.help(ys)) -> S.Tasks.help(Con{S.Task{Some{o}, Hand.if(b, k), p, es}, ys}):
  match b:
    case True{}:
      h
    case False{}:
      h

def help(ts: Ts(), +l: Nat, h: S.Tasks.help(ts)) -> S.Tasks.help(Tasks(l, ts)):
  match ts h:
    case Nil{} h0:
      h0
    case Con{S.Task{None{}, +h, +p, +es}, +rest} h0:
      Empty.absurd(S.Tasks.help(Tasks(l, Con{S.Task{None{}, h, p, es}, rest})), h0)
    case Con{S.Task{Some{_}, S.Hand.runs{_}, _, _}, +rest} h0:
      help(rest, l, h0)
    case Con{S.Task{Some{_}, S.Hand.parks{}, _, _}, _} h0:
      h0
    case Con{S.Task{Some{+o}, S.Hand.leaves{+k}, +p, +es}, +rest} h0:
      help.if(Nat.is_eq(l, k), k, o, p, es, Tasks(l, rest), help(rest, l, h0))
    case Con{S.Task{Some{_}, S.Hand.left{}, _, _}, +rest} h0:
      help(rest, l, h0)

def no.if(b: Bool, +j: Nat, +k: Nat, +own: Maybe<&2, S.Own>, +p: S.Point, +es: List<&2, S.Entry>, +ys: Ts(), +a: No(Nat.is_eq(j, k)), +ih: No(Busy(ys, j))) -> No(Busy(Con{S.Task{own, Hand.if(b, k), p, es}, ys}, j)):
  match b:
    case True{}:
      ih
    case False{}:
      %Equal.sym(Bool, Nat.is_eq(j, k), False{}, a) : No(Bool.or(_, Busy(ys, j)))
      ih

def no.first(a: Bool, +b: Bool, h: No(Bool.or(a, b))) -> No(a):
  match a h:
    case True{} h:
      h
    case False{} _:
      {==}

def no.second(a: Bool, +b: Bool, h: No(Bool.or(a, b))) -> No(b):
  match a h:
    case True{} h:
      K.ft(No(b), h)
    case False{} h:
      h

# nobody gets a task
def no(ts: Ts(), +l: Nat, +j: Nat, +h: No(Busy(ts, j))) -> No(Busy(Tasks(l, ts), j)):
  match ts h:
    case Nil{} h:
      h
    case Con{S.Task{_, S.Hand.runs{+k}, _, _}, +rest} +h:
      %Equal.sym(Bool, Nat.is_eq(j, k), False{}, no.first(Nat.is_eq(j, k), Busy(rest, j), h)) : No(Bool.or(_, Busy(Tasks(l, rest), j)))
      no(rest, l, j, no.second(Nat.is_eq(j, k), Busy(rest, j), h))
    case Con{S.Task{_, S.Hand.parks{}, _, _}, +rest} +h:
      no(rest, l, j, h)
    case Con{S.Task{+own, S.Hand.leaves{+k}, +p, +es}, +rest} +h:
      no.if(Nat.is_eq(l, k), j, k, own, p, es, Tasks(l, rest), no.first(Nat.is_eq(j, k), Busy(rest, j), h), no(rest, l, j, no.second(Nat.is_eq(j, k), Busy(rest, j), h)))
    case Con{S.Task{_, S.Hand.left{}, _, _}, +rest} +h:
      no(rest, l, j, h)

def no.not(b: Bool, h: S.Yes(Bool.not(b))) -> No(b):
  match b h:
    case True{} h:
      K.ff(No(True{}), h)
    case False{} _:
      {==}

def not.no(+b: Bool, h: No(b)) -> S.Yes(Bool.not(b)):
  %Equal.sym(Bool, b, False{}, h) : S.Yes(Bool.not(_))
  {==}

def both(a: Bool, +b: Bool, h: S.Yes(a), g: S.Yes(b)) -> S.Yes(a && b):
  match a h:
    case True{} _:
      g
    case False{} h:
      h

def once.if(b: Bool, +k: Nat, +own: Maybe<&2, S.Own>, +p: S.Point, +es: List<&2, S.Entry>, +ys: Ts(), +a: No(Busy(ys, k)), +ih: S.Yes(S.Nats.once(S.Tasks.lanes(ys)))) -> S.Yes(S.Nats.once(S.Tasks.lanes(Con{S.Task{own, Hand.if(b, k), p, es}, ys}))):
  match b:
    case True{}:
      ih
    case False{}:
      both(Bool.not(Busy(ys, k)), S.Nats.once(S.Tasks.lanes(ys)), not.no(Busy(ys, k), a), ih)

def lanes(ts: Ts(), +l: Nat, +h: S.Yes(S.Nats.once(S.Tasks.lanes(ts)))) -> S.Yes(S.Nats.once(S.Tasks.lanes(Tasks(l, ts)))):
  match ts h:
    case Nil{} h:
      h
    case Con{S.Task{_, S.Hand.runs{+k}, _, _}, +rest} +h:
      +ys = Tasks(l, rest)
      both(Bool.not(Busy(ys, k)), S.Nats.once(S.Tasks.lanes(ys)), not.no(Busy(ys, k), no(rest, l, k, no.not(Busy(rest, k), and.left(Bool.not(Busy(rest, k)), S.Nats.once(S.Tasks.lanes(rest)), h)))), lanes(rest, l, and.right(Bool.not(Busy(rest, k)), S.Nats.once(S.Tasks.lanes(rest)), h)))
    case Con{S.Task{_, S.Hand.parks{}, _, _}, +rest} +h:
      lanes(rest, l, h)
    case Con{S.Task{+own, S.Hand.leaves{+k}, +p, +es}, +rest} +h:
      once.if(Nat.is_eq(l, k), k, own, p, es, Tasks(l, rest), no(rest, l, k, no.not(Busy(rest, k), and.left(Bool.not(Busy(rest, k)), S.Nats.once(S.Tasks.lanes(rest)), h))), lanes(rest, l, and.right(Bool.not(Busy(rest, k)), S.Nats.once(S.Tasks.lanes(rest)), h)))
    case Con{S.Task{_, S.Hand.left{}, _, _}, +rest} +h:
      lanes(rest, l, h)

def rest.is(ts: Ts(), +l: Nat) -> {S.Tasks.rest(Tasks(l, ts)) == Tasks(l, S.Tasks.rest(ts)) : Ts()}:
  match ts:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

# LEMMA
def once(+ts: Ts(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +l: Nat, h: S.All.once(S.All{ts, ss, ck})) -> S.All.once(S.All{Tasks(l, ts), ss, ck}):
  match h:
    case (a, (b, (c, (d, e)))):
      (lead(ts, l, a), ((%Equal.sym(Ts(), S.Tasks.rest(Tasks(l, ts)), Tasks(l, S.Tasks.rest(ts)), rest.is(ts, l)) : S.Tasks.help(_); help(S.Tasks.rest(ts), l, b)),
        (lanes(ts, l, c), ((%owns(ts, l) : S.Yes(S.Nats.once(List.append(&2, Nat, _, S.Said.ids(ss)))); d), (%wants(ts, l) : S.Yes(S.Nats.once(_)); e)))))

def named(ts: Ts(), +l: Nat, +r: Al.Names()) -> {S.Tasks.named(ts, r) == S.Tasks.named(Tasks(l, ts), r) : Al.Names()}:
  match ts:
    case Nil{}:
      {==}
    case Con{S.Task{+own, S.Hand.runs{+k}, +p, +es}, +rest}:
      Equal.cong(Al.Names(), Al.Names(), z => S.Own.named(own, S.Point.named(p, S.Entries.named(es, z))), S.Tasks.named(rest, r), S.Tasks.named(Tasks(l, rest), r), named(rest, l, r))
    case Con{S.Task{+own, S.Hand.parks{}, +p, +es}, +rest}:
      Equal.cong(Al.Names(), Al.Names(), z => S.Own.named(own, S.Point.named(p, S.Entries.named(es, z))), S.Tasks.named(rest, r), S.Tasks.named(Tasks(l, rest), r), named(rest, l, r))
    case Con{S.Task{+own, S.Hand.leaves{+k}, +p, +es}, +rest}:
      Equal.cong(Al.Names(), Al.Names(), z => S.Own.named(own, S.Point.named(p, S.Entries.named(es, z))), S.Tasks.named(rest, r), S.Tasks.named(Tasks(l, rest), r), named(rest, l, r))
    case Con{S.Task{+own, S.Hand.left{}, +p, +es}, +rest}:
      Equal.cong(Al.Names(), Al.Names(), z => S.Own.named(own, S.Point.named(p, S.Entries.named(es, z))), S.Tasks.named(rest, r), S.Tasks.named(Tasks(l, rest), r), named(rest, l, r))

def suits.if(b: Bool, p: S.Point, +k: Nat, +bs: S.Blocks(), h: S.Point.suits(bs, p, S.Hand.leaves{k})) -> S.Point.suits(bs, p, Hand.if(b, k)):
  match b p h:
    case False{} _ h:
      h
    case True{} S.Point.waits{_, _, _, _} h:
      h
    case True{} S.Point.call{+c} h:
      h

def fine(ts: Ts(), +l: Nat, +bs: S.Blocks(), +s: Fl.Step, h: S.Tasks.fine(ts, bs, s)) -> S.Tasks.fine(Tasks(l, ts), bs, s):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{S.Task{+own, S.Hand.runs{+k}, +p, +es}, +rest} Tuple{a, r}:
      (a, fine(rest, l, bs, s, r))
    case Con{S.Task{+own, S.Hand.parks{}, +p, +es}, +rest} Tuple{a, r}:
      (a, fine(rest, l, bs, s, r))
    case Con{S.Task{+own, S.Hand.leaves{+k}, +p, +es}, +rest} Tuple{Tuple{a, Tuple{b, c}}, r}:
      ((a, (suits.if(Nat.is_eq(l, k), p, k, bs, b), c)), fine(rest, l, bs, s, r))
    case Con{S.Task{+own, S.Hand.left{}, +p, +es}, +rest} Tuple{a, r}:
      (a, fine(rest, l, bs, s, r))

def real(ts: Ts(), +l: Nat, +bs: S.Blocks(), +s: Fl.Step, h: N.Owns.real(ts, bs, s)) -> N.Owns.real(Tasks(l, ts), bs, s):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{S.Task{+own, S.Hand.runs{+k}, +p, +es}, +rest} Tuple{a, r}:
      (a, real(rest, l, bs, s, r))
    case Con{S.Task{+own, S.Hand.parks{}, +p, +es}, +rest} Tuple{a, r}:
      (a, real(rest, l, bs, s, r))
    case Con{S.Task{+own, S.Hand.leaves{+k}, +p, +es}, +rest} Tuple{a, r}:
      (a, real(rest, l, bs, s, r))
    case Con{S.Task{+own, S.Hand.left{}, +p, +es}, +rest} Tuple{a, r}:
      (a, real(rest, l, bs, s, r))

# LEMMA
def means(t: N.Turn, a: S.All, +l: Nat, h: N.Means(t, a)) -> N.Means(t, All(l, a)):
  match t a h:
    case N.Turn{+p, _, +s, _, _, _} S.All{+ts, +ss, +ck} Tuple{Tuple{x, Tuple{y, Tuple{z, Tuple{w, c}}}}, Tuple{r, k}}:
      ((fine(ts, l, N.Prog.blocks(p), s, x), (y, (once(ts, ss, ck, l, z), ((%named(ts, l, S.Saids.named(ss)) : S.Named.agree(_); w), c)))), (real(ts, l, N.Prog.blocks(p), s, r), k))
