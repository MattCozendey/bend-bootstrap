# A lane gives offers away: the tasks
# ===================================
#
# The offers of a lane that others take in this dispatch are open until the lane has its turn, and given after it. Here is what this does to the tasks, without any memory: the numbers stay, what the tasks stand for stays, and an
# offer that is given is open nowhere any more. ./lanes_counted.bend has the clauses of the state.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_state.bend as S
import ./lanes_all.bend as Al
import ./lanes_all_lists.bend as L
import ./lanes_offer_real.bend as Of
import ./lanes_now.bend as N
import ./lanes_taken.bend as T

# The step
# --------

# the first g open ones of es are given
def Give(g: Nat, es: T.Entries()) -> T.Entries():
  match g es:
    case 0n es0:
      es0
    case 1n+_ Nil{}:
      Nil{}
    case 1n+k Con{S.Entry{id, o, S.Phase.open{}, fs}, rest}:
      Con{S.Entry{id, o, S.Phase.given{}, fs}, Give(k, rest)}
    case 1n+k Con{e, rest}:
      Con{e, Give(1n+k, rest)}

def Give.if(b: Bool, g: Nat, +es: T.Entries()) -> T.Entries():
  Bool.pick(T.Entries(), b, Give(g, es), es)

# the lane l gives g offers
def Task.give(+l: Nat, g: Nat, u: S.Task) -> S.Task:
  match u:
    case S.Task{own, S.Hand.runs{+k}, p, +es}:
      S.Task{own, S.Hand.runs{k}, p, Give.if(Nat.is_eq(k, l), g, es)}
    case u0:
      u0

def Tasks.give(+l: Nat, +g: Nat, ts: T.Tasks()) -> T.Tasks():
  match ts:
    case Nil{}:
      Nil{}
    case Con{u, rest}:
      Con{Task.give(l, g, u), Tasks.give(l, g, rest)}

def All.give(+l: Nat, +g: Nat, a: S.All) -> S.All:
  match a:
    case S.All{ts, ss, ck}:
      S.All{Tasks.give(l, g, ts), ss, ck}

# The numbers and the names stay
# ------------------------------

def give.ids(g: Nat, es: T.Entries()) -> {S.Entries.ids(Give(g, es)) == S.Entries.ids(es) : T.Nats()}:
  match g es:
    case 0n _:
      {==}
    case 1n+_ Nil{}:
      {==}
    case 1n+(+k) Con{S.Entry{+id, +o, S.Phase.open{}, +fs}, +rest}:
      Equal.cong(T.Nats(), T.Nats(), z => Con{id, z}, S.Entries.ids(Give(k, rest)), S.Entries.ids(rest), give.ids(k, rest))
    case 1n+(+k) Con{S.Entry{+id, +o, S.Phase.given{}, +fs}, +rest}:
      Equal.cong(T.Nats(), T.Nats(), z => Con{id, z}, S.Entries.ids(Give(1n+k, rest)), S.Entries.ids(rest), give.ids(1n+k, rest))
    case 1n+(+k) Con{S.Entry{+id, +o, S.Phase.self{_}, +fs}, +rest}:
      Equal.cong(T.Nats(), T.Nats(), z => Con{id, z}, S.Entries.ids(Give(1n+k, rest)), S.Entries.ids(rest), give.ids(1n+k, rest))
    case 1n+(+k) Con{S.Entry.closed{_, _}, +rest}:
      give.ids(1n+k, rest)

def give.named(g: Nat, es: T.Entries(), +r: Al.Names()) -> {S.Entries.named(Give(g, es), r) == S.Entries.named(es, r) : Al.Names()}:
  match g es:
    case 0n _:
      {==}
    case 1n+_ Nil{}:
      {==}
    case 1n+(+k) Con{S.Entry{+id, +o, S.Phase.open{}, +fs}, +rest}:
      Equal.cong(Al.Names(), Al.Names(), z => Con{S.Named{id, o}, z}, S.Entries.named(Give(k, rest), r), S.Entries.named(rest, r), give.named(k, rest, r))
    case 1n+(+k) Con{S.Entry{+id, +o, S.Phase.given{}, +fs}, +rest}:
      Equal.cong(Al.Names(), Al.Names(), z => Con{S.Named{id, o}, z}, S.Entries.named(Give(1n+k, rest), r), S.Entries.named(rest, r), give.named(1n+k, rest, r))
    case 1n+(+k) Con{S.Entry{+id, +o, S.Phase.self{_}, +fs}, +rest}:
      Equal.cong(Al.Names(), Al.Names(), z => Con{S.Named{id, o}, z}, S.Entries.named(Give(1n+k, rest), r), S.Entries.named(rest, r), give.named(1n+k, rest, r))
    case 1n+(+k) Con{S.Entry.closed{_, _}, +rest}:
      give.named(1n+k, rest, r)

# how many entries there are
def give.len(g: Nat, es: T.Entries()) -> {List.length(&2, S.Entry, Give(g, es)) == List.length(&2, S.Entry, es) : Nat}:
  match g es:
    case 0n _:
      {==}
    case 1n+_ Nil{}:
      {==}
    case 1n+(+k) Con{S.Entry{+id, +o, S.Phase.open{}, +fs}, +rest}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, S.Entry, Give(k, rest)), List.length(&2, S.Entry, rest), give.len(k, rest))
    case 1n+(+k) Con{S.Entry{+id, +o, S.Phase.given{}, +fs}, +rest}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, S.Entry, Give(1n+k, rest)), List.length(&2, S.Entry, rest), give.len(1n+k, rest))
    case 1n+(+k) Con{S.Entry{+id, +o, S.Phase.self{_}, +fs}, +rest}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, S.Entry, Give(1n+k, rest)), List.length(&2, S.Entry, rest), give.len(1n+k, rest))
    case 1n+(+k) Con{S.Entry.closed{_, _}, +rest}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, S.Entry, Give(1n+k, rest)), List.length(&2, S.Entry, rest), give.len(1n+k, rest))

def if.ids(b: Bool, +g: Nat, +es: T.Entries()) -> {S.Entries.ids(Give.if(b, g, es)) == S.Entries.ids(es) : T.Nats()}:
  match b:
    case True{}:
      give.ids(g, es)
    case False{}:
      {==}

def if.named(b: Bool, +g: Nat, +es: T.Entries(), +r: Al.Names()) -> {S.Entries.named(Give.if(b, g, es), r) == S.Entries.named(es, r) : Al.Names()}:
  match b:
    case True{}:
      give.named(g, es, r)
    case False{}:
      {==}

# as two lists behind each other
def on.same(+a: T.Nats(), +b: T.Nats(), +x: T.Nats(), +y: T.Nats(), +e: {a == b : T.Nats()}, +f: {x == y : T.Nats()}) -> {L.On(a, x) == L.On(b, y) : T.Nats()}:
  Equal.trans(T.Nats(), L.On(a, x), L.On(b, x), L.On(b, y), Equal.cong(T.Nats(), T.Nats(), z => L.On(z, x), a, b, e), Equal.cong(T.Nats(), T.Nats(), z => L.On(b, z), x, y, f))

def wants.more(+p: S.Point, +es: T.Entries(), +rest: T.Tasks(), +l: Nat, +g: Nat, +e: {S.Tasks.wants(Tasks.give(l, g, rest)) == S.Tasks.wants(rest) : T.Nats()}) -> {L.On(S.Point.ids(p), L.On(S.Entries.ids(es), S.Tasks.wants(Tasks.give(l, g, rest)))) == L.On(S.Point.ids(p), L.On(S.Entries.ids(es), S.Tasks.wants(rest))) : T.Nats()}:
  Equal.cong(T.Nats(), T.Nats(), z => L.On(S.Point.ids(p), L.On(S.Entries.ids(es), z)), S.Tasks.wants(Tasks.give(l, g, rest)), S.Tasks.wants(rest), e)

def wants(ts: T.Tasks(), +l: Nat, +g: Nat) -> {S.Tasks.wants(Tasks.give(l, g, ts)) == S.Tasks.wants(ts) : T.Nats()}:
  match ts:
    case Nil{}:
      {==}
    case Con{S.Task{_, S.Hand.runs{+k}, +p, +es}, +rest}:
      on.same(S.Point.ids(p), S.Point.ids(p), L.On(S.Entries.ids(Give.if(Nat.is_eq(k, l), g, es)), S.Tasks.wants(Tasks.give(l, g, rest))), L.On(S.Entries.ids(es), S.Tasks.wants(rest)), {==},
        on.same(S.Entries.ids(Give.if(Nat.is_eq(k, l), g, es)), S.Entries.ids(es), S.Tasks.wants(Tasks.give(l, g, rest)), S.Tasks.wants(rest), if.ids(Nat.is_eq(k, l), g, es), wants(rest, l, g)))
    case Con{S.Task{_, S.Hand.parks{}, +p, +es}, +rest}:
      wants.more(p, es, rest, l, g, wants(rest, l, g))
    case Con{S.Task{_, S.Hand.leaves{_}, +p, +es}, +rest}:
      wants.more(p, es, rest, l, g, wants(rest, l, g))
    case Con{S.Task{_, S.Hand.left{}, +p, +es}, +rest}:
      wants.more(p, es, rest, l, g, wants(rest, l, g))

def lanes(ts: T.Tasks(), +l: Nat, +g: Nat) -> {S.Tasks.lanes(Tasks.give(l, g, ts)) == S.Tasks.lanes(ts) : T.Nats()}:
  match ts:
    case Nil{}:
      {==}
    case Con{S.Task{_, S.Hand.runs{+k}, _, _}, +rest}:
      Equal.cong(T.Nats(), T.Nats(), z => Con{k, z}, S.Tasks.lanes(Tasks.give(l, g, rest)), S.Tasks.lanes(rest), lanes(rest, l, g))
    case Con{S.Task{_, S.Hand.parks{}, _, _}, +rest}:
      lanes(rest, l, g)
    case Con{S.Task{_, S.Hand.leaves{+k}, _, _}, +rest}:
      Equal.cong(T.Nats(), T.Nats(), z => Con{k, z}, S.Tasks.lanes(Tasks.give(l, g, rest)), S.Tasks.lanes(rest), lanes(rest, l, g))
    case Con{S.Task{_, S.Hand.left{}, _, _}, +rest}:
      lanes(rest, l, g)

def owns.con(own: Maybe<&2, S.Own>, +h: S.Hand, +p: S.Point, +es: T.Entries(), +j: S.Hand, +q: S.Point, +fs: T.Entries(), +a: T.Tasks(), +b: T.Tasks(), e: {S.Tasks.owns(a) == S.Tasks.owns(b) : T.Nats()}) -> {S.Tasks.owns(Con{S.Task{own, h, p, es}, a}) == S.Tasks.owns(Con{S.Task{own, j, q, fs}, b}) : T.Nats()}:
  match own:
    case None{}:
      e
    case Some{S.Own{+id, _, _}}:
      Equal.cong(T.Nats(), T.Nats(), z => Con{id, z}, S.Tasks.owns(a), S.Tasks.owns(b), e)

def owns(ts: T.Tasks(), +l: Nat, +g: Nat) -> {S.Tasks.owns(Tasks.give(l, g, ts)) == S.Tasks.owns(ts) : T.Nats()}:
  match ts:
    case Nil{}:
      {==}
    case Con{S.Task{+own, S.Hand.runs{+k}, +p, +es}, +rest}:
      owns.con(own, S.Hand.runs{k}, p, Give.if(Nat.is_eq(k, l), g, es), S.Hand.runs{k}, p, es, Tasks.give(l, g, rest), rest, owns(rest, l, g))
    case Con{S.Task{+own, S.Hand.parks{}, +p, +es}, +rest}:
      owns.con(own, S.Hand.parks{}, p, es, S.Hand.parks{}, p, es, Tasks.give(l, g, rest), rest, owns(rest, l, g))
    case Con{S.Task{+own, S.Hand.leaves{+k}, +p, +es}, +rest}:
      owns.con(own, S.Hand.leaves{k}, p, es, S.Hand.leaves{k}, p, es, Tasks.give(l, g, rest), rest, owns(rest, l, g))
    case Con{S.Task{+own, S.Hand.left{}, +p, +es}, +rest}:
      owns.con(own, S.Hand.left{}, p, es, S.Hand.left{}, p, es, Tasks.give(l, g, rest), rest, owns(rest, l, g))

def lefts(ts: T.Tasks(), +l: Nat, +g: Nat) -> {N.Tasks.lefts(Tasks.give(l, g, ts)) == N.Tasks.lefts(ts) : T.Nats()}:
  match ts:
    case Nil{}:
      {==}
    case Con{S.Task{_, S.Hand.runs{+k}, _, _}, +rest}:
      lefts(rest, l, g)
    case Con{S.Task{_, S.Hand.parks{}, _, _}, +rest}:
      lefts(rest, l, g)
    case Con{S.Task{_, S.Hand.leaves{+k}, S.Point.call{_}, _}, +rest}:
      lefts(rest, l, g)
    case Con{S.Task{_, S.Hand.leaves{+k}, S.Point.waits{+id, _, _, _}, _}, +rest}:
      Equal.cong(T.Nats(), T.Nats(), z => Con{id, z}, N.Tasks.lefts(Tasks.give(l, g, rest)), N.Tasks.lefts(rest), lefts(rest, l, g))
    case Con{S.Task{_, S.Hand.left{}, S.Point.call{_}, _}, +rest}:
      lefts(rest, l, g)
    case Con{S.Task{_, S.Hand.left{}, S.Point.waits{+id, _, _, _}, _}, +rest}:
      Equal.cong(T.Nats(), T.Nats(), z => Con{id, z}, N.Tasks.lefts(Tasks.give(l, g, rest)), N.Tasks.lefts(rest), lefts(rest, l, g))

def named.runs(+own: Maybe<&2, S.Own>, +p: S.Point, +k: Nat, +es: T.Entries(), +rest: T.Tasks(), +l: Nat, +g: Nat, +r: Al.Names(), +e: {S.Tasks.named(Tasks.give(l, g, rest), r) == S.Tasks.named(rest, r) : Al.Names()}) ->
    {S.Tasks.named(Tasks.give(l, g, Con{S.Task{own, S.Hand.runs{k}, p, es}, rest}), r) == S.Tasks.named(Con{S.Task{own, S.Hand.runs{k}, p, es}, rest}, r) : Al.Names()}:
  +a = {S.Tasks.named(Tasks.give(l, g, rest), r) : Al.Names()}
  +b = {S.Tasks.named(rest, r) : Al.Names()}
  +fs = {Give.if(Nat.is_eq(k, l), g, es) : T.Entries()}
  Equal.trans(Al.Names(), S.Own.named(own, S.Point.named(p, S.Entries.named(fs, a))), S.Own.named(own, S.Point.named(p, S.Entries.named(es, a))), S.Own.named(own, S.Point.named(p, S.Entries.named(es, b))),
    Equal.cong(Al.Names(), Al.Names(), z => S.Own.named(own, S.Point.named(p, z)), S.Entries.named(fs, a), S.Entries.named(es, a), if.named(Nat.is_eq(k, l), g, es, a)),
    Equal.cong(Al.Names(), Al.Names(), z => S.Own.named(own, S.Point.named(p, S.Entries.named(es, z))), a, b, e))

def named(ts: T.Tasks(), +l: Nat, +g: Nat, +r: Al.Names()) -> {S.Tasks.named(Tasks.give(l, g, ts), r) == S.Tasks.named(ts, r) : Al.Names()}:
  match ts:
    case Nil{}:
      {==}
    case Con{S.Task{+own, S.Hand.runs{+k}, +p, +es}, +rest}:
      named.runs(own, p, k, es, rest, l, g, r, named(rest, l, g, r))
    case Con{S.Task{+own, S.Hand.parks{}, +p, +es}, +rest}:
      Equal.cong(Al.Names(), Al.Names(), z => S.Own.named(own, S.Point.named(p, S.Entries.named(es, z))), S.Tasks.named(Tasks.give(l, g, rest), r), S.Tasks.named(rest, r), named(rest, l, g, r))
    case Con{S.Task{+own, S.Hand.leaves{_}, +p, +es}, +rest}:
      Equal.cong(Al.Names(), Al.Names(), z => S.Own.named(own, S.Point.named(p, S.Entries.named(es, z))), S.Tasks.named(Tasks.give(l, g, rest), r), S.Tasks.named(rest, r), named(rest, l, g, r))
    case Con{S.Task{+own, S.Hand.left{}, +p, +es}, +rest}:
      Equal.cong(Al.Names(), Al.Names(), z => S.Own.named(own, S.Point.named(p, S.Entries.named(es, z))), S.Tasks.named(Tasks.give(l, g, rest), r), S.Tasks.named(rest, r), named(rest, l, g, r))

# What the tasks stand for stays
# ------------------------------

def give.fine(g: Nat, es: T.Entries(), +bs: S.Blocks(), +s: Fl.Step, +p: S.Point, +n: Nat, h: S.Entries.fine(es, bs, s, p, n)) -> S.Entries.fine(Give(g, es), bs, s, p, n):
  match g es h:
    case 0n _ h0:
      h0
    case 1n+_ Nil{} h0:
      h0
    case 1n+(+k) Con{S.Entry{+id, +o, S.Phase.open{}, +fs}, +rest} Tuple{a, Tuple{b, c}}:
      (a, (b, give.fine(k, rest, bs, s, p, 1n+List.length(&2, Fl.Frame, fs), c)))
    case 1n+(+k) Con{S.Entry{+id, +o, S.Phase.given{}, +fs}, +rest} Tuple{a, Tuple{b, c}}:
      (a, (b, give.fine(1n+k, rest, bs, s, p, 1n+List.length(&2, Fl.Frame, fs), c)))
    case 1n+(+k) Con{S.Entry{+id, +o, S.Phase.self{+r}, +fs}, +rest} Tuple{a, Tuple{b, c}}:
      (a, (b, give.fine(1n+k, rest, bs, s, p, S.Entry.depth(S.Entry{id, o, S.Phase.self{r}, fs}), c)))
    case 1n+(+k) Con{S.Entry.closed{+f, +fs}, +rest} Tuple{a, Tuple{b, c}}:
      (a, (b, give.fine(1n+k, rest, bs, s, p, 1n+List.length(&2, Fl.Frame, fs), c)))

def if.fine(b: Bool, +g: Nat, +es: T.Entries(), +bs: S.Blocks(), +s: Fl.Step, +p: S.Point, +n: Nat, h: S.Entries.fine(es, bs, s, p, n)) -> S.Entries.fine(Give.if(b, g, es), bs, s, p, n):
  match b:
    case True{}:
      give.fine(g, es, bs, s, p, n, h)
    case False{}:
      h

def tasks.fine(ts: T.Tasks(), +l: Nat, +g: Nat, +bs: S.Blocks(), +s: Fl.Step, h: S.Tasks.fine(ts, bs, s)) -> S.Tasks.fine(Tasks.give(l, g, ts), bs, s):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{S.Task{+own, S.Hand.runs{+k}, +p, +es}, +rest} Tuple{Tuple{a, Tuple{b, c}}, r}:
      ((a, (b, if.fine(Nat.is_eq(k, l), g, es, bs, S.Task.start(bs, s, own), p, S.Own.depth(own), c))), tasks.fine(rest, l, g, bs, s, r))
    case Con{S.Task{+own, S.Hand.parks{}, +p, +es}, +rest} Tuple{a, r}:
      (a, tasks.fine(rest, l, g, bs, s, r))
    case Con{S.Task{+own, S.Hand.leaves{_}, +p, +es}, +rest} Tuple{a, r}:
      (a, tasks.fine(rest, l, g, bs, s, r))
    case Con{S.Task{+own, S.Hand.left{}, +p, +es}, +rest} Tuple{a, r}:
      (a, tasks.fine(rest, l, g, bs, s, r))

def tasks.real(ts: T.Tasks(), +l: Nat, +g: Nat, +bs: S.Blocks(), +s: Fl.Step, h: N.Owns.real(ts, bs, s)) -> N.Owns.real(Tasks.give(l, g, ts), bs, s):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{S.Task{+own, S.Hand.runs{+k}, +p, +es}, +rest} Tuple{a, r}:
      (a, tasks.real(rest, l, g, bs, s, r))
    case Con{S.Task{+own, S.Hand.parks{}, +p, +es}, +rest} Tuple{a, r}:
      (a, tasks.real(rest, l, g, bs, s, r))
    case Con{S.Task{+own, S.Hand.leaves{_}, +p, +es}, +rest} Tuple{a, r}:
      (a, tasks.real(rest, l, g, bs, s, r))
    case Con{S.Task{+own, S.Hand.left{}, +p, +es}, +rest} Tuple{a, r}:
      (a, tasks.real(rest, l, g, bs, s, r))

def lead(ts: T.Tasks(), +l: Nat, +g: Nat, h: S.Tasks.lead(ts)) -> S.Tasks.lead(Tasks.give(l, g, ts)):
  match ts h:
    case Nil{} h0:
      h0
    case Con{S.Task{None{}, S.Hand.runs{+k}, _, _}, _} h0:
      h0
    case Con{S.Task{None{}, S.Hand.parks{}, _, _}, _} h0:
      h0
    case Con{S.Task{None{}, S.Hand.leaves{_}, _, _}, _} h0:
      h0
    case Con{S.Task{None{}, S.Hand.left{}, _, _}, _} h0:
      h0
    case Con{S.Task{Some{_}, S.Hand.runs{_}, _, _}, _} h0:
      h0
    case Con{S.Task{Some{_}, S.Hand.parks{}, _, _}, _} h0:
      h0
    case Con{S.Task{Some{_}, S.Hand.leaves{_}, _, _}, _} h0:
      h0
    case Con{S.Task{Some{_}, S.Hand.left{}, _, _}, _} h0:
      h0

def help(ts: T.Tasks(), +l: Nat, +g: Nat, h: S.Tasks.help(ts)) -> S.Tasks.help(Tasks.give(l, g, ts)):
  match ts h:
    case Nil{} h0:
      h0
    case Con{S.Task{None{}, S.Hand.runs{+k}, _, _}, _} h0:
      h0
    case Con{S.Task{None{}, S.Hand.parks{}, _, _}, _} h0:
      h0
    case Con{S.Task{None{}, S.Hand.leaves{_}, _, _}, _} h0:
      h0
    case Con{S.Task{None{}, S.Hand.left{}, _, _}, _} h0:
      h0
    case Con{S.Task{Some{_}, S.Hand.runs{_}, _, _}, +rest} h0:
      help(rest, l, g, h0)
    case Con{S.Task{Some{_}, S.Hand.parks{}, _, _}, _} h0:
      h0
    case Con{S.Task{Some{_}, S.Hand.leaves{_}, _, _}, +rest} h0:
      help(rest, l, g, h0)
    case Con{S.Task{Some{_}, S.Hand.left{}, _, _}, +rest} h0:
      help(rest, l, g, h0)

def rest.give(ts: T.Tasks(), +l: Nat, +g: Nat) -> {S.Tasks.rest(Tasks.give(l, g, ts)) == Tasks.give(l, g, S.Tasks.rest(ts)) : T.Tasks()}:
  match ts:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def once(+ts: T.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +l: Nat, +g: Nat, h: S.All.once(S.All{ts, ss, ck})) -> S.All.once(S.All{Tasks.give(l, g, ts), ss, ck}):
  match h:
    case (a, (b, (c, (d, e)))):
      (lead(ts, l, g, a), ((%Equal.sym(T.Tasks(), S.Tasks.rest(Tasks.give(l, g, ts)), Tasks.give(l, g, S.Tasks.rest(ts)), rest.give(ts, l, g)) : S.Tasks.help(_); help(S.Tasks.rest(ts), l, g, b)),
        ((%Equal.sym(T.Nats(), S.Tasks.lanes(Tasks.give(l, g, ts)), S.Tasks.lanes(ts), lanes(ts, l, g)) : S.Yes(S.Nats.once(_)); c),
          ((%Equal.sym(T.Nats(), S.Tasks.owns(Tasks.give(l, g, ts)), S.Tasks.owns(ts), owns(ts, l, g)) : S.Yes(S.Nats.once(List.append(&2, Nat, _, S.Said.ids(ss)))); d),
            (%Equal.sym(T.Nats(), S.Tasks.wants(Tasks.give(l, g, ts)), S.Tasks.wants(ts), wants(ts, l, g)) : S.Yes(S.Nats.once(_)); e)))))

# LEMMA. What the lanes do is still what the program does
def means(t: N.Turn, a: S.All, +l: Nat, +g: Nat, h: N.Means(t, a)) -> N.Means(t, All.give(l, g, a)):
  match t a h:
    case N.Turn{+p, _, +s, _, _, _} S.All{+ts, +ss, +ck} Tuple{Tuple{x, Tuple{y, Tuple{z, Tuple{w, c}}}}, Tuple{r, k}}:
      ((tasks.fine(ts, l, g, N.Prog.blocks(p), s, x), (y, (once(ts, ss, ck, l, g, z), ((%Equal.sym(Al.Names(), S.Tasks.named(Tasks.give(l, g, ts), S.Saids.named(ss)), S.Tasks.named(ts, S.Saids.named(ss)), named(ts, l, g, S.Saids.named(ss))) : S.Named.agree(_); w), c)))),
        (tasks.real(ts, l, g, N.Prog.blocks(p), s, r), k))

# What is open now
# ----------------

def give.less(g: Nat, es: T.Entries(), +id: Nat) -> Gc.Le(Al.Count(S.Entries.open(Give(g, es)), id), Al.Count(S.Entries.open(es), id)):
  match g es:
    case 0n +es0:
      K.le.refl(Al.Count(S.Entries.open(es0), id))
    case 1n+_ Nil{}:
      {==}
    case 1n+(+k) Con{S.Entry{+i, +o, S.Phase.open{}, +fs}, +rest}:
      K.le.trans(Al.Count(S.Entries.open(Give(k, rest)), id), Al.Count(S.Entries.open(rest), id), Al.Count(Con{i, S.Entries.open(rest)}, id), give.less(k, rest, id), K.le.right(L.Bit(Nat.is_eq(id, i)), Al.Count(S.Entries.open(rest), id)))
    case 1n+(+k) Con{S.Entry{_, _, S.Phase.given{}, _}, +rest}:
      give.less(1n+k, rest, id)
    case 1n+(+k) Con{S.Entry{_, _, S.Phase.self{_}, _}, +rest}:
      give.less(1n+k, rest, id)
    case 1n+(+k) Con{S.Entry.closed{_, _}, +rest}:
      give.less(1n+k, rest, id)

# the offer k, one of the first g
def give.gone(g: Nat, es: T.Entries(), k: Nat, +id: Nat, a: T.At(S.Entries.open(es), k, id), b: S.Yes(Nat.is_lt(k, g))) -> Gc.Le(1n+Al.Count(S.Entries.open(Give(g, es)), id), Al.Count(S.Entries.open(es), id)):
  match g es k:
    case 0n +es0 +k0:
      K.lt.zero(Gc.Le(1n+Al.Count(S.Entries.open(es0), id), Al.Count(S.Entries.open(es0), id)), k0, b)
    case 1n+_ Nil{} _:
      K.none.some(Nat, Gc.Le(1n, 0n), id, a)
    case 1n+(+j) Con{S.Entry{+i, +o, S.Phase.open{}, +fs}, +rest} 0n:
      %T.bit.same(id, i, K.some.inj(Nat, i, id, a)) : Gc.Le(1n+Al.Count(S.Entries.open(Give(j, rest)), id), Nat.add(_, Al.Count(S.Entries.open(rest), id)))
      give.less(j, rest, id)
    case 1n+(+j) Con{S.Entry{+i, +o, S.Phase.open{}, +fs}, +rest} 1n+(+q):
      K.le.trans(1n+Al.Count(S.Entries.open(Give(j, rest)), id), Al.Count(S.Entries.open(rest), id), Al.Count(Con{i, S.Entries.open(rest)}, id), give.gone(j, rest, q, id, a, b), K.le.right(L.Bit(Nat.is_eq(id, i)), Al.Count(S.Entries.open(rest), id)))
    case 1n+(+j) Con{S.Entry{_, _, S.Phase.given{}, _}, +rest} +k0:
      give.gone(1n+j, rest, k0, id, a, b)
    case 1n+(+j) Con{S.Entry{_, _, S.Phase.self{_}, _}, +rest} +k0:
      give.gone(1n+j, rest, k0, id, a, b)
    case 1n+(+j) Con{S.Entry.closed{_, _}, +rest} +k0:
      give.gone(1n+j, rest, k0, id, a, b)

def if.less(b: Bool, +g: Nat, +es: T.Entries(), +id: Nat) -> Gc.Le(Al.Count(S.Entries.open(Give.if(b, g, es)), id), Al.Count(S.Entries.open(es), id)):
  match b:
    case True{}:
      give.less(g, es, id)
    case False{}:
      K.le.refl(Al.Count(S.Entries.open(es), id))

def same.less(+es: T.Entries(), +rest: T.Tasks(), +l: Nat, +g: Nat, +id: Nat, h: Gc.Le(Al.Count(N.Tasks.open(Tasks.give(l, g, rest)), id), Al.Count(N.Tasks.open(rest), id))) ->
    Gc.Le(Al.Count(L.On(S.Entries.open(es), N.Tasks.open(Tasks.give(l, g, rest))), id), Al.Count(L.On(S.Entries.open(es), N.Tasks.open(rest)), id)):
  T.app.le(S.Entries.open(es), N.Tasks.open(Tasks.give(l, g, rest)), S.Entries.open(es), N.Tasks.open(rest), id, K.le.refl(Al.Count(S.Entries.open(es), id)), h)

def tasks.less(ts: T.Tasks(), +l: Nat, +g: Nat, +id: Nat) -> Gc.Le(Al.Count(N.Tasks.open(Tasks.give(l, g, ts)), id), Al.Count(N.Tasks.open(ts), id)):
  match ts:
    case Nil{}:
      {==}
    case Con{S.Task{_, S.Hand.runs{+k}, _, +es}, +rest}:
      T.app.le(S.Entries.open(Give.if(Nat.is_eq(k, l), g, es)), N.Tasks.open(Tasks.give(l, g, rest)), S.Entries.open(es), N.Tasks.open(rest), id, if.less(Nat.is_eq(k, l), g, es, id), tasks.less(rest, l, g, id))
    case Con{S.Task{_, S.Hand.parks{}, _, +es}, +rest}:
      same.less(es, rest, l, g, id, tasks.less(rest, l, g, id))
    case Con{S.Task{_, S.Hand.leaves{_}, _, +es}, +rest}:
      same.less(es, rest, l, g, id, tasks.less(rest, l, g, id))
    case Con{S.Task{_, S.Hand.left{}, _, +es}, +rest}:
      same.less(es, rest, l, g, id, tasks.less(rest, l, g, id))

# a place of xs and then ys is that place of xs, or one of ys, no later
def Splits(+xs: T.Nats(), +ys: T.Nats(), +k: Nat, +id: Nat) -> Data:
  Gc.Alt(T.At(xs, k, id), Hp.Ex(Nat, i => Gc.And(T.At(ys, i, id), Gc.Le(i, k))))

def splits.next(+x: Nat, +rest: T.Nats(), +ys: T.Nats(), +k: Nat, +id: Nat, h: Splits(rest, ys, k, id)) -> Splits(Con{x, rest}, ys, 1n+k, id):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{(+i, (a, b))}:
      Inr{(i, (a, K.le.succ(i, k, b)))}

def splits(xs: T.Nats(), +ys: T.Nats(), k: Nat, +id: Nat, h: T.At(L.On(xs, ys), k, id)) -> Splits(xs, ys, k, id):
  match xs k:
    case Nil{} +k0:
      Inr{(k0, (h, K.le.refl(k0)))}
    case Con{_, _} 0n:
      Inl{h}
    case Con{+x, +rest} 1n+(+p):
      splits.next(x, rest, ys, p, id, splits(rest, ys, p, id, h))

def app.first(+a: T.Nats(), +b: T.Nats(), +c: T.Nats(), +d: T.Nats(), +id: Nat, h: Gc.Le(1n+Al.Count(a, id), Al.Count(c, id)), g: Gc.Le(Al.Count(b, id), Al.Count(d, id))) -> Gc.Le(1n+Al.Count(L.On(a, b), id), Al.Count(L.On(c, d), id)):
  %Equal.sym(Nat, Al.Count(L.On(a, b), id), Nat.add(Al.Count(a, id), Al.Count(b, id)), L.count.app(a, b, id)) : Gc.Le(1n+_, Al.Count(L.On(c, d), id))
  %Equal.sym(Nat, Al.Count(L.On(c, d), id), Nat.add(Al.Count(c, id), Al.Count(d, id)), L.count.app(c, d, id)) : Gc.Le(1n+Nat.add(Al.Count(a, id), Al.Count(b, id)), _)
  T.le.add(1n+Al.Count(a, id), Al.Count(b, id), Al.Count(c, id), Al.Count(d, id), h, g)

def app.second(+a: T.Nats(), +b: T.Nats(), +c: T.Nats(), +d: T.Nats(), +id: Nat, h: Gc.Le(Al.Count(a, id), Al.Count(c, id)), g: Gc.Le(1n+Al.Count(b, id), Al.Count(d, id))) -> Gc.Le(1n+Al.Count(L.On(a, b), id), Al.Count(L.On(c, d), id)):
  %Equal.sym(Nat, Al.Count(L.On(a, b), id), Nat.add(Al.Count(a, id), Al.Count(b, id)), L.count.app(a, b, id)) : Gc.Le(1n+_, Al.Count(L.On(c, d), id))
  %Equal.sym(Nat, Al.Count(L.On(c, d), id), Nat.add(Al.Count(c, id), Al.Count(d, id)), L.count.app(c, d, id)) : Gc.Le(1n+Nat.add(Al.Count(a, id), Al.Count(b, id)), _)
  %K.add.succ(Al.Count(a, id), Al.Count(b, id)) : Gc.Le(_, Nat.add(Al.Count(c, id), Al.Count(d, id)))
  T.le.add(Al.Count(a, id), 1n+Al.Count(b, id), Al.Count(c, id), Al.Count(d, id), h, g)

def Goes(+rest: T.Tasks(), +l: Nat, +g: Nat, +id: Nat) -> Data:
  Gc.Le(1n+Al.Count(N.Tasks.open(Tasks.give(l, g, rest)), id), Al.Count(N.Tasks.open(rest), id))

def runs.split(+es: T.Entries(), +rest: T.Tasks(), +l: Nat, +g: Nat, +k: Nat, +id: Nat, +b: S.Yes(Nat.is_lt(k, g)), h: Splits(S.Entries.open(es), S.Tasks.offers(rest, l), k, id), ih: @+q: Nat -> T.At(S.Tasks.offers(rest, l), q, id) -> S.Yes(Nat.is_lt(q, g)) -> Goes(rest, l, g, id)) ->
    Gc.Le(1n+Al.Count(L.On(S.Entries.open(Give(g, es)), N.Tasks.open(Tasks.give(l, g, rest))), id), Al.Count(L.On(S.Entries.open(es), N.Tasks.open(rest)), id)):
  match h:
    case Inl{a}:
      app.first(S.Entries.open(Give(g, es)), N.Tasks.open(Tasks.give(l, g, rest)), S.Entries.open(es), N.Tasks.open(rest), id, give.gone(g, es, k, id, a, b), tasks.less(rest, l, g, id))
    case Inr{(+i, (a, +c))}:
      app.second(S.Entries.open(Give(g, es)), N.Tasks.open(Tasks.give(l, g, rest)), S.Entries.open(es), N.Tasks.open(rest), id, give.less(g, es, id), ih(i, a, K.le.lt.lt(i, k, g, c, b)))

def runs.gone(c: Bool, +es: T.Entries(), +rest: T.Tasks(), +l: Nat, +g: Nat, +k: Nat, +id: Nat, a: T.At(L.On(Bool.pick(T.Nats(), c, S.Entries.open(es), Nil{}), S.Tasks.offers(rest, l)), k, id), +b: S.Yes(Nat.is_lt(k, g)), ih: @+q: Nat -> T.At(S.Tasks.offers(rest, l), q, id) -> S.Yes(Nat.is_lt(q, g)) -> Goes(rest, l, g, id)) ->
    Gc.Le(1n+Al.Count(L.On(S.Entries.open(Give.if(c, g, es)), N.Tasks.open(Tasks.give(l, g, rest))), id), Al.Count(L.On(S.Entries.open(es), N.Tasks.open(rest)), id)):
  match c:
    case True{}:
      runs.split(es, rest, l, g, k, id, b, splits(S.Entries.open(es), S.Tasks.offers(rest, l), k, id, a), ih)
    case False{}:
      app.second(S.Entries.open(es), N.Tasks.open(Tasks.give(l, g, rest)), S.Entries.open(es), N.Tasks.open(rest), id, K.le.refl(Al.Count(S.Entries.open(es), id)), ih(k, a, b))

def same.gone(+es: T.Entries(), +rest: T.Tasks(), +l: Nat, +g: Nat, +id: Nat, h: Goes(rest, l, g, id)) -> Gc.Le(1n+Al.Count(L.On(S.Entries.open(es), N.Tasks.open(Tasks.give(l, g, rest))), id), Al.Count(L.On(S.Entries.open(es), N.Tasks.open(rest)), id)):
  app.second(S.Entries.open(es), N.Tasks.open(Tasks.give(l, g, rest)), S.Entries.open(es), N.Tasks.open(rest), id, K.le.refl(Al.Count(S.Entries.open(es), id)), h)

def tasks.gone(ts: T.Tasks(), +l: Nat, +g: Nat, +k: Nat, +id: Nat, a: T.At(S.Tasks.offers(ts, l), k, id), +b: S.Yes(Nat.is_lt(k, g))) -> Goes(ts, l, g, id):
  match ts:
    case Nil{}:
      K.none.some(Nat, Goes(Nil{}, l, g, id), id, a)
    case Con{S.Task{_, S.Hand.runs{+j}, _, +es}, +rest}:
      runs.gone(Nat.is_eq(j, l), es, rest, l, g, k, id, a, b, q => c => d => tasks.gone(rest, l, g, q, id, c, d))
    case Con{S.Task{_, S.Hand.parks{}, _, +es}, +rest}:
      same.gone(es, rest, l, g, id, tasks.gone(rest, l, g, k, id, a, b))
    case Con{S.Task{_, S.Hand.leaves{_}, _, +es}, +rest}:
      same.gone(es, rest, l, g, id, tasks.gone(rest, l, g, k, id, a, b))
    case Con{S.Task{_, S.Hand.left{}, _, +es}, +rest}:
      same.gone(es, rest, l, g, id, tasks.gone(rest, l, g, k, id, a, b))

# LEMMA. An offer that the lane gives is open nowhere any more
def gone(+ts: T.Tasks(), +l: Nat, +g: Nat, +k: Nat, +id: Nat, +o: L.Once(S.Tasks.wants(ts)), a: T.At(S.Tasks.offers(ts, l), k, id), +b: S.Yes(Nat.is_lt(k, g))) -> T.No(S.Nats.has(N.Tasks.open(Tasks.give(l, g, ts)), id)):
  L.none.has(N.Tasks.open(Tasks.give(l, g, ts)), id, L.le.none(Al.Count(N.Tasks.open(Tasks.give(l, g, ts)), id), K.le.trans(1n+Al.Count(N.Tasks.open(Tasks.give(l, g, ts)), id), Al.Count(N.Tasks.open(ts), id), 1n, tasks.gone(ts, l, g, k, id, a, b),
    K.le.trans(Al.Count(N.Tasks.open(ts), id), Al.Count(S.Tasks.wants(ts), id), 1n, T.open.count(ts, id), L.once.count(S.Tasks.wants(ts), id, o)))))

# and no other one opens
def shut(+ts: T.Tasks(), +l: Nat, +g: Nat, +id: Nat, h: T.No(S.Nats.has(N.Tasks.open(ts), id))) -> T.No(S.Nats.has(N.Tasks.open(Tasks.give(l, g, ts)), id)):
  T.less.none(N.Tasks.open(Tasks.give(l, g, ts)), N.Tasks.open(ts), id, tasks.less(ts, l, g, id), h)

# The other lanes
# ---------------

def pick.other(c: Bool, +k: Nat, +j: Nat, +l: Nat, +g: Nat, +es: T.Entries(), +e: {Nat.is_eq(k, j) == c : Bool}, +ne: {Nat.is_eq(j, l) == False{} : Bool}) -> {Bool.pick(T.Nats(), c, S.Entries.open(Give.if(Nat.is_eq(k, l), g, es)), Nil{}) == Bool.pick(T.Nats(), c, S.Entries.open(es), Nil{}) : T.Nats()}:
  match c:
    case True{}:
      Equal.cong(Bool, T.Nats(), z => S.Entries.open(Give.if(z, g, es)), Nat.is_eq(k, l), False{}, (%Equal.sym(Nat, k, j, K.eq.nat(k, j, e)) : {Nat.is_eq(_, l) == False{} : Bool}; ne))
    case False{}:
      {==}

def offers(ts: T.Tasks(), +l: Nat, +g: Nat, +j: Nat, +ne: {Nat.is_eq(j, l) == False{} : Bool}) -> {S.Tasks.offers(Tasks.give(l, g, ts), j) == S.Tasks.offers(ts, j) : T.Nats()}:
  match ts:
    case Nil{}:
      {==}
    case Con{S.Task{_, S.Hand.runs{+k}, _, +es}, +rest}:
      on.same(Bool.pick(T.Nats(), Nat.is_eq(k, j), S.Entries.open(Give.if(Nat.is_eq(k, l), g, es)), Nil{}), Bool.pick(T.Nats(), Nat.is_eq(k, j), S.Entries.open(es), Nil{}), S.Tasks.offers(Tasks.give(l, g, rest), j), S.Tasks.offers(rest, j),
        pick.other(Nat.is_eq(k, j), k, j, l, g, es, {==}, ne), offers(rest, l, g, j, ne))
    case Con{S.Task{_, S.Hand.parks{}, _, _}, +rest}:
      offers(rest, l, g, j, ne)
    case Con{S.Task{_, S.Hand.leaves{_}, _, _}, +rest}:
      offers(rest, l, g, j, ne)
    case Con{S.Task{_, S.Hand.left{}, _, _}, +rest}:
      offers(rest, l, g, j, ne)

# the task u is one of the lane l, or it stays as it is
def Has(+u: S.Task, +l: Nat) -> Data:
  S.Yes(S.Nats.has(S.Tasks.lanes([u]), l))

def Keeps(+u: S.Task, +l: Nat, +g: Nat) -> Data:
  Gc.Alt(Has(u, l), {Task.give(l, g, u) == u : S.Task})

def one.has(b: Bool, +k: Nat, +l: Nat, +e: {Nat.is_eq(k, l) == b : Bool}, h: {b == True{} : Bool}) -> S.Yes(Bool.or(Nat.is_eq(l, k), False{})):
  %Equal.sym(Nat, k, l, K.eq.nat(k, l, Equal.trans(Bool, Nat.is_eq(k, l), b, True{}, e, h))) : S.Yes(Bool.or(Nat.is_eq(l, _), False{}))
  %Equal.sym(Bool, Nat.is_eq(l, l), True{}, K.eq.refl(l)) : S.Yes(Bool.or(_, False{}))
  {==}

def runs.keeps(b: Bool, +own: Maybe<&2, S.Own>, +k: Nat, +p: S.Point, +es: T.Entries(), +l: Nat, +g: Nat, +e: {Nat.is_eq(k, l) == b : Bool}) -> Keeps(S.Task{own, S.Hand.runs{k}, p, es}, l, g):
  match b:
    case True{}:
      Inl{one.has(True{}, k, l, e, {==})}
    case False{}:
      Inr{Equal.cong(Bool, S.Task, z => S.Task{own, S.Hand.runs{k}, p, Give.if(z, g, es)}, Nat.is_eq(k, l), False{}, e)}

def keeps(u: S.Task, +l: Nat, +g: Nat) -> Keeps(u, l, g):
  match u:
    case S.Task{+own, S.Hand.runs{+k}, +p, +es}:
      runs.keeps(Nat.is_eq(k, l), own, k, p, es, l, g, {==})
    case S.Task{+own, S.Hand.parks{}, +p, +es}:
      Inr{{==}}
    case S.Task{+own, S.Hand.leaves{+k}, +p, +es}:
      Inr{{==}}
    case S.Task{+own, S.Hand.left{}, +p, +es}:
      Inr{{==}}

def in.of(ts: T.Tasks(), +l: Nat, +g: Nat, +u: S.Task, h: N.Task.in(ts, u)) -> N.Task.in(Tasks.give(l, g, ts), Task.give(l, g, u)):
  match ts h:
    case Nil{} h0:
      h0
    case Con{+x, +rest} Inl{a}:
      Inl{Equal.cong(S.Task, S.Task, z => Task.give(l, g, z), x, u, a)}
    case Con{_, +rest} Inr{b}:
      Inr{in.of(rest, l, g, u, b)}

# Clauses on the first task
# -------------------------

def give.nil(b: Bool, g: Nat) -> {Give.if(b, g, Nil{}) == Nil{} : T.Entries()}:
  match b g:
    case True{} 0n:
      {==}
    case True{} 1n+_:
      {==}
    case False{} _:
      {==}

def alone.runs(+k: Nat, +p: S.Point, es: T.Entries(), rest: T.Tasks(), +l: Nat, +g: Nat, h: S.Tasks.are_one(Con{S.Task{None{}, S.Hand.runs{k}, p, es}, rest})) -> S.Tasks.are_one(Tasks.give(l, g, Con{S.Task{None{}, S.Hand.runs{k}, p, es}, rest})):
  match es rest h:
    case Nil{} Nil{} h0:
      %Equal.sym(T.Entries(), Give.if(Nat.is_eq(k, l), g, Nil{}), Nil{}, give.nil(Nat.is_eq(k, l), g)) : S.Tasks.are_one([S.Task{None{}, S.Hand.runs{k}, p, _}])
      h0
    case Nil{} Con{+x, +more} h0:
      Empty.absurd(S.Tasks.are_one(Tasks.give(l, g, Con{S.Task{None{}, S.Hand.runs{k}, p, Nil{}}, Con{x, more}})), h0)
    case Con{+x, +more} +rest0 h0:
      Empty.absurd(S.Tasks.are_one(Tasks.give(l, g, Con{S.Task{None{}, S.Hand.runs{k}, p, Con{x, more}}, rest0})), h0)

def alone(ts: T.Tasks(), +l: Nat, +g: Nat, h: S.Tasks.are_one(ts)) -> S.Tasks.are_one(Tasks.give(l, g, ts)):
  match ts h:
    case Nil{} h0:
      h0
    case Con{S.Task{None{}, S.Hand.runs{+k}, +p, +es}, +rest} h0:
      alone.runs(k, p, es, rest, l, g, h0)
    case Con{S.Task{None{}, S.Hand.parks{}, _, Nil{}}, Nil{}} h0:
      h0
    case Con{S.Task{None{}, S.Hand.leaves{_}, _, Nil{}}, Nil{}} h0:
      h0
    case Con{S.Task{None{}, S.Hand.left{}, _, Nil{}}, Nil{}} h0:
      h0
    case Con{S.Task{None{}, S.Hand.parks{}, +p, Nil{}}, Con{+x, +more}} h0:
      Empty.absurd(S.Tasks.are_one(Tasks.give(l, g, Con{S.Task{None{}, S.Hand.parks{}, p, Nil{}}, Con{x, more}})), h0)
    case Con{S.Task{None{}, S.Hand.leaves{+k}, +p, Nil{}}, Con{+x, +more}} h0:
      Empty.absurd(S.Tasks.are_one(Tasks.give(l, g, Con{S.Task{None{}, S.Hand.leaves{k}, p, Nil{}}, Con{x, more}})), h0)
    case Con{S.Task{None{}, S.Hand.left{}, +p, Nil{}}, Con{+x, +more}} h0:
      Empty.absurd(S.Tasks.are_one(Tasks.give(l, g, Con{S.Task{None{}, S.Hand.left{}, p, Nil{}}, Con{x, more}})), h0)
    case Con{S.Task{None{}, S.Hand.parks{}, +p, Con{+y, +ys}}, +rest} h0:
      Empty.absurd(S.Tasks.are_one(Tasks.give(l, g, Con{S.Task{None{}, S.Hand.parks{}, p, Con{y, ys}}, rest})), h0)
    case Con{S.Task{None{}, S.Hand.leaves{+k}, +p, Con{+y, +ys}}, +rest} h0:
      Empty.absurd(S.Tasks.are_one(Tasks.give(l, g, Con{S.Task{None{}, S.Hand.leaves{k}, p, Con{y, ys}}, rest})), h0)
    case Con{S.Task{None{}, S.Hand.left{}, +p, Con{+y, +ys}}, +rest} h0:
      Empty.absurd(S.Tasks.are_one(Tasks.give(l, g, Con{S.Task{None{}, S.Hand.left{}, p, Con{y, ys}}, rest})), h0)
    case Con{S.Task{Some{+o}, +w, +p, +es}, +rest} h0:
      Empty.absurd(S.Tasks.are_one(Tasks.give(l, g, Con{S.Task{Some{o}, w, p, es}, rest})), h0)

def done.runs(p: S.Point, +own: Maybe<&2, S.Own>, +k: Nat, +es: T.Entries(), +l: Nat, +g: Nat, +m: U32, h: N.Done.task(S.Task{own, S.Hand.runs{k}, p, es}, m)) -> N.Done.task(Task.give(l, g, S.Task{own, S.Hand.runs{k}, p, es}), m):
  match p h:
    case S.Point.call{Ss.Call.done{_}} h0:
      h0
    case S.Point.call{Ss.Call.block{_, _, _, _}} h0:
      h0
    case S.Point.call{Ss.Call.eval{_, _}} h0:
      h0
    case S.Point.call{Ss.Call.apply{_, _, _, _}} h0:
      h0
    case S.Point.call{Ss.Call.call{_, _, _, _, _}} h0:
      h0
    case S.Point.waits{_, _, _, _} h0:
      h0

def done(ts: T.Tasks(), +l: Nat, +g: Nat, +m: U32, h: N.Done.mode(ts, m)) -> N.Done.mode(Tasks.give(l, g, ts), m):
  match ts h:
    case Nil{} h0:
      h0
    case Con{S.Task{+own, S.Hand.runs{+k}, +p, +es}, _} h0:
      done.runs(p, own, k, es, l, g, m, h0)
    case Con{S.Task{_, S.Hand.parks{}, _, _}, _} h0:
      h0
    case Con{S.Task{_, S.Hand.leaves{_}, _, _}, _} h0:
      h0
    case Con{S.Task{_, S.Hand.left{}, _, _}, _} h0:
      h0
