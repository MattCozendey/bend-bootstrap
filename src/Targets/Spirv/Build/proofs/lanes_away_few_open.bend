# The offers of the first lane away fit in its places
# ===================================================
#
# The offers that the boards may say of it are the open entries of its one task (LEMMA offers), and these stand behind the word 44, in 8 places with the own work (LEMMA fits).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ./lanes_away_goes.bend as Ag
import ./lanes_behind_tasked.bend as Tt
import ./lanes_boards.bend as Bs
import ./lanes_marks_shown.bend as Ms
import ./lanes_now.bend as N
import ./lanes_quits_task.bend as Qk
import ./lanes_state.bend as S

def Ts() -> Data:
  List<&2, S.Task>

def Es() -> Data:
  List<&2, S.Entry>

def Ids() -> Data:
  List<&2, Nat>

def Len(+xs: Ids()) -> Nat:
  List.length(&2, Nat, xs)

def Count(+es: Es()) -> Nat:
  List.length(&2, S.Entry, es)

def nil.r(xs: Ids()) -> {List.append(&2, Nat, xs, Nil{}) == xs : Ids()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +xs}:
      Equal.cong(Ids(), Ids(), z => Con{x, z}, List.append(&2, Nat, xs, Nil{}), xs, nil.r(xs))

# the task of the first lane
def Mine(+own: Maybe<&2, S.Own>, +p: S.Point, +es: Es()) -> S.Task:
  S.Task{own, S.Hand.runs{0n}, p, es}

def once.of(+own: Maybe<&2, S.Own>, +p: S.Point, +es: Es(), +rest: Ts(), o: S.Yes(S.Nats.once(S.Tasks.lanes(Con{Mine(own, p, es), rest})))) -> {S.Nats.has(S.Tasks.lanes(rest), 0n) == False{} : Bool}:
  K.not.t(S.Nats.has(S.Tasks.lanes(rest), 0n), K.and.l(Bool.not(S.Nats.has(S.Tasks.lanes(rest), 0n)), S.Nats.once(S.Tasks.lanes(rest)), o))

def Offers(+ts: Ts(), +es: Es()) -> Data:
  {S.Tasks.offers(ts, 0n) == S.Entries.open(es) : Ids()}

# the task is the first one of these
def head(+own: Maybe<&2, S.Own>, +p: S.Point, +es: Es(), +rest: Ts(), +o: S.Yes(S.Nats.once(S.Tasks.lanes(Con{Mine(own, p, es), rest})))) -> Offers(Con{Mine(own, p, es), rest}, es):
  %Equal.sym(Ids(), S.Tasks.offers(rest, 0n), Nil{}, Bs.offers.none(rest, 0n, once.of(own, p, es, rest, o))) : {List.append(&2, Nat, S.Entries.open(es), _) == S.Entries.open(es) : Ids()}
  nil.r(S.Entries.open(es))

# another one is in front of it
def skip(x: S.Task, +rest: Ts(), +es: Es(), +i: {S.Nats.has(S.Tasks.lanes(rest), 0n) == True{} : Bool}, o: S.Yes(S.Nats.once(S.Tasks.lanes(Con{x, rest}))), h: Offers(rest, es)) -> Offers(Con{x, rest}, es):
  match x o:
    case S.Task{+own, S.Hand.runs{0n}, +p, +fs} +o:
      K.ff(Offers(Con{Mine(own, p, fs), rest}, es), Equal.trans(Bool, False{}, S.Nats.has(S.Tasks.lanes(rest), 0n), True{}, Equal.sym(Bool, S.Nats.has(S.Tasks.lanes(rest), 0n), False{}, once.of(own, p, fs, rest, o)), i))
    case S.Task{_, S.Hand.runs{1n+_}, _, _} _:
      h
    case S.Task{_, S.Hand.parks{}, _, _} _:
      h
    case S.Task{_, S.Hand.leaves{_}, _, _} _:
      h
    case S.Task{_, S.Hand.left{}, _, _} _:
      h

# LEMMA
def offers(ts: Ts(), +own: Maybe<&2, S.Own>, +p: S.Point, +es: Es(), o: S.Yes(S.Nats.once(S.Tasks.lanes(ts))), h: N.Task.in(ts, Mine(own, p, es))) -> Offers(ts, es):
  match ts o h:
    case Nil{} _ h:
      Empty.absurd(Offers(Nil{}, es), h)
    case Con{+x, +rest} +o Inl{+e}:
      %Equal.sym(S.Task, x, Mine(own, p, es), e) : Offers(Con{_, rest}, es)
      head(own, p, es, rest, (%e : S.Yes(S.Nats.once(S.Tasks.lanes(Con{_, rest}))) ; o))
    case Con{+x, +rest} +o Inr{+i}:
      skip(x, rest, es, Ag.has(rest, Mine(own, p, es), {==}, i), o, offers(rest, own, p, es, Tt.once.rest(x, rest, o), i))

# the numbers: n entries behind the first o + d ones
def room(+n: Nat, +o: Nat, +d: Nat, +s: Nat, +t: Nat, +et: {t == Nat.add(d, s) : Nat}, +le: Gc.Le(n, s), h: Gc.Le(Nat.add(o, t), 8n)) -> Gc.Le(Nat.add(n, Nat.add(o, d)), 8n):
  +h1 = {(%et : Gc.Le(Nat.add(o, _), 8n) ; h) : Gc.Le(Nat.add(o, Nat.add(d, s)), 8n)}
  +h2 = {(%Equal.sym(Nat, Nat.add(Nat.add(o, d), s), Nat.add(o, Nat.add(d, s)), K.add.assoc(o, d, s)) : Gc.Le(_, 8n) ; h1) : Gc.Le(Nat.add(Nat.add(o, d), s), 8n)}
  %K.add.comm(Nat.add(o, d), n) : Gc.Le(_, 8n)
  K.le.trans(Nat.add(Nat.add(o, d), n), Nat.add(Nat.add(o, d), s), 8n, K.le.mono(Nat.add(o, d), n, s, le), h2)

def under(+o: Nat, +d: Nat, +s: Nat, +t: Nat, +et: {t == Nat.add(d, s) : Nat}) -> Gc.Le(Nat.add(o, d), Nat.add(t, o)):
  %K.add.comm(o, t) : Gc.Le(Nat.add(o, d), _)
  %Equal.sym(Nat, t, Nat.add(d, s), et) : Gc.Le(Nat.add(o, d), Nat.add(o, _))
  K.le.mono(o, d, Nat.add(d, s), K.le.add(d, s))

# f: the word 44. o: 1 with own work
def Fits(+v: Mm.Buffers, +two: Nat, +o: Nat, +n: Nat, +es: Es()) -> Data:
  Hp.Ex(Nat, f => Gc.And(S.Link.is(v, two, 44, Gr.U(f)), Gc.And(Gc.Le(Nat.add(n, f), 8n), Gc.Le(f, Nat.add(Count(es), o)))))

# LEMMA. n: how many it gives
def fits(+v: Mm.Buffers, +two: Nat, +o: Nat, +n: Nat, +es: Es(), +le: Gc.Le(n, Len(S.Entries.open(es))), h: N.Entries.count(v, two, o, es)) -> Fits(v, two, o, n, es):
  match h:
    case Tuple{+ds, Tuple{+os, Tuple{+e, Tuple{+op, Tuple{_, Tuple{+h8, Tuple{+l, _}}}}}}}:
      +et = {Equal.trans(Nat, Count(es), Count(List.append(&2, S.Entry, ds, os)), Nat.add(Count(ds), Count(os)), Equal.cong(Es(), Nat, z => Count(z), es, List.append(&2, S.Entry, ds, os), e), Qk.long(ds, os)) : {Count(es) == Nat.add(Count(ds), Count(os)) : Nat}}
      (Nat.add(o, Count(ds)), (l, (room(n, o, Count(ds), Count(os), Count(es), et, Ms.few(n, ds, os, op, (%e : Gc.Le(n, Len(S.Entries.open(_))) ; le)), h8), under(o, Count(ds), Count(os), Count(es), et))))
