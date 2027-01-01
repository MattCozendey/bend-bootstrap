import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bools.bend as Bo
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/together_order.bend as Or
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/deals.bend as D
import ../../Machine/proofs/control.bend as C
import ../../Machine/proofs/cuts.bend as Cu
import ../../Machine/proofs/dispatch_deal.bend as Dd
import ./lanes_state.bend as S
import ./lanes_deal.bend as Ld

# Who may write each half of a note in a dispatch
# ===============================================
#
# A record is of the lane that works for its offer and of the lane that waits for its value: the tasks say which these are. Two more lanes may write in one: a lane that said its value a
# dispatch ago writes the other bank (N.Echo.now of ./lanes_now.bend), and a lane that was away may say that it leaves a task that somebody else has now (N.Lane.gone). A piece that no
# lane has used yet is of its lane. All other notes are written by nobody. As in a deal, 0 is nobody and 1 + l the lane l.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Nats() -> Data:
  List<&2, Nat>

# the first lane of ls as an owner
def First(ls: Nats()) -> Nat:
  match ls:
    case Nil{}:
      0n
    case Con{l, _}:
      1n+l

# the lane that works for the offer id
def Worker(ts: List<&2, S.Task>, +id: Nat) -> Nat:
  match ts:
    case Nil{}:
      0n
    case Con{S.Task{None{}, _, _, _}, rest}:
      Worker(rest, id)
    case Con{S.Task{Some{S.Own{x, _, _}}, h, _, _}, rest}:
      Bool.pick(Nat, Nat.is_eq(id, x), First(S.Hand.lane(h)), Worker(rest, id))

def Task.wants(t: S.Task) -> Nats():
  match t:
    case S.Task{_, _, p, es}:
      List.append(&2, Nat, S.Point.ids(p), S.Entries.ids(es))

def Task.lane(t: S.Task) -> Nats():
  match t:
    case S.Task{_, h, _, _}:
      S.Hand.lane(h)

# the lane that waits for its value
def Waiter(ts: List<&2, S.Task>, +id: Nat) -> Nat:
  match ts:
    case Nil{}:
      0n
    case Con{+t, rest}:
      Bool.pick(Nat, S.Nats.has(Task.wants(t), id), First(Task.lane(t)), Waiter(rest, id))

# a lane l that still writes in the record id, or has the place id
type Late is Data:
  Late{id: Nat, l: Nat}

def Lates() -> Data:
  List<&2, Late>

def Find(xs: Lates(), +id: Nat) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{Late{x, l}, rest}:
      Bool.pick(Nat, Nat.is_eq(id, x), 1n+l, Find(rest, id))

def Else(a: Nat, b: Nat) -> Nat:
  match a:
    case 0n:
      b
    case 1n+l:
      1n+l

# echoes, gone: the two kinds of lanes that come late; pieces: the places that are not used yet, with their lanes
type Lanes is Data:
  Lanes{ts: List<&2, S.Task>, echoes: Lates(), gone: Lates(), pieces: Lates()}

def Record(x: Lanes, +b: Bool, +id: Nat) -> C.Parts():
  match x:
    case Lanes{+ts, echoes, gone, _}:
      +w = Worker(ts, id)
      +q = Waiter(ts, id)
      Cu.Record(b, Else(w, Find(echoes, id)), w, Else(q, Find(gone, id)), q)

def Piece(x: Lanes, +a: Nat) -> Nat:
  match x:
    case Lanes{_, _, _, pieces}:
      Find(pieces, a)

# a note of 6 words is a record, as no other kind has this length
def Parts(+x: Lanes, +b: Bool, s: Gc.Spot) -> C.Parts():
  match s:
    case Gc.Spot{+a, +n}:
      Bool.pick(C.Parts(), Nat.is_eq(n, S.Record.words()), Record(x, b, a), [C.Part{Nat.double(n), Piece(x, a)}])

def Notes(xs: List<&2, Gc.Spot>, +x: Lanes, +b: Bool) -> Dd.Places():
  match xs:
    case Nil{}:
      Nil{}
    case Con{+s, rest}:
      Con{Dd.Place{s, Parts(x, b, s)}, Notes(rest, x, b)}

# They are the notes, with parts as long as they are
# --------------------------------------------------

def spots(xs: List<&2, Gc.Spot>, +x: Lanes, +b: Bool) -> {Dd.Spots(Notes(xs, x, b)) == xs : List<&2, Gc.Spot>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+s, +rest}:
      Equal.cong(List<&2, Gc.Spot>, List<&2, Gc.Spot>, z => Con{s, z}, Dd.Spots(Notes(rest, x, b)), rest, spots(rest, x, b))

def record.len(x: Lanes, +b: Bool, +id: Nat) -> {C.Len(Record(x, b, id)) == 12n : Nat}:
  match x:
    case Lanes{+ts, +echoes, +gone, _}:
      Cu.record(b, Else(Worker(ts, id), Find(echoes, id)), Worker(ts, id), Else(Waiter(ts, id), Find(gone, id)), Waiter(ts, id))

def len.if(c: Bool, +x: Lanes, +b: Bool, +a: Nat, +n: Nat, e: {Nat.is_eq(n, S.Record.words()) == c : Bool}) -> {C.Len(Bool.pick(C.Parts(), c, Record(x, b, a), [C.Part{Nat.double(n), Piece(x, a)}])) == Nat.double(n) : Nat}:
  match c:
    case True{}:
      %Equal.sym(Nat, n, 6n, K.eq.nat(n, 6n, e)) : {C.Len(Record(x, b, a)) == Nat.double(_) : Nat}
      record.len(x, b, a)
    case False{}:
      K.add.zero(Nat.double(n))

def full(xs: List<&2, Gc.Spot>, +x: Lanes, +b: Bool) -> Dd.Full(Notes(xs, x, b)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest}:
      (len.if(Nat.is_eq(n, S.Record.words()), x, b, a, n, {==}), full(rest, x, b))

# The one worker, and the one that waits
# --------------------------------------

# t is one of ts
def Has(ts: List<&2, S.Task>, +t: S.Task) -> Data:
  match ts:
    case Nil{}:
      Empty
    case Con{+u, rest}:
      Gc.Alt({u == t : S.Task}, Has(rest, t))

def owns.has(ts: List<&2, S.Task>, +id: Nat, +o: S.Offer, +fs: S.Frames(), +h: S.Hand, +p: S.Point, +es: List<&2, S.Entry>, i: Has(ts, S.Task{Some{S.Own{id, o, fs}}, h, p, es})) -> Yes(S.Nats.has(S.Tasks.owns(ts), id)):
  match ts i:
    case Nil{} z:
      Empty.absurd(Yes(S.Nats.has(Nil{}, id)), z)
    case Con{+u, +rest} Inl{e}:
      %Equal.sym(S.Task, u, S.Task{Some{S.Own{id, o, fs}}, h, p, es}, e) : Yes(S.Nats.has(S.Tasks.owns(Con{_, rest}), id))
      %Equal.sym(Bool, Nat.is_eq(id, id), True{}, K.eq.refl(id)) : Yes(Bool.or(_, S.Nats.has(S.Tasks.owns(rest), id)))
      {==}
    case Con{S.Task{None{}, _, _, _}, +rest} Inr{e}:
      owns.has(rest, id, o, fs, h, p, es, e)
    case Con{S.Task{Some{S.Own{+x, _, _}}, _, _, _}, +rest} Inr{e}:
      Bo.or.r(Nat.is_eq(id, x), S.Nats.has(S.Tasks.owns(rest), id), owns.has(rest, id, o, fs, h, p, es, e))

def absent(xs: Nats(), +x: Nat, +id: Nat, h: Yes(Bool.not(S.Nats.has(xs, x))), e: Yes(Nat.is_eq(id, x)), +g: Yes(S.Nats.has(xs, id))) -> {False{} == True{} : Bool}:
  Equal.trans(Bool, False{}, S.Nats.has(xs, x), True{}, Equal.sym(Bool, S.Nats.has(xs, x), False{}, K.not.t(S.Nats.has(xs, x), h)), (%K.eq.nat(id, x, e) : Yes(S.Nats.has(xs, _)); g))

def worker.if(c: Bool, +x: Nat, +id: Nat, +a: Nat, +more: Nat, +w: Nat, +os: Nats(), e: {Nat.is_eq(id, x) == c : Bool}, h: Yes(Bool.not(S.Nats.has(os, x))), g: Yes(S.Nats.has(os, id)), r: {more == w : Nat}) -> {Bool.pick(Nat, c, a, more) == w : Nat}:
  match c:
    case True{}:
      K.ff({a == w : Nat}, absent(os, x, id, h, e, g))
    case False{}:
      r

# LAW: the lane of the task that works for an offer is its worker
def worker(ts: List<&2, S.Task>, +id: Nat, +o: S.Offer, +fs: S.Frames(), +h: S.Hand, +p: S.Point, +es: List<&2, S.Entry>, +i: Has(ts, S.Task{Some{S.Own{id, o, fs}}, h, p, es}), +once: Yes(S.Nats.once(S.Tasks.owns(ts)))) -> {Worker(ts, id) == First(S.Hand.lane(h)) : Nat}:
  match ts i:
    case Nil{} z:
      Empty.absurd({0n == First(S.Hand.lane(h)) : Nat}, z)
    case Con{+u, +rest} Inl{e}:
      %Equal.sym(S.Task, u, S.Task{Some{S.Own{id, o, fs}}, h, p, es}, e) : {Worker(Con{_, rest}, id) == First(S.Hand.lane(h)) : Nat}
      %Equal.sym(Bool, Nat.is_eq(id, id), True{}, K.eq.refl(id)) : {Bool.pick(Nat, _, First(S.Hand.lane(h)), Worker(rest, id)) == First(S.Hand.lane(h)) : Nat}
      {==}
    case Con{S.Task{None{}, _, _, _}, +rest} Inr{e}:
      worker(rest, id, o, fs, h, p, es, e, once)
    case Con{S.Task{Some{S.Own{+x, _, _}}, +k, _, _}, +rest} Inr{+e}:
      +os = S.Tasks.owns(rest)
      worker.if(Nat.is_eq(id, x), x, id, First(S.Hand.lane(k)), Worker(rest, id), First(S.Hand.lane(h)), os, {==}, K.and.l(Bool.not(S.Nats.has(os, x)), S.Nats.once(os), once), owns.has(rest, id, o, fs, h, p, es, e),
        worker(rest, id, o, fs, h, p, es, e, K.and.r(Bool.not(S.Nats.has(os, x)), S.Nats.once(os), once)))

def none.if(c: Bool, +a: Nat, +more: Nat, +b: Bool, h: {Bool.or(c, b) == False{} : Bool}, g: @r: {b == False{} : Bool} -> {more == 0n : Nat}) -> {Bool.pick(Nat, c, a, more) == 0n : Nat}:
  match c:
    case True{}:
      K.ft({a == 0n : Nat}, h)
    case False{}:
      g(h)

# LAW: an offer that no task works for has no worker, so the lane of an echo is alone there
def worker.none(ts: List<&2, S.Task>, +id: Nat, h: {S.Nats.has(S.Tasks.owns(ts), id) == False{} : Bool}) -> {Worker(ts, id) == 0n : Nat}:
  match ts:
    case Nil{}:
      {==}
    case Con{S.Task{None{}, _, _, _}, +rest}:
      worker.none(rest, id, h)
    case Con{S.Task{Some{S.Own{+x, _, _}}, +k, _, _}, +rest}:
      none.if(Nat.is_eq(id, x), First(S.Hand.lane(k)), Worker(rest, id), S.Nats.has(S.Tasks.owns(rest), id), h, r => worker.none(rest, id, r))

# Lists of numbers
# ----------------

def And(xs: Nats(), ys: Nats()) -> Nats():
  List.append(&2, Nat, xs, ys)

def has.and(xs: Nats(), +ys: Nats(), +x: Nat) -> {S.Nats.has(And(xs, ys), x) == Bool.or(S.Nats.has(xs, x), S.Nats.has(ys, x)) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      %Equal.sym(Bool, S.Nats.has(And(rest, ys), x), Bool.or(S.Nats.has(rest, x), S.Nats.has(ys, x)), has.and(rest, ys, x)) : {Bool.or(Nat.is_eq(x, y), _) == Bool.or(Bool.or(Nat.is_eq(x, y), S.Nats.has(rest, x)), S.Nats.has(ys, x)) : Bool}
      Equal.sym(Bool, Bool.or(Bool.or(Nat.is_eq(x, y), S.Nats.has(rest, x)), S.Nats.has(ys, x)), Bool.or(Nat.is_eq(x, y), Bool.or(S.Nats.has(rest, x), S.Nats.has(ys, x))), Bo.or.assoc(Nat.is_eq(x, y), S.Nats.has(rest, x), S.Nats.has(ys, x)))

def once.r(xs: Nats(), +ys: Nats(), +h: Yes(S.Nats.once(And(xs, ys)))) -> Yes(S.Nats.once(ys)):
  match xs:
    case Nil{}:
      h
    case Con{+x, +rest}:
      once.r(rest, ys, K.and.r(Bool.not(S.Nats.has(And(rest, ys), x)), S.Nats.once(And(rest, ys)), h))

def right.has(+xs: Nats(), +ys: Nats(), +x: Nat, h: Yes(S.Nats.has(ys, x))) -> Yes(S.Nats.has(And(xs, ys), x)):
  %Equal.sym(Bool, S.Nats.has(And(xs, ys), x), Bool.or(S.Nats.has(xs, x), S.Nats.has(ys, x)), has.and(xs, ys, x)) : Yes(_)
  Bo.or.r(S.Nats.has(xs, x), S.Nats.has(ys, x), h)

# a number is in one part only
def one.part(xs: Nats(), +ys: Nats(), +id: Nat, +h: Yes(S.Nats.once(And(xs, ys))), a: Yes(S.Nats.has(xs, id)), +b: Yes(S.Nats.has(ys, id))) -> {False{} == True{} : Bool}:
  match xs:
    case Nil{}:
      a
    case Con{+x, +rest}:
      Bo.or.case(Nat.is_eq(id, x), S.Nats.has(rest, id), {False{} == True{} : Bool}, a, e => absent(And(rest, ys), x, id, K.and.l(Bool.not(S.Nats.has(And(rest, ys), x)), S.Nats.once(And(rest, ys)), h), e, right.has(rest, ys, id, b)),
        e => one.part(rest, ys, id, K.and.r(Bool.not(S.Nats.has(And(rest, ys), x)), S.Nats.once(And(rest, ys)), h), e, b))

def assoc(xs: Nats(), +ys: Nats(), +zs: Nats()) -> {And(And(xs, ys), zs) == And(xs, And(ys, zs)) : Nats()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(Nats(), Nats(), z => Con{x, z}, And(And(rest, ys), zs), And(rest, And(ys, zs)), assoc(rest, ys, zs))

# what the tasks want is what each one wants
def wants.con(t: S.Task, +rest: List<&2, S.Task>) -> {S.Tasks.wants(Con{t, rest}) == And(Task.wants(t), S.Tasks.wants(rest)) : Nats()}:
  match t:
    case S.Task{_, _, +p, +es}:
      Equal.sym(Nats(), And(And(S.Point.ids(p), S.Entries.ids(es)), S.Tasks.wants(rest)), And(S.Point.ids(p), And(S.Entries.ids(es), S.Tasks.wants(rest))), assoc(S.Point.ids(p), S.Entries.ids(es), S.Tasks.wants(rest)))

def wants.has(ts: List<&2, S.Task>, +t: S.Task, +id: Nat, i: Has(ts, t), +h: Yes(S.Nats.has(Task.wants(t), id))) -> Yes(S.Nats.has(S.Tasks.wants(ts), id)):
  match ts i:
    case Nil{} z:
      Empty.absurd(Yes(S.Nats.has(Nil{}, id)), z)
    case Con{+u, +rest} Inl{+e}:
      %Equal.sym(Nats(), S.Tasks.wants(Con{u, rest}), And(Task.wants(u), S.Tasks.wants(rest)), wants.con(u, rest)) : Yes(S.Nats.has(_, id))
      %Equal.sym(Bool, S.Nats.has(And(Task.wants(u), S.Tasks.wants(rest)), id), Bool.or(S.Nats.has(Task.wants(u), id), S.Nats.has(S.Tasks.wants(rest), id)), has.and(Task.wants(u), S.Tasks.wants(rest), id)) : Yes(_)
      Bo.or.l(S.Nats.has(Task.wants(u), id), S.Nats.has(S.Tasks.wants(rest), id), (%Equal.sym(S.Task, u, t, e) : Yes(S.Nats.has(Task.wants(_), id)); h))
    case Con{+u, +rest} Inr{e}:
      %Equal.sym(Nats(), S.Tasks.wants(Con{u, rest}), And(Task.wants(u), S.Tasks.wants(rest)), wants.con(u, rest)) : Yes(S.Nats.has(_, id))
      right.has(Task.wants(u), S.Tasks.wants(rest), id, wants.has(rest, t, id, e, h))

def waiter.if(c: Bool, +u: S.Task, +id: Nat, +more: Nat, +w: Nat, +ys: Nats(), e: {S.Nats.has(Task.wants(u), id) == c : Bool}, +h: Yes(S.Nats.once(And(Task.wants(u), ys))), +g: Yes(S.Nats.has(ys, id)), r: {more == w : Nat}) -> {Bool.pick(Nat, c, First(Task.lane(u)), more) == w : Nat}:
  match c:
    case True{}:
      K.ff({First(Task.lane(u)) == w : Nat}, one.part(Task.wants(u), ys, id, h, e, g))
    case False{}:
      r

def waiter.go(+u: S.Task, +rest: List<&2, S.Task>, +t: S.Task, +id: Nat, +e: Has(rest, t), +h: Yes(S.Nats.has(Task.wants(t), id)), +o: Yes(S.Nats.once(And(Task.wants(u), S.Tasks.wants(rest)))), r: {Waiter(rest, id) == First(Task.lane(t)) : Nat}) ->
  {Waiter(Con{u, rest}, id) == First(Task.lane(t)) : Nat}:
  waiter.if(S.Nats.has(Task.wants(u), id), u, id, Waiter(rest, id), First(Task.lane(t)), S.Tasks.wants(rest), {==}, o, wants.has(rest, t, id, e, h), r)

# LAW: the lane of the task that wants a value is the one that waits
def waiter(ts: List<&2, S.Task>, +t: S.Task, +id: Nat, +i: Has(ts, t), +h: Yes(S.Nats.has(Task.wants(t), id)), +once: Yes(S.Nats.once(S.Tasks.wants(ts)))) -> {Waiter(ts, id) == First(Task.lane(t)) : Nat}:
  match ts i:
    case Nil{} z:
      Empty.absurd({0n == First(Task.lane(t)) : Nat}, z)
    case Con{+u, +rest} Inl{+e}:
      %Equal.sym(S.Task, u, t, e) : {Waiter(Con{_, rest}, id) == First(Task.lane(t)) : Nat}
      %Equal.sym(Bool, S.Nats.has(Task.wants(t), id), True{}, h) : {Bool.pick(Nat, _, First(Task.lane(t)), Waiter(rest, id)) == First(Task.lane(t)) : Nat}
      {==}
    case Con{+u, +rest} Inr{+e}:
      +ys = S.Tasks.wants(rest)
      waiter.go(u, rest, t, id, e, h, (%wants.con(u, rest) : Yes(S.Nats.once(_)); once), waiter(rest, t, id, e, h, once.r(Task.wants(u), ys, (%wants.con(u, rest) : Yes(S.Nats.once(_)); once))))

# LAW: with these owners, lanes that stay in what the state gives them never race. The notes are those of the state as they are
def apart(+tss: List<&2, T.Touches()>, +n: Nat, +two: Nat, +b: Bool, +w: U32, +code: Nat, +arr: Nat, +y: Rt.Layout, +m: List<&2, Nt.Wd>, +shown: List<&2, Gc.Spot>, +notes: List<&2, Gc.Spot>, +ss: List<&2, S.Lane>, +x: Lanes,
  h: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), in: Zo.All.inside(tss, D.Lanes(n, 0n, Cu.Dealt(Dd.Cuts(two, b, w, code, arr, Ld.Places(y, shown, Notes(notes, x, b), ss)))))) -> Or.Apart(tss):
  Ld.apart(tss, n, two, b, w, code, arr, y, m, shown, Notes(notes, x, b), ss, full(notes, x, b), (%Equal.sym(List<&2, Gc.Spot>, Dd.Spots(Notes(notes, x, b)), notes, spots(notes, x, b)) : S.Cells.fine(y, S.Cells{m, shown, _, ss}); h), in)
