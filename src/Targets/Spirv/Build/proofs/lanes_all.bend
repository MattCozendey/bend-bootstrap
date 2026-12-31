# What all tasks of the lanes do keeps what they stand for: the statements
# ========================================================================
#
# UNFINISHED: definitions and statements; lanes_all_proof.bend will have the proofs. One task alone: ./lanes_tasks.bend.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_state.bend as T
import ./lanes_tasks.bend as S

def Tasks() -> Data:
  List<&2, T.Task>

# Records
# -------
#
# Each record is of one offer: whoever speaks of the same id speaks of the same offer. Without this nothing says that a value which is there
# is the one that a task waits for.

type Name is Data:
  Name{id: Nat, o: T.Offer}

def Names() -> Data:
  List<&2, Name>

def Entries.names(es: List<&2, T.Entry>) -> Names():
  match es:
    case Nil{}:
      Nil{}
    case Con{T.Entry{id, o, _, _}, rest}:
      Con{Name{id, o}, Entries.names(rest)}
    case Con{T.Entry.closed{_, _}, rest}:
      Entries.names(rest)

def Point.names(p: T.Point) -> Names():
  match p:
    case T.Point.waits{id, o, _, _}:
      [Name{id, o}]
    case T.Point.call{_}:
      Nil{}

def Own.names(own: Maybe<&2, T.Own>) -> Names():
  match own:
    case Some{T.Own{id, o, _}}:
      [Name{id, o}]
    case None{}:
      Nil{}

def Task.names(t: T.Task) -> Names():
  match t:
    case T.Task{own, _, p, es}:
      List.append(&2, Name, Own.names(own), List.append(&2, Name, Point.names(p), Entries.names(es)))

def Tasks.names(ts: Tasks()) -> Names():
  match ts:
    case Nil{}:
      Nil{}
    case Con{t, rest}:
      List.append(&2, Name, Task.names(t), Tasks.names(rest))

def Saids.names(ss: List<&2, T.Said>) -> Names():
  match ss:
    case Nil{}:
      Nil{}
    case Con{T.Said{id, o, _}, rest}:
      Con{Name{id, o}, Saids.names(rest)}

# n is in the list
def Has(xs: Names(), +n: Name) -> Data:
  match xs:
    case Nil{}:
      Empty
    case Con{x, rest}:
      Gc.Alt({x == n : Name}, Has(rest, n))

def One(+xs: Names()) -> Type:
  @+id: Nat -> @+o: T.Offer -> @+q: T.Offer -> Has(xs, Name{id, o}) -> Has(xs, Name{id, q}) -> {o == q : T.Offer}

# All tasks
# ---------

def Tasks.fine(ts: Tasks(), +bs: T.Blocks(), +s: Fl.Step) -> Type:
  match ts:
    case Nil{}:
      Unit
    case Con{t, rest}:
      S.Task.fine(bs, s, t) & Tasks.fine(rest, bs, s)

def Saids.fine(ss: List<&2, T.Said>, +bs: T.Blocks()) -> Type:
  match ss:
    case Nil{}:
      Unit
    case Con{T.Said{_, +o, +y}, rest}:
      S.Said.one(bs, o, y) & Saids.fine(rest, bs)

def All.fine(+bs: T.Blocks(), +s: Fl.Step, a: T.All) -> Type:
  match a:
    case T.All{+ts, +ss, +ck}:
      Tasks.fine(ts, bs, s) & Saids.fine(ss, bs) & T.All.once(T.All{ts, ss, ck}) & One(List.append(&2, Name, Tasks.names(ts), Saids.names(ss))) & T.Check.comes(bs, s, ck)

# One task changes
# ----------------

# how often x is in the list
def Count(xs: List<&2, Nat>, +x: Nat) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{y, rest}:
      Nat.add(Bool.pick(Nat, Nat.is_eq(x, y), 1n, 0n), Count(rest, x))

def Each.few(zs: List<&2, Nat>, +xs: List<&2, Nat>, +ys: List<&2, Nat>) -> Bool:
  match zs:
    case Nil{}:
      True{}
    case Con{+z, rest}:
      Nat.is_le(Count(xs, z), Count(ys, z)) && Each.few(rest, xs, ys)

# each number is in xs at most as often as in ys
def Few(+xs: List<&2, Nat>, +ys: List<&2, Nat>) -> Data:
  {Each.few(xs, xs, ys) == True{} : Bool}

# all of xs is in ys
def All.has(xs: Names(), +ys: Names()) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{x, rest}:
      Gc.And(Has(ys, x), All.has(rest, ys))

def Task.wants(t: T.Task) -> List<&2, Nat>:
  match t:
    case T.Task{_, _, p, es}:
      List.append(&2, Nat, T.Point.ids(p), T.Entries.ids(es))

def Task.hand(t: T.Task) -> T.Hand:
  match t:
    case T.Task{_, h, _, _}:
      h

def Task.own(t: T.Task) -> Maybe<&2, T.Own>:
  match t:
    case T.Task{own, _, _, _}:
      own

# the program is run by the first lane or parked, and other work is not parked
def Hand.suits(own: Maybe<&2, T.Own>, h: T.Hand) -> Data:
  match own h:
    case None{} T.Hand.runs{l}:
      {l == 0n : Nat}
    case None{} T.Hand.parks{}:
      Unit
    case None{} _:
      Empty
    case Some{_} T.Hand.parks{}:
      Empty
    case Some{_} _:
      Unit

# u is what became of the task t: it wants no more than t, and speaks of the same offers
def Keeps(+t: T.Task, +u: T.Task) -> Data:
  Gc.And({Task.own(u) == Task.own(t) : Maybe<&2, T.Own>}, Gc.And(Hand.suits(Task.own(u), Task.hand(u)), Gc.And(Few(Task.wants(u), Task.wants(t)), All.has(Task.names(u), Task.names(t)))))

# and it has no other lane
def Becomes(+t: T.Task, +u: T.Task) -> Data:
  Gc.And(Keeps(t, u), Few(T.Hand.lane(Task.hand(u)), T.Hand.lane(Task.hand(t))))

def Tasks.at(xs: Tasks(), t: T.Task, ys: Tasks()) -> Tasks():
  List.append(&2, T.Task, xs, Con{t, ys})

# Statements
# ----------

# A TASK GOES ON: with lanes_tasks.bend for a call that goes on by Flow, for a task that waits, that gets a value or that runs the call beside itself
def Swap.fine() -> Type:
  @+bs: T.Blocks() -> @+s: Fl.Step -> @+xs: Tasks() -> @+t: T.Task -> @+u: T.Task -> @+ys: Tasks() -> @+ss: List<&2, T.Said> -> @+ck: Maybe<&2, Ss.Call> ->
    All.fine(bs, s, T.All{Tasks.at(xs, t, ys), ss, ck}) -> Becomes(t, u) -> S.Task.fine(bs, s, u) -> All.fine(bs, s, T.All{Tasks.at(xs, u, ys), ss, ck})

# A LANE TAKES THE TASK that somebody left: it has no other task
def Take.fine() -> Type:
  @+bs: T.Blocks() -> @+s: Fl.Step -> @+xs: Tasks() -> @+t: T.Task -> @+u: T.Task -> @+ys: Tasks() -> @+ss: List<&2, T.Said> -> @+ck: Maybe<&2, Ss.Call> -> @+l: Nat ->
    All.fine(bs, s, T.All{Tasks.at(xs, t, ys), ss, ck}) -> Keeps(t, u) -> {Task.hand(u) == T.Hand.runs{l} : T.Hand} -> {Count(T.Tasks.lanes(Tasks.at(xs, t, ys)), l) == 0n : Nat} -> S.Task.fine(bs, s, u) ->
      All.fine(bs, s, T.All{Tasks.at(xs, u, ys), ss, ck})

def Names.ids(xs: Names()) -> List<&2, Nat>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{Name{id, _}, rest}:
      Con{id, Names.ids(rest)}

# A TASK MAKES AN OFFER, with a record that nobody has
def Offer.fine() -> Type:
  @+bs: T.Blocks() -> @+s: Fl.Step -> @+xs: Tasks() -> @+own: Maybe<&2, T.Own> -> @+h: T.Hand -> @+p: T.Point -> @+es: List<&2, T.Entry> -> @+ys: Tasks() -> @+ss: List<&2, T.Said> -> @+ck: Maybe<&2, Ss.Call> -> @+id: Nat -> @+o: T.Offer -> @+q: T.Phase -> @+fs: T.Frames() ->
    All.fine(bs, s, T.All{Tasks.at(xs, T.Task{own, h, p, es}, ys), ss, ck}) -> {Count(Names.ids(List.append(&2, Name, Tasks.names(Tasks.at(xs, T.Task{own, h, p, es}, ys)), Saids.names(ss))), id) == 0n : Nat} ->
      S.Task.fine(bs, s, T.Task{own, h, p, List.append(&2, T.Entry, es, [T.Entry{id, o, q, fs}])}) -> All.fine(bs, s, T.All{Tasks.at(xs, T.Task{own, h, p, List.append(&2, T.Entry, es, [T.Entry{id, o, q, fs}])}, ys), ss, ck})

# WHAT IS SAID UNDER A NUMBER is of the offer that the task waits for
def Same.offer() -> Type:
  @+bs: T.Blocks() -> @+s: Fl.Step -> @+xs: Tasks() -> @+own: Maybe<&2, T.Own> -> @+h: T.Hand -> @+id: Nat -> @+o: T.Offer -> @+r: Nc.Beside -> @+fs: T.Frames() -> @+es: List<&2, T.Entry> -> @+ys: Tasks() -> @+ss: List<&2, T.Said> -> @+ck: Maybe<&2, Ss.Call> -> @+q: T.Offer ->
    All.fine(bs, s, T.All{Tasks.at(xs, T.Task{own, h, T.Point.waits{id, o, r, fs}, es}, ys), ss, ck}) -> Has(Saids.names(ss), Name{id, q}) -> {o == q : T.Offer}

# A FREE LANE TAKES AN OFFER that nobody works for and that has no value
def Add.fine() -> Type:
  @+bs: T.Blocks() -> @+s: Fl.Step -> @+t: T.Task -> @+ts: Tasks() -> @+ss: List<&2, T.Said> -> @+ck: Maybe<&2, Ss.Call> -> @+id: Nat -> @+o: T.Offer -> @+fs: T.Frames() -> @+l: Nat ->
    All.fine(bs, s, T.All{Con{t, ts}, ss, ck}) -> Has(Tasks.names(Con{t, ts}), Name{id, o}) -> S.Task.fine(bs, s, T.Task.new(id, o, fs, l)) ->
    {Count(T.Tasks.lanes(Con{t, ts}), l) == 0n : Nat} -> {Count(List.append(&2, Nat, T.Tasks.owns(Con{t, ts}), T.Said.ids(ss)), id) == 0n : Nat} ->
      All.fine(bs, s, T.All{Con{t, Con{T.Task.new(id, o, fs, l), ts}}, ss, ck})

# THE OWN WORK HAS ITS VALUE: the task is gone, and its value is there
def End.fine() -> Type:
  @+bs: T.Blocks() -> @+s: Fl.Step -> @+t: T.Task -> @+xs: Tasks() -> @+ys: Tasks() -> @+ss: List<&2, T.Said> -> @+ck: Maybe<&2, Ss.Call> -> @+id: Nat -> @+o: T.Offer -> @+fs: T.Frames() -> @+h: T.Hand -> @+p: T.Point -> @+es: List<&2, T.Entry> -> @+y: Fl.Val ->
    All.fine(bs, s, T.All{Con{t, Tasks.at(xs, T.Task{Some{T.Own{id, o, fs}}, h, p, es}, ys)}, ss, ck}) -> S.Said.one(bs, o, y) ->
      All.fine(bs, s, T.All{Con{t, List.append(&2, T.Task, xs, ys)}, Con{T.Said{id, o, y}, ss}, ck})

# THE WORK OF ANOTHER ONE IS GIVEN UP
def Drop.fine() -> Type:
  @+bs: T.Blocks() -> @+s: Fl.Step -> @+t: T.Task -> @+xs: Tasks() -> @+u: T.Task -> @+ys: Tasks() -> @+ss: List<&2, T.Said> -> @+ck: Maybe<&2, Ss.Call> ->
    All.fine(bs, s, T.All{Con{t, Tasks.at(xs, u, ys)}, ss, ck}) -> All.fine(bs, s, T.All{Con{t, List.append(&2, T.Task, xs, ys)}, ss, ck})

# A STOP, THE WAY BACK, and a new checkpoint
def Stop.fine() -> Type:
  @+bs: T.Blocks() -> @+s: Fl.Step -> @+a: T.All -> All.fine(bs, s, a) -> All.fine(bs, s, T.All.stop(a))

def Back.fine() -> Type:
  @+bs: T.Blocks() -> @+s: Fl.Step -> @+a: T.All -> All.fine(bs, s, a) -> All.fine(bs, s, T.All.back(a))

def Check.fine() -> Type:
  @+bs: T.Blocks() -> @+s: Fl.Step -> @+l: Nat -> @+c: Ss.Call -> @+es: List<&2, T.Entry> -> @+ts: Tasks() -> @+ss: List<&2, T.Said> -> @+ck: Maybe<&2, Ss.Call> ->
    All.fine(bs, s, T.All{Con{T.Task{None{}, T.Hand.runs{l}, T.Point.call{c}, es}, ts}, ss, ck}) -> All.fine(bs, s, T.All{Con{T.Task{None{}, T.Hand.runs{l}, T.Point.call{c}, es}, ts}, ss, Some{c}})
