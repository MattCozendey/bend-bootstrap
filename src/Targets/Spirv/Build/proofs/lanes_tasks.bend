# What a task of the lanes does keeps what it stands for: the statements
# =====================================================================
#
# The proofs: _ways and _above (Flow), _entries, _steps, _waits, _gets and _said. lanes_shown.bend shows that the premises can hold.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_then.bend as Th
import ../../../../Compiler/Select/proofs/lanes_flag.bend as Fg
import ./lanes_state.bend as T

# How a task goes on
# ------------------

# i steps inside of one block, from the start of the call c to the state u, which makes the call d
def Hop(+bs: T.Blocks(), +i: Nat, +u: Fl.State, +c: Ss.Call, +d: Ss.Call) -> Type:
  Fg.Goes(i, bs, Ss.Call.step(bs, c), u) & Th.Ends.in(u, d) & {Fl.State.step(bs, u) == Ss.Call.step(bs, d) : Fl.Step}

# the frames that wait while the block of c runs
def Call.rest(+bs: T.Blocks(), +c: Ss.Call) -> T.Frames():
  Ss.Step.frames(Ss.Call.step(bs, c))

# the entry waits among the frames fs or below them
def Entry.low(+fs: T.Frames(), e: T.Entry) -> Type:
  match e:
    case T.Entry{_, _, T.Phase.self{r}, gs}:
      T.On(fs, Nc.Beside.frames(r, gs))
    case T.Entry{_, o, _, gs}:
      T.On(fs, Con{T.Offer.frame(o), gs})
    case T.Entry.closed{f, gs}:
      T.On(fs, Con{f, gs})

def Entries.low(es: List<&2, T.Entry>, +fs: T.Frames()) -> Type:
  match es:
    case Nil{}:
      Unit
    case Con{e, rest}:
      Entry.low(fs, e) & Entries.low(rest, fs)

# the work for an offer enters its frame now, and its code comes to the call beside; or its value does not come back in this block
def Own.low(+bs: T.Blocks(), own: Maybe<&2, T.Own>, +c: Ss.Call) -> Type:
  match own:
    case None{}:
      Unit
    case Some{T.Own{_, +o, +fs}}:
      Either<Gc.And(T.Offer.comes(bs, o), {c == T.Offer.enter(o, fs) : Ss.Call}), T.On(Call.rest(bs, c), Nc.Beside.frames(T.Offer.beside(o), fs))>

# the program is wrong, or the call beside is
def Task.wrong(+bs: T.Blocks(), +s: Fl.Step, own: Maybe<&2, T.Own>) -> Type:
  match own:
    case None{}:
      T.Comes(bs, s, Fl.Step.wrong{})
    case Some{T.Own{_, +o, +fs}}:
      T.Comes(bs, T.Beside.go(T.Offer.beside(o), fs), Fl.Step.wrong{})

def Phase.is_self(p: T.Phase) -> Bool:
  match p:
    case T.Phase.self{_}:
      True{}
    case _:
      False{}

def Hand.is_away(h: T.Hand) -> Bool:
  match h:
    case T.Hand.runs{_}:
      False{}
    case _:
      True{}

# Statements
# ----------

# A CALL GOES ON BY FLOW
def Goes.on() -> Type:
  @+bs: T.Blocks() -> @+s: Fl.Step -> @+own: Maybe<&2, T.Own> -> @+l: Nat -> @+c: Ss.Call -> @+d: Ss.Call -> @+es: List<&2, T.Entry> -> @+i: Nat -> @+u: Fl.State ->
    T.Task.fine(bs, s, T.Task{own, T.Hand.runs{l}, T.Point.call{c}, es}) -> Hop(bs, i, u, c, d) -> T.Call.suits(bs, d) -> Own.low(bs, own, c) -> Entries.low(es, Call.rest(bs, c)) ->
      T.Task.fine(bs, s, T.Task.with(T.Task{own, T.Hand.runs{l}, T.Point.call{c}, es}, T.Hand.runs{l}, T.Point.call{d}, es))

# all entries but the last one are low when a value comes back to the frame of the last one
def Low.first() -> Type:
  @+bs: T.Blocks() -> @+s: Fl.Step -> @+n: Nat -> @+x: Fl.Val -> @+f: Fl.Frame -> @+fs: T.Frames() -> @+es: List<&2, T.Entry> -> @+e: T.Entry ->
    T.Entries.fine(List.append(&2, T.Entry, es, [e]), bs, s, T.Point.call{Ss.Give.call(x, Con{f, fs})}, n) -> Entries.low(es, fs)

# FEWER ENTRIES: each list of offers without some of them is fine too
def Less.fine() -> Type:
  @+bs: T.Blocks() -> @+s: Fl.Step -> @+p: T.Point -> @+n: Nat -> @+es: List<&2, T.Entry> -> @+id: Nat -> T.Entries.fine(es, bs, s, p, n) -> T.Entries.fine(T.Entries.less(es, id), bs, s, p, n)

# THE FRAME OF AN OFFER WITH A CALL BESIDE GOT ITS VALUE. In the same block the task comes to the call beside, which is r, and makes the call d there. So it may wait for this call
def Waits.fine() -> Type:
  @+bs: T.Blocks() -> @+s: Fl.Step -> @+own: Maybe<&2, T.Own> -> @+l: Nat -> @+x: Fl.Val -> @+fs: T.Frames() -> @+es: List<&2, T.Entry> -> @+id: Nat -> @+o: T.Offer -> @+p: T.Phase -> @+i: Nat -> @+u: Fl.State -> @+d: Ss.Call -> @+h: T.Hand ->
    {Phase.is_self(p) == False{} : Bool} -> {Hand.is_away(h) == True{} : Bool} -> T.Offer.comes(bs, o) ->
    T.Task.fine(bs, s, T.Task{own, T.Hand.runs{l}, T.Point.call{Ss.Give.call(x, Con{T.Offer.frame(o), fs})}, List.append(&2, T.Entry, es, [T.Entry{id, o, p, fs}])}) ->
    Hop(bs, i, u, Ss.Give.call(x, Con{T.Offer.frame(o), fs}), d) -> T.Call.suits(bs, d) ->
      Either<Task.wrong(bs, s, own), Sigma<Nc.Beside, r =>
        T.Task.fine(bs, s, T.Task.waits(T.Task{own, T.Hand.runs{l}, T.Point.call{Ss.Give.call(x, Con{T.Offer.frame(o), fs})}, List.append(&2, T.Entry, es, [T.Entry{id, o, p, fs}])}, id, o, r, fs, h)) &
          T.Comes.above(bs, T.Beside.go(r, fs), Ss.Call.step(bs, d), Nc.Beside.frames(r, fs)) & T.On(T.Call.frames(d), Nc.Beside.frames(r, fs)) &
            Sigma<Nat, k => {Nc.Frame.beside(k, bs, [0n], T.Offer.frame(o), x) == Some{r} : Maybe<&2, Nc.Beside>}>>>

# THE VALUE IS THERE, for a lane that waited, or for the one that worked for the offer
def Gets.fine() -> Type:
  @+bs: T.Blocks() -> @+s: Fl.Step -> @+own: Maybe<&2, T.Own> -> @+h: T.Hand -> @+id: Nat -> @+o: T.Offer -> @+r: Nc.Beside -> @+fs: T.Frames() -> @+es: List<&2, T.Entry> -> @+l: Nat -> @+y: Fl.Val ->
    T.Task.fine(bs, s, T.Task{own, h, T.Point.waits{id, o, r, fs}, es}) -> T.Said.one(bs, o, y) ->
      Either<Task.wrong(bs, s, own), T.Task.fine(bs, s, T.Task.gets(T.Task{own, h, T.Point.waits{id, o, r, fs}, es}, T.Hand.runs{l}, y))>

# THE FIRST LANE RUNS THE CALL BESIDE ITSELF, and is at the call d in it
def Alone.fine() -> Type:
  @+bs: T.Blocks() -> @+s: Fl.Step -> @+own: Maybe<&2, T.Own> -> @+h: T.Hand -> @+id: Nat -> @+o: T.Offer -> @+r: Nc.Beside -> @+fs: T.Frames() -> @+es: List<&2, T.Entry> -> @+d: Ss.Call ->
    T.Task.fine(bs, s, T.Task{own, h, T.Point.waits{id, o, r, fs}, es}) -> T.Call.suits(bs, d) ->
    T.Comes.above(bs, T.Beside.go(r, fs), Ss.Call.step(bs, d), Nc.Beside.frames(r, fs)) -> T.On(T.Call.frames(d), Nc.Beside.frames(r, fs)) ->
      T.Task.fine(bs, s, T.Task.with(T.Task.alone(T.Task{own, h, T.Point.waits{id, o, r, fs}, es}), T.Hand.runs{0n}, T.Point.call{d}, List.append(&2, T.Entry, es, [T.Entry{id, o, T.Phase.self{r}, fs}])))

# A NEW TASK, for an offer of the task t
def New.fine() -> Type:
  @+bs: T.Blocks() -> @+s: Fl.Step -> @+own: Maybe<&2, T.Own> -> @+h: T.Hand -> @+q: T.Point -> @+es: List<&2, T.Entry> -> @+more: List<&2, T.Entry> -> @+id: Nat -> @+o: T.Offer -> @+p: T.Phase -> @+fs: T.Frames() -> @+l: Nat ->
    {Phase.is_self(p) == False{} : Bool} -> T.Task.fine(bs, s, T.Task{own, h, q, List.append(&2, T.Entry, es, Con{T.Entry{id, o, p, fs}, more})}) -> T.Task.fine(bs, s, T.Task.new(id, o, fs, l))

# THE VALUE OF THE OWN WORK: the task is about to give y to the frame of the call beside
def Said.fine() -> Type:
  @+bs: T.Blocks() -> @+s: Fl.Step -> @+id: Nat -> @+o: T.Offer -> @+fs: T.Frames() -> @+l: Nat -> @+y: Fl.Val -> @+es: List<&2, T.Entry> ->
    T.Comes.above(bs, T.Beside.go(T.Offer.beside(o), fs), Ss.Call.step(bs, Ss.Give.call(y, Nc.Beside.frames(T.Offer.beside(o), fs))), Nc.Beside.frames(T.Offer.beside(o), fs)) ->
    T.Task.fine(bs, s, T.Task{Some{T.Own{id, o, fs}}, T.Hand.runs{l}, T.Point.call{Ss.Give.call(y, Nc.Beside.frames(T.Offer.beside(o), fs))}, es}) ->
      Either<Task.wrong(bs, s, Some{T.Own{id, o, fs}}), T.Said.one(bs, o, y)>

# A STOP keeps the task of the program, and the way back starts it again
def Stop.fine() -> Type:
  @+bs: T.Blocks() -> @+s: Fl.Step -> @+t: T.Task -> T.Task.fine(bs, s, t) -> T.Task.fine(bs, s, T.Task.stop(t))

def Back.fine() -> Type:
  @+bs: T.Blocks() -> @+s: Fl.Step -> @+c: Ss.Call -> T.Check.comes(bs, s, Some{c}) -> T.Task.fine(bs, s, T.Task{None{}, T.Hand.runs{0n}, T.Point.call{c}, Nil{}})
