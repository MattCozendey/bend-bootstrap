# What a task of the lanes does keeps what it stands for: the statements
# =====================================================================
#
# UNFINISHED: definitions and statements; lanes_tasks_*.bend will have the proofs.
#
# The definitions here are those of ./lanes_state.bend with the same names, changed where a proof cannot give them, or where they do not say
# enough to go on. Each change says why.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/lanes_flag.bend as Fg
import ./lanes_state.bend as T

# What a task stands for
# ----------------------

# Flow comes from s to t, and takes none of the frames fs before its last step. The last one may take them: the call of Rt.eval with a function on
# the frames fs gives this function to them in its first step, and a helper is at this call for some turns
def Comes.above(+bs: T.Blocks(), +s: Fl.Step, +t: Fl.Step, +fs: T.Frames()) -> Type:
  Sigma<Nat, n => {Fl.State.run(n, bs, s) == t : Fl.Step} & Ss.Above(Nat.sub(n, 1n), bs, s, fs)>

# The frames that are there until the task goes on. A task that waits goes on with the frame of the call beside, so it has only those below
def Point.stay(p: T.Point) -> T.Frames():
  match p:
    case T.Point.call{c}:
      T.Call.frames(c)
    case T.Point.waits{_, _, _, fs}:
      fs

def Beside.go(+r: Nc.Beside, +fs: T.Frames()) -> Fl.Step:
  Nc.Beside.start(r, Nc.Beside.values(r), Nc.Beside.frames(r, fs))

# The offer of the own work is one: without this nothing is known of the way from its frame to the call beside
def Task.comes(+bs: T.Blocks(), +s: Fl.Step, own: Maybe<&2, T.Own>, +p: T.Point) -> Type:
  match own:
    case None{}:
      T.Comes(bs, s, T.Point.step(bs, p))
    case Some{T.Own{_, +o, +fs}}:
      +b = T.Offer.beside(o)
      +gs = Nc.Beside.frames(b, fs)
      T.Offer.fine(bs, o) & Either<{p == T.Point.call{T.Offer.enter(o, fs)} : T.Point}, Comes.above(bs, Beside.go(b, fs), T.Point.step(bs, p), gs) & T.On(Point.stay(p), gs)>

def Entry.fine(+bs: T.Blocks(), +s: Fl.Step, +p: T.Point, e: T.Entry) -> Type:
  match e:
    case T.Entry{_, +o, T.Phase.self{+r}, +fs}:
      +gs = Nc.Beside.frames(r, fs)
      T.Offer.fine(bs, o) & Nc.Beside.is_like(T.Offer.beside(o), r) & T.Comes(bs, s, Beside.go(r, fs)) & Comes.above(bs, Beside.go(r, fs), T.Point.step(bs, p), gs) & T.On(Point.stay(p), gs)
    case T.Entry.closed{+f, +fs}:
      T.On(Point.stay(p), Con{f, fs})
    case T.Entry{_, +o, _, +fs}:
      T.Offer.fine(bs, o) & T.On(Point.stay(p), Con{T.Offer.frame(o), fs})

# How many frames the next entry has below its own, at least: for a call that the task runs itself also those that wait for it. Else an entry could be
# one of the frames between, and a value could come back past the call
def Entry.depth(e: T.Entry) -> Nat:
  match e:
    case T.Entry{_, _, T.Phase.self{r}, fs}:
      List.length(&2, Fl.Frame, Nc.Beside.frames(r, fs))
    case T.Entry{_, _, _, fs}:
      1n+List.length(&2, Fl.Frame, fs)
    case T.Entry.closed{_, fs}:
      1n+List.length(&2, Fl.Frame, fs)

def Entries.fine(es: List<&2, T.Entry>, +bs: T.Blocks(), +s: Fl.Step, +p: T.Point, +n: Nat) -> Type:
  match es:
    case Nil{}:
      Unit
    case Con{+e, rest}:
      {Nat.is_le(n, List.length(&2, Fl.Frame, T.Entry.under(e))) == True{} : Bool} & Entry.fine(bs, s, p, e) & Entries.fine(rest, bs, s, p, Entry.depth(e))

# The frames of a task that waits are good: it goes on with them, and others get offers of them
def Point.suits(+bs: T.Blocks(), p: T.Point, h: T.Hand) -> Type:
  match p h:
    case T.Point.call{+c} T.Hand.runs{_}:
      {Ss.Call.is_good(c) == True{} : Bool}
    case T.Point.waits{_, _, _, _} T.Hand.runs{_}:
      Empty
    case T.Point.waits{_, +o, +r, +fs} _:
      T.Offer.fine(bs, o) & Nc.Beside.is_like(T.Offer.beside(o), r) & {Re.Frames.are_good(Nc.Beside.frames(r, fs)) == True{} : Bool}
    case _ _:
      Empty

def Task.fine(+bs: T.Blocks(), +s: Fl.Step, t: T.Task) -> Type:
  match t:
    case T.Task{+own, h, +p, +es}:
      Task.comes(bs, s, own, p) & Point.suits(bs, p, h) & Entries.fine(es, bs, T.Task.start(bs, s, own), p, T.Own.depth(own))

# The value may be a list, as a call may give one to a frame: Flow asks only the last value of a run to be a term. That it is good is what the task that
# takes it needs
def Said.one(+bs: T.Blocks(), +o: T.Offer, +y: Fl.Val) -> Type:
  T.Offer.fine(bs, o) & Nc.Beside.gives(bs, T.Offer.beside(o), y) & {Re.Val.is_good(y, Re.Place.value{}) == True{} : Bool}

# How a task goes on
# ------------------

# i steps inside of one block, from the start of the call c to the state u, which makes the call d
def Hop(+bs: T.Blocks(), +i: Nat, +u: Fl.State, +c: Ss.Call, +d: Ss.Call) -> Type:
  Fg.Goes(i, bs, Ss.Call.step(bs, c), u) & {Ss.Tail.call(u) == Some{d} : Maybe<&2, Ss.Call>} & {Fl.State.step(bs, u) == Ss.Call.step(bs, d) : Fl.Step}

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

# the work for an offer enters its frame now, or its value does not come back in this block
def Own.low(+bs: T.Blocks(), own: Maybe<&2, T.Own>, +c: Ss.Call) -> Type:
  match own:
    case None{}:
      Unit
    case Some{T.Own{_, +o, +fs}}:
      Either<{c == T.Offer.enter(o, fs) : Ss.Call}, T.On(Call.rest(bs, c), Nc.Beside.frames(T.Offer.beside(o), fs))>

# the program is wrong, or the call beside is
def Task.wrong(+bs: T.Blocks(), +s: Fl.Step, own: Maybe<&2, T.Own>) -> Type:
  match own:
    case None{}:
      T.Comes(bs, s, Fl.Step.wrong{})
    case Some{T.Own{_, +o, +fs}}:
      T.Comes(bs, Beside.go(T.Offer.beside(o), fs), Fl.Step.wrong{})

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
    Task.fine(bs, s, T.Task{own, T.Hand.runs{l}, T.Point.call{c}, es}) -> Hop(bs, i, u, c, d) -> {Ss.Call.is_good(d) == True{} : Bool} -> Own.low(bs, own, c) -> Entries.low(es, Call.rest(bs, c)) ->
      Task.fine(bs, s, T.Task.with(T.Task{own, T.Hand.runs{l}, T.Point.call{c}, es}, T.Hand.runs{l}, T.Point.call{d}, es))

# all entries but the last one are low when a value comes back to the frame of the last one
def Low.first() -> Type:
  @+bs: T.Blocks() -> @+s: Fl.Step -> @+n: Nat -> @+x: Fl.Val -> @+f: Fl.Frame -> @+fs: T.Frames() -> @+es: List<&2, T.Entry> -> @+e: T.Entry ->
    Entries.fine(List.append(&2, T.Entry, es, [e]), bs, s, T.Point.call{Ss.Give.call(x, Con{f, fs})}, n) -> Entries.low(es, fs)

# FEWER ENTRIES: each list of offers without some of them is fine too
def Less.fine() -> Type:
  @+bs: T.Blocks() -> @+s: Fl.Step -> @+p: T.Point -> @+n: Nat -> @+es: List<&2, T.Entry> -> @+id: Nat -> Entries.fine(es, bs, s, p, n) -> Entries.fine(T.Entries.less(es, id), bs, s, p, n)

# THE FRAME OF AN OFFER GOT ITS VALUE. In the same block the task comes to the call beside, which is r, and makes the call d there. So it may wait for this call
def Waits.fine() -> Type:
  @+bs: T.Blocks() -> @+s: Fl.Step -> @+own: Maybe<&2, T.Own> -> @+l: Nat -> @+x: Fl.Val -> @+fs: T.Frames() -> @+es: List<&2, T.Entry> -> @+id: Nat -> @+o: T.Offer -> @+p: T.Phase -> @+i: Nat -> @+u: Fl.State -> @+d: Ss.Call -> @+h: T.Hand ->
    {Phase.is_self(p) == False{} : Bool} -> {Hand.is_away(h) == True{} : Bool} ->
    Task.fine(bs, s, T.Task{own, T.Hand.runs{l}, T.Point.call{Ss.Give.call(x, Con{T.Offer.frame(o), fs})}, List.append(&2, T.Entry, es, [T.Entry{id, o, p, fs}])}) ->
    Hop(bs, i, u, Ss.Give.call(x, Con{T.Offer.frame(o), fs}), d) -> {Ss.Call.is_good(d) == True{} : Bool} ->
      Either<Task.wrong(bs, s, own), Sigma<Nc.Beside, r =>
        Task.fine(bs, s, T.Task.waits(T.Task{own, T.Hand.runs{l}, T.Point.call{Ss.Give.call(x, Con{T.Offer.frame(o), fs})}, List.append(&2, T.Entry, es, [T.Entry{id, o, p, fs}])}, id, o, r, fs, h)) &
          Comes.above(bs, Beside.go(r, fs), Ss.Call.step(bs, d), Nc.Beside.frames(r, fs)) & T.On(T.Call.frames(d), Nc.Beside.frames(r, fs))>>

# THE VALUE IS THERE, for a lane that waited, or for the one that worked for the offer
def Gets.fine() -> Type:
  @+bs: T.Blocks() -> @+s: Fl.Step -> @+own: Maybe<&2, T.Own> -> @+h: T.Hand -> @+id: Nat -> @+o: T.Offer -> @+r: Nc.Beside -> @+fs: T.Frames() -> @+es: List<&2, T.Entry> -> @+l: Nat -> @+y: Fl.Val ->
    Task.fine(bs, s, T.Task{own, h, T.Point.waits{id, o, r, fs}, es}) -> Said.one(bs, o, y) ->
      Either<Task.wrong(bs, s, own), Task.fine(bs, s, T.Task.gets(T.Task{own, h, T.Point.waits{id, o, r, fs}, es}, T.Hand.runs{l}, y))>

# THE FIRST LANE RUNS THE CALL BESIDE ITSELF, and is at the call d in it
def Alone.fine() -> Type:
  @+bs: T.Blocks() -> @+s: Fl.Step -> @+own: Maybe<&2, T.Own> -> @+h: T.Hand -> @+id: Nat -> @+o: T.Offer -> @+r: Nc.Beside -> @+fs: T.Frames() -> @+es: List<&2, T.Entry> -> @+d: Ss.Call ->
    Task.fine(bs, s, T.Task{own, h, T.Point.waits{id, o, r, fs}, es}) -> {Ss.Call.is_good(d) == True{} : Bool} ->
    Comes.above(bs, Beside.go(r, fs), Ss.Call.step(bs, d), Nc.Beside.frames(r, fs)) -> T.On(T.Call.frames(d), Nc.Beside.frames(r, fs)) ->
      Task.fine(bs, s, T.Task.with(T.Task.alone(T.Task{own, h, T.Point.waits{id, o, r, fs}, es}), T.Hand.runs{0n}, T.Point.call{d}, List.append(&2, T.Entry, es, [T.Entry{id, o, T.Phase.self{r}, fs}])))

# A NEW TASK, for an offer of the task t
def New.fine() -> Type:
  @+bs: T.Blocks() -> @+s: Fl.Step -> @+own: Maybe<&2, T.Own> -> @+h: T.Hand -> @+q: T.Point -> @+es: List<&2, T.Entry> -> @+more: List<&2, T.Entry> -> @+id: Nat -> @+o: T.Offer -> @+p: T.Phase -> @+fs: T.Frames() -> @+l: Nat ->
    {Phase.is_self(p) == False{} : Bool} -> Task.fine(bs, s, T.Task{own, h, q, List.append(&2, T.Entry, es, Con{T.Entry{id, o, p, fs}, more})}) -> Task.fine(bs, s, T.Task.new(id, o, fs, l))

# THE VALUE OF THE OWN WORK: the task is about to give y to the frame of the call beside
def Said.fine() -> Type:
  @+bs: T.Blocks() -> @+s: Fl.Step -> @+id: Nat -> @+o: T.Offer -> @+fs: T.Frames() -> @+l: Nat -> @+y: Fl.Val -> @+es: List<&2, T.Entry> ->
    Comes.above(bs, Beside.go(T.Offer.beside(o), fs), Ss.Call.step(bs, Ss.Give.call(y, Nc.Beside.frames(T.Offer.beside(o), fs))), Nc.Beside.frames(T.Offer.beside(o), fs)) ->
    Task.fine(bs, s, T.Task{Some{T.Own{id, o, fs}}, T.Hand.runs{l}, T.Point.call{Ss.Give.call(y, Nc.Beside.frames(T.Offer.beside(o), fs))}, es}) ->
      Either<Task.wrong(bs, s, Some{T.Own{id, o, fs}}), Said.one(bs, o, y)>

# A STOP keeps the task of the program, and the way back starts it again
def Stop.fine() -> Type:
  @+bs: T.Blocks() -> @+s: Fl.Step -> @+t: T.Task -> Task.fine(bs, s, t) -> Task.fine(bs, s, T.Task.stop(t))

def Back.fine() -> Type:
  @+bs: T.Blocks() -> @+s: Fl.Step -> @+c: Ss.Call -> T.Check.comes(bs, s, Some{c}) -> Task.fine(bs, s, T.Task{None{}, T.Hand.runs{0n}, T.Point.call{c}, Nil{}})
