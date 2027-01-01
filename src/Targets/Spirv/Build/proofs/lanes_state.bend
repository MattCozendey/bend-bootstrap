# The state of many lanes, and what it stands for
# ===============================================
#
# UNFINISHED: definitions only. handover/stop/lemmas.txt has the list of what is to be proven.
#
# This is the state BETWEEN two dispatches. It has three layers.
#   Tasks   what the lanes do together, as runs of the source program in Flow. No lane, word or address counts here.
#   Cells   where the values are: each lane has its own room, and there are cells that are shown, which nobody changes.
#   Words   which words of the buffers say all this. The hands of a word: who may write it in the next dispatch.
#
# The parts of a dispatch that no lane can see from another one are in ../../Machine/proofs/together.bend: no two lanes touch
# one word that one of them writes, so there is no atomic operation at all. A lane reads what the others wrote in the dispatch before.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Native/proofs/value.bend as Nv
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/forks.bend as Fk
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as Ar
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/shader.bend as S
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/cells.bend as Ce
import ../../../../Compiler/Native/proofs/view.bend as Vi
import ../../Link/proofs/frames.bend as Fr
import ./lanes_sizes.bend as Z

def Blocks() -> Data:
  List<&2, Fl.Block>

def Frames() -> Data:
  List<&2, Fl.Frame>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# Tasks
# -----
#
# An offer is a frame f that waits for the value of a call, and the call b beside that one, as the code of f finds it with a hole
# in place of the value. a_fork_needs_both_calls of ../../../../Compiler/Native/calls.bend says all that an offer needs: the program comes to b for each
# value of the call, b does the same whatever is in the hole and below its frame g, and with its value the program goes on from g.

type Offer is Data:
  Offer{f: Fl.Frame, b: Nc.Beside}

def Offer.beside(o: Offer) -> Nc.Beside:
  match o:
    case Offer{_, b}:
      b

def Offer.frame(o: Offer) -> Fl.Frame:
  match o:
    case Offer{f, _}:
      f

# the code of f comes to the call b
def Offer.comes(+bs: Blocks(), o: Offer) -> Data:
  match o:
    case Offer{+f, +b}:
      Hp.Ex(Nat, k => {Nc.Frame.beside(k, bs, [0n], f, Fl.Val.opq{}) == Some{b} : Maybe<&2, Nc.Beside>})

# what stands in the place of b when there is no call beside. It has one frame more than f, so nothing that waits is taken for it
def Offer.none(+f: Fl.Frame) -> Nc.Beside:
  Nc.Beside{Fl.Code.stuck{}, Fl.Val.opq{}, Nil{}, f, Nil{}, [f]}

# A BLANK OFFER: the compiler sets the flag for the whole block of f, and with the values of f this block comes to no call beside. The machine makes an offer of it all the same, and
# who takes it gives it up at the end of the block (Quiet.choice and Gives.up of ./lanes_quiet_choice.bend)
def Offer.blank(+bs: Blocks(), o: Offer) -> Data:
  match o:
    case Offer{Fl.Frame{+g, +vs}, +b}:
      Gc.And({b == Offer.none(Fl.Frame{g, vs}) : Nc.Beside}, Hp.Ex(Fl.Block, a => Gc.And({Fl.Block.find(bs, g) == Some{a} : Maybe<&2, Fl.Block>}, Gc.And(Yes(Fk.Block.is_quiet(a)),
        {Nc.Frame.beside(Z.Block.size(a), bs, [0n], Fl.Frame{g, vs}, Fl.Val.opq{}) == None{} : Maybe<&2, Nc.Beside>}))))

# ./lanes_blank.bend says what a blank offer cannot be
def Offer.fine(+bs: Blocks(), +o: Offer) -> Data:
  Gc.Alt(Offer.comes(bs, o), Offer.blank(bs, o))

# An offer that a task made, at the frame f of the offer on the frames fs. id: the place of its record, which no other offer has.
type Phase is Data:
  # nobody has it, or another lane has it, and this task runs the call that f waits for
  Phase.open{}
  Phase.given{}
  # this task runs the call beside itself, which is r with the value that came to f. Only the first lane does this
  Phase.self{r: Nc.Beside}

type Entry is Data:
  Entry{id: Nat, o: Offer, p: Phase, fs: Frames()}
  # a frame f on the frames fs that waits, and is no offer: after a stop, its call beside may run already. It has no record
  Entry.closed{f: Fl.Frame, fs: Frames()}

# where a task is
type Point is Data:
  # it makes the call c
  Point.call{c: Ss.Call}
  # it is at the start of the call r, on the frames of r and fs, and somebody else has this call, as the offer id: it goes on with its value
  Point.waits{id: Nat, o: Offer, r: Nc.Beside, fs: Frames()}

def Point.step(+bs: Blocks(), p: Point) -> Fl.Step:
  match p:
    case Point.call{c}:
      Ss.Call.step(bs, c)
    case Point.waits{_, _, +r, fs}:
      Nc.Beside.start(r, Nc.Beside.values(r), Nc.Beside.frames(r, fs))

# The frames of a call, where the frame that gets a value right now counts too
def Call.frames(c: Ss.Call) -> Frames():
  match c:
    case Ss.Call.done{_}:
      Nil{}
    case Ss.Call.block{f, Fl.Way.frame{}, Fl.Val.con{_, vs}, fs}:
      Con{Fl.Frame{f, vs}, fs}
    case Ss.Call.block{_, _, _, fs}:
      fs
    case Ss.Call.eval{_, fs}:
      fs
    case Ss.Call.apply{_, _, _, fs}:
      fs
    case Ss.Call.call{_, _, _, _, fs}:
      fs

def Point.frames(p: Point) -> Frames():
  match p:
    case Point.call{c}:
      Call.frames(c)
    case Point.waits{_, _, r, fs}:
      Nc.Beside.frames(r, fs)

# who has a task
type Hand is Data:
  # the lane l runs it
  Hand.runs{l: Nat}
  # the first lane has parked it, and does other work
  Hand.parks{}
  # the lane l said in the last dispatch that it leaves the task. It still goes on when the result is there now
  Hand.leaves{l: Nat}
  # nobody: the lane that has the value goes on with it
  Hand.left{}

# What a task is for: nothing is the program itself. Else the call beside of the offer o, whose record is id, on the frames fs below its frame
type Own is Data:
  Own{id: Nat, o: Offer, fs: Frames()}

# es: its offers, from the outer one on
type Task is Data:
  Task{own: Maybe<&2, Own>, h: Hand, p: Point, es: List<&2, Entry>}

# the offer id has the value y
type Said is Data:
  Said{id: Nat, o: Offer, y: Fl.Val}

# ts: the first one is that of the program. ck: the checkpoint, when there is one: a call that the program made before
type All is Data:
  All{ts: List<&2, Task>, ss: List<&2, Said>, ck: Maybe<&2, Ss.Call>}

# What a task stands for
# ----------------------

# Flow comes from the step s to the step t
def Comes(+bs: Blocks(), +s: Fl.Step, +t: Fl.Step) -> Type:
  Sigma<Nat, n => {Fl.State.run(n, bs, s) == t : Fl.Step}>

# and takes none of the frames fs before its last step. The last one may take them: the call of Rt.eval with a function on the frames fs gives this
# function to them in its first step, and a helper is at this call for some turns
def Comes.above(+bs: Blocks(), +s: Fl.Step, +t: Fl.Step, +fs: Frames()) -> Type:
  Sigma<Nat, n => {Fl.State.run(n, bs, s) == t : Fl.Step} & Ss.Above(Nat.sub(n, 1n), bs, s, fs)>

# js are some frames on the frames fs
def On(+js: Frames(), +fs: Frames()) -> Type:
  Sigma<Frames(), us => {js == List.append(&2, Fl.Frame, us, fs) : Frames()}>

# the call that enters the frame of the offer o with a hole
def Offer.enter(o: Offer, fs: Frames()) -> Ss.Call:
  match o:
    case Offer{f, _}:
      Ss.Give.call(Fl.Val.opq{}, Con{f, fs})

# the frames that are there until the task goes on. A task that waits goes on with the frame of the call beside, so it has only those below
def Point.stay(p: Point) -> Frames():
  match p:
    case Point.call{c}:
      Call.frames(c)
    case Point.waits{_, _, _, fs}:
      fs

def Beside.go(+r: Nc.Beside, +fs: Frames()) -> Fl.Step:
  Nc.Beside.start(r, Nc.Beside.values(r), Nc.Beside.frames(r, fs))

# The program came to the point p from its start s. Work for an offer enters its frame with a hole, or runs its call beside,
# on frames that it never takes: so its value is that of the call, whatever is below. The work for a blank offer only enters its frame
def Task.comes(+bs: Blocks(), +s: Fl.Step, own: Maybe<&2, Own>, +p: Point) -> Type:
  match own:
    case None{}:
      Comes(bs, s, Point.step(bs, p))
    case Some{Own{_, +o, +fs}}:
      +b = Offer.beside(o)
      +gs = Nc.Beside.frames(b, fs)
      Either<Gc.And(Offer.blank(bs, o), {p == Point.call{Offer.enter(o, fs)} : Point}), Offer.comes(bs, o) & Either<{p == Point.call{Offer.enter(o, fs)} : Point}, Comes.above(bs, Beside.go(b, fs), Point.step(bs, p), gs) & On(Point.stay(p), gs)>>

# where a task starts
def Task.start(+bs: Blocks(), s: Fl.Step, own: Maybe<&2, Own>) -> Fl.Step:
  match own:
    case None{}:
      s
    case Some{Own{_, o, fs}}:
      Ss.Call.step(bs, Offer.enter(o, fs))

# The offer e of a task that started at s and is at p: its frame still waits; or the task runs the call beside, after the program
# came to it with the value for f. So a value of the offer is the value that this call will have
def Entry.fine(+bs: Blocks(), +s: Fl.Step, +p: Point, e: Entry) -> Type:
  match e:
    case Entry{_, +o, Phase.self{+r}, +fs}:
      +gs = Nc.Beside.frames(r, fs)
      Offer.comes(bs, o) & Nc.Beside.is_like(Offer.beside(o), r) & Comes(bs, s, Beside.go(r, fs)) & Comes.above(bs, Beside.go(r, fs), Point.step(bs, p), gs) & On(Point.stay(p), gs)
    case Entry.closed{+f, +fs}:
      On(Point.stay(p), Con{f, fs})
    case Entry{_, +o, _, +fs}:
      Offer.fine(bs, o) & On(Point.stay(p), Con{Offer.frame(o), fs})

def Entry.under(e: Entry) -> Frames():
  match e:
    case Entry.closed{_, fs}:
      fs
    case Entry{_, _, _, fs}:
      fs

# How many frames the next entry has below its own, at least: for a call that the task runs itself also those that wait for it. Else an entry could be
# one of the frames between, and a value could come back past the call
def Entry.depth(e: Entry) -> Nat:
  match e:
    case Entry{_, _, Phase.self{r}, fs}:
      List.length(&2, Fl.Frame, Nc.Beside.frames(r, fs))
    case Entry{_, _, _, fs}:
      1n+List.length(&2, Fl.Frame, fs)
    case Entry.closed{_, fs}:
      1n+List.length(&2, Fl.Frame, fs)

# from the outer one on
def Entries.fine(es: List<&2, Entry>, +bs: Blocks(), +s: Fl.Step, +p: Point, +n: Nat) -> Type:
  match es:
    case Nil{}:
      Unit
    case Con{+e, rest}:
      {Nat.is_le(n, List.length(&2, Fl.Frame, Entry.under(e))) == True{} : Bool} & Entry.fine(bs, s, p, e) & Entries.fine(rest, bs, s, p, Entry.depth(e))

def Own.depth(own: Maybe<&2, Own>) -> Nat:
  match own:
    case None{}:
      0n
    case Some{Own{_, o, fs}}:
      List.length(&2, Fl.Frame, Nc.Beside.frames(Offer.beside(o), fs))

# Flow stops at s with no value
def Is.stuck(s: Fl.Step) -> Bool:
  match s:
    case Fl.Step.stuck{}:
      True{}
    case _:
      False{}

# THERE: the function of the call c takes as many words as c has. Flow is stuck where a function gets its argument in the other way (Fl.Way.fun), and its code in Native takes another number of words: the jump stops with a 6, so no lane is at such a call.
# A call of the runtime has always its function
def There(+bs: Blocks(), c: Ss.Call) -> Data:
  match c:
    case Ss.Call.block{+f, +w, +vs, +fs}:
      {Is.stuck(Ss.Call.step(bs, Ss.Call.block{f, w, vs, fs})) == False{} : Bool}
    case _:
      Unit

# a lane can be at the call c: its values and its frames are good, and its function is there
def Call.suits(+bs: Blocks(), +c: Ss.Call) -> Data:
  Gc.And({Ss.Call.is_good(c) == True{} : Bool}, There(bs, c))

# The frames of a task that waits are good: it goes on with them, and others get offers of them
def Point.suits(+bs: Blocks(), p: Point, h: Hand) -> Type:
  match p h:
    case Point.call{+c} Hand.runs{_}:
      Call.suits(bs, c)
    case Point.waits{_, _, _, _} Hand.runs{_}:
      Empty
    case Point.waits{_, +o, +r, +fs} _:
      Offer.comes(bs, o) & Nc.Beside.is_like(Offer.beside(o), r) & {Re.Frames.are_good(Nc.Beside.frames(r, fs)) == True{} : Bool}
    case _ _:
      Empty

def Task.fine(+bs: Blocks(), +s: Fl.Step, t: Task) -> Type:
  match t:
    case Task{+own, h, +p, +es}:
      Task.comes(bs, s, own, p) & Point.suits(bs, p, h) & Entries.fine(es, bs, Task.start(bs, s, own), p, Own.depth(own))

def Tasks.fine(ts: List<&2, Task>, +bs: Blocks(), +s: Fl.Step) -> Type:
  match ts:
    case Nil{}:
      Unit
    case Con{t, rest}:
      Task.fine(bs, s, t) & Tasks.fine(rest, bs, s)

# The value may be a list, as a call may give one to a frame: Flow asks only the last value of a run to be a term. That it is good is what the task that
# takes it needs
def Frame.env(f: Fl.Frame) -> Fl.Val:
  match f:
    case Fl.Frame{_, vs}:
      vs

def Beside.frame(r: Nc.Beside) -> Fl.Frame:
  match r:
    case Nc.Beside{_, _, _, g, _, _}:
      g

# The work for o came to the value y on some frames that it never took, and its frame takes y. This is data, so the state can be used twice; that y is the value on
# all frames follows (`gives` of ./lanes_tasks_said.bend)
def Said.gives(+bs: Blocks(), +b: Nc.Beside, +y: Fl.Val) -> Data:
  Hp.Ex(Frames(), fs => Hp.Ex(Fl.Code, d => Gc.And({Fl.Step.ret(bs, y, [Beside.frame(b)]) == Fl.Step.next{Fl.State{d, Fl.Val.con{y, Frame.env(Beside.frame(b))}, Nil{}}} : Fl.Step},
    Hp.Ex(Nat, n => Gc.And({Fl.State.run(n, bs, Beside.go(b, fs)) == Fl.Step.ret(bs, y, Nc.Beside.frames(b, fs)) : Fl.Step}, Ss.Above(Nat.sub(n, 1n), bs, Beside.go(b, fs), Nc.Beside.frames(b, fs)))))))

def Said.one(+bs: Blocks(), +o: Offer, +y: Fl.Val) -> Type:
  Offer.comes(bs, o) & Said.gives(bs, Offer.beside(o), y) & {Re.Val.is_good(y, Re.Place.value{}) == True{} : Bool}

def Said.fine(ss: List<&2, Said>, +bs: Blocks()) -> Type:
  match ss:
    case Nil{}:
      Unit
    case Con{Said{_, +o, +y}, rest}:
      Said.one(bs, o, y) & Said.fine(rest, bs)

# One task has each thing
# -----------------------

def Hand.lane(h: Hand) -> List<&2, Nat>:
  match h:
    case Hand.runs{l}:
      [l]
    case Hand.leaves{l}:
      [l]
    case _:
      Nil{}

def Tasks.lanes(ts: List<&2, Task>) -> List<&2, Nat>:
  match ts:
    case Nil{}:
      Nil{}
    case Con{Task{_, h, _, _}, rest}:
      List.append(&2, Nat, Hand.lane(h), Tasks.lanes(rest))

# the offers that somebody works for, or that have a value
def Tasks.owns(ts: List<&2, Task>) -> List<&2, Nat>:
  match ts:
    case Nil{}:
      Nil{}
    case Con{Task{None{}, _, _, _}, rest}:
      Tasks.owns(rest)
    case Con{Task{Some{Own{id, _, _}}, _, _, _}, rest}:
      Con{id, Tasks.owns(rest)}

def Said.ids(ss: List<&2, Said>) -> List<&2, Nat>:
  match ss:
    case Nil{}:
      Nil{}
    case Con{Said{id, _, _}, rest}:
      Con{id, Said.ids(rest)}

def Entries.ids(es: List<&2, Entry>) -> List<&2, Nat>:
  match es:
    case Nil{}:
      Nil{}
    case Con{Entry{id, _, _, _}, rest}:
      Con{id, Entries.ids(rest)}
    case Con{Entry.closed{_, _}, rest}:
      Entries.ids(rest)

def Point.ids(p: Point) -> List<&2, Nat>:
  match p:
    case Point.waits{id, _, _, _}:
      [id]
    case _:
      Nil{}

# the offers whose value somebody still wants
def Tasks.wants(ts: List<&2, Task>) -> List<&2, Nat>:
  match ts:
    case Nil{}:
      Nil{}
    case Con{Task{_, _, p, es}, rest}:
      List.append(&2, Nat, Point.ids(p), List.append(&2, Nat, Entries.ids(es), Tasks.wants(rest)))

def Nats.has(xs: List<&2, Nat>, +x: Nat) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{y, rest}:
      Bool.or(Nat.is_eq(x, y), Nats.has(rest, x))

def Nats.once(xs: List<&2, Nat>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+x, +rest}:
      Bool.not(Nats.has(rest, x)) && Nats.once(rest)

def Tasks.lead(ts: List<&2, Task>) -> Data:
  match ts:
    case Con{Task{None{}, Hand.runs{l}, _, _}, _}:
      {l == 0n : Nat}
    case Con{Task{None{}, Hand.parks{}, _, _}, _}:
      Unit
    case _:
      Empty

def Tasks.help(ts: List<&2, Task>) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{Task{Some{_}, Hand.parks{}, _, _}, _}:
      Empty
    case Con{Task{Some{_}, _, _, _}, rest}:
      Tasks.help(rest)
    case Con{Task{None{}, _, _, _}, _}:
      Empty

def Tasks.rest(ts: List<&2, Task>) -> List<&2, Task>:
  match ts:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

# the program is the first task, and the first lane has it. A lane has one task at most, an offer has one worker or one value at most,
# and one task at most wants its value
def All.once(a: All) -> Data:
  match a:
    case All{+ts, +ss, _}:
      Gc.And(Tasks.lead(ts), Gc.And(Tasks.help(Tasks.rest(ts)), Gc.And(Yes(Nats.once(Tasks.lanes(ts))),
        Gc.And(Yes(Nats.once(List.append(&2, Nat, Tasks.owns(ts), Said.ids(ss)))), Yes(Nats.once(Tasks.wants(ts)))))))

# an offer and its number
type Named is Data:
  Named{id: Nat, o: Offer}

def Own.named(own: Maybe<&2, Own>, r: List<&2, Named>) -> List<&2, Named>:
  match own:
    case None{}:
      r
    case Some{Own{id, o, _}}:
      Con{Named{id, o}, r}

def Point.named(p: Point, r: List<&2, Named>) -> List<&2, Named>:
  match p:
    case Point.waits{id, o, _, _}:
      Con{Named{id, o}, r}
    case _:
      r

def Entries.named(es: List<&2, Entry>, r: List<&2, Named>) -> List<&2, Named>:
  match es:
    case Nil{}:
      r
    case Con{Entry{id, o, _, _}, rest}:
      Con{Named{id, o}, Entries.named(rest, r)}
    case Con{Entry.closed{_, _}, rest}:
      Entries.named(rest, r)

def Tasks.named(ts: List<&2, Task>, r: List<&2, Named>) -> List<&2, Named>:
  match ts:
    case Nil{}:
      r
    case Con{Task{own, _, p, es}, rest}:
      Own.named(own, Point.named(p, Entries.named(es, Tasks.named(rest, r))))

def Saids.named(ss: List<&2, Said>) -> List<&2, Named>:
  match ss:
    case Nil{}:
      Nil{}
    case Con{Said{id, o, _}, rest}:
      Con{Named{id, o}, Saids.named(rest)}

def Named.agrees(xs: List<&2, Named>, +id: Nat, +o: Offer) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{Named{+j, +u}, rest}:
      Gc.And(Gc.Alt({Nat.is_eq(j, id) == False{} : Bool}, {u == o : Offer}), Named.agrees(rest, id, o))

# who speaks of the offer with one number speaks of the same offer
def Named.agree(xs: List<&2, Named>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{Named{+id, +o}, +rest}:
      Gc.And(Named.agrees(rest, id, o), Named.agree(rest))

def Check.comes(+bs: Blocks(), +s: Fl.Step, ck: Maybe<&2, Ss.Call>) -> Type:
  match ck:
    case None{}:
      Unit
    case Some{+c}:
      Comes(bs, s, Ss.Call.step(bs, c)) & Call.suits(bs, c)

# WHAT ALL LANES STAND FOR: the program started at s
def All.fine(+bs: Blocks(), +s: Fl.Step, +a: All) -> Type:
  match a:
    case All{+ts, +ss, +ck}:
      Tasks.fine(ts, bs, s) & Said.fine(ss, bs) & All.once(All{ts, ss, ck}) & Named.agree(Tasks.named(ts, Saids.named(ss))) & Check.comes(bs, s, ck)

# Who goes on
# -----------
#
# At the start of a dispatch the hand of a task that waits for an offer looks at the result of the last one. said: whether the value is there.
# The lane that left goes on with it, else the task is left. The worker of the offer ends its call later than that: it sees whether the task
# was left in the dispatch before this one, by the same word. So one of the two goes on, never both: the value came before the lane
# was gone, or after it. No atomic operation decides this, but the order of the dispatches.

def Hand.next(h: Hand, said: Bool) -> Hand:
  match h said:
    case Hand.leaves{l} True{}:
      Hand.runs{l}
    case Hand.leaves{_} False{}:
      Hand.left{}
    case Hand.parks{} True{}:
      Hand.runs{0n}
    case h0 _:
      h0

# the lane w has the value of the offer, and h is the hand of the task that wants it, after Hand.next in this dispatch: the lane w goes on with this task,
# or it says the value and is free
def Hand.taken(h: Hand, w: Nat) -> Maybe<&2, Hand>:
  match h:
    case Hand.left{}:
      Some{Hand.runs{w}}
    case _:
      None{}

# What a task does. Each of these keeps All.fine; a step of the lanes is some of them, one after another. A list of offers keeps those that
# still are ones: an offer is gone when its frame has got its value, or when the call beside has ended

def Task.with(t: Task, h: Hand, p: Point, es: List<&2, Entry>) -> Task:
  match t:
    case Task{own, _, _, _}:
      Task{own, h, p, es}

def Entries.less(es: List<&2, Entry>, +id: Nat) -> List<&2, Entry>:
  match es:
    case Nil{}:
      Nil{}
    case Con{Entry.closed{f, fs}, rest}:
      Con{Entry.closed{f, fs}, Entries.less(rest, id)}
    case Con{Entry{+j, +o, +p, +fs}, +rest}:
      Bool.pick(List<&2, Entry>, Nat.is_eq(j, id), Entries.less(rest, id), Con{Entry{j, o, p, fs}, Entries.less(rest, id)})

# the frame of the offer has got its value, so this task runs the call beside, or somebody else has it and the task waits
def Task.waits(t: Task, +id: Nat, o: Offer, r: Nc.Beside, fs: Frames(), h: Hand) -> Task:
  match t:
    case Task{own, _, _, es}:
      Task{own, h, Point.waits{id, o, r, fs}, Entries.less(es, id)}

# the value y is there: the lane of h goes on with the frame of the call beside
def Task.gets(t: Task, h: Hand, y: Fl.Val) -> Task:
  match t:
    case Task{own, _, Point.waits{_, _, r, fs}, es}:
      Task{own, h, Point.call{Ss.Give.call(y, Nc.Beside.frames(r, fs))}, es}
    case t0:
      t0

# the first lane did not wait longer: it runs the call beside itself, and makes no offer then. When the value comes, it may still take it
def Task.alone(t: Task) -> Task:
  match t:
    case Task{own, _, Point.waits{+id, +o, +r, +fs}, es}:
      Task{own, Hand.runs{0n}, Point.waits{id, o, r, fs}, List.append(&2, Entry, es, [Entry{id, o, Phase.self{r}, fs}])}
    case t0:
      t0

# the work of the lane l for an offer
def Task.new(id: Nat, +o: Offer, +fs: Frames(), l: Nat) -> Task:
  Task{Some{Own{id, o, fs}}, Hand.runs{l}, Point.call{Offer.enter(o, fs)}, Nil{}}

# A STOP: the task of the program is left, with no offer. A call beside that it runs is one that it runs anyway
def Task.stop(t: Task) -> Task:
  match t:
    case Task{own, h, p, _}:
      Task{own, h, p, Nil{}}

def All.stop(a: All) -> All:
  match a:
    case All{Con{t, _}, _, _}:
      All{[Task.stop(t)], Nil{}, None{}}
    case a0:
      a0

# THE WAY BACK: the program is at the call of the checkpoint again
def All.back(a: All) -> All:
  match a:
    case All{_, _, Some{c}}:
      All{[Task{None{}, Hand.runs{0n}, Point.call{c}, Nil{}}], Nil{}, None{}}
    case a0:
      a0

# Cells
# -----
#
# A lane has a nursery and an old space of its own, as in gc_spec.bend. There is a third kind of place: a shown cell. Until the next stop no
# lane moves or changes one. A shown cell points to shown ones only, and has no word of an array in it. The two others may point to it.

type Lay is Data:
  Lay{new: List<&2, Gc.Spot>, old: List<&2, Gc.Spot>}

# no word of x is one of an array
def Tree.is_bare(x: Gc.Tree) -> Bool:
  match x:
    case Gc.Tree.leaf{w}:
      Bool.not(Gc.Wd.is_arr(w))
    case Gc.Tree.cell{_, _, xs}:
      Tree.is_bare(xs)
    case Gc.Tree.nil{}:
      True{}
    case Gc.Tree.con{y, rest}:
      Tree.is_bare(y) && Tree.is_bare(rest)

# as Gc.Holds.at, with the shown cells too
def Holds.at(x: Gc.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +shown: List<&2, Gc.Spot>, p: Gc.At) -> Data:
  match x p:
    case Gc.Tree.leaf{v} Gc.At.word{+u}:
      Gc.And({v == u : Nt.Wd}, {Gc.Wd.is_plain(u) == True{} : Bool})
    case Gc.Tree.cell{t, d, +xs} Gc.At.word{Nt.Wd.ptr{+u, e, +a, +more}}:
      +n = Gc.Tree.count(xs)
      Gc.And({t == u : Nt.Cell}, Gc.And({d == e : Bool},
        Gc.And({Nt.Op.size.of(u, Nt.Mem.get(m, a)) == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>}, Gc.And(Gc.Le(1n, n),
          Gc.Alt(Gc.And(Gc.Spots.has(new, a, n), Holds.at(xs, m, new, old, shown, Gc.At.list{a})),
            Gc.Alt(Gc.And(Gc.Spots.has(old, a, n), Holds.at(xs, m, Nil{}, Gc.Spots.gen(old, a), shown, Gc.At.list{a})),
              Gc.Alt(Gc.And(Gc.Spots.has(shown, a, n), Gc.And(Yes(Tree.is_bare(xs)), Holds.at(xs, m, Nil{}, Nil{}, shown, Gc.At.list{a}))),
                Gc.And({u == Nt.Cell.frame{} : Nt.Cell}, Gc.And({a == Rt.Bottom.frame() : Nat}, Gc.And({n == 2n : Nat}, Gc.Holds.leaves(xs, m, a)))))))))))
    case Gc.Tree.nil{} Gc.At.list{_}:
      Unit
    case Gc.Tree.con{z, xs} Gc.At.list{+a}:
      Gc.And(Holds.at(z, m, new, old, shown, Gc.At.word{Nt.Mem.get(m, a)}), Holds.at(xs, m, new, old, shown, Gc.At.list{1n+a}))
    case _ _:
      Empty

# the word w holds the tree z, and flat arrays may stand for parts of it
def Holds(+m: List<&2, Nt.Wd>, y: Lay, +shown: List<&2, Gc.Spot>, +z: Gc.Tree, +w: Nt.Wd) -> Data:
  match y:
    case Lay{+new, +old}:
      Ah.Stand.of(Holds.at(z, m, new, old, shown, Gc.At.word{w}), x => Holds.at(x, m, new, old, shown, Gc.At.word{w}), m, z)

def Holds.all(+m: List<&2, Nt.Wd>, +y: Lay, +shown: List<&2, Gc.Spot>, zs: Gc.Tree, ws: List<&2, Nt.Wd>) -> Data:
  match zs ws:
    case Gc.Tree.nil{} Nil{}:
      Unit
    case Gc.Tree.con{x, rest} Con{w, more}:
      Gc.And(Holds(m, y, shown, x, w), Holds.all(m, y, shown, rest, more))
    case _ _:
      Empty

# what everybody can read. The word itself is none of an array either
def Holds.shown(+m: List<&2, Nt.Wd>, +shown: List<&2, Gc.Spot>, +z: Gc.Tree, +a: Nat) -> Data:
  Gc.And({Gc.Wd.is_arr(Nt.Mem.get(m, a)) == False{} : Bool}, Holds(m, Lay{Nil{}, Nil{}}, shown, z, Nt.Mem.get(m, a)))

# The memory of a lane
# --------------------

# start, lim: its nursery now, whose end keeps the spare words free; base: that of the first one, with the watched frames before it; old: where its old
# space starts; r: its registers
type Space is Data:
  Space{start: Nat, lim: Nat, base: Nat, old: Nat, r: Gc.Regs, y: Lay}

# the lane l and its memory
type Lane is Data:
  Lane{l: Nat, s: Space}

# as Gc.Regs.in_nursery and Gc.Regs.in_room, with these places
def Space.fit(+y: Rt.Layout, s: Space) -> Data:
  match s:
    case Space{+start, +lim, +base, +old, Gc.Regs{+hp, +l, +from, +to, +top, _, +end, _}, Lay{+new, +olds}}:
      Gc.And(Gc.Le(Rt.Layout.start(y), base), Gc.Alt(
        Gc.And({l == lim : Nat}, Gc.And(Gc.Spots.fit(new, start, hp), Gc.And(Gc.Le(hp, Nat.add(Rt.Layout.spare(y), lim)),
          Gc.And(Gc.Regs.aged(from, to, olds, old, top), Gc.Le(top, end))))),
        Gc.And({Nat.is_eq(l, lim) == False{} : Bool}, Gc.And(Gc.Le(start, Nat.add(Rt.Layout.spare(y), lim)), Gc.And(Gc.Le(old, l), Gc.And({new == Nil{} : List<&2, Gc.Spot>}, Gc.And(Gc.Regs.aged(from, to, olds, old, hp),
          Gc.And(Gc.Le(hp, Nat.add(Rt.Layout.spare(y), l)), Gc.And(Gc.Le(Nat.add(Rt.Layout.spare(y), l), end), Gc.Le(top, end))))))))))

# at a call there are no words past the room: only a function takes some of the spare ones. The nursery starts before its limit, also while the lane has a room in its old space: so a lane that shows
# and finds no place for a new nursery has the old one
def Space.is_tight(s: Space) -> Data:
  match s:
    case Space{start, lim, _, _, Gc.Regs{hp, l, _, _, _, _, _, _}, _}:
      Gc.And(Gc.Le(hp, l), Gc.Le(start, lim))

def Watch.words() -> Nat:
  960n

# the words that only this lane may touch: the watched frames, the nursery with its spare words, and all from its old space on
def Space.spans(+y: Rt.Layout, s: Space) -> List<&2, Gc.Spot>:
  match s:
    case Space{+start, +lim, +base, +old, r, _}:
      [Gc.Spot{Nat.sub(base, Watch.words()), Watch.words()}, Gc.Spot{start, Nat.sub(Nat.add(Rt.Layout.spare(y), lim), start)}, Gc.Spot{old, Nat.sub(Gc.Regs.end(r), old)}]

# the word i of the watched frames
def Space.watch(s: Space, +i: Nat) -> Nat:
  match s:
    case Space{_, _, base, _, _, _}:
      Nat.add(Nat.sub(base, 959n), i)

# m: the memory; shown: the shown cells; notes: the words in between that are no cells: records, what a lane had when it left, the parked place, and the
# piece of each lane that was not there yet in this epoch, which Fresh takes out of them.
# ss: the memory of each lane that has some, with its number
type Cells is Data:
  Cells{m: List<&2, Nt.Wd>, shown: List<&2, Gc.Spot>, notes: List<&2, Gc.Spot>, ss: List<&2, Lane>}

def Spot.is_apart(a: Gc.Spot, b: Gc.Spot) -> Bool:
  match a b:
    case Gc.Spot{+x, +n} Gc.Spot{+y, +k}:
      Nat.is_le(Nat.add(x, n), y) || Nat.is_le(Nat.add(y, k), x)

def Spots.miss(xs: List<&2, Gc.Spot>, +a: Gc.Spot) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, rest}:
      Spot.is_apart(a, x) && Spots.miss(rest, a)

def Spots.are_apart(xs: List<&2, Gc.Spot>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+x, +rest}:
      Spots.miss(rest, x) && Spots.are_apart(rest)

def Spaces.spans(ss: List<&2, Lane>, +y: Rt.Layout) -> List<&2, Gc.Spot>:
  match ss:
    case Nil{}:
      Nil{}
    case Con{Lane{_, s}, rest}:
      List.append(&2, Gc.Spot, Space.spans(y, s), Spaces.spans(rest, y))

def Spaces.fit(ss: List<&2, Lane>, +y: Rt.Layout) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{Lane{_, s}, rest}:
      Gc.And(Space.fit(y, s), Spaces.fit(rest, y))

def Spaces.of(ss: List<&2, Lane>, +l: Nat) -> Maybe<&2, Space>:
  match ss:
    case Nil{}:
      None{}
    case Con{Lane{k, s}, rest}:
      Bool.pick(Maybe<&2, Space>, Nat.is_eq(k, l), Some{s}, Spaces.of(rest, l))

# The bottom frame and the word of the arrays
def Low.words() -> Gc.Spot:
  Gc.Spot{0n, 4n}

def Spots.below(xs: List<&2, Gc.Spot>, +a: Nat) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{Gc.Spot{b, n}, rest}:
      Gc.And(Gc.Le(Nat.add(b, n), a), Spots.below(rest, a))

# the old space of the first lane, the first one of ss, is behind all that the others have and all that is shown: so the memory grows at its end
def Cells.last(+y: Rt.Layout, +shown: List<&2, Gc.Spot>, +notes: List<&2, Gc.Spot>, ss: List<&2, Lane>) -> Data:
  match ss:
    case Con{Lane{l, Space{_, _, _, +old, _, _}}, +rest}:
      Gc.And({l == 0n : Nat}, Gc.And(Spots.below(shown, old), Gc.And(Spots.below(notes, old), Spots.below(Spaces.spans(rest, y), old))))
    case Nil{}:
      Empty

# EACH WORD OF THE MEMORY has one lane that may write it, or nobody writes it. A note has one too: Notes below
def Cells.fine(+y: Rt.Layout, c: Cells) -> Data:
  match c:
    case Cells{_, +shown, +notes, +ss}:
      Gc.And(Spaces.fit(ss, y), Gc.And(Cells.last(y, shown, notes, ss),
        Yes(Spots.are_apart(Con{Low.words(), List.append(&2, Gc.Spot, shown, List.append(&2, Gc.Spot, notes, Spaces.spans(ss, y)))}))))

# What a lane did to the memory is the list of its writes: this is Data, so a proof can use it for each cell
type Put is Data:
  Put{a: Nat, w: Nt.Wd}

# m after the writes vs
def Puts.on(vs: List<&2, Put>, m: List<&2, Nt.Wd>) -> List<&2, Nt.Wd>:
  match vs:
    case Nil{}:
      m
    case Con{Put{a, w}, rest}:
      Puts.on(rest, Nt.Wds.set(m, a, w))

# the n words from a on are in one of the places ps
def In(ps: List<&2, Gc.Spot>, +a: Nat, +n: Nat) -> Data:
  match ps:
    case Nil{}:
      Empty
    case Con{Gc.Spot{+x, +k}, rest}:
      Gc.Alt(Gc.And(Gc.Le(x, a), Gc.Le(Nat.add(n, a), Nat.add(k, x))), In(rest, a, n))

def Puts.in(vs: List<&2, Put>, +ls: List<&2, Gc.Spot>) -> Data:
  match vs:
    case Nil{}:
      Unit
    case Con{Put{+a, _}, rest}:
      Gc.And(In(ls, a, 1n), Puts.in(rest, ls))

# k is m after some writes in the places ls
def Wrote(+m: List<&2, Nt.Wd>, +k: List<&2, Nt.Wd>, +ls: List<&2, Gc.Spot>) -> Data:
  Hp.Ex(List<&2, Put>, vs => Gc.And({k == Puts.on(vs, m) : List<&2, Nt.Wd>}, Puts.in(vs, ls)))

# The memory as the lane l sees it. Only the first lane has arrays: for the others the word of the arrays says that there is none
def Mem.of(l: Nat, +m: List<&2, Nt.Wd>) -> List<&2, Nt.Wd>:
  match l:
    case 0n:
      m
    case 1n+_:
      Nt.Wds.set(m, Nt.Flat.at(), Nt.Wd.raw{Nil{}})

# where the lane l may write: the first one also the word of the arrays
def Lane.spans(l: Nat, +y: Rt.Layout, +s: Space) -> List<&2, Gc.Spot>:
  match l:
    case 0n:
      Con{Gc.Spot{Nt.Flat.at(), 1n}, Space.spans(y, s)}
    case 1n+_:
      Space.spans(y, s)

# Words
# -----
#
# n: the places and labels of the program (../../Link/proofs/rel.bend). A word of Native has 64 bits: two words of a buffer.

# v: the buffers as the lane l sees them. Its slice is its control, and ends where the slice ends
def View.of(+bs: Mm.Buffers, +l: Nat, +two: Nat, +v: Mm.Buffers) -> Data:
  Sc.View(v, bs, Gr.U(Nat.mul(l, Sl.Slice.size(two))), Sl.Slice.size(two))

# the n words from the word i of the buffer b of u on are those of the buffer c of v from the word j on
def Words.both(n: Nat, +u: Mm.Buffers, +b: U32, +i: Nat, +v: Mm.Buffers, +c: U32, +j: Nat) -> Data:
  match n:
    case 0n:
      Unit
    case 1n++p:
      Gc.And({Me.Read(u, b, Gr.U(Nat.add(i, p))) == Me.Read(v, c, Gr.U(Nat.add(j, p))) : Maybe<&2, U32>}, Words.both(p, u, b, i, v, c, j))

# the first n words of the buffer b are 0
def Words.zero(n: Nat, +v: Mm.Buffers, +b: U32) -> Data:
  match n:
    case 0n:
      Unit
    case 1n++p:
      Gc.And({Me.Read(v, b, Gr.U(p)) == Some{0} : Maybe<&2, U32>}, Words.zero(p, v, b))

# the word i behind the machine of the slice, M(i) of ../../Machine/group.bend
def Link(+v: Mm.Buffers, +two: Nat, +i: U32) -> Maybe<&2, U32>:
  Me.Read(v, 0, U32.add(Gr.U(Sl.Slice.links(two)), i))

def Link.is(+v: Mm.Buffers, +two: Nat, +i: U32, +x: U32) -> Data:
  {Link(v, two, i) == Some{x} : Maybe<&2, U32>}

# the word i of 32 bits from the word a of the memory on
def Note.is(+v: Mm.Buffers, +a: Nat, +i: U32, +x: U32) -> Data:
  {Me.Read(v, 1, U32.add(Ls.At(a), i)) == Some{x} : Maybe<&2, U32>}

# the address a as the machine writes it, in bytes
def Bytes(+a: Nat) -> U32:
  Gr.U(Nat.mul(8n, a))

# Notes
# -----
#
# A record has 6 words. Who may write its halves (Machine/group.bend, Shown cells):
#   0, 1        its frame: nobody any more
#   2 to 5      the value and that it is there: the lane that works for the offer
#   6 to 10     the task that wants the value: the lane that has this task; for a task that is left, nobody
# 2 and 3, 6 and 7, 9 and 10 are two banks: b is the one that the next dispatch reads. The other one is written in it

def Record.words() -> Nat:
  6n

# the value of the offer id
def Said.at(+n: Lr.Nums, +c: Cells, +v: Mm.Buffers, +b: U32, x: Said) -> Data:
  match c x:
    case Cells{+m, +shown, _, _} Said{+id, _, +y}:
      Gc.And(Note.is(v, id, U32.add(2, b), 2), Holds.shown(m, shown, Re.Tree.of(y), Nat.add(2n, id)))

def Saids.at(ss: List<&2, Said>, +n: Lr.Nums, +c: Cells, +v: Mm.Buffers, +b: U32) -> Data:
  match ss:
    case Nil{}:
      Unit
    case Con{x, rest}:
      Gc.And(Said.at(n, c, v, b, x), Saids.at(rest, n, c, v, b))

# the record of an offer whose frame is f, on the frames fs
def Record.at(+c: Cells, +id: Nat, +f: Fl.Frame, +fs: Frames()) -> Data:
  match c:
    case Cells{+m, +shown, +notes, _}:
      Gc.And(Gc.Spots.has(notes, id, Record.words()), Holds.shown(m, shown, Re.Frames.tree(Con{f, fs}), id))

def Records.at(es: List<&2, Entry>, +c: Cells) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{Entry.closed{_, _}, rest}:
      Records.at(rest, c)
    case Con{Entry{+id, +o, _, +fs}, rest}:
      Gc.And(Record.at(c, id, Offer.frame(o), fs), Records.at(rest, c))

# What a lane left
# ----------------

def Phase.number(p: Phase) -> U32:
  match p:
    case Phase.open{}:
      0
    case Phase.given{}:
      1
    case Phase.self{_}:
      2

# the frame that a task watches for an offer
def Entry.watch(e: Entry) -> Frames():
  match e:
    case Entry.closed{f, fs}:
      Con{f, fs}
    case Entry{_, _, Phase.self{r}, fs}:
      Nc.Beside.frames(r, fs)
    case Entry{_, o, _, fs}:
      Con{Offer.frame(o), fs}

# the record and the phase of an entry
def Left.offer(e: Entry, +v: Mm.Buffers, +a: Nat) -> Data:
  match e:
    case Entry{+id, _, p, _}:
      Gc.And(Note.is(v, a, 0, Bytes(id)), Note.is(v, a, 1, Phase.number(p)))
    case Entry.closed{_, _}:
      Gc.And(Note.is(v, a, 0, 0), Note.is(v, a, 1, 4))

# the offers es in the words from a on: for each one its frame, its record and its phase
def Left.offers(es: List<&2, Entry>, +c: Cells, +v: Mm.Buffers, +a: Nat) -> Data:
  match es c:
    case Nil{} _:
      Unit
    case Con{+e, rest} Cells{+m, +shown, +notes, +ss}:
      Gc.And(Holds.shown(m, shown, Re.Frames.tree(Entry.watch(e)), a), Gc.And(Left.offer(e, v, 1n+a), Left.offers(rest, Cells{m, shown, notes, ss}, v, 2n+a)))

# a task that is left, or is about to be: the word 8 of the record of what it waits for says at which a there are: how many offers it has with its own work, the frame of the call
# beside, and the offers
def Left.at(+c: Cells, +v: Mm.Buffers, +b: U32, t: Task) -> Data:
  match c t:
    case Cells{+m, +shown, +notes, +ss} Task{Some{Own{+own, Offer{_, +ob}, +ofs}}, _, Point.waits{+id, _, +r, +fs}, +es}:
      Hp.Ex(Nat, a => Gc.And(Note.is(v, id, U32.add(6, b), 1), Gc.And(Note.is(v, id, 8, Bytes(a)), Gc.And(Note.is(v, a, 0, Gr.U(1n+List.length(&2, Entry, es))),
        Gc.And(Holds.shown(m, shown, Re.Frames.tree(Nc.Beside.frames(r, fs)), 1n+a), Gc.And(Holds.shown(m, shown, Re.Frames.tree(Nc.Beside.frames(ob, ofs)), 2n+a),
          Gc.And(Note.is(v, 3n+a, 0, Bytes(own)), Gc.And(Note.is(v, 3n+a, 1, 3), Left.offers(es, Cells{m, shown, notes, ss}, v, 4n+a)))))))))
    case _ _:
      Empty

# A lane at work
# --------------
#
# A dispatch may end after any turn, also in the middle of a function. So a lane is some turns after the last call where all of this file held
# for it. No turn in between has to do with other lanes: they are those of the machine for one lane, on its slice.

# what the machine keeps between two dispatches: the variables of ../../Machine/impl.bend with these names
type Cpu is Data:
  Cpu{pc: U32, fp: U32, alt: U32, sp: U32, acc: U32}

def Vars.put(xs: List<&2, U32>, +i: U32, +x: U32) -> List<&2, U32>:
  Me.With(U32, xs, i, 0, x)

def Cpu.vars(c: Cpu, +two: U32) -> List<&2, U32>:
  match c:
    case Cpu{pc, fp, alt, sp, acc}:
      Vars.put(Vars.put(Vars.put(Vars.put(Vars.put(Vars.put(S.Zeros(U32.to_nat(Ma.Vars.count())), Ma.Pc(), pc), Ma.Fp(), fp), Ma.Alt(), alt), Ma.Sp(), sp), Ma.Acc(), acc), Ma.Two(), two)

def Vars.has(+vs: List<&2, U32>, +i: U32, +x: U32) -> Data:
  {Me.At(U32, vs, i, 0) == Some{x} : Maybe<&2, U32>}

def Vars.cpu(+vs: List<&2, U32>, c: Cpu) -> Data:
  match c:
    case Cpu{pc, fp, alt, sp, acc}:
      Gc.And(Vars.has(vs, Ma.Pc(), pc), Gc.And(Vars.has(vs, Ma.Fp(), fp), Gc.And(Vars.has(vs, Ma.Alt(), alt), Gc.And(Vars.has(vs, Ma.Sp(), sp), Vars.has(vs, Ma.Acc(), acc)))))

def Turns.go(j: Nat, +vs: List<&2, U32>, +v: Mm.Buffers) -> Maybe<&2, Me.St>:
  match j:
    case 0n:
      Some{Me.St{vs, v}}
    case 1n+k:
      Me.St.then(Me.Code.run(Ma.Turn(), 0, 0, 0, vs, v), ws => u => Turns.go(k, ws, u))

# j turns of a lane alone take it from c and v to d and u
def Turns(+j: Nat, +two: U32, +c: Cpu, +v: Mm.Buffers, +d: Cpu, +u: Mm.Buffers) -> Data:
  Hp.Ex(List<&2, U32>, vs => Gc.And({Turns.go(j, Cpu.vars(c, two), v) == Some{Me.St{vs, u}} : Maybe<&2, Me.St>}, Vars.cpu(vs, d)))

def Control.is(+v: Mm.Buffers, +i: U32, +x: U32) -> Data:
  {Me.Read(v, 0, i) == Some{x} : Maybe<&2, U32>}

# the five words of control where ../../Machine/impl.bend saves them
def Cpu.saved(c: Cpu, +v: Mm.Buffers) -> Data:
  match c:
    case Cpu{pc, fp, alt, sp, acc}:
      Gc.And(Control.is(v, 6, pc), Gc.And(Control.is(v, 7, fp), Gc.And(Control.is(v, 8, alt), Gc.And(Control.is(v, 9, sp), Control.is(v, 10, acc)))))

# The start of a dispatch takes a 0 in the word 7, the frame, for the very first dispatch (Machine.resume of ../../Machine/impl.bend). After a turn it is never 0, as the frames start at the word 64
def Placed(z: Cpu) -> Data:
  match z:
    case Cpu{_, fp, _, _, _}:
      {U32.is_eq(fp, 0) == False{} : Bool}

# as saved, by a lane that has begun its work
def Cpu.stands(+c: Cpu, +v: Mm.Buffers) -> Data:
  Gc.And(Cpu.saved(c, v), Placed(c))

# the registers of a lane: those of Native from the word 8 on, and those of ../../../../Compiler/Runtime/lanes.bend
def Space.at(+n: Lr.Nums, +v: Mm.Buffers, s: Space) -> Data:
  match s:
    case Space{start, lim, base, old, r, _}:
      Gc.And(Ls.Words(Gc.Regs.words(r), n, v, 0, 8n), Gc.And(Ls.Has(n, Nt.Wd.adr{start}, v, 0, 20n), Gc.And(Ls.Has(n, Nt.Wd.adr{old}, v, 0, 21n),
        Gc.And(Ls.Has(n, Nt.Wd.num{0n}, v, 0, 22n), Gc.And(Ls.Has(n, Nt.Wd.adr{lim}, v, 0, 25n), Ls.Has(n, Nt.Wd.adr{base}, v, 0, 27n))))))

def Space.lay(s: Space) -> Lay:
  match s:
    case Space{_, _, _, _, _, y}:
      y

# w: the word of the arrays. The words behind the last one that Native has are 0, as Native reads them
def Arrays.zero(+v: Mm.Buffers, +w: Nt.Wd) -> Data:
  Ce.FlatZero(v, Vi.Wds.length(Nt.Flat.ws(w)))

# What the machine of a lane other than the first one has, as Ls.Is asks it of a program without a host: the buffer of the arrays has whole pages, with the arrays of the memory m and 0 behind them, all its words are 0, the memory has whole pages, and
# control counts none of both (the words 32 to 39 are 0). The buffer of the arrays is made up: no helper reads or writes it
def Arrays.bare(+n: Lr.Nums, +v: Mm.Buffers, +w: Nt.Wd) -> Data:
  Gc.And(Gc.And(Gc.And(Ls.Words(Nt.Flat.ws(w), n, v, 2, 0n), Ls.Counts(False{}, v, 2, 18n, Nt.Flat.pages(w))), Gc.And(Arrays.zero(v, w), Ce.FlatZero(v, 0n))), Ls.Counts(False{}, v, 1, 16n, 0n))

# The arrays, and the pages that the host gave, are of the first lane. Another lane sees no array: it reads 0 in place of the first words of their buffer, and
# gives up at any other one.
def Arrays.at(l: Nat, +n: Lr.Nums, +v: Mm.Buffers, +m: List<&2, Nt.Wd>, +s: Space) -> Data:
  match l s:
    case 0n Space{_, _, _, _, +r, _}:
      Gc.And(Gc.And(Ls.Arrays(Nt.Mem.get(m, Nt.Flat.at()), n, v), Arrays.zero(v, Nt.Mem.get(m, Nt.Flat.at()))), Hp.Ex(Nat, p => Gc.And({Gc.Regs.end(r) == Nat.mul(p, Nt.Page.words()) : Nat}, Ls.Counts(True{}, v, 1, 16n, p))))
    case 1n+_ _:
      Gc.And(Words.zero(17n, v, 2), Arrays.bare(n, v, Nt.Mem.get(m, Nt.Flat.at())))

# the machine of the lane l is at the start of the function of the call c, one call deep, with its words, in the memory s. top: the words of a frame
def Call.at(+n: Lr.Nums, +top: Nat, +l: Nat, +c: Ss.Call, x: Cpu, +v: Mm.Buffers, +cs: Cells, +s: Space) -> Data:
  match x cs:
    case Cpu{+pc, +fp, +alt, +sp, +acc} Cells{+m, +shown, _, _}:
      Hp.Ex(Bool, bank => Hp.Ex(U32, at => Hp.Ex(List<&2, Nt.Wd>, ws => Gc.And(Gc.And({sp == 1 : U32}, Gc.And({fp == Gr.U(Fr.Fp(1n, top, bank)) : U32}, {alt == Gr.U(Fr.Alt(1n, top, bank)) : U32})),
        Gc.And(Lr.Place.at(n, Ss.Call.fn(c), at), Gc.And({pc == U32.inc(at) : U32},
          Gc.And(Ls.Words(ws, n, v, 0, Fr.Fp(1n, top, bank)), Gc.And(Holds.all(m, Space.lay(s), shown, Ss.Call.trees(c), ws), Gc.And(Ls.Words(m, n, v, 1, 0n), Gc.And(Space.at(n, v, s), Gc.And(Space.is_tight(s), Arrays.at(l, n, v, m, s))))))))))))

# What a lane watches
# -------------------

# a frame f on the frames fs that is a fork, and that the task may offer later
type Noted is Data:
  Noted{f: Fl.Frame, fs: Frames()}

# the code after the call c has pushed it, or it was there before
def Noted.fine(xs: List<&2, Noted>, +bs: Blocks(), +c: Ss.Call) -> Type:
  match xs:
    case Nil{}:
      Unit
    case Con{Noted{+f, +fs}, rest}:
      Sigma<Nat, i => On(Ss.Step.frames(Fl.State.run(i, bs, Ss.Call.step(bs, c))), Con{f, fs})> & Noted.fine(rest, bs, c)

def Watched.own(o: Maybe<&2, Own>, enters: Bool, rest: List<&2, Frames()>) -> List<&2, Frames()>:
  match o enters:
    case None{} _:
      rest
    case Some{Own{_, Offer{f, _}, fs}} True{}:
      Con{Con{f, fs}, rest}
    case Some{Own{_, Offer{_, b}, fs}} False{}:
      Con{Nc.Beside.frames(b, fs), rest}

def Watched.entries(es: List<&2, Entry>, rest: List<&2, Frames()>) -> List<&2, Frames()>:
  match es:
    case Nil{}:
      rest
    case Con{e, more}:
      Con{Entry.watch(e), Watched.entries(more, rest)}

def Watched.noted(xs: List<&2, Noted>) -> List<&2, Frames()>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{Noted{f, fs}, rest}:
      Con{Con{f, fs}, Watched.noted(rest)}

# the words from a on point to the frames of each of xs
def Watched.at(xs: List<&2, Frames()>, +m: List<&2, Nt.Wd>, +y: Lay, +shown: List<&2, Gc.Spot>, +a: Nat) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{fs, rest}:
      Gc.And(Holds(m, y, shown, Re.Frames.tree(fs), Nt.Mem.get(m, a)), Watched.at(rest, m, y, shown, 1n+a))

# the records and the phases of the offers from the word i on
def Offers.at(es: List<&2, Entry>, +v: Mm.Buffers, +two: Nat, +i: U32) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{Entry.closed{_, _}, rest}:
      Gc.And(Gc.And(Link.is(v, two, i, 0), Link.is(v, two, U32.inc(i), 4)), Offers.at(rest, v, two, U32.add(i, 2)))
    case Con{Entry{+id, _, p, _}, rest}:
      Gc.And(Gc.And(Link.is(v, two, i, Bytes(id)), Link.is(v, two, U32.inc(i), Phase.number(p))), Offers.at(rest, v, two, U32.add(i, 2)))

def Own.count(o: Maybe<&2, Own>) -> Nat:
  match o:
    case None{}:
      0n
    case Some{_}:
      1n

def Own.at(o: Maybe<&2, Own>, +v: Mm.Buffers, +two: Nat) -> Data:
  match o:
    case None{}:
      Unit
    case Some{Own{+id, _, _}}:
      Gc.And(Link.is(v, two, 64, Bytes(id)), Gc.And(Link.is(v, two, 65, 3), Link.is(v, two, G.At.own(), Bytes(id))))

# whether the call c gives a value, or a hole, to the frame of the last offer, or of the own work: then the next jump is the call beside
def Call.enters(c: Ss.Call, w: Maybe<&2, Frames()>) -> Data:
  match c w:
    case Ss.Call.block{+f, Fl.Way.frame{}, Fl.Val.con{_, +vs}, +fs} Some{+gs}:
      {gs == Con{Fl.Frame{f, vs}, fs} : Frames()}
    case _ _:
      Empty

def Join.is(+x: U32, +c: Ss.Call, +w: Maybe<&2, Frames()>) -> Data:
  Gc.Alt(Gc.And({x == 1 : U32}, Call.enters(c, w)), {x == 0 : U32})

# the words of the task for the lane that runs it: how many frames it watches, how many of them are offers or its own work, and what they are
def Task.words(own: Maybe<&2, Own>, +es: List<&2, Entry>, +xs: List<&2, Noted>, +enters: Bool, +v: Mm.Buffers, +two: Nat, c: Cells, +s: Space) -> Data:
  match own c:
    case +o Cells{+m, +shown, _, _}:
      +k = Nat.add(Own.count(o), List.length(&2, Entry, es))
      Gc.And(Link.is(v, two, 44, Gr.U(k)), Gc.And(Link.is(v, two, 20, Gr.U(Nat.add(k, List.length(&2, Noted, xs)))), Gc.And(Own.at(o, v, two), Gc.And(Offers.at(es, v, two, Gr.U(Nat.add(64n, Nat.double(Own.count(o))))),
        Watched.at(Watched.own(o, enters, Watched.entries(es, Watched.noted(xs))), m, Space.lay(s), shown, Space.watch(s, 0n))))))

# u and v are the same for the lane l that goes on: the cells, the code, and its control from the registers on; for the first lane also the arrays
def View.same(l: Nat, +u: Mm.Buffers, +v: Mm.Buffers, +two: Nat) -> Data:
  match l:
    case 0n:
      Gc.And(Sc.Shared.same(u, v), Words.both(Nat.sub(Sl.Slice.links(two), 16n), u, 0, 16n, v, 0, 16n))
    case 1n+_:
      Gc.And(Sc.Buffer.same(u, v, 1), Gc.And(Sc.Buffer.same(u, v, 3), Words.both(Nat.sub(Sl.Slice.links(two), 16n), u, 0, 16n, v, 0, 16n)))

def Cells.with(c: Cells, m: List<&2, Nt.Wd>) -> Cells:
  match c:
    case Cells{_, shown, notes, ss}:
      Cells{m, shown, notes, ss}

def Cells.mem(c: Cells) -> List<&2, Nt.Wd>:
  match c:
    case Cells{m, _, _, _}:
      m

# whether c is the enter of the frame of the offer: this frame with a hole, on the frames below the offer. A program has Val.opq as a value too (a type is one), so a call that gives Val.opq to a frame inside the work is another call:
# it has more frames below it (lanes_own.bend)
def Call.is_own(o: Maybe<&2, Own>, c: Ss.Call) -> Bool:
  match o c:
    case Some{Own{_, Offer{Fl.Frame{f, vs}, _}, fs}} Ss.Call.block{h, Fl.Way.frame{}, Fl.Val.con{Fl.Val.opq{}, ws}, rs}:
      Bool.and(Nt.Fn.is_eq(h, f), Bool.and(Nv.Val.same(ws, vs), Nat.is_eq(List.length(&2, Fl.Frame, rs), List.length(&2, Fl.Frame, fs))))
    case _ _:
      False{}

# what does not change: the blocks of the program, its places and labels, the layout, the words of a frame and the two frames of a depth
type Prog is Data:
  Prog{bs: Blocks(), n: Lr.Nums, y: Rt.Layout, top: Nat, two: Nat}

# THE LANE of the view v RUNS a task that made the call c: j turns ago it was at c, and s was its memory, as c.ss says too
def Lane.runs(+g: Prog, +l: Nat, +own: Maybe<&2, Own>, +c: Ss.Call, +es: List<&2, Entry>, +cs: Cells, +s: Space, +v: Mm.Buffers) -> Type:
  match g:
    case Prog{+bs, +n, +y, +top, +two}:
      Sigma<Cpu, x => Sigma<Cpu, z => Sigma<Mm.Buffers, u => Sigma<Mm.Buffers, w => Sigma<List<&2, Nt.Wd>, m => Sigma<Nat, j =>
        Call.at(n, top, l, c, x, u, Cells.with(cs, m), s) & Turns(j, Gr.U(two), x, u, z, w) & Cpu.saved(z, v) & View.same(l, w, v, two) & Wrote(m, Mem.of(l, Cells.mem(cs)), Lane.spans(l, y, s)) &
          Sigma<List<&2, Noted>, xs => Noted.fine(xs, bs, c) & Task.words(own, es, xs, Call.is_own(own, c), v, two, Cells.with(cs, m), s)>>>>>>>

# the machine is about to make the jump that starts the call r of a task: one more turn, and it is at a call that Flow comes to from the start of r
def Lane.jumps(+g: Prog, +l: Nat, +r: Nc.Beside, +fs: Frames(), +x: Cpu, +u: Mm.Buffers, +cs: Cells, +s: Space) -> Type:
  match g:
    case Prog{+bs, +n, +y, +top, +two}:
      +gs = Nc.Beside.frames(r, fs)
      Sigma<Ss.Call, c => Sigma<Cpu, z => Sigma<Mm.Buffers, w => Comes.above(bs, Beside.go(r, fs), Ss.Call.step(bs, c), gs) & On(Call.frames(c), gs) & {Ss.Call.is_good(c) == True{} : Bool} &
        Turns(1n, Gr.U(two), x, u, z, w) & Call.at(n, top, l, c, z, w, Cells.with(cs, Mem.of(l, Cells.mem(cs))), s)>>>

# a lane that said it leaves its task, in the last dispatch
def Lane.leaves(+g: Prog, +l: Nat, +r: Nc.Beside, +fs: Frames(), +id: Nat, +k: Nat, +cs: Cells, +s: Space, +v: Mm.Buffers) -> Type:
  match g:
    case Prog{_, _, _, _, +two}:
      Sigma<Cpu, x => Sigma<Mm.Buffers, u => View.same(l, u, v, two) & Cpu.saved(x, v) & Lane.jumps(g, l, r, fs, x, u, cs, s) & Link.is(v, two, 17, 4) & Link.is(v, two, 21, 1) & Link.is(v, two, 20, Gr.U(1n+k)) &
        Link.is(v, two, Gr.U(Nat.add(64n, Nat.double(k))), Bytes(id)) & Link.is(v, two, Gr.U(Nat.add(65n, Nat.double(k))), 5)>>

# The place that the first lane has parked is in shown memory, from the word a on: the two frames of its depth, the 16 words of its offers, the 16 of
# their frames, and Ent, Fc, Ripe, Ready, Fp, Alt, Acc and Pc. u: the buffers with all of this where it was
def Parked.at(+g: Prog, +a: Nat, x: Cpu, +u: Mm.Buffers, +v: Mm.Buffers) -> Data:
  match g x:
    case Prog{_, _, _, _, +two} Cpu{+pc, +fp, +alt, +sp, +acc}:
      +at = Nat.add(a, two)
      Gc.And(Words.both(Nat.double(two), u, 0, Nat.add(128n, Nat.double(two)), v, 1, Nat.double(a)), Gc.And(Words.both(16n, u, 0, Nat.add(Sl.Slice.links(two), 64n), v, 1, Nat.double(at)),
        Gc.And(Note.is(v, at, 36, fp), Gc.And(Note.is(v, at, 37, alt), Gc.And(Note.is(v, at, 38, acc), Gc.And(Note.is(v, at, 39, pc), {sp == 1 : U32}))))))

def Root.parks(+g: Prog, +r: Nc.Beside, +fs: Frames(), +id: Nat, +cs: Cells, +s: Space, +v: Mm.Buffers) -> Type:
  match g cs:
    case Prog{_, _, _, _, +two} Cells{_, _, +notes, _}:
      Sigma<Nat, a => Sigma<Cpu, x => Sigma<Mm.Buffers, u => Link.is(v, two, G.At.park(), Bytes(a)) & Link.is(v, two, G.At.wait(), Bytes(id)) & Gc.Spots.has(notes, a, Nat.add(24n, two)) &
        Parked.at(g, a, x, u, v) & Lane.jumps(g, 0n, r, fs, x, u, cs, s)>>>

# All lanes
# ---------
#
# The epoch is the number of stops. A lane that has another one than the first lane forgets its work before it touches a cell, so no task has it. For
# the records of an older epoch nobody asks: their places are in no list of an entry, on no board and in no slice of a lane that knows the epoch.

# the word that says what a lane does. The first one says it only of the work of others
def Doing(+l: Nat, own: Maybe<&2, Own>) -> U32:
  match own:
    case None{}:
      0
    case Some{_}:
      1

def Task.at(+g: Prog, +cs: Cells, +bs: Mm.Buffers, +b: U32, +e: U32, +t: Task) -> Type:
  match g cs t:
    case Prog{+ps, +n, +y, +top, +two} Cells{+m, +shown, +notes, +ss} Task{+own, Hand.runs{+l}, Point.call{+c}, +es}:
      Records.at(es, Cells{m, shown, notes, ss}) & Sigma<Mm.Buffers, v => View.of(bs, l, two, v) & Link.is(v, two, G.At.epoch(), e) & Link.is(v, two, 17, Doing(l, own)) &
        Sigma<Space, s => {Spaces.of(ss, l) == Some{s} : Maybe<&2, Space>} & Lane.runs(Prog{ps, n, y, top, two}, l, own, c, es, Cells{m, shown, notes, ss}, s, v)>>
    case Prog{+ps, +n, +y, +top, +two} Cells{+m, +shown, +notes, +ss} Task{+own, Hand.leaves{+l}, Point.waits{+id, +o, +r, +fs}, +es}:
      Record.at(Cells{m, shown, notes, ss}, id, Offer.frame(o), fs) & Records.at(es, Cells{m, shown, notes, ss}) &
        Sigma<Mm.Buffers, v => View.of(bs, l, two, v) & Link.is(v, two, G.At.epoch(), e) & Left.at(Cells{m, shown, notes, ss}, v, b, Task{own, Hand.leaves{l}, Point.waits{id, o, r, fs}, es}) &
          Sigma<Space, s => {Spaces.of(ss, l) == Some{s} : Maybe<&2, Space>} & Lane.leaves(Prog{ps, n, y, top, two}, l, r, fs, id, Nat.add(Own.count(own), List.length(&2, Entry, es)), Cells{m, shown, notes, ss}, s, v)>>
    case _ +c Task{+own, Hand.left{}, Point.waits{+id, +o, +r, +fs}, +es}:
      Record.at(c, id, Offer.frame(o), fs) & Records.at(es, c) & Left.at(c, bs, b, Task{own, Hand.left{}, Point.waits{id, o, r, fs}, es})
    case Prog{+ps, +n, +y, +top, +two} Cells{+m, +shown, +notes, +ss} Task{None{}, Hand.parks{}, Point.waits{+id, +o, +r, +fs}, +es}:
      Record.at(Cells{m, shown, notes, ss}, id, Offer.frame(o), fs) & Records.at(es, Cells{m, shown, notes, ss}) &
        Sigma<Mm.Buffers, v => View.of(bs, 0n, two, v) & Sigma<Space, s => {Spaces.of(ss, 0n) == Some{s} : Maybe<&2, Space>} & Root.parks(Prog{ps, n, y, top, two}, r, fs, id, Cells{m, shown, notes, ss}, s, v)>>
    case _ _ _:
      Empty

def Tasks.at(ts: List<&2, Task>, +g: Prog, +cs: Cells, +bs: Mm.Buffers, +b: U32, +e: U32) -> Type:
  match ts:
    case Nil{}:
      Unit
    case Con{+t, rest}:
      Task.at(g, cs, bs, b, e, t) & Tasks.at(rest, g, cs, bs, b, e)

# The banks
# ---------

# the number of the highest bit of l
def Class(l: Nat) -> U32:
  U32.from_nat(U32.log2(Gr.U(l)))

# the lane l finds the bank b by the parity of its own dispatches, and what the first lane counted for those that were not there
def Bank.of(+bs: Mm.Buffers, +two: Nat, +b: U32, +l: Nat) -> Data:
  Hp.Ex(Mm.Buffers, v => Gc.And(View.of(bs, l, two, v), Hp.Ex(U32, x => Hp.Ex(U32, y => Gc.And(Link.is(v, two, G.At.parity(), x),
    Gc.And(Link.is(bs, two, U32.add(G.At.away(), Class(l)), y), {U32.xor(x, y) == b : U32}))))))

# the lanes from 1 to k
def Banks.of(k: Nat, +bs: Mm.Buffers, +two: Nat, +b: U32) -> Data:
  match k:
    case 0n:
      Unit
    case 1n++p:
      Gc.And(Bank.of(bs, two, b, 1n+p), Banks.of(p, bs, two, b))

# b is the bank that the next dispatch reads, for each lane that there can be
def Banks.fine(+bs: Mm.Buffers, +two: Nat, +b: U32) -> Data:
  Gc.And(Link.is(bs, two, G.At.parity(), b), Gc.And(Yes(U32.is_lt(b, 2)), Banks.of(Nat.sub(U32.to_nat(G.Lanes()), 1n), bs, two, b)))

# all lanes hear of the epoch e in the next dispatch. No lane knows a later one
def Epoch.fine(+bs: Mm.Buffers, +two: Nat, +b: U32, +e: U32) -> Data:
  Gc.And(Link.is(bs, two, G.At.epoch(), e), Link.is(bs, two, U32.add(G.At.epochs(), b), e))

# The board
# ---------

# what a lane shows: whether it takes work, the records of the offers that it still has, and what it used
type Board is Data:
  Board{free: Bool, ids: List<&2, Nat>, full: Bool, pages: U32}

def Bit(b: Bool) -> U32:
  Bool.pick(U32, b, 1, 0)

def Board.word(x: Board, +e: U32) -> U32:
  match x:
    case Board{free, ids, full, pages}:
      U32.or(Bit(free), U32.or(U32.shln(Bit(full), 1n), U32.or(U32.shln(U32.from_nat(List.length(&2, Nat, ids)), 2n), U32.or(U32.shln(pages, 5n), U32.shln(e, 16n)))))

def Board.records(ids: List<&2, Nat>, +v: Mm.Buffers, +two: Nat, +i: U32) -> Data:
  match ids:
    case Nil{}:
      Unit
    case Con{id, rest}:
      Gc.And(Link.is(v, two, i, Bytes(id)), Board.records(rest, v, two, U32.inc(i)))

# the offers of es that nobody has yet, from the first one on
def Entries.open(es: List<&2, Entry>) -> List<&2, Nat>:
  match es:
    case Nil{}:
      Nil{}
    case Con{Entry{id, _, Phase.open{}, _}, rest}:
      Con{id, Entries.open(rest)}
    case Con{_, rest}:
      Entries.open(rest)

def Task.offers(t: Task, +l: Nat) -> List<&2, Nat>:
  match t:
    case Task{_, Hand.runs{k}, _, es}:
      Bool.pick(List<&2, Nat>, Nat.is_eq(k, l), Entries.open(es), Nil{})
    case _:
      Nil{}

def Tasks.offers(ts: List<&2, Task>, +l: Nat) -> List<&2, Nat>:
  match ts:
    case Nil{}:
      Nil{}
    case Con{t, rest}:
      List.append(&2, Nat, Task.offers(t, l), Tasks.offers(rest, l))

def Board.offers(x: Board) -> List<&2, Nat>:
  match x:
    case Board{_, ids, _, _}:
      ids

def Nats.none(xs: List<&2, Nat>, +ys: List<&2, Nat>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, rest}:
      Bool.not(Nats.has(ys, x)) && Nats.none(rest, ys)

# ids are the first ones of xs
def Nats.start(ids: List<&2, Nat>, +xs: List<&2, Nat>) -> Data:
  Hp.Ex(List<&2, Nat>, ys => {xs == List.append(&2, Nat, ids, ys) : List<&2, Nat>})

# a free lane has no task. Only the first lane may be about to go back to its own
def Board.ids.fine(x: Board, +ts: List<&2, Task>, +l: Nat) -> Data:
  match x:
    case Board{free, ids, _, _}:
      Gc.And(Gc.And(Gc.Le(List.length(&2, Nat, ids), 4n), Nats.start(ids, Tasks.offers(ts, l))), Gc.Alt({free == False{} : Bool}, Yes(Bool.not(Nats.has(Tasks.lanes(ts), l)))))

# a lane of this epoch that was in the last dispatch shows no offer but those of its task, and says that it is free only when it has no task
def Board.fine(+bs: Mm.Buffers, +two: Nat, +b: U32, +e: U32, +ts: List<&2, Task>, +l: Nat) -> Data:
  Hp.Ex(Mm.Buffers, v => Gc.And(View.of(bs, l, two, v), Hp.Ex(U32, w => Gc.And(Link.is(v, two, U32.add(109, U32.mul(5, b)), w),
    Gc.Alt({U32.is_eq(U32.shrn(w, 16n), U32.and(e, 65535)) == False{} : Bool}, Hp.Ex(Board, x => Gc.And({w == Board.word(x, e) : U32}, Gc.And(Board.ids.fine(x, ts, l),
      Board.records(Board.offers(x), v, two, U32.add(110, U32.mul(5, b)))))))))))

# the first k lanes
def Boards.of(k: Nat, +bs: Mm.Buffers, +two: Nat, +b: U32, +e: U32, +ts: List<&2, Task>) -> Data:
  match k:
    case 0n:
      Unit
    case 1n++p:
      Gc.And(Board.fine(bs, two, b, e, ts, p), Boards.of(p, bs, two, b, e, ts))

# w: how many lanes were in the last dispatch
def Boards.fine(+bs: Mm.Buffers, +two: Nat, +b: U32, +e: U32, +ts: List<&2, Task>, +w: Nat) -> Data:
  Gc.And(Link.is(bs, two, U32.add(G.At.width(), b), Gr.U(w)), Boards.of(w, bs, two, b, e, ts))

# The mode
# --------
#
# The first lane reads the board only in Mode.many. So in each other mode nobody may take an offer of it: the program is the only task, it has no offer, and no other
# lane shows in this epoch that it is free or that it has offers. Each way out of Mode.many begins a new epoch

# the lane l shows nothing in the epoch e. 29: the bits of a free lane and of its offers
def Board.is_quiet(+bs: Mm.Buffers, +two: Nat, +b: U32, +e: U32, +l: Nat) -> Data:
  Hp.Ex(Mm.Buffers, v => Gc.And(View.of(bs, l, two, v), Hp.Ex(U32, w => Gc.And(Link.is(v, two, U32.add(109, U32.mul(5, b)), w),
    Gc.Alt({U32.is_eq(U32.shrn(w, 16n), U32.and(e, 65535)) == False{} : Bool}, {U32.and(w, 29) == 0 : U32})))))

# the lanes from 1 to k
def Boards.are_quiet(k: Nat, +bs: Mm.Buffers, +two: Nat, +b: U32, +e: U32) -> Data:
  match k:
    case 0n:
      Unit
    case 1n++p:
      Gc.And(Board.is_quiet(bs, two, b, e, 1n+p), Boards.are_quiet(p, bs, two, b, e))

def Tasks.are_one(ts: List<&2, Task>) -> Data:
  match ts:
    case Con{Task{None{}, _, _, Nil{}}, Nil{}}:
      Unit
    case _:
      Empty

def Mode.fine(+bs: Mm.Buffers, +two: Nat, +b: U32, +e: U32, +ts: List<&2, Task>, +w: Nat) -> Data:
  Hp.Ex(U32, x => Gc.And(Link.is(bs, two, G.At.mode(), x), Gc.Alt({x == G.Mode.many() : U32}, Gc.And(Tasks.are_one(ts), Boards.are_quiet(Nat.sub(w, 1n), bs, two, b, e)))))

# The checkpoint
# --------------

# the registers of the state h are those of one lane with an empty nursery, and with the four words that are kept; its cells are still there
def Check.regs(+y: Rt.Layout, +two: Nat, h: Ss.Here, +v: Mm.Buffers, +m: List<&2, Nt.Wd>) -> Type:
  match h:
    case Ss.Here{+k, Gc.Regs{+hp, +lim, +from, +to, +top, +full, _, _}, _, +new, +old}:
      {hp == Rt.Layout.start(y) : Nat} & {lim == Rt.Layout.lim(y) : Nat} & {new == Nil{} : List<&2, Gc.Spot>} &
        Link.is(v, two, U32.add(G.At.back(), 2), Bytes(Gc.Wd.place(from))) & Link.is(v, two, U32.add(G.At.back(), 3), Bytes(Gc.Wd.place(to))) &
          Link.is(v, two, U32.add(G.At.back(), 4), Bytes(top)) & Link.is(v, two, U32.add(G.At.back(), 5), Bytes(full)) &
            {Hp.Mem.words(Nat.sub(top, Rt.Layout.old(y)), m, Rt.Layout.old(y)) == Hp.Mem.words(Nat.sub(top, Rt.Layout.old(y)), k, Rt.Layout.old(y)) : List<&2, Nt.Wd>}

# The words of the call are where one lane has them, and a state of one lane with them and with the registers that are kept keeps the memory laws: so the run of one
# lane goes on from there, whatever the lanes did. x: that run
def Check.at(+g: Prog, +q: Ss.Fix, +cs: Cells, +v: Mm.Buffers, ck: Maybe<&2, Ss.Call>) -> Type:
  match g cs ck:
    case _ _ None{}:
      Unit
    case Prog{_, +n, +y, _, +two} Cells{+m, +shown, _, _} Some{+c}:
      Sigma<Ss.Here, h => Sigma<Nat, a => Sigma<U32, at => Sigma<List<&2, Nt.Wd>, ws =>
        Link.is(v, two, G.At.back(), Bytes(a)) & Link.is(v, two, U32.inc(G.At.back()), at) & Lr.Place.at(n, Ss.Call.fn(c), at) & {ws == Hp.Mem.words(List.length(&2, Nt.Wd, ws), m, a) : List<&2, Nt.Wd>} &
          Ss.Here.tight(q, h) & Ss.Here.all(h, Ss.Call.trees(c), ws) & Check.regs(y, two, h, v, m)>>>>

# THE STATE OF ALL LANES between two dispatches, of which the last one had w lanes: a is what they do for the turn that started at s
def All.at(+g: Prog, +q: Ss.Fix, +s: Fl.Step, +a: All, +cs: Cells, +w: Nat, +bs: Mm.Buffers) -> Type:
  match g a:
    case Prog{+ps, +n, +y, +top, +two} All{+ts, +ss, +ck}:
      All.fine(ps, s, All{ts, ss, ck}) & Cells.fine(y, cs) & Sigma<U32, b => Sigma<U32, e => Banks.fine(bs, two, b) & Epoch.fine(bs, two, b, e) & Boards.fine(bs, two, b, e, ts, w) & Mode.fine(bs, two, b, e, ts, w) &
        Tasks.at(ts, Prog{ps, n, y, top, two}, cs, bs, b, e) & Saids.at(ss, n, cs, bs, b) & Check.at(Prog{ps, n, y, top, two}, q, cs, bs, ck)>>
