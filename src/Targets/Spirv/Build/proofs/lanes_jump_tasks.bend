# What the tasks of all lanes do at a jump: one law
# =================================================
#
# Part E of Lane.law (lanes_main.bend, handover/lane-law-split.txt). lanes_all.bend says what may become of one task among all, lanes_tasks.bend and lanes_far.bend what one task does,
# and lanes_offer_real.bend that the offers are of the program. Here they are one law, over what kind of jump it is. Each kind takes N.Means and gives N.Means, so one jump of the
# machine is one of them, or some of them one after another:
#   a call, a value for a frame that nobody watches, or for one whose entry goes away (Pop)          runs
#   Rt.eval or Rt.apply gives back the value that it was called with, to the frame below              values
#   Rt.eval, Rt.apply or Rt.call goes over into another call, with no step of Flow (Ends.pass)       passes
#   the first jump of the own work, in the frame of the offer                                        enters
#   a fork gets its record in Show                                                                   offers, closes
#   the board says that a lane has it                                                                given
#   the call beside of the frame of the last entry (Beside): the value is there (Deliver.last)       waits, gets
#     nobody will say it (3), or it is given up                                                      runs, with this entry in more
#     nobody will say it, and the task waits already (3 in the dispatch of the stop)                 again
#     a helper leaves (Leave), or the first lane parks (Park)                                        waits
#     the first lane runs it itself                                                                  waits, alone
#   the first lane is back at its place (Park.pass)                                                  gets, or alone
#   Leave.end: the value is there, or it is not                                                      gets, or left
#   Finish: the value is said, or the task that was left goes on with it (Adopt)                     said, or said and gets
#   Late                                                                                             late
#   Enter                                                                                            takes
#   GiveUp                                                                                           drops
# The proof: lanes_jump_tasks_proof.bend.

import Base
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_then.bend as Th
import ../../../../Compiler/Select/proofs/lanes_flag.bend as Fg
import ./lanes_state.bend as T
import ./lanes_tasks.bend as S
import ./lanes_all.bend as A
import ./lanes_far.bend as Fr
import ./lanes_now.bend as N
import ./lanes_live.bend as V
import ./lanes_offer_real.bend as Of
import ./lanes_small.bend as Sm

def Entries() -> Data:
  List<&2, T.Entry>

def Saids() -> Data:
  List<&2, T.Said>

# The kinds
# ---------

# own: what the task is for; l: its lane; es: its entries. i, u: the way of Flow, as Ss.Ends.call has it
type Jump is Data:
  # from the call c to the call d. The entries more, the last ones, go away
  Jump.runs{own: Maybe<&2, T.Own>, l: Nat, c: Ss.Call, d: Ss.Call, i: Nat, u: Fl.State, es: Entries(), more: Entries()}
  # the call c does nothing but give the value v to the frames that wait: this is the call that gives it
  Jump.values{own: Maybe<&2, T.Own>, l: Nat, c: Ss.Call, v: Fl.Val, es: Entries()}
  # the call c goes over into the call d, with no step of Flow
  Jump.passes{own: Maybe<&2, T.Own>, l: Nat, c: Ss.Call, d: Ss.Call, es: Entries()}
  # the lane is in the frame of its own offer, and comes to the call beside, where it makes the call d
  Jump.enters{id: Nat, o: T.Offer, fs: T.Frames(), l: Nat, d: Ss.Call, i: Nat, u: Fl.State, es: Entries()}
  # the frame of the last entry got the value x, and Flow comes to the call beside, where it makes the call d. Another lane has this call, so the task waits
  Jump.waits{own: Maybe<&2, T.Own>, l: Nat, x: Fl.Val, id: Nat, o: T.Offer, q: T.Phase, fs: T.Frames(), d: Ss.Call, i: Nat, u: Fl.State, es: Entries()}
  # the offer id, for which the task waits, has the value y: the lane l goes on with it. vs, ws: the values before and behind this one. Nobody else wants it, so it is used up
  Jump.gets{own: Maybe<&2, T.Own>, h: T.Hand, id: Nat, o: T.Offer, r: Nc.Beside, fs: T.Frames(), es: Entries(), l: Nat, q: T.Offer, y: Fl.Val, vs: Saids(), ws: Saids()}
  # the first lane does not wait longer, and is at the call d of the call beside
  Jump.alone{h: T.Hand, id: Nat, o: T.Offer, r: Nc.Beside, fs: T.Frames(), es: Entries(), d: Ss.Call}
  # nobody will say the value for which the task waits (3): the lane l makes the call d of the call beside in place of the other lane. The offer is over, so it has no entry
  Jump.again{own: Maybe<&2, T.Own>, h: T.Hand, id: Nat, o: T.Offer, r: Nc.Beside, fs: T.Frames(), es: Entries(), l: Nat, d: Ss.Call}
  # the first lane runs the call beside of the entry id itself, at the call c. Now its value y is there
  Jump.late{c: Ss.Call, es: Entries(), id: Nat, o: T.Offer, r: Nc.Beside, fs: T.Frames(), more: Entries(), q: T.Offer, y: Fl.Val, vs: Saids(), ws: Saids()}
  # the frame of o on the frames fs waits below the call c, and gets the record id
  Jump.offers{own: Maybe<&2, T.Own>, l: Nat, c: Ss.Call, es: Entries(), id: Nat, o: T.Offer, fs: T.Frames()}
  # the frame f on the frames fs waits too, but it is no offer
  Jump.closes{own: Maybe<&2, T.Own>, l: Nat, c: Ss.Call, es: Entries(), f: Fl.Frame, fs: T.Frames()}
  # the phase q of an entry becomes z
  Jump.given{own: Maybe<&2, T.Own>, h: T.Hand, p: T.Point, es: Entries(), id: Nat, o: T.Offer, q: T.Phase, z: T.Phase, fs: T.Frames(), more: Entries()}
  # the task of the lane l waits, and has no lane any more
  Jump.left{own: Maybe<&2, T.Own>, l: Nat, id: Nat, o: T.Offer, r: Nc.Beside, fs: T.Frames(), es: Entries()}
  # the lane l takes the offer id of this task
  Jump.takes{own: Maybe<&2, T.Own>, h: T.Hand, p: T.Point, es: Entries(), id: Nat, o: T.Offer, q: T.Phase, fs: T.Frames(), more: Entries(), l: Nat}
  # the own work of the lane l has its value y
  Jump.said{id: Nat, o: T.Offer, fs: T.Frames(), l: Nat, y: Fl.Val, es: Entries()}
  # the work of a helper does not count
  Jump.drops{own: T.Own, h: T.Hand, p: T.Point, es: Entries()}

# the task that the jump changes
def Jump.task(k: Jump) -> T.Task:
  match k:
    case Jump.runs{own, l, c, _, _, _, es, more}:
      T.Task{own, T.Hand.runs{l}, T.Point.call{c}, List.append(&2, T.Entry, es, more)}
    case Jump.values{own, l, c, _, es}:
      T.Task{own, T.Hand.runs{l}, T.Point.call{c}, es}
    case Jump.passes{own, l, c, _, es}:
      T.Task{own, T.Hand.runs{l}, T.Point.call{c}, es}
    case Jump.enters{+id, +o, +fs, l, _, _, _, es}:
      T.Task{Some{T.Own{id, o, fs}}, T.Hand.runs{l}, T.Point.call{T.Offer.enter(o, fs)}, es}
    case Jump.waits{own, l, x, id, +o, q, +fs, _, _, _, es}:
      T.Task{own, T.Hand.runs{l}, T.Point.call{Ss.Give.call(x, Con{T.Offer.frame(o), fs})}, List.append(&2, T.Entry, es, [T.Entry{id, o, q, fs}])}
    case Jump.gets{own, h, id, o, r, fs, es, _, _, _, _, _}:
      T.Task{own, h, T.Point.waits{id, o, r, fs}, es}
    case Jump.alone{h, id, o, r, fs, es, _}:
      T.Task{None{}, h, T.Point.waits{id, o, r, fs}, es}
    case Jump.again{own, h, id, o, r, fs, es, _, _}:
      T.Task{own, h, T.Point.waits{id, o, r, fs}, es}
    case Jump.late{c, es, id, o, r, fs, more, _, _, _, _}:
      T.Task{None{}, T.Hand.runs{0n}, T.Point.call{c}, List.append(&2, T.Entry, es, Con{T.Entry{id, o, T.Phase.self{r}, fs}, more})}
    case Jump.offers{own, l, c, es, _, _, _}:
      T.Task{own, T.Hand.runs{l}, T.Point.call{c}, es}
    case Jump.closes{own, l, c, es, _, _}:
      T.Task{own, T.Hand.runs{l}, T.Point.call{c}, es}
    case Jump.given{own, h, p, es, id, o, q, _, fs, more}:
      T.Task{own, h, p, List.append(&2, T.Entry, es, Con{T.Entry{id, o, q, fs}, more})}
    case Jump.left{own, l, id, o, r, fs, es}:
      T.Task{own, T.Hand.leaves{l}, T.Point.waits{id, o, r, fs}, es}
    case Jump.takes{own, h, p, es, id, o, q, fs, more, _}:
      T.Task{own, h, p, List.append(&2, T.Entry, es, Con{T.Entry{id, o, q, fs}, more})}
    case Jump.said{id, +o, +fs, l, y, es}:
      T.Task{Some{T.Own{id, o, fs}}, T.Hand.runs{l}, T.Point.call{Ss.Give.call(y, Nc.Beside.frames(T.Offer.beside(o), fs))}, es}
    case Jump.drops{own, h, p, es}:
      T.Task{Some{own}, h, p, es}

# What a jump asks
# ----------------

# a frame gets a value with this call
def Call.gives(c: Ss.Call) -> Bool:
  match c:
    case Ss.Call.block{_, Fl.Way.frame{}, Fl.Val.con{_, _}, _}:
      True{}
    case _:
      False{}

def Len(fs: T.Frames()) -> Nat:
  List.length(&2, Fl.Frame, fs)

# how many frames wait at the last entry, with its own; n: those of the own work
def Entries.deep(es: Entries(), n: Nat) -> Nat:
  N.Entries.deep(es, n)

# the first one of these entries is at the frames js
def First.watches(es: Entries(), +js: T.Frames()) -> Data:
  match es:
    case Nil{}:
      Empty
    case Con{e, _}:
      {T.Entry.watch(e) == js : T.Frames()}

# No entry that stays is at a frame that gets a value now: no frame gets one, or the last one of es is below this frame, or the entry after it is at this frame
def Runs.past(+bs: T.Blocks(), +own: Maybe<&2, T.Own>, +c: Ss.Call, +es: Entries(), more: Entries()) -> Data:
  Gc.Alt(Gc.Le(Len(T.Call.frames(c)), Len(S.Call.rest(bs, c))), Gc.Alt(Gc.Le(1n+Entries.deep(es, T.Own.depth(own)), Len(T.Call.frames(c))), First.watches(more, T.Call.frames(c))))

# as S.Hop
def Hop(+bs: T.Blocks(), +i: Nat, +u: Fl.State, +c: Ss.Call, +d: Ss.Call) -> Data:
  Gc.And(Fg.Goes(i, bs, Ss.Call.step(bs, c), u), Gc.And({Fl.State.step(bs, u) == Ss.Call.step(bs, d) : Fl.Step}, Th.Ends.in(u, d)))

# the blocks of the program are those of Rt.apply too
def Rt.there(+bs: T.Blocks()) -> Data:
  Gc.And({Fl.Block.find(bs, Fl.Rt.apply(False{})) == Some{Fl.Block.apply(False{})} : Maybe<&2, Fl.Block>}, {Fl.Block.find(bs, Fl.Rt.apply(True{})) == Some{Fl.Block.apply(True{})} : Maybe<&2, Fl.Block>})

# the values with x between vs and ws
def Saids.at(vs: Saids(), x: T.Said, ws: Saids()) -> Saids():
  List.append(&2, T.Said, vs, Con{x, ws})

# the lane l has no task
def Lane.none(+ts: A.Tasks(), +l: Nat) -> Data:
  {T.Nats.has(T.Tasks.lanes(ts), l) == False{} : Bool}

def Ids.none(+xs: List<&2, Nat>, +id: Nat) -> Data:
  {T.Nats.has(xs, id) == False{} : Bool}

# the lane l may run the task: the first lane runs the program
def Lane.suits(own: Maybe<&2, T.Own>, +l: Nat) -> Data:
  match own:
    case None{}:
      {l == 0n : Nat}
    case Some{_}:
      Unit

# the lane l goes on with a task whose hand was h: this lane left it just now, or no task has this lane
def Lane.goes(h: T.Hand, +ts: A.Tasks(), +l: Nat) -> Data:
  Gc.Alt({h == T.Hand.leaves{l} : T.Hand}, Lane.none(ts, l))

# the frame f on the frames fs waits below the call c, and is above the last entry
def Frame.waits(+own: Maybe<&2, T.Own>, +c: Ss.Call, +es: Entries(), +f: Fl.Frame, +fs: T.Frames()) -> Data:
  Gc.And(N.On(T.Call.frames(c), Con{f, fs}), Gc.Le(Entries.deep(es, T.Own.depth(own)), Len(fs)))

# all numbers that somebody speaks of
def Numbers(+ts: A.Tasks(), +ss: Saids()) -> List<&2, Nat>:
  A.Names.ids(List.append(&2, T.Named, A.Tasks.names(ts), T.Saids.named(ss)))

# bs: the program. ts, ss: the tasks and the values before the jump
def Jump.asks(k: Jump, +bs: T.Blocks(), +ts: A.Tasks(), +ss: Saids()) -> Data:
  match k:
    case Jump.runs{+own, _, +c, +d, +i, +u, +es, +more}:
      Gc.And(Fr.Far(bs, i, u, Ss.Call.step(bs, c), d), Gc.And(T.Call.suits(bs, d), Runs.past(bs, own, c, es, more)))
    case Jump.values{_, _, +c, +v, _}:
      Gc.And({Ss.Call.step(bs, c) == Fl.Step.ret(bs, v, T.Call.frames(c)) : Fl.Step}, Gc.And({Call.gives(c) == False{} : Bool}, {Ss.Call.is_good(Ss.Give.call(v, T.Call.frames(c))) == True{} : Bool}))
    case Jump.passes{_, _, +c, +d, _}:
      Gc.And({Ss.Call.step(bs, c) == Ss.Call.step(bs, d) : Fl.Step}, Gc.And(Th.Goes.over(c, d), Gc.And(T.Call.suits(bs, d), Rt.there(bs))))
    case Jump.enters{_, +o, +fs, _, +d, +i, +u, _}:
      Gc.And(T.Offer.comes(bs, o), Gc.And(Hop(bs, i, u, T.Offer.enter(o, fs), d), T.Call.suits(bs, d)))
    case Jump.waits{_, _, +x, _, +o, +q, +fs, +d, +i, +u, _}:
      Gc.And(T.Offer.comes(bs, o), Gc.And(Hop(bs, i, u, Ss.Give.call(x, Con{T.Offer.frame(o), fs}), d), Gc.And(T.Call.suits(bs, d), {S.Phase.is_self(q) == False{} : Bool})))
    case Jump.gets{+own, +h, +id, _, _, _, _, +l, +q, +y, +vs, +ws}:
      Gc.And({ss == Saids.at(vs, T.Said{id, q, y}, ws) : Saids()}, Gc.And(Lane.suits(own, l), Lane.goes(h, ts, l)))
    case Jump.alone{_, _, _, +r, +fs, _, +d}:
      Gc.And(N.Makes(bs, r, fs, d), Gc.And(T.Call.suits(bs, d), Lane.none(ts, 0n)))
    case Jump.again{+own, +h, _, _, +r, +fs, _, +l, +d}:
      Gc.And(N.Makes(bs, r, fs, d), Gc.And(T.Call.suits(bs, d), Gc.And(Lane.suits(own, l), Lane.goes(h, ts, l))))
    case Jump.late{_, _, +id, _, _, _, _, +q, +y, +vs, +ws}:
      {ss == Saids.at(vs, T.Said{id, q, y}, ws) : Saids()}
    case Jump.offers{+own, _, +c, +es, +id, +o, +fs}:
      Gc.And(T.Offer.fine(bs, o), Gc.And(Frame.waits(own, c, es, T.Offer.frame(o), fs), Ids.none(Numbers(ts, ss), id)))
    case Jump.closes{+own, _, +c, +es, +f, +fs}:
      Frame.waits(own, c, es, f, fs)
    case Jump.given{_, _, _, _, _, _, +q, +z, _, _}:
      Gc.And({S.Phase.is_self(q) == False{} : Bool}, {S.Phase.is_self(z) == False{} : Bool})
    case Jump.left{_, _, _, _, _, _, _}:
      Unit
    case Jump.takes{_, _, _, _, +id, _, +q, _, _, +l}:
      Gc.And({S.Phase.is_self(q) == False{} : Bool}, Gc.And(Lane.none(ts, l), Ids.none(List.append(&2, Nat, T.Tasks.owns(ts), T.Said.ids(ss)), id)))
    case Jump.said{_, +o, +fs, _, +y, _}:
      +gs = Nc.Beside.frames(T.Offer.beside(o), fs)
      N.Comes.above(bs, T.Beside.go(T.Offer.beside(o), fs), Ss.Call.step(bs, Ss.Give.call(y, gs)), gs)
    case Jump.drops{_, _, _, _}:
      Unit

# What a jump asks for the words of its call: where the lanes say nothing of a state that makes the call, or of the value that a frame gets, the call itself has no more words than the run of the program (./lanes_small.bend)
def Jump.words(k: Jump, +bs: T.Blocks(), +s: Fl.Step) -> Data:
  match k:
    case Jump.values{+own, _, +c, +v, _}:
      Of.Small.at(own, T.Point.call{Ss.Give.call(v, T.Call.frames(c))}, bs, s)
    case Jump.gets{+own, _, _, _, +r, +fs, _, _, _, +y, _, _}:
      Of.Small.at(own, T.Point.call{Ss.Give.call(y, Nc.Beside.frames(r, fs))}, bs, s)
    case Jump.alone{_, _, _, _, _, _, +d}:
      Sm.Small(bs, s, d)
    case Jump.again{+own, _, _, _, _, _, _, _, +d}:
      Of.Small.at(own, T.Point.call{d}, bs, s)
    case Jump.late{_, _, _, _, +r, +fs, _, _, +y, _, _}:
      Sm.Small(bs, s, Ss.Give.call(y, Nc.Beside.frames(r, fs)))
    case _:
      Unit

# What a jump gives
# -----------------

# what the lanes do is what the program does, as N.Means
def Means(+bs: T.Blocks(), +s: Fl.Step, +a: T.All) -> Type:
  T.All.fine(bs, s, a) & N.All.real(a, bs, s)

# the hand of a task that begins to wait: the first lane parks the program, and a helper leaves
def Hand.waits(own: Maybe<&2, T.Own>, +l: Nat) -> T.Hand:
  match own:
    case None{}:
      T.Hand.parks{}
    case Some{_}:
      T.Hand.leaves{l}

# the first lane has no task, once it parked the program
def Hand.away(own: Maybe<&2, T.Own>, +ts: A.Tasks()) -> Data:
  match own:
    case None{}:
      Lane.none(ts, 0n)
    case Some{_}:
      Unit

def Lanes.none(ls: List<&2, Nat>, +ts: A.Tasks()) -> Data:
  match ls:
    case Nil{}:
      Unit
    case Con{+l, rest}:
      Gc.And(Lane.none(ts, l), Lanes.none(rest, ts))

# a task after the first one
def Tasks.add(ts: A.Tasks(), t: T.Task) -> A.Tasks():
  match ts:
    case Nil{}:
      Nil{}
    case Con{u, rest}:
      Con{u, Con{t, rest}}

# the task becomes u
def Becomes(+bs: T.Blocks(), +s: Fl.Step, +xs: A.Tasks(), +u: T.Task, +ys: A.Tasks(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>) -> Type:
  Means(bs, s, T.All{A.Tasks.at(xs, u, ys), ss, ck})

# xs, ys: the tasks before and behind the one of the jump
def Jump.gives(k: Jump, +bs: T.Blocks(), +s: Fl.Step, +xs: A.Tasks(), +ys: A.Tasks(), +ss: Saids(), +ck: Maybe<&2, Ss.Call>) -> Type:
  match k:
    case Jump.runs{+own, +l, _, +d, _, _, +es, _}:
      Becomes(bs, s, xs, T.Task{own, T.Hand.runs{l}, T.Point.call{d}, es}, ys, ss, ck)
    case Jump.values{+own, +l, +c, +v, +es}:
      Becomes(bs, s, xs, T.Task{own, T.Hand.runs{l}, T.Point.call{Ss.Give.call(v, T.Call.frames(c))}, es}, ys, ss, ck)
    case Jump.passes{+own, +l, _, +d, +es}:
      Becomes(bs, s, xs, T.Task{own, T.Hand.runs{l}, T.Point.call{d}, es}, ys, ss, ck)
    case Jump.enters{+id, +o, +fs, +l, +d, _, _, +es}:
      Becomes(bs, s, xs, T.Task{Some{T.Own{id, o, fs}}, T.Hand.runs{l}, T.Point.call{d}, es}, ys, ss, ck)
    case Jump.waits{+own, +l, +x, +id, +o, _, +fs, +d, _, _, +es}:
      Sigma<&2, &1, Nc.Beside, r => Becomes(bs, s, xs, T.Task{own, Hand.waits(own, l), T.Point.waits{id, o, r, fs}, es}, ys, ss, ck) &
        N.Makes(bs, r, fs, d) &
          Hp.Ex(Nat, n => {Nc.Frame.beside(n, bs, [0n], T.Offer.frame(o), x) == Some{r} : Maybe<&2, Nc.Beside>}) & Hand.away(own, A.Tasks.at(xs, T.Task{own, Hand.waits(own, l), T.Point.waits{id, o, r, fs}, es}, ys))>
    case Jump.gets{+own, _, +id, _, +r, +fs, +es, +l, _, +y, +vs, +ws}:
      Becomes(bs, s, xs, T.Task{own, T.Hand.runs{l}, T.Point.call{Ss.Give.call(y, Nc.Beside.frames(r, fs))}, es}, ys, List.append(&2, T.Said, vs, ws), ck) &
        Ids.none(T.Tasks.wants(A.Tasks.at(xs, T.Task{own, T.Hand.runs{l}, T.Point.call{Ss.Give.call(y, Nc.Beside.frames(r, fs))}, es}, ys)), id)
    case Jump.alone{_, +id, +o, +r, +fs, +es, +d}:
      Becomes(bs, s, xs, T.Task{None{}, T.Hand.runs{0n}, T.Point.call{d}, List.append(&2, T.Entry, es, [T.Entry{id, o, T.Phase.self{r}, fs}])}, ys, ss, ck)
    case Jump.again{+own, _, _, _, _, _, +es, +l, +d}:
      Becomes(bs, s, xs, T.Task{own, T.Hand.runs{l}, T.Point.call{d}, es}, ys, ss, ck)
    case Jump.late{_, +es, +id, _, +r, +fs, _, _, +y, +vs, +ws}:
      Becomes(bs, s, xs, T.Task{None{}, T.Hand.runs{0n}, T.Point.call{Ss.Give.call(y, Nc.Beside.frames(r, fs))}, es}, ys, List.append(&2, T.Said, vs, ws), ck) &
        Ids.none(T.Tasks.wants(A.Tasks.at(xs, T.Task{None{}, T.Hand.runs{0n}, T.Point.call{Ss.Give.call(y, Nc.Beside.frames(r, fs))}, es}, ys)), id)
    case Jump.offers{+own, +l, +c, +es, +id, +o, +fs}:
      Becomes(bs, s, xs, T.Task{own, T.Hand.runs{l}, T.Point.call{c}, List.append(&2, T.Entry, es, [T.Entry{id, o, T.Phase.open{}, fs}])}, ys, ss, ck)
    case Jump.closes{+own, +l, +c, +es, +f, +fs}:
      Becomes(bs, s, xs, T.Task{own, T.Hand.runs{l}, T.Point.call{c}, List.append(&2, T.Entry, es, [T.Entry.closed{f, fs}])}, ys, ss, ck)
    case Jump.given{+own, +h, +p, +es, +id, +o, _, +z, +fs, +more}:
      Becomes(bs, s, xs, T.Task{own, h, p, List.append(&2, T.Entry, es, Con{T.Entry{id, o, z, fs}, more})}, ys, ss, ck)
    case Jump.left{+own, +l, +id, +o, +r, +fs, +es}:
      Becomes(bs, s, xs, T.Task{own, T.Hand.left{}, T.Point.waits{id, o, r, fs}, es}, ys, ss, ck) & Lane.none(A.Tasks.at(xs, T.Task{own, T.Hand.left{}, T.Point.waits{id, o, r, fs}, es}, ys), l)
    case Jump.takes{+own, +h, +p, +es, +id, +o, +q, +fs, +more, +l}:
      Means(bs, s, T.All{Tasks.add(A.Tasks.at(xs, T.Task{own, h, p, List.append(&2, T.Entry, es, Con{T.Entry{id, o, q, fs}, more})}, ys), T.Task.new(id, o, fs, l)), ss, ck})
    case Jump.said{+id, +o, _, +l, +y, _}:
      Means(bs, s, T.All{List.append(&2, T.Task, xs, ys), Con{T.Said{id, o, y}, ss}, ck}) & Lane.none(List.append(&2, T.Task, xs, ys), l)
    case Jump.drops{_, +h, _, _}:
      Means(bs, s, T.All{List.append(&2, T.Task, xs, ys), ss, ck}) & Lanes.none(T.Hand.lane(h), List.append(&2, T.Task, xs, ys))

# LAW: AT EACH JUMP THE LANES STILL DO WHAT THE PROGRAM DOES. s: the start of the turn
def Jump.law() -> Type:
  @+bs: T.Blocks() -> @+s: Fl.Step -> @+k: Jump -> @+xs: A.Tasks() -> @+ys: A.Tasks() -> @+ss: Saids() -> @+ck: Maybe<&2, Ss.Call> ->
    V.Right(bs, s) -> Means(bs, s, T.All{A.Tasks.at(xs, Jump.task(k), ys), ss, ck}) -> Jump.asks(k, bs, A.Tasks.at(xs, Jump.task(k), ys), ss) -> Jump.words(k, bs, s) -> Jump.gives(k, bs, s, xs, ys, ss, ck)

# A stop, the way back and a new checkpoint change all tasks, or none
# --------------------------------------------------------------------

def Stop.law() -> Type:
  @+bs: T.Blocks() -> @+s: Fl.Step -> @+a: T.All -> Means(bs, s, a) -> Means(bs, s, T.All.stop(a))

def Back.law() -> Type:
  @+bs: T.Blocks() -> @+s: Fl.Step -> @+a: T.All -> Means(bs, s, a) -> Means(bs, s, T.All.back(a))

def Check.law() -> Type:
  @+bs: T.Blocks() -> @+s: Fl.Step -> @+c: Ss.Call -> @+es: Entries() -> @+ts: A.Tasks() -> @+ss: Saids() -> @+ck: Maybe<&2, Ss.Call> ->
    Means(bs, s, T.All{Con{T.Task{None{}, T.Hand.runs{0n}, T.Point.call{c}, es}, ts}, ss, ck}) -> Means(bs, s, T.All{Con{T.Task{None{}, T.Hand.runs{0n}, T.Point.call{c}, es}, ts}, ss, Some{c}})

# This Means is N.Means
def means(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +a: T.All) -> {N.Means(N.Turn{g, q, s, r, e, w}, a) == Means(N.Prog.blocks(g), s, a) : Type}:
  {==}
