# The end of a turn
# =================
#
# A task that comes to the frame below all others gives the value of the whole program: the machine puts Wish at 2 there and stops all lanes. This task is the
# program itself, the first lane runs it, and it has no offer. So the stop leaves only it, and the next turn starts with one lane and nothing else.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_state.bend as T
import ./lanes_all.bend as S

# the state of one lane at the call c
def Alone(+c: Ss.Call) -> T.All:
  T.All{[T.Task{None{}, T.Hand.runs{0n}, T.Point.call{c}, Nil{}}], Nil{}, None{}}

# STATEMENT: the task t between the tasks xs and ys ends with the value v
def End.fine() -> Type:
  @+bs: T.Blocks() -> @+s: Fl.Step -> @+xs: S.Tasks() -> @+own: Maybe<&2, T.Own> -> @+h: T.Hand -> @+v: Fl.Val -> @+es: List<&2, T.Entry> -> @+ys: S.Tasks() -> @+ss: List<&2, T.Said> -> @+ck: Maybe<&2, Ss.Call> ->
    T.All.fine(bs, s, T.All{S.Tasks.at(xs, T.Task{own, h, T.Point.call{Ss.Call.done{v}}, es}, ys), ss, ck}) ->
      {xs == Nil{} : S.Tasks()} & {T.Task{own, h, T.Point.call{Ss.Call.done{v}}, es} == T.Task{None{}, T.Hand.runs{0n}, T.Point.call{Ss.Call.done{v}}, Nil{}} : T.Task} &
        {T.All.stop(T.All{S.Tasks.at(xs, T.Task{own, h, T.Point.call{Ss.Call.done{v}}, es}, ys), ss, ck}) == Alone(Ss.Call.done{v}) : T.All} &
        T.Comes(bs, s, Fl.Step.done{v}) & {Fl.Val.is_term(v) == True{} : Bool} & (@+n: Nat -> @+w: Fl.Val -> {Fl.State.run(n, bs, s) == Fl.Step.done{w} : Fl.Step} -> {w == v : Fl.Val})

# STATEMENT: the next turn starts at the call c with one lane
def Start.fine() -> Type:
  @+bs: T.Blocks() -> @+c: Ss.Call -> {Ss.Call.is_good(c) == True{} : Bool} -> T.All.fine(bs, Ss.Call.step(bs, c), Alone(c))
