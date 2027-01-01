# The end of a turn
# =================
#
# A task that comes to the frame below all others gives the value of the whole program: the machine puts Wish at 2 there and stops all lanes. This task is the
# program itself, the first lane runs it, and it has no offer. So the stop leaves only it, and the next turn starts with one lane and nothing else.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/lanes_flag.bend as Fg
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

def Step.is_over(s: Fl.Step) -> Bool:
  match s:
    case Fl.Step.next{_}:
      False{}
    case _:
      True{}

# STATEMENT: the program ends without a value. In the block of its call c Flow gets stuck, or is wrong. Then this is how Flow ends, and it ends in no other way. The
# machine returns no word to its start code then, whose status the host takes for the last one: it makes no dispatch after it. So the work of the other lanes counts
# for nothing, and no state of the lanes is needed after it. Work for an offer that ends like this is given up: Drop.fine of lanes_all.bend
def Over.fine() -> Type:
  @+bs: T.Blocks() -> @+s: Fl.Step -> @+xs: S.Tasks() -> @+h: T.Hand -> @+c: Ss.Call -> @+es: List<&2, T.Entry> -> @+ys: S.Tasks() -> @+ss: List<&2, T.Said> -> @+ck: Maybe<&2, Ss.Call> -> @+i: Nat -> @+u: Fl.State ->
    T.All.fine(bs, s, T.All{S.Tasks.at(xs, T.Task{None{}, h, T.Point.call{c}, es}, ys), ss, ck}) -> Fg.Goes(i, bs, Ss.Call.step(bs, c), u) -> {Step.is_over(Fl.State.step(bs, u)) == True{} : Bool} ->
      T.Comes(bs, s, Fl.State.step(bs, u)) & (@+n: Nat -> @+e: Fl.Step -> {Fl.State.run(n, bs, s) == e : Fl.Step} -> {Step.is_over(e) == True{} : Bool} -> {e == Fl.State.step(bs, u) : Fl.Step})
