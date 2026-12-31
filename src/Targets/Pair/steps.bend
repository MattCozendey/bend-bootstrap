# The coordinator that ships
# ==========================
#
# The coordinator of a pair (top.bend) on the operations of its host (low.bend). Its links copy, as raw.bend does.
# Before its result it sends a request without operations, which no other step sends (talk.bend says why).

import Base
import ../shared/target.bend as T
import ../shared/outcome.bend as Oc
import ../shared/reach.bend as R
import ./Model/host.bend as H
import ./control.bend as Ct
import ./low.bend as Lo
import ./top.bend as To

type State is Data:
  State.runs{s: Lo.Low<To.Top>}
  State.ends{bs: T.Bytes()}

# about the most bytes that go to a role at once
def cap() -> Nat:
  U32.to_nat(16777216)

# how many calls and blocks the helper has room for
def slots() -> U32:
  65536

def start() -> State:
  State.runs{Lo.Low.start(~To.Top, To.Top.start(cap(), slots()), Ct.Links.pair(R.Links{R.Reach.never{}, R.Reach.never{}}))}

def told(p: H.Pulse<Lo.Low<To.Top>>) -> H.Pulse<State>:
  match p:
    case H.Pulse.reply{s, Con{x, xs}}: H.Pulse.reply{State.runs{s}, Con{x, xs}}
    case H.Pulse.end{_, Oc.Outcome.halt{_, bs}}: H.Pulse.reply{State.ends{bs}, Nil{}}
    case _: H.Pulse.reply{State.ends{Nil{}}, Nil{}}

def step(s: State, a: T.Bytes()) -> H.Pulse<State>:
  match s:
    case State.runs{t}: told(Lo.Low.step(~To.Top, ~To.Top.next, t, a))
    case State.ends{bs}: H.Pulse.end{State.ends{Nil{}}, Oc.Outcome.halt{Nil{}, bs}}
