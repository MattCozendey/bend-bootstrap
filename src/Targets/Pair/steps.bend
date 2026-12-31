# The coordinator that ships
# ==========================
#
# The coordinator of a pair (top.bend) on the operations of its host (low.bend). Its links copy, as raw.bend does.

import Base
import ../shared/target.bend as T
import ../shared/reach.bend as R
import ./Model/host.bend as H
import ./control.bend as Ct
import ./low.bend as Lo
import ./top.bend as To

def State() -> Data:
  Lo.Low<To.Top>

# about the most bytes that go to a role at once
def cap() -> Nat:
  U32.to_nat(16777216)

# how many calls and blocks the helper has room for
def slots() -> U32:
  65536

def start() -> State():
  Lo.Low.start(~To.Top, To.Top.start(cap(), slots()), Ct.Links.pair(R.Links{R.Reach.never{}, R.Reach.never{}}))

def step(s: State(), a: T.Bytes()) -> H.Pulse<State()>:
  Lo.Low.step(~To.Top, ~To.Top.next, s, a)
