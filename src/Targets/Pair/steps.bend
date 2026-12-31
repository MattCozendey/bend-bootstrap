# PLACEHOLDER, not the coordinator that ships
# ============================================
#
# These steps give no call to a helper, and let the ordinary program give the end. low.bend takes their place.

import Base
import ../shared/target.bend as T
import ../shared/outcome.bend as Oc
import ./Model/host.bend as H
import ./Model/raw.bend as Raw

def State() -> Data:
  Bool

def start() -> State():
  False{}

# the last word after the answer to the replay: 1 and the size of the result, whose handle is 1, or how the program stopped
def last(ns: Maybe<&2, List<&2, Nat>>) -> List<&2, Nat>:
  match ns:
    case Some{Con{1n, Con{n, Nil{}}}}: [1n, 1n, 0n, n]
    case Some{other}: other
    case None{}: Nil{}

def step(s: State(), a: T.Bytes()) -> H.Pulse<State()>:
  match s:
    case False{}: H.Pulse.reply{True{}, Raw.Raw.write([9n])}
    case True{}: H.Pulse.end{True{}, Oc.Outcome.halt{Nil{}, Raw.Raw.write(last(Raw.Raw.read(a)))}}
