# The steps of the coordinator that ships
# =======================================
#
# UNFINISHED: it gives no call to a helper, and lets the ordinary program give the end. low.bend takes its place.

import Base
import ../shared/target.bend as T
import ../shared/outcome.bend as Oc
import ./Model/host.bend as H
import ./Model/raw.bend as Raw

def State() -> Data:
  Bool

def start() -> State():
  False{}

def ends(ns: List<&2, Nat>) -> H.Pulse<State()>:
  H.Pulse.end{True{}, Oc.Outcome.halt{Nil{}, Raw.Raw.write(ns)}}

# the answer to the replay: 1 and the size of the result, whose handle is 1, or how the program stopped
def answered(ns: Maybe<&2, List<&2, Nat>>) -> H.Pulse<State()>:
  match ns:
    case Some{Con{1n, Con{n, Nil{}}}}: ends([1n, 1n, 0n, n])
    case Some{other}: ends(other)
    case None{}: ends(Nil{})

def step(s: State(), a: T.Bytes()) -> H.Pulse<State()>:
  match s:
    case False{}: H.Pulse.reply{True{}, Raw.Raw.write([9n])}
    case True{}: answered(Raw.Raw.read(a))
