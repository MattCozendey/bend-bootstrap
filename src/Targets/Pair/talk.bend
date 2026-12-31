# The session of a program that goes on in steps
# ==============================================
#
# A step gives a request and the next state, or the end. The type of what a turn stops at follows from the step: for a request it is
# the type A of the file that has the main, and for a result it is a list of bytes, as README 1.3 asks.

import Base
import ../shared/target.bend as T
import ../shared/outcome.bend as Oc
import ./Model/host.bend as H

def Last(o: Oc.Outcome) -> Type:
  match o:
    case Oc.Outcome.halt{_, _}: T.Bytes()
    case _: Unit

def last(o: Oc.Outcome) -> Last(o):
  match o:
    case Oc.Outcome.halt{_, bs}: bs
    case Oc.Outcome.yield{_}: Unit{}
    case Oc.Outcome.out_of_memory{}: Unit{}
    case Oc.Outcome.out_of_stack{}: Unit{}
    case Oc.Outcome.refused{}: Unit{}
    case Oc.Outcome.no_result{}: Unit{}
    case Oc.Outcome.unsupported{}: Unit{}
    case Oc.Outcome.trap{}: Unit{}
    case Oc.Outcome.not_done{}: Unit{}

# n: at most how many requests. After them it has no result, so the host goes on without it (Raw.fall)
def Rest(~A: (T.Bytes() -> Type) -> Type, ~S: Data, ~step: S -> T.Bytes() -> H.Pulse<S>, n: Nat, p: H.Pulse<S>) -> Type:
  match n p:
    case 0n H.Pulse.reply{_, _}: Unit
    case 1n+m H.Pulse.reply{+s, _}: A(a => Rest(~A, ~S, ~step, m, step(s)(a)))
    case 0n H.Pulse.end{_, o}: Last(o)
    case 1n+_ H.Pulse.end{_, o}: Last(o)

def talk(~A: (T.Bytes() -> Type) -> Type, ~ask: @-f: (T.Bytes() -> Type) -> @q: T.Bytes() -> @k: (@a: T.Bytes() -> f(a)) -> A(f),
  ~S: Data, ~step: S -> T.Bytes() -> H.Pulse<S>, n: Nat, p: H.Pulse<S>) -> Rest(~A, ~S, ~step, n, p):
  match n p:
    case 0n H.Pulse.reply{_, _}: Unit{}
    case 1n+m H.Pulse.reply{+s, q}: ask(a => Rest(~A, ~S, ~step, m, step(s)(a)), q, a => talk(~A, ~ask, ~S, ~step, m, step(s)(a)))
    case 0n H.Pulse.end{_, o}: last(o)
    case 1n+_ H.Pulse.end{_, o}: last(o)
