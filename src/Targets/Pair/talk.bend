# The session of a program that goes on in steps
# ==============================================
#
# A turn is a request and what takes its answer to the next turn. A request without operations says that the next turn is the
# result, a list of bytes, as README 1.3 asks. So the type of a turn follows from the request before it, and the compiler reads
# the type of main without a run of the steps.

import Base
import ../shared/target.bend as T
import ../shared/outcome.bend as Oc
import ./Model/host.bend as H

# the type of the turn after the request q. L: the type of a turn that asks
def After(q: T.Bytes(), L: Type) -> Type:
  match q:
    case Nil{}: T.Bytes()
    case Con{_, _}: L

def last(~S: Data, p: H.Pulse<S>) -> T.Bytes():
  match p:
    case H.Pulse.end{_, Oc.Outcome.halt{_, bs}}: bs
    case _: Nil{}

# n: at most how many requests. After them the result is no bytes, so the host goes on without it (Raw.fall)
def talk(~L: Type, ~ask: @+q: T.Bytes() -> (T.Bytes() -> After(q, L)) -> L, ~S: Data, ~step: S -> T.Bytes() -> H.Pulse<S>, n: Nat, p: H.Pulse<S>) -> L:
  match n p:
    case 1n+m H.Pulse.reply{+s, Con{+x, +xs}}: ask(Con{x, xs})(a => talk(~L, ~ask, ~S, ~step, m, step(s)(a)))
    case 1n+_ H.Pulse.reply{+s, Nil{}}: ask(Nil{})(a => last(~S, step(s)(a)))
    case 1n+_ H.Pulse.end{_, _}: ask(Nil{})(a => Nil{})
    case 0n _: ask(Nil{})(a => Nil{})
