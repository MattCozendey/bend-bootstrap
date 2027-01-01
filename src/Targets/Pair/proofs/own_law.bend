# The text of the law of the run that ships
# =========================================
#
# own_shipped.bend proves it.

import Base
import ../../../Shared/tree.bend as Tr
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../Model/raw.bend as Raw
import ../Model/raw_loop.bend as Rl
import ../Model/raw_fall.bend as Rf
import ../Model/shipped.bend as Sh
import ../instances.bend as I
import ../steps.bend as St
import ../top.bend as To
import ./own_links.bend as Re
import ./own_loop.bend as Ol

# the ends of a module that the host answers with the ordinary program. halt is the result. not_done is left out, since the host then
# ends with not_done and does not run the ordinary program
def is_stop(o: Oc.Outcome) -> Bool:
  match o:
    case Oc.Outcome.halt{_, _}: False{}
    case Oc.Outcome.not_done{}: False{}
    case _: True{}

# the end of the loop of the model within f requests
def loop(+f: Nat, +roles: Tr.Tree<Maybe<&2, I.X>>, +x: I.X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +vs: List<&2, Raw.Raw.Seen>) -> Oc.Outcome:
  Ol.by_loop(~To.Top, ~To.Top.next, f, roles, x, i, rs, To.Top.start(St.cap(), St.slots()), vs)

# the end of the ordinary program on the input and the responses, after the requests that the loop has sent within f requests
def ordinary(+f: Nat, +roles: Tr.Tree<Maybe<&2, I.X>>, +x: I.X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +vs: List<&2, Raw.Raw.Seen>) -> Oc.Outcome:
  Rf.fall(~I.X, ~I.restore, x, i, rs, Rf.sent(~I.X, Rf.reached(~I.X, ~I.read, ~I.step, ~I.restore, ~To.Top, ~To.Top.next, f, roles, x, i, rs, Re.links(), To.Top.start(St.cap(), St.slots()), vs)))

# First half: for each number of rounds g. Second half: when the loop ends within f requests, 2 * f + 1 rounds are enough for its end
def Ships() -> Type:
  @+roles: Tr.Tree<Maybe<&2, I.X>> -> @+x: I.X -> @+i: T.Bytes() -> @+rs: List<&2, T.Bytes()> -> @+vs: List<&2, Raw.Raw.Seen> ->
  @+n: Nat -> @+o: Oc.Outcome -> @+stops: {is_stop(o) == True{} : Bool} -> @+g: Nat ->
    (Sigma<Nat, f => Either<{Sh.run.stopped(g, n, o, Raw.Raw.Plan{roles, x, i, rs}, vs) == loop(f, roles, x, i, rs, vs) : Oc.Outcome},
        {Sh.run.stopped(g, n, o, Raw.Raw.Plan{roles, x, i, rs}, vs) == ordinary(f, roles, x, i, rs, vs) : Oc.Outcome}>> &
      (@+f: Nat -> {Nat.is_le(1n+Nat.add(f, f), g) == True{} : Bool} -> {Rl.is_done(loop(f, roles, x, i, rs, vs)) == True{} : Bool} ->
        Either<{Sh.run.stopped(g, n, o, Raw.Raw.Plan{roles, x, i, rs}, vs) == loop(f, roles, x, i, rs, vs) : Oc.Outcome},
          Sigma<Nat, e => {Sh.run.stopped(g, n, o, Raw.Raw.Plan{roles, x, i, rs}, vs) == ordinary(e, roles, x, i, rs, vs) : Oc.Outcome}>>))
