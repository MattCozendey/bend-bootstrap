import Base
import ../../../solver_contract/spec.bend as Contract
import ../../../Book/impl.bend as Bk
import ../../spec.bend as S
import ../proposal.bend as Pr
import ../search.bend as F
import ../solver.bend as V
import ../solver_laws.bend as Sl
import ../solver_spec.bend as Sp
import ../turns.bend as T

# What makes the proposals
# ========================
#
# The solver (../solver_spec.bend: solver) is given a state X of a proposer, and how to make one, change it, ask it, and
# what a turn of it costs. The proofs take the four as one thing.

type Maker<-X: Type> is Type:
  Maker{make: List<&2, Bk.Def> -> X, edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, steps: U32 -> U32}

def make(-X: Type, ma: Maker<X>) -> (List<&2, Bk.Def> -> X):
  match ma:
    case Maker{make, _, _, _}:
      make

def edit(-X: Type, ma: Maker<X>) -> (X -> Sl.Change -> List<&2, Bk.Def> -> X):
  match ma:
    case Maker{_, edit, _, _}:
      edit

def propose(-X: Type, ma: Maker<X>) -> (X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>):
  match ma:
    case Maker{_, _, propose, _}:
      propose

def steps(-X: Type, ma: Maker<X>) -> (U32 -> U32):
  match ma:
    case Maker{_, _, _, steps}:
      steps

# The solver with this maker
# --------------------------

def held(~X: Type, ~ma: Maker<X>, held: Maybe<&1, F.Held<X>>, +ks: List<&2, List<&2, Word(8n)>>, +filled: List<&2, Sl.Choice>, +ds: List<&2, Bk.Def>) -> X:
  F.Held.for(~X, ~make(X, ma), ~edit(X, ma), held, ks, filled, ds)

def step_of(~X: Type, ~ma: Maker<X>, next: T.Next, c: V.Compiled, held: Maybe<&1, F.Held<X>>, fuel: U32) -> F.Step<X>:
  F.Step.of(~X, ~make(X, ma), ~edit(X, ma), ~propose(X, ma), next, c, held, fuel)

def step(~X: Type, ~ma: Maker<X>, +c: V.Compiled, held: Maybe<&1, F.Held<X>>, asks: List<&2, List<&2, List<&2, Word(8n)>>>, +fuel: U32) -> F.Step<X>:
  F.Step.go(~X, ~make(X, ma), ~edit(X, ma), ~propose(X, ma), ~steps(X, ma), c, held, asks, fuel)

def steps_go(~X: Type, ~ma: Maker<X>, m: Nat, +qs: List<&2, S.Question>, asks: List<&2, List<&2, List<&2, Word(8n)>>>, n: Nat, s: F.Step<X>) -> F.Step<X>:
  F.Steps.go(~X, ~make(X, ma), ~edit(X, ma), ~propose(X, ma), ~steps(X, ma), m, qs, asks, n, s)

def steps_all(~X: Type, ~ma: Maker<X>, again: Bool, m: Nat, +c: V.Compiled, held: Maybe<&1, F.Held<X>>, +qs: List<&2, S.Question>, fuel: U32) -> F.Step<X>:
  F.Steps.all(~X, ~make(X, ma), ~edit(X, ma), ~propose(X, ma), ~steps(X, ma), again, m, c, held, qs, fuel)

def paid(~X: Type, ~ma: Maker<X>, r: V.Paid & V.Stay, held: Maybe<&1, F.Held<X>>, m: Nat, room: Bool, +batch: List<&2, S.Question>, left: List<&2, S.Question>, next: Nat, +again: Bool) -> Contract.Solved<V.Page, F.Session<X>>:
  F.Solver.page.paid(~X, ~make(X, ma), ~edit(X, ma), ~propose(X, ma), ~steps(X, ma), r, held, m, room, batch, left, next, again)

def page(~X: Type, ~ma: Maker<X>, s: F.Session<X>, fuel: U32, limits: Contract.Limits) -> Contract.Solved<V.Page, F.Session<X>>:
  F.Solver.page(~X, ~make(X, ma), ~edit(X, ma), ~propose(X, ma), ~steps(X, ma), s, fuel, limits)

def solver(~X: Type, ~ma: Maker<X>) -> Sl.Solver():
  Sp.solver(~X, ~make(X, ma), ~edit(X, ma), ~propose(X, ma), ~steps(X, ma))
