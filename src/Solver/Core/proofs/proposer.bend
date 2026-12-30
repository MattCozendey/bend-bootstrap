import Base
import ../../../Book/impl.bend as Bk
import ../../../solver_contract/spec.bend as Contract
import ../../spec.bend as S
import ../solver_laws.bend as Sl
import ../proposal.bend as Pr
import ../solver.bend as V
import ../search.bend as F
import ../solver_spec.bend as Sp

# Only the operations are static. The value of X stays linear in the session.
type Proposer<-X: Type> is Type:
  Proposer{
    make: List<&2, Bk.Def> -> X,
    edit: X -> Sl.Change -> List<&2, Bk.Def> -> X,
    propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>,
    steps: U32 -> U32
  }

def make(-X: Type, ops: Proposer<X>) -> List<&2, Bk.Def> -> X:
  match ops:
    case Proposer{make, _, _, _}: make

def edit(-X: Type, ops: Proposer<X>) -> X -> Sl.Change -> List<&2, Bk.Def> -> X:
  match ops:
    case Proposer{_, edit, _, _}: edit

def propose(-X: Type, ops: Proposer<X>) -> X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>:
  match ops:
    case Proposer{_, _, propose, _}: propose

def steps(-X: Type, ops: Proposer<X>) -> U32 -> U32:
  match ops:
    case Proposer{_, _, _, steps}: steps

def solver(~X: Type, ~ops: Proposer<X>) -> Sl.Solver():
  Sp.solver(~X, ~make(X, ops), ~edit(X, ops), ~propose(X, ops), ~steps(X, ops))

def Step.go(~X: Type, ~ops: Proposer<X>, +c: V.Compiled, held: Maybe<&1, F.Held<X>>, asks: List<&2, List<&2, List<&2, Word(8n)>>>, +fuel: U32) -> F.Step<X>:
  F.Step.go(~X, ~make(X, ops), ~edit(X, ops), ~propose(X, ops), ~steps(X, ops), c, held, asks, fuel)

def Steps.go(~X: Type, ~ops: Proposer<X>, m: Nat, +qs: List<&2, S.Question>, asks: List<&2, List<&2, List<&2, Word(8n)>>>, n: Nat, s: F.Step<X>) -> F.Step<X>:
  F.Steps.go(~X, ~make(X, ops), ~edit(X, ops), ~propose(X, ops), ~steps(X, ops), m, qs, asks, n, s)

def Steps.all(~X: Type, ~ops: Proposer<X>, again: Bool, m: Nat, +c: V.Compiled, held: Maybe<&1, F.Held<X>>, +qs: List<&2, S.Question>, fuel: U32) -> F.Step<X>:
  F.Steps.all(~X, ~make(X, ops), ~edit(X, ops), ~propose(X, ops), ~steps(X, ops), again, m, c, held, qs, fuel)

def Solver.page.paid(~X: Type, ~ops: Proposer<X>, r: V.Paid & V.Stay, held: Maybe<&1, F.Held<X>>, m: Nat, room: Bool, +batch: List<&2, S.Question>, left: List<&2, S.Question>, next: Nat, +again: Bool) -> Contract.Solved<V.Page, F.Session<X>>:
  F.Solver.page.paid(~X, ~make(X, ops), ~edit(X, ops), ~propose(X, ops), ~steps(X, ops), r, held, m, room, batch, left, next, again)

def Solver.page(~X: Type, ~ops: Proposer<X>, s: F.Session<X>, fuel: U32, limits: Contract.Limits) -> Contract.Solved<V.Page, F.Session<X>>:
  F.Solver.page(~X, ~make(X, ops), ~edit(X, ops), ~propose(X, ops), ~steps(X, ops), s, fuel, limits)
