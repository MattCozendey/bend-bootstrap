import Base
import ../search_book.bend as B
import ../propose.bend as Pr
import ../solver_laws.bend as Sl
import ./proposer.bend as Ops

# Concrete instantiation shared by the program and the demand proofs.
def proposer() -> Ops.Proposer<B.Kept>:
  Ops.Proposer{Pr.Propose.make, Pr.Propose.edit, Pr.Propose, Pr.Propose.steps}

def solver() -> Sl.Solver():
  Ops.solver(~B.Kept, ~proposer())
