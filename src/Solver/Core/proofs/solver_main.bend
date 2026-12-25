import Base
import ../../../Book/impl.bend as Bk
import ../../impl.bend as S
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../solver_spec.bend as Sp
import ../proposal.bend as Pr
import ../search.bend as F
import ./solver_meets.bend as Me
import ./solver_edit.bend as Ed
import ./solver_reads.bend as Rd
import ./solver_answers.bend as An
import ./solver_bodies.bend as Bo
import ./checks_law.bend as Ch
import ./hint_law.bend as Hi
import ./costs_law.bend as Cl
import ./solver_free.bend as Fr
import ./solver_adds.bend as Ad
import ./solver_takes.bend as Tk
import ./solver_keeps.bend as Kp

# The laws of the solver
# ======================
#
# Sl.Law.Solver, whole, for the solver of any proposer.

def proven(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32) -> Sl.Law.Solver(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), c => change => F.Solver.edit(~X, ~edit, c, change), V.Page.rows):
  Tuple{Me.law_meets(~X, ~make, ~edit, ~propose, ~steps),
  Tuple{Ed.law_edit(~X, ~make, ~edit, ~propose, ~steps),
  Tuple{Rd.law_reads(~X, ~make, ~edit, ~propose, ~steps),
  Tuple{An.law_answers(~X, ~make, ~edit, ~propose, ~steps),
  Tuple{Bo.law_bodies(~X, ~make, ~edit, ~propose, ~steps),
  Tuple{Hi.law_hints(~X, ~make, ~edit, ~propose, ~steps),
  Tuple{Ch.law_checks(~X, ~make, ~edit, ~propose, ~steps),
  Tuple{Fr.law_once(~X, ~make, ~edit, ~propose, ~steps),
  Tuple{Cl.law_costs(~X, ~make, ~edit, ~propose, ~steps),
  Tuple{Ad.law_adds(~X, ~make, ~edit, ~propose, ~steps),
  Tuple{Tk.law_takes(~X, ~make, ~edit, ~propose, ~steps), Kp.law_keeps(~X, ~make, ~edit, ~propose, ~steps)}}}}}}}}}}}
