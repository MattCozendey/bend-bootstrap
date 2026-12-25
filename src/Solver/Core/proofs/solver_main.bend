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
import ./costs_law.bend as Cl
import ./solver_free.bend as Fr
import ./solver_adds.bend as Ad
import ./solver_takes.bend as Tk
import ./solver_keeps.bend as Kp

# The laws of the solver
# ======================
#
# All laws of Sl.Law.Solver that are proven, for the solver of any proposer. Not here yet: Law.Hints.

def Proven(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32) -> Type:
  Sigma<Sl.Law.Meets(Sp.solver(~X, ~make, ~edit, ~propose, ~steps)), _ => Sigma<
    Sl.Law.Edit(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), c => change => F.Solver.edit(~X, ~edit, c, change)), _ => Sigma<
      Sl.Law.Reads(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows), _ => Sigma<
        Sl.Law.Answers(Sp.solver(~X, ~make, ~edit, ~propose, ~steps)), _ => Sigma<
          Sl.Law.Bodies(Sp.solver(~X, ~make, ~edit, ~propose, ~steps)), _ => Sigma<
            Sl.Law.Checks(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows), _ => Sigma<
              Sl.Law.Once(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows), _ => Sigma<
                Sl.Law.Costs(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows), _ => Sigma<
                  Sl.Law.Adds(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows), _ => Sigma<
                    Sl.Law.Takes(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows),
                    _ => Sl.Law.Keeps(Sp.solver(~X, ~make, ~edit, ~propose, ~steps), V.Page.rows, c => change => F.Solver.edit(~X, ~edit, c, change))>>>>>>>>>>

def proven(~X: Type, ~make: List<&2, Bk.Def> -> X, ~edit: X -> Sl.Change -> List<&2, Bk.Def> -> X, ~propose: X -> List<&2, List<&2, Word(8n)>> -> U32 -> X & List<&2, Pr.Proposal>, ~steps: U32 -> U32) -> Proven(~X, ~make, ~edit, ~propose, ~steps):
  Tuple{Me.law_meets(~X, ~make, ~edit, ~propose, ~steps), Tuple{Ed.law_edit(~X, ~make, ~edit, ~propose, ~steps), Tuple{Rd.law_reads(~X, ~make, ~edit, ~propose, ~steps), Tuple{An.law_answers(~X, ~make, ~edit, ~propose, ~steps), Tuple{
    Bo.law_bodies(~X, ~make, ~edit, ~propose, ~steps), Tuple{Ch.law_checks(~X, ~make, ~edit, ~propose, ~steps), Tuple{Fr.law_once(~X, ~make, ~edit, ~propose, ~steps),
      Tuple{Cl.law_costs(~X, ~make, ~edit, ~propose, ~steps), Tuple{Ad.law_adds(~X, ~make, ~edit, ~propose, ~steps), Tuple{
        Tk.law_takes(~X, ~make, ~edit, ~propose, ~steps), Kp.law_keeps(~X, ~make, ~edit, ~propose, ~steps)}}}}}}}}}}
