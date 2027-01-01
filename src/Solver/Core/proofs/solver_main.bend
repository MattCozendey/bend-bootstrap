import Base
import ../solver_laws.bend as Sl
import ../solver.bend as V
import ../search.bend as F
import ./proposer.bend as Ops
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

def proven(~X: Type, ~ops: Ops.Proposer<X>) -> Sl.Law.Solver(Ops.solver(~X, ~ops), c => change => F.Solver.edit(~X, ~Ops.edit(X, ops), c, change), V.Page.rows):
  Tuple{Me.law_meets(~X, ~ops),
  Tuple{Ed.law_edit(~X, ~ops),
  Tuple{Rd.law_reads(~X, ~ops),
  Tuple{An.law_answers(~X, ~ops),
  Tuple{Bo.law_bodies(~X, ~ops),
  Tuple{Hi.law_hints(~X, ~ops),
  Tuple{Ch.law_checks(~X, ~ops),
  Tuple{Fr.law_once(~X, ~ops),
  Tuple{Cl.law_costs(~X, ~ops),
  Tuple{Ad.law_adds(~X, ~ops),
  Tuple{Tk.law_takes(~X, ~ops), Kp.law_keeps(~X, ~ops)}}}}}}}}}}}
