import Base
import ../../../Book/impl.bend as Bk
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
import ./maker.bend as Mk
import ../../../Shared/proofs/kit.bend as Kit
import ../../../Shared/proofs/u32.bend as U322
import ../../spec.bend as Spe
import ./solver_went.bend as Sol
import ../../../solver_contract/spec.bend as Spe2
import ./solver_rows.bend as Sol2
import ./solver_page.bend as Sol3

# The laws of the solver
# ======================
#
# Sl.Law.Solver, whole, for the solver of any proposer.

def proven.of(~X: Type, ~ma: Mk.Maker<X>) -> Sl.Law.Solver(Mk.solver(~X, ~ma), c => change => F.Solver.edit(~X, ~Mk.edit(X, ma), c, change), V.Page.rows):
  Tuple{Me.law_meets.of(~X, ~ma),
  Tuple{Ed.law_edit.of(~X, ~ma),
  Tuple{Rd.law_reads.of(~X, ~ma),
  Tuple{An.law_answers(~X, ~ma),
  Tuple{Bo.law_bodies(~X, ~ma),
  Tuple{Hi.law_hints.of(~X, ~ma),
  Tuple{Ch.law_checks(~X, ~ma),
  Tuple{Fr.law_once(~X, ~ma),
  Tuple{Cl.law_costs(~X, ~ma),
  Tuple{Ad.law_adds(~X, ~ma),
  Tuple{Tk.law_takes(~X, ~ma), Kp.law_keeps(~X, ~ma)}}}}}}}}}}}
