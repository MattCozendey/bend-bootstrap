# supercompiler: top-level soundness & budget laws
# ================================================
#
# Top-level guarantees for the supercompiler:
#   1. opt_reduce_guarded_is_eval_steps: for EVERY book ds (typed or untyped),
#      every term t, and every compiler_opt_fuel, Opt.reduce_guarded(fuel, t)
#      reaches its result in an exact finite number of Eval steps.
#   2. opt_reduce_guarded_size_bound: Term.size never increases (keeps output
#      within Program.need).

import Base
import ../Book/impl.bend as Bk
import ../Eval/impl.bend as El
import ../Program/impl.bend as Pg
import ./impl.bend as Opt

# Guarded supercompiler reduction always equals an exact Eval.steps sequence
law opt_reduce_guarded_is_eval_steps:
  for +ds: List<&2, Bk.Def>
  for +fuel: U32
  for +t: Bk.Term
  exs k: Nat
  {El.Eval.steps(k, ds, t) == Some{Opt.Opt.reduce_guarded(fuel, t)} : Maybe<Bk.Term>}

# Guarded supercompiler reduction never increases term node count
law opt_reduce_guarded_size_bound:
  for +fuel: U32
  for +t: Bk.Term
  {Nat.is_le(Pg.Term.size(Opt.Opt.reduce_guarded(fuel, t)), Pg.Term.size(t)) == True{} : Bool}
