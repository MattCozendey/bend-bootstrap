# supercompiler rules: strict-CBV soundness laws
# ==============================================
#
# Every atomic Rule.step(t) equals one exact step of Eval.step(ds, t) for
# EVERY book ds (typed or untyped, stuck or diverging), and any fuel-bounded
# Rule.reduce(fuel, t) reaches its output in an exact finite number of Eval
# steps (spent = fuel - left).

import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Incremental/impl.bend as Inc
import ./impl.bend as Rl

# Every atomic rewrite Rule.step(t) == Some{t2} is an exact Eval.step(ds, t) == Some{t2}
law rule_step_is_eval_step:
  for +ds: List<&2, Bk.Def>
  for +t: Bk.Term
  for +t2: Bk.Term
  for h: {Rl.Rule.step(t) == Some{t2} : Maybe<&2, Bk.Term>}
  {El.Eval.step(ds, t) == Some{t2} : Maybe<Bk.Term>}

# Fuel-bounded Rule.reduce(fuel, t) reaches its resulting state in an exact
# Eval.steps(k, ds, t) == Some{state} with k <= U32.to_nat(fuel)
law rule_reduce_is_eval_steps:
  for +ds: List<&2, Bk.Def>
  for +fuel: U32
  for +t: Bk.Term
  exs k: Nat
  Sigma<{Nat.is_le(k, U32.to_nat(fuel)) == True{} : Bool},
    _ => {El.Eval.steps(k, ds, t) == Some{Rl.Rule.state(Rl.Rule.reduce(fuel, t))} : Maybe<Bk.Term>}>
