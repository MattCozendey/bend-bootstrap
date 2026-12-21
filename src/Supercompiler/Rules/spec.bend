# supercompiler rules: strict-CBV soundness specs (internal lemmas, not top-level laws)
# =====================================================================================
#
# Every atomic Rule.step(t) equals one exact step of Eval.step(ds, t) for
# EVERY book ds (typed or untyped, stuck or diverging), and any fuel-bounded
# Rule.reduce(fuel, t) reaches its output in an exact finite number of Eval
# steps (k <= U32.to_nat(fuel)).

import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Incremental/impl.bend as Inc
import ./impl.bend as Rl

def Rule.StepIsEvalStep() -> Type:
  @+ds: List<&2, Bk.Def> ->
  @+t: Bk.Term ->
  @+t2: Bk.Term ->
  {Rl.Rule.step(t) == Some{t2} : Maybe<&2, Bk.Term>} ->
  {El.Eval.step(ds, t) == Some{t2} : Maybe<Bk.Term>}

def Rule.ReduceIsEvalSteps() -> Type:
  @+ds: List<&2, Bk.Def> ->
  @+fuel: U32 ->
  @+t: Bk.Term ->
  Sigma<Nat, k =>
    Sigma<{Nat.is_le(k, U32.to_nat(fuel)) == True{} : Bool},
      _ => {El.Eval.steps(k, ds, t) == Some{Rl.Rule.state(Rl.Rule.reduce(fuel, t))} : Maybe<Bk.Term>}>>
