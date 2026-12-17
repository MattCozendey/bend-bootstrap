# compiler: one round of Mach.round on a codegen state (cg.round.safe / cg.round.tot)
# ===================================================================================
#
# Loads the VM round law's proof (Machine/moves/round.bend) so that
# runs_as_eval can use Mv.round.sim live, and holds the lemmas that turn the
# codegen invariant into the VM one and back.

import Base
import ../Cir/impl.bend as Cr
import ../Machine/impl.bend as Mc
import ../Machine/logic/spec.bend as Lg
import ../Machine/am/spec.bend as A
import ../Machine/heap/spec.bend as Hp
import ../Machine/routines/spec.bend as R
import ../Machine/memory/spec.bend as Me
import ../Machine/moves/spec.bend as Mv
import ../Machine/moves/round.bend as MvR

def sr.round(+extra: List<&2, Cr.Cir.Func>, +x: Hp.Cx, +st: Cr.Cir.State, +s: A.AS,
  +iv: {R.MInv(x, st, s) == True{} : Bool},
  +ok: {A.AS.ok0(Hp.Cx.ds(x), s) == True{} : Bool},
  +cap: Nat, dp: Mv.Dispatch(extra, x, s, cap)) ->
  Lg.Tot.with(R.Funcs(extra), Mc.Mach.round(), st, Mv.Budget.c(x, st, s, cap), Mv.NextMC(x, st, s, cap), Mv.HaltM(x, s)):
  Mv.round.sim(extra, x, st, s, iv, ok, cap, dp)
