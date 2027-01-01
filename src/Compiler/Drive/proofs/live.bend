# Drive: a run of the program at any step
# =======================================
#
# run_long.bend goes from block to block. Here the program is at any state of a block: Here says that
# the run of K is beside it.

import Base
import ../../shared.bend as Cfg
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ./rel.bend as R
import ./run.bend as N
import ./run_spec.bend as S
import ./run_long.bend as L

# the program is at the state s of a block that comes to a right end, or at a value that runs
def State.here(-s: Fl.State, -p: Fs.Prog, -x: R.Cx) -> Data:
  Sigma<&2, &2, Nat, n => Sigma<&2, &2, Nat, q => N.Alt(N.Runs(p, x, n, q, s), S.Evals.at(s, x, n))>>

def Here(r: Fl.Step, -p: Fs.Prog, -x: R.Cx) -> Data:
  match r:
    case Fl.Step.next{s}:
      State.here(s, p, x)
    case r0:
      S.Step.right(r0, p, x, 0n, 0n)

# the step r is right beside some run of K that starts with types
def Right(~limits: Cfg.Limits, -r: Fl.Step, -p: Fs.Prog, -x: R.Cx) -> Data:
  R.P4(L.Whole(~limits, p, R.Cx.env(x)), N.Real(x), L.In(r, R.Cx.env(x), p), Here(r, p, x))
