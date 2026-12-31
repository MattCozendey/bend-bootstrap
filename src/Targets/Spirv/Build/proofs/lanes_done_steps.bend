# How many steps come after the last call of a turn
# =================================================
#
# Done.steps is the number k of Done.law of lanes_boots.bend: from the program x of the turn, the driver d, the value v that ends the turn and the input xs, and from nothing else. So it is one for all buffers, epochs and numbers of lanes.
# The functions that run then are Rt.done, Rt.alloc twice (the first room may be too small for the input) and Rt.run up to the first call. Fuel is enough for each of them in Native, and FnBound of ../../Link/proofs/ins.bend says how
# many turns of the machine a run with this fuel takes at most. The rest is for the code between these runs, as TurnStepBound of ../../Link/proofs/session.bend.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/done_spec.bend as Ds
import ../../Machine/proofs/host/model.bend as Md
import ../../Link/proofs/ins.bend as In
import ../../Link/proofs/session.bend as Se
import ./lanes_block.bend as Bk
import ./lanes_boots.bend as B

# the bytes of the next input
def First(xs: Md.Bytes()) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{x, _}:
      List.length(&2, Word(8n), x)

# most: the most pages that there may be
def Fuel(+most: Nat, +v: Fl.Val, +xs: Md.Bytes()) -> Nat:
  Nat.add(4n, Nat.add(First(xs), Nat.add(Gc.Steps(most), Ds.Done.steps(most, v))))

def Done.steps(+x: Ss.Fix, +d: B.Driver, +v: Fl.Val, +xs: Md.Bytes()) -> Nat:
  Nat.double(Se.TurnStepBound(In.FnBound(Fuel(U32.to_nat(B.Driver.most(d)), v, xs), Bk.Lane.fs(x))))
