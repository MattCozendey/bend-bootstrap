# How many steps come after the last call of a turn
# =================================================
#
# Done.steps is the number k of Done.law of lanes_boots.bend: from the program x of the turn, the value v that ends the turn and the input xs, and from nothing else. So it is one for all buffers, epochs and numbers of lanes. Fuel is enough in Native
# for each function that runs then (Rt.done; Rt.alloc and Rt.run up to the first call), and FnBound of ../../Link/proofs/ins.bend says how many turns of the machine a run with this fuel takes at most, when a mark is one turn. TurnStepBound of
# ../../Link/proofs/session.bend has the code between these runs too. The pages are those of the engine of Native: it knows nothing of the driver, which may give fewer.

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

# the most pages of the engine of Native for the first lane
def Max() -> Nat:
  Md.Max(Md.Unasked())

# At a mark the lane moves some cells in each turn, and the model of the link all of them in one step. So many turns are enough for each step: a mark has two numbers that go down one after the other (Less of ./lanes_bulk_fn.bend), and both are words
def Marks() -> Nat:
  +w = {U32.to_nat(4294967295) : Nat}
  Nat.add(1n, Nat.mul(w, w))

# the turns of a run with so much fuel, and of the code around it
def Turns(+x: Ss.Fix, +fuel: Nat) -> Nat:
  Nat.mul(Marks(), Se.TurnStepBound(In.FnBound(Nat.add(4n, fuel), Bk.Lane.fs(x))))

# up to what the turn gives
def Said.turns(+x: Ss.Fix, +v: Fl.Val) -> Nat:
  Turns(x, Ds.Done.steps(Max(), v))

# up to the question for an input
def Asks.turns(+x: Ss.Fix) -> Nat:
  Turns(x, 0n)

# with an input of n bytes: up to the question for its bytes, and from there to the first call
def Takes.turns(+x: Ss.Fix, +n: Nat) -> Nat:
  Turns(x, Nat.add(n, Gc.Steps(Max())))

# The host answers at most one time behind each turn, and there are four parts of the way: those above, the last one two times
def Done.steps(+x: Ss.Fix, +d: B.Driver, +v: Fl.Val, +xs: Md.Bytes()) -> Nat:
  Nat.double(Nat.add(Said.turns(x, v), Nat.add(Asks.turns(x), Nat.double(Takes.turns(x, First(xs))))))
