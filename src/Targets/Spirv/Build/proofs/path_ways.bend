import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/lanes_flag.bend as Fg
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss

# The way of a call to the next one, and when it stays in one block
# =================================================================
#
# Ss.Path says that no frame under those of the call is touched. Fg.Goes says more: no step before the last state leaves the block. The fast code of Array.new runs many blocks in one call, so it has the first only. It starts with the way run, never with the way frame.

# a call that does not give a value to a frame
def Way.away(w: Fl.Way) -> Bool:
  match w:
    case Fl.Way.frame{}:
      False{}
    case _:
      True{}

def Call.away(c: Ss.Call) -> Bool:
  match c:
    case Ss.Call.block{_, w, _, _}:
      Way.away(w)
    case _:
      True{}

def Inside(+i: Nat, +bs: List<&2, Fl.Block>, +t: Fl.Step, +s: Fl.State) -> Data:
  Gc.And(Ss.Path(i, bs, t, s), Fg.Goes(i, bs, t, s))

# away: nothing is said of the block
def Path(+away: Bool, +i: Nat, +bs: List<&2, Fl.Block>, +t: Fl.Step, +s: Fl.State) -> Data:
  Gc.And(Ss.Path(i, bs, t, s), Gc.Alt({away == True{} : Bool}, Fg.Goes(i, bs, t, s)))
