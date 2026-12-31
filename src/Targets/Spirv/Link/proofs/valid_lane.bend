# The runtime of a lane is code that the link takes
# =================================================
#
# With no table of depths: each function by itself, as one from which every call is allowed. Rt.turn is left out, as it calls the function of the program, which is not here. Native itself refuses the functions that
# read a register of the lane.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../tuning.bend as Tune
import ../../../../Compiler/Runtime/impl.bend as Rt
import ./valid.bend as Va

def Code.ok(f: Nt.Fun, +fs: List<&2, Nt.Fun>) -> Bool:
  match f:
    case Nt.Fun{+f0, +n, c}:
      Bool.or(Nt.Fn.is_eq(f0, Nt.Fn.rt{Rt.Rt.turn()}), Va.Ins.is_valid(False{}, c, n, fs, Nil{}, 100n))

def Codes(gs: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>) -> Bool:
  match gs:
    case Nil{}:
      True{}
    case Con{f, rest}:
      Code.ok(f, fs) && Codes(rest, fs)

# LEMMA
def lane() -> {Codes(Rl.Runtime.funs(Tune.layout()), Rl.Runtime.funs(Tune.layout())) == True{} : Bool}:
  {==}
