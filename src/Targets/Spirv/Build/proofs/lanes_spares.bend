# A lane that watches no frame
# ============================
#
# LEMMA spares: no call gives a value to its last watched frame (N.Call.spares).

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_now.bend as N

# LEMMA
def spares(c: Ss.Call) -> N.Call.spares(c, None{}):
  match c:
    case Ss.Call.done{_}:
      Unit{}
    case Ss.Call.block{_, Fl.Way.run{}, _, _}:
      Unit{}
    case Ss.Call.block{_, Fl.Way.fun{_}, _, _}:
      Unit{}
    case Ss.Call.block{_, Fl.Way.exp{}, _, _}:
      Unit{}
    case Ss.Call.block{_, Fl.Way.frame{}, _, _}:
      Unit{}
    case Ss.Call.eval{_, _}:
      Unit{}
    case Ss.Call.apply{_, _, _, _}:
      Unit{}
    case Ss.Call.call{_, _, _, _, _}:
      Unit{}
