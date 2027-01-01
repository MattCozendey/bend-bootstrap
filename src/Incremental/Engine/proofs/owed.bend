# The engine: what it asks of the objects of a target
# ===================================================

import Base
import ../../../Compiler/Native/impl.bend as Nt

# each of the homes hs is one of a def
def All.defs(hs: List<&2, Nt.Home>) -> Data:
  match hs:
    case Nil{}:
      Unit
    case Con{Nt.Home.def{_, _}, rest}:
      All.defs(rest)
    case Con{Nt.Home.rt{}, _}:
      {False{} == True{} : Bool}
