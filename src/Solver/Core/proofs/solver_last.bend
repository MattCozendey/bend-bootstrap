import Base
import ../../../Shared/proofs/kit.bend as K
import ../solver_laws.bend as Sl
import ../solver.bend as V

# A hint that lasts is in the list
# ================================

def Last(hs: List<&2, Sl.Hint>) -> Bool:
  match hs:
    case Nil{}:
      False{}
    case Con{h, rest}:
      Bool.or(V.Hint.lasts(h), Last(rest))
