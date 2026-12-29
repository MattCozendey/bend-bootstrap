import Base
import ../../../Shader/proofs/lane.bend as L
import ../../impl.bend as Ma
import ./law.bend as Lw

# LAW: the module has at least as many words as a lane of one turn takes steps
def fits() -> L.Le(Lw.Single(), List.length(&2, U32, Ma.Machine.words())):
  {==}
