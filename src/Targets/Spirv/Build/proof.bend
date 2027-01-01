# The log recovers the SPIR-V bodies.
# ===================================

import Base
import ../spec.bend as Sp
import ../Code/impl.bend as Cd
import ./impl.bend as C
import ../tuning.bend as Tune
import ../../shared/proofs/log.bend as Logs

def Sp.the_log_is_the_truth():
  Logs.truth(~Tune.limits(), ~List<&2, Cd.Body>, ~C.Obj.of)
