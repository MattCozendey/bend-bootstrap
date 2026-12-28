# Wholes keep what the plain code knows: Kd of run_kind.bend holds of the whole code
# ================================================================================
#
# Cd.Code.whole changes only the quantities of pairs, which Kd does not look at, and
# W.Defs.whole keeps the name, the kind and the dead flag of each def.

import Base
import ../../Code/impl.bend as Cd
import ../../Code/proofs/whole.bend as W
import ./specs.bend as Ps
import ./run_kind.bend as K

# the code c fits in the whole program as it fits in kd
def kd.program(+c: Cd.Code, +kd: List<&2, Cd.Def>, +ss: List<&2, K.Sh>, +g: Bool, h: K.Kd(c, kd, ss, g)) -> K.Kd(c, W.Defs.whole(kd), ss, g):
  ?TODO

# and so does its whole
def kd.whole(+c: Cd.Code, +kd: List<&2, Cd.Def>, +ss: List<&2, K.Sh>, +g: Bool, h: K.Kd(c, kd, ss, g)) -> K.Kd(Cd.Code.whole(c), W.Defs.whole(kd), ss, g):
  ?TODO

# the whole of a code gives a list just when it does
def gives.whole(+c: Cd.Code) -> {Ps.Code.gives(Cd.Code.whole(c)) == Ps.Code.gives(c) : Bool}:
  ?TODO
