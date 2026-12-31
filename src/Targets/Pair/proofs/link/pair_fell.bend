# A role ends, as a part of the step of a pair
# ============================================
#
# The part Died of pair_parts.bend, from the part Fell: after a take the end of a role is the same.

import Base
import ../../link.bend as L
import ./pair_parts.bend as Pp
import ./pair_p_small.bend as Sm

# LAW
def died() -> Pp.Died(Unit{}):
  +e => +t => +l => +h => +a => +b => +w => +r => +hl => k =>
    %Sm.died.taken(l, w) : Pp.Good(e, t, _, h, a, b)
    Sm.fell.of(e, t, l, h, a, b, w, r, Sm.lead(e, w, hl), k)
