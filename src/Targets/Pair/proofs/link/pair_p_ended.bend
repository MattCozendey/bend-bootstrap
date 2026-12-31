# A role ends without a step of its own
# =====================================

import Base
import ./pair_parts.bend as Pp
import ./pair_p_small.bend as Ps

# LAW
def died() -> Pp.Died(Unit{}):
  +e => +t => +l => +h => +a => +b => +w => +r => +hl => k => (%Ps.died.taken(l, w) : Pp.Good(e, t, _, h, a, b); Ps.fell.of(e, t, l, h, a, b, w, r, Ps.lead(e, w, hl), k))
