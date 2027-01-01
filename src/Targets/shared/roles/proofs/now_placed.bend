# roles: a finished value is at no frame
# ======================================
#
# Now.is_placed of steps.bend, for the calls that a stretch comes to.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./state.bend as Sa
import ./steps.bend as Sp

# with no frame
def placed.nil(c: Ss.Call) -> Sp.Now.is_placed(Sa.Now.call{c}, Nil{}):
  match c:
    case Ss.Call.done{_}: Unit{}
    case Ss.Call.block{_, _, _, _}: Unit{}
    case Ss.Call.eval{_, _}: Unit{}
    case Ss.Call.apply{_, _, _, _}: Unit{}
    case Ss.Call.call{_, _, _, _, _}: Unit{}

# a call that has its frames is no value
def placed.ends(c: Ss.Call, +rs: List<&2, Sa.Row>, h: Ss.T(Sa.Call.ends_with_frames(c))) -> Sp.Now.is_placed(Sa.Now.call{c}, rs):
  match c h:
    case Ss.Call.done{+v} no: K.ff(Sp.Now.is_placed(Sa.Now.call{Ss.Call.done{v}}, rs), no)
    case Ss.Call.block{_, _, _, _} _: Unit{}
    case Ss.Call.eval{_, _} _: Unit{}
    case Ss.Call.apply{_, _, _, _} _: Unit{}
    case Ss.Call.call{_, _, _, _, _} _: Unit{}
