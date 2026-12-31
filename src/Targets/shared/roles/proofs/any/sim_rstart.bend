# sim_rstart.bend of Compiler/Select/proofs, for each list gs of functions that has those of fine.bend. Made by a script

import Base
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./sim_spec.bend as Ss9
import ../closed.bend as Cl

def call.good(+gs: Cl.Funs(), +h0: Ss.Here, +x: Ss.Fix, +c: Ss.Call, +p: Nat, -r: Nt.Res, h: Ss9.Is.call(gs, h0, x, c, p, r)) -> Ss.T(Ss.Call.is_good(c)):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{good, _}}}}}}}}:
      good
