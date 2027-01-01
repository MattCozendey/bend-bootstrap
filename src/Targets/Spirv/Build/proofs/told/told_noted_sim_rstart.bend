# sim_rstart.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_noted_sim_spec.bend as Ss9Q0Tz
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/own/frames_good.bend as SgQ
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss

def call.good(+own9: Ow.Own, +gs: Cl.Funs(), +h0: Ss.Here, +x: Ss.Fix, +l: List<&2, Fl.Frame>, +c: Ss.Call, +p: Nat, -r: Nt.Res, h: Ss9Q0Tz.Is.call(own9, gs, h0, x, l, c, p, r)) -> Ss.T(SgQ.Call.good(own9, c)):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{good, _}}}}}}}}:
      good
