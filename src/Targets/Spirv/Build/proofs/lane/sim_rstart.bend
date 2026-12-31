# sim_rstart.bend, for a heap that is Alive (Compiler/Runtime/proofs/gc_alive.bend). Made by handover/inside/alive.py

import Base
import ./sim_spec.bend as Ss9Q
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Select/proofs/alive/sim_spec.bend as SsQ

def call.good(+gs: Cl.Funs(), +x: Ss.Fix, +c: Ss.Call, +p: Nat, -r: Nt.Res, h: Ss9Q.Is.call(gs, x, c, p, r)) -> Ss.T(Ss.Call.is_good(c)):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, good}}}}}}}:
      good
