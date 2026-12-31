# sim_rstart.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./sim_spec.bend as Ss9Q
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ

def call.good(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +c: Ss.Call, +p: Nat, -r: Nt.Res, h: Ss9Q.Is.call(own9, gs, x, c, p, r)) -> Ss.T(Ss.Call.is_good(c)):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, good}}}}}}}:
      good
