# sim_rstart.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./sim_spec.bend as Ss9Q
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/own/frames_good.bend as SgQ

def call.good(+own9: Ow.Own, +gs: Cl.Funs(), +h0: Ss.Here, +x: Ss.Fix, +c: Ss.Call, +p: Nat, -r: Nt.Res, h: Ss9Q.Is.call(own9, gs, h0, x, c, p, r)) -> Ss.T(SgQ.Call.good(own9, c)):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{good, _}}}}}}}}:
      good
