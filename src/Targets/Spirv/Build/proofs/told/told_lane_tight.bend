# lane_tight.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ../lane_tight.bend as MeTz
import ./told_lanes_block.bend as BlTz
import ../lanes_apart.bend as Ap
import ../lane_far.bend as Fa
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../lane_here.bend as He
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Native/impl.bend as Nt

def far.out(far: Maybe<&2, Nat>, +g: Hp.Eng, +ks: MeTz.Spots(), h: Gc.And(Fa.Ok(far, g), Ap.Within(ks, 32n, Nat.mul(He.Pages(far, g), Nt.Page.words())))) -> BlTz.Far.fine(far, g, ks):
  match far h:
    case None{} Tuple{_, w}:
      w
    case Some{+n} Tuple{Tuple{e, Tuple{l, _}}, w}:
      (e, (l, w))
