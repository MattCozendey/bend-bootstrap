# walk_start.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_own_walk_runs.bend as RnQTz
import ./told_own_sim_spec.bend as SsQTz
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ

def next.live(+own9: Ow.Own, -x: Ss.Fix, -h: Ss.Here, -k: Ss.Here, a: RnQTz.Next(own9, x, h, k)) -> SsQTz.Here.live(own9, x, k):
  (l, _) = a
  l

def next.after(+own9: Ow.Own, -x: Ss.Fix, -h: Ss.Here, -k: Ss.Here, a: RnQTz.Next(own9, x, h, k)) -> SsQ.Here.after(own9, 0n, h, k):
  (_, b) = a
  b
