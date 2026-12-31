# walk_new.bend, for a heap that is Alive (Compiler/Runtime/proofs/gc_alive.bend). Made by handover/inside/alive.py

import Base
import ./sim_spec.bend as SsQ
import ../sim_spec.bend as Ss
import ./sim_heap.bend as ShQ
import ./sim_pt.bend as SpQ
import ./sim_end.bend as SnQ
import ./sim_array.bend as ArQ
import ./sim_flat.bend as SfQ
import ./sim_node.bend as NdQ
import ./walk_runs.bend as RnQ
import ./walk_row.bend as RwQ

def tight.of(-x: Ss.Fix, -h: Ss.Here, live: SsQ.Here.live(x, h), room: Ss.Here.room(h, 0n)) -> SsQ.Here.tight(x, h):
  (live, room)
