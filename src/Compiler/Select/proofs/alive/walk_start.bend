# walk_start.bend, for a heap that is Alive (Compiler/Runtime/proofs/gc_alive.bend). Made by handover/inside/alive.py

import Base
import ./walk_runs.bend as RnQ
import ./sim_spec.bend as SsQ
import ../sim_spec.bend as Ss
import ./sim_pt.bend as SpQ
import ../walk_start.bend as Me9
import ../../../Flow/impl.bend as Fl
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Native/impl.bend as Nt
import ./sim_heap.bend as ShQ
import ./sim_end.bend as SnQ
import ./sim_atoms.bend as SaQ
import ./sim_code.bend as CQ
import ./sim_entry.bend as EQ
import ./walk_new.bend as WnQ

def next.live(-x: Ss.Fix, -h: Ss.Here, -k: Ss.Here, a: RnQ.Next(x, h, k)) -> SsQ.Here.live(x, k):
  (l, _) = a
  l

def next.after(-x: Ss.Fix, -h: Ss.Here, -k: Ss.Here, a: RnQ.Next(x, h, k)) -> Ss.Here.after(0n, h, k):
  (_, b) = a
  b

def room.part(+x: Ss.Fix, +h: Ss.Here, +ws: List<&2, Nt.Wd>, +vs: Fl.Val, +c: Nat, +n: Nat, +fs: List<&2, Fl.Frame>, +a: Nat, +le: Gc.Le(a, c), at: SpQ.At(x, Me9.Pt.of(n, ws, h, vs, fs), c)) -> Ss.Here.room(h, a):
  match at:
    case Tuple{_, Tuple{room, _}}:
      Me9.here.less(h, a, c, le, room)
