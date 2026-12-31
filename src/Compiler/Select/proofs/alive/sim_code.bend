# sim_code.bend, for a heap that is Alive (Compiler/Runtime/proofs/gc_alive.bend). Made by handover/inside/alive.py

import Base
import ./sim_pt.bend as SpQ
import ../sim_code.bend as Me9
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../sim_spec.bend as Ss
import ../sim_pt.bend as Sp
import ./sim_spec.bend as SsQ
import ./sim_heap.bend as ShQ
import ./sim_end.bend as SnQ
import ./sim_atoms.bend as SaQ
import ./sim_pair.bend as SrQ
import ./sim_arm.bend as SmQ
import ./sim_local.bend as Sl2Q
import ./sim_tail.bend as TlQ
import ./sim_min.bend as MnQ
import ./sim_whole.bend as WhQ

def at.less(-x: Ss.Fix, p: Sp.Pt, +a: Nat, +b: Nat, +le: Gc.Le(a, b), at: SpQ.At(x, p, b)) -> SpQ.At(x, p, a):
  match p at:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs} Tuple{live, Tuple{room, more}}:
      (live, (Me9.room.less(h, a, b, le, room), more))
