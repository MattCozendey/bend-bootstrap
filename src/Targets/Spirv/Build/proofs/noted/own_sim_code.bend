# sim_code.bend, for the run that notes the frames that it makes (Compiler/Native/proofs/logged.bend). Made by handover/inside/noted.py

import Base
import ./own_sim_pt.bend as SpQ0
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Select/proofs/sim_code.bend as Me9
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_pt.bend as Sp
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../lane_tops.bend as Tp

def at.less(+own9: Ow.Own, +top9: Tp.Top, -x: Ss.Fix, p: Sp.Pt, +a: Nat, +b: Nat, +le: Gc.Le(a, b), at: SpQ0.At(own9, top9, x, p, b)) -> SpQ0.At(own9, top9, x, p, a):
  match p at:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs} Tuple{live, Tuple{room, more}}:
      (live, (Me9.room.less(h, a, b, le, room), more))
