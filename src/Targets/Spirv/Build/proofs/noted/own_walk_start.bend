# walk_start.bend, for the run that notes the frames that it makes (Compiler/Native/proofs/logged.bend). Made by handover/inside/noted.py

import Base
import ./own_sim_pt.bend as SpQ0
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Select/proofs/walk_start.bend as Me9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../lane_tops.bend as Tp

def room.part(+own9: Ow.Own, +top9: Tp.Top, +x: Ss.Fix, +h: Ss.Here, +ws: List<&2, Nt.Wd>, +vs: Fl.Val, +c: Nat, +n: Nat, +fs: List<&2, Fl.Frame>, +a: Nat, +le: Gc.Le(a, c), at: SpQ0.At(own9, top9, x, Me9.Pt.of(n, ws, h, vs, fs), c)) -> Ss.Here.room(h, a):
  match at:
    case Tuple{_, Tuple{room, _}}:
      Me9.here.less(h, a, c, le, room)
