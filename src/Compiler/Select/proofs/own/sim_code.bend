# sim_code.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./sim_pt.bend as SpQ
import ../sim_code.bend as Me9
import ../sim_spec.bend as Ss
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../sim_pt.bend as Sp
import ../../../Runtime/proofs/own_heap.bend as Ow
import ./sim_spec.bend as SsQ
import ./sim_heap.bend as ShQ
import ./sim_end.bend as SnQ
import ./sim_atoms.bend as SaQ
import ./sim_test.bend as StQ
import ./sim_two.bend as SwQ
import ./sim_pair.bend as SrQ
import ./sim_arm.bend as SmQ
import ./sim_local.bend as Sl2Q
import ./sim_op.bend as SoQ
import ./sim_ctor.bend as ScQ
import ./sim_prim.bend as SuQ
import ./sim_tail.bend as TlQ
import ./sim_min.bend as MnQ
import ./sim_tree.bend as TrQ
import ./sim_whole.bend as WhQ

def at.less(+own9: Ow.Own, -x: Ss.Fix, p: Sp.Pt, +a: Nat, +b: Nat, +le: Gc.Le(a, b), at: SpQ.At(own9, x, p, b)) -> SpQ.At(own9, x, p, a):
  match p at:
    case Sp.Pt{+env, +k, +m, +ls, +h, +e, +fs} Tuple{live, Tuple{room, more}}:
      (live, (Me9.room.less(h, a, b, le, room), more))
