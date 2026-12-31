# sim_op.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./sim_spec.bend as SsQ
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Native/impl.bend as Nt
import ../rel.bend as Re
import ../sim_spec.bend as Ss
import ../../../Runtime/proofs/own_heap.bend as Ow
import ../../../../Shared/proofs/kit.bend as K
import ../sim_heap.bend as Sh
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ./sim_heap.bend as ShQ
import ./sim_env.bend as SeQ
import ./sim_pt.bend as SpQ
import ./sim_end.bend as SnQ
import ./sim_test.bend as StQ
import ./sim_atoms.bend as SaQ

def all.two(+own9: Ow.Own, h: Ss.Here, +z1: Gc.Tree, +z2: Gc.Tree, +w: Nt.Wd, +y: Nt.Wd, a: SsQ.Here.holds(own9, h, z1, w), b: SsQ.Here.holds(own9, h, z2, y)) -> SsQ.Here.all(own9, h, Re.Pair.trees(z1, z2), [w, y]):
  match h:
    case Ss.Here{_, _, _, _, _}:
      (a, (b, Unit{}))

def after.up(+own9: Ow.Own, +a: Nat, +r: Gc.Regs, +m: List<&2, Nt.Wd>, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, after: SsQ.Here.after(own9, 0n, Ss.Here{m, r, g, new, old}, Ss.Here{m, r, g, new, old})) -> SsQ.Here.after(own9, a, Ss.Here{m, r, g, new, old}, Ss.Here{m, r, g, new, old}):
  match after:
    case Tuple{keeps, Tuple{e, Tuple{+b, Tuple{s, l}}}}:
      (keeps, (e, (b, (s, K.le.trans(b, Gc.Regs.hp(r), Nat.add(a, Gc.Regs.hp(r)), l, Sh.le.up(a, Gc.Regs.hp(r)))))))

def after.same(+own9: Ow.Own, +a: Nat, h: Ss.Here) -> SsQ.Here.after(own9, a, h, h):
  match h:
    case Ss.Here{+m, +r, +g, +new, +old}:
      after.up(own9, a, r, m, g, new, old, ShQ.after.refl(own9, Ss.Here{m, r, g, new, old}))
