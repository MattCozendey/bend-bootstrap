# The first cell of a heap comes after the low words and the slots
# ================================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ./low_kept.bend as Lo

# the layout. Not from main_end_spec.bend: its laws need files that need this one
def Fix.y(x: Ss.Fix) -> Rt.Layout:
  match x:
    case Ss.Fix{y, _, _, _, _}:
      y

def hp.start(+y: Rt.Layout, r: Gc.Regs, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, fit: Gc.Regs.fit(y, r, new, old)) -> Gc.Le(Rt.Layout.start(y), Gc.Regs.hp(r)):
  match r fit:
    case Gc.Regs{+hp, _, _, _, _, _, _, _} Inl{Tuple{_, Tuple{fn, _}}}:
      Wr.fit.le(new, Rt.Layout.start(y), hp, fn)
    case Gc.Regs{+hp, _, +from, +to, _, _, _, _} Inr{Tuple{_, Tuple{_, Tuple{fo, _}}}}:
      K.le.trans(Rt.Layout.start(y), Rt.Layout.old(y), hp, K.le.add(Rt.Layout.start(y), Rt.Layout.nursery(y)), Wr.old.le(from, to, old, Rt.Layout.old(y), hp, fo))

def Here.mem(h: Ss.Here) -> List<&2, Nt.Wd>:
  match h:
    case Ss.Here{m, _, _, _, _}:
      m

# FACT: k words from 24 on, when the cells start past them
def safe(x: Ss.Fix, h: Ss.Here, +live: Ss.Here.live(x, h), +k: Nat, +le: Gc.Le(Nat.add(k, 24n), Rt.Layout.start(Fix.y(x)))) -> Lo.Safe(k, Here.mem(h), Ss.Here.state(h)):
  match x h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Ss.Here{+m, Gc.Regs{+hp, +lim, +w1, +w2, +top, +full, +end, +next}, +g, +new, +old}:
      +r = {Gc.Regs{hp, lim, w1, w2, top, full, end, next} : Gc.Regs}
      ((hp, ([Nt.Wd.adr{lim}, w1, w2, Nt.Wd.adr{top}, Nt.Wd.adr{full}, Nt.Wd.adr{end}, next], ({==},
        K.le.trans(Nat.add(k, 24n), Rt.Layout.start(y), hp, le, hp.start(y, r, new, old, Wr.live.fit(y, q, max, r, g, new, old, Sh.live.out(y, q, max, st, ps, m, r, g, new, old, live))))))), {==})
