# gc_cells.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_gc_heap.bend as HpTz
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/gc_cells.bend as MeTz
import ./told_gc_write.bend as WrTz
import ../../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp

def ended(+y: Rt.Layout, -q: Sp.Lim, -max: Nat, -r: Sp.Regs, -g: Hp.Eng, -new: List<&2, Sp.Spot>, -old: List<&2, Sp.Spot>, live: HpTz.Live(y, q, max, r, g, new, old)) ->
  {Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}:
  ((_, (_, (e, _))), _) = live
  e

def HpTz.up.holds(y, fine, q, max, m, r, g, new, old, live, t, d, xs, holds, size, some, u):
  +a = Sp.Regs.hp(r)
  +p = {Sp.Spot{a, Sp.Tree.count(xs)} : Sp.Spot}
  +small = Hp.Regs.is_small(y, r)
  Kp.cell.out(t, d, xs, m, Hp.New.add(small, p, new), Hp.Old.add(small, p, old), a, u, (size, (some,
    MeTz.add.where(y, r, m, new, old, WrTz.live.fit(y, q, max, r, g, new, old, live), t, xs, some, small, {==},
      Hp.keep.list(xs, m, new, old, m, Hp.New.add(small, p, new), Hp.Old.add(small, p, old), MeTz.keeps.add(small, p, m, new, old), a, {==}, holds)))))
