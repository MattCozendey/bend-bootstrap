# gc_grow.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_gc_heap.bend as HpTz
import ../../../../../Compiler/Runtime/proofs/gc_grow.bend as MeTz
import ../../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp

def live.engine(+y: Rt.Layout, +lq: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, live: HpTz.Live(y, lq, max, r, g, new, old)) -> En.Engine(g):
  ((_, (_, (_, (le, most)))), _) = live
  MeTz.engine.of(g, le, Ft.upto.le(Hp.Eng.max(g), Sp.Pages.most(), most))
