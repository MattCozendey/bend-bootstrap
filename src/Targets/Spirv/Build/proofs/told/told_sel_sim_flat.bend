# sim_flat.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ../../../../../Compiler/Runtime/proofs/told/told_gc_spec.bend as GcTzc
import ../../../../../Compiler/Runtime/proofs/arr_state.bend as As
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ./told_gc_heap.bend as HpTz
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp

def grants(+y: Rt.Layout, q: Gc.Lim, +max: Nat, +oks: List<&2, Bool>, +ans: List<&2, Bool>, d: As.Drops(oks, ans), h: GcTzc.Lim.grants(y, q, max, oks)) -> GcTzc.Lim.grants(y, q, max, ans):
  match q h:
    case Gc.Lim.none{} _:
      Unit{}
    case Gc.Lim.most{+l, +m} Tuple{+e, le}:
      ({==}, le)

def live.after(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +p: Nat, +a: Nat, +oks: List<&2, Bool>, +ans: List<&2, Bool>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, live: HpTz.Live(y, q, max, r, Hp.Eng{p, a, oks}, new, old), d: As.Drops(oks, ans)) ->
  HpTz.Live(y, q, max, r, Hp.Eng{p, a, ans}, new, old):
  (h, ((g, b), e)) = live
  (h, ((grants(y, q, a, oks, ans, d, g), b), e))
