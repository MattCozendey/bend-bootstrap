# gc_write.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_gc_heap.bend as HpTz
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/gc_write.bend as MeTz

def live.fit(-y: Rt.Layout, -q: Sp.Lim, -max: Nat, -r: Sp.Regs, -g: Hp.Eng, -new: List<&2, Sp.Spot>, -old: List<&2, Sp.Spot>, live: HpTz.Live(y, q, max, r, g, new, old)) -> Sp.Regs.fit(y, r, new, old):
  ((_, (fit, _)), _) = live
  fit

def live.at(+y: Rt.Layout, q: Sp.Lim, +max: Nat, r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +a: Nat, +new2: List<&2, Sp.Spot>, +old2: List<&2, Sp.Spot>,
  live: HpTz.Live(y, q, max, r, g, new, old), fit: Sp.Regs.fit(y, Hp.Regs.at(r, a), new2, old2)) -> HpTz.Live(y, q, max, Hp.Regs.at(r, a), g, new2, old2):
  match q r live:
    case Sp.Lim.none{} Sp.Regs{_, _, _, _, _, _, _, _} Tuple{Tuple{_, Tuple{_, Tuple{e, Tuple{p, m}}}}, Tuple{Tuple{b, c}, x}}:
      (({==}, (fit, (e, (p, m)))), ((b, c), x))
    case Sp.Lim.most{_, _} Sp.Regs{_, _, _, _, _, _, _, _} Tuple{Tuple{_, Tuple{_, Tuple{e, Tuple{p, m}}}}, Tuple{Tuple{b, c}, x}}:
      (({==}, (fit, (e, (p, m)))), ((b, c), x))

def HpTz.up(y, fine, q, max, r, g, new, old, live, a, past, room):
  live.at(y, q, max, r, g, new, old, a, new, old, live, MeTz.fit.move(y, fine, r, new, old, live.fit(y, q, max, r, g, new, old, live), a, past, room))

def HpTz.up.cell(y, fine, q, max, r, g, new, old, live, n, some, a, past, room):
  +small = Hp.Regs.is_small(y, r)
  live.at(y, q, max, r, g, new, old, a, Hp.New.add(small, Sp.Spot{Sp.Regs.hp(r), n}, new), Hp.Old.add(small, Sp.Spot{Sp.Regs.hp(r), n}, old), live,
    MeTz.fit.cell(y, fine, r, new, old, live.fit(y, q, max, r, g, new, old, live), n, some, a, past, room))
