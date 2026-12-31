# sim_heap.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own_done.py

import Base
import ./sim_spec.bend as SsQ
import ../sim_spec.bend as Ss
import ../../../Native/impl.bend as Nt
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Runtime/proofs/own_heap.bend as Ow
import ./deep.bend as Dp9
import ../sim_heap.bend as Me9

def flats.top(+own9: Dp9.Deep(), x: Ss.Fix, -m: List<&2, Nt.Wd>, -r: Gc.Regs, -g: Hp.Eng, -new: List<&2, Gc.Spot>, -old: List<&2, Gc.Spot>, live: SsQ.Here.live(Dp9.own(own9), x, Ss.Here{m, r, g, new, old})) -> Ow.Flats(Dp9.own(own9), m, Hp.Eng.max(g)):
  match x live:
    case Ss.Fix{y, q, max, _, _} Tuple{hl, flats}:
      %Equal.sym(Nat, Hp.Eng.max(g), max, Ow.max.eq(Dp9.own(own9), y, q, max, r, g, new, old, hl)) : Ow.Flats(Dp9.own(own9), m, _)
      flats

def flats.in(+own9: Dp9.Deep(), x: Ss.Fix, -m: List<&2, Nt.Wd>, -n: List<&2, Nt.Wd>, -r: Gc.Regs, -g: Hp.Eng, -new: List<&2, Gc.Spot>, -old: List<&2, Gc.Spot>, +live: SsQ.Here.live(Dp9.own(own9), x, Ss.Here{m, r, g, new, old}), f: Ow.Flats(Dp9.own(own9), n, Hp.Eng.max(g))) -> SsQ.Here.live(Dp9.own(own9), x, Ss.Here{n, r, g, new, old}):
  match x live:
    case Ss.Fix{y, q, max, _, _} Tuple{+hl, _}:
      (hl, (%Ow.max.eq(Dp9.own(own9), y, q, max, r, g, new, old, hl) : Ow.Flats(Dp9.own(own9), n, _); f))
