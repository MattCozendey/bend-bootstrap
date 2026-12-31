# tree_view.bend, for a heap that is Alive (Compiler/Runtime/proofs/gc_alive.bend). Made by handover/inside/alive.py

import Base
import ./sim_spec.bend as SsQ
import ../tree_view.bend as Me9
import ./sim_node.bend as NdQ
import ../../../Flow/impl.bend as Fl
import ../sim_spec.bend as Ss
import ../../../Native/impl.bend as Nt
import ../rel.bend as Re
import ./tree_spec.bend as TsQ

def view(+x: Ss.Fix, +h: Ss.Here, live: SsQ.Here.live(x, h), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w)) -> Me9.View(x, h, v, w):
  Me9.view.ds(x, h, v, term, good, w, holds, NdQ.flats(x, h, live))
