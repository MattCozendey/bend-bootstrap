# tree_view.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_own_sim_spec.bend as SsQTz
import ../../../../../Compiler/Select/proofs/own/tree_view.bend as MeTz
import ./told_own_sim_node.bend as NdQTz
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ

def view(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, live: SsQTz.Here.live(own9, x, h), +v: Fl.Val, +term: Ss.T(Fl.Val.is_term(v)), +good: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +w: Nt.Wd, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w)) -> MeTz.View(own9, x, h, v, w):
  MeTz.view.ds(own9, x, h, v, term, good, w, holds, NdQTz.flats(own9, x, h, live))
