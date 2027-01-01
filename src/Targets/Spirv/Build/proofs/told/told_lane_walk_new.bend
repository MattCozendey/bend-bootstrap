# walk_new.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_own_sim_spec.bend as SsQTz
import ./told_own_walk_runs.bend as RnQTz
import ./told_lane_walk_runs.bend as Rn9QTz
import ./told_own_walk_row.bend as RwQTz
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Compiler/Runtime/proofs/arr_tree.bend as At
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../shared/roles/proofs/any/fine.bend as Hv
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Select/proofs/own/sim_node.bend as NdQ
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../lane/sim_spec.bend as Ss9Q
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Select/proofs/walk_val.bend as W
import ../../../../../Compiler/Select/proofs/walk_tree.bend as Wt
import ../../../../../Compiler/Select/proofs/walk_test.bend as Wx

def new.kept.of(+own9: Ow.Own, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +ds: List<&2, A.Blk>, +f: NdQ.Flats(own9, x, h, ds), +j: Nat, +v: Fl.Val, +w2: Nt.Wd, +q: Nat, +deep: Ss.T(Nat.is_le(j, Nt.Flat.depth())), +tv: Ss.T(Fl.Val.is_term(v)), +gv: Ss.T(Re.Val.is_good(v, Re.Place.value{})), +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w2), kp: Wx.Kept(v, w2)) ->
  Hp.Ex(Gc.Tree, z => K.P2(Wt.Has(j, W.Tr.all(j, v), z), RnQTz.Tries(own9, x, h, z, q, Ss9Q.Helper.run(own9, gs, x, q, Sl.Rt.array.new(), [Nt.Wd.nat{j}, w2], h)))):
  (dv, (+dw, k)) = kp
  (At.Tree.all(j, Re.Tree.of(v)), (Wt.all.has(j, v, Re.Tree.of(v), Wt.leaf.has(v, Re.Tree.of(v), tv, dv, gv, {==})), Rn9QTz.new(own9, gs, ag, x, fine, h, live, ds, f, j, v, w2, holds, RwQTz.known(own9, x, fine, h, live, v, w2, dw, holds, k), deep, q)))
