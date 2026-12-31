# sim_node.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ./plain_arr_join.bend as Aj0
import ./plain_arr_node.bend as An0
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Compiler/Runtime/proofs/arr_join.bend as Aj
import ../../../../../Compiler/Runtime/proofs/arr_node.bend as An
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../shared/roles/proofs/any/fine.bend as Hv
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Select/proofs/sim_node.bend as Own9
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow

def nodes(+own9: Ow.Own, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +s: Nt.State, +v: Nt.Wd, +w: Nt.Wd, +z1: Gc.Tree, +z2: Gc.Tree, +ds: List<&2, A.Blk>, +env: An.Env(Own9.Few(x), ds, Ss.Fix.max(x), s, gs), +sp: Aj0.Space(own9, s, Aj.Node(), [v, w]), h: An.Shape(ds, v, z1), g: An.Shape(ds, w, z2)) ->
  An0.Nodes(own9, ds, Ss.Fix.max(x), s, An0.Node.run(own9, 3n+Own9.Few(x), v, w, s, gs), v, w, Own9.Node.tree(v, w, z1, z2)):
  match h g:
    case Inl{e} _:
      An0.cell.run(own9, Own9.Few(x), v, w, Own9.Node.tree(v, w, z1, z2), ds, Ss.Fix.max(x), s, gs, env, sp, An0.test.first(own9, s, v, w, e))
    case Inr{Tuple{+a, Tuple{+o, Tuple{+k, Tuple{+ux, Tuple{+ex, _}}}}}} Inl{e}:
      An0.cell.run(own9, Own9.Few(x), v, w, Own9.Node.tree(v, w, z1, z2), ds, Ss.Fix.max(x), s, gs, env, sp, (%Equal.sym(Nt.Wd, v, Nt.Wd.arr{a, o, k, ux}, ex) : An0.T(own9, s, _, w, False{}); An0.test.second(own9, s, a, o, k, ux, w, e)))
    case Inr{Tuple{+a, Tuple{+o, Tuple{+k, Tuple{+ux, Tuple{+ex, +ha}}}}}} Inr{Tuple{+a2, Tuple{+o2, Tuple{+k2, Tuple{+uy, Tuple{+ey, +hb}}}}}}:
      +p = {Nt.Wd.arr{a, o, k, ux} : Nt.Wd}
      +q = {Nt.Wd.arr{a2, o2, k2, uy} : Nt.Wd}
      %Equal.sym(Nt.Wd, v, p, ex) : An0.Nodes(own9, ds, Ss.Fix.max(x), s, An0.Node.run(own9, 3n+Own9.Few(x), _, w, s, gs), _, w, Own9.Node.tree(_, w, z1, z2))
      %Equal.sym(Nt.Wd, w, q, ey) : An0.Nodes(own9, ds, Ss.Fix.max(x), s, An0.Node.run(own9, 3n+Own9.Few(x), p, _, s, gs), p, _, Own9.Node.tree(p, _, z1, z2))
      An0.node.run(own9, Own9.Few(x), p, q, z1, z2, ds, Ss.Fix.max(x), s, gs, env, (%ey : Aj0.Space(own9, s, Aj.Node(), [p, _]); %ex : Aj0.Space(own9, s, Aj.Node(), [_, w]); sp), Inr{(a, (o, (k, (ux, ({==}, ha)))))}, Inr{(a2, (o2, (k2, (uy, ({==}, hb)))))})
