# walk_runs.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_own_walk_runs.bend as Own9QTz
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_steps.bend as Gt
import ../../../../../Compiler/Select/proofs/sim_node.bend as Nd
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../lane/sim_spec.bend as Ss9Q
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ./told_own_sim_spec.bend as SsQTz
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Compiler/Runtime/proofs/arr_shape.bend as Ash
import ../../../../../Compiler/Runtime/proofs/arr_tree.bend as At
import ../../../../../Compiler/Runtime/proofs/arr_new.bend as Aw
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../shared/roles/proofs/any/fine.bend as Hv
import ../../../../../Compiler/Select/proofs/own/sim_node.bend as NdQ
import ../../../../../Compiler/Select/proofs/walk_runs.bend as Own9
import ../../../../../Compiler/Select/proofs/own/walk_runs.bend as Own9Q
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../shared/roles/proofs/any/sim_funs.bend as Sd9
import ../../../../../Compiler/Select/impl.bend as Sl

def tries.later(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +u: Nat, +ws: List<&2, Nt.Wd>, g: Own9QTz.Tried(own9, x, h, z, Ss9Q.Helper.run(own9, gs, x, Nd.Enough(x), u, ws, h))) -> Own9QTz.Tries(own9, x, h, z, n, Ss9Q.Helper.run(own9, gs, x, n, u, ws, h)):
  match g:
    case Tuple{+k, Tuple{+next, Inl{e}}}:
      Own9QTz.later.none(own9, x, h, z, n, Ss9Q.Helper.run(own9, gs, x, n, u, ws, h), k, next, Gt.later(n, Nd.Enough(x), Nt.Fn.rt{u}, ws, SsQ.Here.state(own9, h), gs, Nt.Wd.none{}, SsQ.Here.state(own9, k), e))
    case Tuple{+k, Tuple{+next, Inr{Tuple{+a, Tuple{+j, Tuple{e, +holds}}}}}}:
      Own9QTz.later.some(own9, x, h, z, n, Ss9Q.Helper.run(own9, gs, x, n, u, ws, h), k, next, a, j, holds, Gt.later(n, Nd.Enough(x), Nt.Fn.rt{u}, ws, SsQ.Here.state(own9, h), gs, Nt.Wd.arr{a, 0n, j, True{}}, SsQ.Here.state(own9, k), e))

def new(+own9: Ow.Own, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +ds: List<&2, A.Blk>, +f: NdQ.Flats(own9, x, h, ds), +j: Nat, +v: Fl.Val, +w: Nt.Wd, +holds: SsQ.Here.holds(own9, h, Re.Tree.of(v), w), +known: Ash.Known(SsQ.Here.state(own9, h), w), +deep: Ss.T(Nat.is_le(j, Nt.Flat.depth())), +n: Nat) ->
  Own9QTz.Tries(own9, x, h, At.Tree.all(j, Re.Tree.of(v)), n, Ss9Q.Helper.run(own9, gs, x, n, Sl.Rt.array.new(), [Nt.Wd.nat{j}, w], h)):
  +st = SsQ.Here.state(own9, h)
  +fl = Nt.State.flat(st)
  +r = Ss9Q.Helper.run(own9, gs, x, Nd.Enough(x), Sl.Rt.array.new(), [Nt.Wd.nat{j}, w], h)
  tries.later(own9, gs, x, h, At.Tree.all(j, Re.Tree.of(v)), n, Sl.Rt.array.new(), [Nt.Wd.nat{j}, w], Own9QTz.made.of(own9, x, fine, h, live, ds, f, v, w, holds, j, Aw.Act.all{}, r,
    Aw.new.run(Nd.Enough(x), j, w, ds, Ss.Fix.max(x), st, fl, gs, Sd9.new.found(gs, ag, x), NdQ.flats.most(own9, x, h, ds, f), {==}, Own9Q.max.now(own9, x, h, ds, f), Own9Q.flat.now(own9, x, h, ds, f), deep, known, Own9.big.less(x))))
