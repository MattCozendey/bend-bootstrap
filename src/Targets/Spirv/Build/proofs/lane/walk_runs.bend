# walk_runs.bend, for a heap that is Alive (Compiler/Runtime/proofs/gc_alive.bend). Made by handover/inside/alive.py

import Base
import ../../../../../Compiler/Select/proofs/alive/walk_runs.bend as Own9Q
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../shared/roles/proofs/any/sim_spec.bend as Ss9
import ../../../../../Compiler/Select/proofs/sim_node.bend as Nd
import ../../../../../Compiler/Runtime/proofs/gc_steps.bend as Gt
import ../../../../../Compiler/Select/proofs/alive/sim_spec.bend as SsQ
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Compiler/Select/proofs/walk_runs.bend as Own9
import ../../../../shared/roles/proofs/any/fine.bend as Hv
import ../../../../shared/roles/proofs/any/sim_funs.bend as Sd9
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Runtime/proofs/arr_shape.bend as Ash
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Runtime/proofs/arr_new.bend as Aw
import ../../../../../Compiler/Runtime/proofs/arr_tree.bend as At
import ../../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../../Compiler/Select/proofs/alive/sim_node.bend as NdQ
import ./sim_spec.bend as Ss9Q

def tries.later(+gs: Cl.Funs(), +x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +u: Nat, +ws: List<&2, Nt.Wd>, g: Own9Q.Tried(x, h, z, Ss9.Helper.run(gs, x, Nd.Enough(x), u, ws, h))) -> Own9Q.Tries(x, h, z, n, Ss9.Helper.run(gs, x, n, u, ws, h)):
  match g:
    case Tuple{+k, Tuple{+next, Inl{e}}}:
      Own9Q.later.none(x, h, z, n, Ss9.Helper.run(gs, x, n, u, ws, h), k, next, Gt.later(n, Nd.Enough(x), Nt.Fn.rt{u}, ws, Ss.Here.state(h), gs, Nt.Wd.none{}, Ss.Here.state(k), e))
    case Tuple{+k, Tuple{+next, Inr{Tuple{+a, Tuple{+j, Tuple{e, +holds}}}}}}:
      Own9Q.later.some(x, h, z, n, Ss9.Helper.run(gs, x, n, u, ws, h), k, next, a, j, holds, Gt.later(n, Nd.Enough(x), Nt.Fn.rt{u}, ws, Ss.Here.state(h), gs, Nt.Wd.arr{a, 0n, j, True{}}, Ss.Here.state(k), e))

def new(+gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +ds: List<&2, A.Blk>, +f: Nd.Flats(x, h, ds), +j: Nat, +v: Fl.Val, +w: Nt.Wd, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +known: Ash.Known(Ss.Here.state(h), w), +deep: Ss.T(Nat.is_le(j, Nt.Flat.depth())), +n: Nat) ->
  Own9Q.Tries(x, h, At.Tree.all(j, Re.Tree.of(v)), n, Ss9.Helper.run(gs, x, n, Sl.Rt.array.new(), [Nt.Wd.nat{j}, w], h)):
  +st = Ss.Here.state(h)
  +fl = Nt.State.flat(st)
  +r = Ss9.Helper.run(gs, x, Nd.Enough(x), Sl.Rt.array.new(), [Nt.Wd.nat{j}, w], h)
  tries.later(gs, x, h, At.Tree.all(j, Re.Tree.of(v)), n, Sl.Rt.array.new(), [Nt.Wd.nat{j}, w], Own9Q.made.of(x, fine, h, live, ds, f, v, w, holds, j, Aw.Act.all{}, r,
    Aw.new.run(Nd.Enough(x), j, w, ds, Ss.Fix.max(x), st, fl, gs, Sd9.new.found(gs, ag, x), Nd.flats.most(x, h, ds, f), {==}, Own9.max.now(x, h, ds, f), Own9.flat.now(x, h, ds, f), deep, known, Own9.big.less(x))))
