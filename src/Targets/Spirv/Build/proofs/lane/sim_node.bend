# sim_node.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ./sim_spec.bend as Ss9Q
import ../../../../../Compiler/Select/proofs/own/sim_node.bend as Own9Q
import ../../../../../Compiler/Select/proofs/sim_node.bend as Own9
import ../../../../../Compiler/Runtime/proofs/gc_steps.bend as Gt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Compiler/Select/proofs/sim_flat.bend as Sf
import ../../../../../Compiler/Runtime/proofs/arr_node.bend as An
import ../../../../shared/roles/proofs/any/fine.bend as Hv
import ../../../../shared/roles/proofs/any/sim_funs.bend as Sd9
import ../../../../shared/roles/proofs/any/sim_node.bend as Me9
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Runtime/proofs/arr_join.bend as Aj
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Select/proofs/own/sim_row.bend as SwQ
import ../../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../../Compiler/Select/proofs/own/sim_flat.bend as SfQ
import ./fine.bend as HvQ

def ends(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +a: Nat, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +u: Nat, +ws: List<&2, Nt.Wd>, g: SsQ.Gives(own9, x, a, h, z, Ss9Q.Helper.run(own9, gs, x, Own9.Enough(x), u, ws, h))) -> Own9Q.Ends(own9, x, a, h, z, n, Ss9Q.Helper.run(own9, gs, x, n, u, ws, h)):
  (+w, (+k, (e, (live, (after, holds))))) = g
  Own9Q.ends.of(own9, x, a, h, z, n, Ss9Q.Helper.run(own9, gs, x, n, u, ws, h), w, k, live, after, holds, Gt.later(n, Own9.Enough(x), Nt.Fn.rt{u}, ws, SsQ.Here.state(own9, h), gs, w, SsQ.Here.state(own9, k), e))

def env(+own9: Ow.Own, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +h: Ss.Here, +ds: List<&2, A.Blk>, f: Own9Q.Flats(own9, x, h, ds)) -> An.Env(Own9.Few(x), ds, Ss.Fix.max(x), SsQ.Here.state(own9, h), gs):
  (most, (e, isf)) = f
  (Sd9.found(gs, ag, x), (most, (e, ((%Equal.sym(Nt.Wd, Nt.State.flat(SsQ.Here.state(own9, h)), Nt.Mem.get(Sf.Here.mem(h), Nt.Flat.at()), Own9Q.flat.eq(own9, h)) : A.Flat.is(_, ds, Ss.Fix.max(x)); isf), Own9.few.steps(x)))))

def node.of(+own9: Ow.Own, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, 2n), +v: Nt.Wd, +w: Nt.Wd, +z1: Gc.Tree, +z2: Gc.Tree, +v1: Ss.T(Own9.Is.whole(z1)), +v2: Ss.T(Own9.Is.whole(z2)), +one: SsQ.Here.holds(own9, h, z1, v), +two: SsQ.Here.holds(own9, h, z2, w), +all: SsQ.Here.all(own9, h, Own9.Node.trees(z1, z2), [v, w]), +ds: List<&2, A.Blk>, +g: Own9Q.Flats(own9, x, h, ds)) ->
  Own9Q.Made(own9, x, h, v, w, z1, z2, Ss9Q.Helper.run(own9, gs, x, Own9.Enough(x), Sl.Rt.node(), [v, w], h)):
  +isf = Own9Q.flats.is(own9, x, h, ds, g)
  Own9Q.joins(own9, x, fine, h, live, ds, v, w, z1, z2, An.Node.run(3n+Own9.Few(x), v, w, SsQ.Here.state(own9, h), gs), isf, Own9Q.flats.most(own9, x, h, ds, g), room, all,
    Me9.nodes(gs, ag, x, SsQ.Here.state(own9, h), v, w, z1, z2, ds, env(own9, gs, ag, x, h, ds, g), Own9Q.space(own9, x, fine, h, live, Aj.Node(), [v, w], Own9.Node.trees(z1, z2), all, ({==}, ({==}, {==})), room), Own9Q.shape.here(own9, h, z1, v, ds, Ss.Fix.max(x), isf, Own9Q.flats.most(own9, x, h, ds, g), v1, one), Own9Q.shape.here(own9, h, z2, w, ds, Ss.Fix.max(x), isf, Own9Q.flats.most(own9, x, h, ds, g), v2, two)))

def node.with(+own9: Ow.Own, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, 2n), +v: Nt.Wd, +w: Nt.Wd, +z1: Gc.Tree, +z2: Gc.Tree, +v1: Ss.T(Own9.Is.whole(z1)), +v2: Ss.T(Own9.Is.whole(z2)), +one: SsQ.Here.holds(own9, h, z1, v), +two: SsQ.Here.holds(own9, h, z2, w), +all: SsQ.Here.all(own9, h, Own9.Node.trees(z1, z2), [v, w]), f: Hp.Ex(List<&2, A.Blk>, ds => Own9Q.Flats(own9, x, h, ds))) ->
  Own9Q.Made(own9, x, h, v, w, z1, z2, Ss9Q.Helper.run(own9, gs, x, Own9.Enough(x), Sl.Rt.node(), [v, w], h)):
  (+ds, g) = f
  node.of(own9, gs, ag, x, fine, h, live, room, v, w, z1, z2, v1, v2, one, two, all, ds, g)

def node(+own9: Ow.Own, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, 2n), +v: Nt.Wd, +w: Nt.Wd, +z1: Gc.Tree, +z2: Gc.Tree, +v1: Ss.T(Own9.Is.whole(z1)), +v2: Ss.T(Own9.Is.whole(z2)), +one: SsQ.Here.holds(own9, h, z1, v), +two: SsQ.Here.holds(own9, h, z2, w), +n: Nat) ->
  Own9Q.Ends(own9, x, 2n, h, Own9.Node.tree(v, w, z1, z2), n, Ss9Q.Helper.run(own9, gs, x, n, Sl.Rt.node(), [v, w], h)):
  ends(own9, gs, x, 2n, h, Own9.Node.tree(v, w, z1, z2), n, Sl.Rt.node(), [v, w], node.with(own9, gs, ag, x, fine, h, live, room, v, w, z1, z2, v1, v2, one, two, Own9Q.both(own9, h, v, w, z1, z2, one, two), Own9Q.flats(own9, x, h, live)))

def leaf.at(+own9: Ow.Own, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most()), +ds: List<&2, A.Blk>, +f: Own9Q.Flats(own9, x, h, ds), +d: Bool, +z: Gc.Tree, +a: Nat, +s: Nat, +k: Nat, +u: Bool, +e: {k == 0n : Nat}, +r: A.Arr(ds, a, s, k, Gc.Tree.cell{Own9.Leaf(), d, Own9.One(z)}), -G: @-r: Nt.Res -> Data, f1: @+r: Nt.Res -> An.Leafs(SsQ.Here.state(own9, h), r, Gc.Tree.cell{Own9.Leaf(), d, Own9.One(z)}) -> G(r)) ->
  G(Ss9Q.Helper.run(own9, gs, x, Own9.Leaf.steps(x), Sl.Rt.leaf(), [Nt.Wd.arr{a, s, k, u}], h)):
  %Equal.sym(Nat, k, 0n, e) : G(Ss9Q.Helper.run(own9, gs, x, Own9.Leaf.steps(x), Sl.Rt.leaf(), [Nt.Wd.arr{a, s, _, u}], h))
  f1(An.Leaf.run(Own9.Leaf.steps(x), Nt.Wd.arr{a, s, 0n, u}, SsQ.Here.state(own9, h), gs),
    An.leaf.run(Nat.add(10n, Ss.Far(x)), a, s, u, Gc.Tree.cell{Own9.Leaf(), d, Own9.One(z)}, ds, Ss.Fix.max(x), SsQ.Here.state(own9, h), gs, Sd9.leaf.found(gs, ag, x), Own9Q.flats.most(own9, x, h, ds, f),
      (%Equal.sym(Nt.Wd, Nt.State.flat(SsQ.Here.state(own9, h)), Nt.Mem.get(Sf.Here.mem(h), Nt.Flat.at()), Own9Q.flat.eq(own9, h)) : A.Flat.is(_, ds, Ss.Fix.max(x)); Own9Q.flats.is(own9, x, h, ds, f)), SwQ.roomy(own9, x, fine, h, live, room), Own9.leaf.steps(x), (%e : A.Arr(ds, a, s, _, Gc.Tree.cell{Own9.Leaf(), d, Own9.One(z)}); r)))

def leaf.in(+own9: Ow.Own, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most()), +ds: List<&2, A.Blk>, +f: Own9Q.Flats(own9, x, h, ds), +d: Bool, +z: Gc.Tree, +w: Nt.Wd, i: Ah.Flat(Gc.Tree.cell{Own9.Leaf(), d, Own9.One(z)}, Sf.Here.mem(h), w), -G: @-r: Nt.Res -> Data, f1: @+r: Nt.Res -> An.Leafs(SsQ.Here.state(own9, h), r, Gc.Tree.cell{Own9.Leaf(), d, Own9.One(z)}) -> G(r)) -> G(Ss9Q.Helper.run(own9, gs, x, Own9.Leaf.steps(x), Sl.Rt.leaf(), [w], h)):
  (+es, (+a, (+s, (+k, (+u, (e, (di, r))))))) = i
  +q = {(%Ah.dir.of.same(Sf.Here.mem(h), es, ds, di, Ah.dir.in(Sf.Here.mem(h), ds, Ss.Fix.max(x), Own9Q.flats.most(own9, x, h, ds, f), Own9Q.flats.is(own9, x, h, ds, f))) : A.Arr(_, a, s, k, Gc.Tree.cell{Own9.Leaf(), d, Own9.One(z)}); r) : A.Arr(ds, a, s, k, Gc.Tree.cell{Own9.Leaf(), d, Own9.One(z)})}
  %Equal.sym(Nt.Wd, w, Nt.Wd.arr{a, s, k, u}, e) : G(Ss9Q.Helper.run(own9, gs, x, Own9.Leaf.steps(x), Sl.Rt.leaf(), [_], h))
  leaf.at(own9, gs, ag, x, fine, h, live, room, ds, f, d, z, a, s, k, u, Own9.leaf.zero(k, ds, a, s, d, z, q), q, G, f1)

def leaf.with(+own9: Ow.Own, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most()), +d: Bool, +z: Gc.Tree, +w: Nt.Wd, i: Ah.Flat(Gc.Tree.cell{Own9.Leaf(), d, Own9.One(z)}, Sf.Here.mem(h), w), f: Hp.Ex(List<&2, A.Blk>, ds => Own9Q.Flats(own9, x, h, ds)), -G: @-r: Nt.Res -> Data, f1: @+r: Nt.Res -> An.Leafs(SsQ.Here.state(own9, h), r, Gc.Tree.cell{Own9.Leaf(), d, Own9.One(z)}) -> G(r)) -> G(Ss9Q.Helper.run(own9, gs, x, Own9.Leaf.steps(x), Sl.Rt.leaf(), [w], h)):
  (+ds, g) = f
  leaf.in(own9, gs, ag, x, fine, h, live, room, ds, g, d, z, w, i, G, f1)

def taken(+own9: Ow.Own, +gs: Cl.Funs(), +x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +ws: List<&2, Nt.Wd>, g: SsQ.Gives(own9, x, Sl.Row.most(), h, z, Ss9Q.Helper.run(own9, gs, x, Own9.Leaf.steps(x), Sl.Rt.leaf(), ws, h))) -> Own9Q.Taken(own9, x, h, z, n, Ss9Q.Helper.run(own9, gs, x, n, Sl.Rt.leaf(), ws, h)):
  (+w, (+k, (e, (live, (after, holds))))) = g
  Own9Q.taken.later(own9, x, h, z, n, Ss9Q.Helper.run(own9, gs, x, n, Sl.Rt.leaf(), ws, h), w, k, live, after, holds, Gt.later(n, Own9.Leaf.steps(x), Nt.Fn.rt{Sl.Rt.leaf()}, ws, SsQ.Here.state(own9, h), gs, w, SsQ.Here.state(own9, k), e))

def leaf(+own9: Ow.Own, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most()), +d: Bool, +z: Gc.Tree, +w: Nt.Wd, i: Ah.Flat(Gc.Tree.cell{Own9.Leaf(), d, Own9.One(z)}, Sf.Here.mem(h), w), +n: Nat) -> Own9Q.Taken(own9, x, h, z, n, Ss9Q.Helper.run(own9, gs, x, n, Sl.Rt.leaf(), [w], h)):
  taken(own9, gs, x, h, z, n, [w], leaf.with(own9, gs, ag, x, fine, h, live, room, d, z, w, i, Own9Q.flats(own9, x, h, live), r => SsQ.Gives(own9, x, Sl.Row.most(), h, z, r), +r => +l => Own9Q.leaf.gives(own9, x, fine, h, live, room, d, z, r, l)))
