# sim_node.bend of Compiler/Select/proofs, for each list gs of functions that has those of fine.bend. Made by a script

import Base
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/gc_steps.bend as Gt
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Compiler/Runtime/proofs/arr_join.bend as Aj
import ../../../../../Compiler/Runtime/proofs/arr_node.bend as An
import ../../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/sim_row.bend as Sw
import ../../../../../Compiler/Select/proofs/sim_flat.bend as Sf
import ./sim_funs.bend as Sd9
import ./sim_spec.bend as Ss9
import ../../../../../Compiler/Select/proofs/sim_node.bend as Own9
import ../closed.bend as Cl
import ./fine.bend as Hv

def ends(+gs: Cl.Funs(), +x: Ss.Fix, +a: Nat, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +u: Nat, +ws: List<&2, Nt.Wd>, g: Ss.Gives(x, a, h, z, Ss9.Helper.run(gs, x, Own9.Enough(x), u, ws, h))) -> Own9.Ends(x, a, h, z, n, Ss9.Helper.run(gs, x, n, u, ws, h)):
  (+w, (+k, (e, (live, (after, holds))))) = g
  Own9.ends.of(x, a, h, z, n, Ss9.Helper.run(gs, x, n, u, ws, h), w, k, live, after, holds, Gt.later(n, Own9.Enough(x), Nt.Fn.rt{u}, ws, Ss.Here.state(h), gs, w, Ss.Here.state(k), e))

def env(+gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +h: Ss.Here, +ds: List<&2, A.Blk>, f: Own9.Flats(x, h, ds)) -> An.Env(Own9.Few(x), ds, Ss.Fix.max(x), Ss.Here.state(h), gs):
  (most, (e, isf)) = f
  (Sd9.found(gs, ag, x), (most, (e, ((%Equal.sym(Nt.Wd, Nt.State.flat(Ss.Here.state(h)), Nt.Mem.get(Sf.Here.mem(h), Nt.Flat.at()), Own9.flat.eq(h)) : A.Flat.is(_, ds, Ss.Fix.max(x)); isf), Own9.few.steps(x)))))

def nodes(+gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +s: Nt.State, +v: Nt.Wd, +w: Nt.Wd, +z1: Gc.Tree, +z2: Gc.Tree, +ds: List<&2, A.Blk>, +env: An.Env(Own9.Few(x), ds, Ss.Fix.max(x), s, gs), +sp: Aj.Space(s, Aj.Node(), [v, w]), h: An.Shape(ds, v, z1), g: An.Shape(ds, w, z2)) ->
  An.Nodes(ds, Ss.Fix.max(x), s, An.Node.run(3n+Own9.Few(x), v, w, s, gs), v, w, Own9.Node.tree(v, w, z1, z2)):
  match h g:
    case Inl{e} _:
      An.cell.run(Own9.Few(x), v, w, Own9.Node.tree(v, w, z1, z2), ds, Ss.Fix.max(x), s, gs, env, sp, An.test.first(s, v, w, e))
    case Inr{Tuple{+a, Tuple{+o, Tuple{+k, Tuple{+ux, Tuple{+ex, _}}}}}} Inl{e}:
      An.cell.run(Own9.Few(x), v, w, Own9.Node.tree(v, w, z1, z2), ds, Ss.Fix.max(x), s, gs, env, sp, (%Equal.sym(Nt.Wd, v, Nt.Wd.arr{a, o, k, ux}, ex) : An.T(s, _, w, False{}); An.test.second(s, a, o, k, ux, w, e)))
    case Inr{Tuple{+a, Tuple{+o, Tuple{+k, Tuple{+ux, Tuple{+ex, +ha}}}}}} Inr{Tuple{+a2, Tuple{+o2, Tuple{+k2, Tuple{+uy, Tuple{+ey, +hb}}}}}}:
      +p = {Nt.Wd.arr{a, o, k, ux} : Nt.Wd}
      +q = {Nt.Wd.arr{a2, o2, k2, uy} : Nt.Wd}
      %Equal.sym(Nt.Wd, v, p, ex) : An.Nodes(ds, Ss.Fix.max(x), s, An.Node.run(3n+Own9.Few(x), _, w, s, gs), _, w, Own9.Node.tree(_, w, z1, z2))
      %Equal.sym(Nt.Wd, w, q, ey) : An.Nodes(ds, Ss.Fix.max(x), s, An.Node.run(3n+Own9.Few(x), p, _, s, gs), p, _, Own9.Node.tree(p, _, z1, z2))
      An.node.run(Own9.Few(x), p, q, z1, z2, ds, Ss.Fix.max(x), s, gs, env, (%ey : Aj.Space(s, Aj.Node(), [p, _]); %ex : Aj.Space(s, Aj.Node(), [_, w]); sp), Inr{(a, (o, (k, (ux, ({==}, ha)))))}, Inr{(a2, (o2, (k2, (uy, ({==}, hb)))))})

def node.of(+gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 2n), +v: Nt.Wd, +w: Nt.Wd, +z1: Gc.Tree, +z2: Gc.Tree, +v1: Ss.T(Own9.Is.whole(z1)), +v2: Ss.T(Own9.Is.whole(z2)), +one: Ss.Here.holds(h, z1, v), +two: Ss.Here.holds(h, z2, w), +all: Ss.Here.all(h, Own9.Node.trees(z1, z2), [v, w]), +ds: List<&2, A.Blk>, +g: Own9.Flats(x, h, ds)) ->
  Own9.Made(x, h, v, w, z1, z2, Ss9.Helper.run(gs, x, Own9.Enough(x), Sl.Rt.node(), [v, w], h)):
  +isf = Own9.flats.is(x, h, ds, g)
  Own9.joins(x, fine, h, live, ds, v, w, z1, z2, An.Node.run(3n+Own9.Few(x), v, w, Ss.Here.state(h), gs), isf, Own9.flats.most(x, h, ds, g), room, all,
    nodes(gs, ag, x, Ss.Here.state(h), v, w, z1, z2, ds, env(gs, ag, x, h, ds, g), Own9.space(x, fine, h, live, Aj.Node(), [v, w], Own9.Node.trees(z1, z2), all, ({==}, ({==}, {==})), room), Own9.shape.here(h, z1, v, ds, Ss.Fix.max(x), isf, Own9.flats.most(x, h, ds, g), v1, one), Own9.shape.here(h, z2, w, ds, Ss.Fix.max(x), isf, Own9.flats.most(x, h, ds, g), v2, two)))

def node.with(+gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 2n), +v: Nt.Wd, +w: Nt.Wd, +z1: Gc.Tree, +z2: Gc.Tree, +v1: Ss.T(Own9.Is.whole(z1)), +v2: Ss.T(Own9.Is.whole(z2)), +one: Ss.Here.holds(h, z1, v), +two: Ss.Here.holds(h, z2, w), +all: Ss.Here.all(h, Own9.Node.trees(z1, z2), [v, w]), f: Hp.Ex(List<&2, A.Blk>, ds => Own9.Flats(x, h, ds))) ->
  Own9.Made(x, h, v, w, z1, z2, Ss9.Helper.run(gs, x, Own9.Enough(x), Sl.Rt.node(), [v, w], h)):
  (+ds, g) = f
  node.of(gs, ag, x, fine, h, live, room, v, w, z1, z2, v1, v2, one, two, all, ds, g)

def node(+gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, 2n), +v: Nt.Wd, +w: Nt.Wd, +z1: Gc.Tree, +z2: Gc.Tree, +v1: Ss.T(Own9.Is.whole(z1)), +v2: Ss.T(Own9.Is.whole(z2)), +one: Ss.Here.holds(h, z1, v), +two: Ss.Here.holds(h, z2, w), +n: Nat) ->
  Own9.Ends(x, 2n, h, Own9.Node.tree(v, w, z1, z2), n, Ss9.Helper.run(gs, x, n, Sl.Rt.node(), [v, w], h)):
  ends(gs, x, 2n, h, Own9.Node.tree(v, w, z1, z2), n, Sl.Rt.node(), [v, w], node.with(gs, ag, x, fine, h, live, room, v, w, z1, z2, v1, v2, one, two, Own9.both(h, v, w, z1, z2, one, two), Own9.flats(x, h, live)))

def leaf.at(+gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, Sl.Row.most()), +ds: List<&2, A.Blk>, +f: Own9.Flats(x, h, ds), +d: Bool, +z: Gc.Tree, +a: Nat, +s: Nat, +k: Nat, +u: Bool, +e: {k == 0n : Nat}, +r: A.Arr(ds, a, s, k, Gc.Tree.cell{Own9.Leaf(), d, Own9.One(z)}), -G: @-r: Nt.Res -> Data, f1: @+r: Nt.Res -> An.Leafs(Ss.Here.state(h), r, Gc.Tree.cell{Own9.Leaf(), d, Own9.One(z)}) -> G(r)) ->
  G(Ss9.Helper.run(gs, x, Own9.Leaf.steps(x), Sl.Rt.leaf(), [Nt.Wd.arr{a, s, k, u}], h)):
  %Equal.sym(Nat, k, 0n, e) : G(Ss9.Helper.run(gs, x, Own9.Leaf.steps(x), Sl.Rt.leaf(), [Nt.Wd.arr{a, s, _, u}], h))
  f1(An.Leaf.run(Own9.Leaf.steps(x), Nt.Wd.arr{a, s, 0n, u}, Ss.Here.state(h), gs),
    An.leaf.run(Nat.add(10n, Ss.Far(x)), a, s, u, Gc.Tree.cell{Own9.Leaf(), d, Own9.One(z)}, ds, Ss.Fix.max(x), Ss.Here.state(h), gs, Sd9.leaf.found(gs, ag, x), Own9.flats.most(x, h, ds, f),
      (%Equal.sym(Nt.Wd, Nt.State.flat(Ss.Here.state(h)), Nt.Mem.get(Sf.Here.mem(h), Nt.Flat.at()), Own9.flat.eq(h)) : A.Flat.is(_, ds, Ss.Fix.max(x)); Own9.flats.is(x, h, ds, f)), Sw.roomy(x, fine, h, live, room), Own9.leaf.steps(x), (%e : A.Arr(ds, a, s, _, Gc.Tree.cell{Own9.Leaf(), d, Own9.One(z)}); r)))

def leaf.in(+gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, Sl.Row.most()), +ds: List<&2, A.Blk>, +f: Own9.Flats(x, h, ds), +d: Bool, +z: Gc.Tree, +w: Nt.Wd, i: Ah.Flat(Gc.Tree.cell{Own9.Leaf(), d, Own9.One(z)}, Sf.Here.mem(h), w), -G: @-r: Nt.Res -> Data, f1: @+r: Nt.Res -> An.Leafs(Ss.Here.state(h), r, Gc.Tree.cell{Own9.Leaf(), d, Own9.One(z)}) -> G(r)) -> G(Ss9.Helper.run(gs, x, Own9.Leaf.steps(x), Sl.Rt.leaf(), [w], h)):
  (+es, (+a, (+s, (+k, (+u, (e, (di, r))))))) = i
  +q = {(%Ah.dir.of.same(Sf.Here.mem(h), es, ds, di, Ah.dir.in(Sf.Here.mem(h), ds, Ss.Fix.max(x), Own9.flats.most(x, h, ds, f), Own9.flats.is(x, h, ds, f))) : A.Arr(_, a, s, k, Gc.Tree.cell{Own9.Leaf(), d, Own9.One(z)}); r) : A.Arr(ds, a, s, k, Gc.Tree.cell{Own9.Leaf(), d, Own9.One(z)})}
  %Equal.sym(Nt.Wd, w, Nt.Wd.arr{a, s, k, u}, e) : G(Ss9.Helper.run(gs, x, Own9.Leaf.steps(x), Sl.Rt.leaf(), [_], h))
  leaf.at(gs, ag, x, fine, h, live, room, ds, f, d, z, a, s, k, u, Own9.leaf.zero(k, ds, a, s, d, z, q), q, G, f1)

def leaf.with(+gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, Sl.Row.most()), +d: Bool, +z: Gc.Tree, +w: Nt.Wd, i: Ah.Flat(Gc.Tree.cell{Own9.Leaf(), d, Own9.One(z)}, Sf.Here.mem(h), w), f: Hp.Ex(List<&2, A.Blk>, ds => Own9.Flats(x, h, ds)), -G: @-r: Nt.Res -> Data, f1: @+r: Nt.Res -> An.Leafs(Ss.Here.state(h), r, Gc.Tree.cell{Own9.Leaf(), d, Own9.One(z)}) -> G(r)) -> G(Ss9.Helper.run(gs, x, Own9.Leaf.steps(x), Sl.Rt.leaf(), [w], h)):
  (+ds, g) = f
  leaf.in(gs, ag, x, fine, h, live, room, ds, g, d, z, w, i, G, f1)

def taken(+gs: Cl.Funs(), +x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +ws: List<&2, Nt.Wd>, g: Ss.Gives(x, Sl.Row.most(), h, z, Ss9.Helper.run(gs, x, Own9.Leaf.steps(x), Sl.Rt.leaf(), ws, h))) -> Own9.Taken(x, h, z, n, Ss9.Helper.run(gs, x, n, Sl.Rt.leaf(), ws, h)):
  (+w, (+k, (e, (live, (after, holds))))) = g
  Own9.taken.later(x, h, z, n, Ss9.Helper.run(gs, x, n, Sl.Rt.leaf(), ws, h), w, k, live, after, holds, Gt.later(n, Own9.Leaf.steps(x), Nt.Fn.rt{Sl.Rt.leaf()}, ws, Ss.Here.state(h), gs, w, Ss.Here.state(k), e))

def leaf(+gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +room: Ss.Here.room(h, Sl.Row.most()), +d: Bool, +z: Gc.Tree, +w: Nt.Wd, i: Ah.Flat(Gc.Tree.cell{Own9.Leaf(), d, Own9.One(z)}, Sf.Here.mem(h), w), +n: Nat) -> Own9.Taken(x, h, z, n, Ss9.Helper.run(gs, x, n, Sl.Rt.leaf(), [w], h)):
  taken(gs, x, h, z, n, [w], leaf.with(gs, ag, x, fine, h, live, room, d, z, w, i, Own9.flats(x, h, live), r => Ss.Gives(x, Sl.Row.most(), h, z, r), +r => +l => Own9.leaf.gives(x, fine, h, live, room, d, z, r, l)))
