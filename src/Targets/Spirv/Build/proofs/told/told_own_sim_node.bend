# sim_node.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_own_sim_spec.bend as SsQTz
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Select/proofs/sim_node.bend as Me9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Runtime/proofs/gc_steps.bend as Gt
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ./told_own_heap.bend as OwTz
import ../../../../../Compiler/Select/proofs/own/sim_node.bend as MeTz
import ../../../../../Compiler/Runtime/proofs/arr_join.bend as Aj
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ./told_own_sim_heap.bend as ShQTz
import ../../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Flow/spec.bend as Fs
import ./told_own_sim_array.bend as SyQTz
import ./told_own_sim_flat.bend as SfQTz
import ../../../../../Compiler/Select/proofs/own/sim_heap.bend as ShQ
import ../../../../../Compiler/Runtime/proofs/arr_dir.bend as Ad
import ../../../../../Compiler/Runtime/proofs/arr_node.bend as An
import ../../../../../Compiler/Select/proofs/sim_flat.bend as Sf
import ./told_own_sim_row.bend as SwQTz
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/sim_funs.bend as Sd

def Ends(+own9: Ow.Own, +x: Ss.Fix, +a: Nat, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(Me9.Enough(x), n, r), SsQTz.Gives(own9, x, a, h, z, r))

def ends.of(+own9: Ow.Own, +x: Ss.Fix, +a: Nat, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +r: Nt.Res, +w: Nt.Wd, +k: Ss.Here, live: SsQTz.Here.live(own9, x, k), after: SsQ.Here.after(own9, a, h, k), holds: SsQ.Here.holds(own9, k, z, w), l: Gt.Later(n, Me9.Enough(x), r, Nt.Res.ret{w, SsQ.Here.state(own9, k)})) -> Ends(own9, x, a, h, z, n, r):
  match l:
    case Inl{e}:
      Inr{(w, (k, (e, (live, (after, holds)))))}
    case Inr{m}:
      Inl{m}

def ends(+own9: Ow.Own, +x: Ss.Fix, +a: Nat, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +u: Nat, +ws: List<&2, Nt.Wd>, g: SsQTz.Gives(own9, x, a, h, z, SsQ.Helper.run(own9, x, Me9.Enough(x), u, ws, h))) -> Ends(own9, x, a, h, z, n, SsQ.Helper.run(own9, x, n, u, ws, h)):
  (+w, (+k, (e, (live, (after, holds))))) = g
  ends.of(own9, x, a, h, z, n, SsQ.Helper.run(own9, x, n, u, ws, h), w, k, live, after, holds, Gt.later(n, Me9.Enough(x), Nt.Fn.rt{u}, ws, SsQ.Here.state(own9, h), Ss.Fix.fs(x), w, SsQ.Here.state(own9, k), e))

def space.each(+own9: Ow.Own, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: OwTz.Live(own9, y, q, max, r, g, new, old),
  +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +zs: Gc.Tree, +shape: Hp.Cell.shape(t, ws), +room: Gc.Le(Nat.add(Nv.Wds.length(ws), Gc.Regs.hp(r)), Hp.Regs.most(y, r)), h: Ow.Holds.each(own9, zs, m, new, old, ws)) -> Aj.Space(Ow.state(own9, m, r, g), t, ws):
  match h:
    case Inl{p}:
      MeTz.space.regs(own9, m, r, g, t, ws, OwTz.cell.test(own9, y, fine, q, max, m, r, g, new, old, live, t, ws, zs, p, shape, room))
    case Inr{Tuple{+ds, Tuple{_, Tuple{+ys, Tuple{_, p}}}}}:
      MeTz.space.regs(own9, m, r, g, t, ws, OwTz.cell.test(own9, y, fine, q, max, m, r, g, new, old, live, t, ws, ys, p, shape, room))

def space(+own9: Ow.Own, x: Ss.Fix, fine: SsQ.Fix.fine(own9, x), h: Ss.Here, live: SsQTz.Here.live(own9, x, h), +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +zs: Gc.Tree, +holds: SsQ.Here.all(own9, h, zs, ws), +shape: Hp.Cell.shape(t, ws), +room: Ss.Here.room(h, Nv.Wds.length(ws))) -> Aj.Space(SsQ.Here.state(own9, h), t, ws):
  match x fine h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old}:
      space.each(own9, y, layout, q, max, m, r, g, new, old, ShQTz.live.out(own9, y, q, max, st, ps, m, r, g, new, old, live), t, ws, zs, shape, Sh.cell.most(y, r, Nv.Wds.length(ws), room), Ow.all.each(own9, zs, m, new, old, ws, holds))

def flats.of(+own9: Ow.Own, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, live: OwTz.Live(own9, y, q, max, r, g, new, old), +most: Gc.Le(max, U32.to_nat(Gc.Pages.most())), f: Ah.Flats(m, max)) ->
  Hp.Ex(List<&2, A.Blk>, ds => MeTz.Flats(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, ds)):
  (+ds, isf) = f
  (ds, MeTz.flats.in(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, ds, (%Me9.fix.max(y, q, max, st, ps) : Gc.Le(_, U32.to_nat(Gc.Pages.most())); most), OwTz.max.eq(own9, y, q, max, r, g, new, old, live), isf))

def flats(+own9: Ow.Own, x: Ss.Fix, h: Ss.Here, +live: SsQTz.Here.live(own9, x, h)) -> Hp.Ex(List<&2, A.Blk>, ds => MeTz.Flats(own9, x, h, ds)):
  match x h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Ss.Here{+m, +r, +g, +new, +old}:
      flats.of(own9, y, q, max, st, ps, m, r, g, new, old, ShQTz.live.out(own9, y, q, max, st, ps, m, r, g, new, old, live), SyQTz.live.most(own9, y, q, max, r, g, new, old, ShQTz.live.out(own9, y, q, max, st, ps, m, r, g, new, old, live)), Ow.flats.arr(own9, m, max, ShQTz.live.flats(own9, y, q, max, st, ps, m, r, g, new, old, live)))

def Made(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +v: Nt.Wd, +w: Nt.Wd, +z1: Gc.Tree, +z2: Gc.Tree, +r: Nt.Res) -> Data:
  SsQTz.Gives(own9, x, 2n, h, Me9.Node.tree(v, w, z1, z2), r)

def cell.gives(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +k: Ss.Here, +v: Nt.Wd, +w: Nt.Wd, +z1: Gc.Tree, +z2: Gc.Tree, +r: Nt.Res, +a: Nt.Wd, +u: Nt.State, after: SsQ.Here.after(own9, 0n, h, k), +c: {Nt.State.cell(SsQ.Here.state(own9, k), Aj.Node(), [v, w]) == Nt.Made{a, u} : Nt.Made}, er: {r == Nt.Res.ret{a, u} : Nt.Res},
  m: ShQTz.Made.here(own9, x, k, Aj.Node(), [v, w], Me9.Node.trees(z1, z2))) -> Made(own9, x, h, v, w, z1, z2, r):
  (+b, (+i, (d, (live, (more, holds))))) = m
  +e = {Equal.trans(Nt.Made, Nt.Made{a, u}, Nt.State.cell(SsQ.Here.state(own9, k), Aj.Node(), [v, w]), Nt.Made{b, SsQ.Here.state(own9, i)}, Equal.sym(Nt.Made, Nt.State.cell(SsQ.Here.state(own9, k), Aj.Node(), [v, w]), Nt.Made{a, u}, c), d) : {Nt.Made{a, u} == Nt.Made{b, SsQ.Here.state(own9, i)} : Nt.Made}}
  (b, (i, (Equal.trans(Nt.Res, r, Nt.Res.ret{a, u}, Nt.Res.ret{b, SsQ.Here.state(own9, i)}, er, Equal.cong(Nt.Made, Nt.Res, q => Nt.Res.ret{Me9.made.wd(q), Me9.made.state(q)}, Nt.Made{a, u}, Nt.Made{b, SsQ.Here.state(own9, i)}, e)),
    (live, (MeTz.after.more(own9, 2n, h, k, i, after, more), holds)))))

def noded(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +t: Nt.State, +ds: List<&2, A.Blk>, +v: Nt.Wd, +w: Nt.Wd, +z1: Gc.Tree, +z2: Gc.Tree, +r: Nt.Res, +room: Ss.Here.room(h, 2n), +holds: SsQ.Here.all(own9, h, Me9.Node.trees(z1, z2), [v, w]), a: SfQTz.After(own9, x, h, t, ds), n: Aj.Noded(t, v, w, r)) -> Made(own9, x, h, v, w, z1, z2, r):
  (+k, (et, (+live, (+after, _)))) = a
  (+b, (+u, (c, er))) = n
  cell.gives(own9, x, h, k, v, w, z1, z2, r, b, u, after, (%et : {Nt.State.cell(_, Aj.Node(), [v, w]) == Nt.Made{b, u} : Nt.Made}; c), er,
    ShQTz.cell(own9, x, fine, k, live, Aj.Node(), [v, w], Me9.Node.trees(z1, z2), ShQ.keep.all(own9, 0n, h, k, after, Me9.Node.trees(z1, z2), [v, w], holds), Unit{}, ({==}, ({==}, {==})), ShQ.room.after(own9, 0n, h, k, after, 2n, room)))

def arr.gives(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +t: Nt.State, +xs: List<&2, A.Blk>, +z: Gc.Tree, +r: Nt.Res, +a: Nat, +j: Nat, er: {r == Nt.Res.ret{Nt.Wd.arr{a, 0n, j, True{}}, t} : Nt.Res}, +arr: A.Arr(xs, a, 0n, j, z), f: SfQTz.After(own9, x, h, t, xs)) -> SsQTz.Gives(own9, x, 2n, h, z, r):
  (+k, (et, (live, (after, dir)))) = f
  (Nt.Wd.arr{a, 0n, j, True{}}, (k, ((%et : {r == Nt.Res.ret{Nt.Wd.arr{a, 0n, j, True{}}, _} : Nt.Res}; er), (live, (MeTz.after.two(own9, h, k, after), MeTz.arr.holds(own9, k, z, xs, a, 0n, j, True{}, dir, arr))))))

def joins(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +ds: List<&2, A.Blk>, +v: Nt.Wd, +w: Nt.Wd, +z1: Gc.Tree, +z2: Gc.Tree, +r: Nt.Res, +isf: A.Flat.is(Nt.Mem.get(Sf.Here.mem(h), Nt.Flat.at()), ds, Ss.Fix.max(x)), +most: Gc.Le(Ss.Fix.max(x), U32.to_nat(Gc.Pages.most())), +room: Ss.Here.room(h, 2n), +holds: SsQ.Here.all(own9, h, Me9.Node.trees(z1, z2), [v, w]),
  n: An.Nodes(ds, Ss.Fix.max(x), SsQ.Here.state(own9, h), r, v, w, Me9.Node.tree(v, w, z1, z2))) -> Made(own9, x, h, v, w, z1, z2, r):
  match n:
    case Tuple{_, Inl{Tuple{+t, Tuple{mv, Tuple{to, noded0}}}}}:
      noded(own9, x, fine, h, t, ds, v, w, z1, z2, r, room, holds, SfQTz.goes(own9, x, fine, h, live, t, ds, ds, isf, most, mv, to, Ad.after.refl(ds)), noded0)
    case Tuple{+j, Inr{Tuple{+a, Tuple{+t, Tuple{+xs, Tuple{er, Tuple{mv, Tuple{to, Tuple{more, arr}}}}}}}}}:
      arr.gives(own9, x, h, t, xs, Me9.Node.tree(v, w, z1, z2), r, a, j, er, arr, SfQTz.goes(own9, x, fine, h, live, t, ds, xs, isf, most, mv, to, more))

def leaf.gives(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most()), +d: Bool, +z: Gc.Tree, +r: Nt.Res, l: An.Leafs(SsQ.Here.state(own9, h), r, Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)})) -> SsQTz.Gives(own9, x, Sl.Row.most(), h, z, r):
  (+t, (+v, (reads, (q, (sh, row))))) = l
  %Equal.sym(Gc.Tree, z, A.Row.tree(t, v), Equal.cong(Gc.Tree, Gc.Tree, y => Me9.Tree.one(y), Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}, A.Leaf.tree(A.Row.tree(t, v)), q)) : SsQTz.Gives(own9, x, Sl.Row.most(), h, _, r)
  SwQTz.reads(own9, x, fine, h, live, room, t, v, sh, row, r, reads)

def leaf.at(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most()), +ds: List<&2, A.Blk>, +f: MeTz.Flats(own9, x, h, ds), +d: Bool, +z: Gc.Tree, +a: Nat, +s: Nat, +k: Nat, +u: Bool, +e: {k == 0n : Nat}, +r: A.Arr(ds, a, s, k, Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}), -G: @-r: Nt.Res -> Data, f1: @+r: Nt.Res -> An.Leafs(SsQ.Here.state(own9, h), r, Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}) -> G(r)) ->
  G(SsQ.Helper.run(own9, x, Me9.Leaf.steps(x), Sl.Rt.leaf(), [Nt.Wd.arr{a, s, k, u}], h)):
  %Equal.sym(Nat, k, 0n, e) : G(SsQ.Helper.run(own9, x, Me9.Leaf.steps(x), Sl.Rt.leaf(), [Nt.Wd.arr{a, s, _, u}], h))
  f1(An.Leaf.run(Me9.Leaf.steps(x), Nt.Wd.arr{a, s, 0n, u}, SsQ.Here.state(own9, h), Ss.Fix.fs(x)),
    An.leaf.run(Nat.add(10n, Ss.Far(x)), a, s, u, Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}, ds, Ss.Fix.max(x), SsQ.Here.state(own9, h), Ss.Fix.fs(x), Sd.leaf.found(x), MeTz.flats.most(own9, x, h, ds, f),
      (%Equal.sym(Nt.Wd, Nt.State.flat(SsQ.Here.state(own9, h)), Nt.Mem.get(Sf.Here.mem(h), Nt.Flat.at()), MeTz.flat.eq(own9, h)) : A.Flat.is(_, ds, Ss.Fix.max(x)); MeTz.flats.is(own9, x, h, ds, f)), SwQTz.roomy(own9, x, fine, h, live, room), Me9.leaf.steps(x), (%e : A.Arr(ds, a, s, _, Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}); r)))

def leaf.in(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most()), +ds: List<&2, A.Blk>, +f: MeTz.Flats(own9, x, h, ds), +d: Bool, +z: Gc.Tree, +w: Nt.Wd, i: Ah.Flat(Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}, Sf.Here.mem(h), w), -G: @-r: Nt.Res -> Data, f1: @+r: Nt.Res -> An.Leafs(SsQ.Here.state(own9, h), r, Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}) -> G(r)) -> G(SsQ.Helper.run(own9, x, Me9.Leaf.steps(x), Sl.Rt.leaf(), [w], h)):
  (+es, (+a, (+s, (+k, (+u, (e, (di, r))))))) = i
  +q = {(%Ah.dir.of.same(Sf.Here.mem(h), es, ds, di, Ah.dir.in(Sf.Here.mem(h), ds, Ss.Fix.max(x), MeTz.flats.most(own9, x, h, ds, f), MeTz.flats.is(own9, x, h, ds, f))) : A.Arr(_, a, s, k, Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}); r) : A.Arr(ds, a, s, k, Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)})}
  %Equal.sym(Nt.Wd, w, Nt.Wd.arr{a, s, k, u}, e) : G(SsQ.Helper.run(own9, x, Me9.Leaf.steps(x), Sl.Rt.leaf(), [_], h))
  leaf.at(own9, x, fine, h, live, room, ds, f, d, z, a, s, k, u, Me9.leaf.zero(k, ds, a, s, d, z, q), q, G, f1)

def leaf.with(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most()), +d: Bool, +z: Gc.Tree, +w: Nt.Wd, i: Ah.Flat(Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}, Sf.Here.mem(h), w), f: Hp.Ex(List<&2, A.Blk>, ds => MeTz.Flats(own9, x, h, ds)), -G: @-r: Nt.Res -> Data, f1: @+r: Nt.Res -> An.Leafs(SsQ.Here.state(own9, h), r, Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}) -> G(r)) -> G(SsQ.Helper.run(own9, x, Me9.Leaf.steps(x), Sl.Rt.leaf(), [w], h)):
  (+ds, g) = f
  leaf.in(own9, x, fine, h, live, room, ds, g, d, z, w, i, G, f1)

def Taken(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(Me9.Leaf.steps(x), n, r), SsQTz.Gives(own9, x, Sl.Row.most(), h, z, r))

def taken.later(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +r: Nt.Res, +w: Nt.Wd, +k: Ss.Here, live: SsQTz.Here.live(own9, x, k), after: SsQ.Here.after(own9, Sl.Row.most(), h, k), holds: SsQ.Here.holds(own9, k, z, w), l: Gt.Later(n, Me9.Leaf.steps(x), r, Nt.Res.ret{w, SsQ.Here.state(own9, k)})) -> Taken(own9, x, h, z, n, r):
  match l:
    case Inl{e}:
      Inr{(w, (k, (e, (live, (after, holds)))))}
    case Inr{m}:
      Inl{m}

def taken(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +ws: List<&2, Nt.Wd>, g: SsQTz.Gives(own9, x, Sl.Row.most(), h, z, SsQ.Helper.run(own9, x, Me9.Leaf.steps(x), Sl.Rt.leaf(), ws, h))) -> Taken(own9, x, h, z, n, SsQ.Helper.run(own9, x, n, Sl.Rt.leaf(), ws, h)):
  (+w, (+k, (e, (live, (after, holds))))) = g
  taken.later(own9, x, h, z, n, SsQ.Helper.run(own9, x, n, Sl.Rt.leaf(), ws, h), w, k, live, after, holds, Gt.later(n, Me9.Leaf.steps(x), Nt.Fn.rt{Sl.Rt.leaf()}, ws, SsQ.Here.state(own9, h), Ss.Fix.fs(x), w, SsQ.Here.state(own9, k), e))

def leaf(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most()), +d: Bool, +z: Gc.Tree, +w: Nt.Wd, i: Ah.Flat(Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}, Sf.Here.mem(h), w), +n: Nat) -> Taken(own9, x, h, z, n, SsQ.Helper.run(own9, x, n, Sl.Rt.leaf(), [w], h)):
  taken(own9, x, h, z, n, [w], leaf.with(own9, x, fine, h, live, room, d, z, w, i, flats(own9, x, h, live), r => SsQTz.Gives(own9, x, Sl.Row.most(), h, z, r), +r => +l => leaf.gives(own9, x, fine, h, live, room, d, z, r, l)))

def Clear(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +r: Nt.Res) -> Data:
  Gc.And(SsQTz.Gives(own9, x, Sl.Row.most(), h, z, r), Me9.Stays(h, r))

def clear.later(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +r: Nt.Res, +w: Nt.Wd, +k: Ss.Here, live: SsQTz.Here.live(own9, x, k), after: SsQ.Here.after(own9, Sl.Row.most(), h, k), holds: SsQ.Here.holds(own9, k, z, w), stays: Me9.Stays(h, Nt.Res.ret{w, SsQ.Here.state(own9, k)}), l: Gt.Later(n, Me9.Leaf.steps(x), r, Nt.Res.ret{w, SsQ.Here.state(own9, k)})) -> Gc.Alt(Ss.Ends.more(Me9.Leaf.steps(x), n, r), Clear(own9, x, h, z, r)):
  match l:
    case Inl{+e}:
      Inr{((w, (k, (e, (live, (after, holds))))), (%Equal.sym(Nt.Res, r, Nt.Res.ret{w, SsQ.Here.state(own9, k)}, e) : Me9.Stays(h, _); stays))}
    case Inr{m}:
      Inl{m}

def clear.of(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +ws: List<&2, Nt.Wd>, c: Clear(own9, x, h, z, SsQ.Helper.run(own9, x, Me9.Leaf.steps(x), Sl.Rt.leaf(), ws, h))) -> Gc.Alt(Ss.Ends.more(Me9.Leaf.steps(x), n, SsQ.Helper.run(own9, x, n, Sl.Rt.leaf(), ws, h)), Clear(own9, x, h, z, SsQ.Helper.run(own9, x, n, Sl.Rt.leaf(), ws, h))):
  (g, stays) = c
  (+w, (+k, (+e, (live, (after, holds))))) = g
  clear.later(own9, x, h, z, n, SsQ.Helper.run(own9, x, n, Sl.Rt.leaf(), ws, h), w, k, live, after, holds, (%e : Me9.Stays(h, _); stays), Gt.later(n, Me9.Leaf.steps(x), Nt.Fn.rt{Sl.Rt.leaf()}, ws, SsQ.Here.state(own9, h), Ss.Fix.fs(x), w, SsQ.Here.state(own9, k), e))

def leaf.clear(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most()), +d: Bool, +z: Gc.Tree, +w: Nt.Wd, i: Ah.Flat(Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}, Sf.Here.mem(h), w), +n: Nat) -> Gc.Alt(Ss.Ends.more(Me9.Leaf.steps(x), n, SsQ.Helper.run(own9, x, n, Sl.Rt.leaf(), [w], h)), Clear(own9, x, h, z, SsQ.Helper.run(own9, x, n, Sl.Rt.leaf(), [w], h))):
  clear.of(own9, x, h, z, n, [w], leaf.with(own9, x, fine, h, live, room, d, z, w, i, flats(own9, x, h, live), r => Clear(own9, x, h, z, r), +r => +l => (leaf.gives(own9, x, fine, h, live, room, d, z, r, l), MeTz.stays.leaf(own9, h, r, Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}, l))))
