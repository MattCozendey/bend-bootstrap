# sim_node.bend, for a heap that is Alive (Compiler/Runtime/proofs/gc_alive.bend). Made by handover/inside/alive.py

import Base
import ../sim_node.bend as Me9
import ./sim_spec.bend as SsQ
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../sim_spec.bend as Ss
import ../../../Native/impl.bend as Nt
import ../../../Runtime/proofs/gc_steps.bend as Gt
import ../../../Runtime/impl.bend as Rt
import ../../../Runtime/proofs/arr_join.bend as Aj
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Runtime/proofs/arr_hold.bend as Ah
import ../../../Native/proofs/view.bend as Nv
import ../../../Runtime/proofs/gc_alive.bend as Al
import ./sim_heap.bend as ShQ
import ../sim_heap.bend as Sh
import ../../../Runtime/proofs/arr_spec.bend as A
import ../../../Flow/impl.bend as Fl
import ../../../Flow/spec.bend as Fs
import ./sim_array.bend as SyQ
import ./sim_flat.bend as SfQ
import ../../../Runtime/proofs/arr_dir.bend as Ad
import ../sim_flat.bend as Sf
import ../../../Runtime/proofs/arr_node.bend as An
import ./sim_row.bend as SwQ
import ../../impl.bend as Sl
import ../sim_funs.bend as Sd

def Ends(+x: Ss.Fix, +a: Nat, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(Me9.Enough(x), n, r), SsQ.Gives(x, a, h, z, r))

def ends.of(+x: Ss.Fix, +a: Nat, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +r: Nt.Res, +w: Nt.Wd, +k: Ss.Here, live: SsQ.Here.live(x, k), after: Ss.Here.after(a, h, k), holds: Ss.Here.holds(k, z, w), l: Gt.Later(n, Me9.Enough(x), r, Nt.Res.ret{w, Ss.Here.state(k)})) -> Ends(x, a, h, z, n, r):
  match l:
    case Inl{e}:
      Inr{(w, (k, (e, (live, (after, holds)))))}
    case Inr{m}:
      Inl{m}

def ends(+x: Ss.Fix, +a: Nat, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +u: Nat, +ws: List<&2, Nt.Wd>, g: SsQ.Gives(x, a, h, z, Ss.Helper.run(x, Me9.Enough(x), u, ws, h))) -> Ends(x, a, h, z, n, Ss.Helper.run(x, n, u, ws, h)):
  (+w, (+k, (e, (live, (after, holds))))) = g
  ends.of(x, a, h, z, n, Ss.Helper.run(x, n, u, ws, h), w, k, live, after, holds, Gt.later(n, Me9.Enough(x), Nt.Fn.rt{u}, ws, Ss.Here.state(h), Ss.Fix.fs(x), w, Ss.Here.state(k), e))

def space.each(+y: Rt.Layout, +fine: Al.Fine(y), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Al.Alive(y, q, max, r, g, new, old),
  +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +zs: Gc.Tree, +shape: Hp.Cell.shape(t, ws), +room: Gc.Le(Nat.add(Nv.Wds.length(ws), Gc.Regs.hp(r)), Hp.Regs.most(y, r)), h: Ah.Holds.each(zs, m, new, old, ws)) -> Aj.Space(Hp.State.of(m, r, g), t, ws):
  match h:
    case Inl{p}:
      Me9.space.regs(m, r, g, t, ws, Al.cell.test(y, fine, q, max, m, r, g, new, old, live, t, ws, zs, p, shape, room))
    case Inr{Tuple{+ds, Tuple{_, Tuple{+ys, Tuple{_, p}}}}}:
      Me9.space.regs(m, r, g, t, ws, Al.cell.test(y, fine, q, max, m, r, g, new, old, live, t, ws, ys, p, shape, room))

def space(x: Ss.Fix, fine: SsQ.Fix.fine(x), h: Ss.Here, live: SsQ.Here.live(x, h), +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +zs: Gc.Tree, +holds: Ss.Here.all(h, zs, ws), +shape: Hp.Cell.shape(t, ws), +room: Ss.Here.room(h, Nv.Wds.length(ws))) -> Aj.Space(Ss.Here.state(h), t, ws):
  match x fine h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old}:
      space.each(y, layout, q, max, m, r, g, new, old, ShQ.live.out(y, q, max, st, ps, m, r, g, new, old, live), t, ws, zs, shape, Sh.cell.most(y, r, Nv.Wds.length(ws), room), Ah.all.each(zs, m, new, old, ws, holds))

def flats.of(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, live: Al.Alive(y, q, max, r, g, new, old), +most: Gc.Le(max, U32.to_nat(Gc.Pages.most())), f: Ah.Flats(m, max)) ->
  Hp.Ex(List<&2, A.Blk>, ds => Me9.Flats(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, ds)):
  (_, (_, (_, e))) = live
  (+ds, isf) = f
  (ds, Me9.flats.in(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, ds, (%Me9.fix.max(y, q, max, st, ps) : Gc.Le(_, U32.to_nat(Gc.Pages.most())); most), e, isf))

def flats(x: Ss.Fix, h: Ss.Here, +live: SsQ.Here.live(x, h)) -> Hp.Ex(List<&2, A.Blk>, ds => Me9.Flats(x, h, ds)):
  match x h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Ss.Here{+m, +r, +g, +new, +old}:
      flats.of(y, q, max, st, ps, m, r, g, new, old, ShQ.live.out(y, q, max, st, ps, m, r, g, new, old, live), SyQ.live.most(y, q, max, r, g, new, old, ShQ.live.out(y, q, max, st, ps, m, r, g, new, old, live)), ShQ.live.flats(y, q, max, st, ps, m, r, g, new, old, live))

def Made(+x: Ss.Fix, +h: Ss.Here, +v: Nt.Wd, +w: Nt.Wd, +z1: Gc.Tree, +z2: Gc.Tree, +r: Nt.Res) -> Data:
  SsQ.Gives(x, 2n, h, Me9.Node.tree(v, w, z1, z2), r)

def cell.gives(+x: Ss.Fix, +h: Ss.Here, +k: Ss.Here, +v: Nt.Wd, +w: Nt.Wd, +z1: Gc.Tree, +z2: Gc.Tree, +r: Nt.Res, +a: Nt.Wd, +u: Nt.State, after: Ss.Here.after(0n, h, k), +c: {Nt.State.cell(Ss.Here.state(k), Aj.Node(), [v, w]) == Nt.Made{a, u} : Nt.Made}, er: {r == Nt.Res.ret{a, u} : Nt.Res},
  m: ShQ.Made.here(x, k, Aj.Node(), [v, w], Me9.Node.trees(z1, z2))) -> Made(x, h, v, w, z1, z2, r):
  (+b, (+i, (d, (live, (more, holds))))) = m
  +e = {Equal.trans(Nt.Made, Nt.Made{a, u}, Nt.State.cell(Ss.Here.state(k), Aj.Node(), [v, w]), Nt.Made{b, Ss.Here.state(i)}, Equal.sym(Nt.Made, Nt.State.cell(Ss.Here.state(k), Aj.Node(), [v, w]), Nt.Made{a, u}, c), d) : {Nt.Made{a, u} == Nt.Made{b, Ss.Here.state(i)} : Nt.Made}}
  (b, (i, (Equal.trans(Nt.Res, r, Nt.Res.ret{a, u}, Nt.Res.ret{b, Ss.Here.state(i)}, er, Equal.cong(Nt.Made, Nt.Res, q => Nt.Res.ret{Me9.made.wd(q), Me9.made.state(q)}, Nt.Made{a, u}, Nt.Made{b, Ss.Here.state(i)}, e)),
    (live, (Me9.after.more(2n, h, k, i, after, more), holds)))))

def noded(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +t: Nt.State, +ds: List<&2, A.Blk>, +v: Nt.Wd, +w: Nt.Wd, +z1: Gc.Tree, +z2: Gc.Tree, +r: Nt.Res, +room: Ss.Here.room(h, 2n), +holds: Ss.Here.all(h, Me9.Node.trees(z1, z2), [v, w]), a: SfQ.After(x, h, t, ds), n: Aj.Noded(t, v, w, r)) -> Made(x, h, v, w, z1, z2, r):
  (+k, (et, (+live, (+after, _)))) = a
  (+b, (+u, (c, er))) = n
  cell.gives(x, h, k, v, w, z1, z2, r, b, u, after, (%et : {Nt.State.cell(_, Aj.Node(), [v, w]) == Nt.Made{b, u} : Nt.Made}; c), er,
    ShQ.cell(x, fine, k, live, Aj.Node(), [v, w], Me9.Node.trees(z1, z2), Sh.keep.all(0n, h, k, after, Me9.Node.trees(z1, z2), [v, w], holds), ({==}, ({==}, {==})), Sh.room.after(0n, h, k, after, 2n, room)))

def arr.gives(+x: Ss.Fix, +h: Ss.Here, +t: Nt.State, +xs: List<&2, A.Blk>, +z: Gc.Tree, +r: Nt.Res, +a: Nat, +j: Nat, er: {r == Nt.Res.ret{Nt.Wd.arr{a, 0n, j, True{}}, t} : Nt.Res}, +arr: A.Arr(xs, a, 0n, j, z), f: SfQ.After(x, h, t, xs)) -> SsQ.Gives(x, 2n, h, z, r):
  (+k, (et, (live, (after, dir)))) = f
  (Nt.Wd.arr{a, 0n, j, True{}}, (k, ((%et : {r == Nt.Res.ret{Nt.Wd.arr{a, 0n, j, True{}}, _} : Nt.Res}; er), (live, (Me9.after.two(h, k, after), Me9.arr.holds(k, z, xs, a, 0n, j, True{}, dir, arr))))))

def joins(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +ds: List<&2, A.Blk>, +v: Nt.Wd, +w: Nt.Wd, +z1: Gc.Tree, +z2: Gc.Tree, +r: Nt.Res, +isf: A.Flat.is(Nt.Mem.get(Sf.Here.mem(h), Nt.Flat.at()), ds, Ss.Fix.max(x)), +most: Gc.Le(Ss.Fix.max(x), U32.to_nat(Gc.Pages.most())), +room: Ss.Here.room(h, 2n), +holds: Ss.Here.all(h, Me9.Node.trees(z1, z2), [v, w]),
  n: An.Nodes(ds, Ss.Fix.max(x), Ss.Here.state(h), r, v, w, Me9.Node.tree(v, w, z1, z2))) -> Made(x, h, v, w, z1, z2, r):
  match n:
    case Tuple{_, Inl{Tuple{+t, Tuple{mv, Tuple{to, noded0}}}}}:
      noded(x, fine, h, t, ds, v, w, z1, z2, r, room, holds, SfQ.goes(x, fine, h, live, t, ds, ds, isf, most, mv, to, Ad.after.refl(ds)), noded0)
    case Tuple{+j, Inr{Tuple{+a, Tuple{+t, Tuple{+xs, Tuple{er, Tuple{mv, Tuple{to, Tuple{more, arr}}}}}}}}}:
      arr.gives(x, h, t, xs, Me9.Node.tree(v, w, z1, z2), r, a, j, er, arr, SfQ.goes(x, fine, h, live, t, ds, xs, isf, most, mv, to, more))

def leaf.gives(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Sl.Row.most()), +d: Bool, +z: Gc.Tree, +r: Nt.Res, l: An.Leafs(Ss.Here.state(h), r, Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)})) -> SsQ.Gives(x, Sl.Row.most(), h, z, r):
  (+t, (+v, (reads, (q, (sh, row))))) = l
  %Equal.sym(Gc.Tree, z, A.Row.tree(t, v), Equal.cong(Gc.Tree, Gc.Tree, y => Me9.Tree.one(y), Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}, A.Leaf.tree(A.Row.tree(t, v)), q)) : SsQ.Gives(x, Sl.Row.most(), h, _, r)
  SwQ.reads(x, fine, h, live, room, t, v, sh, row, r, reads)

def leaf.at(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Sl.Row.most()), +ds: List<&2, A.Blk>, +f: Me9.Flats(x, h, ds), +d: Bool, +z: Gc.Tree, +a: Nat, +s: Nat, +k: Nat, +u: Bool, +e: {k == 0n : Nat}, +r: A.Arr(ds, a, s, k, Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}), -G: @-r: Nt.Res -> Data, f1: @+r: Nt.Res -> An.Leafs(Ss.Here.state(h), r, Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}) -> G(r)) ->
  G(Ss.Helper.run(x, Me9.Leaf.steps(x), Sl.Rt.leaf(), [Nt.Wd.arr{a, s, k, u}], h)):
  %Equal.sym(Nat, k, 0n, e) : G(Ss.Helper.run(x, Me9.Leaf.steps(x), Sl.Rt.leaf(), [Nt.Wd.arr{a, s, _, u}], h))
  f1(An.Leaf.run(Me9.Leaf.steps(x), Nt.Wd.arr{a, s, 0n, u}, Ss.Here.state(h), Ss.Fix.fs(x)),
    An.leaf.run(Nat.add(10n, Ss.Far(x)), a, s, u, Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}, ds, Ss.Fix.max(x), Ss.Here.state(h), Ss.Fix.fs(x), Sd.leaf.found(x), Me9.flats.most(x, h, ds, f),
      (%Equal.sym(Nt.Wd, Nt.State.flat(Ss.Here.state(h)), Nt.Mem.get(Sf.Here.mem(h), Nt.Flat.at()), Me9.flat.eq(h)) : A.Flat.is(_, ds, Ss.Fix.max(x)); Me9.flats.is(x, h, ds, f)), SwQ.roomy(x, fine, h, live, room), Me9.leaf.steps(x), (%e : A.Arr(ds, a, s, _, Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}); r)))

def leaf.in(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Sl.Row.most()), +ds: List<&2, A.Blk>, +f: Me9.Flats(x, h, ds), +d: Bool, +z: Gc.Tree, +w: Nt.Wd, i: Ah.Flat(Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}, Sf.Here.mem(h), w), -G: @-r: Nt.Res -> Data, f1: @+r: Nt.Res -> An.Leafs(Ss.Here.state(h), r, Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}) -> G(r)) -> G(Ss.Helper.run(x, Me9.Leaf.steps(x), Sl.Rt.leaf(), [w], h)):
  (+es, (+a, (+s, (+k, (+u, (e, (di, r))))))) = i
  +q = {(%Ah.dir.of.same(Sf.Here.mem(h), es, ds, di, Ah.dir.in(Sf.Here.mem(h), ds, Ss.Fix.max(x), Me9.flats.most(x, h, ds, f), Me9.flats.is(x, h, ds, f))) : A.Arr(_, a, s, k, Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}); r) : A.Arr(ds, a, s, k, Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)})}
  %Equal.sym(Nt.Wd, w, Nt.Wd.arr{a, s, k, u}, e) : G(Ss.Helper.run(x, Me9.Leaf.steps(x), Sl.Rt.leaf(), [_], h))
  leaf.at(x, fine, h, live, room, ds, f, d, z, a, s, k, u, Me9.leaf.zero(k, ds, a, s, d, z, q), q, G, f1)

def leaf.with(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Sl.Row.most()), +d: Bool, +z: Gc.Tree, +w: Nt.Wd, i: Ah.Flat(Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}, Sf.Here.mem(h), w), f: Hp.Ex(List<&2, A.Blk>, ds => Me9.Flats(x, h, ds)), -G: @-r: Nt.Res -> Data, f1: @+r: Nt.Res -> An.Leafs(Ss.Here.state(h), r, Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}) -> G(r)) -> G(Ss.Helper.run(x, Me9.Leaf.steps(x), Sl.Rt.leaf(), [w], h)):
  (+ds, g) = f
  leaf.in(x, fine, h, live, room, ds, g, d, z, w, i, G, f1)

def Taken(+x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(Me9.Leaf.steps(x), n, r), SsQ.Gives(x, Sl.Row.most(), h, z, r))

def taken.later(+x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +r: Nt.Res, +w: Nt.Wd, +k: Ss.Here, live: SsQ.Here.live(x, k), after: Ss.Here.after(Sl.Row.most(), h, k), holds: Ss.Here.holds(k, z, w), l: Gt.Later(n, Me9.Leaf.steps(x), r, Nt.Res.ret{w, Ss.Here.state(k)})) -> Taken(x, h, z, n, r):
  match l:
    case Inl{e}:
      Inr{(w, (k, (e, (live, (after, holds)))))}
    case Inr{m}:
      Inl{m}

def taken(+x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +ws: List<&2, Nt.Wd>, g: SsQ.Gives(x, Sl.Row.most(), h, z, Ss.Helper.run(x, Me9.Leaf.steps(x), Sl.Rt.leaf(), ws, h))) -> Taken(x, h, z, n, Ss.Helper.run(x, n, Sl.Rt.leaf(), ws, h)):
  (+w, (+k, (e, (live, (after, holds))))) = g
  taken.later(x, h, z, n, Ss.Helper.run(x, n, Sl.Rt.leaf(), ws, h), w, k, live, after, holds, Gt.later(n, Me9.Leaf.steps(x), Nt.Fn.rt{Sl.Rt.leaf()}, ws, Ss.Here.state(h), Ss.Fix.fs(x), w, Ss.Here.state(k), e))

def leaf(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Sl.Row.most()), +d: Bool, +z: Gc.Tree, +w: Nt.Wd, i: Ah.Flat(Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}, Sf.Here.mem(h), w), +n: Nat) -> Taken(x, h, z, n, Ss.Helper.run(x, n, Sl.Rt.leaf(), [w], h)):
  taken(x, h, z, n, [w], leaf.with(x, fine, h, live, room, d, z, w, i, flats(x, h, live), r => SsQ.Gives(x, Sl.Row.most(), h, z, r), +r => +l => leaf.gives(x, fine, h, live, room, d, z, r, l)))

def Clear(+x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +r: Nt.Res) -> Data:
  Gc.And(SsQ.Gives(x, Sl.Row.most(), h, z, r), Me9.Stays(h, r))

def clear.later(+x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +r: Nt.Res, +w: Nt.Wd, +k: Ss.Here, live: SsQ.Here.live(x, k), after: Ss.Here.after(Sl.Row.most(), h, k), holds: Ss.Here.holds(k, z, w), stays: Me9.Stays(h, Nt.Res.ret{w, Ss.Here.state(k)}), l: Gt.Later(n, Me9.Leaf.steps(x), r, Nt.Res.ret{w, Ss.Here.state(k)})) -> Gc.Alt(Ss.Ends.more(Me9.Leaf.steps(x), n, r), Clear(x, h, z, r)):
  match l:
    case Inl{+e}:
      Inr{((w, (k, (e, (live, (after, holds))))), (%Equal.sym(Nt.Res, r, Nt.Res.ret{w, Ss.Here.state(k)}, e) : Me9.Stays(h, _); stays))}
    case Inr{m}:
      Inl{m}

def clear.of(+x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +ws: List<&2, Nt.Wd>, c: Clear(x, h, z, Ss.Helper.run(x, Me9.Leaf.steps(x), Sl.Rt.leaf(), ws, h))) -> Gc.Alt(Ss.Ends.more(Me9.Leaf.steps(x), n, Ss.Helper.run(x, n, Sl.Rt.leaf(), ws, h)), Clear(x, h, z, Ss.Helper.run(x, n, Sl.Rt.leaf(), ws, h))):
  (g, stays) = c
  (+w, (+k, (+e, (live, (after, holds))))) = g
  clear.later(x, h, z, n, Ss.Helper.run(x, n, Sl.Rt.leaf(), ws, h), w, k, live, after, holds, (%e : Me9.Stays(h, _); stays), Gt.later(n, Me9.Leaf.steps(x), Nt.Fn.rt{Sl.Rt.leaf()}, ws, Ss.Here.state(h), Ss.Fix.fs(x), w, Ss.Here.state(k), e))

def leaf.clear(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Sl.Row.most()), +d: Bool, +z: Gc.Tree, +w: Nt.Wd, i: Ah.Flat(Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}, Sf.Here.mem(h), w), +n: Nat) -> Gc.Alt(Ss.Ends.more(Me9.Leaf.steps(x), n, Ss.Helper.run(x, n, Sl.Rt.leaf(), [w], h)), Clear(x, h, z, Ss.Helper.run(x, n, Sl.Rt.leaf(), [w], h))):
  clear.of(x, h, z, n, [w], leaf.with(x, fine, h, live, room, d, z, w, i, flats(x, h, live), r => Clear(x, h, z, r), +r => +l => (leaf.gives(x, fine, h, live, room, d, z, r, l), Me9.stays.leaf(h, r, Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}, l))))
