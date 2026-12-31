# sim_node.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./sim_spec.bend as SsQ
import ../sim_node.bend as Me9
import ../sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Runtime/proofs/arr_hold.bend as Ah
import ../../../Runtime/proofs/own_heap.bend as Ow
import ../../../Native/impl.bend as Nt
import ../../../Runtime/proofs/gc_steps.bend as Gt
import ../../../Runtime/proofs/arr_node.bend as An
import ../../../Runtime/proofs/arr_spec.bend as A
import ../../../Native/proofs/view.bend as Nv
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Runtime/impl.bend as Rt
import ../../../Runtime/proofs/arr_join.bend as Aj
import ./sim_heap.bend as ShQ
import ../sim_heap.bend as Sh
import ../../../Flow/spec.bend as Fs
import ../../../Flow/impl.bend as Fl
import ./sim_array.bend as SyQ
import ../sim_flat.bend as Sf
import ./sim_flat.bend as SfQ
import ../../../Runtime/proofs/arr_dir.bend as Ad
import ./sim_row.bend as SwQ
import ../../impl.bend as Sl
import ../sim_funs.bend as Sd

def after.more(+own9: Ow.Own, +a: Nat, h: Ss.Here, k: Ss.Here, i: Ss.Here, one: SsQ.Here.after(own9, 0n, h, k), two: SsQ.Here.after(own9, a, k, i)) -> SsQ.Here.after(own9, a, h, i):
  match h k i one two:
    case Ss.Here{+m1, +r1, +g1, +n1, +o1} Ss.Here{+m2, +r2, +g2, +n2, +o2} Ss.Here{+m3, +r3, +g3, +n3, +o3} Tuple{ka, Tuple{aa, Tuple{+b, Tuple{+ea, la}}}} Tuple{kb, Tuple{ab, Tuple{+c, Tuple{eb, lb}}}}:
      (Ow.keeps.trans(own9, m1, n1, o1, m2, n2, o2, m3, n3, o3, ka, kb), (Ah.asked.trans(g1, g2, g3, aa, ab), (c, (Me9.regs.trans(r1, r2, r3, b, c, ea, eb),
        K.le.trans(c, Nat.add(a, Gc.Regs.hp(r2)), Nat.add(a, Gc.Regs.hp(r1)), lb, (%Equal.sym(Nat, Gc.Regs.hp(r2), b, Me9.hp.at(r1, r2, b, ea)) : Gc.Le(Nat.add(a, _), Nat.add(a, Gc.Regs.hp(r1))); K.le.mono(a, b, Gc.Regs.hp(r1), la)))))))

def Ends(+own9: Ow.Own, +x: Ss.Fix, +a: Nat, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(Me9.Enough(x), n, r), SsQ.Gives(own9, x, a, h, z, r))

def ends.of(+own9: Ow.Own, +x: Ss.Fix, +a: Nat, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +r: Nt.Res, +w: Nt.Wd, +k: Ss.Here, live: SsQ.Here.live(own9, x, k), after: SsQ.Here.after(own9, a, h, k), holds: SsQ.Here.holds(own9, k, z, w), l: Gt.Later(n, Me9.Enough(x), r, Nt.Res.ret{w, Ss.Here.state(k)})) -> Ends(own9, x, a, h, z, n, r):
  match l:
    case Inl{e}:
      Inr{(w, (k, (e, (live, (after, holds)))))}
    case Inr{m}:
      Inl{m}

def ends(+own9: Ow.Own, +x: Ss.Fix, +a: Nat, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +u: Nat, +ws: List<&2, Nt.Wd>, g: SsQ.Gives(own9, x, a, h, z, Ss.Helper.run(x, Me9.Enough(x), u, ws, h))) -> Ends(own9, x, a, h, z, n, Ss.Helper.run(x, n, u, ws, h)):
  (+w, (+k, (e, (live, (after, holds))))) = g
  ends.of(own9, x, a, h, z, n, Ss.Helper.run(x, n, u, ws, h), w, k, live, after, holds, Gt.later(n, Me9.Enough(x), Nt.Fn.rt{u}, ws, Ss.Here.state(h), Ss.Fix.fs(x), w, Ss.Here.state(k), e))

def shape.cell(+own9: Ow.Own, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +w: Nt.Wd, +t: Nt.Cell, +d: Bool, +zs: Gc.Tree, +ds: List<&2, A.Blk>, +dir: Ah.Dir.of(m, ds), h: Gc.Alt(Ah.Flat(Gc.Tree.cell{t, d, zs}, m, w), Ow.Cell(own9, t, d, zs, m, new, old, w))) -> An.Shape(ds, w, Gc.Tree.cell{t, d, zs}):
  match h:
    case Inl{Tuple{+es, Tuple{+a, Tuple{+s, Tuple{+k, Tuple{+u, Tuple{e, Tuple{di, r}}}}}}}}:
      Inr{(a, (s, (k, (u, (e, (%Ah.dir.of.same(m, es, ds, di, dir) : A.Arr(_, a, s, k, Gc.Tree.cell{t, d, zs}); r))))))}
    case Inr{+c}:
      Inl{Me9.ptr.no(w, t, d, Ow.pointer(own9, t, d, zs, m, new, old, w, c))}

def shape(+own9: Ow.Own, z: Gc.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +w: Nt.Wd, +ds: List<&2, A.Blk>, +dir: Ah.Dir.of(m, ds), whole: Ss.T(Me9.Is.whole(z)), +h: Ow.Holds(own9, z, m, new, old, w)) -> An.Shape(ds, w, z):
  match z:
    case Gc.Tree.cell{+t, +d, +zs}:
      shape.cell(own9, m, new, old, w, t, d, zs, ds, dir, Ow.open(own9, t, d, zs, m, new, old, w, h))
    case Gc.Tree.leaf{+v}:
      Me9.shape.leaf(m, new, old, w, v, ds, whole, Ow.leaf(own9, v, m, new, old, w, h))
    case Gc.Tree.nil{}:
      K.ff(An.Shape(ds, w, Gc.Tree.nil{}), whole)
    case Gc.Tree.con{+x, +y}:
      K.ff(An.Shape(ds, w, Gc.Tree.con{x, y}), whole)

def space.each(+own9: Ow.Own, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ow.Live(own9, y, q, max, r, g, new, old),
  +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +zs: Gc.Tree, +shape: Hp.Cell.shape(t, ws), +room: Gc.Le(Nat.add(Nv.Wds.length(ws), Gc.Regs.hp(r)), Hp.Regs.most(y, r)), h: Ow.Holds.each(own9, zs, m, new, old, ws)) -> Aj.Space(Hp.State.of(m, r, g), t, ws):
  match h:
    case Inl{p}:
      Me9.space.regs(m, r, g, t, ws, Ow.cell.test(own9, y, fine, q, max, m, r, g, new, old, live, t, ws, zs, p, shape, room))
    case Inr{Tuple{+ds, Tuple{_, Tuple{+ys, Tuple{_, p}}}}}:
      Me9.space.regs(m, r, g, t, ws, Ow.cell.test(own9, y, fine, q, max, m, r, g, new, old, live, t, ws, ys, p, shape, room))

def space(+own9: Ow.Own, x: Ss.Fix, fine: Ss.Fix.fine(x), h: Ss.Here, live: SsQ.Here.live(own9, x, h), +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +zs: Gc.Tree, +holds: SsQ.Here.all(own9, h, zs, ws), +shape: Hp.Cell.shape(t, ws), +room: Ss.Here.room(h, Nv.Wds.length(ws))) -> Aj.Space(Ss.Here.state(h), t, ws):
  match x fine h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old}:
      space.each(own9, y, layout, q, max, m, r, g, new, old, ShQ.live.out(own9, y, q, max, st, ps, m, r, g, new, old, live), t, ws, zs, shape, Sh.cell.most(y, r, Nv.Wds.length(ws), room), Ow.all.each(own9, zs, m, new, old, ws, holds))

def flats.of(+own9: Ow.Own, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, live: Ow.Live(own9, y, q, max, r, g, new, old), +most: Gc.Le(max, U32.to_nat(Gc.Pages.most())), f: Ah.Flats(m, max)) ->
  Hp.Ex(List<&2, A.Blk>, ds => Me9.Flats(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, ds)):
  (+ds, isf) = f
  (ds, Me9.flats.in(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, ds, (%Me9.fix.max(y, q, max, st, ps) : Gc.Le(_, U32.to_nat(Gc.Pages.most())); most), Ow.max.eq(own9, y, q, max, r, g, new, old, live), isf))

def flats(+own9: Ow.Own, x: Ss.Fix, h: Ss.Here, +live: SsQ.Here.live(own9, x, h)) -> Hp.Ex(List<&2, A.Blk>, ds => Me9.Flats(x, h, ds)):
  match x h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Ss.Here{+m, +r, +g, +new, +old}:
      flats.of(own9, y, q, max, st, ps, m, r, g, new, old, ShQ.live.out(own9, y, q, max, st, ps, m, r, g, new, old, live), SyQ.live.most(own9, y, q, max, r, g, new, old, ShQ.live.out(own9, y, q, max, st, ps, m, r, g, new, old, live)), Ow.flats.arr(own9, m, max, ShQ.live.flats(own9, y, q, max, st, ps, m, r, g, new, old, live)))

def shape.here(+own9: Ow.Own, h: Ss.Here, +z: Gc.Tree, +w: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +isf: A.Flat.is(Nt.Mem.get(Sf.Here.mem(h), Nt.Flat.at()), ds, max), +most: Gc.Le(max, U32.to_nat(Gc.Pages.most())), +whole: Ss.T(Me9.Is.whole(z)), +holds: SsQ.Here.holds(own9, h, z, w)) -> An.Shape(ds, w, z):
  match h:
    case Ss.Here{+m, _, _, +new, +old}:
      shape(own9, z, m, new, old, w, ds, Ah.dir.in(m, ds, max, most, isf), whole, holds)

def Made(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +v: Nt.Wd, +w: Nt.Wd, +z1: Gc.Tree, +z2: Gc.Tree, +r: Nt.Res) -> Data:
  SsQ.Gives(own9, x, 2n, h, Me9.Node.tree(v, w, z1, z2), r)

def cell.gives(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +k: Ss.Here, +v: Nt.Wd, +w: Nt.Wd, +z1: Gc.Tree, +z2: Gc.Tree, +r: Nt.Res, +a: Nt.Wd, +u: Nt.State, after: SsQ.Here.after(own9, 0n, h, k), +c: {Nt.State.cell(Ss.Here.state(k), Aj.Node(), [v, w]) == Nt.Made{a, u} : Nt.Made}, er: {r == Nt.Res.ret{a, u} : Nt.Res},
  m: ShQ.Made.here(own9, x, k, Aj.Node(), [v, w], Me9.Node.trees(z1, z2))) -> Made(own9, x, h, v, w, z1, z2, r):
  (+b, (+i, (d, (live, (more, holds))))) = m
  +e = {Equal.trans(Nt.Made, Nt.Made{a, u}, Nt.State.cell(Ss.Here.state(k), Aj.Node(), [v, w]), Nt.Made{b, Ss.Here.state(i)}, Equal.sym(Nt.Made, Nt.State.cell(Ss.Here.state(k), Aj.Node(), [v, w]), Nt.Made{a, u}, c), d) : {Nt.Made{a, u} == Nt.Made{b, Ss.Here.state(i)} : Nt.Made}}
  (b, (i, (Equal.trans(Nt.Res, r, Nt.Res.ret{a, u}, Nt.Res.ret{b, Ss.Here.state(i)}, er, Equal.cong(Nt.Made, Nt.Res, q => Nt.Res.ret{Me9.made.wd(q), Me9.made.state(q)}, Nt.Made{a, u}, Nt.Made{b, Ss.Here.state(i)}, e)),
    (live, (after.more(own9, 2n, h, k, i, after, more), holds)))))

def noded(+own9: Ow.Own, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +t: Nt.State, +ds: List<&2, A.Blk>, +v: Nt.Wd, +w: Nt.Wd, +z1: Gc.Tree, +z2: Gc.Tree, +r: Nt.Res, +room: Ss.Here.room(h, 2n), +holds: SsQ.Here.all(own9, h, Me9.Node.trees(z1, z2), [v, w]), a: SfQ.After(own9, x, h, t, ds), n: Aj.Noded(t, v, w, r)) -> Made(own9, x, h, v, w, z1, z2, r):
  (+k, (et, (+live, (+after, _)))) = a
  (+b, (+u, (c, er))) = n
  cell.gives(own9, x, h, k, v, w, z1, z2, r, b, u, after, (%et : {Nt.State.cell(_, Aj.Node(), [v, w]) == Nt.Made{b, u} : Nt.Made}; c), er,
    ShQ.cell(own9, x, fine, k, live, Aj.Node(), [v, w], Me9.Node.trees(z1, z2), ShQ.keep.all(own9, 0n, h, k, after, Me9.Node.trees(z1, z2), [v, w], holds), ({==}, ({==}, {==})), ShQ.room.after(own9, 0n, h, k, after, 2n, room)))

def arr.holds(+own9: Ow.Own, k: Ss.Here, +z: Gc.Tree, +ds: List<&2, A.Blk>, +a: Nat, +s: Nat, +j: Nat, +u: Bool, +dir: Ah.Dir.of(Sf.Here.mem(k), ds), +h: A.Arr(ds, a, s, j, z)) -> SsQ.Here.holds(own9, k, z, Nt.Wd.arr{a, s, j, u}):
  match k:
    case Ss.Here{+m, _, _, +new, +old}:
      Ow.arr.in(own9, z, m, new, old, ds, a, s, j, u, dir, h)

def after.two(+own9: Ow.Own, h: Ss.Here, k: Ss.Here, a: SsQ.Here.after(own9, 0n, h, k)) -> SsQ.Here.after(own9, 2n, h, k):
  match h k a:
    case Ss.Here{+m, +r, +g, +new, +old} Ss.Here{+n, +s, +i, +new2, +old2} Tuple{b, Tuple{c, Tuple{+d, Tuple{e, le}}}}:
      (b, (c, (d, (e, K.le.trans(d, Gc.Regs.hp(r), 2n+Gc.Regs.hp(r), le, Sh.le.up(2n, Gc.Regs.hp(r)))))))

def arr.gives(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +t: Nt.State, +xs: List<&2, A.Blk>, +z: Gc.Tree, +r: Nt.Res, +a: Nat, +j: Nat, er: {r == Nt.Res.ret{Nt.Wd.arr{a, 0n, j, True{}}, t} : Nt.Res}, +arr: A.Arr(xs, a, 0n, j, z), f: SfQ.After(own9, x, h, t, xs)) -> SsQ.Gives(own9, x, 2n, h, z, r):
  (+k, (et, (live, (after, dir)))) = f
  (Nt.Wd.arr{a, 0n, j, True{}}, (k, ((%et : {r == Nt.Res.ret{Nt.Wd.arr{a, 0n, j, True{}}, _} : Nt.Res}; er), (live, (after.two(own9, h, k, after), arr.holds(own9, k, z, xs, a, 0n, j, True{}, dir, arr))))))

def joins(+own9: Ow.Own, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +ds: List<&2, A.Blk>, +v: Nt.Wd, +w: Nt.Wd, +z1: Gc.Tree, +z2: Gc.Tree, +r: Nt.Res, +isf: A.Flat.is(Nt.Mem.get(Sf.Here.mem(h), Nt.Flat.at()), ds, Ss.Fix.max(x)), +most: Gc.Le(Ss.Fix.max(x), U32.to_nat(Gc.Pages.most())), +room: Ss.Here.room(h, 2n), +holds: SsQ.Here.all(own9, h, Me9.Node.trees(z1, z2), [v, w]),
  n: An.Nodes(ds, Ss.Fix.max(x), Ss.Here.state(h), r, v, w, Me9.Node.tree(v, w, z1, z2))) -> Made(own9, x, h, v, w, z1, z2, r):
  match n:
    case Tuple{_, Inl{Tuple{+t, Tuple{mv, Tuple{to, noded0}}}}}:
      noded(own9, x, fine, h, t, ds, v, w, z1, z2, r, room, holds, SfQ.goes(own9, x, fine, h, live, t, ds, ds, isf, most, mv, to, Ad.after.refl(ds)), noded0)
    case Tuple{+j, Inr{Tuple{+a, Tuple{+t, Tuple{+xs, Tuple{er, Tuple{mv, Tuple{to, Tuple{more, arr}}}}}}}}}:
      arr.gives(own9, x, h, t, xs, Me9.Node.tree(v, w, z1, z2), r, a, j, er, arr, SfQ.goes(own9, x, fine, h, live, t, ds, xs, isf, most, mv, to, more))

def both(+own9: Ow.Own, h: Ss.Here, +v: Nt.Wd, +w: Nt.Wd, +z1: Gc.Tree, +z2: Gc.Tree, one: SsQ.Here.holds(own9, h, z1, v), two: SsQ.Here.holds(own9, h, z2, w)) -> SsQ.Here.all(own9, h, Me9.Node.trees(z1, z2), [v, w]):
  match h:
    case Ss.Here{_, _, _, _, _}:
      (one, (two, Unit{}))

def leaf.gives(+own9: Ow.Own, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most()), +d: Bool, +z: Gc.Tree, +r: Nt.Res, l: An.Leafs(Ss.Here.state(h), r, Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)})) -> SsQ.Gives(own9, x, Sl.Row.most(), h, z, r):
  (+t, (+v, (reads, (q, (sh, row))))) = l
  %Equal.sym(Gc.Tree, z, A.Row.tree(t, v), Equal.cong(Gc.Tree, Gc.Tree, y => Me9.Tree.one(y), Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}, A.Leaf.tree(A.Row.tree(t, v)), q)) : SsQ.Gives(own9, x, Sl.Row.most(), h, _, r)
  SwQ.reads(own9, x, fine, h, live, room, t, v, sh, row, r, reads)

def leaf.at(+own9: Ow.Own, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most()), +ds: List<&2, A.Blk>, +f: Me9.Flats(x, h, ds), +d: Bool, +z: Gc.Tree, +a: Nat, +s: Nat, +k: Nat, +u: Bool, +e: {k == 0n : Nat}, +r: A.Arr(ds, a, s, k, Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}), -G: @-r: Nt.Res -> Data, f1: @+r: Nt.Res -> An.Leafs(Ss.Here.state(h), r, Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}) -> G(r)) ->
  G(Ss.Helper.run(x, Me9.Leaf.steps(x), Sl.Rt.leaf(), [Nt.Wd.arr{a, s, k, u}], h)):
  %Equal.sym(Nat, k, 0n, e) : G(Ss.Helper.run(x, Me9.Leaf.steps(x), Sl.Rt.leaf(), [Nt.Wd.arr{a, s, _, u}], h))
  f1(An.Leaf.run(Me9.Leaf.steps(x), Nt.Wd.arr{a, s, 0n, u}, Ss.Here.state(h), Ss.Fix.fs(x)),
    An.leaf.run(Nat.add(10n, Ss.Far(x)), a, s, u, Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}, ds, Ss.Fix.max(x), Ss.Here.state(h), Ss.Fix.fs(x), Sd.leaf.found(x), Me9.flats.most(x, h, ds, f),
      (%Equal.sym(Nt.Wd, Nt.State.flat(Ss.Here.state(h)), Nt.Mem.get(Sf.Here.mem(h), Nt.Flat.at()), Me9.flat.eq(h)) : A.Flat.is(_, ds, Ss.Fix.max(x)); Me9.flats.is(x, h, ds, f)), SwQ.roomy(own9, x, fine, h, live, room), Me9.leaf.steps(x), (%e : A.Arr(ds, a, s, _, Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}); r)))

def leaf.in(+own9: Ow.Own, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most()), +ds: List<&2, A.Blk>, +f: Me9.Flats(x, h, ds), +d: Bool, +z: Gc.Tree, +w: Nt.Wd, i: Ah.Flat(Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}, Sf.Here.mem(h), w), -G: @-r: Nt.Res -> Data, f1: @+r: Nt.Res -> An.Leafs(Ss.Here.state(h), r, Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}) -> G(r)) -> G(Ss.Helper.run(x, Me9.Leaf.steps(x), Sl.Rt.leaf(), [w], h)):
  (+es, (+a, (+s, (+k, (+u, (e, (di, r))))))) = i
  +q = {(%Ah.dir.of.same(Sf.Here.mem(h), es, ds, di, Ah.dir.in(Sf.Here.mem(h), ds, Ss.Fix.max(x), Me9.flats.most(x, h, ds, f), Me9.flats.is(x, h, ds, f))) : A.Arr(_, a, s, k, Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}); r) : A.Arr(ds, a, s, k, Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)})}
  %Equal.sym(Nt.Wd, w, Nt.Wd.arr{a, s, k, u}, e) : G(Ss.Helper.run(x, Me9.Leaf.steps(x), Sl.Rt.leaf(), [_], h))
  leaf.at(own9, x, fine, h, live, room, ds, f, d, z, a, s, k, u, Me9.leaf.zero(k, ds, a, s, d, z, q), q, G, f1)

def leaf.with(+own9: Ow.Own, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most()), +d: Bool, +z: Gc.Tree, +w: Nt.Wd, i: Ah.Flat(Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}, Sf.Here.mem(h), w), f: Hp.Ex(List<&2, A.Blk>, ds => Me9.Flats(x, h, ds)), -G: @-r: Nt.Res -> Data, f1: @+r: Nt.Res -> An.Leafs(Ss.Here.state(h), r, Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}) -> G(r)) -> G(Ss.Helper.run(x, Me9.Leaf.steps(x), Sl.Rt.leaf(), [w], h)):
  (+ds, g) = f
  leaf.in(own9, x, fine, h, live, room, ds, g, d, z, w, i, G, f1)

def Taken(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(Me9.Leaf.steps(x), n, r), SsQ.Gives(own9, x, Sl.Row.most(), h, z, r))

def taken.later(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +r: Nt.Res, +w: Nt.Wd, +k: Ss.Here, live: SsQ.Here.live(own9, x, k), after: SsQ.Here.after(own9, Sl.Row.most(), h, k), holds: SsQ.Here.holds(own9, k, z, w), l: Gt.Later(n, Me9.Leaf.steps(x), r, Nt.Res.ret{w, Ss.Here.state(k)})) -> Taken(own9, x, h, z, n, r):
  match l:
    case Inl{e}:
      Inr{(w, (k, (e, (live, (after, holds)))))}
    case Inr{m}:
      Inl{m}

def taken(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +ws: List<&2, Nt.Wd>, g: SsQ.Gives(own9, x, Sl.Row.most(), h, z, Ss.Helper.run(x, Me9.Leaf.steps(x), Sl.Rt.leaf(), ws, h))) -> Taken(own9, x, h, z, n, Ss.Helper.run(x, n, Sl.Rt.leaf(), ws, h)):
  (+w, (+k, (e, (live, (after, holds))))) = g
  taken.later(own9, x, h, z, n, Ss.Helper.run(x, n, Sl.Rt.leaf(), ws, h), w, k, live, after, holds, Gt.later(n, Me9.Leaf.steps(x), Nt.Fn.rt{Sl.Rt.leaf()}, ws, Ss.Here.state(h), Ss.Fix.fs(x), w, Ss.Here.state(k), e))

def leaf(+own9: Ow.Own, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most()), +d: Bool, +z: Gc.Tree, +w: Nt.Wd, i: Ah.Flat(Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}, Sf.Here.mem(h), w), +n: Nat) -> Taken(own9, x, h, z, n, Ss.Helper.run(x, n, Sl.Rt.leaf(), [w], h)):
  taken(own9, x, h, z, n, [w], leaf.with(own9, x, fine, h, live, room, d, z, w, i, flats(own9, x, h, live), r => SsQ.Gives(own9, x, Sl.Row.most(), h, z, r), +r => +l => leaf.gives(own9, x, fine, h, live, room, d, z, r, l)))

def Clear(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +r: Nt.Res) -> Data:
  Gc.And(SsQ.Gives(own9, x, Sl.Row.most(), h, z, r), Me9.Stays(h, r))

def clear.later(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +r: Nt.Res, +w: Nt.Wd, +k: Ss.Here, live: SsQ.Here.live(own9, x, k), after: SsQ.Here.after(own9, Sl.Row.most(), h, k), holds: SsQ.Here.holds(own9, k, z, w), stays: Me9.Stays(h, Nt.Res.ret{w, Ss.Here.state(k)}), l: Gt.Later(n, Me9.Leaf.steps(x), r, Nt.Res.ret{w, Ss.Here.state(k)})) -> Gc.Alt(Ss.Ends.more(Me9.Leaf.steps(x), n, r), Clear(own9, x, h, z, r)):
  match l:
    case Inl{+e}:
      Inr{((w, (k, (e, (live, (after, holds))))), (%Equal.sym(Nt.Res, r, Nt.Res.ret{w, Ss.Here.state(k)}, e) : Me9.Stays(h, _); stays))}
    case Inr{m}:
      Inl{m}

def clear.of(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +ws: List<&2, Nt.Wd>, c: Clear(own9, x, h, z, Ss.Helper.run(x, Me9.Leaf.steps(x), Sl.Rt.leaf(), ws, h))) -> Gc.Alt(Ss.Ends.more(Me9.Leaf.steps(x), n, Ss.Helper.run(x, n, Sl.Rt.leaf(), ws, h)), Clear(own9, x, h, z, Ss.Helper.run(x, n, Sl.Rt.leaf(), ws, h))):
  (g, stays) = c
  (+w, (+k, (+e, (live, (after, holds))))) = g
  clear.later(own9, x, h, z, n, Ss.Helper.run(x, n, Sl.Rt.leaf(), ws, h), w, k, live, after, holds, (%e : Me9.Stays(h, _); stays), Gt.later(n, Me9.Leaf.steps(x), Nt.Fn.rt{Sl.Rt.leaf()}, ws, Ss.Here.state(h), Ss.Fix.fs(x), w, Ss.Here.state(k), e))

def leaf.clear(+own9: Ow.Own, +x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most()), +d: Bool, +z: Gc.Tree, +w: Nt.Wd, i: Ah.Flat(Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}, Sf.Here.mem(h), w), +n: Nat) -> Gc.Alt(Ss.Ends.more(Me9.Leaf.steps(x), n, Ss.Helper.run(x, n, Sl.Rt.leaf(), [w], h)), Clear(own9, x, h, z, Ss.Helper.run(x, n, Sl.Rt.leaf(), [w], h))):
  clear.of(own9, x, h, z, n, [w], leaf.with(own9, x, fine, h, live, room, d, z, w, i, flats(own9, x, h, live), r => Clear(own9, x, h, z, r), +r => +l => (leaf.gives(own9, x, fine, h, live, room, d, z, r, l), Me9.stays.leaf(h, r, Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}, l))))
