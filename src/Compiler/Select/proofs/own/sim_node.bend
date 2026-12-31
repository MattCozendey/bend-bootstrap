# sim_node.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./sim_spec.bend as SsQ
import ../sim_node.bend as Me9
import ../../../Runtime/proofs/arr_hold.bend as Ah
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../sim_spec.bend as Ss
import ../../../Runtime/proofs/own_heap.bend as Ow
import ../../../Native/impl.bend as Nt
import ../../../Runtime/proofs/gc_steps.bend as Gt
import ../../../Runtime/proofs/arr_spec.bend as A
import ../../../Runtime/proofs/arr_node.bend as An
import ../../../Runtime/proofs/arr_join.bend as Aj
import ../../../Runtime/proofs/gc_new.bend as Gn
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Native/proofs/view.bend as Nv
import ../../../Runtime/impl.bend as Rt
import ./sim_heap.bend as ShQ
import ../sim_heap.bend as Sh
import ../sim_flat.bend as Sf
import ../../../Flow/impl.bend as Fl
import ../../../Flow/spec.bend as Fs
import ./sim_array.bend as SyQ
import ./sim_flat.bend as SfQ
import ../../../Runtime/proofs/arr_dir.bend as Ad
import ./sim_row.bend as SwQ
import ../../impl.bend as Sl
import ../sim_funs.bend as Sd
import ../../../Runtime/proofs/gc_mem.bend as M
import ../../../../Shared/proofs/nums.bend as Nms
import ../sim_row.bend as Sw
import ../../../Runtime/proofs/arr_cell.bend as Ace
import ../../../Runtime/proofs/gc_lin.bend as L

def after.more(+own9: Ow.Own, +a: Nat, h: Ss.Here, k: Ss.Here, i: Ss.Here, one: SsQ.Here.after(own9, 0n, h, k), two: SsQ.Here.after(own9, a, k, i)) -> SsQ.Here.after(own9, a, h, i):
  match h k i one two:
    case Ss.Here{+m1, +r1, +g1, +n1, +o1} Ss.Here{+m2, +r2, +g2, +n2, +o2} Ss.Here{+m3, +r3, +g3, +n3, +o3} Tuple{ka, Tuple{aa, Tuple{+b, Tuple{+ea, la}}}} Tuple{kb, Tuple{ab, Tuple{+c, Tuple{eb, lb}}}}:
      (Ow.keeps.trans(own9, m1, n1, o1, m2, n2, o2, m3, n3, o3, ka, kb), (Ah.asked.trans(g1, g2, g3, aa, ab), (c, (Me9.regs.trans(r1, r2, r3, b, c, ea, eb),
        K.le.trans(c, Nat.add(a, Gc.Regs.hp(r2)), Nat.add(a, Gc.Regs.hp(r1)), lb, (%Equal.sym(Nat, Gc.Regs.hp(r2), b, Me9.hp.at(r1, r2, b, ea)) : Gc.Le(Nat.add(a, _), Nat.add(a, Gc.Regs.hp(r1))); K.le.mono(a, b, Gc.Regs.hp(r1), la)))))))

def Ends(+own9: Ow.Own, +x: Ss.Fix, +a: Nat, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(Me9.Enough(x), n, r), SsQ.Gives(own9, x, a, h, z, r))

def ends.of(+own9: Ow.Own, +x: Ss.Fix, +a: Nat, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +r: Nt.Res, +w: Nt.Wd, +k: Ss.Here, live: SsQ.Here.live(own9, x, k), after: SsQ.Here.after(own9, a, h, k), holds: SsQ.Here.holds(own9, k, z, w), l: Gt.Later(n, Me9.Enough(x), r, Nt.Res.ret{w, SsQ.Here.state(own9, k)})) -> Ends(own9, x, a, h, z, n, r):
  match l:
    case Inl{e}:
      Inr{(w, (k, (e, (live, (after, holds)))))}
    case Inr{m}:
      Inl{m}

def ends(+own9: Ow.Own, +x: Ss.Fix, +a: Nat, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +u: Nat, +ws: List<&2, Nt.Wd>, g: SsQ.Gives(own9, x, a, h, z, SsQ.Helper.run(own9, x, Me9.Enough(x), u, ws, h))) -> Ends(own9, x, a, h, z, n, SsQ.Helper.run(own9, x, n, u, ws, h)):
  (+w, (+k, (e, (live, (after, holds))))) = g
  ends.of(own9, x, a, h, z, n, SsQ.Helper.run(own9, x, n, u, ws, h), w, k, live, after, holds, Gt.later(n, Me9.Enough(x), Nt.Fn.rt{u}, ws, SsQ.Here.state(own9, h), Ss.Fix.fs(x), w, SsQ.Here.state(own9, k), e))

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

def space.regs(+own9: Ow.Own, +m: List<&2, Nt.Wd>, r: Gc.Regs, +g: Hp.Eng, +t: Nt.Cell, +ws: List<&2, Nt.Wd>, h: {Gn.Cell.test(r, g, t, ws) == True{} : Bool}) -> Aj.Space(Ow.state(own9, m, r, g), t, ws):
  match r:
    case Gc.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next}:
      (hp, (List.append(&2, Nt.Wd, [Nt.Wd.adr{lim}, from, to, Nt.Wd.adr{top}, Nt.Wd.adr{full}, Nt.Wd.adr{end}, next], Ow.us(own9)), ({==}, h)))

def space.each(+own9: Ow.Own, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ow.Live(own9, y, q, max, r, g, new, old),
  +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +zs: Gc.Tree, +shape: Hp.Cell.shape(t, ws), +room: Gc.Le(Nat.add(Nv.Wds.length(ws), Gc.Regs.hp(r)), Hp.Regs.most(y, r)), h: Ow.Holds.each(own9, zs, m, new, old, ws)) -> Aj.Space(Ow.state(own9, m, r, g), t, ws):
  match h:
    case Inl{p}:
      space.regs(own9, m, r, g, t, ws, Ow.cell.test(own9, y, fine, q, max, m, r, g, new, old, live, t, ws, zs, p, shape, room))
    case Inr{Tuple{+ds, Tuple{_, Tuple{+ys, Tuple{_, p}}}}}:
      space.regs(own9, m, r, g, t, ws, Ow.cell.test(own9, y, fine, q, max, m, r, g, new, old, live, t, ws, ys, p, shape, room))

def space(+own9: Ow.Own, x: Ss.Fix, fine: SsQ.Fix.fine(own9, x), h: Ss.Here, live: SsQ.Here.live(own9, x, h), +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +zs: Gc.Tree, +holds: SsQ.Here.all(own9, h, zs, ws), +shape: Hp.Cell.shape(t, ws), +room: Ss.Here.room(h, Nv.Wds.length(ws))) -> Aj.Space(SsQ.Here.state(own9, h), t, ws):
  match x fine h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old}:
      space.each(own9, y, layout, q, max, m, r, g, new, old, ShQ.live.out(own9, y, q, max, st, ps, m, r, g, new, old, live), t, ws, zs, shape, Sh.cell.most(y, r, Nv.Wds.length(ws), room), Ow.all.each(own9, zs, m, new, old, ws, holds))

def Flats(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +ds: List<&2, A.Blk>) -> Data:
  Gc.And(Gc.Le(Ss.Fix.max(x), U32.to_nat(Gc.Pages.most())), Gc.And({Gc.State.max(SsQ.Here.state(own9, h)) == Ss.Fix.max(x) : Nat}, A.Flat.is(Nt.Mem.get(Sf.Here.mem(h), Nt.Flat.at()), ds, Ss.Fix.max(x))))

def flats.in(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +ds: List<&2, A.Blk>, most: Gc.Le(Ss.Fix.max(x), U32.to_nat(Gc.Pages.most())), e: {Gc.State.max(SsQ.Here.state(own9, h)) == Ss.Fix.max(x) : Nat}, isf: A.Flat.is(Nt.Mem.get(Sf.Here.mem(h), Nt.Flat.at()), ds, Ss.Fix.max(x))) -> Flats(own9, x, h, ds):
  (most, (e, isf))

def flats.of(+own9: Ow.Own, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, live: Ow.Live(own9, y, q, max, r, g, new, old), +most: Gc.Le(max, U32.to_nat(Gc.Pages.most())), f: Ah.Flats(m, max)) ->
  Hp.Ex(List<&2, A.Blk>, ds => Flats(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, ds)):
  (+ds, isf) = f
  (ds, flats.in(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, ds, (%Me9.fix.max(y, q, max, st, ps) : Gc.Le(_, U32.to_nat(Gc.Pages.most())); most), Ow.max.eq(own9, y, q, max, r, g, new, old, live), isf))

def flats(+own9: Ow.Own, x: Ss.Fix, h: Ss.Here, +live: SsQ.Here.live(own9, x, h)) -> Hp.Ex(List<&2, A.Blk>, ds => Flats(own9, x, h, ds)):
  match x h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Ss.Here{+m, +r, +g, +new, +old}:
      flats.of(own9, y, q, max, st, ps, m, r, g, new, old, ShQ.live.out(own9, y, q, max, st, ps, m, r, g, new, old, live), SyQ.live.most(own9, y, q, max, r, g, new, old, ShQ.live.out(own9, y, q, max, st, ps, m, r, g, new, old, live)), Ow.flats.arr(own9, m, max, ShQ.live.flats(own9, y, q, max, st, ps, m, r, g, new, old, live)))

def flats.is(+own9: Ow.Own, -x: Ss.Fix, -h: Ss.Here, -ds: List<&2, A.Blk>, f: Flats(own9, x, h, ds)) -> A.Flat.is(Nt.Mem.get(Sf.Here.mem(h), Nt.Flat.at()), ds, Ss.Fix.max(x)):
  (_, (_, isf)) = f
  isf

def flats.most(+own9: Ow.Own, -x: Ss.Fix, -h: Ss.Here, -ds: List<&2, A.Blk>, f: Flats(own9, x, h, ds)) -> Gc.Le(Ss.Fix.max(x), U32.to_nat(Gc.Pages.most())):
  (most, _) = f
  most

def flat.eq(+own9: Ow.Own, h: Ss.Here) -> {Nt.State.flat(SsQ.Here.state(own9, h)) == Nt.Mem.get(Sf.Here.mem(h), Nt.Flat.at()) : Nt.Wd}:
  match h:
    case Ss.Here{_, _, _, _, _}:
      {==}

def shape.here(+own9: Ow.Own, h: Ss.Here, +z: Gc.Tree, +w: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, +isf: A.Flat.is(Nt.Mem.get(Sf.Here.mem(h), Nt.Flat.at()), ds, max), +most: Gc.Le(max, U32.to_nat(Gc.Pages.most())), +whole: Ss.T(Me9.Is.whole(z)), +holds: SsQ.Here.holds(own9, h, z, w)) -> An.Shape(ds, w, z):
  match h:
    case Ss.Here{+m, _, _, +new, +old}:
      shape(own9, z, m, new, old, w, ds, Ah.dir.in(m, ds, max, most, isf), whole, holds)

def Made(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +v: Nt.Wd, +w: Nt.Wd, +z1: Gc.Tree, +z2: Gc.Tree, +r: Nt.Res) -> Data:
  SsQ.Gives(own9, x, 2n, h, Me9.Node.tree(v, w, z1, z2), r)

def cell.gives(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +k: Ss.Here, +v: Nt.Wd, +w: Nt.Wd, +z1: Gc.Tree, +z2: Gc.Tree, +r: Nt.Res, +a: Nt.Wd, +u: Nt.State, after: SsQ.Here.after(own9, 0n, h, k), +c: {Nt.State.cell(SsQ.Here.state(own9, k), Aj.Node(), [v, w]) == Nt.Made{a, u} : Nt.Made}, er: {r == Nt.Res.ret{a, u} : Nt.Res},
  m: ShQ.Made.here(own9, x, k, Aj.Node(), [v, w], Me9.Node.trees(z1, z2))) -> Made(own9, x, h, v, w, z1, z2, r):
  (+b, (+i, (d, (live, (more, holds))))) = m
  +e = {Equal.trans(Nt.Made, Nt.Made{a, u}, Nt.State.cell(SsQ.Here.state(own9, k), Aj.Node(), [v, w]), Nt.Made{b, SsQ.Here.state(own9, i)}, Equal.sym(Nt.Made, Nt.State.cell(SsQ.Here.state(own9, k), Aj.Node(), [v, w]), Nt.Made{a, u}, c), d) : {Nt.Made{a, u} == Nt.Made{b, SsQ.Here.state(own9, i)} : Nt.Made}}
  (b, (i, (Equal.trans(Nt.Res, r, Nt.Res.ret{a, u}, Nt.Res.ret{b, SsQ.Here.state(own9, i)}, er, Equal.cong(Nt.Made, Nt.Res, q => Nt.Res.ret{Me9.made.wd(q), Me9.made.state(q)}, Nt.Made{a, u}, Nt.Made{b, SsQ.Here.state(own9, i)}, e)),
    (live, (after.more(own9, 2n, h, k, i, after, more), holds)))))

def noded(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +t: Nt.State, +ds: List<&2, A.Blk>, +v: Nt.Wd, +w: Nt.Wd, +z1: Gc.Tree, +z2: Gc.Tree, +r: Nt.Res, +room: Ss.Here.room(h, 2n), +holds: SsQ.Here.all(own9, h, Me9.Node.trees(z1, z2), [v, w]), a: SfQ.After(own9, x, h, t, ds), n: Aj.Noded(t, v, w, r)) -> Made(own9, x, h, v, w, z1, z2, r):
  (+k, (et, (+live, (+after, _)))) = a
  (+b, (+u, (c, er))) = n
  cell.gives(own9, x, h, k, v, w, z1, z2, r, b, u, after, (%et : {Nt.State.cell(_, Aj.Node(), [v, w]) == Nt.Made{b, u} : Nt.Made}; c), er,
    ShQ.cell(own9, x, fine, k, live, Aj.Node(), [v, w], Me9.Node.trees(z1, z2), ShQ.keep.all(own9, 0n, h, k, after, Me9.Node.trees(z1, z2), [v, w], holds), Unit{}, ({==}, ({==}, {==})), ShQ.room.after(own9, 0n, h, k, after, 2n, room)))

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

def joins(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +ds: List<&2, A.Blk>, +v: Nt.Wd, +w: Nt.Wd, +z1: Gc.Tree, +z2: Gc.Tree, +r: Nt.Res, +isf: A.Flat.is(Nt.Mem.get(Sf.Here.mem(h), Nt.Flat.at()), ds, Ss.Fix.max(x)), +most: Gc.Le(Ss.Fix.max(x), U32.to_nat(Gc.Pages.most())), +room: Ss.Here.room(h, 2n), +holds: SsQ.Here.all(own9, h, Me9.Node.trees(z1, z2), [v, w]),
  n: An.Nodes(ds, Ss.Fix.max(x), SsQ.Here.state(own9, h), r, v, w, Me9.Node.tree(v, w, z1, z2))) -> Made(own9, x, h, v, w, z1, z2, r):
  match n:
    case Tuple{_, Inl{Tuple{+t, Tuple{mv, Tuple{to, noded0}}}}}:
      noded(own9, x, fine, h, t, ds, v, w, z1, z2, r, room, holds, SfQ.goes(own9, x, fine, h, live, t, ds, ds, isf, most, mv, to, Ad.after.refl(ds)), noded0)
    case Tuple{+j, Inr{Tuple{+a, Tuple{+t, Tuple{+xs, Tuple{er, Tuple{mv, Tuple{to, Tuple{more, arr}}}}}}}}}:
      arr.gives(own9, x, h, t, xs, Me9.Node.tree(v, w, z1, z2), r, a, j, er, arr, SfQ.goes(own9, x, fine, h, live, t, ds, xs, isf, most, mv, to, more))

def both(+own9: Ow.Own, h: Ss.Here, +v: Nt.Wd, +w: Nt.Wd, +z1: Gc.Tree, +z2: Gc.Tree, one: SsQ.Here.holds(own9, h, z1, v), two: SsQ.Here.holds(own9, h, z2, w)) -> SsQ.Here.all(own9, h, Me9.Node.trees(z1, z2), [v, w]):
  match h:
    case Ss.Here{_, _, _, _, _}:
      (one, (two, Unit{}))

def leaf.gives(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most()), +d: Bool, +z: Gc.Tree, +r: Nt.Res, l: An.Leafs(SsQ.Here.state(own9, h), r, Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)})) -> SsQ.Gives(own9, x, Sl.Row.most(), h, z, r):
  (+t, (+v, (reads, (q, (sh, row))))) = l
  %Equal.sym(Gc.Tree, z, A.Row.tree(t, v), Equal.cong(Gc.Tree, Gc.Tree, y => Me9.Tree.one(y), Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}, A.Leaf.tree(A.Row.tree(t, v)), q)) : SsQ.Gives(own9, x, Sl.Row.most(), h, _, r)
  SwQ.reads(own9, x, fine, h, live, room, t, v, sh, row, r, reads)

def leaf.at(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most()), +ds: List<&2, A.Blk>, +f: Flats(own9, x, h, ds), +d: Bool, +z: Gc.Tree, +a: Nat, +s: Nat, +k: Nat, +u: Bool, +e: {k == 0n : Nat}, +r: A.Arr(ds, a, s, k, Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}), -G: @-r: Nt.Res -> Data, f1: @+r: Nt.Res -> An.Leafs(SsQ.Here.state(own9, h), r, Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}) -> G(r)) ->
  G(SsQ.Helper.run(own9, x, Me9.Leaf.steps(x), Sl.Rt.leaf(), [Nt.Wd.arr{a, s, k, u}], h)):
  %Equal.sym(Nat, k, 0n, e) : G(SsQ.Helper.run(own9, x, Me9.Leaf.steps(x), Sl.Rt.leaf(), [Nt.Wd.arr{a, s, _, u}], h))
  f1(An.Leaf.run(Me9.Leaf.steps(x), Nt.Wd.arr{a, s, 0n, u}, SsQ.Here.state(own9, h), Ss.Fix.fs(x)),
    An.leaf.run(Nat.add(10n, Ss.Far(x)), a, s, u, Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}, ds, Ss.Fix.max(x), SsQ.Here.state(own9, h), Ss.Fix.fs(x), Sd.leaf.found(x), flats.most(own9, x, h, ds, f),
      (%Equal.sym(Nt.Wd, Nt.State.flat(SsQ.Here.state(own9, h)), Nt.Mem.get(Sf.Here.mem(h), Nt.Flat.at()), flat.eq(own9, h)) : A.Flat.is(_, ds, Ss.Fix.max(x)); flats.is(own9, x, h, ds, f)), SwQ.roomy(own9, x, fine, h, live, room), Me9.leaf.steps(x), (%e : A.Arr(ds, a, s, _, Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}); r)))

def leaf.in(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most()), +ds: List<&2, A.Blk>, +f: Flats(own9, x, h, ds), +d: Bool, +z: Gc.Tree, +w: Nt.Wd, i: Ah.Flat(Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}, Sf.Here.mem(h), w), -G: @-r: Nt.Res -> Data, f1: @+r: Nt.Res -> An.Leafs(SsQ.Here.state(own9, h), r, Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}) -> G(r)) -> G(SsQ.Helper.run(own9, x, Me9.Leaf.steps(x), Sl.Rt.leaf(), [w], h)):
  (+es, (+a, (+s, (+k, (+u, (e, (di, r))))))) = i
  +q = {(%Ah.dir.of.same(Sf.Here.mem(h), es, ds, di, Ah.dir.in(Sf.Here.mem(h), ds, Ss.Fix.max(x), flats.most(own9, x, h, ds, f), flats.is(own9, x, h, ds, f))) : A.Arr(_, a, s, k, Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}); r) : A.Arr(ds, a, s, k, Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)})}
  %Equal.sym(Nt.Wd, w, Nt.Wd.arr{a, s, k, u}, e) : G(SsQ.Helper.run(own9, x, Me9.Leaf.steps(x), Sl.Rt.leaf(), [_], h))
  leaf.at(own9, x, fine, h, live, room, ds, f, d, z, a, s, k, u, Me9.leaf.zero(k, ds, a, s, d, z, q), q, G, f1)

def leaf.with(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most()), +d: Bool, +z: Gc.Tree, +w: Nt.Wd, i: Ah.Flat(Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}, Sf.Here.mem(h), w), f: Hp.Ex(List<&2, A.Blk>, ds => Flats(own9, x, h, ds)), -G: @-r: Nt.Res -> Data, f1: @+r: Nt.Res -> An.Leafs(SsQ.Here.state(own9, h), r, Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}) -> G(r)) -> G(SsQ.Helper.run(own9, x, Me9.Leaf.steps(x), Sl.Rt.leaf(), [w], h)):
  (+ds, g) = f
  leaf.in(own9, x, fine, h, live, room, ds, g, d, z, w, i, G, f1)

def Taken(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +r: Nt.Res) -> Data:
  Gc.Alt(Ss.Ends.more(Me9.Leaf.steps(x), n, r), SsQ.Gives(own9, x, Sl.Row.most(), h, z, r))

def taken.later(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +r: Nt.Res, +w: Nt.Wd, +k: Ss.Here, live: SsQ.Here.live(own9, x, k), after: SsQ.Here.after(own9, Sl.Row.most(), h, k), holds: SsQ.Here.holds(own9, k, z, w), l: Gt.Later(n, Me9.Leaf.steps(x), r, Nt.Res.ret{w, SsQ.Here.state(own9, k)})) -> Taken(own9, x, h, z, n, r):
  match l:
    case Inl{e}:
      Inr{(w, (k, (e, (live, (after, holds)))))}
    case Inr{m}:
      Inl{m}

def taken(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +ws: List<&2, Nt.Wd>, g: SsQ.Gives(own9, x, Sl.Row.most(), h, z, SsQ.Helper.run(own9, x, Me9.Leaf.steps(x), Sl.Rt.leaf(), ws, h))) -> Taken(own9, x, h, z, n, SsQ.Helper.run(own9, x, n, Sl.Rt.leaf(), ws, h)):
  (+w, (+k, (e, (live, (after, holds))))) = g
  taken.later(own9, x, h, z, n, SsQ.Helper.run(own9, x, n, Sl.Rt.leaf(), ws, h), w, k, live, after, holds, Gt.later(n, Me9.Leaf.steps(x), Nt.Fn.rt{Sl.Rt.leaf()}, ws, SsQ.Here.state(own9, h), Ss.Fix.fs(x), w, SsQ.Here.state(own9, k), e))

def leaf(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most()), +d: Bool, +z: Gc.Tree, +w: Nt.Wd, i: Ah.Flat(Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}, Sf.Here.mem(h), w), +n: Nat) -> Taken(own9, x, h, z, n, SsQ.Helper.run(own9, x, n, Sl.Rt.leaf(), [w], h)):
  taken(own9, x, h, z, n, [w], leaf.with(own9, x, fine, h, live, room, d, z, w, i, flats(own9, x, h, live), r => SsQ.Gives(own9, x, Sl.Row.most(), h, z, r), +r => +l => leaf.gives(own9, x, fine, h, live, room, d, z, r, l)))

def cell.mem(+own9: Ow.Own, h: Ss.Here, +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +w: Nt.Wd, +u: Nt.State, e: {Nt.State.cell(SsQ.Here.state(own9, h), t, ws) == Nt.Made{w, u} : Nt.Made}) -> {Me9.State.mem(u) == Nt.Mem.put(ws, Sf.Here.mem(h), Me9.Here.hp(h)) : List<&2, Nt.Wd>}:
  match h:
    case Ss.Here{+m, Gc.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next}, Hp.Eng{+pages, +max, +oks}, _, _}:
      +n = Nv.Wds.length(ws)
      Me9.cell.if.mem(Nat.is_lt(Nt.Flat.at(), hp) && Nat.is_le(Nat.add(n, hp), Nat.mul(pages, Nt.Page.words())) && Nt.Cell.fits(t, n, ws), t, ws, hp, m, List.append(&2, Nt.Wd, [Nt.Wd.adr{lim}, from, to, Nt.Wd.adr{top}, Nt.Wd.adr{full}, Nt.Wd.adr{end}, next], Ow.us(own9)), pages, max, oks, w, u, e)

def stays.cell(+own9: Ow.Own, +h: Ss.Here, +t: Nt.Cell, +v: List<&2, Nt.Wd>, +few: Gc.Le(Nv.Wds.length(v), Sl.Row.most()), +w: Nt.Wd, +u: Nt.State, c: {Nt.State.cell(SsQ.Here.state(own9, h), t, v) == Nt.Made{w, u} : Nt.Made}) -> Me9.Stays(h, Nt.Res.ret{w, u}):
  +a = Nat.add(8n, Me9.Here.hp(h))
  %Equal.sym(List<&2, Nt.Wd>, Me9.State.mem(u), Nt.Mem.put(v, Sf.Here.mem(h), Me9.Here.hp(h)), cell.mem(own9, h, t, v, w, u, c)) : {Hp.Mem.words(Nms.n16(), _, a) == Hp.Mem.words(Nms.n16(), Sf.Here.mem(h), a) : List<&2, Nt.Wd>}
  M.put.high(v, Nms.n16(), Sf.Here.mem(h), Me9.Here.hp(h), a, Sw.le.right(Nv.Wds.length(v), Sl.Row.most(), Me9.Here.hp(h), few))

def stays.self(+own9: Ow.Own, h: Ss.Here, +w: Nt.Wd) -> Me9.Stays(h, Nt.Res.ret{w, SsQ.Here.state(own9, h)}):
  match h:
    case Ss.Here{+m, Gc.Regs{_, _, _, _, _, _, _, _}, Hp.Eng{_, _, _}, _, _}:
      {==}

def stays.reads(+own9: Ow.Own, +h: Ss.Here, t: A.Sh, +v: List<&2, Nt.Wd>, sh: A.Sh.fine(t), row: A.Row.is(A.Sh.r(t), v), +o: Nt.Res, r: Ace.Reads(t, v, SsQ.Here.state(own9, h), o)) -> Me9.Stays(h, o):
  match t row r:
    case A.Sh{_, _, False{}} _ e:
      %Equal.sym(Nt.Res, o, Nt.Res.ret{A.Row.head(v), SsQ.Here.state(own9, h)}, e) : Me9.Stays(h, _)
      stays.self(own9, h, A.Row.head(v))
    case A.Sh{+k, +n, True{}} Tuple{+len, _} Tuple{+w, Tuple{+u, Tuple{c, er}}}:
      +hi = L.snd(Gc.Le(1n, n), Gc.Le(n, Sl.Row.most()), Sw.row.shape(k, n, sh))
      %Equal.sym(Nt.Res, o, Nt.Res.ret{w, u}, er) : Me9.Stays(h, _)
      stays.cell(own9, h, Nt.Cell.ctor{k, n}, v, (%Equal.sym(Nat, Nv.Wds.length(v), n, len) : Gc.Le(_, Sl.Row.most()); hi), w, u, c)

def stays.leaf(+own9: Ow.Own, +h: Ss.Here, +r: Nt.Res, -z: Gc.Tree, l: An.Leafs(SsQ.Here.state(own9, h), r, z)) -> Me9.Stays(h, r):
  (+t, (+v, (reads, (q, (sh, row))))) = l
  stays.reads(own9, h, t, v, sh, row, r, reads)

def Clear(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +r: Nt.Res) -> Data:
  Gc.And(SsQ.Gives(own9, x, Sl.Row.most(), h, z, r), Me9.Stays(h, r))

def clear.later(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +r: Nt.Res, +w: Nt.Wd, +k: Ss.Here, live: SsQ.Here.live(own9, x, k), after: SsQ.Here.after(own9, Sl.Row.most(), h, k), holds: SsQ.Here.holds(own9, k, z, w), stays: Me9.Stays(h, Nt.Res.ret{w, SsQ.Here.state(own9, k)}), l: Gt.Later(n, Me9.Leaf.steps(x), r, Nt.Res.ret{w, SsQ.Here.state(own9, k)})) -> Gc.Alt(Ss.Ends.more(Me9.Leaf.steps(x), n, r), Clear(own9, x, h, z, r)):
  match l:
    case Inl{+e}:
      Inr{((w, (k, (e, (live, (after, holds))))), (%Equal.sym(Nt.Res, r, Nt.Res.ret{w, SsQ.Here.state(own9, k)}, e) : Me9.Stays(h, _); stays))}
    case Inr{m}:
      Inl{m}

def clear.of(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +ws: List<&2, Nt.Wd>, c: Clear(own9, x, h, z, SsQ.Helper.run(own9, x, Me9.Leaf.steps(x), Sl.Rt.leaf(), ws, h))) -> Gc.Alt(Ss.Ends.more(Me9.Leaf.steps(x), n, SsQ.Helper.run(own9, x, n, Sl.Rt.leaf(), ws, h)), Clear(own9, x, h, z, SsQ.Helper.run(own9, x, n, Sl.Rt.leaf(), ws, h))):
  (g, stays) = c
  (+w, (+k, (+e, (live, (after, holds))))) = g
  clear.later(own9, x, h, z, n, SsQ.Helper.run(own9, x, n, Sl.Rt.leaf(), ws, h), w, k, live, after, holds, (%e : Me9.Stays(h, _); stays), Gt.later(n, Me9.Leaf.steps(x), Nt.Fn.rt{Sl.Rt.leaf()}, ws, SsQ.Here.state(own9, h), Ss.Fix.fs(x), w, SsQ.Here.state(own9, k), e))

def leaf.clear(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most()), +d: Bool, +z: Gc.Tree, +w: Nt.Wd, i: Ah.Flat(Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}, Sf.Here.mem(h), w), +n: Nat) -> Gc.Alt(Ss.Ends.more(Me9.Leaf.steps(x), n, SsQ.Helper.run(own9, x, n, Sl.Rt.leaf(), [w], h)), Clear(own9, x, h, z, SsQ.Helper.run(own9, x, n, Sl.Rt.leaf(), [w], h))):
  clear.of(own9, x, h, z, n, [w], leaf.with(own9, x, fine, h, live, room, d, z, w, i, flats(own9, x, h, live), r => Clear(own9, x, h, z, r), +r => +l => (leaf.gives(own9, x, fine, h, live, room, d, z, r, l), stays.leaf(own9, h, r, Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}, l))))
