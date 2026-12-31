# sim_node.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ./own_sim_spec.bend as SsQ0
import ../../../../../Compiler/Select/proofs/own/sim_node.bend as Me0
import ./plain_gc_steps.bend as Gt0
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Select/proofs/sim_node.bend as Me9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ./plain_arr_join.bend as Aj0
import ../../../../../Compiler/Runtime/proofs/gc_new.bend as Gn
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../../Compiler/Select/proofs/own/sim_heap.bend as ShQ
import ./own_sim_heap.bend as ShQ0
import ../../../../../Compiler/Runtime/proofs/arr_join.bend as Aj
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Compiler/Select/proofs/own/sim_flat.bend as SfQ
import ./plain_arr_node.bend as An0
import ../../../../../Compiler/Runtime/proofs/arr_dir.bend as Ad
import ../../../../../Compiler/Select/proofs/sim_flat.bend as Sf
import ./own_sim_row.bend as SwQ0
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/sim_funs.bend as Sd
import ../../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../../Shared/proofs/nums.bend as Nms
import ../../../../../Compiler/Select/proofs/sim_row.bend as Sw
import ./plain_arr_cell.bend as Ace0
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L

def ends(+own9: Ow.Own, +x: Ss.Fix, +a: Nat, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +u: Nat, +ws: List<&2, Nt.Wd>, g: SsQ.Gives(own9, x, a, h, z, SsQ0.Helper.run(own9, x, Me9.Enough(x), u, ws, h))) -> Me0.Ends(own9, x, a, h, z, n, SsQ0.Helper.run(own9, x, n, u, ws, h)):
  (+w, (+k, (e, (live, (after, holds))))) = g
  Me0.ends.of(own9, x, a, h, z, n, SsQ0.Helper.run(own9, x, n, u, ws, h), w, k, live, after, holds, Gt0.later(own9, n, Me9.Enough(x), Nt.Fn.rt{u}, ws, SsQ.Here.state(own9, h), Ss.Fix.fs(x), w, SsQ.Here.state(own9, k), e))

def space.regs(+own9: Ow.Own, +m: List<&2, Nt.Wd>, r: Gc.Regs, +g: Hp.Eng, +t: Nt.Cell, +ws: List<&2, Nt.Wd>, h: {Gn.Cell.test(r, g, t, ws) == True{} : Bool}, ok: {Gv9.Puts.ok(own9, Gc.Regs.hp(r), Nv.Wds.length(ws)) == True{} : Bool}) -> Aj0.Space(own9, Ow.state(own9, m, r, g), t, ws):
  match r:
    case Gc.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next}:
      (hp, (List.append(&2, Nt.Wd, [Nt.Wd.adr{lim}, from, to, Nt.Wd.adr{top}, Nt.Wd.adr{full}, Nt.Wd.adr{end}, next], Ow.us(own9)), ({==}, (h, ok))))

def space.each(+own9: Ow.Own, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ow.Live(own9, y, q, max, r, g, new, old),
  +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +zs: Gc.Tree, +shape: Hp.Cell.shape(t, ws), +room: Gc.Le(Nat.add(Nv.Wds.length(ws), Gc.Regs.hp(r)), Hp.Regs.most(y, r)), h: Ow.Holds.each(own9, zs, m, new, old, ws)) -> Aj0.Space(own9, Ow.state(own9, m, r, g), t, ws):
  match h:
    case Inl{p}:
      space.regs(own9, m, r, g, t, ws, Ow.cell.test(own9, y, fine, q, max, m, r, g, new, old, live, t, ws, zs, p, shape, room), Gv9.room(own9, y, q, max, r, g, new, old, live, Nv.Wds.length(ws), room))
    case Inr{Tuple{+ds, Tuple{_, Tuple{+ys, Tuple{_, p}}}}}:
      space.regs(own9, m, r, g, t, ws, Ow.cell.test(own9, y, fine, q, max, m, r, g, new, old, live, t, ws, ys, p, shape, room), Gv9.room(own9, y, q, max, r, g, new, old, live, Nv.Wds.length(ws), room))

def space(+own9: Ow.Own, x: Ss.Fix, fine: SsQ.Fix.fine(own9, x), h: Ss.Here, live: SsQ.Here.live(own9, x, h), +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +zs: Gc.Tree, +holds: SsQ.Here.all(own9, h, zs, ws), +shape: Hp.Cell.shape(t, ws), +room: Ss.Here.room(h, Nv.Wds.length(ws))) -> Aj0.Space(own9, SsQ.Here.state(own9, h), t, ws):
  match x fine h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old}:
      space.each(own9, y, layout, q, max, m, r, g, new, old, ShQ.live.out(own9, y, q, max, st, ps, m, r, g, new, old, live), t, ws, zs, shape, Sh.cell.most(y, r, Nv.Wds.length(ws), room), Ow.all.each(own9, zs, m, new, old, ws, holds))

def cell.gives(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +k: Ss.Here, +v: Nt.Wd, +w: Nt.Wd, +z1: Gc.Tree, +z2: Gc.Tree, +r: Nt.Res, +a: Nt.Wd, +u: Nt.State, after: SsQ.Here.after(own9, 0n, h, k), +c: {Gv9.State.cell(own9, SsQ.Here.state(own9, k), Aj.Node(), [v, w]) == Nt.Made{a, u} : Nt.Made}, er: {r == Nt.Res.ret{a, u} : Nt.Res},
  m: ShQ0.Made.here(own9, x, k, Aj.Node(), [v, w], Me9.Node.trees(z1, z2))) -> Me0.Made(own9, x, h, v, w, z1, z2, r):
  (+b, (+i, (d, (live, (more, holds))))) = m
  +e = {Equal.trans(Nt.Made, Nt.Made{a, u}, Gv9.State.cell(own9, SsQ.Here.state(own9, k), Aj.Node(), [v, w]), Nt.Made{b, SsQ.Here.state(own9, i)}, Equal.sym(Nt.Made, Gv9.State.cell(own9, SsQ.Here.state(own9, k), Aj.Node(), [v, w]), Nt.Made{a, u}, c), d) : {Nt.Made{a, u} == Nt.Made{b, SsQ.Here.state(own9, i)} : Nt.Made}}
  (b, (i, (Equal.trans(Nt.Res, r, Nt.Res.ret{a, u}, Nt.Res.ret{b, SsQ.Here.state(own9, i)}, er, Equal.cong(Nt.Made, Nt.Res, q => Nt.Res.ret{Me9.made.wd(q), Me9.made.state(q)}, Nt.Made{a, u}, Nt.Made{b, SsQ.Here.state(own9, i)}, e)),
    (live, (Me0.after.more(own9, 2n, h, k, i, after, more), holds)))))

def noded(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +t: Nt.State, +ds: List<&2, A.Blk>, +v: Nt.Wd, +w: Nt.Wd, +z1: Gc.Tree, +z2: Gc.Tree, +r: Nt.Res, +room: Ss.Here.room(h, 2n), +holds: SsQ.Here.all(own9, h, Me9.Node.trees(z1, z2), [v, w]), a: SfQ.After(own9, x, h, t, ds), n: Aj0.Noded(own9, t, v, w, r)) -> Me0.Made(own9, x, h, v, w, z1, z2, r):
  (+k, (et, (+live, (+after, _)))) = a
  (+b, (+u, (c, er))) = n
  cell.gives(own9, x, h, k, v, w, z1, z2, r, b, u, after, (%et : {Gv9.State.cell(own9, _, Aj.Node(), [v, w]) == Nt.Made{b, u} : Nt.Made}; c), er,
    ShQ0.cell(own9, x, fine, k, live, Aj.Node(), [v, w], Me9.Node.trees(z1, z2), ShQ.keep.all(own9, 0n, h, k, after, Me9.Node.trees(z1, z2), [v, w], holds), Unit{}, ({==}, ({==}, {==})), ShQ.room.after(own9, 0n, h, k, after, 2n, room)))

def joins(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +ds: List<&2, A.Blk>, +v: Nt.Wd, +w: Nt.Wd, +z1: Gc.Tree, +z2: Gc.Tree, +r: Nt.Res, +isf: A.Flat.is(Nt.Mem.get(Sf.Here.mem(h), Nt.Flat.at()), ds, Ss.Fix.max(x)), +most: Gc.Le(Ss.Fix.max(x), U32.to_nat(Gc.Pages.most())), +room: Ss.Here.room(h, 2n), +holds: SsQ.Here.all(own9, h, Me9.Node.trees(z1, z2), [v, w]),
  n: An0.Nodes(own9, ds, Ss.Fix.max(x), SsQ.Here.state(own9, h), r, v, w, Me9.Node.tree(v, w, z1, z2))) -> Me0.Made(own9, x, h, v, w, z1, z2, r):
  match n:
    case Tuple{_, Inl{Tuple{+t, Tuple{mv, Tuple{to, noded0}}}}}:
      noded(own9, x, fine, h, t, ds, v, w, z1, z2, r, room, holds, SfQ.goes(own9, x, fine, h, live, t, ds, ds, isf, most, mv, to, Ad.after.refl(ds)), noded0)
    case Tuple{+j, Inr{Tuple{+a, Tuple{+t, Tuple{+xs, Tuple{er, Tuple{mv, Tuple{to, Tuple{more, arr}}}}}}}}}:
      Me0.arr.gives(own9, x, h, t, xs, Me9.Node.tree(v, w, z1, z2), r, a, j, er, arr, SfQ.goes(own9, x, fine, h, live, t, ds, xs, isf, most, mv, to, more))

def leaf.gives(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most()), +d: Bool, +z: Gc.Tree, +r: Nt.Res, l: An0.Leafs(own9, SsQ.Here.state(own9, h), r, Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)})) -> SsQ.Gives(own9, x, Sl.Row.most(), h, z, r):
  (+t, (+v, (reads, (q, (sh, row))))) = l
  %Equal.sym(Gc.Tree, z, A.Row.tree(t, v), Equal.cong(Gc.Tree, Gc.Tree, y => Me9.Tree.one(y), Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}, A.Leaf.tree(A.Row.tree(t, v)), q)) : SsQ.Gives(own9, x, Sl.Row.most(), h, _, r)
  SwQ0.reads(own9, x, fine, h, live, room, t, v, sh, row, r, reads)

def leaf.at(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most()), +ds: List<&2, A.Blk>, +f: Me0.Flats(own9, x, h, ds), +d: Bool, +z: Gc.Tree, +a: Nat, +s: Nat, +k: Nat, +u: Bool, +e: {k == 0n : Nat}, +r: A.Arr(ds, a, s, k, Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}), -G: @-r: Nt.Res -> Data, f1: @+r: Nt.Res -> An0.Leafs(own9, SsQ.Here.state(own9, h), r, Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}) -> G(r)) ->
  G(SsQ0.Helper.run(own9, x, Me9.Leaf.steps(x), Sl.Rt.leaf(), [Nt.Wd.arr{a, s, k, u}], h)):
  %Equal.sym(Nat, k, 0n, e) : G(SsQ0.Helper.run(own9, x, Me9.Leaf.steps(x), Sl.Rt.leaf(), [Nt.Wd.arr{a, s, _, u}], h))
  f1(An0.Leaf.run(own9, Me9.Leaf.steps(x), Nt.Wd.arr{a, s, 0n, u}, SsQ.Here.state(own9, h), Ss.Fix.fs(x)),
    An0.leaf.run(own9, Nat.add(10n, Ss.Far(x)), a, s, u, Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}, ds, Ss.Fix.max(x), SsQ.Here.state(own9, h), Ss.Fix.fs(x), Sd.leaf.found(x), Me0.flats.most(own9, x, h, ds, f),
      (%Equal.sym(Nt.Wd, Nt.State.flat(SsQ.Here.state(own9, h)), Nt.Mem.get(Sf.Here.mem(h), Nt.Flat.at()), Me0.flat.eq(own9, h)) : A.Flat.is(_, ds, Ss.Fix.max(x)); Me0.flats.is(own9, x, h, ds, f)), SwQ0.roomy(own9, x, fine, h, live, room), Me9.leaf.steps(x), (%e : A.Arr(ds, a, s, _, Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}); r)))

def leaf.in(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most()), +ds: List<&2, A.Blk>, +f: Me0.Flats(own9, x, h, ds), +d: Bool, +z: Gc.Tree, +w: Nt.Wd, i: Ah.Flat(Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}, Sf.Here.mem(h), w), -G: @-r: Nt.Res -> Data, f1: @+r: Nt.Res -> An0.Leafs(own9, SsQ.Here.state(own9, h), r, Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}) -> G(r)) -> G(SsQ0.Helper.run(own9, x, Me9.Leaf.steps(x), Sl.Rt.leaf(), [w], h)):
  (+es, (+a, (+s, (+k, (+u, (e, (di, r))))))) = i
  +q = {(%Ah.dir.of.same(Sf.Here.mem(h), es, ds, di, Ah.dir.in(Sf.Here.mem(h), ds, Ss.Fix.max(x), Me0.flats.most(own9, x, h, ds, f), Me0.flats.is(own9, x, h, ds, f))) : A.Arr(_, a, s, k, Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}); r) : A.Arr(ds, a, s, k, Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)})}
  %Equal.sym(Nt.Wd, w, Nt.Wd.arr{a, s, k, u}, e) : G(SsQ0.Helper.run(own9, x, Me9.Leaf.steps(x), Sl.Rt.leaf(), [_], h))
  leaf.at(own9, x, fine, h, live, room, ds, f, d, z, a, s, k, u, Me9.leaf.zero(k, ds, a, s, d, z, q), q, G, f1)

def leaf.with(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most()), +d: Bool, +z: Gc.Tree, +w: Nt.Wd, i: Ah.Flat(Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}, Sf.Here.mem(h), w), f: Hp.Ex(List<&2, A.Blk>, ds => Me0.Flats(own9, x, h, ds)), -G: @-r: Nt.Res -> Data, f1: @+r: Nt.Res -> An0.Leafs(own9, SsQ.Here.state(own9, h), r, Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}) -> G(r)) -> G(SsQ0.Helper.run(own9, x, Me9.Leaf.steps(x), Sl.Rt.leaf(), [w], h)):
  (+ds, g) = f
  leaf.in(own9, x, fine, h, live, room, ds, g, d, z, w, i, G, f1)

def taken(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +ws: List<&2, Nt.Wd>, g: SsQ.Gives(own9, x, Sl.Row.most(), h, z, SsQ0.Helper.run(own9, x, Me9.Leaf.steps(x), Sl.Rt.leaf(), ws, h))) -> Me0.Taken(own9, x, h, z, n, SsQ0.Helper.run(own9, x, n, Sl.Rt.leaf(), ws, h)):
  (+w, (+k, (e, (live, (after, holds))))) = g
  Me0.taken.later(own9, x, h, z, n, SsQ0.Helper.run(own9, x, n, Sl.Rt.leaf(), ws, h), w, k, live, after, holds, Gt0.later(own9, n, Me9.Leaf.steps(x), Nt.Fn.rt{Sl.Rt.leaf()}, ws, SsQ.Here.state(own9, h), Ss.Fix.fs(x), w, SsQ.Here.state(own9, k), e))

def leaf(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most()), +d: Bool, +z: Gc.Tree, +w: Nt.Wd, i: Ah.Flat(Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}, Sf.Here.mem(h), w), +n: Nat) -> Me0.Taken(own9, x, h, z, n, SsQ0.Helper.run(own9, x, n, Sl.Rt.leaf(), [w], h)):
  taken(own9, x, h, z, n, [w], leaf.with(own9, x, fine, h, live, room, d, z, w, i, Me0.flats(own9, x, h, live), r => SsQ.Gives(own9, x, Sl.Row.most(), h, z, r), +r => +l => leaf.gives(own9, x, fine, h, live, room, d, z, r, l)))

def cell.mem(+own9: Ow.Own, h: Ss.Here, +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +w: Nt.Wd, +u: Nt.State, e: {Gv9.State.cell(own9, SsQ.Here.state(own9, h), t, ws) == Nt.Made{w, u} : Nt.Made}) -> {Me9.State.mem(u) == Nt.Mem.put(ws, Sf.Here.mem(h), Me9.Here.hp(h)) : List<&2, Nt.Wd>}:
  match h:
    case Ss.Here{+m, Gc.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next}, Hp.Eng{+pages, +max, +oks}, _, _}:
      +n = Nv.Wds.length(ws)
      Me9.cell.if.mem(Nat.is_lt(Nt.Flat.at(), hp) && Nat.is_le(Nat.add(n, hp), Nat.mul(pages, Nt.Page.words())) && Nt.Cell.fits(t, n, ws), t, ws, hp, m, List.append(&2, Nt.Wd, [Nt.Wd.adr{lim}, from, to, Nt.Wd.adr{top}, Nt.Wd.adr{full}, Nt.Wd.adr{end}, next], Ow.us(own9)), pages, max, oks, w, u, Gv9.cell.plain(own9, Ow.state(own9, m, Gc.Regs{hp, lim, from, to, top, full, end, next}, Hp.Eng{pages, max, oks}), t, ws, w, u, e))

def stays.cell(+own9: Ow.Own, +h: Ss.Here, +t: Nt.Cell, +v: List<&2, Nt.Wd>, +few: Gc.Le(Nv.Wds.length(v), Sl.Row.most()), +w: Nt.Wd, +u: Nt.State, c: {Gv9.State.cell(own9, SsQ.Here.state(own9, h), t, v) == Nt.Made{w, u} : Nt.Made}) -> Me9.Stays(h, Nt.Res.ret{w, u}):
  +a = Nat.add(8n, Me9.Here.hp(h))
  %Equal.sym(List<&2, Nt.Wd>, Me9.State.mem(u), Nt.Mem.put(v, Sf.Here.mem(h), Me9.Here.hp(h)), cell.mem(own9, h, t, v, w, u, c)) : {Hp.Mem.words(Nms.n16(), _, a) == Hp.Mem.words(Nms.n16(), Sf.Here.mem(h), a) : List<&2, Nt.Wd>}
  M.put.high(v, Nms.n16(), Sf.Here.mem(h), Me9.Here.hp(h), a, Sw.le.right(Nv.Wds.length(v), Sl.Row.most(), Me9.Here.hp(h), few))

def stays.reads(+own9: Ow.Own, +h: Ss.Here, t: A.Sh, +v: List<&2, Nt.Wd>, sh: A.Sh.fine(t), row: A.Row.is(A.Sh.r(t), v), +o: Nt.Res, r: Ace0.Reads(own9, t, v, SsQ.Here.state(own9, h), o)) -> Me9.Stays(h, o):
  match t row r:
    case A.Sh{_, _, False{}} _ e:
      %Equal.sym(Nt.Res, o, Nt.Res.ret{A.Row.head(v), SsQ.Here.state(own9, h)}, e) : Me9.Stays(h, _)
      Me0.stays.self(own9, h, A.Row.head(v))
    case A.Sh{+k, +n, True{}} Tuple{+len, _} Tuple{+w, Tuple{+u, Tuple{c, er}}}:
      +hi = L.snd(Gc.Le(1n, n), Gc.Le(n, Sl.Row.most()), Sw.row.shape(k, n, sh))
      %Equal.sym(Nt.Res, o, Nt.Res.ret{w, u}, er) : Me9.Stays(h, _)
      stays.cell(own9, h, Nt.Cell.ctor{k, n}, v, (%Equal.sym(Nat, Nv.Wds.length(v), n, len) : Gc.Le(_, Sl.Row.most()); hi), w, u, c)

def stays.leaf(+own9: Ow.Own, +h: Ss.Here, +r: Nt.Res, -z: Gc.Tree, l: An0.Leafs(own9, SsQ.Here.state(own9, h), r, z)) -> Me9.Stays(h, r):
  (+t, (+v, (reads, (q, (sh, row))))) = l
  stays.reads(own9, h, t, v, sh, row, r, reads)

def clear.of(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +z: Gc.Tree, +n: Nat, +ws: List<&2, Nt.Wd>, c: Me0.Clear(own9, x, h, z, SsQ0.Helper.run(own9, x, Me9.Leaf.steps(x), Sl.Rt.leaf(), ws, h))) -> Gc.Alt(Ss.Ends.more(Me9.Leaf.steps(x), n, SsQ0.Helper.run(own9, x, n, Sl.Rt.leaf(), ws, h)), Me0.Clear(own9, x, h, z, SsQ0.Helper.run(own9, x, n, Sl.Rt.leaf(), ws, h))):
  (g, stays) = c
  (+w, (+k, (+e, (live, (after, holds))))) = g
  Me0.clear.later(own9, x, h, z, n, SsQ0.Helper.run(own9, x, n, Sl.Rt.leaf(), ws, h), w, k, live, after, holds, (%e : Me9.Stays(h, _); stays), Gt0.later(own9, n, Me9.Leaf.steps(x), Nt.Fn.rt{Sl.Rt.leaf()}, ws, SsQ.Here.state(own9, h), Ss.Fix.fs(x), w, SsQ.Here.state(own9, k), e))

def leaf.clear(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most()), +d: Bool, +z: Gc.Tree, +w: Nt.Wd, i: Ah.Flat(Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}, Sf.Here.mem(h), w), +n: Nat) -> Gc.Alt(Ss.Ends.more(Me9.Leaf.steps(x), n, SsQ0.Helper.run(own9, x, n, Sl.Rt.leaf(), [w], h)), Me0.Clear(own9, x, h, z, SsQ0.Helper.run(own9, x, n, Sl.Rt.leaf(), [w], h))):
  clear.of(own9, x, h, z, n, [w], leaf.with(own9, x, fine, h, live, room, d, z, w, i, Me0.flats(own9, x, h, live), r => Me0.Clear(own9, x, h, z, r), +r => +l => (leaf.gives(own9, x, fine, h, live, room, d, z, r, l), stays.leaf(own9, h, r, Gc.Tree.cell{Me9.Leaf(), d, Me9.One(z)}, l))))
