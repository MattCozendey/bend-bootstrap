# arr_hold.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_gc_heap.bend as HpTz
import ../../../../../Compiler/Runtime/proofs/arr_hold.bend as MeTz
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Native/proofs/view.bend as Nv
import ./told_gc_write.bend as GwrTz
import ../../../../../Compiler/Runtime/proofs/gc_cells.bend as Gce
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_mem.bend as Mm

def load.item(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: HpTz.Live(y, q, max, r, g, new, old),
  +t: Nt.Cell, +d: Bool, +ys: Sp.Tree, +w: Nt.Wd, +p: Sp.Holds(Sp.Tree.cell{t, d, ys}, m, new, old, w), +i: Nat, +x: Sp.Tree, +ds: List<&2, A.Blk>, dir: MeTz.Dir.of(m, ds), it: MeTz.Item(ds, ys, i, x)) -> MeTz.Loaded(Nt.Mem.load(m, Hp.Eng.pages(g), w, i), t, x, m, new, old):
  (+z, (+at, rep)) = it
  MeTz.loaded.of(Nt.Mem.load(m, Hp.Eng.pages(g), w, i), t, ds, x, z, m, new, old, dir, rep,
    MeTz.ex.of(Nt.Wd, v => Sp.And({Nt.Mem.load(m, Hp.Eng.pages(g), w, i) == Some{v} : Maybe<&2, Nt.Wd>}, Sp.Alt(Sp.Holds(z, m, new, old, v), Sp.And({t == Nt.Cell.frame{} : Nt.Cell}, {z == Sp.Tree.leaf{v} : Sp.Tree}))),
      HpTz.load(y, fine, q, max, m, r, g, new, old, live, t, d, ys, w, p, i, z, at)))

def load.raw(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: HpTz.Live(y, q, max, r, g, new, old),
  +t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +w: Nt.Wd, +p: Sp.Holds(Sp.Tree.cell{t, d, xs}, m, new, old, w), +i: Nat, +x: Sp.Tree, +at: {Hp.Tree.at(xs, i) == Some{x} : Maybe<&2, Sp.Tree>}) -> MeTz.Loaded(Nt.Mem.load(m, Hp.Eng.pages(g), w, i), t, x, m, new, old):
  MeTz.loaded.raw(Nt.Mem.load(m, Hp.Eng.pages(g), w, i), t, x, m, new, old,
    MeTz.ex.of(Nt.Wd, v => Sp.And({Nt.Mem.load(m, Hp.Eng.pages(g), w, i) == Some{v} : Maybe<&2, Nt.Wd>}, Sp.Alt(Sp.Holds(x, m, new, old, v), Sp.And({t == Nt.Cell.frame{} : Nt.Cell}, {x == Sp.Tree.leaf{v} : Sp.Tree}))),
      HpTz.load(y, fine, q, max, m, r, g, new, old, live, t, d, xs, w, p, i, x, at)))

def load(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: HpTz.Live(y, q, max, r, g, new, old),
  +t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +w: Nt.Wd, h: MeTz.Cell(t, d, xs, m, new, old, w), +i: Nat, +x: Sp.Tree, +at: {Hp.Tree.at(xs, i) == Some{x} : Maybe<&2, Sp.Tree>}) -> MeTz.Loaded(Nt.Mem.load(m, Hp.Eng.pages(g), w, i), t, x, m, new, old):
  match h:
    case Inl{p}:
      load.raw(y, fine, q, max, m, r, g, new, old, live, t, d, xs, w, p, i, x, at)
    case Inr{Tuple{+ds, Tuple{dir, Tuple{+ys, Tuple{rep, p}}}}}:
      load.item(y, fine, q, max, m, r, g, new, old, live, t, d, ys, w, p, i, x, ds, dir, MeTz.rep.item(ds, xs, ys, i, x, at, rep))

def Cell.made(+y: Rt.Layout, +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +xs: Sp.Tree) -> Data:
  +a = Sp.Regs.hp(r)
  +n = Nv.Wds.length(ws)
  +small = Hp.Regs.is_small(y, r)
  +new2 = Hp.New.add(small, Sp.Spot{a, n}, new)
  +old2 = Hp.Old.add(small, Sp.Spot{a, n}, old)
  +m2 = Nt.Mem.put(ws, m, a)
  +r2 = Hp.Regs.at(r, Nat.add(n, a))
  +d = Nt.Cell.is_data(t, ws)
  Sp.And({Nt.State.cell(Hp.State.of(m, r, g), t, ws) == Nt.Made{Nt.Wd.ptr{t, d, a, True{}}, Hp.State.of(m2, r2, g)} : Nt.Made},
    Sp.And(HpTz.Live(y, q, max, r2, g, new2, old2), Sp.And(MeTz.Keeps(m, new, old, m2, new2, old2),
      MeTz.Holds(Sp.Tree.cell{t, d, xs}, m2, new2, old2, Nt.Wd.ptr{t, d, a, True{}}))))

def low.hp(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: HpTz.Live(y, q, max, r, g, new, old)) -> Sp.Le(4n, Sp.Regs.hp(r)):
  Gce.low.of(y, fine, r, new, old, GwrTz.live.fit(y, q, max, r, g, new, old, live))

def cell.back(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: HpTz.Live(y, q, max, r, g, new, old), +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +xs: Sp.Tree, +ys: Sp.Tree,
  h: HpTz.Cell.made(y, q, max, m, r, g, new, old, t, ws, ys), f: Sp.Holds(Sp.Tree.cell{t, Nt.Cell.is_data(t, ws), ys}, Nt.Mem.put(ws, m, Sp.Regs.hp(r)), Hp.New.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), Nv.Wds.length(ws)}, new), Hp.Old.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), Nv.Wds.length(ws)}, old), Nt.Wd.ptr{t, Nt.Cell.is_data(t, ws), Sp.Regs.hp(r), True{}}) ->
    MeTz.Holds(Sp.Tree.cell{t, Nt.Cell.is_data(t, ws), xs}, Nt.Mem.put(ws, m, Sp.Regs.hp(r)), Hp.New.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), Nv.Wds.length(ws)}, new), Hp.Old.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), Nv.Wds.length(ws)}, old), Nt.Wd.ptr{t, Nt.Cell.is_data(t, ws), Sp.Regs.hp(r), True{}})) ->
  Cell.made(y, q, max, m, r, g, new, old, t, ws, xs):
  (e, (l, (k, p))) = h
  (e, (l, ((k, MeTz.grows.put(ws, m, Sp.Regs.hp(r), low.hp(y, fine, q, max, r, g, new, old, live))), f(p))))

def dir.put(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: HpTz.Live(y, q, max, r, g, new, old), +ws: List<&2, Nt.Wd>, +ds: List<&2, A.Blk>, dir: MeTz.Dir.of(m, ds)) -> MeTz.Dir.of(Nt.Mem.put(ws, m, Sp.Regs.hp(r)), ds):
  MeTz.dir.of.move(m, Nt.Mem.put(ws, m, Sp.Regs.hp(r)), ds, Mm.get.low(ws, m, Sp.Regs.hp(r), Nt.Flat.at(), K.le.trans(2n, 4n, Sp.Regs.hp(r), {==}, low.hp(y, fine, q, max, r, g, new, old, live))), dir)

def cell.raw(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: HpTz.Live(y, q, max, r, g, new, old), +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +xs: Sp.Tree,
  +h: Sp.Holds.all(xs, m, new, old, ws), +shape: Hp.Cell.shape(t, ws), +room: Sp.Le(Nat.add(Nv.Wds.length(ws), Sp.Regs.hp(r)), Hp.Regs.most(y, r))) -> HpTz.Cell.made(y, q, max, m, r, g, new, old, t, ws, xs):
  HpTz.cell(y, fine, q, max, m, r, g, new, old, live, t, ws, xs, h, shape, room)

def cell.each(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: HpTz.Live(y, q, max, r, g, new, old), +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +xs: Sp.Tree,
  +shape: Hp.Cell.shape(t, ws), +room: Sp.Le(Nat.add(Nv.Wds.length(ws), Sp.Regs.hp(r)), Hp.Regs.most(y, r)), h: MeTz.Holds.each(xs, m, new, old, ws)) -> Cell.made(y, q, max, m, r, g, new, old, t, ws, xs):
  match h:
    case Inl{p}:
      cell.back(y, fine, q, max, m, r, g, new, old, live, t, ws, xs, xs, cell.raw(y, fine, q, max, m, r, g, new, old, live, t, ws, xs, p, shape, room), u => Inl{u})
    case Inr{Tuple{+ds, Tuple{+dir, Tuple{+ys, Tuple{rep, p}}}}}:
      cell.back(y, fine, q, max, m, r, g, new, old, live, t, ws, xs, ys, cell.raw(y, fine, q, max, m, r, g, new, old, live, t, ws, ys, p, shape, room),
        u => Inr{(ds, (dir.put(y, fine, q, max, m, r, g, new, old, live, ws, ds, dir), (Sp.Tree.cell{t, Nt.Cell.is_data(t, ws), ys}, (MeTz.rep.cell(ds, t, Nt.Cell.is_data(t, ws), xs, ys, rep), u))))})

def cell(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: HpTz.Live(y, q, max, r, g, new, old), +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +xs: Sp.Tree,
  h: MeTz.Holds.all(xs, m, new, old, ws), +shape: Hp.Cell.shape(t, ws), +room: Sp.Le(Nat.add(Nv.Wds.length(ws), Sp.Regs.hp(r)), Hp.Regs.most(y, r))) -> Cell.made(y, q, max, m, r, g, new, old, t, ws, xs):
  cell.each(y, fine, q, max, m, r, g, new, old, live, t, ws, xs, shape, room, MeTz.all.each(xs, m, new, old, ws, h))

def up.raw(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: HpTz.Live(y, q, max, r, g, new, old), +t: Nt.Cell, +d: Bool, +ub: Bool, +ys: Sp.Tree, +k: Nat, +c: {Sp.Tree.count(ys) == k : Nat},
  +size: {Nt.Op.size.of(t, Nt.Mem.get(m, Sp.Regs.hp(r))) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}, +some: Sp.Le(1n, k), +h: Sp.Holds.list(ys, m, new, old, Sp.Regs.hp(r))) ->
  Sp.Holds(Sp.Tree.cell{t, d, ys}, m, Hp.New.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), k}, new), Hp.Old.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), k}, old), Nt.Wd.ptr{t, d, Sp.Regs.hp(r), ub}):
  %c : Sp.Holds(Sp.Tree.cell{t, d, ys}, m, Hp.New.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), _}, new), Hp.Old.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), _}, old), Nt.Wd.ptr{t, d, Sp.Regs.hp(r), ub})
  HpTz.up.holds(y, fine, q, max, m, r, g, new, old, live, t, d, ys, h, (%Equal.sym(Nat, Sp.Tree.count(ys), k, c) : {Nt.Op.size.of(t, Nt.Mem.get(m, Sp.Regs.hp(r))) == Some{Nt.Wd.num{_}} : Maybe<&2, Nt.Wd>}; size), (%Equal.sym(Nat, Sp.Tree.count(ys), k, c) : Sp.Le(1n, _); some), ub)

def up.listed(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: HpTz.Live(y, q, max, r, g, new, old), +t: Nt.Cell, +d: Bool, +ub: Bool, +xs: Sp.Tree,
  +size: {Nt.Op.size.of(t, Nt.Mem.get(m, Sp.Regs.hp(r))) == Some{Nt.Wd.num{Sp.Tree.count(xs)}} : Maybe<&2, Nt.Wd>}, +some: Sp.Le(1n, Sp.Tree.count(xs)), h: MeTz.Listed(xs, m, new, old, Sp.Regs.hp(r))) ->
  MeTz.Holds(Sp.Tree.cell{t, d, xs}, m, Hp.New.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), Sp.Tree.count(xs)}, new), Hp.Old.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), Sp.Tree.count(xs)}, old), Nt.Wd.ptr{t, d, Sp.Regs.hp(r), ub}):
  match h:
    case Inl{p}:
      Inl{up.raw(y, fine, q, max, m, r, g, new, old, live, t, d, ub, xs, Sp.Tree.count(xs), {==}, size, some, p)}
    case Inr{Tuple{+ds, Tuple{dir, Tuple{+ys, Tuple{+rep, p}}}}}:
      Inr{(ds, (dir, (Sp.Tree.cell{t, d, ys}, (MeTz.rep.cell(ds, t, d, xs, ys, rep), up.raw(y, fine, q, max, m, r, g, new, old, live, t, d, ub, ys, Sp.Tree.count(xs), MeTz.less.count(xs, ys, MeTz.rep.less(ds, xs, ys, rep)), size, some, p)))))}

def up.holds(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: HpTz.Live(y, q, max, r, g, new, old), +t: Nt.Cell, +d: Bool, +ub: Bool, +xs: Sp.Tree,
  h: MeTz.Holds.list(xs, m, new, old, Sp.Regs.hp(r)), +size: {Nt.Op.size.of(t, Nt.Mem.get(m, Sp.Regs.hp(r))) == Some{Nt.Wd.num{Sp.Tree.count(xs)}} : Maybe<&2, Nt.Wd>}, +some: Sp.Le(1n, Sp.Tree.count(xs))) ->
  MeTz.Holds(Sp.Tree.cell{t, d, xs}, m, Hp.New.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), Sp.Tree.count(xs)}, new), Hp.Old.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), Sp.Tree.count(xs)}, old), Nt.Wd.ptr{t, d, Sp.Regs.hp(r), ub}):
  up.listed(y, fine, q, max, m, r, g, new, old, live, t, d, ub, xs, size, some, MeTz.list.in(xs, m, new, old, Sp.Regs.hp(r), h))
