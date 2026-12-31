# arrays: the heap of a block that runs, for a program and for a lane
# ==================================================================
#
# The lemmas of arr_hold.bend that ask for Live, with Alive of gc_alive.bend. handover/inside/arr_alive.py makes this file.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Native/proofs/view.bend as Nv
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_mem.bend as Mm
import ./gc_alive.bend as Al
import ./arr_spec.bend as A
import ./arr_hold.bend as Ah

def load.item(+y: Rt.Layout, +fine: Al.Fine(y), +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Al.Alive(y, q, max, r, g, new, old),
  +t: Nt.Cell, +d: Bool, +ys: Sp.Tree, +w: Nt.Wd, +p: Sp.Holds(Sp.Tree.cell{t, d, ys}, m, new, old, w), +i: Nat, +x: Sp.Tree, +ds: List<&2, A.Blk>, dir: Ah.Dir.of(m, ds), it: Ah.Item(ds, ys, i, x)) -> Ah.Loaded(Nt.Mem.load(m, Hp.Eng.pages(g), w, i), t, x, m, new, old):
  (+z, (+at, rep)) = it
  Ah.loaded.of(Nt.Mem.load(m, Hp.Eng.pages(g), w, i), t, ds, x, z, m, new, old, dir, rep,
    Ah.ex.of(Nt.Wd, v => Sp.And({Nt.Mem.load(m, Hp.Eng.pages(g), w, i) == Some{v} : Maybe<&2, Nt.Wd>}, Sp.Alt(Sp.Holds(z, m, new, old, v), Sp.And({t == Nt.Cell.frame{} : Nt.Cell}, {z == Sp.Tree.leaf{v} : Sp.Tree}))),
      Al.load(y, fine, q, max, m, r, g, new, old, live, t, d, ys, w, p, i, z, at)))

def load.raw(+y: Rt.Layout, +fine: Al.Fine(y), +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Al.Alive(y, q, max, r, g, new, old),
  +t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +w: Nt.Wd, +p: Sp.Holds(Sp.Tree.cell{t, d, xs}, m, new, old, w), +i: Nat, +x: Sp.Tree, +at: {Hp.Tree.at(xs, i) == Some{x} : Maybe<&2, Sp.Tree>}) -> Ah.Loaded(Nt.Mem.load(m, Hp.Eng.pages(g), w, i), t, x, m, new, old):
  Ah.loaded.raw(Nt.Mem.load(m, Hp.Eng.pages(g), w, i), t, x, m, new, old,
    Ah.ex.of(Nt.Wd, v => Sp.And({Nt.Mem.load(m, Hp.Eng.pages(g), w, i) == Some{v} : Maybe<&2, Nt.Wd>}, Sp.Alt(Sp.Holds(x, m, new, old, v), Sp.And({t == Nt.Cell.frame{} : Nt.Cell}, {x == Sp.Tree.leaf{v} : Sp.Tree}))),
      Al.load(y, fine, q, max, m, r, g, new, old, live, t, d, xs, w, p, i, x, at)))

def load(+y: Rt.Layout, +fine: Al.Fine(y), +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Al.Alive(y, q, max, r, g, new, old),
  +t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +w: Nt.Wd, h: Ah.Cell(t, d, xs, m, new, old, w), +i: Nat, +x: Sp.Tree, +at: {Hp.Tree.at(xs, i) == Some{x} : Maybe<&2, Sp.Tree>}) -> Ah.Loaded(Nt.Mem.load(m, Hp.Eng.pages(g), w, i), t, x, m, new, old):
  match h:
    case Inl{p}:
      load.raw(y, fine, q, max, m, r, g, new, old, live, t, d, xs, w, p, i, x, at)
    case Inr{Tuple{+ds, Tuple{dir, Tuple{+ys, Tuple{rep, p}}}}}:
      load.item(y, fine, q, max, m, r, g, new, old, live, t, d, ys, w, p, i, x, ds, dir, Ah.rep.item(ds, xs, ys, i, x, at, rep))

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
    Sp.And(Al.Alive(y, q, max, r2, g, new2, old2), Sp.And(Ah.Keeps(m, new, old, m2, new2, old2),
      Ah.Holds(Sp.Tree.cell{t, d, xs}, m2, new2, old2, Nt.Wd.ptr{t, d, a, True{}}))))

def low.hp(+y: Rt.Layout, +fine: Al.Fine(y), +q: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Al.Alive(y, q, max, r, g, new, old)) -> Sp.Le(4n, Sp.Regs.hp(r)):
  Al.low.of(y, Al.Top(g), fine, r, new, old, Al.fit(y, q, max, r, g, new, old, live))

def cell.back(+y: Rt.Layout, +fine: Al.Fine(y), +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Al.Alive(y, q, max, r, g, new, old), +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +xs: Sp.Tree, +ys: Sp.Tree,
  h: Al.Cell.made(y, q, max, m, r, g, new, old, t, ws, ys), f: Sp.Holds(Sp.Tree.cell{t, Nt.Cell.is_data(t, ws), ys}, Nt.Mem.put(ws, m, Sp.Regs.hp(r)), Hp.New.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), Nv.Wds.length(ws)}, new), Hp.Old.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), Nv.Wds.length(ws)}, old), Nt.Wd.ptr{t, Nt.Cell.is_data(t, ws), Sp.Regs.hp(r), True{}}) ->
    Ah.Holds(Sp.Tree.cell{t, Nt.Cell.is_data(t, ws), xs}, Nt.Mem.put(ws, m, Sp.Regs.hp(r)), Hp.New.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), Nv.Wds.length(ws)}, new), Hp.Old.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), Nv.Wds.length(ws)}, old), Nt.Wd.ptr{t, Nt.Cell.is_data(t, ws), Sp.Regs.hp(r), True{}})) ->
  Cell.made(y, q, max, m, r, g, new, old, t, ws, xs):
  (e, (l, (k, p))) = h
  (e, (l, ((k, Ah.grows.put(ws, m, Sp.Regs.hp(r), low.hp(y, fine, q, max, r, g, new, old, live))), f(p))))

def dir.put(+y: Rt.Layout, +fine: Al.Fine(y), +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Al.Alive(y, q, max, r, g, new, old), +ws: List<&2, Nt.Wd>, +ds: List<&2, A.Blk>, dir: Ah.Dir.of(m, ds)) -> Ah.Dir.of(Nt.Mem.put(ws, m, Sp.Regs.hp(r)), ds):
  Ah.dir.of.move(m, Nt.Mem.put(ws, m, Sp.Regs.hp(r)), ds, Mm.get.low(ws, m, Sp.Regs.hp(r), Nt.Flat.at(), K.le.trans(2n, 4n, Sp.Regs.hp(r), {==}, low.hp(y, fine, q, max, r, g, new, old, live))), dir)

def cell.raw(+y: Rt.Layout, +fine: Al.Fine(y), +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Al.Alive(y, q, max, r, g, new, old), +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +xs: Sp.Tree,
  +h: Sp.Holds.all(xs, m, new, old, ws), +shape: Hp.Cell.shape(t, ws), +room: Sp.Le(Nat.add(Nv.Wds.length(ws), Sp.Regs.hp(r)), Hp.Regs.most(y, r))) -> Al.Cell.made(y, q, max, m, r, g, new, old, t, ws, xs):
  Al.cell(y, fine, q, max, m, r, g, new, old, live, t, ws, xs, h, shape, room)

def cell.each(+y: Rt.Layout, +fine: Al.Fine(y), +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Al.Alive(y, q, max, r, g, new, old), +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +xs: Sp.Tree,
  +shape: Hp.Cell.shape(t, ws), +room: Sp.Le(Nat.add(Nv.Wds.length(ws), Sp.Regs.hp(r)), Hp.Regs.most(y, r)), h: Ah.Holds.each(xs, m, new, old, ws)) -> Cell.made(y, q, max, m, r, g, new, old, t, ws, xs):
  match h:
    case Inl{p}:
      cell.back(y, fine, q, max, m, r, g, new, old, live, t, ws, xs, xs, cell.raw(y, fine, q, max, m, r, g, new, old, live, t, ws, xs, p, shape, room), u => Inl{u})
    case Inr{Tuple{+ds, Tuple{+dir, Tuple{+ys, Tuple{rep, p}}}}}:
      cell.back(y, fine, q, max, m, r, g, new, old, live, t, ws, xs, ys, cell.raw(y, fine, q, max, m, r, g, new, old, live, t, ws, ys, p, shape, room),
        u => Inr{(ds, (dir.put(y, fine, q, max, m, r, g, new, old, live, ws, ds, dir), (Sp.Tree.cell{t, Nt.Cell.is_data(t, ws), ys}, (Ah.rep.cell(ds, t, Nt.Cell.is_data(t, ws), xs, ys, rep), u))))})

def cell(+y: Rt.Layout, +fine: Al.Fine(y), +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Al.Alive(y, q, max, r, g, new, old), +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +xs: Sp.Tree,
  h: Ah.Holds.all(xs, m, new, old, ws), +shape: Hp.Cell.shape(t, ws), +room: Sp.Le(Nat.add(Nv.Wds.length(ws), Sp.Regs.hp(r)), Hp.Regs.most(y, r))) -> Cell.made(y, q, max, m, r, g, new, old, t, ws, xs):
  cell.each(y, fine, q, max, m, r, g, new, old, live, t, ws, xs, shape, room, Ah.all.each(xs, m, new, old, ws, h))

def up.raw(+y: Rt.Layout, +fine: Al.Fine(y), +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Al.Alive(y, q, max, r, g, new, old), +t: Nt.Cell, +d: Bool, +ub: Bool, +ys: Sp.Tree, +k: Nat, +c: {Sp.Tree.count(ys) == k : Nat},
  +size: {Nt.Op.size.of(t, Nt.Mem.get(m, Sp.Regs.hp(r))) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}, +some: Sp.Le(1n, k), +h: Sp.Holds.list(ys, m, new, old, Sp.Regs.hp(r))) ->
  Sp.Holds(Sp.Tree.cell{t, d, ys}, m, Hp.New.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), k}, new), Hp.Old.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), k}, old), Nt.Wd.ptr{t, d, Sp.Regs.hp(r), ub}):
  %c : Sp.Holds(Sp.Tree.cell{t, d, ys}, m, Hp.New.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), _}, new), Hp.Old.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), _}, old), Nt.Wd.ptr{t, d, Sp.Regs.hp(r), ub})
  Al.up.holds(y, fine, q, max, m, r, g, new, old, live, t, d, ys, h, (%Equal.sym(Nat, Sp.Tree.count(ys), k, c) : {Nt.Op.size.of(t, Nt.Mem.get(m, Sp.Regs.hp(r))) == Some{Nt.Wd.num{_}} : Maybe<&2, Nt.Wd>}; size), (%Equal.sym(Nat, Sp.Tree.count(ys), k, c) : Sp.Le(1n, _); some), ub)

def up.listed(+y: Rt.Layout, +fine: Al.Fine(y), +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Al.Alive(y, q, max, r, g, new, old), +t: Nt.Cell, +d: Bool, +ub: Bool, +xs: Sp.Tree,
  +size: {Nt.Op.size.of(t, Nt.Mem.get(m, Sp.Regs.hp(r))) == Some{Nt.Wd.num{Sp.Tree.count(xs)}} : Maybe<&2, Nt.Wd>}, +some: Sp.Le(1n, Sp.Tree.count(xs)), h: Ah.Listed(xs, m, new, old, Sp.Regs.hp(r))) ->
  Ah.Holds(Sp.Tree.cell{t, d, xs}, m, Hp.New.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), Sp.Tree.count(xs)}, new), Hp.Old.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), Sp.Tree.count(xs)}, old), Nt.Wd.ptr{t, d, Sp.Regs.hp(r), ub}):
  match h:
    case Inl{p}:
      Inl{up.raw(y, fine, q, max, m, r, g, new, old, live, t, d, ub, xs, Sp.Tree.count(xs), {==}, size, some, p)}
    case Inr{Tuple{+ds, Tuple{dir, Tuple{+ys, Tuple{+rep, p}}}}}:
      Inr{(ds, (dir, (Sp.Tree.cell{t, d, ys}, (Ah.rep.cell(ds, t, d, xs, ys, rep), up.raw(y, fine, q, max, m, r, g, new, old, live, t, d, ub, ys, Sp.Tree.count(xs), Ah.less.count(xs, ys, Ah.rep.less(ds, xs, ys, rep)), size, some, p)))))}

def up.holds(+y: Rt.Layout, +fine: Al.Fine(y), +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Al.Alive(y, q, max, r, g, new, old), +t: Nt.Cell, +d: Bool, +ub: Bool, +xs: Sp.Tree,
  h: Ah.Holds.list(xs, m, new, old, Sp.Regs.hp(r)), +size: {Nt.Op.size.of(t, Nt.Mem.get(m, Sp.Regs.hp(r))) == Some{Nt.Wd.num{Sp.Tree.count(xs)}} : Maybe<&2, Nt.Wd>}, +some: Sp.Le(1n, Sp.Tree.count(xs))) ->
  Ah.Holds(Sp.Tree.cell{t, d, xs}, m, Hp.New.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), Sp.Tree.count(xs)}, new), Hp.Old.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), Sp.Tree.count(xs)}, old), Nt.Wd.ptr{t, d, Sp.Regs.hp(r), ub}):
  up.listed(y, fine, q, max, m, r, g, new, old, live, t, d, ub, xs, size, some, Ah.list.in(xs, m, new, old, Sp.Regs.hp(r), h))
