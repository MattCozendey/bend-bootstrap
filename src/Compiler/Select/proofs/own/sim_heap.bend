# sim_heap.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./sim_spec.bend as SsQ
import ../../../Flow/impl.bend as Fl
import ../../../Flow/spec.bend as Fs
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Native/impl.bend as Nt
import ../../../Runtime/impl.bend as Rt
import ../sim_spec.bend as Ss
import ../../../Runtime/proofs/own_heap.bend as Ow
import ../sim_heap.bend as Me9
import ../../../Runtime/proofs/arr_hold.bend as Ah
import ../../../../Shared/proofs/kit.bend as K
import ../../../Native/proofs/view.bend as Nv

def live.out(+own9: Ow.Own, -y: Rt.Layout, -q: Gc.Lim, -max: Nat, -st: List<&2, Fl.Block>, -ps: List<&2, Fs.Part>, -m: List<&2, Nt.Wd>, -r: Gc.Regs, -g: Hp.Eng, -new: List<&2, Gc.Spot>, -old: List<&2, Gc.Spot>,
  live: SsQ.Here.live(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old})) -> Ow.Live(own9, y, q, max, r, g, new, old):
  (a, _) = live
  a

def live.flats(+own9: Ow.Own, -y: Rt.Layout, -q: Gc.Lim, -max: Nat, -st: List<&2, Fl.Block>, -ps: List<&2, Fs.Part>, -m: List<&2, Nt.Wd>, -r: Gc.Regs, -g: Hp.Eng, -new: List<&2, Gc.Spot>, -old: List<&2, Gc.Spot>,
  live: SsQ.Here.live(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old})) -> Ow.Flats(own9, m, max):
  (_, a) = live
  a

def live.in(+own9: Ow.Own, -y: Rt.Layout, -q: Gc.Lim, -max: Nat, -st: List<&2, Fl.Block>, -ps: List<&2, Fs.Part>, -m: List<&2, Nt.Wd>, -r: Gc.Regs, -g: Hp.Eng, -new: List<&2, Gc.Spot>, -old: List<&2, Gc.Spot>,
  live: Ow.Live(own9, y, q, max, r, g, new, old), flats: Ow.Flats(own9, m, max)) -> SsQ.Here.live(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}):
  (live, flats)

def keep(+own9: Ow.Own, -a: Nat, h: Ss.Here, k: Ss.Here, after: SsQ.Here.after(own9, a, h, k), +z: Gc.Tree, +w: Nt.Wd, +holds: SsQ.Here.holds(own9, h, z, w)) -> SsQ.Here.holds(own9, k, z, w):
  match h k:
    case Ss.Here{+m, +r, +g, +new, +old} Ss.Here{+n, +s, +i, +new2, +old2}:
      (+keeps, _) = after
      Ow.keep(own9, z, m, new, old, n, new2, old2, keeps, w, holds)

def keep.all(+own9: Ow.Own, -a: Nat, h: Ss.Here, k: Ss.Here, after: SsQ.Here.after(own9, a, h, k), +zs: Gc.Tree, +ws: List<&2, Nt.Wd>, +holds: SsQ.Here.all(own9, h, zs, ws)) -> SsQ.Here.all(own9, k, zs, ws):
  match h k:
    case Ss.Here{+m, +r, +g, +new, +old} Ss.Here{+n, +s, +i, +new2, +old2}:
      (+keeps, _) = after
      Ow.keep.all(own9, zs, m, new, old, n, new2, old2, keeps, ws, holds)

def after.refl(+own9: Ow.Own, h: Ss.Here) -> SsQ.Here.after(own9, 0n, h, h):
  match h:
    case Ss.Here{+m, +r, +g, +new, +old}:
      (Ow.keeps.refl(own9, m, new, old), (Ah.asked.refl(g), (Gc.Regs.hp(r), (Me9.regs.same(r), K.le.refl(Gc.Regs.hp(r))))))

def room.after(+own9: Ow.Own, +a: Nat, h: Ss.Here, k: Ss.Here, after: SsQ.Here.after(own9, a, h, k), +b: Nat, room: Ss.Here.room(h, Nat.add(a, b))) -> Ss.Here.room(k, b):
  match h k:
    case Ss.Here{+m, +r, +g, +new, +old} Ss.Here{+n, +s, +i, +new2, +old2}:
      (_, (_, (+c, (e, l)))) = after
      Me9.room.at(r, s, a, b, c, e, l, room)

def tight.live(+own9: Ow.Own, -x: Ss.Fix, -h: Ss.Here, t: SsQ.Here.tight(own9, x, h)) -> SsQ.Here.live(own9, x, h):
  (live, _) = t
  live

def leaf.holds(+own9: Ow.Own, +z: Gc.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +v: Nt.Wd, value: Ss.T(Me9.Is.value(z)), +e: {z == Gc.Tree.leaf{v} : Gc.Tree}) -> Ow.Holds(own9, z, m, new, old, v):
  +plain = {(%e : Ss.T(Me9.Is.value(_)); value) : Ss.T(Gc.Wd.is_plain(v))}
  %Equal.sym(Gc.Tree, z, Gc.Tree.leaf{v}, e) : Ow.Holds(own9, _, m, new, old, v)
  Inl{Ow.leaf.sees(own9, v, m, new, old, v, ({==}, plain))}

def load.holds(+own9: Ow.Own, +z: Gc.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +v: Nt.Wd, -t: Nt.Cell, +value: Ss.T(Me9.Is.value(z)),
  a: Gc.Alt(Ow.Holds(own9, z, m, new, old, v), Gc.And({t == Nt.Cell.frame{} : Nt.Cell}, {z == Gc.Tree.leaf{v} : Gc.Tree}))) -> Ow.Holds(own9, z, m, new, old, v):
  match a:
    case Inl{h}:
      h
    case Inr{(_, e)}:
      leaf.holds(own9, z, m, new, old, v, value, e)

def load.of(+own9: Ow.Own, +z: Gc.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, -t: Nt.Cell, -l: Maybe<&2, Nt.Wd>, value: Ss.T(Me9.Is.value(z)),
  h: Hp.Ex(Nt.Wd, v => Gc.And({l == Some{v} : Maybe<&2, Nt.Wd>}, Gc.Alt(Ow.Holds(own9, z, m, new, old, v), Gc.And({t == Nt.Cell.frame{} : Nt.Cell}, {z == Gc.Tree.leaf{v} : Gc.Tree}))))) ->
  Hp.Ex(Nt.Wd, v => Gc.And({l == Some{v} : Maybe<&2, Nt.Wd>}, Ow.Holds(own9, z, m, new, old, v))):
  (+v, (e, a)) = h
  (v, (e, load.holds(own9, z, m, new, old, v, t, value, a)))

def Here.cell(+own9: Ow.Own, h: Ss.Here, +t: Nt.Cell, +d: Bool, +zs: Gc.Tree, +w: Nt.Wd) -> Data:
  match h:
    case Ss.Here{+m, _, _, +new, +old}:
      Ow.Cell(own9, t, d, zs, m, new, old, w)

def solid(+own9: Ow.Own, h: Ss.Here, +t: Nt.Cell, +no: {Ah.Cell.is_solid(t) == True{} : Bool}, +d: Bool, +zs: Gc.Tree, +w: Nt.Wd, holds: SsQ.Here.holds(own9, h, Gc.Tree.cell{t, d, zs}, w)) -> Here.cell(own9, h, t, d, zs, w):
  match h:
    case Ss.Here{+m, _, _, +new, +old}:
      Ow.solid(own9, t, d, zs, m, new, old, w, no, holds)

def load.cell(+own9: Ow.Own, x: Ss.Fix, fine: SsQ.Fix.fine(own9, x), h: Ss.Here, live: SsQ.Here.live(own9, x, h), +t: Nt.Cell, +d: Bool, +zs: Gc.Tree, +w: Nt.Wd, holds: Here.cell(own9, h, t, d, zs, w), +i: Nat, +z: Gc.Tree,
  at: {Hp.Tree.at(zs, i) == Some{z} : Maybe<&2, Gc.Tree>}, value: Ss.T(Me9.Is.value(z)), +e: Nt.Exp, +ls: List<&2, Nt.Wd>, has: {Nt.State.exp(SsQ.Here.state(own9, h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  Hp.Ex(Nt.Wd, v => Gc.And({Nt.State.exp(SsQ.Here.state(own9, h), Nt.Exp.load{e, i}, ls) == Some{v} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, z, v))):
  match x fine h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Exp.run(e, ls, m, Ow.regs(own9, r), Hp.Eng.pages(g)), Some{w}, has) :
        Hp.Ex(Nt.Wd, v => Gc.And({Nt.Exp.load.run(m, Hp.Eng.pages(g), _, i) == Some{v} : Maybe<&2, Nt.Wd>}, Ow.Holds(own9, z, m, new, old, v)))
      load.of(own9, z, m, new, old, t, Nt.Mem.load(m, Hp.Eng.pages(g), w, i), value,
        Ow.load(own9, y, layout, q, max, m, r, g, new, old, live.out(own9, y, q, max, st, ps, m, r, g, new, old, live), t, d, zs, w, holds, i, z, at))

def load(+own9: Ow.Own, x: Ss.Fix, fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, live: SsQ.Here.live(own9, x, h), +t: Nt.Cell, no: {Ah.Cell.is_solid(t) == True{} : Bool}, +d: Bool, +zs: Gc.Tree, +w: Nt.Wd, holds: SsQ.Here.holds(own9, h, Gc.Tree.cell{t, d, zs}, w), +i: Nat, +z: Gc.Tree,
  at: {Hp.Tree.at(zs, i) == Some{z} : Maybe<&2, Gc.Tree>}, value: Ss.T(Me9.Is.value(z)), +e: Nt.Exp, +ls: List<&2, Nt.Wd>, has: {Nt.State.exp(SsQ.Here.state(own9, h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  Hp.Ex(Nt.Wd, v => Gc.And({Nt.State.exp(SsQ.Here.state(own9, h), Nt.Exp.load{e, i}, ls) == Some{v} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, z, v))):
  load.cell(own9, x, fine, h, live, t, d, zs, w, solid(own9, h, t, no, d, zs, w, holds), i, z, at, value, e, ls, has)

def Made.here(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +zs: Gc.Tree) -> Data:
  Hp.Ex(Nt.Wd, w => Hp.Ex(Ss.Here, k => Gc.And({Nt.State.cell(SsQ.Here.state(own9, h), t, ws) == Nt.Made{w, SsQ.Here.state(own9, k)} : Nt.Made},
    Gc.And(SsQ.Here.live(own9, x, k), Gc.And(SsQ.Here.after(own9, Nv.Wds.length(ws), h, k), SsQ.Here.holds(own9, k, Gc.Tree.cell{t, Nt.Cell.is_data(t, ws), zs}, w))))))

def Here.made(+own9: Ow.Own, +y: Rt.Layout, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +ws: List<&2, Nt.Wd>) -> Ss.Here:
  +a = Gc.Regs.hp(r)
  +n = Nv.Wds.length(ws)
  +small = Ow.small(own9, y, r)
  Ss.Here{Nt.Mem.put(ws, m, a), Hp.Regs.at(r, Nat.add(n, a)), g, Hp.New.add(small, Gc.Spot{a, n}, new), Hp.Old.add(small, Gc.Spot{a, n}, old)}

def made.state(+own9: Ow.Own, +y: Rt.Layout, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +t: Nt.Cell, +ws: List<&2, Nt.Wd>,
  e: {Nt.State.cell(Ow.state(own9, m, r, g), t, ws) == Nt.Made{Nt.Wd.ptr{t, Nt.Cell.is_data(t, ws), Gc.Regs.hp(r), True{}}, Ow.state(own9, Nt.Mem.put(ws, m, Gc.Regs.hp(r)), Hp.Regs.at(r, Nat.add(Nv.Wds.length(ws), Gc.Regs.hp(r))), g)} : Nt.Made}) ->
  {Nt.State.cell(SsQ.Here.state(own9, Ss.Here{m, r, g, new, old}), t, ws) == Nt.Made{Nt.Wd.ptr{t, Nt.Cell.is_data(t, ws), Gc.Regs.hp(r), True{}}, SsQ.Here.state(own9, Here.made(own9, y, m, r, g, new, old, ws))} : Nt.Made}:
  e

def made.after(+own9: Ow.Own, +y: Rt.Layout, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +ws: List<&2, Nt.Wd>,
  keeps: Ow.Keeps(own9, m, new, old, Nt.Mem.put(ws, m, Gc.Regs.hp(r)), Hp.New.add(Ow.small(own9, y, r), Gc.Spot{Gc.Regs.hp(r), Nv.Wds.length(ws)}, new),
    Hp.Old.add(Ow.small(own9, y, r), Gc.Spot{Gc.Regs.hp(r), Nv.Wds.length(ws)}, old))) ->
  SsQ.Here.after(own9, Nv.Wds.length(ws), Ss.Here{m, r, g, new, old}, Here.made(own9, y, m, r, g, new, old, ws)):
  +b = Nat.add(Nv.Wds.length(ws), Gc.Regs.hp(r))
  (keeps, (Ah.asked.refl(g), (b, ({==}, K.le.refl(b)))))

def made.holds(+own9: Ow.Own, +y: Rt.Layout, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +ws: List<&2, Nt.Wd>, +z: Gc.Tree, +w: Nt.Wd,
  h: Ow.Holds(own9, z, Nt.Mem.put(ws, m, Gc.Regs.hp(r)), Hp.New.add(Ow.small(own9, y, r), Gc.Spot{Gc.Regs.hp(r), Nv.Wds.length(ws)}, new),
    Hp.Old.add(Ow.small(own9, y, r), Gc.Spot{Gc.Regs.hp(r), Nv.Wds.length(ws)}, old), w)) -> SsQ.Here.holds(own9, Here.made(own9, y, m, r, g, new, old, ws), z, w):
  h

def made.live(+own9: Ow.Own, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +ws: List<&2, Nt.Wd>,
  live: Ow.Live(own9, y, q, max, Hp.Regs.at(r, Nat.add(Nv.Wds.length(ws), Gc.Regs.hp(r))), g, Hp.New.add(Ow.small(own9, y, r), Gc.Spot{Gc.Regs.hp(r), Nv.Wds.length(ws)}, new),
    Hp.Old.add(Ow.small(own9, y, r), Gc.Spot{Gc.Regs.hp(r), Nv.Wds.length(ws)}, old)), flats: Ow.Flats(own9, Nt.Mem.put(ws, m, Gc.Regs.hp(r)), max)) -> SsQ.Here.live(own9, Ss.Fix{y, q, max, st, ps}, Here.made(own9, y, m, r, g, new, old, ws)):
  (live, flats)

def cell.of(+own9: Ow.Own, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>,
  +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +zs: Gc.Tree, +low: Gc.Le(4n, Gc.Regs.hp(r)), +flats: Ow.Flats(own9, m, max), made: Ow.Cell.made(own9, y, q, max, m, r, g, new, old, t, ws, zs)) -> Made.here(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, t, ws, zs):
  (e, (live, (+keeps, holds))) = made
  +d = Nt.Cell.is_data(t, ws)
  (Nt.Wd.ptr{t, d, Gc.Regs.hp(r), True{}}, (Here.made(own9, y, m, r, g, new, old, ws),
    (made.state(own9, y, m, r, g, new, old, t, ws, e), (made.live(own9, y, q, max, st, ps, m, r, g, new, old, ws, live, Ow.flats.next(own9, m, new, old, Nt.Mem.put(ws, m, Gc.Regs.hp(r)), Hp.New.add(Ow.small(own9, y, r), Gc.Spot{Gc.Regs.hp(r), Nv.Wds.length(ws)}, new), Hp.Old.add(Ow.small(own9, y, r), Gc.Spot{Gc.Regs.hp(r), Nv.Wds.length(ws)}, old), max, keeps, flats, Ah.flats.put(ws, m, Gc.Regs.hp(r), max, low, Ow.flats.arr(own9, m, max, flats)))), (made.after(own9, y, m, r, g, new, old, ws, keeps),
      made.holds(own9, y, m, r, g, new, old, ws, Gc.Tree.cell{t, d, zs}, Nt.Wd.ptr{t, d, Gc.Regs.hp(r), True{}}, holds))))))

def cell(+own9: Ow.Own, x: Ss.Fix, fine: SsQ.Fix.fine(own9, x), h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +zs: Gc.Tree, +holds: SsQ.Here.all(own9, h, zs, ws), +fr9: Ow.Fresh(own9, t, zs), +shape: Hp.Cell.shape(t, ws),
  +room: Ss.Here.room(h, Nv.Wds.length(ws))) -> Made.here(own9, x, h, t, ws, zs):
  match x fine h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old}:
      cell.of(own9, y, q, max, st, ps, m, r, g, new, old, t, ws, zs, Ow.low.of(own9, y, layout, q, max, r, g, new, old, live.out(own9, y, q, max, st, ps, m, r, g, new, old, live)), live.flats(own9, y, q, max, st, ps, m, r, g, new, old, live), Ow.cell(own9, y, layout, q, max, m, r, g, new, old, live.out(own9, y, q, max, st, ps, m, r, g, new, old, live), t, ws, zs, holds, fr9, shape, Me9.cell.most(y, r, Nv.Wds.length(ws), room)))

def pointer.cell(+own9: Ow.Own, h: Ss.Here, +t: Nt.Cell, +d: Bool, +zs: Gc.Tree, +w: Nt.Wd, holds: Here.cell(own9, h, t, d, zs, w)) -> Hp.Ex(Nat, a => Hp.Ex(Bool, u => {w == Nt.Wd.ptr{t, d, a, u} : Nt.Wd})):
  match h:
    case Ss.Here{+m, _, _, +new, +old}:
      Ow.pointer(own9, t, d, zs, m, new, old, w, holds)

def pointer(+own9: Ow.Own, +h: Ss.Here, +t: Nt.Cell, no: {Ah.Cell.is_solid(t) == True{} : Bool}, +d: Bool, +zs: Gc.Tree, +w: Nt.Wd, holds: SsQ.Here.holds(own9, h, Gc.Tree.cell{t, d, zs}, w)) -> Hp.Ex(Nat, a => Hp.Ex(Bool, u => {w == Nt.Wd.ptr{t, d, a, u} : Nt.Wd})):
  pointer.cell(own9, h, t, d, zs, w, solid(own9, h, t, no, d, zs, w, holds))
