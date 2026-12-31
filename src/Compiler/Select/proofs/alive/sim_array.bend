# sim_array.bend, for a heap that is Alive (Compiler/Runtime/proofs/gc_alive.bend). Made by handover/inside/alive.py

import Base
import ../../../Runtime/impl.bend as Rt
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Runtime/proofs/gc_fits.bend as Ft
import ../../../Runtime/proofs/gc_alive.bend as Al
import ./sim_spec.bend as SsQ
import ../sim_array.bend as Me9
import ./sim_heap.bend as ShQ
import ../../../Flow/impl.bend as Fl
import ../sim_spec.bend as Ss
import ../../../Native/impl.bend as Nt
import ../../../Flow/spec.bend as Fs
import ../../../Runtime/proofs/arr_hold.bend as Ah
import ../../../Runtime/proofs/arr_half.bend as Af
import ../../impl.bend as Sl
import ../sim_heap.bend as Sh

def live.most(-y: Rt.Layout, -q: Gc.Lim, +max: Nat, -r: Gc.Regs, +g: Hp.Eng, -new: List<&2, Gc.Spot>, -old: List<&2, Gc.Spot>, live: Al.Alive(y, q, max, r, g, new, old)) -> Gc.Le(max, U32.to_nat(Gc.Pages.most())):
  (_, ((_, m), (_, e))) = live
  %e : Gc.Le(_, U32.to_nat(Gc.Pages.most()))
  Ft.upto.le(Hp.Eng.max(g), Gc.Pages.most(), m)

def half.live(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>,
  +live: SsQ.Here.live(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}), +first: Bool, +w: Nt.Wd, +d: Bool, +zs: Gc.Tree, +z: Gc.Tree, f: Ah.Flat(Gc.Tree.cell{Me9.Node(), d, zs}, m, w), +at: {Hp.Tree.at(zs, Af.Half.i(first)) == Some{z} : Maybe<&2, Gc.Tree>}) ->
  Me9.Is.half(first, w, z, m, new, old, Hp.Eng.pages(g)):
  Me9.half.flat(first, m, new, old, Hp.Eng.pages(g), max, d, zs, w, z, live.most(y, q, max, r, g, new, old, ShQ.live.out(y, q, max, st, ps, m, r, g, new, old, live)), ShQ.live.flats(y, q, max, st, ps, m, r, g, new, old, live), f, at)

def half.here(x: Ss.Fix, h: Ss.Here, live: SsQ.Here.live(x, h), +first: Bool, +w: Nt.Wd, +d: Bool, +zs: Gc.Tree, +z: Gc.Tree, f: Ah.Flat(Gc.Tree.cell{Me9.Node(), d, zs}, Me9.Here.mem(h), w), +at: {Hp.Tree.at(zs, Af.Half.i(first)) == Some{z} : Maybe<&2, Gc.Tree>}) ->
  Hp.Ex(Nt.Wd, v => Gc.And({Me9.Half.run(first, Some{w}, Me9.Here.mem(h), Me9.Here.pages(h)) == Some{v} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, z, v))):
  match x h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Ss.Here{+m, +r, +g, +new, +old}:
      half.live(y, q, max, st, ps, m, r, g, new, old, live, first, w, d, zs, z, f, at)

def half.of(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +first: Bool, +l: Nat, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +d: Bool, +zs: Gc.Tree, +z: Gc.Tree, +value: Ss.T(Sh.Is.value(z)),
  +g: {Nt.Wds.get(ls, l) == Some{w} : Maybe<&2, Nt.Wd>}, open: Me9.Opened(h, d, zs, w), +at: {Hp.Tree.at(zs, Af.Half.i(first)) == Some{z} : Maybe<&2, Gc.Tree>}) -> Me9.Gives(h, Sl.Exp.half(l, first), ls, z):
  match open:
    case Inl{f}:
      Me9.gives.eq(h, Sl.Exp.half(l, first), ls, z, Me9.Half.run(first, Some{w}, Me9.Here.mem(h), Me9.Here.pages(h)), Me9.half.exp(h, first, l, ls, w, g), half.here(x, h, live, first, w, d, zs, z, f, at))
    case Inr{+c}:
      +i = Af.Half.i(first)
      +a = Nt.State.exp(Ss.Here.state(h), Sl.Exp.half(l, first), ls)
      +b = Nt.State.exp(Ss.Here.state(h), Nt.Exp.load{Nt.Exp.loc{l}, i}, ls)
      Me9.gives.eq(h, Sl.Exp.half(l, first), ls, z, b,
        Equal.trans(Maybe<&2, Nt.Wd>, a, Me9.Half.run(first, Some{w}, Me9.Here.mem(h), Me9.Here.pages(h)), b, Me9.half.exp(h, first, l, ls, w, g),
          Equal.trans(Maybe<&2, Nt.Wd>, Me9.Half.run(first, Some{w}, Me9.Here.mem(h), Me9.Here.pages(h)), Me9.Loads(h, i, w), b, Me9.half.point(h, first, d, w, Sh.pointer.cell(h, Me9.Node(), d, zs, w, c)), Equal.sym(Maybe<&2, Nt.Wd>, b, Me9.Loads(h, i, w), Me9.load.exp(h, l, i, ls, w, g)))),
        ShQ.load.cell(x, fine, h, live, Me9.Node(), d, zs, w, c, i, z, at, value, Nt.Exp.loc{l}, ls, Me9.loc.exp(h, l, ls, w, g)))

def half(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +first: Bool, +l: Nat, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +d: Bool, +zs: Gc.Tree, +z: Gc.Tree, +value: Ss.T(Sh.Is.value(z)),
  +g: {Nt.Wds.get(ls, l) == Some{w} : Maybe<&2, Nt.Wd>}, holds: Ss.Here.holds(h, Gc.Tree.cell{Me9.Node(), d, zs}, w), +at: {Hp.Tree.at(zs, Af.Half.i(first)) == Some{z} : Maybe<&2, Gc.Tree>}) -> Me9.Gives(h, Sl.Exp.half(l, first), ls, z):
  half.of(x, fine, h, live, first, l, ls, w, d, zs, z, value, g, Me9.half.open(h, d, zs, w, holds), at)
