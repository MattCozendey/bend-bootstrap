# sim_array.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_own_heap.bend as OwTz
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ./told_own_sim_spec.bend as SsQTz
import ../../../../../Compiler/Select/proofs/own/sim_array.bend as MeTz
import ./told_own_sim_heap.bend as ShQTz
import ../../../../../Compiler/Runtime/proofs/arr_half.bend as Af
import ../../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Flow/spec.bend as Fs
import ../../../../../Compiler/Select/proofs/sim_array.bend as Me9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../../Compiler/Select/proofs/own/sim_heap.bend as ShQ
import ../../../../../Compiler/Select/impl.bend as Sl

def live.most(+own9: Ow.Own, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: OwTz.Live(own9, y, q, max, r, g, new, old)) -> Gc.Le(max, U32.to_nat(Gc.Pages.most())):
  %OwTz.max.eq(own9, y, q, max, r, g, new, old, live) : Gc.Le(_, U32.to_nat(Gc.Pages.most()))
  Ow.max.most(g, OwTz.engine(own9, y, q, max, r, g, new, old, live))

def half.live(+own9: Ow.Own, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>,
  +live: SsQTz.Here.live(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}), +first: Bool, +w: Nt.Wd, +d: Bool, +zs: Gc.Tree, +z: Gc.Tree, f: Ah.Flat(Gc.Tree.cell{Me9.Node(), d, zs}, m, w), +at: {Hp.Tree.at(zs, Af.Half.i(first)) == Some{z} : Maybe<&2, Gc.Tree>}) ->
  MeTz.Is.half(own9, first, w, z, m, new, old, Hp.Eng.pages(g)):
  MeTz.half.flat(own9, first, m, new, old, Hp.Eng.pages(g), max, d, zs, w, z, live.most(own9, y, q, max, r, g, new, old, ShQTz.live.out(own9, y, q, max, st, ps, m, r, g, new, old, live)), ShQTz.live.flats(own9, y, q, max, st, ps, m, r, g, new, old, live), f, at)

def half.here(+own9: Ow.Own, x: Ss.Fix, h: Ss.Here, live: SsQTz.Here.live(own9, x, h), +first: Bool, +w: Nt.Wd, +d: Bool, +zs: Gc.Tree, +z: Gc.Tree, f: Ah.Flat(Gc.Tree.cell{Me9.Node(), d, zs}, Me9.Here.mem(h), w), +at: {Hp.Tree.at(zs, Af.Half.i(first)) == Some{z} : Maybe<&2, Gc.Tree>}) ->
  Hp.Ex(Nt.Wd, v => Gc.And({Me9.Half.run(first, Some{w}, Me9.Here.mem(h), Me9.Here.pages(h)) == Some{v} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, z, v))):
  match x h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Ss.Here{+m, +r, +g, +new, +old}:
      half.live(own9, y, q, max, st, ps, m, r, g, new, old, live, first, w, d, zs, z, f, at)

def half.of(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +first: Bool, +l: Nat, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +d: Bool, +zs: Gc.Tree, +z: Gc.Tree, +value: Ss.T(Sh.Is.value(z)),
  +g: {Nt.Wds.get(ls, l) == Some{w} : Maybe<&2, Nt.Wd>}, open: MeTz.Opened(own9, h, d, zs, w), +at: {Hp.Tree.at(zs, Af.Half.i(first)) == Some{z} : Maybe<&2, Gc.Tree>}) -> MeTz.Gives(own9, h, Sl.Exp.half(l, first), ls, z):
  match open:
    case Inl{f}:
      MeTz.gives.eq(own9, h, Sl.Exp.half(l, first), ls, z, Me9.Half.run(first, Some{w}, Me9.Here.mem(h), Me9.Here.pages(h)), MeTz.half.exp(own9, h, first, l, ls, w, g), half.here(own9, x, h, live, first, w, d, zs, z, f, at))
    case Inr{+c}:
      +i = Af.Half.i(first)
      +a = Nt.State.exp(SsQ.Here.state(own9, h), Sl.Exp.half(l, first), ls)
      +b = Nt.State.exp(SsQ.Here.state(own9, h), Nt.Exp.load{Nt.Exp.loc{l}, i}, ls)
      MeTz.gives.eq(own9, h, Sl.Exp.half(l, first), ls, z, b,
        Equal.trans(Maybe<&2, Nt.Wd>, a, Me9.Half.run(first, Some{w}, Me9.Here.mem(h), Me9.Here.pages(h)), b, MeTz.half.exp(own9, h, first, l, ls, w, g),
          Equal.trans(Maybe<&2, Nt.Wd>, Me9.Half.run(first, Some{w}, Me9.Here.mem(h), Me9.Here.pages(h)), Me9.Loads(h, i, w), b, Me9.half.point(h, first, d, w, ShQ.pointer.cell(own9, h, Me9.Node(), d, zs, w, c)), Equal.sym(Maybe<&2, Nt.Wd>, b, Me9.Loads(h, i, w), MeTz.load.exp(own9, h, l, i, ls, w, g)))),
        ShQTz.load.cell(own9, x, fine, h, live, Me9.Node(), d, zs, w, c, i, z, at, value, Nt.Exp.loc{l}, ls, MeTz.loc.exp(own9, h, l, ls, w, g)))

def half(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +first: Bool, +l: Nat, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +d: Bool, +zs: Gc.Tree, +z: Gc.Tree, +value: Ss.T(Sh.Is.value(z)),
  +g: {Nt.Wds.get(ls, l) == Some{w} : Maybe<&2, Nt.Wd>}, holds: SsQ.Here.holds(own9, h, Gc.Tree.cell{Me9.Node(), d, zs}, w), +at: {Hp.Tree.at(zs, Af.Half.i(first)) == Some{z} : Maybe<&2, Gc.Tree>}) -> MeTz.Gives(own9, h, Sl.Exp.half(l, first), ls, z):
  half.of(own9, x, fine, h, live, first, l, ls, w, d, zs, z, value, g, MeTz.half.open(own9, h, d, zs, w, holds), at)
