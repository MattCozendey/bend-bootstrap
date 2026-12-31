# sim_array.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Runtime/impl.bend as Rt
import ../../../Runtime/proofs/own_heap.bend as Ow
import ./sim_spec.bend as SsQ
import ../sim_array.bend as Me9
import ../../../Native/impl.bend as Nt
import ../../impl.bend as Sl
import ../sim_spec.bend as Ss
import ../../../Runtime/proofs/arr_spec.bend as A
import ../../../Runtime/proofs/arr_half.bend as Af
import ../../../Runtime/proofs/arr_hold.bend as Ah
import ../../../../Shared/proofs/kit.bend as K
import ./sim_heap.bend as ShQ
import ../../../Flow/impl.bend as Fl
import ../../../Flow/spec.bend as Fs
import ../sim_heap.bend as Sh

def live.most(+own9: Ow.Own, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ow.Live(own9, y, q, max, r, g, new, old)) -> Gc.Le(max, U32.to_nat(Gc.Pages.most())):
  %Ow.max.eq(own9, y, q, max, r, g, new, old, live) : Gc.Le(_, U32.to_nat(Gc.Pages.most()))
  Ow.max.most(g, Ow.engine(own9, y, q, max, r, g, new, old, live))

def half.exp(+own9: Ow.Own, h: Ss.Here, first: Bool, +l: Nat, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, g: {Nt.Wds.get(ls, l) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {Nt.State.exp(SsQ.Here.state(own9, h), Sl.Exp.half(l, first), ls) == Me9.Half.run(first, Some{w}, Me9.Here.mem(h), Me9.Here.pages(h)) : Maybe<&2, Nt.Wd>}:
  match h first:
    case Ss.Here{+m, +r, +e, +new, +old} True{}:
      Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Wd>, y => Me9.Half.run(True{}, y, m, Hp.Eng.pages(e)), Nt.Wds.get(ls, l), Some{w}, g)
    case Ss.Here{+m, +r, +e, +new, +old} False{}:
      Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Wd>, y => Me9.Half.run(False{}, y, m, Hp.Eng.pages(e)), Nt.Wds.get(ls, l), Some{w}, g)

def Is.half(+own9: Ow.Own, +first: Bool, +w: Nt.Wd, +x: Gc.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +pages: Nat) -> Data:
  Hp.Ex(Nt.Wd, v => Gc.And({Me9.Half.run(first, Some{w}, m, pages) == Some{v} : Maybe<&2, Nt.Wd>}, Ow.Holds(own9, x, m, new, old, v)))

def half.arr(+own9: Ow.Own, k: Nat, +first: Bool, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +pages: Nat, +max: Nat, +ds: List<&2, A.Blk>, +a: Nat, +s: Nat, +u: Bool, +d: Bool, +zs: Gc.Tree, +x: Gc.Tree,
  +hm: Gc.Le(max, U32.to_nat(Gc.Pages.most())), +flats: Ow.Flats(own9, m, max), +dir: Ah.Dir.of(m, ds), +h: A.Arr(ds, a, s, k, Gc.Tree.cell{Me9.Node(), d, zs}), +at: {Hp.Tree.at(zs, Af.Half.i(first)) == Some{x} : Maybe<&2, Gc.Tree>}) -> Is.half(own9, first, Nt.Wd.arr{a, s, k, u}, x, m, new, old, pages):
  match k:
    case 0n:
      K.zero.succ(Is.half(own9, first, Nt.Wd.arr{a, s, 0n, u}, x, m, new, old, pages), 0n, K.succ.inj(0n, 1n, Equal.sym(Nat, 2n, 1n, Equal.cong(Nt.Cell, Nat, t => Me9.Cell.count(t), Me9.Node(), Ah.Cell.flat(0n), Ah.arr.kind(ds, a, s, 0n, Me9.Node(), d, zs, h)))))
    case 1n+(+p):
      +v = {Nt.Wd.arr{a, Af.Half(p, s, first), p, False{}} : Nt.Wd}
      +g = {(%at : A.Arr(ds, a, Af.Half(p, s, first), p, Maybe.default(&2, Gc.Tree, _, Gc.Tree.nil{})); Af.half(first, ds, a, s, p, Gc.Tree.cell{Me9.Node(), d, zs}, h)) : A.Arr(ds, a, Af.Half(p, s, first), p, x)}
      (v, (Af.half.op(first, a, s, p, u, Me9.fit(m, max, ds, a, Af.Half(p, s, first), p, x, hm, Ow.flats.arr(own9, m, max, flats), dir, g)), Ow.arr.in(own9, x, m, new, old, ds, a, Af.Half(p, s, first), p, False{}, dir, g)))

def half.flat(+own9: Ow.Own, +first: Bool, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +pages: Nat, +max: Nat, +d: Bool, +zs: Gc.Tree, +w: Nt.Wd, +x: Gc.Tree,
  +hm: Gc.Le(max, U32.to_nat(Gc.Pages.most())), +flats: Ow.Flats(own9, m, max), h: Ah.Flat(Gc.Tree.cell{Me9.Node(), d, zs}, m, w), +at: {Hp.Tree.at(zs, Af.Half.i(first)) == Some{x} : Maybe<&2, Gc.Tree>}) -> Is.half(own9, first, w, x, m, new, old, pages):
  (+ds, (+a, (+s, (+k, (+u, (e, (dir, r))))))) = h
  %Equal.sym(Nt.Wd, w, Nt.Wd.arr{a, s, k, u}, e) : Is.half(own9, first, _, x, m, new, old, pages)
  half.arr(own9, k, first, m, new, old, pages, max, ds, a, s, u, d, zs, x, hm, flats, dir, r, at)

def loc.exp(+own9: Ow.Own, h: Ss.Here, +l: Nat, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, g: {Nt.Wds.get(ls, l) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exp(SsQ.Here.state(own9, h), Nt.Exp.loc{l}, ls) == Some{w} : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{_, _, _, _, _}:
      g

def load.exp(+own9: Ow.Own, h: Ss.Here, +l: Nat, +i: Nat, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, g: {Nt.Wds.get(ls, l) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {Nt.State.exp(SsQ.Here.state(own9, h), Nt.Exp.load{Nt.Exp.loc{l}, i}, ls) == Me9.Loads(h, i, w) : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{+m, +r, +e, +new, +old}:
      Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Wd>, y => Nt.Exp.load.run(m, Hp.Eng.pages(e), y, i), Nt.Wds.get(ls, l), Some{w}, g)

def Gives(+own9: Ow.Own, +h: Ss.Here, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +x: Gc.Tree) -> Data:
  Hp.Ex(Nt.Wd, v => Gc.And({Nt.State.exp(SsQ.Here.state(own9, h), e, ls) == Some{v} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, x, v)))

def gives.eq(+own9: Ow.Own, +h: Ss.Here, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +x: Gc.Tree, +r: Maybe<&2, Nt.Wd>, eq: {Nt.State.exp(SsQ.Here.state(own9, h), e, ls) == r : Maybe<&2, Nt.Wd>}, g: Hp.Ex(Nt.Wd, v => Gc.And({r == Some{v} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, x, v)))) -> Gives(own9, h, e, ls, x):
  (+v, (q, holds)) = g
  (v, (Equal.trans(Maybe<&2, Nt.Wd>, Nt.State.exp(SsQ.Here.state(own9, h), e, ls), r, Some{v}, eq, q), holds))

def Opened(+own9: Ow.Own, h: Ss.Here, +d: Bool, +zs: Gc.Tree, +w: Nt.Wd) -> Data:
  Gc.Alt(Ah.Flat(Gc.Tree.cell{Me9.Node(), d, zs}, Me9.Here.mem(h), w), ShQ.Here.cell(own9, h, Me9.Node(), d, zs, w))

def half.open(+own9: Ow.Own, h: Ss.Here, +d: Bool, +zs: Gc.Tree, +w: Nt.Wd, holds: SsQ.Here.holds(own9, h, Gc.Tree.cell{Me9.Node(), d, zs}, w)) -> Opened(own9, h, d, zs, w):
  match h:
    case Ss.Here{+m, _, _, +new, +old}:
      Ow.open(own9, Me9.Node(), d, zs, m, new, old, w, holds)

def half.live(+own9: Ow.Own, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>,
  +live: SsQ.Here.live(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}), +first: Bool, +w: Nt.Wd, +d: Bool, +zs: Gc.Tree, +z: Gc.Tree, f: Ah.Flat(Gc.Tree.cell{Me9.Node(), d, zs}, m, w), +at: {Hp.Tree.at(zs, Af.Half.i(first)) == Some{z} : Maybe<&2, Gc.Tree>}) ->
  Is.half(own9, first, w, z, m, new, old, Hp.Eng.pages(g)):
  half.flat(own9, first, m, new, old, Hp.Eng.pages(g), max, d, zs, w, z, live.most(own9, y, q, max, r, g, new, old, ShQ.live.out(own9, y, q, max, st, ps, m, r, g, new, old, live)), ShQ.live.flats(own9, y, q, max, st, ps, m, r, g, new, old, live), f, at)

def half.here(+own9: Ow.Own, x: Ss.Fix, h: Ss.Here, live: SsQ.Here.live(own9, x, h), +first: Bool, +w: Nt.Wd, +d: Bool, +zs: Gc.Tree, +z: Gc.Tree, f: Ah.Flat(Gc.Tree.cell{Me9.Node(), d, zs}, Me9.Here.mem(h), w), +at: {Hp.Tree.at(zs, Af.Half.i(first)) == Some{z} : Maybe<&2, Gc.Tree>}) ->
  Hp.Ex(Nt.Wd, v => Gc.And({Me9.Half.run(first, Some{w}, Me9.Here.mem(h), Me9.Here.pages(h)) == Some{v} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, z, v))):
  match x h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Ss.Here{+m, +r, +g, +new, +old}:
      half.live(own9, y, q, max, st, ps, m, r, g, new, old, live, first, w, d, zs, z, f, at)

def half.of(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +first: Bool, +l: Nat, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +d: Bool, +zs: Gc.Tree, +z: Gc.Tree, +value: Ss.T(Sh.Is.value(z)),
  +g: {Nt.Wds.get(ls, l) == Some{w} : Maybe<&2, Nt.Wd>}, open: Opened(own9, h, d, zs, w), +at: {Hp.Tree.at(zs, Af.Half.i(first)) == Some{z} : Maybe<&2, Gc.Tree>}) -> Gives(own9, h, Sl.Exp.half(l, first), ls, z):
  match open:
    case Inl{f}:
      gives.eq(own9, h, Sl.Exp.half(l, first), ls, z, Me9.Half.run(first, Some{w}, Me9.Here.mem(h), Me9.Here.pages(h)), half.exp(own9, h, first, l, ls, w, g), half.here(own9, x, h, live, first, w, d, zs, z, f, at))
    case Inr{+c}:
      +i = Af.Half.i(first)
      +a = Nt.State.exp(SsQ.Here.state(own9, h), Sl.Exp.half(l, first), ls)
      +b = Nt.State.exp(SsQ.Here.state(own9, h), Nt.Exp.load{Nt.Exp.loc{l}, i}, ls)
      gives.eq(own9, h, Sl.Exp.half(l, first), ls, z, b,
        Equal.trans(Maybe<&2, Nt.Wd>, a, Me9.Half.run(first, Some{w}, Me9.Here.mem(h), Me9.Here.pages(h)), b, half.exp(own9, h, first, l, ls, w, g),
          Equal.trans(Maybe<&2, Nt.Wd>, Me9.Half.run(first, Some{w}, Me9.Here.mem(h), Me9.Here.pages(h)), Me9.Loads(h, i, w), b, Me9.half.point(h, first, d, w, ShQ.pointer.cell(own9, h, Me9.Node(), d, zs, w, c)), Equal.sym(Maybe<&2, Nt.Wd>, b, Me9.Loads(h, i, w), load.exp(own9, h, l, i, ls, w, g)))),
        ShQ.load.cell(own9, x, fine, h, live, Me9.Node(), d, zs, w, c, i, z, at, value, Nt.Exp.loc{l}, ls, loc.exp(own9, h, l, ls, w, g)))

def half(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +first: Bool, +l: Nat, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +d: Bool, +zs: Gc.Tree, +z: Gc.Tree, +value: Ss.T(Sh.Is.value(z)),
  +g: {Nt.Wds.get(ls, l) == Some{w} : Maybe<&2, Nt.Wd>}, holds: SsQ.Here.holds(own9, h, Gc.Tree.cell{Me9.Node(), d, zs}, w), +at: {Hp.Tree.at(zs, Af.Half.i(first)) == Some{z} : Maybe<&2, Gc.Tree>}) -> Gives(own9, h, Sl.Exp.half(l, first), ls, z):
  half.of(own9, x, fine, h, live, first, l, ls, w, d, zs, z, value, g, half.open(own9, h, d, zs, w, holds), at)
