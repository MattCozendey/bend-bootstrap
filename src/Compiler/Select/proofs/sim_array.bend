# selection: the halves of an array
# =================================
#
# A word for a node is a cell or a flat array. Exp.half gives a word for each of its two
# fields, of the one and of the other.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/arr_spec.bend as A
import ../../Runtime/proofs/arr_one.bend as Ao
import ../../Runtime/proofs/arr_half.bend as Af
import ../../Runtime/proofs/gc_fits.bend as Ft
import ../../Runtime/proofs/arr_hold.bend as Ah
import ./sim_spec.bend as Ss
import ./sim_heap.bend as Sh

def Node() -> Nt.Cell:
  Nt.Cell.ctor{Sl.Name.node(), 2n}

def Cell.count(t: Nt.Cell) -> Nat:
  match t:
    case Nt.Cell.ctor{_, n}:
      n
    case _:
      0n

def Here.mem(h: Ss.Here) -> List<&2, Nt.Wd>:
  match h:
    case Ss.Here{m, _, _, _, _}:
      m

def Here.pages(h: Ss.Here) -> Nat:
  match h:
    case Ss.Here{_, _, g, _, _}:
      Hp.Eng.pages(g)

# the pages that a memory can have
def heap.most(-y: Rt.Layout, -r: Gc.Regs, +g: Hp.Eng, -new: List<&2, Gc.Spot>, -old: List<&2, Gc.Spot>, h: Gc.Heap(y, Hp.State.of(Nil{}, r, g), r, new, old)) -> Gc.Le(Hp.Eng.max(g), U32.to_nat(Gc.Pages.most())):
  (_, (_, (_, (_, m)))) = h
  Ft.upto.le(Hp.Eng.max(g), Gc.Pages.most(), m)

def live.most(-y: Rt.Layout, -q: Gc.Lim, +max: Nat, -r: Gc.Regs, +g: Hp.Eng, -new: List<&2, Gc.Spot>, -old: List<&2, Gc.Spot>, live: Hp.Live(y, q, max, r, g, new, old)) -> Gc.Le(max, U32.to_nat(Gc.Pages.most())):
  (h, (_, e)) = live
  %e : Gc.Le(_, U32.to_nat(Gc.Pages.most()))
  heap.most(y, r, g, new, old, h)

def fit.of(+f: Nt.Wd, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +top: Nat, +max: Nat, +a: Nat, +s: Nat, +k: Nat, +z: Gc.Tree, +hm: Gc.Le(max, U32.to_nat(Gc.Pages.most())), +flat: A.Flat.is(f, es, max), one: A.Flat.is(f, ds, top), +h: A.Arr(ds, a, s, k, z)) ->
  {Nt.Wd.fit(Nt.Wd.arr{a, s, k, False{}}) == Some{Nt.Wd.arr{a, s, k, False{}}} : Maybe<&2, Nt.Wd>}:
  Af.fit(f, es, max, a, s, k, z, hm, flat, (%Ao.dir.same(f, ds, es, top, max, one, flat) : A.Arr(_, a, s, k, z); h))

# a flat array that is there has a word that fits
def fit(+m: List<&2, Nt.Wd>, +max: Nat, +ds: List<&2, A.Blk>, +a: Nat, +s: Nat, +k: Nat, +z: Gc.Tree, +hm: Gc.Le(max, U32.to_nat(Gc.Pages.most())), flats: Ah.Flats(m, max), dir: Ah.Dir.of(m, ds), +h: A.Arr(ds, a, s, k, z)) ->
  {Nt.Wd.fit(Nt.Wd.arr{a, s, k, False{}}) == Some{Nt.Wd.arr{a, s, k, False{}}} : Maybe<&2, Nt.Wd>}:
  (+es, flat) = flats
  (+top, (_, one)) = dir
  +f = Nt.Mem.get(m, Nt.Flat.at())
  fit.of(f, ds, es, top, max, a, s, k, z, hm, flat, one, h)

# the word that Exp.half gives, for the word w of the array
def Half.run(+first: Bool, +w: Maybe<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +pages: Nat) -> Maybe<&2, Nt.Wd>:
  Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.arr{}, w, Some{Nt.Wd.none{}}), Nt.Exp.op.run(Af.Half.op(first), w, Some{Nt.Wd.none{}}), Nt.Exp.load.run(m, pages, w, Af.Half.i(first)))

def half.exp(h: Ss.Here, first: Bool, +l: Nat, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, g: {Nt.Wds.get(ls, l) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {Nt.State.exp(Ss.Here.state(h), Sl.Exp.half(l, first), ls) == Half.run(first, Some{w}, Here.mem(h), Here.pages(h)) : Maybe<&2, Nt.Wd>}:
  match h first:
    case Ss.Here{+m, +r, +e, +new, +old} True{}:
      Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Wd>, y => Half.run(True{}, y, m, Hp.Eng.pages(e)), Nt.Wds.get(ls, l), Some{w}, g)
    case Ss.Here{+m, +r, +e, +new, +old} False{}:
      Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Wd>, y => Half.run(False{}, y, m, Hp.Eng.pages(e)), Nt.Wds.get(ls, l), Some{w}, g)

# Half of a flat array
# --------------------

def Is.half(+first: Bool, +w: Nt.Wd, +x: Gc.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +pages: Nat) -> Data:
  Hp.Ex(Nt.Wd, v => Gc.And({Half.run(first, Some{w}, m, pages) == Some{v} : Maybe<&2, Nt.Wd>}, Ah.Holds(x, m, new, old, v)))

def half.arr(k: Nat, +first: Bool, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +pages: Nat, +max: Nat, +ds: List<&2, A.Blk>, +a: Nat, +s: Nat, +u: Bool, +d: Bool, +zs: Gc.Tree, +x: Gc.Tree,
  +hm: Gc.Le(max, U32.to_nat(Gc.Pages.most())), +flats: Ah.Flats(m, max), +dir: Ah.Dir.of(m, ds), +h: A.Arr(ds, a, s, k, Gc.Tree.cell{Node(), d, zs}), +at: {Hp.Tree.at(zs, Af.Half.i(first)) == Some{x} : Maybe<&2, Gc.Tree>}) -> Is.half(first, Nt.Wd.arr{a, s, k, u}, x, m, new, old, pages):
  match k:
    case 0n:
      K.zero.succ(Is.half(first, Nt.Wd.arr{a, s, 0n, u}, x, m, new, old, pages), 0n, K.succ.inj(0n, 1n, Equal.sym(Nat, 2n, 1n, Equal.cong(Nt.Cell, Nat, t => Cell.count(t), Node(), Ah.Cell.flat(0n), Ah.arr.kind(ds, a, s, 0n, Node(), d, zs, h)))))
    case 1n+(+p):
      +v = {Nt.Wd.arr{a, Af.Half(p, s, first), p, False{}} : Nt.Wd}
      +g = {(%at : A.Arr(ds, a, Af.Half(p, s, first), p, Maybe.default(&2, Gc.Tree, _, Gc.Tree.nil{})); Af.half(first, ds, a, s, p, Gc.Tree.cell{Node(), d, zs}, h)) : A.Arr(ds, a, Af.Half(p, s, first), p, x)}
      (v, (Af.half.op(first, a, s, p, u, fit(m, max, ds, a, Af.Half(p, s, first), p, x, hm, flats, dir, g)), Ah.arr.in(x, m, new, old, ds, a, Af.Half(p, s, first), p, False{}, dir, g)))

def half.flat(+first: Bool, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +pages: Nat, +max: Nat, +d: Bool, +zs: Gc.Tree, +w: Nt.Wd, +x: Gc.Tree,
  +hm: Gc.Le(max, U32.to_nat(Gc.Pages.most())), +flats: Ah.Flats(m, max), h: Ah.Flat(Gc.Tree.cell{Node(), d, zs}, m, w), +at: {Hp.Tree.at(zs, Af.Half.i(first)) == Some{x} : Maybe<&2, Gc.Tree>}) -> Is.half(first, w, x, m, new, old, pages):
  (+ds, (+a, (+s, (+k, (+u, (e, (dir, r))))))) = h
  %Equal.sym(Nt.Wd, w, Nt.Wd.arr{a, s, k, u}, e) : Is.half(first, _, x, m, new, old, pages)
  half.arr(k, first, m, new, old, pages, max, ds, a, s, u, d, zs, x, hm, flats, dir, r, at)

# Half of a cell
# --------------

def loc.exp(h: Ss.Here, +l: Nat, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, g: {Nt.Wds.get(ls, l) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exp(Ss.Here.state(h), Nt.Exp.loc{l}, ls) == Some{w} : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{_, _, _, _, _}:
      g

def Loads(+h: Ss.Here, +i: Nat, +w: Nt.Wd) -> Maybe<&2, Nt.Wd>:
  Nt.Exp.load.run(Here.mem(h), Here.pages(h), Some{w}, i)

def load.exp(h: Ss.Here, +l: Nat, +i: Nat, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, g: {Nt.Wds.get(ls, l) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {Nt.State.exp(Ss.Here.state(h), Nt.Exp.load{Nt.Exp.loc{l}, i}, ls) == Loads(h, i, w) : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{+m, +r, +e, +new, +old}:
      Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Wd>, y => Nt.Exp.load.run(m, Hp.Eng.pages(e), y, i), Nt.Wds.get(ls, l), Some{w}, g)

def half.ptr(+h: Ss.Here, first: Bool, +d: Bool, +a: Nat, +u: Bool) -> {Half.run(first, Some{Nt.Wd.ptr{Node(), d, a, u}}, Here.mem(h), Here.pages(h)) == Loads(h, Af.Half.i(first), Nt.Wd.ptr{Node(), d, a, u}) : Maybe<&2, Nt.Wd>}:
  match first:
    case True{}:
      {==}
    case False{}:
      {==}

def half.point(+h: Ss.Here, +first: Bool, +d: Bool, +w: Nt.Wd, p: Hp.Ex(Nat, a => Hp.Ex(Bool, u => {w == Nt.Wd.ptr{Node(), d, a, u} : Nt.Wd}))) -> {Half.run(first, Some{w}, Here.mem(h), Here.pages(h)) == Loads(h, Af.Half.i(first), w) : Maybe<&2, Nt.Wd>}:
  (+a, (+u, e)) = p
  %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{Node(), d, a, u}, e) : {Half.run(first, Some{_}, Here.mem(h), Here.pages(h)) == Loads(h, Af.Half.i(first), _) : Maybe<&2, Nt.Wd>}
  half.ptr(h, first, d, a, u)

# e gives a word that holds x
def Gives(+h: Ss.Here, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +x: Gc.Tree) -> Data:
  Hp.Ex(Nt.Wd, v => Gc.And({Nt.State.exp(Ss.Here.state(h), e, ls) == Some{v} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, x, v)))

def gives.eq(+h: Ss.Here, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +x: Gc.Tree, +r: Maybe<&2, Nt.Wd>, eq: {Nt.State.exp(Ss.Here.state(h), e, ls) == r : Maybe<&2, Nt.Wd>}, g: Hp.Ex(Nt.Wd, v => Gc.And({r == Some{v} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, x, v)))) -> Gives(h, e, ls, x):
  (+v, (q, holds)) = g
  (v, (Equal.trans(Maybe<&2, Nt.Wd>, Nt.State.exp(Ss.Here.state(h), e, ls), r, Some{v}, eq, q), holds))

def Opened(h: Ss.Here, +d: Bool, +zs: Gc.Tree, +w: Nt.Wd) -> Data:
  Gc.Alt(Ah.Flat(Gc.Tree.cell{Node(), d, zs}, Here.mem(h), w), Sh.Here.cell(h, Node(), d, zs, w))

def half.open(h: Ss.Here, +d: Bool, +zs: Gc.Tree, +w: Nt.Wd, holds: Ss.Here.holds(h, Gc.Tree.cell{Node(), d, zs}, w)) -> Opened(h, d, zs, w):
  match h:
    case Ss.Here{+m, _, _, +new, +old}:
      Ah.open(Node(), d, zs, m, new, old, w, holds)

def half.live(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>,
  +live: Ss.Here.live(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}), +first: Bool, +w: Nt.Wd, +d: Bool, +zs: Gc.Tree, +z: Gc.Tree, f: Ah.Flat(Gc.Tree.cell{Node(), d, zs}, m, w), +at: {Hp.Tree.at(zs, Af.Half.i(first)) == Some{z} : Maybe<&2, Gc.Tree>}) ->
  Is.half(first, w, z, m, new, old, Hp.Eng.pages(g)):
  half.flat(first, m, new, old, Hp.Eng.pages(g), max, d, zs, w, z, live.most(y, q, max, r, g, new, old, Sh.live.out(y, q, max, st, ps, m, r, g, new, old, live)), Sh.live.flats(y, q, max, st, ps, m, r, g, new, old, live), f, at)

def half.here(x: Ss.Fix, h: Ss.Here, live: Ss.Here.live(x, h), +first: Bool, +w: Nt.Wd, +d: Bool, +zs: Gc.Tree, +z: Gc.Tree, f: Ah.Flat(Gc.Tree.cell{Node(), d, zs}, Here.mem(h), w), +at: {Hp.Tree.at(zs, Af.Half.i(first)) == Some{z} : Maybe<&2, Gc.Tree>}) ->
  Hp.Ex(Nt.Wd, v => Gc.And({Half.run(first, Some{w}, Here.mem(h), Here.pages(h)) == Some{v} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, z, v))):
  match x h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Ss.Here{+m, +r, +g, +new, +old}:
      half.live(y, q, max, st, ps, m, r, g, new, old, live, first, w, d, zs, z, f, at)

def half.of(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +first: Bool, +l: Nat, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +d: Bool, +zs: Gc.Tree, +z: Gc.Tree, +value: Ss.T(Sh.Is.value(z)),
  +g: {Nt.Wds.get(ls, l) == Some{w} : Maybe<&2, Nt.Wd>}, open: Opened(h, d, zs, w), +at: {Hp.Tree.at(zs, Af.Half.i(first)) == Some{z} : Maybe<&2, Gc.Tree>}) -> Gives(h, Sl.Exp.half(l, first), ls, z):
  match open:
    case Inl{f}:
      gives.eq(h, Sl.Exp.half(l, first), ls, z, Half.run(first, Some{w}, Here.mem(h), Here.pages(h)), half.exp(h, first, l, ls, w, g), half.here(x, h, live, first, w, d, zs, z, f, at))
    case Inr{+c}:
      +i = Af.Half.i(first)
      +a = Nt.State.exp(Ss.Here.state(h), Sl.Exp.half(l, first), ls)
      +b = Nt.State.exp(Ss.Here.state(h), Nt.Exp.load{Nt.Exp.loc{l}, i}, ls)
      gives.eq(h, Sl.Exp.half(l, first), ls, z, b,
        Equal.trans(Maybe<&2, Nt.Wd>, a, Half.run(first, Some{w}, Here.mem(h), Here.pages(h)), b, half.exp(h, first, l, ls, w, g),
          Equal.trans(Maybe<&2, Nt.Wd>, Half.run(first, Some{w}, Here.mem(h), Here.pages(h)), Loads(h, i, w), b, half.point(h, first, d, w, Sh.pointer.cell(h, Node(), d, zs, w, c)), Equal.sym(Maybe<&2, Nt.Wd>, b, Loads(h, i, w), load.exp(h, l, i, ls, w, g)))),
        Sh.load.cell(x, fine, h, live, Node(), d, zs, w, c, i, z, at, value, Nt.Exp.loc{l}, ls, loc.exp(h, l, ls, w, g)))

# LAW: a word for a field of a node
def half(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +first: Bool, +l: Nat, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +d: Bool, +zs: Gc.Tree, +z: Gc.Tree, +value: Ss.T(Sh.Is.value(z)),
  +g: {Nt.Wds.get(ls, l) == Some{w} : Maybe<&2, Nt.Wd>}, holds: Ss.Here.holds(h, Gc.Tree.cell{Node(), d, zs}, w), +at: {Hp.Tree.at(zs, Af.Half.i(first)) == Some{z} : Maybe<&2, Gc.Tree>}) -> Gives(h, Sl.Exp.half(l, first), ls, z):
  half.of(x, fine, h, live, first, l, ls, w, d, zs, z, value, g, half.open(h, d, zs, w, holds), at)
