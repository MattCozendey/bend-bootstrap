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
import ../../../Shared/proofs/split.bend as By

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

def live.most(-y: Rt.Layout, -q: Gc.Lim, +max: Nat, -r: Gc.Regs, +g: Hp.Eng, -new: List<&2, Gc.Spot>, -old: List<&2, Gc.Spot>, live: Hp.Live(y, q, max, r, g, new, old)) -> Gc.Le(max, U32.to_nat(Gc.Pages.most())):
  (h, (_, e)) = live
  %e : Gc.Le(_, U32.to_nat(Gc.Pages.most()))
  {\{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => m => Ft.upto.le(Hp.Eng.max(g), Gc.Pages.most(), m); \{}}; \{}}; \{}}; \{}} : @h2: Gc.Heap(y, Hp.State.of(Nil{}, r, g), r, new, old) -> Gc.Le(Hp.Eng.max(g), U32.to_nat(Gc.Pages.most()))}(h)

# the word that Exp.half gives, for the word w of the array
def Half.run(+first: Bool, +w: Maybe<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +pages: Nat) -> Maybe<&2, Nt.Wd>:
  Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.arr{}, w, Some{Nt.Wd.none{}}), Nt.Exp.op.run(Af.Half.op(first), w, Some{Nt.Wd.none{}}), Nt.Exp.load.run(m, pages, w, Af.Half.i(first)))

def half.exp(h: Ss.Here, first: Bool, +l: Nat, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, g: {Nt.Wds.get(ls, l) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  {Nt.State.exp(Ss.Here.state(h), Sl.Exp.half(l, first), ls) == Half.run(first, Some{w}, Here.mem(h), Here.pages(h)) : Maybe<&2, Nt.Wd>}:
  match h first:
    case Ss.Here{+m, _, +e, _, _} True{}:
      Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Wd>, y => Half.run(first, y, m, Hp.Eng.pages(e)), Nt.Wds.get(ls, l), Some{w}, g)
    case Ss.Here{+m, _, +e, _, _} False{}:
      Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Wd>, y => Half.run(first, y, m, Hp.Eng.pages(e)), Nt.Wds.get(ls, l), Some{w}, g)

# Half of a flat array
# --------------------

def Is.half(+first: Bool, +w: Nt.Wd, +x: Gc.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +pages: Nat) -> Data:
  Hp.Ex(Nt.Wd, v => Gc.And({Half.run(first, Some{w}, m, pages) == Some{v} : Maybe<&2, Nt.Wd>}, Ah.Holds(x, m, new, old, v)))

# Half of a cell
# --------------

def loc.exp(h: Ss.Here, +l: Nat, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, g: {Nt.Wds.get(ls, l) == Some{w} : Maybe<&2, Nt.Wd>}) -> {Nt.State.exp(Ss.Here.state(h), Nt.Exp.loc{l}, ls) == Some{w} : Maybe<&2, Nt.Wd>}:
  match h:
    case Ss.Here{_, _, _, _, _}:
      g

def Loads(+h: Ss.Here, +i: Nat, +w: Nt.Wd) -> Maybe<&2, Nt.Wd>:
  Nt.Exp.load.run(Here.mem(h), Here.pages(h), Some{w}, i)

# e gives a word that holds x
def Gives(+h: Ss.Here, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +x: Gc.Tree) -> Data:
  Hp.Ex(Nt.Wd, v => Gc.And({Nt.State.exp(Ss.Here.state(h), e, ls) == Some{v} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, x, v)))

def gives.eq(+h: Ss.Here, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +x: Gc.Tree, +r: Maybe<&2, Nt.Wd>, eq: {Nt.State.exp(Ss.Here.state(h), e, ls) == r : Maybe<&2, Nt.Wd>}, g: Hp.Ex(Nt.Wd, v => Gc.And({r == Some{v} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, x, v)))) -> Gives(h, e, ls, x):
  (+v, (q, holds)) = g
  (v, (Equal.trans(Maybe<&2, Nt.Wd>, Nt.State.exp(Ss.Here.state(h), e, ls), r, Some{v}, eq, q), holds))

def Opened(h: Ss.Here, +d: Bool, +zs: Gc.Tree, +w: Nt.Wd) -> Data:
  Gc.Alt(Ah.Flat(Gc.Tree.cell{Node(), d, zs}, Here.mem(h), w), Sh.Here.cell(h, Node(), d, zs, w))

def half.here(x: Ss.Fix, h: Ss.Here, +live: Ss.Here.live(x, h), +first: Bool, +w: Nt.Wd, +d: Bool, +zs: Gc.Tree, +z: Gc.Tree, f: Ah.Flat(Gc.Tree.cell{Node(), d, zs}, Here.mem(h), w), +at: {Hp.Tree.at(zs, Af.Half.i(first)) == Some{z} : Maybe<&2, Gc.Tree>}) ->
  Hp.Ex(Nt.Wd, v => Gc.And({Half.run(first, Some{w}, Here.mem(h), Here.pages(h)) == Some{v} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, z, v))):
  match x h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Ss.Here{+m, +r, +g, +new, +old}:
      (+ds, (+a, (+s, (+k, (+u, (e, (+dir, r2))))))) = f
      %Equal.sym(Nt.Wd, w, Nt.Wd.arr{a, s, k, u}, e) : Is.half(first, _, z, m, new, old, Hp.Eng.pages(g))
      By.nat(k, k2 => @+h2: A.Arr(ds, a, s, k2, Gc.Tree.cell{Node(), d, zs}) -> Is.half(first, Nt.Wd.arr{a, s, k2, u}, z, m, new, old, Hp.Eng.pages(g)), +h2 => K.zero.succ(Is.half(first, Nt.Wd.arr{a, s, 0n, u}, z, m, new, old, Hp.Eng.pages(g)), 0n, K.succ.inj(0n, 1n, Equal.sym(Nat, 2n, 1n, Equal.cong(Nt.Cell, Nat, t => Cell.count(t), Node(), Ah.Cell.flat(0n), Ah.arr.kind(ds, a, s, 0n, Node(), d, zs, h2))))), +p => +h2 => (+v2 = {Nt.Wd.arr{a, Af.Half(p, s, first), p, False{}} : Nt.Wd}; +g2 = {(%at : A.Arr(ds, a, Af.Half(p, s, first), p, Maybe.default(&2, Gc.Tree, _, Gc.Tree.nil{})); Af.half(first, ds, a, s, p, Gc.Tree.cell{Node(), d, zs}, h2)) : A.Arr(ds, a, Af.Half(p, s, first), p, z)}; (v2, (Af.half.op(first, a, s, p, u, {\{Tuple: +es => +flat => \{Tuple: +top => \{Tuple: _ => one => (+f2 = Nt.Mem.get(m, Nt.Flat.at()); Af.fit(f2, es, max, a, Af.Half(p, s, first), p, z, live.most(y, q, max, r, g, new, old, Sh.live.out(y, q, max, st, ps, m, r, g, new, old, live)), flat, (%Ao.dir.same(f2, ds, es, top, max, one, flat) : A.Arr(_, a, Af.Half(p, s, first), p, z); g2))); \{}}; \{}}; \{}} : @flats2: Ah.Flats(m, max) -> @dir2: Ah.Dir.of(m, ds) -> {Nt.Wd.fit(Nt.Wd.arr{a, Af.Half(p, s, first), p, False{}}) == Some{Nt.Wd.arr{a, Af.Half(p, s, first), p, False{}}} : Maybe<&2, Nt.Wd>}}(Sh.live.flats(y, q, max, st, ps, m, r, g, new, old, live), dir)), Ah.arr.in(z, m, new, old, ds, a, Af.Half(p, s, first), p, False{}, dir, g2)))))(r2)

# LAW: a word for a field of a node
def half(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +first: Bool, +l: Nat, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +d: Bool, +zs: Gc.Tree, +z: Gc.Tree, +value: Ss.T(Sh.Is.value(z)),
  +g: {Nt.Wds.get(ls, l) == Some{w} : Maybe<&2, Nt.Wd>}, holds: Ss.Here.holds(h, Gc.Tree.cell{Node(), d, zs}, w), +at: {Hp.Tree.at(zs, Af.Half.i(first)) == Some{z} : Maybe<&2, Gc.Tree>}) -> Gives(h, Sl.Exp.half(l, first), ls, z):
  {\{Inl: f => gives.eq(h, Sl.Exp.half(l, first), ls, z, Half.run(first, Some{w}, Here.mem(h), Here.pages(h)), half.exp(h, first, l, ls, w, g), half.here(x, h, live, first, w, d, zs, z, f, at)); \{Inr: +c => (+i = Af.Half.i(first); +a = Nt.State.exp(Ss.Here.state(h), Sl.Exp.half(l, first), ls); +b = Nt.State.exp(Ss.Here.state(h), Nt.Exp.load{Nt.Exp.loc{l}, i}, ls); gives.eq(h, Sl.Exp.half(l, first), ls, z, b, Equal.trans(Maybe<&2, Nt.Wd>, a, Half.run(first, Some{w}, Here.mem(h), Here.pages(h)), b, half.exp(h, first, l, ls, w, g), Equal.trans(Maybe<&2, Nt.Wd>, Half.run(first, Some{w}, Here.mem(h), Here.pages(h)), Loads(h, i, w), b, {\{Tuple: +a2 => \{Tuple: +u => e2 => (%Equal.sym(Nt.Wd, w, Nt.Wd.ptr{Node(), d, a2, u}, e2) : {Half.run(first, Some{_}, Here.mem(h), Here.pages(h)) == Loads(h, Af.Half.i(first), _) : Maybe<&2, Nt.Wd>}; By.bool(first, first2 => {Half.run(first2, Some{Nt.Wd.ptr{Node(), d, a2, u}}, Here.mem(h), Here.pages(h)) == Loads(h, Af.Half.i(first2), Nt.Wd.ptr{Node(), d, a2, u}) : Maybe<&2, Nt.Wd>}, {==}, {==})); \{}}; \{}} : @p2: Hp.Ex(Nat, a3 => Hp.Ex(Bool, u2 => {w == Nt.Wd.ptr{Node(), d, a3, u2} : Nt.Wd})) -> {Half.run(first, Some{w}, Here.mem(h), Here.pages(h)) == Loads(h, Af.Half.i(first), w) : Maybe<&2, Nt.Wd>}}(Sh.pointer.cell(h, Node(), d, zs, w, c)), Equal.sym(Maybe<&2, Nt.Wd>, b, Loads(h, i, w), {\{Ss.Here: +m2 => _ => +e => _ => _ => Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Wd>, y => Nt.Exp.load.run(m2, Hp.Eng.pages(e), y, i), Nt.Wds.get(ls, l), Some{w}, g); \{}} : @h22: Ss.Here -> {Nt.State.exp(Ss.Here.state(h22), Nt.Exp.load{Nt.Exp.loc{l}, i}, ls) == Loads(h22, i, w) : Maybe<&2, Nt.Wd>}}(h)))), Sh.load.cell(x, fine, h, live, Node(), d, zs, w, c, i, z, at, value, Nt.Exp.loc{l}, ls, loc.exp(h, l, ls, w, g)))); \{}}} : @open2: Opened(h, d, zs, w) -> Gives(h, Sl.Exp.half(l, first), ls, z)}({\{Ss.Here: +m => _ => _ => +new => +old => holds2 => Ah.open(Node(), d, zs, m, new, old, w, holds2); \{}} : @h2: Ss.Here -> @holds2: Ss.Here.holds(h2, Gc.Tree.cell{Node(), d, zs}, w) -> Opened(h2, d, zs, w)}(h, holds))
