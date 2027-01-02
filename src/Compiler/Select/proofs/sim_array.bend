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
import ./rt_kit.bend as Srt_kit
import ../../Runtime/proofs/terms.bend as Te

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

def live.most(-y: Rt.Layout, -q: Gc.Lim, +max: Nat, -r: Gc.Regs, +g: Hp.Eng, -new: List<&2, Gc.Spot>, -old: List<&2, Gc.Spot>, live: Hp.Live(y, q, max, r, g, new, old)) -> Gc.le.most(max):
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

def Loads(+h: Ss.Here, +i: Nat, +w: Nt.Wd) -> Maybe<&2, Nt.Wd>:
  Nt.Exp.load.run(Here.mem(h), Here.pages(h), Some{w}, i)

# e gives a word that holds x
def Gives(+h: Ss.Here, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +x: Gc.Tree) -> Data:
  Hp.Ex(Nt.Wd, v => Gc.And({Ss.exp.state(h, e, ls) == Some{v} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, x, v)))

def gives.eq(+h: Ss.Here, +e: Nt.Exp, +ls: List<&2, Nt.Wd>, +x: Gc.Tree, +r: Maybe<&2, Nt.Wd>, eq: {Ss.exp.state(h, e, ls) == r : Maybe<&2, Nt.Wd>}, g: Hp.Ex(Nt.Wd, v => Gc.And({r == Some{v} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, x, v)))) -> Gives(h, e, ls, x):
  (+v, (q, holds)) = g
  (v, (Equal.trans(Maybe<&2, Nt.Wd>, Ss.exp.state(h, e, ls), r, Some{v}, eq, q), holds))

def Opened(h: Ss.Here, +d: Bool, +zs: Gc.Tree, +w: Nt.Wd) -> Data:
  Gc.Alt(Ah.Flat(Gc.Tree.cell{Node(), d, zs}, Here.mem(h), w), Sh.Here.cell(h, Node(), d, zs, w))

def half.here(x: Ss.Fix, h: Ss.Here, +live: Ss.Here.live(x, h), +first: Bool, +w: Nt.Wd, +d: Bool, +zs: Gc.Tree, +z: Gc.Tree, f: Ah.Flat(Gc.Tree.cell{Node(), d, zs}, Here.mem(h), w), +at: {Hp.Tree.at(zs, Af.Half.i(first)) == Some{z} : Maybe<&2, Gc.Tree>}) ->
  Hp.Ex(Nt.Wd, v => Gc.And({Half.run(first, Some{w}, Here.mem(h), Here.pages(h)) == Some{v} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, z, v))):
  match x h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Ss.Here{+m, +r, +g, +new, +old}:
      (+ds, (+a, (+s, (+k, (+u, (e, (+dir, r2))))))) = f
      -t3 = Te.default.raw(m)
      -t1 = Nt.Flat.ws(t3)
      -t8 = Maybe.default(&2, Nt.Wd, Nt.Wds.get(t1, 1n), Nt.Wd.num{0n})
      -t7 = Maybe.default(&2, Nt.Wd, Nt.Wds.get(t1, 5n), Nt.Wd.num{0n})
      -t6 = Maybe.default(&2, Nt.Wd, Nt.Wds.get(t1, 3n), Nt.Wd.num{0n})
      -t5 = Maybe.default(&2, Nt.Wd, Nt.Wds.get(t1, 2n), Nt.Wd.num{0n})
      -t4 = Maybe.default(&2, Nt.Wd, Nt.Wds.get(t1, 0n), Nt.Wd.num{0n})
      %Equal.sym(Nt.Wd, w, Nt.Wd.arr{a, s, k, u}, e) : Is.half(first, _, z, m, new, old, Hp.Eng.pages(g))
      By.nat(k, k2 => @+h2: A.Arr(ds, a, s, k2, Gc.Tree.cell{Node(), d, zs}) -> Is.half(first, Nt.Wd.arr{a, s, k2, u}, z, m, new, old, Hp.Eng.pages(g)), +h2 => K.zero.succ(Is.half(first, Nt.Wd.arr{a, s, 0n, u}, z, m, new, old, Hp.Eng.pages(g)), 0n, K.succ.inj(0n, 1n, Equal.sym(Nat, 2n, 1n, (%Ah.arr.kind(ds, a, s, 0n, Node(), d, zs, h2) : {Cell.count(Node()) == Cell.count(_) : Nat}; {==})))), +p => h2 => (+t2: Nt.Wd = Nt.Wd.arr{a, Af.Half(p, s, first), p, False{}}; (+v2 = {t2 : Nt.Wd}; +g2 = {(%at : A.Arr(ds, a, Af.Half(p, s, first), p, Maybe.default(&2, Gc.Tree, _, Gc.Tree.nil{})); Af.half(first, ds, a, s, p, Gc.Tree.cell{Node(), d, zs}, h2)) : A.Arr(ds, a, Af.Half(p, s, first), p, z)}; (v2, (Af.half.op(first, a, s, p, u, {\{Tuple: +es => flat_c => (+flat = {flat_c : Sigma<&2, &2, A.Dir.in(es, t1), _ => Sigma<&2, &2, Sigma<&2, &2, Either<&2, &2, Sigma<&2, &2, {t4 == Nt.Wd.num{0n} : Nt.Wd}, _ => {es == [] : List<&2, A.Blk>}>, {t4 == Nt.Wd.num{A.Dir.end(es)} : Nt.Wd}>, _ => Sigma<&2, &2, Either<&2, &2, Sigma<&2, &2, {t5 == Nt.Wd.num{0n} : Nt.Wd}, _ => {t6 == Nt.Wd.num{0n} : Nt.Wd}>, Sigma<&2, &2, Nat, b => Sigma<&2, &2, Nat, n => Sigma<&2, &2, A.Dir.has(es, b, A.Gap{n}), _ => Sigma<&2, &2, {t5 == Nt.Wd.num{b} : Nt.Wd}, _ => {t6 == Nt.Wd.num{2n+Nat.add(n, b)} : Nt.Wd}>>>>>, _ => Sigma<&2, &2, Sigma<&2, &2, Nat, n => Sigma<&2, &2, {Maybe.default(&2, Nt.Wd, Nt.Wds.get(t1, 4n), Nt.Wd.num{0n}) == Nt.Wd.num{n} : Nt.Wd}, _ => {Te.is_eq.of2(n) == True{} : Bool}>>, _ => Sigma<&2, &2, Sigma<&2, &2, Either<&2, &2, {t7 == Nt.Wd.num{0n} : Nt.Wd}, Sigma<&2, &2, Nat, c => Sigma<&2, &2, Nat, n => Sigma<&2, &2, List<&2, A.Ent>, vs => Sigma<&2, &2, A.Dir.has(es, c, A.Log{n, vs}), _ => {t7 == Nt.Wd.num{c} : Nt.Wd}>>>>>, _ => Sigma<&2, &2, A.Dir.linked(es, es), _ => {Cmp.is_le(Nat.cmp(A.Dir.vers(es), A.Dir.ents(es))) == True{} : Bool}>>, _ => Sigma<&2, &2, Nat, n => Sigma<&2, &2, {Maybe.default(&2, Nt.Wd, Nt.Wds.get(t1, 6n), Nt.Wd.num{0n}) == Nt.Wd.num{n} : Nt.Wd}, _ => {Te.is_eq.of2(n) == True{} : Bool}>>>>>>, _ => Sigma<&2, &2, Either<&2, &2, Sigma<&2, &2, {t8 == Nt.Wd.num{0n} : Nt.Wd}, _ => {Nt.Flat.pages(t3) == 1n : Nat}>, {t8 == Nt.Wd.num{Nat.mul(Nt.Flat.pages(t3), 8192n)} : Nt.Wd}>, _ => Sigma<&2, &2, {Cmp.is_le(Nat.cmp(A.Dir.end(es), Nat.mul(Nt.Flat.pages(t3), 8192n))) == True{} : Bool}, _ => Sigma<&2, &2, {Cmp.is_le(Nat.cmp(1n, Nt.Flat.pages(t3))) == True{} : Bool}, _ => {Cmp.is_le(Nat.cmp(Nt.Flat.pages(t3), max)) == True{} : Bool}>>>>>}; \{Tuple: top => \{Tuple: _ => one => (+f2 = Nt.Mem.get(m, Nt.Flat.at()); Af.fit(f2, es, max, a, Af.Half(p, s, first), p, z, live.most(y, q, max, r, g, new, old, Sh.live.out(y, q, max, st, ps, m, r, g, new, old, live)), flat, (%Ao.dir.same(f2, ds, es, top, max, one, flat) : A.Arr(_, a, Af.Half(p, s, first), p, z); g2))); \{}}; \{}}); \{}} : @flats2: Ah.Flats(m, max) -> @dir2: Ah.Dir.of(m, ds) -> {Nt.Wd.fit(t2) == Some{t2} : Maybe<&2, Nt.Wd>}}(Sh.live.flats(y, q, max, st, ps, m, r, g, new, old, live), dir)), Ah.arr.in(z, m, new, old, ds, a, Af.Half(p, s, first), p, False{}, dir, g2))))))(r2)

# LAW: a word for a field of a node
def half(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +first: Bool, +l: Nat, +ls: List<&2, Nt.Wd>, +w: Nt.Wd, +d: Bool, +zs: Gc.Tree, +z: Gc.Tree, +value: K.Yes(Sh.Is.value(z)),
  +g: {Nt.Wds.get(ls, l) == Some{w} : Maybe<&2, Nt.Wd>}, holds: Ss.Here.holds(h, Gc.Tree.cell{Node(), d, zs}, w), +at: {Hp.Tree.at(zs, Af.Half.i(first)) == Some{z} : Maybe<&2, Gc.Tree>}) -> Gives(h, Sl.Exp.half(l, first), ls, z):
  +t2 = Sl.Exp.half(l, first)
  +t1 = Half.run(first, Some{w}, Here.mem(h), Here.pages(h))
  {\{Inl: f => gives.eq(h, t2, ls, z, t1, half.exp(h, first, l, ls, w, g), half.here(x, h, live, first, w, d, zs, z, f, at)); \{Inr: +c => (+i = Af.Half.i(first); +a = Nt.State.exp(Ss.Here.state(h), t2, ls); +b = Nt.State.exp(Ss.Here.state(h), Nt.Exp.load{Nt.Exp.loc{l}, i}, ls); gives.eq(h, t2, ls, z, b, (%Equal.trans(Maybe<&2, Nt.Wd>, t1, Loads(h, i, w), b, {\{Tuple: +a2 => \{Tuple: +u => e2 => (-t3: Nt.Wd = Nt.Wd.ptr{Node(), d, a2, u}; (%Equal.sym(Nt.Wd, w, t3, e2) : {Half.run(first, Some{_}, Here.mem(h), Here.pages(h)) == Loads(h, Af.Half.i(first), _) : Maybe<&2, Nt.Wd>}; By.bool(first, first2 => {Half.run(first2, Some{t3}, Here.mem(h), Here.pages(h)) == Loads(h, Af.Half.i(first2), t3) : Maybe<&2, Nt.Wd>}, {==}, {==}))); \{}}; \{}} : @p2: Hp.Ex(Nat, a3 => Hp.Ex(Bool, u2 => {w == Nt.Wd.ptr{Node(), d, a3, u2} : Nt.Wd})) -> {t1 == Loads(h, Af.Half.i(first), w) : Maybe<&2, Nt.Wd>}}(Sh.pointer.cell(h, Node(), d, zs, w, c)), Equal.sym(Maybe<&2, Nt.Wd>, b, Loads(h, i, w), {\{Ss.Here: m2 => _ => e => _ => _ => Equal.cong(Maybe<&2, Nt.Wd>, Maybe<&2, Nt.Wd>, y => Nt.Exp.load.run(m2, Hp.Eng.pages(e), y, i), Nt.Wds.get(ls, l), Some{w}, g); \{}} : @h22: Ss.Here -> {Nt.State.exp(Ss.Here.state(h22), Nt.Exp.load{Nt.Exp.loc{l}, i}, ls) == Loads(h22, i, w) : Maybe<&2, Nt.Wd>}}(h))) : {a == _ : Maybe<&2, Nt.Wd>}; half.exp(h, first, l, ls, w, g)), Sh.load.cell(x, fine, h, live, Node(), d, zs, w, c, i, z, at, value, Nt.Exp.loc{l}, ls, Srt_kit.exp.loc(h, l, ls, w, g)))); \{}}} : @open2: Opened(h, d, zs, w) -> Gives(h, t2, ls, z)}({\{Ss.Here: m => _ => _ => new => old => holds2 => Ah.open(Node(), d, zs, m, new, old, w, holds2); \{}} : @h2: Ss.Here -> @holds2: Ss.Here.holds(h2, Gc.Tree.cell{Node(), d, zs}, w) -> Opened(h2, d, zs, w)}(h, holds))
