# the heap of a lane, with flat arrays
# ====================================
#
# lane_heap.bend for trees that flat arrays may stand for, as arr_hold.bend is gc_heap.bend with them. Holds has the text of S.Holds (../../../Targets/Spirv/Build/proofs/lanes_state.bend).

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Native/proofs/view.bend as Nv
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_mem.bend as Mm
import ./gc_keep.bend as Kp
import ./arr_spec.bend as A
import ./arr_hold.bend as Ah
import ./lane_regs.bend as R
import ./lane_shown.bend as Sh
import ./lane_room.bend as Lm
import ./lane_reserve.bend as Rv
import ./lane_collect.bend as Lc
import ./lane_heap.bend as Lh

def Words() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Sp.Spot>

def Sees(+z: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +w: Nt.Wd) -> Data:
  Sh.Sees.at(z, m, new, old, ks, Sp.At.word{w})

# the word w holds the tree z; the words from the address a on, those of the list zs; and
# the words ws
def Holds(z: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), w: Nt.Wd) -> Data:
  Ah.Stand.of(Sees(z, m, new, old, ks, w), y => Sees(y, m, new, old, ks, w), m, z)

def Holds.list(zs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), a: Nat) -> Data:
  match zs a:
    case Sp.Tree.nil{} _:
      Unit
    case Sp.Tree.con{x, rest} +a0:
      Sp.And(Holds(x, m, new, old, ks, Nt.Mem.get(m, a0)), Holds.list(rest, m, new, old, ks, 1n+a0))
    case _ _:
      Empty

def Holds.each(zs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), ws: List<&2, Nt.Wd>) -> Data:
  Ah.Stand.of(Lc.Sees.all(zs, m, new, old, ks, ws), y => Lc.Sees.all(y, m, new, old, ks, ws), m, zs)

def Holds.all(zs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), ws: List<&2, Nt.Wd>) -> Data:
  match zs ws:
    case Sp.Tree.nil{} Nil{}:
      Unit
    case Sp.Tree.con{x, rest} Con{w, more}:
      Sp.And(Holds(x, m, new, old, ks, w), Holds.all(rest, m, new, old, ks, more))
    case _ _:
      Empty

# LAWS: the words of a list hold it one by one, or as a whole
def each.con(+m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), +x: Sp.Tree, +xs: Sp.Tree, +w: Nt.Wd, +ws: List<&2, Nt.Wd>, a: Holds(x, m, new, old, ks, w), b: Holds.each(xs, m, new, old, ks, ws)) -> Holds.each(Sp.Tree.con{x, xs}, m, new, old, ks, Con{w, ws}):
  match a b:
    case Inl{p} Inl{q}:
      Inl{(p, q)}
    case Inl{p} Inr{Tuple{+ds, Tuple{d, Tuple{+y, Tuple{r, q}}}}}:
      Inr{(ds, (d, (Sp.Tree.con{x, y}, ((Ah.rep.refl(ds, x), r), (p, q)))))}
    case Inr{Tuple{+ds, Tuple{d, Tuple{+y, Tuple{r, p}}}}} Inl{q}:
      Inr{(ds, (d, (Sp.Tree.con{y, xs}, ((r, Ah.rep.refl(ds, xs)), (p, q)))))}
    case Inr{Tuple{+ds, Tuple{+d, Tuple{+y, Tuple{r, p}}}}} Inr{Tuple{+es, Tuple{e, Tuple{+z, Tuple{r2, q}}}}}:
      Inr{(ds, (d, (Sp.Tree.con{y, z}, ((r, (%Ah.dir.of.same(m, es, ds, e, d) : A.Rep(_, xs, z); r2)), (p, q)))))}

def all.each(zs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), ws: List<&2, Nt.Wd>, h: Holds.all(zs, m, new, old, ks, ws)) -> Holds.each(zs, m, new, old, ks, ws):
  match zs ws h:
    case Sp.Tree.nil{} Nil{} _:
      Inl{Unit{}}
    case Sp.Tree.con{+x, +rest} Con{+w, +more} Tuple{a, b}:
      each.con(m, new, old, ks, x, rest, w, more, a, all.each(rest, m, new, old, ks, more, b))
    case Sp.Tree.nil{} Con{+w, +more} e:
      Empty.absurd(Holds.each(Sp.Tree.nil{}, m, new, old, ks, Con{w, more}), e)
    case Sp.Tree.con{+x, +rest} Nil{} e:
      Empty.absurd(Holds.each(Sp.Tree.con{x, rest}, m, new, old, ks, Nil{}), e)
    case Sp.Tree.leaf{+x} +ws0 e:
      Empty.absurd(Holds.each(Sp.Tree.leaf{x}, m, new, old, ks, ws0), e)
    case Sp.Tree.cell{+t, +d, +xs} +ws0 e:
      Empty.absurd(Holds.each(Sp.Tree.cell{t, d, xs}, m, new, old, ks, ws0), e)

def all.of(zs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), ws: List<&2, Nt.Wd>, h: Lc.Sees.all(zs, m, new, old, ks, ws)) -> Holds.all(zs, m, new, old, ks, ws):
  match zs ws h:
    case Sp.Tree.nil{} Nil{} _:
      Unit{}
    case Sp.Tree.con{+x, +rest} Con{+w, +more} Tuple{a, b}:
      (Inl{a}, all.of(rest, m, new, old, ks, more, b))
    case Sp.Tree.nil{} Con{+w, +more} e:
      Empty.absurd(Holds.all(Sp.Tree.nil{}, m, new, old, ks, Con{w, more}), e)
    case Sp.Tree.con{+x, +rest} Nil{} e:
      Empty.absurd(Holds.all(Sp.Tree.con{x, rest}, m, new, old, ks, Nil{}), e)
    case Sp.Tree.leaf{+x} +ws0 e:
      Empty.absurd(Holds.all(Sp.Tree.leaf{x}, m, new, old, ks, ws0), e)
    case Sp.Tree.cell{+t, +d, +xs} +ws0 e:
      Empty.absurd(Holds.all(Sp.Tree.cell{t, d, xs}, m, new, old, ks, ws0), e)

type AllCtx is Data:
  AllCtx{ds: List<&2, A.Blk>, m: List<&2, Nt.Wd>, new: List<&2, Sp.Spot>, old: List<&2, Sp.Spot>, ks: List<&2, Sp.Spot>, d: Ah.Dir.of(m, ds)}

def AllCtx.ds(c: AllCtx) -> List<&2, A.Blk>: match c: case AllCtx{ds, _, _, _, _, _}: ds
def AllCtx.m(c: AllCtx) -> List<&2, Nt.Wd>: match c: case AllCtx{_, m, _, _, _, _}: m
def AllCtx.new(c: AllCtx) -> List<&2, Sp.Spot>: match c: case AllCtx{_, _, new, _, _, _}: new
def AllCtx.old(c: AllCtx) -> List<&2, Sp.Spot>: match c: case AllCtx{_, _, _, old, _, _}: old

def AllCtx.ks(c: AllCtx) -> List<&2, Sp.Spot>: match c: case AllCtx{_, _, _, _, ks, _}: ks

def rep.all.nil(+c: AllCtx, ws: List<&2, Nt.Wd>, h: Lc.Sees.all(Sp.Tree.nil{}, AllCtx.m(c), AllCtx.new(c), AllCtx.old(c), AllCtx.ks(c), ws)) -> Holds.all(Sp.Tree.nil{}, AllCtx.m(c), AllCtx.new(c), AllCtx.old(c), AllCtx.ks(c), ws):
  match ws h:
    case Nil{} _: Unit{}
    case Con{+w, +ws1} e: Empty.absurd(Holds.all(Sp.Tree.nil{}, AllCtx.m(c), AllCtx.new(c), AllCtx.old(c), AllCtx.ks(c), Con{w, ws1}), e)

def rep.all.con(c: AllCtx, +x: Sp.Tree, +xs: Sp.Tree, +y: Sp.Tree, +more: Sp.Tree,
  r1: A.Rep(AllCtx.ds(c), x, y), ws: List<&2, Nt.Wd>, h: Lc.Sees.all(Sp.Tree.con{y, more}, AllCtx.m(c), AllCtx.new(c), AllCtx.old(c), AllCtx.ks(c), ws),
  go: @ws1: List<&2, Nt.Wd> -> Lc.Sees.all(more, AllCtx.m(c), AllCtx.new(c), AllCtx.old(c), AllCtx.ks(c), ws1) -> Holds.all(xs, AllCtx.m(c), AllCtx.new(c), AllCtx.old(c), AllCtx.ks(c), ws1)) -> Holds.all(Sp.Tree.con{x, xs}, AllCtx.m(c), AllCtx.new(c), AllCtx.old(c), AllCtx.ks(c), ws):
  match c r1 ws h go:
    case AllCtx{+ds, +m, +new, +old, +ks, +d} _ Nil{} e _: Empty.absurd(Holds.all(Sp.Tree.con{x, xs}, m, new, old, ks, Nil{}), e)
    case AllCtx{+ds, +m, +new, +old, +ks, +d} r0 Con{+w, +ws1} Tuple{a, b} g0: (Inr{(ds, (d, (y, (r0, a))))}, g0(ws1, b))

def rep.all(zs: Sp.Tree, ys: Sp.Tree, +ds: List<&2, A.Blk>, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), ws: List<&2, Nt.Wd>, +d: Ah.Dir.of(m, ds), r: A.Rep(ds, zs, ys), h: Lc.Sees.all(ys, m, new, old, ks, ws)) -> Holds.all(zs, m, new, old, ks, ws):
  Ah.rep.rec(AllCtx, c => AllCtx.ds(c), c => zs0 => ys0 => @ws0: List<&2, Nt.Wd> -> Lc.Sees.all(ys0, AllCtx.m(c), AllCtx.new(c), AllCtx.old(c), AllCtx.ks(c), ws0) -> Holds.all(zs0, AllCtx.m(c), AllCtx.new(c), AllCtx.old(c), AllCtx.ks(c), ws0),
    +c => ws0 => h0 => rep.all.nil(c, ws0, h0),
    +c => +x => +xs => +y => +more => r1 => _ => ih2 => ws0 => h0 => rep.all.con(c, x, xs, y, more, r1, ws0, h0, ih2),
    +c => +v => +w => _ => ws0 => e => Empty.absurd(Holds.all(Sp.Tree.leaf{v}, AllCtx.m(c), AllCtx.new(c), AllCtx.old(c), AllCtx.ks(c), ws0), e),
    +c => +t => +d1 => +xs => +a => +s => +k => +u => _ => ws0 => e => Empty.absurd(Holds.all(Sp.Tree.cell{t, d1, xs}, AllCtx.m(c), AllCtx.new(c), AllCtx.old(c), AllCtx.ks(c), ws0), e),
    +c => +t => +d1 => +xs => +u => +e1 => +ys1 => _ => _ => _ => ws0 => e => Empty.absurd(Holds.all(Sp.Tree.cell{t, d1, xs}, AllCtx.m(c), AllCtx.new(c), AllCtx.old(c), AllCtx.ks(c), ws0), e),
    AllCtx{ds, m, new, old, ks, d}, zs, ys, r)(ws, h)

def each.all(+zs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), +ws: List<&2, Nt.Wd>, h: Holds.each(zs, m, new, old, ks, ws)) -> Holds.all(zs, m, new, old, ks, ws):
  match h:
    case Inl{a}:
      all.of(zs, m, new, old, ks, ws, a)
    case Inr{Tuple{+ds, Tuple{d, Tuple{+ys, Tuple{r, a}}}}}:
      rep.all(zs, ys, ds, m, new, old, ks, ws, d, r, a)

# LAW: the word of a leaf is this word
def leaf(+v: Nt.Wd, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), +w: Nt.Wd, h: Holds(Sp.Tree.leaf{v}, m, new, old, ks, w)) -> Sees(Sp.Tree.leaf{v}, m, new, old, ks, w):
  match h:
    case Inl{p}: p
    case Inr{Tuple{+ds, Tuple{_, Tuple{+y, Tuple{r, p}}}}}: %Ah.rep.leaf(ds, v, y, r) : Sees(_, m, new, old, ks, w); p

# the word w is a cell of the kind t, whose words hold trees that stand for those of xs
def Cell(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), +w: Nt.Wd) -> Data:
  Ah.Stand.of(Sees(Sp.Tree.cell{t, d, xs}, m, new, old, ks, w), ys => Sees(Sp.Tree.cell{t, d, ys}, m, new, old, ks, w), m, xs)

def holds.arr(+m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), +v: Nt.Wd, +w: Nt.Wd, h: Sees(Sp.Tree.leaf{v}, m, new, old, ks, w)) -> {w == v : Nt.Wd}:
  (e, _) = h
  Equal.sym(Nt.Wd, v, w, e)

def open.of(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), +w: Nt.Wd, +ds: List<&2, A.Blk>, y: Sp.Tree, +dir: Ah.Dir.of(m, ds), r: A.Rep(ds, Sp.Tree.cell{t, d, xs}, y), p: Sees(y, m, new, old, ks, w)) -> Sp.Alt(Ah.Flat(Sp.Tree.cell{t, d, xs}, m, w), Cell(t, d, xs, m, new, old, ks, w)):
  match y r p:
    case Sp.Tree.cell{+u, +e, +ys} Tuple{a, Tuple{b, c}} q:
      Inr{Inr{(ds, (dir, (ys, (c, (%Equal.sym(Nt.Cell, t, u, a) : Sees(Sp.Tree.cell{_, d, ys}, m, new, old, ks, w); %Equal.sym(Bool, d, e, b) : Sees(Sp.Tree.cell{u, _, ys}, m, new, old, ks, w); q)))))}}
    case Sp.Tree.leaf{w1} r0 q:
      Ah.rep.cell.leaf(ds, t, d, xs, w2 => Sees(Sp.Tree.leaf{w2}, m, new, old, ks, w) -> Sp.Alt(Ah.Flat(Sp.Tree.cell{t, d, xs}, m, w), Cell(t, d, xs, m, new, old, ks, w)), w1, r0,
        +a => +s => +k => +u => r1 => q1 => Inl{(ds, (a, (s, (k, (u, (holds.arr(m, new, old, ks, Nt.Wd.arr{a, s, k, u}, w, q1), (dir, r1)))))))})(q)
    case Sp.Tree.nil{} r0 _: Empty.absurd(Sp.Alt(Ah.Flat(Sp.Tree.cell{t, d, xs}, m, w), Cell(t, d, xs, m, new, old, ks, w)), r0)
    case Sp.Tree.con{+y1, +ys} r0 _: Empty.absurd(Sp.Alt(Ah.Flat(Sp.Tree.cell{t, d, xs}, m, w), Cell(t, d, xs, m, new, old, ks, w)), r0)

# LAW: the word of a cell is a flat array or a cell
def open(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), +w: Nt.Wd, h: Holds(Sp.Tree.cell{t, d, xs}, m, new, old, ks, w)) -> Sp.Alt(Ah.Flat(Sp.Tree.cell{t, d, xs}, m, w), Cell(t, d, xs, m, new, old, ks, w)):
  match h:
    case Inl{p}: Inr{Inl{p}}
    case Inr{Tuple{+ds, Tuple{dir, Tuple{+y, Tuple{r, p}}}}}: open.of(t, d, xs, m, new, old, ks, w, ds, y, dir, r, p)

# LAW: for a kind that no array has it is a cell
def solid.go(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), +w: Nt.Wd, +solid: {Ah.Cell.is_solid(t) == True{} : Bool}, h: Sp.Alt(Ah.Flat(Sp.Tree.cell{t, d, xs}, m, w), Cell(t, d, xs, m, new, old, ks, w))) -> Cell(t, d, xs, m, new, old, ks, w):
  match h:
    case Inl{f}: Ah.flat.no(Cell(t, d, xs, m, new, old, ks, w), t, d, xs, m, w, solid, f)
    case Inr{c}: c

def solid(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), +w: Nt.Wd, +solid: {Ah.Cell.is_solid(t) == True{} : Bool}, h: Holds(Sp.Tree.cell{t, d, xs}, m, new, old, ks, w)) -> Cell(t, d, xs, m, new, old, ks, w):
  solid.go(t, d, xs, m, new, old, ks, w, solid, open(t, d, xs, m, new, old, ks, w, h))

def ptr.of(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +w: Nt.Wd, p: Sh.Cell.of(t, d, xs, m, new, old, ks, w)) -> Hp.Ex(Nat, a => Hp.Ex(Bool, u => {w == Nt.Wd.ptr{t, d, a, u} : Nt.Wd})):
  (+a, (+u, (e, _))) = p
  (a, (u, e))

# LAW: a cell is a pointer
def pointer(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), +w: Nt.Wd, h: Cell(t, d, xs, m, new, old, ks, w)) -> Hp.Ex(Nat, a => Hp.Ex(Bool, u => {w == Nt.Wd.ptr{t, d, a, u} : Nt.Wd})):
  match h:
    case Inl{p}: ptr.of(t, d, xs, m, new, old, ks, w, Sh.cell.inv(t, d, xs, m, new, old, ks, w, p))
    case Inr{Tuple{_, Tuple{_, Tuple{+ys, Tuple{_, p}}}}}: ptr.of(t, d, ys, m, new, old, ks, w, Sh.cell.inv(t, d, ys, m, new, old, ks, w, p))

# Loads
# -----

# a word of a cell, which holds the tree x; only the bottom frame has words that are no values
def Part(+t: Nt.Cell, +x: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), +v: Nt.Wd) -> Data:
  Sp.Alt(Holds(x, m, new, old, ks, v), Sp.And({t == Nt.Cell.frame{} : Nt.Cell}, {x == Sp.Tree.leaf{v} : Sp.Tree}))

def frame.of(+t: Nt.Cell, +ds: List<&2, A.Blk>, x: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), v: Nt.Wd, +dir: Ah.Dir.of(m, ds), f: {t == Nt.Cell.frame{} : Nt.Cell}, r: A.Rep(ds, x, Sp.Tree.leaf{v})) -> Part(t, x, m, new, old, ks, v):
  match x v r:
    case Sp.Tree.leaf{+u} +w e: Inr{(f, (%Equal.sym(Nt.Wd, u, w, e) : {Sp.Tree.leaf{_} == Sp.Tree.leaf{w} : Sp.Tree}; {==}))}
    case Sp.Tree.cell{+t1, +d, +xs} w h0:
      Ah.rep.cell.leaf(ds, t1, d, xs, w1 => Part(t, Sp.Tree.cell{t1, d, xs}, m, new, old, ks, w1), w, h0,
        +a => +s => +k => +u => +r0 => Inl{Inr{(ds, (dir, (Sp.Tree.leaf{Nt.Wd.arr{a, s, k, u}}, (r0, ({==}, Ah.arr.fits(m, ds, a, s, k, Sp.Tree.cell{t1, d, xs}, dir, r0))))))}})
    case Sp.Tree.nil{} +w e0: Empty.absurd(Part(t, Sp.Tree.nil{}, m, new, old, ks, w), e0)
    case Sp.Tree.con{+x1, +xs} +w e0: Empty.absurd(Part(t, Sp.Tree.con{x1, xs}, m, new, old, ks, w), e0)

def word.of(+t: Nt.Cell, +ds: List<&2, A.Blk>, +x: Sp.Tree, +y: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), +v: Nt.Wd, dir: Ah.Dir.of(m, ds), r: A.Rep(ds, x, y), h: Sp.Alt(Sees(y, m, new, old, ks, v), Sp.And({t == Nt.Cell.frame{} : Nt.Cell}, {y == Sp.Tree.leaf{v} : Sp.Tree}))) -> Part(t, x, m, new, old, ks, v):
  match h:
    case Inl{p}:
      Inl{Inr{(ds, (dir, (y, (r, p))))}}
    case Inr{Tuple{f, e}}:
      frame.of(t, ds, x, m, new, old, ks, v, dir, f, (%e : A.Rep(ds, x, _); r))

def word.raw(+t: Nt.Cell, +x: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), +v: Nt.Wd, h: Sp.Alt(Sees(x, m, new, old, ks, v), Sp.And({t == Nt.Cell.frame{} : Nt.Cell}, {x == Sp.Tree.leaf{v} : Sp.Tree}))) -> Part(t, x, m, new, old, ks, v):
  match h:
    case Inl{p}:
      Inl{Inl{p}}
    case Inr{e}:
      Inr{e}

def Loaded(+m: Words(), +pages: Nat, +new: Spots(), +old: Spots(), +ks: Spots(), +t: Nt.Cell, +w: Nt.Wd, +i: Nat, +x: Sp.Tree) -> Data:
  Hp.Ex(Nt.Wd, v => Sp.And({Nt.Mem.load(m, pages, w, i) == Some{v} : Maybe<&2, Nt.Wd>}, Part(t, x, m, new, old, ks, v)))

def loaded.raw(+m: Words(), +pages: Nat, +new: Spots(), +old: Spots(), +ks: Spots(), +t: Nt.Cell, +w: Nt.Wd, +i: Nat, +x: Sp.Tree, h: Lh.Loaded(m, pages, new, old, ks, t, w, i, x)) -> Loaded(m, pages, new, old, ks, t, w, i, x):
  (+v, (e, p)) = h
  (v, (e, word.raw(t, x, m, new, old, ks, v, p)))

def loaded.of(+m: Words(), +pages: Nat, +new: Spots(), +old: Spots(), +ks: Spots(), +t: Nt.Cell, +w: Nt.Wd, +i: Nat, +x: Sp.Tree, +y: Sp.Tree, +ds: List<&2, A.Blk>, dir: Ah.Dir.of(m, ds), r: A.Rep(ds, x, y), h: Lh.Loaded(m, pages, new, old, ks, t, w, i, y)) -> Loaded(m, pages, new, old, ks, t, w, i, x):
  (+v, (e, p)) = h
  (v, (e, word.of(t, ds, x, y, m, new, old, ks, v, dir, r, p)))

def load.item(+y: Rt.Layout, +q: R.Places, +ks: Spots(), +m: Words(), +r: Sp.Regs, +pages: Nat, +new: Spots(), +old: Spots(), +fit: Lc.Fits(y, q, r, new, old), +be: Rv.Before(y, q), +pg: Sp.Le(Sp.Regs.end(r), Nat.mul(pages, Nt.Page.words())), +u: Lh.Under(ks, Nat.mul(pages, Nt.Page.words())), +two: Sp.Le(4n, Nat.mul(pages, Nt.Page.words())),
  +t: Nt.Cell, +d: Bool, +ys: Sp.Tree, +w: Nt.Wd, p: Sees(Sp.Tree.cell{t, d, ys}, m, new, old, ks, w), +i: Nat, +x: Sp.Tree, +ds: List<&2, A.Blk>, dir: Ah.Dir.of(m, ds), it: Ah.Item(ds, ys, i, x)) -> Loaded(m, pages, new, old, ks, t, w, i, x):
  (+z, (+at, rep)) = it
  loaded.of(m, pages, new, old, ks, t, w, i, x, z, ds, dir, rep, Lh.load(y, q, ks, m, r, pages, new, old, fit, be, pg, u, two, t, d, ys, w, p, i, z, at))

# LEMMA: arr_hold.bend, load, for a lane
def load(+y: Rt.Layout, +q: R.Places, +ks: Spots(), +m: Words(), +r: Sp.Regs, +pages: Nat, +new: Spots(), +old: Spots(), +fit: Lc.Fits(y, q, r, new, old), +be: Rv.Before(y, q), +pg: Sp.Le(Sp.Regs.end(r), Nat.mul(pages, Nt.Page.words())), +u: Lh.Under(ks, Nat.mul(pages, Nt.Page.words())), +two: Sp.Le(4n, Nat.mul(pages, Nt.Page.words())),
  +t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +w: Nt.Wd, h: Cell(t, d, xs, m, new, old, ks, w), +i: Nat, +x: Sp.Tree, +at: {Hp.Tree.at(xs, i) == Some{x} : Maybe<&2, Sp.Tree>}) -> Loaded(m, pages, new, old, ks, t, w, i, x):
  match h:
    case Inl{p}:
      loaded.raw(m, pages, new, old, ks, t, w, i, x, Lh.load(y, q, ks, m, r, pages, new, old, fit, be, pg, u, two, t, d, xs, w, p, i, x, at))
    case Inr{Tuple{+ds, Tuple{dir, Tuple{+ys, Tuple{rep, p}}}}}:
      load.item(y, q, ks, m, r, pages, new, old, fit, be, pg, u, two, t, d, ys, w, p, i, x, ds, dir, Ah.rep.item(ds, xs, ys, i, x, at, rep))

# What stays
# ----------

def Keeps(+m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +n: Words(), +new2: Spots(), +old2: Spots()) -> Data:
  Sp.And(Hp.Keeps(m, new, old, n, new2, old2), Sp.And(Sh.Stays(ks, m, n), Ah.Grows(m, n)))

# LEMMA: arr_hold.bend, keep and keep.all, for a lane
def keep(+z: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +n: Words(), +new2: Spots(), +old2: Spots(), k: Keeps(m, new, old, ks, n, new2, old2), +w: Nt.Wd, h: Holds(z, m, new, old, ks, w)) -> Holds(z, n, new2, old2, ks, w):
  (+kp, ((+ss, _), g)) = k
  Ah.stand.map(y => Sees(y, m, new, old, ks, w), y => Sees(y, n, new2, old2, ks, w), m, n, z, g, +y => p => Lh.keep.at(y, m, new, old, ks, n, new2, old2, ks, kp, ss, Kp.more.refl(ks), Sp.At.word{w}, Unit{}, p), h)

def keep.all(+zs: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +n: Words(), +new2: Spots(), +old2: Spots(), k: Keeps(m, new, old, ks, n, new2, old2), +ws: Words(), h: Holds.all(zs, m, new, old, ks, ws)) -> Holds.all(zs, n, new2, old2, ks, ws):
  (+kp, ((+ss, _), g)) = k
  each.all(zs, n, new2, old2, ks, ws, Ah.stand.map(y => Lc.Sees.all(y, m, new, old, ks, ws), y => Lc.Sees.all(y, n, new2, old2, ks, ws), m, n, zs, g, +y => p => Lh.keep.all(y, m, new, old, ks, n, new2, old2, kp, ss, ws, p), all.each(zs, m, new, old, ks, ws, h)))

def put.of(+m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +n: Words(), h: Sp.And(Hp.Keeps(m, new, old, n, new, old), Sh.Stays(ks, m, n)), g: Ah.Grows(m, n)) -> Keeps(m, new, old, ks, n, new, old):
  (k, s) = h
  (k, (s, g))

# LEMMA: a write outside of all that the lane has and all that it sees
def put(+m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +vs: Words(), +a: Nat, +low: Sp.Le(4n, a), +n: Hp.Spots.apart(new, a, Nv.Wds.length(vs)), +o: Hp.Spots.apart(old, a, Nv.Wds.length(vs)), +s: Hp.Spots.apart(ks, a, Nv.Wds.length(vs))) -> Keeps(m, new, old, ks, Nt.Mem.put(vs, m, a), new, old):
  put.of(m, new, old, ks, Nt.Mem.put(vs, m, a), Lh.put(m, new, old, ks, vs, a, low, n, o, s), Ah.grows.put(vs, m, a, low))

# New cells
# ---------

# arr_hold.bend, Cell.made, for a lane
def Cell.made(+y: Rt.Layout, +q: R.Places, +ks: Spots(), +us: Words(), +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +t: Nt.Cell, +ws: Words(), +xs: Sp.Tree) -> Data:
  +a = Sp.Regs.hp(r)
  +n = Nv.Wds.length(ws)
  +new2 = Hp.New.add(Lh.Small(q, r), Sp.Spot{a, n}, new)
  +old2 = Hp.Old.add(Lh.Small(q, r), Sp.Spot{a, n}, old)
  +m2 = Nt.Mem.put(ws, m, a)
  +r2 = Hp.Regs.at(r, Nat.add(n, a))
  +d = Nt.Cell.is_data(t, ws)
  Sp.And({Nt.State.cell(Lm.St(m, r, g, us), t, ws) == Nt.Made{Nt.Wd.ptr{t, d, a, True{}}, Lm.St(m2, r2, g, us)} : Nt.Made}, Sp.And(Lc.Fits(y, q, r2, new2, old2), Sp.And(Keeps(m, new, old, ks, m2, new2, old2), Holds(Sp.Tree.cell{t, d, xs}, m2, new2, old2, ks, Nt.Wd.ptr{t, d, a, True{}}))))

def low.of(-a: Nat, -B: Data, h: Sp.And(Sp.Le(4n, a), B)) -> Sp.Le(4n, a):
  (x, _) = h
  x

def hp.low(+y: Rt.Layout, +q: R.Places, +r: Sp.Regs, +new: Spots(), +old: Spots(), +ks: Spots(), +ens: Nat, +ap: Lh.Apart(y, q, ks, ens), +le: Sp.Le(Sp.Regs.end(r), ens), +fit: Lc.Fits(y, q, r, new, old), +n: Nat, +room: Sp.Le(Nat.add(n, Sp.Regs.hp(r)), Hp.Regs.most(y, r))) -> Sp.Le(4n, Sp.Regs.hp(r)):
  low.of(Sp.Regs.hp(r), Sp.And(Sp.Le(Hp.Regs.most(y, r), Sp.Regs.end(r)), Sp.And(Hp.Spots.apart(new, Sp.Regs.hp(r), n), Sp.And(Hp.Spots.apart(old, Sp.Regs.hp(r), n), Hp.Spots.apart(ks, Sp.Regs.hp(r), n)))), Lh.free(y, q, r, new, old, ks, ens, ap, le, fit, n, room))

def cell.back(+y: Rt.Layout, +q: R.Places, +ks: Spots(), +us: Words(), +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +t: Nt.Cell, +ws: Words(), +xs: Sp.Tree, +ys: Sp.Tree, +low: Sp.Le(4n, Sp.Regs.hp(r)), h: Lh.Cell.made(y, q, ks, us, m, r, g, new, old, t, ws, ys),
  f: Sees(Sp.Tree.cell{t, Nt.Cell.is_data(t, ws), ys}, Nt.Mem.put(ws, m, Sp.Regs.hp(r)), Hp.New.add(Lh.Small(q, r), Sp.Spot{Sp.Regs.hp(r), Nv.Wds.length(ws)}, new), Hp.Old.add(Lh.Small(q, r), Sp.Spot{Sp.Regs.hp(r), Nv.Wds.length(ws)}, old), ks, Nt.Wd.ptr{t, Nt.Cell.is_data(t, ws), Sp.Regs.hp(r), True{}}) ->
    Holds(Sp.Tree.cell{t, Nt.Cell.is_data(t, ws), xs}, Nt.Mem.put(ws, m, Sp.Regs.hp(r)), Hp.New.add(Lh.Small(q, r), Sp.Spot{Sp.Regs.hp(r), Nv.Wds.length(ws)}, new), Hp.Old.add(Lh.Small(q, r), Sp.Spot{Sp.Regs.hp(r), Nv.Wds.length(ws)}, old), ks, Nt.Wd.ptr{t, Nt.Cell.is_data(t, ws), Sp.Regs.hp(r), True{}})) -> Cell.made(y, q, ks, us, m, r, g, new, old, t, ws, xs):
  (e, (l, (k, (s, p)))) = h
  (e, (l, ((k, (s, Ah.grows.put(ws, m, Sp.Regs.hp(r), low))), f(p))))

def cell.each(+y: Rt.Layout, +q: R.Places, +ks: Spots(), +ens: Nat, +ap: Lh.Apart(y, q, ks, ens), +us: Words(), +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +fit: Lc.Fits(y, q, r, new, old), +le: Sp.Le(Sp.Regs.end(r), ens), +pg: Sp.Le(Sp.Regs.end(r), Nat.mul(Hp.Eng.pages(g), Nt.Page.words())),
  +t: Nt.Cell, +ws: Words(), +xs: Sp.Tree, +shape: Hp.Cell.shape(t, ws), +room: Sp.Le(Nat.add(Nv.Wds.length(ws), Sp.Regs.hp(r)), Hp.Regs.most(y, r)), +low: Sp.Le(4n, Sp.Regs.hp(r)), h: Holds.each(xs, m, new, old, ks, ws)) -> Cell.made(y, q, ks, us, m, r, g, new, old, t, ws, xs):
  match h:
    case Inl{p}:
      cell.back(y, q, ks, us, m, r, g, new, old, t, ws, xs, xs, low, Lh.cell(y, q, ks, ens, ap, us, m, r, g, new, old, fit, le, pg, t, ws, xs, p, shape, room), u => Inl{u})
    case Inr{Tuple{+ds, Tuple{+dir, Tuple{+ys, Tuple{rep, p}}}}}:
      cell.back(y, q, ks, us, m, r, g, new, old, t, ws, xs, ys, low, Lh.cell(y, q, ks, ens, ap, us, m, r, g, new, old, fit, le, pg, t, ws, ys, p, shape, room),
        u => Inr{(ds, (Ah.dir.of.move(m, Nt.Mem.put(ws, m, Sp.Regs.hp(r)), ds, Mm.get.low(ws, m, Sp.Regs.hp(r), Nt.Flat.at(), K.le.trans(2n, 4n, Sp.Regs.hp(r), {==}, low)), dir), (Sp.Tree.cell{t, Nt.Cell.is_data(t, ws), ys}, (Ah.rep.cell(ds, t, Nt.Cell.is_data(t, ws), xs, ys, rep), u))))})

# LEMMA: arr_hold.bend, cell, for a lane
def cell(+y: Rt.Layout, +q: R.Places, +ks: Spots(), +ens: Nat, +ap: Lh.Apart(y, q, ks, ens), +us: Words(), +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +fit: Lc.Fits(y, q, r, new, old), +le: Sp.Le(Sp.Regs.end(r), ens), +pg: Sp.Le(Sp.Regs.end(r), Nat.mul(Hp.Eng.pages(g), Nt.Page.words())),
  +t: Nt.Cell, +ws: Words(), +xs: Sp.Tree, h: Holds.all(xs, m, new, old, ks, ws), +shape: Hp.Cell.shape(t, ws), +room: Sp.Le(Nat.add(Nv.Wds.length(ws), Sp.Regs.hp(r)), Hp.Regs.most(y, r))) -> Cell.made(y, q, ks, us, m, r, g, new, old, t, ws, xs):
  cell.each(y, q, ks, ens, ap, us, m, r, g, new, old, fit, le, pg, t, ws, xs, shape, room, hp.low(y, q, r, new, old, ks, ens, ap, le, fit, Nv.Wds.length(ws), room), all.each(xs, m, new, old, ks, ws, h))
