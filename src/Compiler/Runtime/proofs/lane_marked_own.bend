# the heap of a lane, with one frame that is known by its word
# ===========================================================
#
# lane_own.bend with the mark of lane_marked.bend: what a word holds, and that each frame with dp others below it is the word wb.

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
import ./lane_own.bend as Lo
import ./lane_marked.bend as Mk
import ./gc_sim.bend as Sm
import ./gc_lin.bend as L

def Words() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Sp.Spot>

def Sees(+z: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +dp: Nat, +wb: Nt.Wd, +w: Nt.Wd) -> Data:
  Sp.And(Lo.Sees(z, m, new, old, ks, w), Mk.At(z, dp, wb, m, Sp.At.word{w}))

def Sees.all(zs: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +dp: Nat, +wb: Nt.Wd, ws: Words()) -> Data:
  match zs ws:
    case Sp.Tree.nil{} Nil{}:
      Unit
    case Sp.Tree.con{+x, rest} Con{+w, more}:
      Sp.And(Sees(x, m, new, old, ks, dp, wb, w), Sees.all(rest, m, new, old, ks, dp, wb, more))
    case _ _:
      Empty

def all.plain(xs: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +dp: Nat, +wb: Nt.Wd, ws: Words(), h: Sees.all(xs, m, new, old, ks, dp, wb, ws)) -> Lc.Sees.all(xs, m, new, old, ks, ws):
  match xs ws h:
    case Sp.Tree.nil{} Nil{} _:
      Unit{}
    case Sp.Tree.con{+x, +rest} Con{+w, +more} Tuple{Tuple{p, q}, b}:
      (p, all.plain(rest, m, new, old, ks, dp, wb, more, b))
    case Sp.Tree.nil{} Con{_, _} e:
      match e:
    case Sp.Tree.con{_, _} Nil{} e:
      match e:
    case Sp.Tree.leaf{_} _ e:
      match e:
    case Sp.Tree.cell{_, _, _} _ e:
      match e:

def all.marks(xs: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +dp: Nat, +wb: Nt.Wd, ws: Words(), h: Sees.all(xs, m, new, old, ks, dp, wb, ws)) -> Mk.All(xs, dp, wb, m, ws):
  match xs ws h:
    case Sp.Tree.nil{} Nil{} _:
      Unit{}
    case Sp.Tree.con{+x, +rest} Con{+w, +more} Tuple{Tuple{p, q}, b}:
      (q, all.marks(rest, m, new, old, ks, dp, wb, more, b))
    case Sp.Tree.nil{} Con{_, _} e:
      match e:
    case Sp.Tree.con{_, _} Nil{} e:
      match e:
    case Sp.Tree.leaf{_} _ e:
      match e:
    case Sp.Tree.cell{_, _, _} _ e:
      match e:

def Holds(z: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), +dp: Nat, +wb: Nt.Wd, w: Nt.Wd) -> Data:
  Ah.Stand.of(Sees(z, m, new, old, ks, dp, wb, w), y => Sees(y, m, new, old, ks, dp, wb, w), m, z)

def Holds.each(zs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), +dp: Nat, +wb: Nt.Wd, ws: List<&2, Nt.Wd>) -> Data:
  Ah.Stand.of(Sees.all(zs, m, new, old, ks, dp, wb, ws), y => Sees.all(y, m, new, old, ks, dp, wb, ws), m, zs)

def each.con(+m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), +dp: Nat, +wb: Nt.Wd, +x: Sp.Tree, +xs: Sp.Tree, +w: Nt.Wd, +ws: List<&2, Nt.Wd>, a: Holds(x, m, new, old, ks, dp, wb, w), b: Holds.each(xs, m, new, old, ks, dp, wb, ws)) -> Holds.each(Sp.Tree.con{x, xs}, m, new, old, ks, dp, wb, Con{w, ws}):
  match a b:
    case Inl{p} Inl{q}:
      Inl{(p, q)}
    case Inl{p} Inr{Tuple{+ds, Tuple{d, Tuple{+y, Tuple{r, q}}}}}:
      Inr{(ds, (d, (Sp.Tree.con{x, y}, ((Ah.rep.refl(ds, x), r), (p, q)))))}
    case Inr{Tuple{+ds, Tuple{d, Tuple{+y, Tuple{r, p}}}}} Inl{q}:
      Inr{(ds, (d, (Sp.Tree.con{y, xs}, ((r, Ah.rep.refl(ds, xs)), (p, q)))))}
    case Inr{Tuple{+ds, Tuple{+d, Tuple{+y, Tuple{r, p}}}}} Inr{Tuple{+es, Tuple{e, Tuple{+z, Tuple{r2, q}}}}}:
      Inr{(ds, (d, (Sp.Tree.con{y, z}, ((r, (%Ah.dir.of.same(m, es, ds, e, d) : A.Rep(_, xs, z); r2)), (p, q)))))}

def Holds.all(zs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), +dp: Nat, +wb: Nt.Wd, ws: List<&2, Nt.Wd>) -> Data:
  match zs ws:
    case Sp.Tree.nil{} Nil{}:
      Unit
    case Sp.Tree.con{x, rest} Con{w, more}:
      Sp.And(Holds(x, m, new, old, ks, dp, wb, w), Holds.all(rest, m, new, old, ks, dp, wb, more))
    case _ _:
      Empty

def all.each(zs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), +dp: Nat, +wb: Nt.Wd, ws: List<&2, Nt.Wd>, h: Holds.all(zs, m, new, old, ks, dp, wb, ws)) -> Holds.each(zs, m, new, old, ks, dp, wb, ws):
  match zs ws h:
    case Sp.Tree.nil{} Nil{} _:
      Inl{Unit{}}
    case Sp.Tree.con{+x, +rest} Con{+w, +more} Tuple{a, b}:
      each.con(m, new, old, ks, dp, wb, x, rest, w, more, a, all.each(rest, m, new, old, ks, dp, wb, more, b))
    case Sp.Tree.nil{} Con{+w, +more} e:
      Empty.absurd(Holds.each(Sp.Tree.nil{}, m, new, old, ks, dp, wb, Con{w, more}), e)
    case Sp.Tree.con{+x, +rest} Nil{} e:
      Empty.absurd(Holds.each(Sp.Tree.con{x, rest}, m, new, old, ks, dp, wb, Nil{}), e)
    case Sp.Tree.leaf{+x} +ws0 e:
      Empty.absurd(Holds.each(Sp.Tree.leaf{x}, m, new, old, ks, dp, wb, ws0), e)
    case Sp.Tree.cell{+t, +d, +xs} +ws0 e:
      Empty.absurd(Holds.each(Sp.Tree.cell{t, d, xs}, m, new, old, ks, dp, wb, ws0), e)

def leaf(+v: Nt.Wd, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), +dp: Nat, +wb: Nt.Wd, +w: Nt.Wd, h: Holds(Sp.Tree.leaf{v}, m, new, old, ks, dp, wb, w)) -> Sees(Sp.Tree.leaf{v}, m, new, old, ks, dp, wb, w):
  match h:
    case Inl{p}: p
    case Inr{Tuple{+ds, Tuple{_, Tuple{+y, Tuple{r, p}}}}}: %Ah.rep.leaf(ds, v, y, r) : Sees(_, m, new, old, ks, dp, wb, w); p

def Cell(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), +dp: Nat, +wb: Nt.Wd, +w: Nt.Wd) -> Data:
  Ah.Stand.of(Sees(Sp.Tree.cell{t, d, xs}, m, new, old, ks, dp, wb, w), ys => Sees(Sp.Tree.cell{t, d, ys}, m, new, old, ks, dp, wb, w), m, xs)

def holds.arr(+m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), +dp: Nat, +wb: Nt.Wd, +v: Nt.Wd, +w: Nt.Wd, h: Sees(Sp.Tree.leaf{v}, m, new, old, ks, dp, wb, w)) -> {w == v : Nt.Wd}:
  ((e, _), _) = h
  Equal.sym(Nt.Wd, v, w, e)

def open.of(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), +dp: Nat, +wb: Nt.Wd, +w: Nt.Wd, +ds: List<&2, A.Blk>, y: Sp.Tree, +dir: Ah.Dir.of(m, ds), r: A.Rep(ds, Sp.Tree.cell{t, d, xs}, y), p: Sees(y, m, new, old, ks, dp, wb, w)) -> Sp.Alt(Ah.Flat(Sp.Tree.cell{t, d, xs}, m, w), Cell(t, d, xs, m, new, old, ks, dp, wb, w)):
  match y r p:
    case Sp.Tree.cell{+u, +e, +ys} Tuple{a, Tuple{b, c}} q:
      Inr{Inr{(ds, (dir, (ys, (c, (%Equal.sym(Nt.Cell, t, u, a) : Sees(Sp.Tree.cell{_, d, ys}, m, new, old, ks, dp, wb, w); %Equal.sym(Bool, d, e, b) : Sees(Sp.Tree.cell{u, _, ys}, m, new, old, ks, dp, wb, w); q)))))}}
    case Sp.Tree.leaf{w1} r0 q:
      Ah.rep.cell.leaf(ds, t, d, xs, w2 => Sees(Sp.Tree.leaf{w2}, m, new, old, ks, dp, wb, w) -> Sp.Alt(Ah.Flat(Sp.Tree.cell{t, d, xs}, m, w), Cell(t, d, xs, m, new, old, ks, dp, wb, w)), w1, r0,
        +a => +s => +k => +u => r1 => q1 => Inl{(ds, (a, (s, (k, (u, (holds.arr(m, new, old, ks, dp, wb, Nt.Wd.arr{a, s, k, u}, w, q1), (dir, r1)))))))})(q)
    case Sp.Tree.nil{} r0 _: Empty.absurd(Sp.Alt(Ah.Flat(Sp.Tree.cell{t, d, xs}, m, w), Cell(t, d, xs, m, new, old, ks, dp, wb, w)), r0)
    case Sp.Tree.con{+y1, +ys} r0 _: Empty.absurd(Sp.Alt(Ah.Flat(Sp.Tree.cell{t, d, xs}, m, w), Cell(t, d, xs, m, new, old, ks, dp, wb, w)), r0)

def open(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), +dp: Nat, +wb: Nt.Wd, +w: Nt.Wd, h: Holds(Sp.Tree.cell{t, d, xs}, m, new, old, ks, dp, wb, w)) -> Sp.Alt(Ah.Flat(Sp.Tree.cell{t, d, xs}, m, w), Cell(t, d, xs, m, new, old, ks, dp, wb, w)):
  match h:
    case Inl{p}: Inr{Inl{p}}
    case Inr{Tuple{+ds, Tuple{dir, Tuple{+y, Tuple{r, p}}}}}: open.of(t, d, xs, m, new, old, ks, dp, wb, w, ds, y, dir, r, p)

def solid.go(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), +dp: Nat, +wb: Nt.Wd, +w: Nt.Wd, +solid: {Ah.Cell.is_solid(t) == True{} : Bool}, h: Sp.Alt(Ah.Flat(Sp.Tree.cell{t, d, xs}, m, w), Cell(t, d, xs, m, new, old, ks, dp, wb, w))) -> Cell(t, d, xs, m, new, old, ks, dp, wb, w):
  match h:
    case Inl{f}: Ah.flat.no(Cell(t, d, xs, m, new, old, ks, dp, wb, w), t, d, xs, m, w, solid, f)
    case Inr{c}: c

def solid(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), +dp: Nat, +wb: Nt.Wd, +w: Nt.Wd, +solid: {Ah.Cell.is_solid(t) == True{} : Bool}, h: Holds(Sp.Tree.cell{t, d, xs}, m, new, old, ks, dp, wb, w)) -> Cell(t, d, xs, m, new, old, ks, dp, wb, w):
  solid.go(t, d, xs, m, new, old, ks, dp, wb, w, solid, open(t, d, xs, m, new, old, ks, dp, wb, w, h))

def ptr.of(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +dp: Nat, +wb: Nt.Wd, +w: Nt.Wd, p: Sees(Sp.Tree.cell{t, d, xs}, m, new, old, ks, dp, wb, w)) -> Hp.Ex(Nat, a => Hp.Ex(Bool, u => {w == Nt.Wd.ptr{t, d, a, u} : Nt.Wd})):
  (q, _) = p
  Lo.ptr.of(t, d, xs, m, new, old, ks, w, Sh.cell.inv(t, d, xs, m, new, old, ks, w, q))

def pointer(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +dp: Nat, +wb: Nt.Wd, +w: Nt.Wd, h: Cell(t, d, xs, m, new, old, ks, dp, wb, w)) -> Hp.Ex(Nat, a => Hp.Ex(Bool, u => {w == Nt.Wd.ptr{t, d, a, u} : Nt.Wd})):
  match h:
    case Inl{p}:
      ptr.of(t, d, xs, m, new, old, ks, dp, wb, w, p)
    case Inr{Tuple{_, Tuple{_, Tuple{+ys, Tuple{_, p}}}}}:
      ptr.of(t, d, ys, m, new, old, ks, dp, wb, w, p)

# Without the mark
# ----------------

def plain(+z: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +dp: Nat, +wb: Nt.Wd, +w: Nt.Wd, h: Holds(z, m, new, old, ks, dp, wb, w)) -> Lo.Holds(z, m, new, old, ks, w):
  match h:
    case Inl{Tuple{p, _}}:
      Inl{p}
    case Inr{Tuple{+ds, Tuple{dir, Tuple{+y, Tuple{r, Tuple{p, _}}}}}}:
      Inr{(ds, (dir, (y, (r, p))))}

def leaf.word(+v: Nt.Wd, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +dp: Nat, +wb: Nt.Wd, +w: Nt.Wd, h: Holds(Sp.Tree.leaf{v}, m, new, old, ks, dp, wb, w)) -> Sp.Holds(Sp.Tree.leaf{v}, m, new, old, w):
  L.fst(Lo.Sees(Sp.Tree.leaf{v}, m, new, old, ks, w), Unit, leaf(v, m, new, old, ks, dp, wb, w, h))

# What stays
# ----------

def sees.keep(+y: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +dp: Nat, +wb: Nt.Wd, +n: Words(), +new2: Spots(), +old2: Spots(), +kp: Hp.Keeps(m, new, old, n, new2, old2), +ss: Hp.Spots.same(ks, m, n), +w: Nt.Wd, h: Sees(y, m, new, old, ks, dp, wb, w)) -> Sees(y, n, new2, old2, ks, dp, wb, w):
  (+p, q) = h
  (Lh.keep.at(y, m, new, old, ks, n, new2, old2, ks, kp, ss, Kp.more.refl(ks), Sp.At.word{w}, Unit{}, p), Mk.keep(y, dp, wb, m, new, old, ks, n, new2, old2, kp, ss, Sp.At.word{w}, Unit{}, p, q))

def keep(+z: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +dp: Nat, +wb: Nt.Wd, +n: Words(), +new2: Spots(), +old2: Spots(), k: Lo.Keeps(m, new, old, ks, n, new2, old2), +w: Nt.Wd, h: Holds(z, m, new, old, ks, dp, wb, w)) -> Holds(z, n, new2, old2, ks, dp, wb, w):
  (+kp, ((+ss, _), g)) = k
  Ah.stand.map(y => Sees(y, m, new, old, ks, dp, wb, w), y => Sees(y, n, new2, old2, ks, dp, wb, w), m, n, z, g, +y => p => sees.keep(y, m, new, old, ks, dp, wb, n, new2, old2, kp, ss, w, p), h)

def marks.keep(+n: Words(), +new2: Spots(), +old2: Spots(), +ks: Spots(), +dp: Nat, +wb: Nt.Wd, +m: Words(), +new: Spots(), +old: Spots(), +kp: Hp.Keeps(m, new, old, n, new2, old2), +ss: Hp.Spots.same(ks, m, n), xs: Sp.Tree, ws: Words(), h: Sees.all(xs, m, new, old, ks, dp, wb, ws)) -> Mk.All(xs, dp, wb, n, ws):
  match xs ws h:
    case Sp.Tree.nil{} Nil{} _:
      Unit{}
    case Sp.Tree.con{+x, +rest} Con{+w, +more} Tuple{Tuple{+p, q}, b}:
      (Mk.keep(x, dp, wb, m, new, old, ks, n, new2, old2, kp, ss, Sp.At.word{w}, Unit{}, p, q), marks.keep(n, new2, old2, ks, dp, wb, m, new, old, kp, ss, rest, more, b))
    case Sp.Tree.nil{} Con{_, _} e:
      match e:
    case Sp.Tree.con{_, _} Nil{} e:
      match e:
    case Sp.Tree.leaf{_} _ e:
      match e:
    case Sp.Tree.cell{_, _, _} _ e:
      match e:

# Loads
# -----

def Part(+t: Nt.Cell, +x: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), +dp: Nat, +wb: Nt.Wd, +v: Nt.Wd) -> Data:
  Sp.Alt(Holds(x, m, new, old, ks, dp, wb, v), Sp.And({t == Nt.Cell.frame{} : Nt.Cell}, {x == Sp.Tree.leaf{v} : Sp.Tree}))

def frame.of(+t: Nt.Cell, +ds: List<&2, A.Blk>, x: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), +dp: Nat, +wb: Nt.Wd, v: Nt.Wd, +dir: Ah.Dir.of(m, ds), f: {t == Nt.Cell.frame{} : Nt.Cell}, r: A.Rep(ds, x, Sp.Tree.leaf{v})) -> Part(t, x, m, new, old, ks, dp, wb, v):
  match x v r:
    case Sp.Tree.leaf{+u} +w e: Inr{(f, (%Equal.sym(Nt.Wd, u, w, e) : {Sp.Tree.leaf{_} == Sp.Tree.leaf{w} : Sp.Tree}; {==}))}
    case Sp.Tree.cell{+t1, +d, +xs} w h0:
      Ah.rep.cell.leaf(ds, t1, d, xs, w1 => Part(t, Sp.Tree.cell{t1, d, xs}, m, new, old, ks, dp, wb, w1), w, h0,
        +a => +s => +k => +u => +r0 => Inl{Inr{(ds, (dir, (Sp.Tree.leaf{Nt.Wd.arr{a, s, k, u}}, (r0, (({==}, Ah.arr.fits(m, ds, a, s, k, Sp.Tree.cell{t1, d, xs}, dir, r0)), Unit{})))))}})
    case Sp.Tree.nil{} +w e0: Empty.absurd(Part(t, Sp.Tree.nil{}, m, new, old, ks, dp, wb, w), e0)
    case Sp.Tree.con{+x1, +xs} +w e0: Empty.absurd(Part(t, Sp.Tree.con{x1, xs}, m, new, old, ks, dp, wb, w), e0)

def word.of(+t: Nt.Cell, +ds: List<&2, A.Blk>, +x: Sp.Tree, +y: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), +dp: Nat, +wb: Nt.Wd, +v: Nt.Wd, dir: Ah.Dir.of(m, ds), r: A.Rep(ds, x, y), h: Sp.Alt(Sees(y, m, new, old, ks, dp, wb, v), Sp.And({t == Nt.Cell.frame{} : Nt.Cell}, {y == Sp.Tree.leaf{v} : Sp.Tree}))) -> Part(t, x, m, new, old, ks, dp, wb, v):
  match h:
    case Inl{p}:
      Inl{Inr{(ds, (dir, (y, (r, p))))}}
    case Inr{Tuple{f, e}}:
      frame.of(t, ds, x, m, new, old, ks, dp, wb, v, dir, f, (%e : A.Rep(ds, x, _); r))

def word.raw(+t: Nt.Cell, +x: Sp.Tree, +m: List<&2, Nt.Wd>, +new: Spots(), +old: Spots(), +ks: Spots(), +dp: Nat, +wb: Nt.Wd, +v: Nt.Wd, h: Sp.Alt(Sees(x, m, new, old, ks, dp, wb, v), Sp.And({t == Nt.Cell.frame{} : Nt.Cell}, {x == Sp.Tree.leaf{v} : Sp.Tree}))) -> Part(t, x, m, new, old, ks, dp, wb, v):
  match h:
    case Inl{p}:
      Inl{Inl{p}}
    case Inr{e}:
      Inr{e}

def Loaded(+m: Words(), +pages: Nat, +new: Spots(), +old: Spots(), +ks: Spots(), +dp: Nat, +wb: Nt.Wd, +t: Nt.Cell, +w: Nt.Wd, +i: Nat, +x: Sp.Tree) -> Data:
  Hp.Ex(Nt.Wd, v => Sp.And({Nt.Mem.load(m, pages, w, i) == Some{v} : Maybe<&2, Nt.Wd>}, Part(t, x, m, new, old, ks, dp, wb, v)))

def load.if(b: Bool, +m: Words(), +a: Nat, +v: Nt.Wd, e: {Nt.Mem.load.if(b, m, a) == Some{v} : Maybe<&2, Nt.Wd>}) -> {v == Nt.Mem.get(m, a) : Nt.Wd}:
  match b:
    case True{}:
      Equal.sym(Nt.Wd, Nt.Mem.get(m, a), v, K.some.inj(Nt.Wd, Nt.Mem.get(m, a), v, e))
    case False{}:
      K.none.some(Nt.Wd, {v == Nt.Mem.get(m, a) : Nt.Wd}, v, e)

def load.get(w: Nt.Wd, +m: Words(), +pages: Nat, +i: Nat, +v: Nt.Wd, e: {Nt.Mem.load(m, pages, w, i) == Some{v} : Maybe<&2, Nt.Wd>}, +t: Nt.Cell, +d: Bool, +a: Nat, +u: Bool, +ew: {w == Nt.Wd.ptr{t, d, a, u} : Nt.Wd}) -> {v == Nt.Mem.get(m, Nat.add(i, Sm.ptr.adr(w))) : Nt.Wd}:
  %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, u}, ew) : {v == Nt.Mem.get(m, Nat.add(i, Sm.ptr.adr(_))) : Nt.Wd}
  load.if(Nt.Mem.has(Nat.add(i, a), pages), m, Nat.add(i, a), v, (%ew : {Nt.Mem.load(m, pages, _, i) == Some{v} : Maybe<&2, Nt.Wd>}; e))

# the mark of a word of a cell
def mark.at(xs: Sp.Tree, +dp: Nat, +wb: Nt.Wd, +m: Words(), +a: Nat, h: Mk.At(xs, dp, wb, m, Sp.At.list{a}), i: Nat, +x: Sp.Tree, at: {Hp.Tree.at(xs, i) == Some{x} : Maybe<&2, Sp.Tree>}) -> Mk.At(x, dp, wb, m, Sp.At.word{Nt.Mem.get(m, Nat.add(i, a))}):
  match xs h i at:
    case Sp.Tree.con{+x1, +rest} Tuple{p, _} 0n e:
      %K.some.inj(Sp.Tree, x1, x, e) : Mk.At(_, dp, wb, m, Sp.At.word{Nt.Mem.get(m, a)})
      p
    case Sp.Tree.con{+x1, +rest} Tuple{_, q} 1n+(+j) e:
      %K.add.succ(j, a) : Mk.At(x, dp, wb, m, Sp.At.word{Nt.Mem.get(m, _)})
      mark.at(rest, dp, wb, m, 1n+a, q, j, x, e)
    case Sp.Tree.nil{} _ +j e:
      K.none.some(Sp.Tree, Mk.At(x, dp, wb, m, Sp.At.word{Nt.Mem.get(m, Nat.add(j, a))}), x, e)
    case Sp.Tree.leaf{_} _ +j e:
      K.none.some(Sp.Tree, Mk.At(x, dp, wb, m, Sp.At.word{Nt.Mem.get(m, Nat.add(j, a))}), x, e)
    case Sp.Tree.cell{_, _, _} _ +j e:
      K.none.some(Sp.Tree, Mk.At(x, dp, wb, m, Sp.At.word{Nt.Mem.get(m, Nat.add(j, a))}), x, e)

def part.mark(+t: Nt.Cell, +x: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +dp: Nat, +wb: Nt.Wd, +v: Nt.Wd, k: Mk.At(x, dp, wb, m, Sp.At.word{v}), h: Sp.Alt(Lo.Sees(x, m, new, old, ks, v), Sp.And({t == Nt.Cell.frame{} : Nt.Cell}, {x == Sp.Tree.leaf{v} : Sp.Tree}))) -> Sp.Alt(Sees(x, m, new, old, ks, dp, wb, v), Sp.And({t == Nt.Cell.frame{} : Nt.Cell}, {x == Sp.Tree.leaf{v} : Sp.Tree})):
  match h:
    case Inl{p}:
      Inl{(p, k)}
    case Inr{e}:
      Inr{e}

def Raw(+m: Words(), +pages: Nat, +new: Spots(), +old: Spots(), +ks: Spots(), +dp: Nat, +wb: Nt.Wd, +t: Nt.Cell, +w: Nt.Wd, +i: Nat, +x: Sp.Tree) -> Data:
  Hp.Ex(Nt.Wd, v => Sp.And({Nt.Mem.load(m, pages, w, i) == Some{v} : Maybe<&2, Nt.Wd>}, Sp.Alt(Sees(x, m, new, old, ks, dp, wb, v), Sp.And({t == Nt.Cell.frame{} : Nt.Cell}, {x == Sp.Tree.leaf{v} : Sp.Tree}))))

def raw.at(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: Words(), +pages: Nat, +new: Spots(), +old: Spots(), +ks: Spots(), +dp: Nat, +wb: Nt.Wd, +w: Nt.Wd, +i: Nat, +x: Sp.Tree, +at: {Hp.Tree.at(xs, i) == Some{x} : Maybe<&2, Sp.Tree>}, +kids: Mk.At(xs, dp, wb, m, Sp.At.list{Sm.ptr.adr(w)}), p: Hp.Ex(Nat, a => Hp.Ex(Bool, u => {w == Nt.Wd.ptr{t, d, a, u} : Nt.Wd})), l: Lh.Loaded(m, pages, new, old, ks, t, w, i, x)) -> Raw(m, pages, new, old, ks, dp, wb, t, w, i, x):
  (+a, (+u, +ew)) = p
  (+v, (+e, h)) = l
  +ev = {load.get(w, m, pages, i, v, e, t, d, a, u, ew) : {v == Nt.Mem.get(m, Nat.add(i, Sm.ptr.adr(w))) : Nt.Wd}}
  (v, (e, part.mark(t, x, m, new, old, ks, dp, wb, v, (%Equal.sym(Nt.Wd, v, Nt.Mem.get(m, Nat.add(i, Sm.ptr.adr(w))), ev) : Mk.At(x, dp, wb, m, Sp.At.word{_}); mark.at(xs, dp, wb, m, Sm.ptr.adr(w), kids, i, x, at)), h)))

def raw.load(+y: Rt.Layout, +q: R.Places, +ks: Spots(), +dp: Nat, +wb: Nt.Wd, +m: Words(), +r: Sp.Regs, +pages: Nat, +new: Spots(), +old: Spots(), +fit: Lc.Fits(y, q, r, new, old), +be: Rv.Before(y, q), +pg: Sp.Le(Sp.Regs.end(r), Nat.mul(pages, Nt.Page.words())), +u: Lh.Under(ks, Nat.mul(pages, Nt.Page.words())), +two: Sp.Le(4n, Nat.mul(pages, Nt.Page.words())),
  +t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +w: Nt.Wd, h: Sees(Sp.Tree.cell{t, d, xs}, m, new, old, ks, dp, wb, w), +i: Nat, +x: Sp.Tree, +at: {Hp.Tree.at(xs, i) == Some{x} : Maybe<&2, Sp.Tree>}) -> Raw(m, pages, new, old, ks, dp, wb, t, w, i, x):
  (+p, (_, kids)) = h
  raw.at(t, d, xs, m, pages, new, old, ks, dp, wb, w, i, x, at, kids, Lo.ptr.of(t, d, xs, m, new, old, ks, w, Sh.cell.inv(t, d, xs, m, new, old, ks, w, p)), Lh.load(y, q, ks, m, r, pages, new, old, fit, be, pg, u, two, t, d, xs, w, p, i, x, at))

def loaded.raw(+m: Words(), +pages: Nat, +new: Spots(), +old: Spots(), +ks: Spots(), +dp: Nat, +wb: Nt.Wd, +t: Nt.Cell, +w: Nt.Wd, +i: Nat, +x: Sp.Tree, h: Raw(m, pages, new, old, ks, dp, wb, t, w, i, x)) -> Loaded(m, pages, new, old, ks, dp, wb, t, w, i, x):
  (+v, (e, p)) = h
  (v, (e, word.raw(t, x, m, new, old, ks, dp, wb, v, p)))

def loaded.of(+m: Words(), +pages: Nat, +new: Spots(), +old: Spots(), +ks: Spots(), +dp: Nat, +wb: Nt.Wd, +t: Nt.Cell, +w: Nt.Wd, +i: Nat, +x: Sp.Tree, +y: Sp.Tree, +ds: List<&2, A.Blk>, dir: Ah.Dir.of(m, ds), r: A.Rep(ds, x, y), h: Raw(m, pages, new, old, ks, dp, wb, t, w, i, y)) -> Loaded(m, pages, new, old, ks, dp, wb, t, w, i, x):
  (+v, (e, p)) = h
  (v, (e, word.of(t, ds, x, y, m, new, old, ks, dp, wb, v, dir, r, p)))

def load.item(+y: Rt.Layout, +q: R.Places, +ks: Spots(), +dp: Nat, +wb: Nt.Wd, +m: Words(), +r: Sp.Regs, +pages: Nat, +new: Spots(), +old: Spots(), +fit: Lc.Fits(y, q, r, new, old), +be: Rv.Before(y, q), +pg: Sp.Le(Sp.Regs.end(r), Nat.mul(pages, Nt.Page.words())), +u: Lh.Under(ks, Nat.mul(pages, Nt.Page.words())), +two: Sp.Le(4n, Nat.mul(pages, Nt.Page.words())),
  +t: Nt.Cell, +d: Bool, +ys: Sp.Tree, +w: Nt.Wd, p: Sees(Sp.Tree.cell{t, d, ys}, m, new, old, ks, dp, wb, w), +i: Nat, +x: Sp.Tree, +ds: List<&2, A.Blk>, dir: Ah.Dir.of(m, ds), it: Ah.Item(ds, ys, i, x)) -> Loaded(m, pages, new, old, ks, dp, wb, t, w, i, x):
  (+z, (+at, rep)) = it
  loaded.of(m, pages, new, old, ks, dp, wb, t, w, i, x, z, ds, dir, rep, raw.load(y, q, ks, dp, wb, m, r, pages, new, old, fit, be, pg, u, two, t, d, ys, w, p, i, z, at))

def load(+y: Rt.Layout, +q: R.Places, +ks: Spots(), +dp: Nat, +wb: Nt.Wd, +m: Words(), +r: Sp.Regs, +pages: Nat, +new: Spots(), +old: Spots(), +fit: Lc.Fits(y, q, r, new, old), +be: Rv.Before(y, q), +pg: Sp.Le(Sp.Regs.end(r), Nat.mul(pages, Nt.Page.words())), +u: Lh.Under(ks, Nat.mul(pages, Nt.Page.words())), +two: Sp.Le(4n, Nat.mul(pages, Nt.Page.words())),
  +t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +w: Nt.Wd, h: Cell(t, d, xs, m, new, old, ks, dp, wb, w), +i: Nat, +x: Sp.Tree, +at: {Hp.Tree.at(xs, i) == Some{x} : Maybe<&2, Sp.Tree>}) -> Loaded(m, pages, new, old, ks, dp, wb, t, w, i, x):
  match h:
    case Inl{p}:
      loaded.raw(m, pages, new, old, ks, dp, wb, t, w, i, x, raw.load(y, q, ks, dp, wb, m, r, pages, new, old, fit, be, pg, u, two, t, d, xs, w, p, i, x, at))
    case Inr{Tuple{+ds, Tuple{dir, Tuple{+ys, Tuple{rep, p}}}}}:
      load.item(y, q, ks, dp, wb, m, r, pages, new, old, fit, be, pg, u, two, t, d, ys, w, p, i, x, ds, dir, Ah.rep.item(ds, xs, ys, i, x, at, rep))

# New cells
# ---------

# no frame with dp others below it is made
def Fresh(+t: Nt.Cell, +xs: Sp.Tree, +dp: Nat) -> Data:
  match t:
    case Nt.Cell.frame{}:
      {Nat.is_eq(dp, Mk.Depth(xs)) == False{} : Bool}
    case _:
      Unit

def frame.solid(t: Nt.Cell, e: {Mk.is_frame(t) == True{} : Bool}) -> {Ah.Cell.is_solid(t) == True{} : Bool}:
  match t:
    case Nt.Cell.frame{}:
      {==}
    case Nt.Cell.pair{_}:
      {==}
    case Nt.Cell.con{}:
      {==}
    case Nt.Cell.fun{}:
      {==}
    case Nt.Cell.exp{}:
      {==}
    case Nt.Cell.ctor{+k, +n}:
      K.ff({Ah.Cell.is_solid(Nt.Cell.ctor{k, n}) == True{} : Bool}, e)

# a flat array stands for no frame
def depth.arr(b: Bool, +ds: List<&2, A.Blk>, +t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +w: Nt.Wd, +e: {Mk.is_frame(t) == b : Bool}, h: A.Rep(ds, Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{w})) -> {Mk.More(b, Mk.Depth(xs)) == 0n : Nat}:
  match b:
    case False{}:
      {==}
    case True{}:
      Ah.rep.cell.leaf(ds, t, d, xs, _ => {Mk.More(True{}, Mk.Depth(xs)) == 0n : Nat}, w, h, +a => +s => +k => +u => r => Ah.solid.no({Mk.More(True{}, Mk.Depth(xs)) == 0n : Nat}, t, k, frame.solid(t, e), Ah.arr.kind(ds, a, s, k, t, d, xs, r)))

# the tree that stands for z has as many frames
def depth.rep(+ds: List<&2, A.Blk>, z: Sp.Tree, y: Sp.Tree, h: A.Rep(ds, z, y)) -> {Mk.Depth(z) == Mk.Depth(y) : Nat}:
  match z y h:
    case Sp.Tree.nil{} Sp.Tree.nil{} _:
      {==}
    case Sp.Tree.leaf{_} Sp.Tree.leaf{_} _:
      {==}
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.cell{+u, +e, +ys} Tuple{a, Tuple{_, c}}:
      %a : {Mk.More(Mk.is_frame(t), Mk.Depth(xs)) == Mk.More(Mk.is_frame(_), Mk.Depth(ys)) : Nat}
      Equal.cong(Nat, Nat, n => Mk.More(Mk.is_frame(t), n), Mk.Depth(xs), Mk.Depth(ys), depth.rep(ds, xs, ys, c))
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{+w} r:
      depth.arr(Mk.is_frame(t), ds, t, d, xs, w, {==}, r)
    case Sp.Tree.con{_, Sp.Tree.con{+k, _}} Sp.Tree.con{_, Sp.Tree.con{+j, _}} Tuple{_, Tuple{r, _}}:
      depth.rep(ds, k, j, r)
    case Sp.Tree.con{_, Sp.Tree.nil{}} Sp.Tree.con{_, Sp.Tree.nil{}} _:
      {==}
    case Sp.Tree.con{_, Sp.Tree.nil{}} Sp.Tree.con{_, Sp.Tree.leaf{_}} _:
      {==}
    case Sp.Tree.con{_, Sp.Tree.nil{}} Sp.Tree.con{_, Sp.Tree.cell{_, _, _}} _:
      {==}
    case Sp.Tree.con{_, Sp.Tree.con{_, _}} Sp.Tree.con{_, Sp.Tree.nil{}} Tuple{_, e}:
      match e:
    case Sp.Tree.con{_, Sp.Tree.nil{}} Sp.Tree.con{_, Sp.Tree.con{_, _}} Tuple{_, e}:
      match e:
    case Sp.Tree.con{_, Sp.Tree.leaf{_}} Sp.Tree.con{_, Sp.Tree.nil{}} _:
      {==}
    case Sp.Tree.con{_, Sp.Tree.leaf{_}} Sp.Tree.con{_, Sp.Tree.leaf{_}} _:
      {==}
    case Sp.Tree.con{_, Sp.Tree.leaf{_}} Sp.Tree.con{_, Sp.Tree.cell{_, _, _}} _:
      {==}
    case Sp.Tree.con{_, Sp.Tree.con{_, _}} Sp.Tree.con{_, Sp.Tree.leaf{_}} Tuple{_, e}:
      match e:
    case Sp.Tree.con{_, Sp.Tree.leaf{_}} Sp.Tree.con{_, Sp.Tree.con{_, _}} Tuple{_, e}:
      match e:
    case Sp.Tree.con{_, Sp.Tree.cell{_, _, _}} Sp.Tree.con{_, Sp.Tree.nil{}} _:
      {==}
    case Sp.Tree.con{_, Sp.Tree.cell{_, _, _}} Sp.Tree.con{_, Sp.Tree.leaf{_}} _:
      {==}
    case Sp.Tree.con{_, Sp.Tree.cell{_, _, _}} Sp.Tree.con{_, Sp.Tree.cell{_, _, _}} _:
      {==}
    case Sp.Tree.con{_, Sp.Tree.con{_, _}} Sp.Tree.con{_, Sp.Tree.cell{_, _, _}} Tuple{_, e}:
      match e:
    case Sp.Tree.con{_, Sp.Tree.cell{_, _, _}} Sp.Tree.con{_, Sp.Tree.con{_, _}} Tuple{_, e}:
      match e:
    case Sp.Tree.nil{} Sp.Tree.con{_, _} e:
      match e:
    case Sp.Tree.nil{} Sp.Tree.leaf{_} e:
      match e:
    case Sp.Tree.nil{} Sp.Tree.cell{_, _, _} e:
      match e:
    case Sp.Tree.con{_, _} Sp.Tree.nil{} e:
      match e:
    case Sp.Tree.con{_, _} Sp.Tree.leaf{_} e:
      match e:
    case Sp.Tree.con{_, _} Sp.Tree.cell{_, _, _} e:
      match e:
    case Sp.Tree.leaf{_} Sp.Tree.nil{} e:
      match e:
    case Sp.Tree.leaf{_} Sp.Tree.con{_, _} e:
      match e:
    case Sp.Tree.leaf{_} Sp.Tree.cell{_, _, _} e:
      match e:
    case Sp.Tree.cell{_, _, _} Sp.Tree.nil{} e:
      match e:
    case Sp.Tree.cell{_, _, _} Sp.Tree.con{_, _} e:
      match e:

def fresh.rep(+ds: List<&2, A.Blk>, t: Nt.Cell, +xs: Sp.Tree, +ys: Sp.Tree, +dp: Nat, r: A.Rep(ds, xs, ys), h: Fresh(t, xs, dp)) -> Fresh(t, ys, dp):
  match t:
    case Nt.Cell.frame{}:
      %depth.rep(ds, xs, ys, r) : {Nat.is_eq(dp, _) == False{} : Bool}
      h
    case Nt.Cell.pair{_}:
      Unit{}
    case Nt.Cell.con{}:
      Unit{}
    case Nt.Cell.fun{}:
      Unit{}
    case Nt.Cell.exp{}:
      Unit{}
    case Nt.Cell.ctor{_, _}:
      Unit{}

def fresh.no(t: Nt.Cell, +ys: Sp.Tree, +dp: Nat, h: Fresh(t, ys, dp)) -> {Nat.is_eq(1n+dp, Mk.More(Mk.is_frame(t), Mk.Depth(ys))) == False{} : Bool}:
  match t:
    case Nt.Cell.frame{}:
      h
    case Nt.Cell.pair{_}:
      {==}
    case Nt.Cell.con{}:
      {==}
    case Nt.Cell.fun{}:
      {==}
    case Nt.Cell.exp{}:
      {==}
    case Nt.Cell.ctor{_, _}:
      {==}

def all.count(xs: Sp.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +dp: Nat, +wb: Nt.Wd, ws: Words(), h: Sees.all(xs, m, new, old, ks, dp, wb, ws)) -> {Nv.Wds.length(ws) == Sp.Tree.count(xs) : Nat}:
  match xs ws h:
    case Sp.Tree.nil{} Nil{} _:
      {==}
    case Sp.Tree.con{+x, +rest} Con{+w, +more} Tuple{_, b}:
      Equal.cong(Nat, Nat, n => 1n+n, Nv.Wds.length(more), Sp.Tree.count(rest), all.count(rest, m, new, old, ks, dp, wb, more, b))
    case Sp.Tree.nil{} Con{_, _} e:
      match e:
    case Sp.Tree.con{_, _} Nil{} e:
      match e:
    case Sp.Tree.leaf{_} _ e:
      match e:
    case Sp.Tree.cell{_, _, _} _ e:
      match e:

# the mark of a new cell, whose words hold the trees ys
def cell.mark(+t: Nt.Cell, +d: Bool, +ys: Sp.Tree, +dp: Nat, +wb: Nt.Wd, +n: Words(), +a: Nat, +o: Bool, fr: Fresh(t, ys, dp), kids: Mk.All(ys, dp, wb, n, Hp.Mem.words(Sp.Tree.count(ys), n, a))) -> Mk.At(Sp.Tree.cell{t, d, ys}, dp, wb, n, Sp.At.word{Nt.Wd.ptr{t, d, a, o}}):
  ((%Equal.sym(Bool, Nat.is_eq(1n+dp, Mk.More(Mk.is_frame(t), Mk.Depth(ys))), False{}, fresh.no(t, ys, dp, fr)) : Mk.If(_, Nt.Wd.ptr{t, d, a, o}, wb); Unit{}), Mk.words(ys, dp, wb, n, a, kids))

def Cell.made(+y: Rt.Layout, +q: R.Places, +ks: Spots(), +dp: Nat, +wb: Nt.Wd, +us: Words(), +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +t: Nt.Cell, +ws: Words(), +xs: Sp.Tree) -> Data:
  +a = Sp.Regs.hp(r)
  +n = Nv.Wds.length(ws)
  +new2 = Hp.New.add(Lh.Small(q, r), Sp.Spot{a, n}, new)
  +old2 = Hp.Old.add(Lh.Small(q, r), Sp.Spot{a, n}, old)
  +m2 = Nt.Mem.put(ws, m, a)
  +r2 = Hp.Regs.at(r, Nat.add(n, a))
  +d = Nt.Cell.is_data(t, ws)
  Sp.And({Nt.State.cell(Lm.St(m, r, g, us), t, ws) == Nt.Made{Nt.Wd.ptr{t, d, a, True{}}, Lm.St(m2, r2, g, us)} : Nt.Made}, Sp.And(Lc.Fits(y, q, r2, new2, old2), Sp.And(Lo.Keeps(m, new, old, ks, m2, new2, old2), Holds(Sp.Tree.cell{t, d, xs}, m2, new2, old2, ks, dp, wb, Nt.Wd.ptr{t, d, a, True{}}))))

def cell.back(+y: Rt.Layout, +q: R.Places, +ks: Spots(), +dp: Nat, +wb: Nt.Wd, +us: Words(), +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +t: Nt.Cell, +ws: Words(), +xs: Sp.Tree, +ys: Sp.Tree, +low: Sp.Le(4n, Sp.Regs.hp(r)), h: Lh.Cell.made(y, q, ks, us, m, r, g, new, old, t, ws, ys), +sees: Sees.all(ys, m, new, old, ks, dp, wb, ws), fr: Fresh(t, ys, dp),
  f: Sees(Sp.Tree.cell{t, Nt.Cell.is_data(t, ws), ys}, Nt.Mem.put(ws, m, Sp.Regs.hp(r)), Hp.New.add(Lh.Small(q, r), Sp.Spot{Sp.Regs.hp(r), Nv.Wds.length(ws)}, new), Hp.Old.add(Lh.Small(q, r), Sp.Spot{Sp.Regs.hp(r), Nv.Wds.length(ws)}, old), ks, dp, wb, Nt.Wd.ptr{t, Nt.Cell.is_data(t, ws), Sp.Regs.hp(r), True{}}) ->
    Holds(Sp.Tree.cell{t, Nt.Cell.is_data(t, ws), xs}, Nt.Mem.put(ws, m, Sp.Regs.hp(r)), Hp.New.add(Lh.Small(q, r), Sp.Spot{Sp.Regs.hp(r), Nv.Wds.length(ws)}, new), Hp.Old.add(Lh.Small(q, r), Sp.Spot{Sp.Regs.hp(r), Nv.Wds.length(ws)}, old), ks, dp, wb, Nt.Wd.ptr{t, Nt.Cell.is_data(t, ws), Sp.Regs.hp(r), True{}})) -> Cell.made(y, q, ks, dp, wb, us, m, r, g, new, old, t, ws, xs):
  (e, (l, (+k, ((+ss, +sb), p)))) = h
  +a = Sp.Regs.hp(r)
  +m2 = Nt.Mem.put(ws, m, a)
  +c = {all.count(ys, m, new, old, ks, dp, wb, ws, sees) : {Nv.Wds.length(ws) == Sp.Tree.count(ys) : Nat}}
  +mk = {marks.keep(m2, Hp.New.add(Lh.Small(q, r), Sp.Spot{a, Nv.Wds.length(ws)}, new), Hp.Old.add(Lh.Small(q, r), Sp.Spot{a, Nv.Wds.length(ws)}, old), ks, dp, wb, m, new, old, k, ss, ys, ws, sees) : Mk.All(ys, dp, wb, m2, ws)}
  +mw = {(%c : Mk.All(ys, dp, wb, m2, Hp.Mem.words(_, m2, a)); %Equal.sym(Words(), Hp.Mem.words(Nv.Wds.length(ws), m2, a), ws, Hp.put.words(ws, m, a)) : Mk.All(ys, dp, wb, m2, _); mk) : Mk.All(ys, dp, wb, m2, Hp.Mem.words(Sp.Tree.count(ys), m2, a))}
  (e, (l, ((k, ((ss, sb), Ah.grows.put(ws, m, a, low))), f((p, cell.mark(t, Nt.Cell.is_data(t, ws), ys, dp, wb, m2, a, True{}, fr, mw))))))

def cell.each(+y: Rt.Layout, +q: R.Places, +ks: Spots(), +dp: Nat, +wb: Nt.Wd, +ens: Nat, +ap: Lh.Apart(y, q, ks, ens), +us: Words(), +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +fit: Lc.Fits(y, q, r, new, old), +le: Sp.Le(Sp.Regs.end(r), ens), +pg: Sp.Le(Sp.Regs.end(r), Nat.mul(Hp.Eng.pages(g), Nt.Page.words())),
  +t: Nt.Cell, +ws: Words(), +xs: Sp.Tree, +shape: Hp.Cell.shape(t, ws), +room: Sp.Le(Nat.add(Nv.Wds.length(ws), Sp.Regs.hp(r)), Hp.Regs.most(y, r)), +low: Sp.Le(4n, Sp.Regs.hp(r)), +fr: Fresh(t, xs, dp), h: Holds.each(xs, m, new, old, ks, dp, wb, ws)) -> Cell.made(y, q, ks, dp, wb, us, m, r, g, new, old, t, ws, xs):
  match h:
    case Inl{+p}:
      cell.back(y, q, ks, dp, wb, us, m, r, g, new, old, t, ws, xs, xs, low, Lh.cell(y, q, ks, ens, ap, us, m, r, g, new, old, fit, le, pg, t, ws, xs, all.plain(xs, m, new, old, ks, dp, wb, ws, p), shape, room), p, fr, u => Inl{u})
    case Inr{Tuple{+ds, Tuple{+dir, Tuple{+ys, Tuple{+rep, +p}}}}}:
      cell.back(y, q, ks, dp, wb, us, m, r, g, new, old, t, ws, xs, ys, low, Lh.cell(y, q, ks, ens, ap, us, m, r, g, new, old, fit, le, pg, t, ws, ys, all.plain(ys, m, new, old, ks, dp, wb, ws, p), shape, room), p, fresh.rep(ds, t, xs, ys, dp, rep, fr),
        u => Inr{(ds, (Ah.dir.of.move(m, Nt.Mem.put(ws, m, Sp.Regs.hp(r)), ds, Mm.get.low(ws, m, Sp.Regs.hp(r), Nt.Flat.at(), K.le.trans(2n, 4n, Sp.Regs.hp(r), {==}, low)), dir), (Sp.Tree.cell{t, Nt.Cell.is_data(t, ws), ys}, (Ah.rep.cell(ds, t, Nt.Cell.is_data(t, ws), xs, ys, rep), u))))})

# LEMMA: lane_own.bend, cell
def cell(+y: Rt.Layout, +q: R.Places, +ks: Spots(), +dp: Nat, +wb: Nt.Wd, +ens: Nat, +ap: Lh.Apart(y, q, ks, ens), +us: Words(), +m: Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +fit: Lc.Fits(y, q, r, new, old), +le: Sp.Le(Sp.Regs.end(r), ens), +pg: Sp.Le(Sp.Regs.end(r), Nat.mul(Hp.Eng.pages(g), Nt.Page.words())),
  +t: Nt.Cell, +ws: Words(), +xs: Sp.Tree, h: Holds.each(xs, m, new, old, ks, dp, wb, ws), +fr: Fresh(t, xs, dp), +shape: Hp.Cell.shape(t, ws), +room: Sp.Le(Nat.add(Nv.Wds.length(ws), Sp.Regs.hp(r)), Hp.Regs.most(y, r))) -> Cell.made(y, q, ks, dp, wb, us, m, r, g, new, old, t, ws, xs):
  cell.each(y, q, ks, dp, wb, ens, ap, us, m, r, g, new, old, fit, le, pg, t, ws, xs, shape, room, Lo.hp.low(y, q, r, new, old, ks, ens, ap, le, fit, Nv.Wds.length(ws), room), fr, h)
