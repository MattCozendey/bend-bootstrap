# arrays: what a word holds, when it can be a flat array
# ======================================================

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Select/impl.bend as Sl
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_mem.bend as M
import ./gc_does.bend as D
import ./gc_ops.bend as O
import ./gc_fits.bend as Ft
import ./arr_spec.bend as A
import ./arr_state.bend as As
import ./arr_mem.bend as Am
import ./arr_els.bend as Ae
import ./arr_ops.bend as Ao
import ./arr_look.bend as Al
import ./arr_get.bend as Ag
import ./arr_push.bend as Au
import ./arr_dir.bend as Ad
import ./arr_one.bend as An1
import ./arr_half.bend as Afh
import ./gc_new.bend as Gnw
import ./gc_mem.bend as Mm
import ./gc_cells.bend as Gce
import ./gc_write.bend as Gwr
import ./gc_enter.bend as Gen
import ./gc_kept.bend as Ke
import ./arr_kept.bend as Ak
import ./gc_input.bend as Gin
import ./gc_bytes.bend as By
import ../../Names/impl.bend as Nm

# A word holds a tree as in gc_spec.bend, where flat arrays can stand for some parts of the
# tree. The names and the laws are those of gc_spec.bend and gc_heap.bend.

# Directories
# -----------

# the memory m has the flat arrays of ds
def Dir.of(+m: List<&2, Nt.Wd>, +ds: List<&2, A.Blk>) -> Data:
  Hp.Ex(Nat, max => Sp.And(Sp.Upto(max, Sp.Pages.most()), A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, max)))

def dir.in(+m: List<&2, Nt.Wd>, +ds: List<&2, A.Blk>, +max: Nat, +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +flat: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, max)) -> Dir.of(m, ds):
  (max, (Ft.upto.of(max, Sp.Pages.most(), most), flat))

# the flat arrays of m are still in n
def Grows(+m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>) -> Data:
  Sp.Alt({Nt.Mem.get(n, Nt.Flat.at()) == Nt.Mem.get(m, Nt.Flat.at()) : Nt.Wd},
    Hp.Ex(List<&2, A.Blk>, ds => Hp.Ex(List<&2, A.Blk>, es => Sp.And(Dir.of(m, ds), Sp.And(Dir.of(n, es), A.Dir.after(ds, es))))))

def Grown(+n: List<&2, Nt.Wd>, +ds: List<&2, A.Blk>) -> Data:
  Hp.Ex(List<&2, A.Blk>, es => Sp.And(Dir.of(n, es), A.Dir.after(ds, es)))

def dir.of.same(+m: List<&2, Nt.Wd>, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, h: Dir.of(m, ds), g: Dir.of(m, es)) -> {ds == es : List<&2, A.Blk>}:
  (+a, (_, fa)) = h
  (+b, (_, fb)) = g
  An1.dir.same(Nt.Mem.get(m, Nt.Flat.at()), ds, es, a, b, fa, fb)

def dir.of.move(+m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +ds: List<&2, A.Blk>, +e: {Nt.Mem.get(n, Nt.Flat.at()) == Nt.Mem.get(m, Nt.Flat.at()) : Nt.Wd}, h: Dir.of(m, ds)) -> Dir.of(n, ds):
  %Equal.sym(Nt.Wd, Nt.Mem.get(n, Nt.Flat.at()), Nt.Mem.get(m, Nt.Flat.at()), e) : Hp.Ex(Nat, max => Sp.And(Sp.Upto(max, Sp.Pages.most()), A.Flat.is(_, ds, max)))
  h

def grows.dir(+m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +ds: List<&2, A.Blk>, g: Grows(m, n), h: Dir.of(m, ds)) -> Grown(n, ds):
  match g:
    case Inl{+e}:
      (ds, (dir.of.move(m, n, ds, e, h), Ad.after.refl(ds)))
    case Inr{Tuple{+d1, Tuple{+es, Tuple{h1, Tuple{hn, after}}}}}:
      (es, (hn, (%dir.of.same(m, d1, ds, h1, h) : A.Dir.after(_, es); after)))

def grows.refl(+m: List<&2, Nt.Wd>) -> Grows(m, m):
  Inl{{==}}

def grows.of(+m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +ds: List<&2, A.Blk>, h: Dir.of(m, ds), g: Grown(n, ds)) -> Grows(m, n):
  (+es, (hn, after)) = g
  Inr{(ds, (es, (h, (hn, after))))}

def grown.trans.of(+o: List<&2, Nt.Wd>, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +after: A.Dir.after(ds, es), g: Grown(o, es)) -> Grown(o, ds):
  (+xs, (ho, more)) = g
  (xs, (ho, Ad.after.trans(ds, es, xs, after, more)))

def grown.trans(+n: List<&2, Nt.Wd>, +o: List<&2, Nt.Wd>, +ds: List<&2, A.Blk>, h: Grown(n, ds), g: Grows(n, o)) -> Grown(o, ds):
  (+es, (hn, +after)) = h
  grown.trans.of(o, ds, es, after, grows.dir(n, o, es, g, hn))

# the first word of a growth counts only by its flat arrays
def grows.move(+m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +o: List<&2, Nt.Wd>, +e: {Nt.Mem.get(n, Nt.Flat.at()) == Nt.Mem.get(m, Nt.Flat.at()) : Nt.Wd}, b: Grows(n, o)) -> Grows(m, o):
  match b:
    case Inl{f}:
      Inl{Equal.trans(Nt.Wd, Nt.Mem.get(o, Nt.Flat.at()), Nt.Mem.get(n, Nt.Flat.at()), Nt.Mem.get(m, Nt.Flat.at()), f, e)}
    case Inr{Tuple{+ds, Tuple{+es, Tuple{h, more}}}}:
      Inr{(ds, (es, (dir.of.move(n, m, ds, Equal.sym(Nt.Wd, Nt.Mem.get(n, Nt.Flat.at()), Nt.Mem.get(m, Nt.Flat.at()), e), h), more)))}

def grows.trans(+m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +o: List<&2, Nt.Wd>, a: Grows(m, n), +b: Grows(n, o)) -> Grows(m, o):
  match a:
    case Inl{+e}:
      grows.move(m, n, o, e, b)
    case Inr{Tuple{+ds, Tuple{+es, Tuple{h1, Tuple{hn, after}}}}}:
      grows.of(m, o, ds, h1, grown.trans(n, o, ds, (es, (hn, after)), b))

# Trees
# -----

def rep.refl(+ds: List<&2, A.Blk>, x: Sp.Tree) -> A.Rep(ds, x, x):
  match x:
    case Sp.Tree.nil{}:
      Unit{}
    case Sp.Tree.con{y, rest}:
      (rep.refl(ds, y), rep.refl(ds, rest))
    case Sp.Tree.leaf{_}:
      {==}
    case Sp.Tree.cell{_, _, xs}:
      ({==}, ({==}, rep.refl(ds, xs)))

def arr.after(+ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +a: Nat, +s: Nat, +k: Nat, +z: Sp.Tree, +after: A.Dir.after(ds, es), h: A.Arr(ds, a, s, k, z)) -> A.Arr(es, a, s, k, z):
  (+t, (+ea, (sees, rest))) = h
  (t, (ea, (Ad.dir.sees(ds, es, a, t, ea, after, sees), rest)))

def rep.after(+ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, x: Sp.Tree, y: Sp.Tree, +after: A.Dir.after(ds, es), h: A.Rep(ds, x, y)) -> A.Rep(es, x, y):
  match x y h:
    case Sp.Tree.nil{} Sp.Tree.nil{} _:
      Unit{}
    case Sp.Tree.nil{} Sp.Tree.con{+y1, +ys} e0:
      Empty.absurd(A.Rep(es, Sp.Tree.nil{}, Sp.Tree.con{y1, ys}), e0)
    case Sp.Tree.nil{} Sp.Tree.leaf{+w} e0:
      Empty.absurd(A.Rep(es, Sp.Tree.nil{}, Sp.Tree.leaf{w}), e0)
    case Sp.Tree.nil{} Sp.Tree.cell{+u, +e, +ys} e0:
      Empty.absurd(A.Rep(es, Sp.Tree.nil{}, Sp.Tree.cell{u, e, ys}), e0)
    case Sp.Tree.con{+x1, +xs} Sp.Tree.nil{} e0:
      Empty.absurd(A.Rep(es, Sp.Tree.con{x1, xs}, Sp.Tree.nil{}), e0)
    case Sp.Tree.con{+x1, +xs} Sp.Tree.con{+y1, +ys} Tuple{a, b}:
      (rep.after(ds, es, x1, y1, after, a), rep.after(ds, es, xs, ys, after, b))
    case Sp.Tree.con{+x1, +xs} Sp.Tree.leaf{+w} e0:
      Empty.absurd(A.Rep(es, Sp.Tree.con{x1, xs}, Sp.Tree.leaf{w}), e0)
    case Sp.Tree.con{+x1, +xs} Sp.Tree.cell{+u, +e, +ys} e0:
      Empty.absurd(A.Rep(es, Sp.Tree.con{x1, xs}, Sp.Tree.cell{u, e, ys}), e0)
    case Sp.Tree.leaf{+v} Sp.Tree.nil{} e0:
      Empty.absurd(A.Rep(es, Sp.Tree.leaf{v}, Sp.Tree.nil{}), e0)
    case Sp.Tree.leaf{+v} Sp.Tree.con{+y1, +ys} e0:
      Empty.absurd(A.Rep(es, Sp.Tree.leaf{v}, Sp.Tree.con{y1, ys}), e0)
    case Sp.Tree.leaf{+v} Sp.Tree.leaf{+w} h0:
      h0
    case Sp.Tree.leaf{+v} Sp.Tree.cell{+u, +e, +ys} e0:
      Empty.absurd(A.Rep(es, Sp.Tree.leaf{v}, Sp.Tree.cell{u, e, ys}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.nil{} e0:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{t, d, xs}, Sp.Tree.nil{}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.con{+y1, +ys} e0:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{t, d, xs}, Sp.Tree.con{y1, ys}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.arr{+a, +s, +k, +uw1699}} h0:
      arr.after(ds, es, a, s, k, Sp.Tree.cell{t, d, xs}, after, h0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.ptr{+w0, +w1, +w2, +uw1700}} e0:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.ptr{w0, w1, w2, uw1700}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.ctor{+w0}} e0:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.ctor{w0}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.odd{+w0}} e0:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.odd{w0}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.lab{+w0}} e0:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.lab{w0}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.rfl{}} e0:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.rfl{}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.opq{}} e0:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.opq{}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.nil{}} e0:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.nil{}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.nat{+w0}} e0:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.nat{w0}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.word{+w0, +w1}} e0:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.word{w0, w1}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.u32{+w0}} e0:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.u32{w0}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.fun{+w0}} e0:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.fun{w0}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.exp{+w0}} e0:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.exp{w0}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.none{}} e0:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.none{}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.hdr{+w0, +w1}} e0:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.hdr{w0, w1}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.fwd{+w0}} e0:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.fwd{w0}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.adr{+w0}} e0:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.adr{w0}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.num{+w0}} e0:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.num{w0}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.flat{+w0, +w1}} e0:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.flat{w0, w1}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.slot{+w0, +w1}} e0:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.slot{w0, w1}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.raw{+w0}} e0:
      Empty.absurd(A.Rep(es, Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.raw{w0}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.cell{+u, +e, +ys} Tuple{a, Tuple{b, c}}:
      (a, (b, rep.after(ds, es, xs, ys, after, c)))

# the lists have as many trees, and what a collection copies does not grow
def Less(+x: Sp.Tree, +y: Sp.Tree) -> Data:
  Sp.And({Sp.Tree.count(y) == Sp.Tree.count(x) : Nat}, Sp.Le(Sp.Tree.words(y), Sp.Tree.words(x)))

def less.cell(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +u: Nt.Cell, +e: Bool, +ys: Sp.Tree, h: Less(xs, ys)) -> Less(Sp.Tree.cell{t, d, xs}, Sp.Tree.cell{u, e, ys}):
  (c, +w) = h
  ({==}, (%Equal.sym(Nat, Sp.Tree.count(ys), Sp.Tree.count(xs), c) : Sp.Le(Nat.add(_, Sp.Tree.words(ys)), Nat.add(Sp.Tree.count(xs), Sp.Tree.words(xs)));
    L.lin([Sp.Tree.count(xs), Sp.Tree.words(ys), Sp.Tree.words(xs)], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{0n}, L.V{2n}}, [L.F{L.V{1n}, L.V{2n}}], (w, Unit{}), {==})))

def less.con(+x: Sp.Tree, +xs: Sp.Tree, +y: Sp.Tree, +ys: Sp.Tree, a: Less(x, y), b: Less(xs, ys)) -> Less(Sp.Tree.con{x, xs}, Sp.Tree.con{y, ys}):
  (_, +a1) = a
  (c, +b1) = b
  (Equal.cong(Nat, Nat, n => 1n+n, Sp.Tree.count(ys), Sp.Tree.count(xs), c),
    L.lin([Sp.Tree.words(y), Sp.Tree.words(ys), Sp.Tree.words(x), Sp.Tree.words(xs)], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{2n}, L.V{3n}}, [L.F{L.V{0n}, L.V{2n}}, L.F{L.V{1n}, L.V{3n}}], (a1, (b1, Unit{})), {==}))

def rep.less(+ds: List<&2, A.Blk>, x: Sp.Tree, y: Sp.Tree, h: A.Rep(ds, x, y)) -> Less(x, y):
  match x y h:
    case Sp.Tree.nil{} Sp.Tree.nil{} _:
      ({==}, {==})
    case Sp.Tree.nil{} Sp.Tree.con{+y1, +ys} e0:
      Empty.absurd(Less(Sp.Tree.nil{}, Sp.Tree.con{y1, ys}), e0)
    case Sp.Tree.nil{} Sp.Tree.leaf{+w} e0:
      Empty.absurd(Less(Sp.Tree.nil{}, Sp.Tree.leaf{w}), e0)
    case Sp.Tree.nil{} Sp.Tree.cell{+u, +e, +ys} e0:
      Empty.absurd(Less(Sp.Tree.nil{}, Sp.Tree.cell{u, e, ys}), e0)
    case Sp.Tree.con{+x1, +xs} Sp.Tree.nil{} e0:
      Empty.absurd(Less(Sp.Tree.con{x1, xs}, Sp.Tree.nil{}), e0)
    case Sp.Tree.con{+x1, +xs} Sp.Tree.con{+y1, +ys} Tuple{a, b}:
      less.con(x1, xs, y1, ys, rep.less(ds, x1, y1, a), rep.less(ds, xs, ys, b))
    case Sp.Tree.con{+x1, +xs} Sp.Tree.leaf{+w} e0:
      Empty.absurd(Less(Sp.Tree.con{x1, xs}, Sp.Tree.leaf{w}), e0)
    case Sp.Tree.con{+x1, +xs} Sp.Tree.cell{+u, +e, +ys} e0:
      Empty.absurd(Less(Sp.Tree.con{x1, xs}, Sp.Tree.cell{u, e, ys}), e0)
    case Sp.Tree.leaf{+v} Sp.Tree.nil{} e0:
      Empty.absurd(Less(Sp.Tree.leaf{v}, Sp.Tree.nil{}), e0)
    case Sp.Tree.leaf{+v} Sp.Tree.con{+y1, +ys} e0:
      Empty.absurd(Less(Sp.Tree.leaf{v}, Sp.Tree.con{y1, ys}), e0)
    case Sp.Tree.leaf{+v} Sp.Tree.leaf{+w} h0:
      ({==}, {==})
    case Sp.Tree.leaf{+v} Sp.Tree.cell{+u, +e, +ys} e0:
      Empty.absurd(Less(Sp.Tree.leaf{v}, Sp.Tree.cell{u, e, ys}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.nil{} e0:
      Empty.absurd(Less(Sp.Tree.cell{t, d, xs}, Sp.Tree.nil{}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.con{+y1, +ys} e0:
      Empty.absurd(Less(Sp.Tree.cell{t, d, xs}, Sp.Tree.con{y1, ys}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.arr{+a, +s, +k, +uw1701}} h0:
      ({==}, L.lin([Sp.Tree.words(Sp.Tree.cell{t, d, xs})], L.C{0n}, L.V{0n}, [], Unit{}, {==}))
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.ptr{+w0, +w1, +w2, +uw1702}} e0:
      Empty.absurd(Less(Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.ptr{w0, w1, w2, uw1702}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.ctor{+w0}} e0:
      Empty.absurd(Less(Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.ctor{w0}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.odd{+w0}} e0:
      Empty.absurd(Less(Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.odd{w0}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.lab{+w0}} e0:
      Empty.absurd(Less(Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.lab{w0}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.rfl{}} e0:
      Empty.absurd(Less(Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.rfl{}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.opq{}} e0:
      Empty.absurd(Less(Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.opq{}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.nil{}} e0:
      Empty.absurd(Less(Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.nil{}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.nat{+w0}} e0:
      Empty.absurd(Less(Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.nat{w0}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.word{+w0, +w1}} e0:
      Empty.absurd(Less(Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.word{w0, w1}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.u32{+w0}} e0:
      Empty.absurd(Less(Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.u32{w0}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.fun{+w0}} e0:
      Empty.absurd(Less(Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.fun{w0}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.exp{+w0}} e0:
      Empty.absurd(Less(Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.exp{w0}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.none{}} e0:
      Empty.absurd(Less(Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.none{}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.hdr{+w0, +w1}} e0:
      Empty.absurd(Less(Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.hdr{w0, w1}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.fwd{+w0}} e0:
      Empty.absurd(Less(Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.fwd{w0}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.adr{+w0}} e0:
      Empty.absurd(Less(Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.adr{w0}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.num{+w0}} e0:
      Empty.absurd(Less(Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.num{w0}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.flat{+w0, +w1}} e0:
      Empty.absurd(Less(Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.flat{w0, w1}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.slot{+w0, +w1}} e0:
      Empty.absurd(Less(Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.slot{w0, w1}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.raw{+w0}} e0:
      Empty.absurd(Less(Sp.Tree.cell{t, d, xs}, Sp.Tree.leaf{Nt.Wd.raw{w0}}), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.cell{+u, +e, +ys} Tuple{a, Tuple{b, c}}:
      less.cell(t, d, xs, u, e, ys, rep.less(ds, xs, ys, c))

# Words
# -----

# P holds for a tree that is z (p is P(z): the kernel gives no type to a bare function that it meets
# at the head of a term, so a def with P in its body gives p applied), where flat arrays of m can stand for some parts
def Stand.of(-p: Data, -P: Sp.Tree -> Data, +m: List<&2, Nt.Wd>, +z: Sp.Tree) -> Data:
  Sp.Alt(p, Hp.Ex(List<&2, A.Blk>, ds => Sp.And(Dir.of(m, ds), Hp.Ex(Sp.Tree, y => Sp.And(A.Rep(ds, z, y), P(y))))))

def Stand(-P: Sp.Tree -> Data, +m: List<&2, Nt.Wd>, +z: Sp.Tree) -> Data:
  Sp.Alt(P(z), Hp.Ex(List<&2, A.Blk>, ds => Sp.And(Dir.of(m, ds), Hp.Ex(Sp.Tree, y => Sp.And(A.Rep(ds, z, y), P(y))))))

def stand.map.of(-Q: Sp.Tree -> Data, +n: List<&2, Nt.Wd>, +z: Sp.Tree, +ds: List<&2, A.Blk>, +y: Sp.Tree, +rep: A.Rep(ds, z, y), q: Q(y), g: Grown(n, ds)) -> Stand(Q, n, z):
  (+es, (hn, +after)) = g
  Inr{(es, (hn, (y, (rep.after(ds, es, z, y, after, rep), q))))}

def stand.map(-P: Sp.Tree -> Data, -Q: Sp.Tree -> Data, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +z: Sp.Tree, grows: Grows(m, n), f: @+y: Sp.Tree -> P(y) -> Q(y), h: Stand(P, m, z)) -> Stand(Q, n, z):
  match h:
    case Inl{p}:
      Inl{f(z, p)}
    case Inr{Tuple{+ds, Tuple{hm, Tuple{+y, Tuple{+rep, p}}}}}:
      stand.map.of(Q, n, z, ds, y, rep, f(y, p), grows.dir(m, n, ds, grows, hm))

# the word w holds the tree z; the words from the address a on, those of the list zs; and
# the words ws
def Holds(z: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, w: Nt.Wd) -> Data:
  Stand.of(Sp.Holds(z, m, new, old, w), y => Sp.Holds(y, m, new, old, w), m, z)

def Holds.list(zs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, a: Nat) -> Data:
  match zs a:
    case Sp.Tree.nil{} _:
      Unit
    case Sp.Tree.con{x, rest} +a0:
      Sp.And(Holds(x, m, new, old, Nt.Mem.get(m, a0)), Holds.list(rest, m, new, old, 1n+a0))
    case _ _:
      Empty

def Holds.each(zs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, ws: List<&2, Nt.Wd>) -> Data:
  Stand.of(Sp.Holds.all(zs, m, new, old, ws), y => Sp.Holds.all(y, m, new, old, ws), m, zs)

def Holds.all(zs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, ws: List<&2, Nt.Wd>) -> Data:
  match zs ws:
    case Sp.Tree.nil{} Nil{}:
      Unit
    case Sp.Tree.con{x, rest} Con{w, more}:
      Sp.And(Holds(x, m, new, old, w), Holds.all(rest, m, new, old, more))
    case _ _:
      Empty

def stand.in(-P: Sp.Tree -> Data, +m: List<&2, Nt.Wd>, +z: Sp.Tree, +ds: List<&2, A.Blk>, +y: Sp.Tree, d: Dir.of(m, ds), rep: A.Rep(ds, z, y), p: P(y)) -> Stand(P, m, z):
  Inr{(ds, (d, (y, (rep, p))))}

# LAWS: the words of a list hold it one by one, or as a whole
def each.con(+m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +x: Sp.Tree, +xs: Sp.Tree, +w: Nt.Wd, +ws: List<&2, Nt.Wd>, a: Holds(x, m, new, old, w), b: Holds.each(xs, m, new, old, ws)) -> Holds.each(Sp.Tree.con{x, xs}, m, new, old, Con{w, ws}):
  match a b:
    case Inl{p} Inl{q}:
      Inl{(p, q)}
    case Inl{p} Inr{Tuple{+ds, Tuple{d, Tuple{+y, Tuple{r, q}}}}}:
      Inr{(ds, (d, (Sp.Tree.con{x, y}, ((rep.refl(ds, x), r), (p, q)))))}
    case Inr{Tuple{+ds, Tuple{d, Tuple{+y, Tuple{r, p}}}}} Inl{q}:
      Inr{(ds, (d, (Sp.Tree.con{y, xs}, ((r, rep.refl(ds, xs)), (p, q)))))}
    case Inr{Tuple{+ds, Tuple{+d, Tuple{+y, Tuple{r, p}}}}} Inr{Tuple{+es, Tuple{e, Tuple{+z, Tuple{r2, q}}}}}:
      Inr{(ds, (d, (Sp.Tree.con{y, z}, ((r, (%dir.of.same(m, es, ds, e, d) : A.Rep(_, xs, z); r2)), (p, q)))))}

def all.each(zs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, ws: List<&2, Nt.Wd>, h: Holds.all(zs, m, new, old, ws)) -> Holds.each(zs, m, new, old, ws):
  match zs ws h:
    case Sp.Tree.nil{} Nil{} _:
      Inl{Unit{}}
    case Sp.Tree.con{+x, +rest} Con{+w, +more} Tuple{a, b}:
      each.con(m, new, old, x, rest, w, more, a, all.each(rest, m, new, old, more, b))
    case Sp.Tree.nil{} Con{+w, +more} e:
      Empty.absurd(Holds.each(Sp.Tree.nil{}, m, new, old, Con{w, more}), e)
    case Sp.Tree.con{+x, +rest} Nil{} e:
      Empty.absurd(Holds.each(Sp.Tree.con{x, rest}, m, new, old, Nil{}), e)
    case Sp.Tree.leaf{+x} +ws0 e:
      Empty.absurd(Holds.each(Sp.Tree.leaf{x}, m, new, old, ws0), e)
    case Sp.Tree.cell{+t, +d, +xs} +ws0 e:
      Empty.absurd(Holds.each(Sp.Tree.cell{t, d, xs}, m, new, old, ws0), e)

def all.of(zs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, ws: List<&2, Nt.Wd>, h: Sp.Holds.all(zs, m, new, old, ws)) -> Holds.all(zs, m, new, old, ws):
  match zs ws h:
    case Sp.Tree.nil{} Nil{} _:
      Unit{}
    case Sp.Tree.con{+x, +rest} Con{+w, +more} Tuple{a, b}:
      (Inl{a}, all.of(rest, m, new, old, more, b))
    case Sp.Tree.nil{} Con{+w, +more} e:
      Empty.absurd(Holds.all(Sp.Tree.nil{}, m, new, old, Con{w, more}), e)
    case Sp.Tree.con{+x, +rest} Nil{} e:
      Empty.absurd(Holds.all(Sp.Tree.con{x, rest}, m, new, old, Nil{}), e)
    case Sp.Tree.leaf{+x} +ws0 e:
      Empty.absurd(Holds.all(Sp.Tree.leaf{x}, m, new, old, ws0), e)
    case Sp.Tree.cell{+t, +d, +xs} +ws0 e:
      Empty.absurd(Holds.all(Sp.Tree.cell{t, d, xs}, m, new, old, ws0), e)

def rep.all(zs: Sp.Tree, ys: Sp.Tree, +ds: List<&2, A.Blk>, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, ws: List<&2, Nt.Wd>, +d: Dir.of(m, ds), r: A.Rep(ds, zs, ys), h: Sp.Holds.all(ys, m, new, old, ws)) -> Holds.all(zs, m, new, old, ws):
  match zs ys ws r h:
    case Sp.Tree.nil{} Sp.Tree.nil{} Nil{} _ _:
      Unit{}
    case Sp.Tree.con{+x, +xs} Sp.Tree.con{+y, +more} Con{+w, +ws1} Tuple{r1, r2} Tuple{a, b}:
      (Inr{(ds, (d, (y, (r1, a))))}, rep.all(xs, more, ds, m, new, old, ws1, d, r2, b))
    case Sp.Tree.nil{} Sp.Tree.nil{} Con{+w, +ws1} _ e:
      Empty.absurd(Holds.all(Sp.Tree.nil{}, m, new, old, Con{w, ws1}), e)
    case Sp.Tree.nil{} Sp.Tree.con{+y, +more} +ws0 e _:
      Empty.absurd(Holds.all(Sp.Tree.nil{}, m, new, old, ws0), e)
    case Sp.Tree.nil{} Sp.Tree.leaf{+v1} +ws0 e _:
      Empty.absurd(Holds.all(Sp.Tree.nil{}, m, new, old, ws0), e)
    case Sp.Tree.nil{} Sp.Tree.cell{+t1, +d2, +ys1} +ws0 e _:
      Empty.absurd(Holds.all(Sp.Tree.nil{}, m, new, old, ws0), e)
    case Sp.Tree.con{+x, +xs} Sp.Tree.nil{} +ws0 e _:
      Empty.absurd(Holds.all(Sp.Tree.con{x, xs}, m, new, old, ws0), e)
    case Sp.Tree.con{+x, +xs} Sp.Tree.con{+y, +more} Nil{} _ e:
      Empty.absurd(Holds.all(Sp.Tree.con{x, xs}, m, new, old, Nil{}), e)
    case Sp.Tree.con{+x, +xs} Sp.Tree.leaf{+v1} +ws0 e _:
      Empty.absurd(Holds.all(Sp.Tree.con{x, xs}, m, new, old, ws0), e)
    case Sp.Tree.con{+x, +xs} Sp.Tree.cell{+t1, +d2, +ys1} +ws0 e _:
      Empty.absurd(Holds.all(Sp.Tree.con{x, xs}, m, new, old, ws0), e)
    case Sp.Tree.leaf{+v} Sp.Tree.nil{} +ws0 e _:
      Empty.absurd(Holds.all(Sp.Tree.leaf{v}, m, new, old, ws0), e)
    case Sp.Tree.leaf{+v} Sp.Tree.con{+y, +more} +ws0 e _:
      Empty.absurd(Holds.all(Sp.Tree.leaf{v}, m, new, old, ws0), e)
    case Sp.Tree.leaf{+v} Sp.Tree.leaf{+v1} +ws0 _ e:
      Empty.absurd(Holds.all(Sp.Tree.leaf{v}, m, new, old, ws0), e)
    case Sp.Tree.leaf{+v} Sp.Tree.cell{+t1, +d2, +ys1} +ws0 e _:
      Empty.absurd(Holds.all(Sp.Tree.leaf{v}, m, new, old, ws0), e)
    case Sp.Tree.cell{+t, +d1, +xs} Sp.Tree.nil{} +ws0 e _:
      Empty.absurd(Holds.all(Sp.Tree.cell{t, d1, xs}, m, new, old, ws0), e)
    case Sp.Tree.cell{+t, +d1, +xs} Sp.Tree.con{+y, +more} +ws0 e _:
      Empty.absurd(Holds.all(Sp.Tree.cell{t, d1, xs}, m, new, old, ws0), e)
    case Sp.Tree.cell{+t, +d1, +xs} Sp.Tree.leaf{+v1} +ws0 _ e:
      Empty.absurd(Holds.all(Sp.Tree.cell{t, d1, xs}, m, new, old, ws0), e)
    case Sp.Tree.cell{+t, +d1, +xs} Sp.Tree.cell{+t1, +d2, +ys1} +ws0 _ e:
      Empty.absurd(Holds.all(Sp.Tree.cell{t, d1, xs}, m, new, old, ws0), e)

def each.all(+zs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +ws: List<&2, Nt.Wd>, h: Holds.each(zs, m, new, old, ws)) -> Holds.all(zs, m, new, old, ws):
  match h:
    case Inl{a}:
      all.of(zs, m, new, old, ws, a)
    case Inr{Tuple{+ds, Tuple{d, Tuple{+ys, Tuple{r, a}}}}}:
      rep.all(zs, ys, ds, m, new, old, ws, d, r, a)

# Laws: what a word holds
# -----------------------

def Keeps(+m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +n: List<&2, Nt.Wd>, +new2: List<&2, Sp.Spot>, +old2: List<&2, Sp.Spot>) -> Data:
  Sp.And(Hp.Keeps(m, new, old, n, new2, old2), Grows(m, n))

# LAWS: gc_heap.bend, keep and keep.all
def keep(+x: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +n: List<&2, Nt.Wd>, +new2: List<&2, Sp.Spot>, +old2: List<&2, Sp.Spot>, keeps: Keeps(m, new, old, n, new2, old2), +w: Nt.Wd, h: Holds(x, m, new, old, w)) -> Holds(x, n, new2, old2, w):
  (+k, g) = keeps
  stand.map(y => Sp.Holds(y, m, new, old, w), y => Sp.Holds(y, n, new2, old2, w), m, n, x, g, +y => p => Hp.keep(y, m, new, old, n, new2, old2, k, w, p), h)

def keep.all(+xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +n: List<&2, Nt.Wd>, +new2: List<&2, Sp.Spot>, +old2: List<&2, Sp.Spot>, keeps: Keeps(m, new, old, n, new2, old2), +ws: List<&2, Nt.Wd>, h: Holds.all(xs, m, new, old, ws)) -> Holds.all(xs, n, new2, old2, ws):
  (+k, g) = keeps
  each.all(xs, n, new2, old2, ws, stand.map(y => Sp.Holds.all(y, m, new, old, ws), y => Sp.Holds.all(y, n, new2, old2, ws), m, n, xs, g, +y => p => Hp.keep.all(y, m, new, old, n, new2, old2, k, ws, p), all.each(xs, m, new, old, ws, h)))

def keeps.refl(+m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>) -> Keeps(m, new, old, m, new, old):
  (Hp.keeps.refl(m, new, old), grows.refl(m))

def keeps.trans(+m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +n: List<&2, Nt.Wd>, +new2: List<&2, Sp.Spot>, +old2: List<&2, Sp.Spot>, +o: List<&2, Nt.Wd>, +new3: List<&2, Sp.Spot>, +old3: List<&2, Sp.Spot>,
  a: Keeps(m, new, old, n, new2, old2), b: Keeps(n, new2, old2, o, new3, old3)) -> Keeps(m, new, old, o, new3, old3):
  (+k, g) = a
  (+l, h) = b
  (Hp.keeps.trans(m, new, old, n, new2, old2, o, new3, old3, k, l), grows.trans(m, n, o, g, h))

# Trees that no flat array stands for
# -----------------------------------

# a kind of cell that a flat array can not be
def Cell.is_solid(t: Nt.Cell) -> Bool:
  match t:
    case Nt.Cell.ctor{+k, +n}:
      Bool.not(Nm.Name.same(k, Sl.Name.leaf()) && Nat.is_eq(n, 1n)) && Bool.not(Nm.Name.same(k, Sl.Name.node()) && Nat.is_eq(n, 2n))
    case _:
      True{}

# a flat array, of 2^k elements, is a cell of this kind
def Cell.flat(k: Nat) -> Nt.Cell:
  match k:
    case 0n:
      Nt.Cell.ctor{Sl.Name.leaf(), 1n}
    case 1n+_:
      Nt.Cell.ctor{Sl.Name.node(), 2n}

def Tree.kind(z: Sp.Tree) -> Nt.Cell:
  match z:
    case Sp.Tree.cell{t, _, _}:
      t
    case _:
      Nt.Cell.con{}

def flat.kind(+g: A.Sh, k: Nat, +s: Nat, +es: List<&2, A.Row()>) -> {Tree.kind(A.Els.tree(g, k, s, es)) == Cell.flat(k) : Nt.Cell}:
  match k:
    case 0n:
      {==}
    case 1n+_:
      {==}

def flat.not(k: Nat) -> {Cell.is_solid(Cell.flat(k)) == False{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+_:
      {==}

def arr.kind(+ds: List<&2, A.Blk>, +a: Nat, +s: Nat, +k: Nat, +t: Nt.Cell, +d: Bool, +xs: Sp.Tree, h: A.Arr(ds, a, s, k, Sp.Tree.cell{t, d, xs})) -> {t == Cell.flat(k) : Nt.Cell}:
  (+g, (+es, (_, (_, (_, e))))) = h
  Equal.trans(Nt.Cell, t, Tree.kind(A.Els.tree(g, k, s, es)), Cell.flat(k), Equal.cong(Sp.Tree, Nt.Cell, z => Tree.kind(z), Sp.Tree.cell{t, d, xs}, A.Els.tree(g, k, s, es), e), flat.kind(g, k, s, es))

def Tree.data(z: Sp.Tree) -> Bool:
  match z:
    case Sp.Tree.cell{_, d, _}:
      d
    case _:
      True{}

def flat.data(+g: A.Sh, k: Nat, +s: Nat, +es: List<&2, A.Row()>) -> {Tree.data(A.Els.tree(g, k, s, es)) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+_:
      {==}

def arr.data(+ds: List<&2, A.Blk>, +a: Nat, +s: Nat, +k: Nat, +t: Nt.Cell, +d: Bool, +xs: Sp.Tree, h: A.Arr(ds, a, s, k, Sp.Tree.cell{t, d, xs})) -> {d == True{} : Bool}:
  (+g, (+es, (_, (_, (_, e))))) = h
  Equal.trans(Bool, d, Tree.data(A.Els.tree(g, k, s, es)), True{}, Equal.cong(Sp.Tree, Bool, z => Tree.data(z), Sp.Tree.cell{t, d, xs}, A.Els.tree(g, k, s, es), e), flat.data(g, k, s, es))

# a flat array is such a cell, of Data
def arr.shape(+ds: List<&2, A.Blk>, +a: Nat, +s: Nat, +k: Nat, +t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +h: A.Arr(ds, a, s, k, Sp.Tree.cell{t, d, xs})) -> Sp.And({t == Cell.flat(k) : Nt.Cell}, {d == True{} : Bool}):
  (arr.kind(ds, a, s, k, t, d, xs, h), arr.data(ds, a, s, k, t, d, xs, h))

def solid.no(-G: Data, +t: Nt.Cell, +k: Nat, +solid: {Cell.is_solid(t) == True{} : Bool}, +e: {t == Cell.flat(k) : Nt.Cell}) -> G:
  K.ff(G, Equal.trans(Bool, False{}, Cell.is_solid(Cell.flat(k)), True{}, Equal.sym(Bool, Cell.is_solid(Cell.flat(k)), False{}, flat.not(k)), (%e : {Cell.is_solid(_) == True{} : Bool}; solid)))

# what stands for a cell of such a kind is a cell, whose list stands for its list
def Solid(+ds: List<&2, A.Blk>, +t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +y: Sp.Tree) -> Data:
  Hp.Ex(Sp.Tree, ys => Sp.And({y == Sp.Tree.cell{t, d, ys} : Sp.Tree}, A.Rep(ds, xs, ys)))

def solid.of(+ds: List<&2, A.Blk>, +t: Nt.Cell, +d: Bool, +xs: Sp.Tree, y: Sp.Tree, +solid: {Cell.is_solid(t) == True{} : Bool}, h: A.Rep(ds, Sp.Tree.cell{t, d, xs}, y)) -> Solid(ds, t, d, xs, y):
  match y h:
    case Sp.Tree.cell{+u, +e, +ys} Tuple{a, Tuple{b, c}}:
      (ys, ((%a : {Sp.Tree.cell{_, e, ys} == Sp.Tree.cell{t, d, ys} : Sp.Tree}; %b : {Sp.Tree.cell{t, _, ys} == Sp.Tree.cell{t, d, ys} : Sp.Tree}; {==}), c))
    case Sp.Tree.leaf{Nt.Wd.arr{+a, +s, +k, +uw1703}} h0:
      solid.no(Solid(ds, t, d, xs, Sp.Tree.leaf{Nt.Wd.arr{a, s, k, uw1703}}), t, k, solid, arr.kind(ds, a, s, k, t, d, xs, h0))
    case Sp.Tree.nil{} e0:
      Empty.absurd(Solid(ds, t, d, xs, Sp.Tree.nil{}), e0)
    case Sp.Tree.con{+y1, +ys} e0:
      Empty.absurd(Solid(ds, t, d, xs, Sp.Tree.con{y1, ys}), e0)
    case Sp.Tree.leaf{Nt.Wd.ptr{+w0, +w1, +w2, +uw1704}} e0:
      Empty.absurd(Solid(ds, t, d, xs, Sp.Tree.leaf{Nt.Wd.ptr{w0, w1, w2, uw1704}}), e0)
    case Sp.Tree.leaf{Nt.Wd.ctor{+w0}} e0:
      Empty.absurd(Solid(ds, t, d, xs, Sp.Tree.leaf{Nt.Wd.ctor{w0}}), e0)
    case Sp.Tree.leaf{Nt.Wd.odd{+w0}} e0:
      Empty.absurd(Solid(ds, t, d, xs, Sp.Tree.leaf{Nt.Wd.odd{w0}}), e0)
    case Sp.Tree.leaf{Nt.Wd.lab{+w0}} e0:
      Empty.absurd(Solid(ds, t, d, xs, Sp.Tree.leaf{Nt.Wd.lab{w0}}), e0)
    case Sp.Tree.leaf{Nt.Wd.rfl{}} e0:
      Empty.absurd(Solid(ds, t, d, xs, Sp.Tree.leaf{Nt.Wd.rfl{}}), e0)
    case Sp.Tree.leaf{Nt.Wd.opq{}} e0:
      Empty.absurd(Solid(ds, t, d, xs, Sp.Tree.leaf{Nt.Wd.opq{}}), e0)
    case Sp.Tree.leaf{Nt.Wd.nil{}} e0:
      Empty.absurd(Solid(ds, t, d, xs, Sp.Tree.leaf{Nt.Wd.nil{}}), e0)
    case Sp.Tree.leaf{Nt.Wd.nat{+w0}} e0:
      Empty.absurd(Solid(ds, t, d, xs, Sp.Tree.leaf{Nt.Wd.nat{w0}}), e0)
    case Sp.Tree.leaf{Nt.Wd.word{+w0, +w1}} e0:
      Empty.absurd(Solid(ds, t, d, xs, Sp.Tree.leaf{Nt.Wd.word{w0, w1}}), e0)
    case Sp.Tree.leaf{Nt.Wd.u32{+w0}} e0:
      Empty.absurd(Solid(ds, t, d, xs, Sp.Tree.leaf{Nt.Wd.u32{w0}}), e0)
    case Sp.Tree.leaf{Nt.Wd.fun{+w0}} e0:
      Empty.absurd(Solid(ds, t, d, xs, Sp.Tree.leaf{Nt.Wd.fun{w0}}), e0)
    case Sp.Tree.leaf{Nt.Wd.exp{+w0}} e0:
      Empty.absurd(Solid(ds, t, d, xs, Sp.Tree.leaf{Nt.Wd.exp{w0}}), e0)
    case Sp.Tree.leaf{Nt.Wd.none{}} e0:
      Empty.absurd(Solid(ds, t, d, xs, Sp.Tree.leaf{Nt.Wd.none{}}), e0)
    case Sp.Tree.leaf{Nt.Wd.hdr{+w0, +w1}} e0:
      Empty.absurd(Solid(ds, t, d, xs, Sp.Tree.leaf{Nt.Wd.hdr{w0, w1}}), e0)
    case Sp.Tree.leaf{Nt.Wd.fwd{+w0}} e0:
      Empty.absurd(Solid(ds, t, d, xs, Sp.Tree.leaf{Nt.Wd.fwd{w0}}), e0)
    case Sp.Tree.leaf{Nt.Wd.adr{+w0}} e0:
      Empty.absurd(Solid(ds, t, d, xs, Sp.Tree.leaf{Nt.Wd.adr{w0}}), e0)
    case Sp.Tree.leaf{Nt.Wd.num{+w0}} e0:
      Empty.absurd(Solid(ds, t, d, xs, Sp.Tree.leaf{Nt.Wd.num{w0}}), e0)
    case Sp.Tree.leaf{Nt.Wd.flat{+w0, +w1}} e0:
      Empty.absurd(Solid(ds, t, d, xs, Sp.Tree.leaf{Nt.Wd.flat{w0, w1}}), e0)
    case Sp.Tree.leaf{Nt.Wd.slot{+w0, +w1}} e0:
      Empty.absurd(Solid(ds, t, d, xs, Sp.Tree.leaf{Nt.Wd.slot{w0, w1}}), e0)
    case Sp.Tree.leaf{Nt.Wd.raw{+w0}} e0:
      Empty.absurd(Solid(ds, t, d, xs, Sp.Tree.leaf{Nt.Wd.raw{w0}}), e0)

def rep.leaf(+ds: List<&2, A.Blk>, +v: Nt.Wd, y: Sp.Tree, h: A.Rep(ds, Sp.Tree.leaf{v}, y)) -> {y == Sp.Tree.leaf{v} : Sp.Tree}:
  match y h:
    case Sp.Tree.leaf{+w} e:
      %e : {Sp.Tree.leaf{_} == Sp.Tree.leaf{v} : Sp.Tree}
      {==}
    case Sp.Tree.nil{} e0:
      Empty.absurd({Sp.Tree.nil{} == Sp.Tree.leaf{v} : Sp.Tree}, e0)
    case Sp.Tree.con{+y1, +ys} e0:
      Empty.absurd({Sp.Tree.con{y1, ys} == Sp.Tree.leaf{v} : Sp.Tree}, e0)
    case Sp.Tree.cell{+t, +d, +ys} e0:
      Empty.absurd({Sp.Tree.cell{t, d, ys} == Sp.Tree.leaf{v} : Sp.Tree}, e0)

# LAW: the word of a leaf is this word
def leaf(+v: Nt.Wd, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +w: Nt.Wd, h: Holds(Sp.Tree.leaf{v}, m, new, old, w)) -> Sp.Holds(Sp.Tree.leaf{v}, m, new, old, w):
  match h:
    case Inl{p}:
      p
    case Inr{Tuple{+ds, Tuple{_, Tuple{+y, Tuple{r, p}}}}}:
      %rep.leaf(ds, v, y, r) : Sp.Holds(_, m, new, old, w)
      p

# the item i of what stands for a list
def Item(+ds: List<&2, A.Blk>, +ys: Sp.Tree, +i: Nat, +x: Sp.Tree) -> Data:
  Hp.Ex(Sp.Tree, y => Sp.And({Hp.Tree.at(ys, i) == Some{y} : Maybe<&2, Sp.Tree>}, A.Rep(ds, x, y)))

def item.here(+ds: List<&2, A.Blk>, +y1: Sp.Tree, +ys: Sp.Tree, +x1: Sp.Tree, +x: Sp.Tree, e: {Some{x1} == Some{x} : Maybe<&2, Sp.Tree>}, r: A.Rep(ds, x1, y1)) -> Item(ds, Sp.Tree.con{y1, ys}, 0n, x):
  (y1, ({==}, (%K.some.inj(Sp.Tree, x1, x, e) : A.Rep(ds, _, y1); r)))

def item.not(-G: Data, +x: Sp.Tree, e: {None{} == Some{x} : Maybe<&2, Sp.Tree>}) -> G:
  K.none.some(Sp.Tree, G, x, e)

def rep.item(+ds: List<&2, A.Blk>, xs: Sp.Tree, ys: Sp.Tree, i: Nat, +x: Sp.Tree, e: {Hp.Tree.at(xs, i) == Some{x} : Maybe<&2, Sp.Tree>}, r: A.Rep(ds, xs, ys)) -> Item(ds, ys, i, x):
  match xs ys i e r:
    case Sp.Tree.con{+x1, +xs1} Sp.Tree.con{+y1, +ys1} 0n e0 Tuple{r1, _}:
      item.here(ds, y1, ys1, x1, x, e0, r1)
    case Sp.Tree.con{+x1, +xs1} Sp.Tree.con{+y1, +ys1} 1n+(+p) e0 Tuple{_, r2}:
      rep.item(ds, xs1, ys1, p, x, e0, r2)
    case Sp.Tree.con{+x1, +xs1} Sp.Tree.nil{} 0n _ r0:
      Empty.absurd(Item(ds, Sp.Tree.nil{}, 0n, x), r0)
    case Sp.Tree.con{+x1, +xs1} Sp.Tree.nil{} 1n+(+p) _ r0:
      Empty.absurd(Item(ds, Sp.Tree.nil{}, 1n+p, x), r0)
    case Sp.Tree.con{+x1, +xs1} Sp.Tree.leaf{+v1} 0n _ r0:
      Empty.absurd(Item(ds, Sp.Tree.leaf{v1}, 0n, x), r0)
    case Sp.Tree.con{+x1, +xs1} Sp.Tree.leaf{+v1} 1n+(+p) _ r0:
      Empty.absurd(Item(ds, Sp.Tree.leaf{v1}, 1n+p, x), r0)
    case Sp.Tree.con{+x1, +xs1} Sp.Tree.cell{+t1, +d2, +ys1} 0n _ r0:
      Empty.absurd(Item(ds, Sp.Tree.cell{t1, d2, ys1}, 0n, x), r0)
    case Sp.Tree.con{+x1, +xs1} Sp.Tree.cell{+t1, +d2, +ys1} 1n+(+p) _ r0:
      Empty.absurd(Item(ds, Sp.Tree.cell{t1, d2, ys1}, 1n+p, x), r0)
    case Sp.Tree.nil{} +y0 +i0 e0 _:
      item.not(Item(ds, y0, i0, x), x, e0)
    case Sp.Tree.leaf{+v} +y0 +i0 e0 _:
      item.not(Item(ds, y0, i0, x), x, e0)
    case Sp.Tree.cell{+t, +d1, +xs1} +y0 +i0 e0 _:
      item.not(Item(ds, y0, i0, x), x, e0)

# Cells
# -----

# the word w is a flat array that is the tree z
def Flat(+z: Sp.Tree, +m: List<&2, Nt.Wd>, +w: Nt.Wd) -> Data:
  Hp.Ex(List<&2, A.Blk>, ds => Hp.Ex(Nat, a => Hp.Ex(Nat, s => Hp.Ex(Nat, k => Hp.Ex(Bool, u => Sp.And({w == Nt.Wd.arr{a, s, k, u} : Nt.Wd}, Sp.And(Dir.of(m, ds), A.Arr(ds, a, s, k, z))))))))

# the word w is a cell of the kind t, whose words hold trees that stand for those of xs
def Cell(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +w: Nt.Wd) -> Data:
  Stand.of(Sp.Holds(Sp.Tree.cell{t, d, xs}, m, new, old, w), ys => Sp.Holds(Sp.Tree.cell{t, d, ys}, m, new, old, w), m, xs)

def holds.arr(+m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +v: Nt.Wd, +w: Nt.Wd, h: Sp.Holds(Sp.Tree.leaf{v}, m, new, old, w)) -> {w == v : Nt.Wd}:
  (e, _) = h
  Equal.sym(Nt.Wd, v, w, e)

def open.of(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +w: Nt.Wd, +ds: List<&2, A.Blk>, y: Sp.Tree, +dir: Dir.of(m, ds), r: A.Rep(ds, Sp.Tree.cell{t, d, xs}, y), p: Sp.Holds(y, m, new, old, w)) -> Sp.Alt(Flat(Sp.Tree.cell{t, d, xs}, m, w), Cell(t, d, xs, m, new, old, w)):
  match y r p:
    case Sp.Tree.cell{+u, +e, +ys} Tuple{a, Tuple{b, c}} q:
      Inr{Inr{(ds, (dir, (ys, (c, (%Equal.sym(Nt.Cell, t, u, a) : Sp.Holds(Sp.Tree.cell{_, d, ys}, m, new, old, w); %Equal.sym(Bool, d, e, b) : Sp.Holds(Sp.Tree.cell{u, _, ys}, m, new, old, w); q)))))}}
    case Sp.Tree.leaf{Nt.Wd.arr{+a, +s, +k, +uw1705}} r0 q:
      Inl{(ds, (a, (s, (k, (uw1705, (holds.arr(m, new, old, Nt.Wd.arr{a, s, k, uw1705}, w, q), (dir, r0)))))))}
    case Sp.Tree.nil{} r0 _:
      Empty.absurd(Sp.Alt(Flat(Sp.Tree.cell{t, d, xs}, m, w), Cell(t, d, xs, m, new, old, w)), r0)
    case Sp.Tree.con{+y1, +ys} r0 _:
      Empty.absurd(Sp.Alt(Flat(Sp.Tree.cell{t, d, xs}, m, w), Cell(t, d, xs, m, new, old, w)), r0)
    case Sp.Tree.leaf{Nt.Wd.ptr{+w0, +w1, +w2, +uw1706}} r0 _:
      Empty.absurd(Sp.Alt(Flat(Sp.Tree.cell{t, d, xs}, m, w), Cell(t, d, xs, m, new, old, w)), r0)
    case Sp.Tree.leaf{Nt.Wd.ctor{+w0}} r0 _:
      Empty.absurd(Sp.Alt(Flat(Sp.Tree.cell{t, d, xs}, m, w), Cell(t, d, xs, m, new, old, w)), r0)
    case Sp.Tree.leaf{Nt.Wd.odd{+w0}} r0 _:
      Empty.absurd(Sp.Alt(Flat(Sp.Tree.cell{t, d, xs}, m, w), Cell(t, d, xs, m, new, old, w)), r0)
    case Sp.Tree.leaf{Nt.Wd.lab{+w0}} r0 _:
      Empty.absurd(Sp.Alt(Flat(Sp.Tree.cell{t, d, xs}, m, w), Cell(t, d, xs, m, new, old, w)), r0)
    case Sp.Tree.leaf{Nt.Wd.rfl{}} r0 _:
      Empty.absurd(Sp.Alt(Flat(Sp.Tree.cell{t, d, xs}, m, w), Cell(t, d, xs, m, new, old, w)), r0)
    case Sp.Tree.leaf{Nt.Wd.opq{}} r0 _:
      Empty.absurd(Sp.Alt(Flat(Sp.Tree.cell{t, d, xs}, m, w), Cell(t, d, xs, m, new, old, w)), r0)
    case Sp.Tree.leaf{Nt.Wd.nil{}} r0 _:
      Empty.absurd(Sp.Alt(Flat(Sp.Tree.cell{t, d, xs}, m, w), Cell(t, d, xs, m, new, old, w)), r0)
    case Sp.Tree.leaf{Nt.Wd.nat{+w0}} r0 _:
      Empty.absurd(Sp.Alt(Flat(Sp.Tree.cell{t, d, xs}, m, w), Cell(t, d, xs, m, new, old, w)), r0)
    case Sp.Tree.leaf{Nt.Wd.word{+w0, +w1}} r0 _:
      Empty.absurd(Sp.Alt(Flat(Sp.Tree.cell{t, d, xs}, m, w), Cell(t, d, xs, m, new, old, w)), r0)
    case Sp.Tree.leaf{Nt.Wd.u32{+w0}} r0 _:
      Empty.absurd(Sp.Alt(Flat(Sp.Tree.cell{t, d, xs}, m, w), Cell(t, d, xs, m, new, old, w)), r0)
    case Sp.Tree.leaf{Nt.Wd.fun{+w0}} r0 _:
      Empty.absurd(Sp.Alt(Flat(Sp.Tree.cell{t, d, xs}, m, w), Cell(t, d, xs, m, new, old, w)), r0)
    case Sp.Tree.leaf{Nt.Wd.exp{+w0}} r0 _:
      Empty.absurd(Sp.Alt(Flat(Sp.Tree.cell{t, d, xs}, m, w), Cell(t, d, xs, m, new, old, w)), r0)
    case Sp.Tree.leaf{Nt.Wd.none{}} r0 _:
      Empty.absurd(Sp.Alt(Flat(Sp.Tree.cell{t, d, xs}, m, w), Cell(t, d, xs, m, new, old, w)), r0)
    case Sp.Tree.leaf{Nt.Wd.hdr{+w0, +w1}} r0 _:
      Empty.absurd(Sp.Alt(Flat(Sp.Tree.cell{t, d, xs}, m, w), Cell(t, d, xs, m, new, old, w)), r0)
    case Sp.Tree.leaf{Nt.Wd.fwd{+w0}} r0 _:
      Empty.absurd(Sp.Alt(Flat(Sp.Tree.cell{t, d, xs}, m, w), Cell(t, d, xs, m, new, old, w)), r0)
    case Sp.Tree.leaf{Nt.Wd.adr{+w0}} r0 _:
      Empty.absurd(Sp.Alt(Flat(Sp.Tree.cell{t, d, xs}, m, w), Cell(t, d, xs, m, new, old, w)), r0)
    case Sp.Tree.leaf{Nt.Wd.num{+w0}} r0 _:
      Empty.absurd(Sp.Alt(Flat(Sp.Tree.cell{t, d, xs}, m, w), Cell(t, d, xs, m, new, old, w)), r0)
    case Sp.Tree.leaf{Nt.Wd.flat{+w0, +w1}} r0 _:
      Empty.absurd(Sp.Alt(Flat(Sp.Tree.cell{t, d, xs}, m, w), Cell(t, d, xs, m, new, old, w)), r0)
    case Sp.Tree.leaf{Nt.Wd.slot{+w0, +w1}} r0 _:
      Empty.absurd(Sp.Alt(Flat(Sp.Tree.cell{t, d, xs}, m, w), Cell(t, d, xs, m, new, old, w)), r0)
    case Sp.Tree.leaf{Nt.Wd.raw{+w0}} r0 _:
      Empty.absurd(Sp.Alt(Flat(Sp.Tree.cell{t, d, xs}, m, w), Cell(t, d, xs, m, new, old, w)), r0)

# LAW: the word of a cell is a flat array or a cell
def open(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +w: Nt.Wd, h: Holds(Sp.Tree.cell{t, d, xs}, m, new, old, w)) -> Sp.Alt(Flat(Sp.Tree.cell{t, d, xs}, m, w), Cell(t, d, xs, m, new, old, w)):
  match h:
    case Inl{p}:
      Inr{Inl{p}}
    case Inr{Tuple{+ds, Tuple{dir, Tuple{+y, Tuple{r, p}}}}}:
      open.of(t, d, xs, m, new, old, w, ds, y, dir, r, p)

def flat.no(-G: Data, +t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +w: Nt.Wd, +solid: {Cell.is_solid(t) == True{} : Bool}, h: Flat(Sp.Tree.cell{t, d, xs}, m, w)) -> G:
  (+ds, (+a, (+s, (+k, (_, (_, (_, r))))))) = h
  solid.no(G, t, k, solid, arr.kind(ds, a, s, k, t, d, xs, r))

# LAW: for a kind that no array has it is a cell
def solid.go(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +w: Nt.Wd, +solid: {Cell.is_solid(t) == True{} : Bool}, h: Sp.Alt(Flat(Sp.Tree.cell{t, d, xs}, m, w), Cell(t, d, xs, m, new, old, w))) -> Cell(t, d, xs, m, new, old, w):
  match h:
    case Inl{f}:
      flat.no(Cell(t, d, xs, m, new, old, w), t, d, xs, m, w, solid, f)
    case Inr{c}:
      c

def solid(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +w: Nt.Wd, +solid: {Cell.is_solid(t) == True{} : Bool}, h: Holds(Sp.Tree.cell{t, d, xs}, m, new, old, w)) -> Cell(t, d, xs, m, new, old, w):
  solid.go(t, d, xs, m, new, old, w, solid, open(t, d, xs, m, new, old, w, h))

def ex.of(-A: Data, -B: @-x: A -> Data, h: Sigma<A, x => B(x)>) -> Hp.Ex(A, B):
  (x, b) = h
  (x, b)

def ex.two(-t: Nt.Cell, -d: Bool, -w: Nt.Wd, h: Sigma<Nat, a => Sigma<Bool, u => {w == Nt.Wd.ptr{t, d, a, u} : Nt.Wd}>>) -> Hp.Ex(Nat, a => Hp.Ex(Bool, u => {w == Nt.Wd.ptr{t, d, a, u} : Nt.Wd})):
  (+a, (+u, e)) = h
  (a, (u, e))

def ptr.of(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +w: Nt.Wd, +p: Sp.Holds(Sp.Tree.cell{t, d, xs}, m, new, old, w)) -> Hp.Ex(Nat, a => Hp.Ex(Bool, u => {w == Nt.Wd.ptr{t, d, a, u} : Nt.Wd})):
  ex.two(t, d, w, Hp.pointer(t, d, xs, m, new, old, w, p))

# LAW: a cell is a pointer
def pointer(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +w: Nt.Wd, h: Cell(t, d, xs, m, new, old, w)) -> Hp.Ex(Nat, a => Hp.Ex(Bool, u => {w == Nt.Wd.ptr{t, d, a, u} : Nt.Wd})):
  match h:
    case Inl{p}:
      ptr.of(t, d, xs, m, new, old, w, p)
    case Inr{Tuple{_, Tuple{_, Tuple{+ys, Tuple{_, p}}}}}:
      ptr.of(t, d, ys, m, new, old, w, p)

# a word of a cell, which holds the tree x; only the bottom frame has words that are no values
def Part(+t: Nt.Cell, +x: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +v: Nt.Wd) -> Data:
  Sp.Alt(Holds(x, m, new, old, v), Sp.And({t == Nt.Cell.frame{} : Nt.Cell}, {x == Sp.Tree.leaf{v} : Sp.Tree}))

def Loaded(+l: Maybe<&2, Nt.Wd>, +t: Nt.Cell, +x: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>) -> Data:
  Hp.Ex(Nt.Wd, v => Sp.And({l == Some{v} : Maybe<&2, Nt.Wd>}, Part(t, x, m, new, old, v)))

def fit.eight(b: Bool, -c: Bool, -w: Nt.Wd, h: {Nt.Op.fit(b && c, w) == Some{w} : Maybe<&2, Nt.Wd>}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      K.none.some(Nt.Wd, {False{} == True{} : Bool}, w, h)

# a flat array is at an address of the memory of arrays
def arr.fits(+m: List<&2, Nt.Wd>, +ds: List<&2, A.Blk>, +a: Nat, +s: Nat, +k: Nat, +z: Sp.Tree, dir: Dir.of(m, ds), h: A.Arr(ds, a, s, k, z)) -> {Nt.Nat.fits8(a) == True{} : Bool}:
  (+max, (+most, +flat)) = dir
  fit.eight(Nt.Nat.fits8(a), Nt.Flat.fits(s, k), Nt.Wd.arr{a, s, k, False{}}, Afh.fit(Nt.Mem.get(m, Nt.Flat.at()), ds, max, a, s, k, z, Ft.upto.le(max, Sp.Pages.most(), most), flat, h))

def Raw(+l: Maybe<&2, Nt.Wd>, +t: Nt.Cell, +x: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>) -> Data:
  Hp.Ex(Nt.Wd, v => Sp.And({l == Some{v} : Maybe<&2, Nt.Wd>}, Sp.Alt(Sp.Holds(x, m, new, old, v), Sp.And({t == Nt.Cell.frame{} : Nt.Cell}, {x == Sp.Tree.leaf{v} : Sp.Tree}))))

def frame.of(+t: Nt.Cell, +ds: List<&2, A.Blk>, x: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, v: Nt.Wd, +dir: Dir.of(m, ds), f: {t == Nt.Cell.frame{} : Nt.Cell}, r: A.Rep(ds, x, Sp.Tree.leaf{v})) -> Part(t, x, m, new, old, v):
  match x v r:
    case Sp.Tree.leaf{+u} +w e:
      Inr{(f, (%Equal.sym(Nt.Wd, u, w, e) : {Sp.Tree.leaf{_} == Sp.Tree.leaf{w} : Sp.Tree}; {==}))}
    case Sp.Tree.cell{+t1, +d, +xs} Nt.Wd.arr{+a, +s, +k, +uw1707} +r0:
      Inl{Inr{(ds, (dir, (Sp.Tree.leaf{Nt.Wd.arr{a, s, k, uw1707}}, (r0, ({==}, arr.fits(m, ds, a, s, k, Sp.Tree.cell{t1, d, xs}, dir, r0))))))}}
    case Sp.Tree.nil{} +w e0:
      Empty.absurd(Part(t, Sp.Tree.nil{}, m, new, old, w), e0)
    case Sp.Tree.con{+x1, +xs} +w e0:
      Empty.absurd(Part(t, Sp.Tree.con{x1, xs}, m, new, old, w), e0)
    case Sp.Tree.cell{+t1, +d, +xs} Nt.Wd.ptr{+w0, +w1, +w2, +uw1708} e0:
      Empty.absurd(Part(t, Sp.Tree.cell{t1, d, xs}, m, new, old, Nt.Wd.ptr{w0, w1, w2, uw1708}), e0)
    case Sp.Tree.cell{+t1, +d, +xs} Nt.Wd.ctor{+w0} e0:
      Empty.absurd(Part(t, Sp.Tree.cell{t1, d, xs}, m, new, old, Nt.Wd.ctor{w0}), e0)
    case Sp.Tree.cell{+t1, +d, +xs} Nt.Wd.odd{+w0} e0:
      Empty.absurd(Part(t, Sp.Tree.cell{t1, d, xs}, m, new, old, Nt.Wd.odd{w0}), e0)
    case Sp.Tree.cell{+t1, +d, +xs} Nt.Wd.lab{+w0} e0:
      Empty.absurd(Part(t, Sp.Tree.cell{t1, d, xs}, m, new, old, Nt.Wd.lab{w0}), e0)
    case Sp.Tree.cell{+t1, +d, +xs} Nt.Wd.rfl{} e0:
      Empty.absurd(Part(t, Sp.Tree.cell{t1, d, xs}, m, new, old, Nt.Wd.rfl{}), e0)
    case Sp.Tree.cell{+t1, +d, +xs} Nt.Wd.opq{} e0:
      Empty.absurd(Part(t, Sp.Tree.cell{t1, d, xs}, m, new, old, Nt.Wd.opq{}), e0)
    case Sp.Tree.cell{+t1, +d, +xs} Nt.Wd.nil{} e0:
      Empty.absurd(Part(t, Sp.Tree.cell{t1, d, xs}, m, new, old, Nt.Wd.nil{}), e0)
    case Sp.Tree.cell{+t1, +d, +xs} Nt.Wd.nat{+w0} e0:
      Empty.absurd(Part(t, Sp.Tree.cell{t1, d, xs}, m, new, old, Nt.Wd.nat{w0}), e0)
    case Sp.Tree.cell{+t1, +d, +xs} Nt.Wd.word{+w0, +w1} e0:
      Empty.absurd(Part(t, Sp.Tree.cell{t1, d, xs}, m, new, old, Nt.Wd.word{w0, w1}), e0)
    case Sp.Tree.cell{+t1, +d, +xs} Nt.Wd.u32{+w0} e0:
      Empty.absurd(Part(t, Sp.Tree.cell{t1, d, xs}, m, new, old, Nt.Wd.u32{w0}), e0)
    case Sp.Tree.cell{+t1, +d, +xs} Nt.Wd.fun{+w0} e0:
      Empty.absurd(Part(t, Sp.Tree.cell{t1, d, xs}, m, new, old, Nt.Wd.fun{w0}), e0)
    case Sp.Tree.cell{+t1, +d, +xs} Nt.Wd.exp{+w0} e0:
      Empty.absurd(Part(t, Sp.Tree.cell{t1, d, xs}, m, new, old, Nt.Wd.exp{w0}), e0)
    case Sp.Tree.cell{+t1, +d, +xs} Nt.Wd.none{} e0:
      Empty.absurd(Part(t, Sp.Tree.cell{t1, d, xs}, m, new, old, Nt.Wd.none{}), e0)
    case Sp.Tree.cell{+t1, +d, +xs} Nt.Wd.hdr{+w0, +w1} e0:
      Empty.absurd(Part(t, Sp.Tree.cell{t1, d, xs}, m, new, old, Nt.Wd.hdr{w0, w1}), e0)
    case Sp.Tree.cell{+t1, +d, +xs} Nt.Wd.fwd{+w0} e0:
      Empty.absurd(Part(t, Sp.Tree.cell{t1, d, xs}, m, new, old, Nt.Wd.fwd{w0}), e0)
    case Sp.Tree.cell{+t1, +d, +xs} Nt.Wd.adr{+w0} e0:
      Empty.absurd(Part(t, Sp.Tree.cell{t1, d, xs}, m, new, old, Nt.Wd.adr{w0}), e0)
    case Sp.Tree.cell{+t1, +d, +xs} Nt.Wd.num{+w0} e0:
      Empty.absurd(Part(t, Sp.Tree.cell{t1, d, xs}, m, new, old, Nt.Wd.num{w0}), e0)
    case Sp.Tree.cell{+t1, +d, +xs} Nt.Wd.flat{+w0, +w1} e0:
      Empty.absurd(Part(t, Sp.Tree.cell{t1, d, xs}, m, new, old, Nt.Wd.flat{w0, w1}), e0)
    case Sp.Tree.cell{+t1, +d, +xs} Nt.Wd.slot{+w0, +w1} e0:
      Empty.absurd(Part(t, Sp.Tree.cell{t1, d, xs}, m, new, old, Nt.Wd.slot{w0, w1}), e0)
    case Sp.Tree.cell{+t1, +d, +xs} Nt.Wd.raw{+w0} e0:
      Empty.absurd(Part(t, Sp.Tree.cell{t1, d, xs}, m, new, old, Nt.Wd.raw{w0}), e0)

def word.of(+t: Nt.Cell, +ds: List<&2, A.Blk>, +x: Sp.Tree, +y: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +v: Nt.Wd, dir: Dir.of(m, ds), r: A.Rep(ds, x, y), h: Sp.Alt(Sp.Holds(y, m, new, old, v), Sp.And({t == Nt.Cell.frame{} : Nt.Cell}, {y == Sp.Tree.leaf{v} : Sp.Tree}))) -> Part(t, x, m, new, old, v):
  match h:
    case Inl{p}:
      Inl{Inr{(ds, (dir, (y, (r, p))))}}
    case Inr{Tuple{f, e}}:
      frame.of(t, ds, x, m, new, old, v, dir, f, (%e : A.Rep(ds, x, _); r))

def loaded.of(+l: Maybe<&2, Nt.Wd>, +t: Nt.Cell, +ds: List<&2, A.Blk>, +x: Sp.Tree, +y: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, dir: Dir.of(m, ds), r: A.Rep(ds, x, y), h: Raw(l, t, y, m, new, old)) -> Loaded(l, t, x, m, new, old):
  (+v, (e, p)) = h
  (v, (e, word.of(t, ds, x, y, m, new, old, v, dir, r, p)))

def word.raw(+t: Nt.Cell, +x: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +v: Nt.Wd, h: Sp.Alt(Sp.Holds(x, m, new, old, v), Sp.And({t == Nt.Cell.frame{} : Nt.Cell}, {x == Sp.Tree.leaf{v} : Sp.Tree}))) -> Part(t, x, m, new, old, v):
  match h:
    case Inl{p}:
      Inl{Inl{p}}
    case Inr{e}:
      Inr{e}

def loaded.raw(+l: Maybe<&2, Nt.Wd>, +t: Nt.Cell, +x: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, h: Raw(l, t, x, m, new, old)) -> Loaded(l, t, x, m, new, old):
  (+v, (e, p)) = h
  (v, (e, word.raw(t, x, m, new, old, v, p)))

def load.item(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Hp.Live(y, q, max, r, g, new, old),
  +t: Nt.Cell, +d: Bool, +ys: Sp.Tree, +w: Nt.Wd, +p: Sp.Holds(Sp.Tree.cell{t, d, ys}, m, new, old, w), +i: Nat, +x: Sp.Tree, +ds: List<&2, A.Blk>, dir: Dir.of(m, ds), it: Item(ds, ys, i, x)) -> Loaded(Nt.Mem.load(m, Hp.Eng.pages(g), w, i), t, x, m, new, old):
  (+z, (+at, rep)) = it
  loaded.of(Nt.Mem.load(m, Hp.Eng.pages(g), w, i), t, ds, x, z, m, new, old, dir, rep,
    ex.of(Nt.Wd, v => Sp.And({Nt.Mem.load(m, Hp.Eng.pages(g), w, i) == Some{v} : Maybe<&2, Nt.Wd>}, Sp.Alt(Sp.Holds(z, m, new, old, v), Sp.And({t == Nt.Cell.frame{} : Nt.Cell}, {z == Sp.Tree.leaf{v} : Sp.Tree}))),
      Hp.load(y, fine, q, max, m, r, g, new, old, live, t, d, ys, w, p, i, z, at)))

def load.raw(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Hp.Live(y, q, max, r, g, new, old),
  +t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +w: Nt.Wd, +p: Sp.Holds(Sp.Tree.cell{t, d, xs}, m, new, old, w), +i: Nat, +x: Sp.Tree, +at: {Hp.Tree.at(xs, i) == Some{x} : Maybe<&2, Sp.Tree>}) -> Loaded(Nt.Mem.load(m, Hp.Eng.pages(g), w, i), t, x, m, new, old):
  loaded.raw(Nt.Mem.load(m, Hp.Eng.pages(g), w, i), t, x, m, new, old,
    ex.of(Nt.Wd, v => Sp.And({Nt.Mem.load(m, Hp.Eng.pages(g), w, i) == Some{v} : Maybe<&2, Nt.Wd>}, Sp.Alt(Sp.Holds(x, m, new, old, v), Sp.And({t == Nt.Cell.frame{} : Nt.Cell}, {x == Sp.Tree.leaf{v} : Sp.Tree}))),
      Hp.load(y, fine, q, max, m, r, g, new, old, live, t, d, xs, w, p, i, x, at)))

# LAW: gc_heap.bend, load
def load(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Hp.Live(y, q, max, r, g, new, old),
  +t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +w: Nt.Wd, h: Cell(t, d, xs, m, new, old, w), +i: Nat, +x: Sp.Tree, +at: {Hp.Tree.at(xs, i) == Some{x} : Maybe<&2, Sp.Tree>}) -> Loaded(Nt.Mem.load(m, Hp.Eng.pages(g), w, i), t, x, m, new, old):
  match h:
    case Inl{p}:
      load.raw(y, fine, q, max, m, r, g, new, old, live, t, d, xs, w, p, i, x, at)
    case Inr{Tuple{+ds, Tuple{dir, Tuple{+ys, Tuple{rep, p}}}}}:
      load.item(y, fine, q, max, m, r, g, new, old, live, t, d, ys, w, p, i, x, ds, dir, rep.item(ds, xs, ys, i, x, at, rep))

# Lists in memory
# ---------------

# LAWS: gc_heap.bend, words.hold, holds.words and holds.count
def words.hold(xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, a: Nat, h: Holds.list(xs, m, new, old, a)) -> Holds.all(xs, m, new, old, Hp.Mem.words(Sp.Tree.count(xs), m, a)):
  match xs a h:
    case Sp.Tree.nil{} _ _:
      Unit{}
    case Sp.Tree.con{+x, +rest} +a0 Tuple{p, q}:
      (p, words.hold(rest, m, new, old, 1n+a0, q))
    case Sp.Tree.leaf{+v} +a0 e:
      Empty.absurd(Holds.all(Sp.Tree.leaf{v}, m, new, old, Nil{}), e)
    case Sp.Tree.cell{+t, +d, +xs} +a0 e:
      Empty.absurd(Holds.all(Sp.Tree.cell{t, d, xs}, m, new, old, Nil{}), e)

def holds.words(xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, a: Nat, h: Holds.all(xs, m, new, old, Hp.Mem.words(Sp.Tree.count(xs), m, a))) -> Holds.list(xs, m, new, old, a):
  match xs a h:
    case Sp.Tree.nil{} _ _:
      Unit{}
    case Sp.Tree.con{+x, +rest} +a0 Tuple{p, q}:
      (p, holds.words(rest, m, new, old, 1n+a0, q))
    case Sp.Tree.leaf{+v} +a0 e:
      Empty.absurd(Holds.list(Sp.Tree.leaf{v}, m, new, old, a0), e)
    case Sp.Tree.cell{+t, +d, +xs} +a0 e:
      Empty.absurd(Holds.list(Sp.Tree.cell{t, d, xs}, m, new, old, a0), e)

def holds.count(xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, ws: List<&2, Nt.Wd>, h: Holds.all(xs, m, new, old, ws)) -> {List.length(&2, Nt.Wd, ws) == Sp.Tree.count(xs) : Nat}:
  match xs ws h:
    case Sp.Tree.nil{} Nil{} _:
      {==}
    case Sp.Tree.con{+x, +rest} Con{+w, +more} Tuple{_, b}:
      Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Nt.Wd, more), Sp.Tree.count(rest), holds.count(rest, m, new, old, more, b))
    case Sp.Tree.nil{} Con{+w, +more} e:
      Empty.absurd({1n+List.length(&2, Nt.Wd, more) == 0n : Nat}, e)
    case Sp.Tree.con{+x, +rest} Nil{} e:
      Empty.absurd({0n == 1n+Sp.Tree.count(rest) : Nat}, e)
    case Sp.Tree.leaf{+x} +ws0 e:
      Empty.absurd({List.length(&2, Nt.Wd, ws0) == 0n : Nat}, e)
    case Sp.Tree.cell{+t, +d, +xs1} +ws0 e:
      Empty.absurd({List.length(&2, Nt.Wd, ws0) == 0n : Nat}, e)

# the words from a on hold trees that stand for those of xs
def Listed(+xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +a: Nat) -> Data:
  Stand.of(Sp.Holds.list(xs, m, new, old, a), y => Sp.Holds.list(y, m, new, old, a), m, xs)

def listed.raw(+xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +a: Nat, +h: Sp.Holds.all(xs, m, new, old, Hp.Mem.words(Sp.Tree.count(xs), m, a))) -> Sp.Holds.list(xs, m, new, old, a):
  Hp.holds.words(xs, m, new, old, a, h)

def less.count(+x: Sp.Tree, +y: Sp.Tree, h: Less(x, y)) -> {Sp.Tree.count(y) == Sp.Tree.count(x) : Nat}:
  (e, _) = h
  e

def listed.of(+xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +a: Nat, h: Holds.each(xs, m, new, old, Hp.Mem.words(Sp.Tree.count(xs), m, a))) -> Listed(xs, m, new, old, a):
  match h:
    case Inl{p}:
      Inl{listed.raw(xs, m, new, old, a, p)}
    case Inr{Tuple{+ds, Tuple{d, Tuple{+y, Tuple{+r, p}}}}}:
      Inr{(ds, (d, (y, (r, listed.raw(y, m, new, old, a, (%Equal.sym(Nat, Sp.Tree.count(y), Sp.Tree.count(xs), less.count(xs, y, rep.less(ds, xs, y, r))) : Sp.Holds.all(y, m, new, old, Hp.Mem.words(_, m, a)); p))))))}

def list.in(+xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +a: Nat, h: Holds.list(xs, m, new, old, a)) -> Listed(xs, m, new, old, a):
  listed.of(xs, m, new, old, a, all.each(xs, m, new, old, Hp.Mem.words(Sp.Tree.count(xs), m, a), words.hold(xs, m, new, old, a, h)))

def list.raw(+xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +a: Nat, +h: Sp.Holds.list(xs, m, new, old, a)) -> Sp.Holds.all(xs, m, new, old, Hp.Mem.words(Sp.Tree.count(xs), m, a)):
  Hp.words.hold(xs, m, new, old, a, h)

def list.out(+xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +a: Nat, h: Listed(xs, m, new, old, a)) -> Holds.list(xs, m, new, old, a):
  match h:
    case Inl{p}:
      holds.words(xs, m, new, old, a, all.of(xs, m, new, old, Hp.Mem.words(Sp.Tree.count(xs), m, a), list.raw(xs, m, new, old, a, p)))
    case Inr{Tuple{+ds, Tuple{d, Tuple{+y, Tuple{+r, p}}}}}:
      holds.words(xs, m, new, old, a, rep.all(xs, y, ds, m, new, old, Hp.Mem.words(Sp.Tree.count(xs), m, a), d, r,
        (%less.count(xs, y, rep.less(ds, xs, y, r)) : Sp.Holds.all(y, m, new, old, Hp.Mem.words(_, m, a)); list.raw(y, m, new, old, a, p))))

# LAW: gc_heap.bend, load.at
def load.at(xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +a: Nat, h: Holds.list(xs, m, new, old, a), i: Nat, +x: Sp.Tree, at: {Hp.Tree.at(xs, i) == Some{x} : Maybe<&2, Sp.Tree>}) -> Holds(x, m, new, old, Nt.Mem.get(m, Nat.add(i, a))):
  match xs h i at:
    case Sp.Tree.con{+x1, +rest} Tuple{p, _} 0n e:
      %K.some.inj(Sp.Tree, x1, x, e) : Holds(_, m, new, old, Nt.Mem.get(m, a))
      p
    case Sp.Tree.con{+x1, +rest} Tuple{_, q} 1n+(+p) e:
      %K.add.succ(p, a) : Holds(x, m, new, old, Nt.Mem.get(m, _))
      load.at(rest, m, new, old, 1n+a, q, p, x, e)
    case Sp.Tree.nil{} _ +i0 e:
      item.not(Holds(x, m, new, old, Nt.Mem.get(m, Nat.add(i0, a))), x, e)
    case Sp.Tree.leaf{_} _ +i0 e:
      item.not(Holds(x, m, new, old, Nt.Mem.get(m, Nat.add(i0, a))), x, e)
    case Sp.Tree.cell{_, _, _} _ +i0 e:
      item.not(Holds(x, m, new, old, Nt.Mem.get(m, Nat.add(i0, a))), x, e)

# Writes
# ------

# a write past the bottom frame leaves the flat arrays alone
def grows.put(+vs: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +a: Nat, +low: Sp.Le(4n, a)) -> Grows(m, Nt.Mem.put(vs, m, a)):
  Inl{Mm.get.low(vs, m, a, Nt.Flat.at(), K.le.trans(2n, 4n, a, {==}, low))}

# LAWS: gc_heap.bend, put and keep.list
def put(+m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +vs: List<&2, Nt.Wd>, +a: Nat, +low: Sp.Le(4n, a), +n: Hp.Spots.apart(new, a, List.length(&2, Nt.Wd, vs)), +o: Hp.Spots.apart(old, a, List.length(&2, Nt.Wd, vs))) -> Keeps(m, new, old, Nt.Mem.put(vs, m, a), new, old):
  (Hp.put(m, new, old, vs, a, low, n, o), grows.put(vs, m, a, low))

def keep.list(+xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +n: List<&2, Nt.Wd>, +new2: List<&2, Sp.Spot>, +old2: List<&2, Sp.Spot>, keeps: Keeps(m, new, old, n, new2, old2), +a: Nat,
  same: {Hp.Mem.words(Sp.Tree.count(xs), n, a) == Hp.Mem.words(Sp.Tree.count(xs), m, a) : List<&2, Nt.Wd>}, h: Holds.list(xs, m, new, old, a)) -> Holds.list(xs, n, new2, old2, a):
  +k = Sp.Tree.count(xs)
  holds.words(xs, n, new2, old2, a, (%Equal.sym(List<&2, Nt.Wd>, Hp.Mem.words(k, n, a), Hp.Mem.words(k, m, a), same) : Holds.all(xs, n, new2, old2, _);
    keep.all(xs, m, new, old, n, new2, old2, keeps, Hp.Mem.words(k, m, a), words.hold(xs, m, new, old, a, h))))

# New cells
# ---------

# gc_heap.bend, Cell.made
def Cell.made(+y: Rt.Layout, +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +xs: Sp.Tree) -> Data:
  +a = Sp.Regs.hp(r)
  +n = List.length(&2, Nt.Wd, ws)
  +small = Hp.Regs.is_small(y, r)
  +new2 = Hp.New.add(small, Sp.Spot{a, n}, new)
  +old2 = Hp.Old.add(small, Sp.Spot{a, n}, old)
  +m2 = Nt.Mem.put(ws, m, a)
  +r2 = Hp.Regs.at(r, Nat.add(n, a))
  +d = Nt.Cell.is_data(t, ws)
  Sp.And({Nt.State.cell(Hp.State.of(m, r, g), t, ws) == Nt.Made{Nt.Wd.ptr{t, d, a, True{}}, Hp.State.of(m2, r2, g)} : Nt.Made},
    Sp.And(Hp.Live(y, q, max, r2, g, new2, old2), Sp.And(Keeps(m, new, old, m2, new2, old2),
      Holds(Sp.Tree.cell{t, d, xs}, m2, new2, old2, Nt.Wd.ptr{t, d, a, True{}}))))

def rep.cell(+ds: List<&2, A.Blk>, +t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +ys: Sp.Tree, r: A.Rep(ds, xs, ys)) -> A.Rep(ds, Sp.Tree.cell{t, d, xs}, Sp.Tree.cell{t, d, ys}):
  ({==}, ({==}, r))

# a cell that stands for a tree
def cell.in(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +w: Nt.Wd, h: Cell(t, d, xs, m, new, old, w)) -> Holds(Sp.Tree.cell{t, d, xs}, m, new, old, w):
  match h:
    case Inl{p}:
      Inl{p}
    case Inr{Tuple{+ds, Tuple{dir, Tuple{+ys, Tuple{r, p}}}}}:
      Inr{(ds, (dir, (Sp.Tree.cell{t, d, ys}, (rep.cell(ds, t, d, xs, ys, r), p))))}

def low.hp(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Hp.Live(y, q, max, r, g, new, old)) -> Sp.Le(4n, Sp.Regs.hp(r)):
  Gce.low.of(y, fine, r, new, old, Gwr.live.fit(y, q, max, r, g, new, old, live))

def cell.back(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +xs: Sp.Tree, +ys: Sp.Tree,
  h: Hp.Cell.made(y, q, max, m, r, g, new, old, t, ws, ys), f: Sp.Holds(Sp.Tree.cell{t, Nt.Cell.is_data(t, ws), ys}, Nt.Mem.put(ws, m, Sp.Regs.hp(r)), Hp.New.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), List.length(&2, Nt.Wd, ws)}, new), Hp.Old.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), List.length(&2, Nt.Wd, ws)}, old), Nt.Wd.ptr{t, Nt.Cell.is_data(t, ws), Sp.Regs.hp(r), True{}}) ->
    Holds(Sp.Tree.cell{t, Nt.Cell.is_data(t, ws), xs}, Nt.Mem.put(ws, m, Sp.Regs.hp(r)), Hp.New.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), List.length(&2, Nt.Wd, ws)}, new), Hp.Old.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), List.length(&2, Nt.Wd, ws)}, old), Nt.Wd.ptr{t, Nt.Cell.is_data(t, ws), Sp.Regs.hp(r), True{}})) ->
  Cell.made(y, q, max, m, r, g, new, old, t, ws, xs):
  (e, (l, (k, p))) = h
  (e, (l, ((k, grows.put(ws, m, Sp.Regs.hp(r), low.hp(y, fine, q, max, r, g, new, old, live))), f(p))))

def dir.put(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +ws: List<&2, Nt.Wd>, +ds: List<&2, A.Blk>, dir: Dir.of(m, ds)) -> Dir.of(Nt.Mem.put(ws, m, Sp.Regs.hp(r)), ds):
  dir.of.move(m, Nt.Mem.put(ws, m, Sp.Regs.hp(r)), ds, Mm.get.low(ws, m, Sp.Regs.hp(r), Nt.Flat.at(), K.le.trans(2n, 4n, Sp.Regs.hp(r), {==}, low.hp(y, fine, q, max, r, g, new, old, live))), dir)

def cell.raw(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +xs: Sp.Tree,
  +h: Sp.Holds.all(xs, m, new, old, ws), +shape: Hp.Cell.shape(t, ws), +room: Sp.Le(Nat.add(List.length(&2, Nt.Wd, ws), Sp.Regs.hp(r)), Hp.Regs.most(y, r))) -> Hp.Cell.made(y, q, max, m, r, g, new, old, t, ws, xs):
  Hp.cell(y, fine, q, max, m, r, g, new, old, live, t, ws, xs, h, shape, room)

def cell.each(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +xs: Sp.Tree,
  +shape: Hp.Cell.shape(t, ws), +room: Sp.Le(Nat.add(List.length(&2, Nt.Wd, ws), Sp.Regs.hp(r)), Hp.Regs.most(y, r)), h: Holds.each(xs, m, new, old, ws)) -> Cell.made(y, q, max, m, r, g, new, old, t, ws, xs):
  match h:
    case Inl{p}:
      cell.back(y, fine, q, max, m, r, g, new, old, live, t, ws, xs, xs, cell.raw(y, fine, q, max, m, r, g, new, old, live, t, ws, xs, p, shape, room), u => Inl{u})
    case Inr{Tuple{+ds, Tuple{+dir, Tuple{+ys, Tuple{rep, p}}}}}:
      cell.back(y, fine, q, max, m, r, g, new, old, live, t, ws, xs, ys, cell.raw(y, fine, q, max, m, r, g, new, old, live, t, ws, ys, p, shape, room),
        u => Inr{(ds, (dir.put(y, fine, q, max, m, r, g, new, old, live, ws, ds, dir), (Sp.Tree.cell{t, Nt.Cell.is_data(t, ws), ys}, (rep.cell(ds, t, Nt.Cell.is_data(t, ws), xs, ys, rep), u))))})

# LAW: gc_heap.bend, cell
def cell(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +xs: Sp.Tree,
  h: Holds.all(xs, m, new, old, ws), +shape: Hp.Cell.shape(t, ws), +room: Sp.Le(Nat.add(List.length(&2, Nt.Wd, ws), Sp.Regs.hp(r)), Hp.Regs.most(y, r))) -> Cell.made(y, q, max, m, r, g, new, old, t, ws, xs):
  cell.each(y, fine, q, max, m, r, g, new, old, live, t, ws, xs, shape, room, all.each(xs, m, new, old, ws, h))

def up.raw(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +t: Nt.Cell, +d: Bool, +ub: Bool, +ys: Sp.Tree, +k: Nat, +c: {Sp.Tree.count(ys) == k : Nat},
  +size: {Nt.Op.size.of(t, Nt.Mem.get(m, Sp.Regs.hp(r))) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}, +some: Sp.Le(1n, k), +h: Sp.Holds.list(ys, m, new, old, Sp.Regs.hp(r))) ->
  Sp.Holds(Sp.Tree.cell{t, d, ys}, m, Hp.New.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), k}, new), Hp.Old.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), k}, old), Nt.Wd.ptr{t, d, Sp.Regs.hp(r), ub}):
  %c : Sp.Holds(Sp.Tree.cell{t, d, ys}, m, Hp.New.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), _}, new), Hp.Old.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), _}, old), Nt.Wd.ptr{t, d, Sp.Regs.hp(r), ub})
  Hp.up.holds(y, fine, q, max, m, r, g, new, old, live, t, d, ys, h, (%Equal.sym(Nat, Sp.Tree.count(ys), k, c) : {Nt.Op.size.of(t, Nt.Mem.get(m, Sp.Regs.hp(r))) == Some{Nt.Wd.num{_}} : Maybe<&2, Nt.Wd>}; size), (%Equal.sym(Nat, Sp.Tree.count(ys), k, c) : Sp.Le(1n, _); some), ub)

def up.listed(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +t: Nt.Cell, +d: Bool, +ub: Bool, +xs: Sp.Tree,
  +size: {Nt.Op.size.of(t, Nt.Mem.get(m, Sp.Regs.hp(r))) == Some{Nt.Wd.num{Sp.Tree.count(xs)}} : Maybe<&2, Nt.Wd>}, +some: Sp.Le(1n, Sp.Tree.count(xs)), h: Listed(xs, m, new, old, Sp.Regs.hp(r))) ->
  Holds(Sp.Tree.cell{t, d, xs}, m, Hp.New.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), Sp.Tree.count(xs)}, new), Hp.Old.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), Sp.Tree.count(xs)}, old), Nt.Wd.ptr{t, d, Sp.Regs.hp(r), ub}):
  match h:
    case Inl{p}:
      Inl{up.raw(y, fine, q, max, m, r, g, new, old, live, t, d, ub, xs, Sp.Tree.count(xs), {==}, size, some, p)}
    case Inr{Tuple{+ds, Tuple{dir, Tuple{+ys, Tuple{+rep, p}}}}}:
      Inr{(ds, (dir, (Sp.Tree.cell{t, d, ys}, (rep.cell(ds, t, d, xs, ys, rep), up.raw(y, fine, q, max, m, r, g, new, old, live, t, d, ub, ys, Sp.Tree.count(xs), less.count(xs, ys, rep.less(ds, xs, ys, rep)), size, some, p)))))}

# LAW: gc_heap.bend, up.holds
def up.holds(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +t: Nt.Cell, +d: Bool, +ub: Bool, +xs: Sp.Tree,
  h: Holds.list(xs, m, new, old, Sp.Regs.hp(r)), +size: {Nt.Op.size.of(t, Nt.Mem.get(m, Sp.Regs.hp(r))) == Some{Nt.Wd.num{Sp.Tree.count(xs)}} : Maybe<&2, Nt.Wd>}, +some: Sp.Le(1n, Sp.Tree.count(xs))) ->
  Holds(Sp.Tree.cell{t, d, xs}, m, Hp.New.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), Sp.Tree.count(xs)}, new), Hp.Old.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), Sp.Tree.count(xs)}, old), Nt.Wd.ptr{t, d, Sp.Regs.hp(r), ub}):
  up.listed(y, fine, q, max, m, r, g, new, old, live, t, d, ub, xs, size, some, list.in(xs, m, new, old, Sp.Regs.hp(r), h))

# Calls of the runtime
# --------------------

def asks.less(q: Sp.Lim, +xs: Sp.Tree, +ys: Sp.Tree, +a: Nat, less: Less(xs, ys), h: Sp.Lim.asks(q, xs, a)) -> Sp.Lim.asks(q, ys, a):
  match q less h:
    case Sp.Lim.none{} _ _:
      Unit{}
    case Sp.Lim.most{+l, +k} Tuple{_, le} Tuple{l1, l2}:
      (K.le.trans(Sp.Tree.words(ys), Sp.Tree.words(xs), l, le, l1), l2)

# m has flat arrays, in at most max pages
def Flats(+m: List<&2, Nt.Wd>, +max: Nat) -> Data:
  Hp.Ex(List<&2, A.Blk>, ds => A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, max))

# gc_kept.bend, Turned.is, without the arrays from before
def Turned.is(+y: Rt.Layout, q: Sp.Lim, +max: Nat, +xs: Sp.Tree, +n: Nat, +a: Nat, e: Hp.Turned) -> Data:
  match e:
    case Hp.Turned.goes{+ws, +m, +r, +g, +new, +old}:
      Sp.And(Hp.Live(y, q, max, r, g, new, old), Sp.And(Holds.all(xs, m, new, old, ws),
        Sp.And({List.length(&2, Nt.Wd, ws) == n : Nat}, Sp.And(Flats(m, max), Sp.Regs.room(r, a)))))
    case Hp.Turned.full{_}:
      {Hp.Lim.is_none(q) == True{} : Bool}

def flat.dir(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, h: A.Flat.is(f, ds, max)) -> A.Dir.in(ds, Nt.Flat.ws(f)):
  (in, _) = h
  in

# after a collection the words stand for the same trees, which have no arrays in them
def kept.rep(+max: Nat, +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +f: Nt.Wd, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +xs: Sp.Tree, +ys: Sp.Tree, +zs: Sp.Tree, +pure: Ak.Pure(xs), +flat: A.Flat.is(f, ds, max), r: A.Rep(ds, xs, ys), h: Ke.Sims(ys, zs, ds, es)) -> A.Rep(es, xs, zs):
  Ak.rep.sims(ds, es, f, Ag.flat.reads(ds, f, max, As.flat.cap(f, ds, max, most, flat), flat), flat.dir(f, ds, max, flat), xs, ys, zs, pure, r, h)

def turned.rep(+y: Rt.Layout, q: Sp.Lim, +max: Nat, +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +f0: Nt.Wd, +xs: Sp.Tree, +ys: Sp.Tree, +n: Nat, +a: Nat, +ds: List<&2, A.Blk>, +pure: Ak.Pure(xs), +flat0: A.Flat.is(f0, ds, max), r: A.Rep(ds, xs, ys), e: Hp.Turned, h: Ke.Turned.is(y, q, max, ds, ys, n, a, e)) ->
  Turned.is(y, q, max, xs, n, a, e):
  match e h:
    case Hp.Turned.goes{+ws, +m, +r1, +g, +new, +old} Tuple{+zs, Tuple{live, Tuple{p, Tuple{len, Tuple{Tuple{+es, Tuple{+flat, sims}}, room}}}}}:
      (live, (rep.all(xs, zs, es, m, new, old, ws, dir.in(m, es, max, most, flat), kept.rep(max, most, f0, ds, es, xs, ys, zs, pure, flat0, r, sims), p), (len, ((es, flat), room))))
    case Hp.Turned.full{_} h0:
      h0

# gc_kept.bend, Input.is, without the arrays from before
def Input.is(+y: Rt.Layout, +q: Sp.Lim, +max: Nat, +x: Sp.Tree, +bs: List<&2, Word(8n)>, +a: Nat, e: Hp.Turned) -> Data:
  match e:
    case Hp.Turned.goes{ws, +m, +r, +g, +new, +old}:
      +b = List.length(&2, Word(8n), bs)
      Sp.And(Hp.Live(y, q, max, r, g, new, old), Sp.And(Holds(x, m, new, old, Sp.Regs.next(r)), Sp.And({ws == [Nt.Wd.adr{a}] : List<&2, Nt.Wd>},
        Sp.And({Hp.Mem.words(Nt.Byte.words(b), m, a) == Nt.Bytes.words(bs) : List<&2, Nt.Wd>}, Sp.And(Sp.Regs.room(r, Nat.add(b, b)), Sp.And(Sp.Le(Nat.add(Nt.Byte.words(b), a), Sp.Regs.hp(r)), Sp.And(Flats(m, max), Sp.Le(4n, a))))))))
    case Hp.Turned.full{_}:
      {Hp.Lim.is_none(q) == True{} : Bool}

def input.rep(+y: Rt.Layout, +q: Sp.Lim, +max: Nat, +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +f0: Nt.Wd, +x: Sp.Tree, +x2: Sp.Tree, +bs: List<&2, Word(8n)>, +a: Nat, +ds: List<&2, A.Blk>, +pure: Ak.Pure(x), +flat0: A.Flat.is(f0, ds, max), r: A.Rep(ds, x, x2), e: Hp.Turned, h: Ke.Input.is(y, q, max, ds, x2, bs, a, e)) ->
  Input.is(y, q, max, x, bs, a, e):
  match e h:
    case Hp.Turned.goes{+ws, +m, +r1, +g, +new, +old} Tuple{+z, Tuple{live, Tuple{p, Tuple{one, Tuple{b, Tuple{room, Tuple{l, Tuple{Tuple{+es, Tuple{+flat, sims}}, low}}}}}}}}:
      (live, (Inr{(es, (dir.in(m, es, max, most, flat), (z, (kept.rep(max, most, f0, ds, es, x, x2, z, pure, flat0, r, sims), p))))}, (one, (b, (room, (l, ((es, flat), low)))))))
    case Hp.Turned.full{_} h0:
      h0

def Enters(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +f: Nt.Fn, +n: Nat, +a: Nat, +c: Nt.Ins, +ws: List<&2, Nt.Wd>, +xs: Sp.Tree) -> Type:
  Sigma<&1, &1, Hp.Turned, e => Sigma<&1, &1, Nat, k => Sigma<&1, &1, Turned.is(y, q, max, xs, n, 1n+a, e), u => Sigma<&1, &1, Sp.Le(k, 2n), l =>
    Sigma<&1, &1, (@+p: Nat -> Sp.Runs(p, max, Sp.Fn.run(Nat.add(k, p), f, ws, Hp.State.of(m, r, g), fs), Hp.Turned.code(e, p, c, fs))), v =>
      (@+p: Nat -> Sp.Lt(p, k) -> {Sp.Fn.run(p, f, ws, Hp.State.of(m, r, g), fs) == Nt.Res.more{} : Nt.Res})>>>>>

def enters.map(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +f: Nt.Fn, +n: Nat, +a: Nat, +c: Nt.Ins, +ws: List<&2, Nt.Wd>, +xs: Sp.Tree, +ys: Sp.Tree, +ds: List<&2, A.Blk>,
  up: @+e: Hp.Turned -> Ke.Turned.is(y, q, max, ds, ys, n, 1n+a, e) -> Turned.is(y, q, max, xs, n, 1n+a, e), h: Gen.Enters(y, fs, q, max, m, r, g, f, n, a, c, ws, ys, ds)) -> Enters(y, fs, q, max, m, r, g, f, n, a, c, ws, xs):
  (+e, (+k, (t, (l, (u, v))))) = h
  (e, (k, (up(e, t), (l, (u, v)))))

# the arrays that the trees speak of are those of the memory
def arrays.same(+m: List<&2, Nt.Wd>, +max: Nat, +most: Sp.Le(max, U32.to_nat(Sp.Pages.most())), +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +flat: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, max), d: Dir.of(m, es)) -> A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), es, max):
  %dir.of.same(m, ds, es, dir.in(m, ds, max, most, flat), d) : A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), _, max)
  flat

def live.most(+y: Rt.Layout, +q: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, live: Hp.Live(y, q, max, r, g, new, old)) -> Sp.Le(max, U32.to_nat(Sp.Pages.most())):
  ((_, (_, (_, (_, h)))), (_, e)) = live
  %e : Sp.Le(_, U32.to_nat(Sp.Pages.most()))
  Ft.upto.le(Hp.Eng.max(g), Sp.Pages.most(), h)

def enter.rep(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +fs: List<&2, Nt.Fun>, +linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs), +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +ds: List<&2, A.Blk>, +flat: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, max), +f: Nt.Fn, +n: Nat, +few: Sp.Le(n, Sp.Roots.most()), +a: Nat, +small: Sp.Le(1n+a, U32.to_nat(Sp.Ask.most())), +c: Nt.Ins, +found: {Nt.Fun.find(fs, f) == Some{Sl.Fun.of(1n+a, f, n, c)} : Maybe<&2, Nt.Fun>}, +ws: List<&2, Nt.Wd>, +all: {List.length(&2, Nt.Wd, ws) == n : Nat}, +xs: Sp.Tree, +pure: Ak.Pure(xs), +ys: Sp.Tree, +rep: A.Rep(ds, xs, ys), +p: Sp.Holds.all(ys, m, new, old, ws), +asks: Sp.Lim.asks(q, xs, 1n+a)) -> Enters(y, fs, q, max, m, r, g, f, n, a, c, ws, xs):
  +most = live.most(y, q, max, r, g, new, old, live)
  enters.map(y, fs, q, max, m, r, g, f, n, a, c, ws, xs, ys, ds, +e => t => turned.rep(y, q, max, most, Nt.Mem.get(m, Nt.Flat.at()), xs, ys, n, 1n+a, ds, pure, flat, rep, e, t),
    Ke.enter(y, fine, fs, linked, q, max, m, r, g, new, old, live, ds, flat, f, n, few, a, small, c, found, ws, all, ys, p, Ak.rep.valid(ds, xs, ys, pure, rep), asks.less(q, xs, ys, 1n+a, rep.less(ds, xs, ys, rep), asks)))

def enter.each(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +fs: List<&2, Nt.Fun>, +linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs), +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +ds0: List<&2, A.Blk>, +flat: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds0, max), +f: Nt.Fn, +n: Nat, +few: Sp.Le(n, Sp.Roots.most()), +a: Nat, +small: Sp.Le(1n+a, U32.to_nat(Sp.Ask.most())), +c: Nt.Ins, +found: {Nt.Fun.find(fs, f) == Some{Sl.Fun.of(1n+a, f, n, c)} : Maybe<&2, Nt.Fun>}, +ws: List<&2, Nt.Wd>, +all: {List.length(&2, Nt.Wd, ws) == n : Nat}, +xs: Sp.Tree, +pure: Ak.Pure(xs), h: Holds.each(xs, m, new, old, ws), +asks: Sp.Lim.asks(q, xs, 1n+a)) -> Enters(y, fs, q, max, m, r, g, f, n, a, c, ws, xs):
  match h:
    case Inl{p}:
      enter.rep(y, fine, fs, linked, q, max, m, r, g, new, old, live, ds0, flat, f, n, few, a, small, c, found, ws, all, xs, pure, xs, rep.refl(ds0, xs), p, asks)
    case Inr{Tuple{+ds, Tuple{dir, Tuple{+ys, Tuple{+rep, p}}}}}:
      enter.rep(y, fine, fs, linked, q, max, m, r, g, new, old, live, ds, arrays.same(m, max, live.most(y, q, max, r, g, new, old, live), ds0, ds, flat, dir), f, n, few, a, small, c, found, ws, all, xs, pure, ys, rep, p, asks)

# LAW: gc_kept.bend, enter
def enter(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +fs: List<&2, Nt.Fun>, +linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs), +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), flats: Flats(m, max), +f: Nt.Fn, +n: Nat, +few: Sp.Le(n, Sp.Roots.most()), +a: Nat, +small: Sp.Le(1n+a, U32.to_nat(Sp.Ask.most())), +c: Nt.Ins, +found: {Nt.Fun.find(fs, f) == Some{Sl.Fun.of(1n+a, f, n, c)} : Maybe<&2, Nt.Fun>}, +ws: List<&2, Nt.Wd>, +all: {List.length(&2, Nt.Wd, ws) == n : Nat}, +xs: Sp.Tree, +pure: Ak.Pure(xs), holds: Holds.all(xs, m, new, old, ws), +asks: Sp.Lim.asks(q, xs, 1n+a)) -> Enters(y, fs, q, max, m, r, g, f, n, a, c, ws, xs):
  (+ds, flat) = flats
  enter.each(y, fine, fs, linked, q, max, m, r, g, new, old, live, ds, flat, f, n, few, a, small, c, found, ws, all, xs, pure, all.each(xs, m, new, old, ws, holds), asks)

def Inputs(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +x: Sp.Tree, +bs: List<&2, Word(8n)>) -> Type:
  Sigma<&1, &1, Hp.Turned, e => Sigma<&1, &1, Nat, a => Sigma<&1, &1, Nt.State, t => Sigma<&1, &1, Input.is(y, q, max, x, bs, a, e), u => Sigma<&1, &1, Hp.Input.run(e, bs, a, t), v =>
    (@+p: Nat -> Sp.Runs(p, max, By.Alloc(1n+p, List.length(&2, Word(8n), bs), Hp.State.of(m, r, g), fs), Nt.Res.ret{Hp.Input.word(e, a), t}))>>>>>

def inputs.map(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +x: Sp.Tree, +z: Sp.Tree, +bs: List<&2, Word(8n)>, +ds: List<&2, A.Blk>,
  up: @+a: Nat -> @+e: Hp.Turned -> Ke.Input.is(y, q, max, ds, z, bs, a, e) -> Input.is(y, q, max, x, bs, a, e), h: Gin.Inputs(y, fs, q, max, m, r, g, z, bs, ds)) -> Inputs(y, fs, q, max, m, r, g, x, bs):
  (+e, (+a, (+t, (i, (u, v))))) = h
  (e, (a, (t, (up(a, e, i), (u, v)))))

def input.each(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +fs: List<&2, Nt.Fun>, +linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs), +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +ds: List<&2, A.Blk>, +flat: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, max), +x: Sp.Tree, +pure: Ak.Pure(x), +z: Sp.Tree, +rep: A.Rep(ds, x, z), +p: Sp.Holds(z, m, new, old, Sp.Regs.next(r)), +bs: List<&2, Word(8n)>, +fits: {Nt.Nat.fits(List.length(&2, Word(8n), bs)) == True{} : Bool}, +asks: Sp.Lim.asks(q, x, Sp.Alloc.words(List.length(&2, Word(8n), bs)))) -> Inputs(y, fs, q, max, m, r, g, x, bs):
  +most = live.most(y, q, max, r, g, new, old, live)
  inputs.map(y, fs, q, max, m, r, g, x, z, bs, ds, +a => +e => i => input.rep(y, q, max, most, Nt.Mem.get(m, Nt.Flat.at()), x, z, bs, a, ds, pure, flat, rep, e, i),
    Ke.input(y, fine, fs, linked, q, max, m, r, g, new, old, live, ds, flat, z, p, Ak.rep.valid(ds, x, z, pure, rep), bs, fits, asks.less(q, x, z, Sp.Alloc.words(List.length(&2, Word(8n), bs)), rep.less(ds, x, z, rep), asks)))

def input.of(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +fs: List<&2, Nt.Fun>, +linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs), +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +ds0: List<&2, A.Blk>, +flat: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds0, max), +x: Sp.Tree, +pure: Ak.Pure(x), holds: Holds(x, m, new, old, Sp.Regs.next(r)), +bs: List<&2, Word(8n)>, +fits: {Nt.Nat.fits(List.length(&2, Word(8n), bs)) == True{} : Bool}, +asks: Sp.Lim.asks(q, x, Sp.Alloc.words(List.length(&2, Word(8n), bs)))) -> Inputs(y, fs, q, max, m, r, g, x, bs):
  match holds:
    case Inl{p}:
      input.each(y, fine, fs, linked, q, max, m, r, g, new, old, live, ds0, flat, x, pure, x, rep.refl(ds0, x), p, bs, fits, asks)
    case Inr{Tuple{+ds, Tuple{dir, Tuple{+z, Tuple{+rep, p}}}}}:
      input.each(y, fine, fs, linked, q, max, m, r, g, new, old, live, ds, arrays.same(m, max, live.most(y, q, max, r, g, new, old, live), ds0, ds, flat, dir), x, pure, z, rep, p, bs, fits, asks)

# LAW: gc_kept.bend, input
def input(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +fs: List<&2, Nt.Fun>, +linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs), +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), flats: Flats(m, max), +x: Sp.Tree, +pure: Ak.Pure(x), holds: Holds(x, m, new, old, Sp.Regs.next(r)), +bs: List<&2, Word(8n)>, +fits: {Nt.Nat.fits(List.length(&2, Word(8n), bs)) == True{} : Bool}, +asks: Sp.Lim.asks(q, x, Sp.Alloc.words(List.length(&2, Word(8n), bs)))) -> Inputs(y, fs, q, max, m, r, g, x, bs):
  (+ds, flat) = flats
  input.of(y, fine, fs, linked, q, max, m, r, g, new, old, live, ds, flat, x, pure, holds, bs, fits, asks)

# The memory of arrays
# --------------------

def flats.move(+m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +max: Nat, +e: {Nt.Mem.get(n, Nt.Flat.at()) == Nt.Mem.get(m, Nt.Flat.at()) : Nt.Wd}, h: Flats(m, max)) -> Flats(n, max):
  %Equal.sym(Nt.Wd, Nt.Mem.get(n, Nt.Flat.at()), Nt.Mem.get(m, Nt.Flat.at()), e) : Hp.Ex(List<&2, A.Blk>, ds => A.Flat.is(_, ds, max))
  h

def flats.put(+vs: List<&2, Nt.Wd>, +m: List<&2, Nt.Wd>, +a: Nat, +max: Nat, +low: Sp.Le(4n, a), h: Flats(m, max)) -> Flats(Nt.Mem.put(vs, m, a), max):
  flats.move(m, Nt.Mem.put(vs, m, a), max, Mm.get.low(vs, m, a, Nt.Flat.at(), K.le.trans(2n, 4n, a, {==}, low)), h)

# the answers of an engine that are left
def Drops(+oks: List<&2, Bool>, +ans: List<&2, Bool>) -> Data:
  As.Drops(oks, ans)

def drops.refl(+oks: List<&2, Bool>) -> Drops(oks, oks):
  As.drops.refl(oks)

def drops.trans(+oks: List<&2, Bool>, +a: List<&2, Bool>, +b: List<&2, Bool>, h: Drops(oks, a), g: Drops(a, b)) -> Drops(oks, b):
  As.drops.trans(oks, a, b, h, g)

# the engine i is g, which may have answered for the memory of arrays
def Asked(g: Hp.Eng, i: Hp.Eng) -> Data:
  match g i:
    case Hp.Eng{pages, max, +oks} Hp.Eng{pages2, max2, +ans}:
      Sp.And({pages2 == pages : Nat}, Sp.And({max2 == max : Nat}, Drops(oks, ans)))

def asked.refl(g: Hp.Eng) -> Asked(g, g):
  match g:
    case Hp.Eng{_, _, +oks}:
      ({==}, ({==}, drops.refl(oks)))

def asked.trans(g: Hp.Eng, i: Hp.Eng, k: Hp.Eng, a: Asked(g, i), b: Asked(i, k)) -> Asked(g, k):
  match g i k a b:
    case Hp.Eng{+p1, +m1, +o1} Hp.Eng{+p2, +m2, +o2} Hp.Eng{+p3, +m3, +o3} Tuple{ep, Tuple{em, d}} Tuple{fp, Tuple{fm, e}}:
      (Equal.trans(Nat, p3, p2, p1, fp, ep), (Equal.trans(Nat, m3, m2, m1, fm, em), drops.trans(o1, o2, o3, d, e)))

# A flat array is held
# --------------------

def Tree.is_cell(z: Sp.Tree) -> Bool:
  match z:
    case Sp.Tree.cell{_, _, _}:
      True{}
    case _:
      False{}

def els.cell(+g: A.Sh, k: Nat, +s: Nat, +es: List<&2, A.Row()>) -> {Tree.is_cell(A.Els.tree(g, k, s, es)) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+_:
      {==}

def arr.cell(+ds: List<&2, A.Blk>, +a: Nat, +s: Nat, +k: Nat, +z: Sp.Tree, h: A.Arr(ds, a, s, k, z)) -> {Tree.is_cell(z) == True{} : Bool}:
  (+g, (+es, (_, (_, (_, e))))) = h
  %Equal.sym(Sp.Tree, z, A.Els.tree(g, k, s, es), e) : {Tree.is_cell(_) == True{} : Bool}
  els.cell(g, k, s, es)

def arr.in(z: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +ds: List<&2, A.Blk>, +a: Nat, +s: Nat, +k: Nat, +u: Bool, +dir: Dir.of(m, ds), +h: A.Arr(ds, a, s, k, z)) -> Holds(z, m, new, old, Nt.Wd.arr{a, s, k, u}):
  match z:
    case Sp.Tree.cell{+t, +d, +xs}:
      Inr{(ds, (dir, (Sp.Tree.leaf{Nt.Wd.arr{a, s, k, u}}, (h, ({==}, arr.fits(m, ds, a, s, k, Sp.Tree.cell{t, d, xs}, dir, h))))))}
    case Sp.Tree.leaf{+w}:
      K.ff(Holds(Sp.Tree.leaf{w}, m, new, old, Nt.Wd.arr{a, s, k, u}), arr.cell(ds, a, s, k, Sp.Tree.leaf{w}, h))
    case Sp.Tree.nil{}:
      K.ff(Holds(Sp.Tree.nil{}, m, new, old, Nt.Wd.arr{a, s, k, u}), arr.cell(ds, a, s, k, Sp.Tree.nil{}, h))
    case Sp.Tree.con{+x, +y}:
      K.ff(Holds(Sp.Tree.con{x, y}, m, new, old, Nt.Wd.arr{a, s, k, u}), arr.cell(ds, a, s, k, Sp.Tree.con{x, y}, h))

def flat.in(+z: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +w: Nt.Wd, h: Flat(z, m, w)) -> Holds(z, m, new, old, w):
  (+ds, (+a, (+s, (+k, (+u, (e, (dir, r))))))) = h
  %Equal.sym(Nt.Wd, w, Nt.Wd.arr{a, s, k, u}, e) : Holds(z, m, new, old, _)
  arr.in(z, m, new, old, ds, a, s, k, u, dir, r)
