# arrays: what a word holds, when it can be a flat array
# ======================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Select/impl.bend as Sl
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ../../../Shared/proofs/lin.bend as L
import ./gc_mem.bend as Mm
import ./gc_fits.bend as Ft
import ./arr_spec.bend as A
import ./arr_state.bend as As
import ./arr_get.bend as Ag
import ./arr_dir.bend as Ad
import ./arr_one.bend as An1
import ./arr_half.bend as Afh
import ./gc_cells.bend as Gce
import ./gc_write.bend as Gwr
import ./gc_enter.bend as Gen
import ./gc_kept.bend as Ke
import ./arr_kept.bend as Ak
import ./gc_input.bend as Gin
import ./gc_bytes.bend as By
import ../../Names/impl.bend as Nm
import ./arr_mem.bend as Am
import ./arr_els.bend as Ae
import ./arr_ops.bend as Ao
import ./arr_look.bend as Al
import ./arr_push.bend as Au
import ./gc_new.bend as Gnw
import ../../../Shared/proofs/split.bend as Sz
import ./terms.bend as Te
import ../../Spirv/Link/proofs/terms.bend as Te2
import ../../Select/proofs/terms.bend as Te3

# A word holds a tree as in gc_spec.bend, where flat arrays can stand for some parts of the
# tree. The names and the laws are those of gc_spec.bend and gc_heap.bend.

# Directories
# -----------

# the memory m has the flat arrays of ds

def Dir.of(+m: List<&2, Nt.Wd>, +ds: List<&2, A.Blk>) -> Data:
  Hp.Ex(Nat, max => Sp.And(Sp.Upto(max, Sp.Pages.most()), A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, max)))

def dir.in(+m: List<&2, Nt.Wd>, +ds: List<&2, A.Blk>, +max: Nat, +most: Sp.le.most(max), +flat: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, max)) -> Dir.of(m, ds):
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

def rep.after(+ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, x: Sp.Tree, y: Sp.Tree, +after: A.Dir.after(ds, es), h: A.Rep(ds, x, y)) -> A.Rep(es, x, y):
  match x y h:
    case Sp.Tree.nil{} Sp.Tree.nil{} _:
      Unit{}
    case Sp.Tree.nil{} Sp.Tree.con{_, _} e0:
      A.absurd.of2(es, x, y, e0)
    case Sp.Tree.nil{} Sp.Tree.leaf{_} e0:
      A.absurd.of2(es, x, y, e0)
    case Sp.Tree.nil{} Sp.Tree.cell{_, _, _} e0:
      A.absurd.of2(es, x, y, e0)
    case Sp.Tree.con{_, _} Sp.Tree.nil{} e0:
      A.absurd.of2(es, x, y, e0)
    case Sp.Tree.con{+x1, +xs} Sp.Tree.con{+y1, +ys} Tuple{a, b}:
      (rep.after(ds, es, x1, y1, after, a), rep.after(ds, es, xs, ys, after, b))
    case Sp.Tree.con{_, _} Sp.Tree.leaf{_} e0:
      A.absurd.of2(es, x, y, e0)
    case Sp.Tree.con{_, _} Sp.Tree.cell{_, _, _} e0:
      A.absurd.of2(es, x, y, e0)
    case Sp.Tree.leaf{_} Sp.Tree.nil{} e0:
      A.absurd.of2(es, x, y, e0)
    case Sp.Tree.leaf{_} Sp.Tree.con{_, _} e0:
      A.absurd.of2(es, x, y, e0)
    case Sp.Tree.leaf{_} Sp.Tree.leaf{_} h0:
      h0
    case Sp.Tree.leaf{_} Sp.Tree.cell{_, _, _} e0:
      A.absurd.of2(es, x, y, e0)
    case Sp.Tree.cell{_, _, _} Sp.Tree.nil{} e0:
      A.absurd.of2(es, x, y, e0)
    case Sp.Tree.cell{_, _, _} Sp.Tree.con{_, _} e0:
      A.absurd.of2(es, x, y, e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.arr{+a, +s, +k, _}} h0:
      (+t2, (+ea, (sees, rest))) = h0
      (t2, (ea, (Ad.dir.sees(ds, es, a, t2, ea, after, sees), rest)))
    case Sp.Tree.cell{_, _, _} Sp.Tree.leaf{Nt.Wd.ptr{_, _, _, _}} e0:
      A.absurd.of2(es, x, y, e0)
    case Sp.Tree.cell{_, _, _} Sp.Tree.leaf{Nt.Wd.ctor{_}} e0:
      A.absurd.of2(es, x, y, e0)
    case Sp.Tree.cell{_, _, _} Sp.Tree.leaf{Nt.Wd.odd{_}} e0:
      A.absurd.of2(es, x, y, e0)
    case Sp.Tree.cell{_, _, _} Sp.Tree.leaf{Nt.Wd.lab{_}} e0:
      A.absurd.of2(es, x, y, e0)
    case Sp.Tree.cell{_, _, _} Sp.Tree.leaf{Nt.Wd.rfl{}} e0:
      A.absurd.of2(es, x, y, e0)
    case Sp.Tree.cell{_, _, _} Sp.Tree.leaf{Nt.Wd.opq{}} e0:
      A.absurd.of2(es, x, y, e0)
    case Sp.Tree.cell{_, _, _} Sp.Tree.leaf{Nt.Wd.nil{}} e0:
      A.absurd.of2(es, x, y, e0)
    case Sp.Tree.cell{_, _, _} Sp.Tree.leaf{Nt.Wd.nat{_}} e0:
      A.absurd.of2(es, x, y, e0)
    case Sp.Tree.cell{_, _, _} Sp.Tree.leaf{Nt.Wd.word{_, _}} e0:
      A.absurd.of2(es, x, y, e0)
    case Sp.Tree.cell{_, _, _} Sp.Tree.leaf{Nt.Wd.u32{_}} e0:
      A.absurd.of2(es, x, y, e0)
    case Sp.Tree.cell{_, _, _} Sp.Tree.leaf{Nt.Wd.fun{_}} e0:
      A.absurd.of2(es, x, y, e0)
    case Sp.Tree.cell{_, _, _} Sp.Tree.leaf{Nt.Wd.exp{_}} e0:
      A.absurd.of2(es, x, y, e0)
    case Sp.Tree.cell{_, _, _} Sp.Tree.leaf{Nt.Wd.none{}} e0:
      A.absurd.of2(es, x, y, e0)
    case Sp.Tree.cell{_, _, _} Sp.Tree.leaf{Nt.Wd.hdr{_, _}} e0:
      A.absurd.of2(es, x, y, e0)
    case Sp.Tree.cell{_, _, _} Sp.Tree.leaf{Nt.Wd.fwd{_}} e0:
      A.absurd.of2(es, x, y, e0)
    case Sp.Tree.cell{_, _, _} Sp.Tree.leaf{Nt.Wd.adr{_}} e0:
      A.absurd.of2(es, x, y, e0)
    case Sp.Tree.cell{_, _, _} Sp.Tree.leaf{Nt.Wd.num{_}} e0:
      A.absurd.of2(es, x, y, e0)
    case Sp.Tree.cell{_, _, _} Sp.Tree.leaf{Nt.Wd.flat{_, _}} e0:
      A.absurd.of2(es, x, y, e0)
    case Sp.Tree.cell{_, _, _} Sp.Tree.leaf{Nt.Wd.slot{_, _}} e0:
      A.absurd.of2(es, x, y, e0)
    case Sp.Tree.cell{_, _, _} Sp.Tree.leaf{Nt.Wd.raw{_}} e0:
      A.absurd.of2(es, x, y, e0)
    case Sp.Tree.cell{_, _, +xs} Sp.Tree.cell{_, _, +ys} Tuple{a, Tuple{b, c}}:
      (a, (b, rep.after(ds, es, xs, ys, after, c)))

# the lists have as many trees, and what a collection copies does not grow
def Less(+x: Sp.Tree, +y: Sp.Tree) -> Data:
  Sp.And({Sp.Tree.count(y) == Sp.Tree.count(x) : Nat}, Sp.Le(Sp.Tree.words(y), Sp.Tree.words(x)))

def rep.less(+ds: List<&2, A.Blk>, x: Sp.Tree, y: Sp.Tree, h: A.Rep(ds, x, y)) -> Less(x, y):
  match x y h:
    case Sp.Tree.nil{} Sp.Tree.nil{} _:
      ({==}, {==})
    case Sp.Tree.nil{} Sp.Tree.con{_, _} e0:
      Empty.absurd(Less(x, y), e0)
    case Sp.Tree.nil{} Sp.Tree.leaf{_} e0:
      Empty.absurd(Less(x, y), e0)
    case Sp.Tree.nil{} Sp.Tree.cell{_, _, _} e0:
      Empty.absurd(Less(x, y), e0)
    case Sp.Tree.con{_, _} Sp.Tree.nil{} e0:
      Empty.absurd(Less(x, y), e0)
    case Sp.Tree.con{+x1, +xs} Sp.Tree.con{+y1, +ys} Tuple{a, b}:
      {\{Tuple: _ => a1 => \{Tuple: c3 => b1 => (Equal.cong(Nat, Nat, n => 1n+n, Sp.Tree.count(ys), Sp.Tree.count(xs), c3), L.le([Sp.Tree.words(y1), Sp.Tree.words(ys), Sp.Tree.words(x1), Sp.Tree.words(xs)], [L.F{L.V{0n}, L.V{2n}}, L.F{L.V{1n}, L.V{3n}}], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{2n}, L.V{3n}}, (a1, (b1, {==})))); \{}}; \{}} : @a2: Less(x1, y1) -> @b2: Less(xs, ys) -> Less(Sp.Tree.con{x1, xs}, Sp.Tree.con{y1, ys})}(rep.less(ds, x1, y1, a), rep.less(ds, xs, ys, b))
    case Sp.Tree.con{_, _} Sp.Tree.leaf{_} e0:
      Empty.absurd(Less(x, y), e0)
    case Sp.Tree.con{_, _} Sp.Tree.cell{_, _, _} e0:
      Empty.absurd(Less(x, y), e0)
    case Sp.Tree.leaf{_} Sp.Tree.nil{} e0:
      Empty.absurd(Less(x, y), e0)
    case Sp.Tree.leaf{_} Sp.Tree.con{_, _} e0:
      Empty.absurd(Less(x, y), e0)
    case Sp.Tree.leaf{_} Sp.Tree.leaf{_} h0:
      ({==}, {==})
    case Sp.Tree.leaf{_} Sp.Tree.cell{_, _, _} e0:
      Empty.absurd(Less(x, y), e0)
    case Sp.Tree.cell{_, _, _} Sp.Tree.nil{} e0:
      Empty.absurd(Less(x, y), e0)
    case Sp.Tree.cell{_, _, _} Sp.Tree.con{_, _} e0:
      Empty.absurd(Less(x, y), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.leaf{Nt.Wd.arr{_, _, _, _}} h0:
      ({==}, L.le([Sp.Tree.words(x)], [], L.C{0n}, L.V{0n}, {==}))
    case Sp.Tree.cell{_, _, _} Sp.Tree.leaf{Nt.Wd.ptr{_, _, _, _}} e0:
      Empty.absurd(Less(x, y), e0)
    case Sp.Tree.cell{_, _, _} Sp.Tree.leaf{Nt.Wd.ctor{_}} e0:
      Empty.absurd(Less(x, y), e0)
    case Sp.Tree.cell{_, _, _} Sp.Tree.leaf{Nt.Wd.odd{_}} e0:
      Empty.absurd(Less(x, y), e0)
    case Sp.Tree.cell{_, _, _} Sp.Tree.leaf{Nt.Wd.lab{_}} e0:
      Empty.absurd(Less(x, y), e0)
    case Sp.Tree.cell{_, _, _} Sp.Tree.leaf{Nt.Wd.rfl{}} e0:
      Empty.absurd(Less(x, y), e0)
    case Sp.Tree.cell{_, _, _} Sp.Tree.leaf{Nt.Wd.opq{}} e0:
      Empty.absurd(Less(x, y), e0)
    case Sp.Tree.cell{_, _, _} Sp.Tree.leaf{Nt.Wd.nil{}} e0:
      Empty.absurd(Less(x, y), e0)
    case Sp.Tree.cell{_, _, _} Sp.Tree.leaf{Nt.Wd.nat{_}} e0:
      Empty.absurd(Less(x, y), e0)
    case Sp.Tree.cell{_, _, _} Sp.Tree.leaf{Nt.Wd.word{_, _}} e0:
      Empty.absurd(Less(x, y), e0)
    case Sp.Tree.cell{_, _, _} Sp.Tree.leaf{Nt.Wd.u32{_}} e0:
      Empty.absurd(Less(x, y), e0)
    case Sp.Tree.cell{_, _, _} Sp.Tree.leaf{Nt.Wd.fun{_}} e0:
      Empty.absurd(Less(x, y), e0)
    case Sp.Tree.cell{_, _, _} Sp.Tree.leaf{Nt.Wd.exp{_}} e0:
      Empty.absurd(Less(x, y), e0)
    case Sp.Tree.cell{_, _, _} Sp.Tree.leaf{Nt.Wd.none{}} e0:
      Empty.absurd(Less(x, y), e0)
    case Sp.Tree.cell{_, _, _} Sp.Tree.leaf{Nt.Wd.hdr{_, _}} e0:
      Empty.absurd(Less(x, y), e0)
    case Sp.Tree.cell{_, _, _} Sp.Tree.leaf{Nt.Wd.fwd{_}} e0:
      Empty.absurd(Less(x, y), e0)
    case Sp.Tree.cell{_, _, _} Sp.Tree.leaf{Nt.Wd.adr{_}} e0:
      Empty.absurd(Less(x, y), e0)
    case Sp.Tree.cell{_, _, _} Sp.Tree.leaf{Nt.Wd.num{_}} e0:
      Empty.absurd(Less(x, y), e0)
    case Sp.Tree.cell{_, _, _} Sp.Tree.leaf{Nt.Wd.flat{_, _}} e0:
      Empty.absurd(Less(x, y), e0)
    case Sp.Tree.cell{_, _, _} Sp.Tree.leaf{Nt.Wd.slot{_, _}} e0:
      Empty.absurd(Less(x, y), e0)
    case Sp.Tree.cell{_, _, _} Sp.Tree.leaf{Nt.Wd.raw{_}} e0:
      Empty.absurd(Less(x, y), e0)
    case Sp.Tree.cell{+t, +d, +xs} Sp.Tree.cell{+u, +e, +ys} Tuple{a, Tuple{_, c}}:
      {\{Tuple: c2 => w => ({==}, (%Equal.sym(Nat, Sp.Tree.count(ys), Sp.Tree.count(xs), c2) : Sp.Le(Nat.add(_, Sp.Tree.words(ys)), Nat.add(Sp.Tree.count(xs), Sp.Tree.words(xs))); L.le([Sp.Tree.count(xs), Sp.Tree.words(ys), Sp.Tree.words(xs)], [L.F{L.V{1n}, L.V{2n}}], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{0n}, L.V{2n}}, (w, {==})))); \{}} : @h2: Less(xs, ys) -> Less(Sp.Tree.cell{t, d, xs}, Sp.Tree.cell{u, e, ys})}(rep.less(ds, xs, ys, c))

# Words
# -----

# P holds for a tree that is z (p is P(z): the kernel gives no type to a bare function that it meets
# at the head of a term, so a def with P in its body gives p applied), where flat arrays of m can stand for some parts
def Stand.of(-p: Data, -P: Sp.Tree -> Data, +m: List<&2, Nt.Wd>, +z: Sp.Tree) -> Data:
  Sp.Alt(p, Hp.Ex(List<&2, A.Blk>, ds => Sp.And(Dir.of(m, ds), Hp.Ex(Sp.Tree, y => Sp.And(A.Rep(ds, z, y), P(y))))))

def Stand(-P: Sp.Tree -> Data, +m: List<&2, Nt.Wd>, +z: Sp.Tree) -> Data:
  Sp.Alt(P(z), Hp.Ex(List<&2, A.Blk>, ds => Sp.And(Dir.of(m, ds), Hp.Ex(Sp.Tree, y => Sp.And(A.Rep(ds, z, y), P(y))))))

def stand.map(-P: Sp.Tree -> Data, -Q: Sp.Tree -> Data, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +z: Sp.Tree, grows: Grows(m, n), f: @+y: Sp.Tree -> P(y) -> Q(y), h: Stand(P, m, z)) -> Stand(Q, n, z):
  match h:
    case Inl{p}:
      Inl{f(z, p)}
    case Inr{Tuple{+ds, Tuple{hm, Tuple{+y, Tuple{+rep, p}}}}}:
      {\{Tuple: +es => \{Tuple: hn => after => Inr{(es, (hn, (y, (rep.after(ds, es, z, y, after, rep), f(y, p)))))}; \{}}; \{}} : @g2: Grown(n, ds) -> Stand(Q, n, z)}(grows.dir(m, n, ds, grows, hm))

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
    case Sp.Tree.nil{} Con{_, _} e:
      Empty.absurd(Holds.each(zs, m, new, old, ws), e)
    case Sp.Tree.con{_, _} Nil{} e:
      Empty.absurd(Holds.each(zs, m, new, old, ws), e)
    case Sp.Tree.leaf{_} +ws0 e:
      Empty.absurd(Holds.each(zs, m, new, old, ws0), e)
    case Sp.Tree.cell{_, _, _} +ws0 e:
      Empty.absurd(Holds.each(zs, m, new, old, ws0), e)

def all.of(zs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, ws: List<&2, Nt.Wd>, h: Sp.Holds.all(zs, m, new, old, ws)) -> Holds.all(zs, m, new, old, ws):
  match zs ws h:
    case Sp.Tree.nil{} Nil{} _:
      Unit{}
    case Sp.Tree.con{_, +rest} Con{_, +more} Tuple{a, b}:
      (Inl{a}, all.of(rest, m, new, old, more, b))
    case Sp.Tree.nil{} Con{_, _} e:
      Empty.absurd(Holds.all(zs, m, new, old, ws), e)
    case Sp.Tree.con{_, _} Nil{} e:
      Empty.absurd(Holds.all(zs, m, new, old, ws), e)
    case Sp.Tree.leaf{_} +ws0 e:
      Empty.absurd(Holds.all(zs, m, new, old, ws0), e)
    case Sp.Tree.cell{_, _, _} +ws0 e:
      Empty.absurd(Holds.all(zs, m, new, old, ws0), e)

def rep.all(zs: Sp.Tree, ys: Sp.Tree, +ds: List<&2, A.Blk>, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, ws: List<&2, Nt.Wd>, +d: Dir.of(m, ds), r: A.Rep(ds, zs, ys), h: Sp.Holds.all(ys, m, new, old, ws)) -> Holds.all(zs, m, new, old, ws):
  match zs ys ws r h:
    case Sp.Tree.nil{} Sp.Tree.nil{} Nil{} _ _:
      Unit{}
    case Sp.Tree.con{_, +xs} Sp.Tree.con{+y, +more} Con{_, +ws1} Tuple{r1, r2} Tuple{a, b}:
      (Inr{(ds, (d, (y, (r1, a))))}, rep.all(xs, more, ds, m, new, old, ws1, d, r2, b))
    case Sp.Tree.nil{} Sp.Tree.nil{} Con{_, _} _ e:
      Empty.absurd(Holds.all(zs, m, new, old, ws), e)
    case Sp.Tree.nil{} Sp.Tree.con{_, _} +ws0 e _:
      Empty.absurd(Holds.all(zs, m, new, old, ws0), e)
    case Sp.Tree.nil{} Sp.Tree.leaf{_} +ws0 e _:
      Empty.absurd(Holds.all(zs, m, new, old, ws0), e)
    case Sp.Tree.nil{} Sp.Tree.cell{_, _, _} +ws0 e _:
      Empty.absurd(Holds.all(zs, m, new, old, ws0), e)
    case Sp.Tree.con{_, _} Sp.Tree.nil{} +ws0 e _:
      Empty.absurd(Holds.all(zs, m, new, old, ws0), e)
    case Sp.Tree.con{_, _} Sp.Tree.con{_, _} Nil{} _ e:
      Empty.absurd(Holds.all(zs, m, new, old, ws), e)
    case Sp.Tree.con{_, _} Sp.Tree.leaf{_} +ws0 e _:
      Empty.absurd(Holds.all(zs, m, new, old, ws0), e)
    case Sp.Tree.con{_, _} Sp.Tree.cell{_, _, _} +ws0 e _:
      Empty.absurd(Holds.all(zs, m, new, old, ws0), e)
    case Sp.Tree.leaf{_} Sp.Tree.nil{} +ws0 e _:
      Empty.absurd(Holds.all(zs, m, new, old, ws0), e)
    case Sp.Tree.leaf{_} Sp.Tree.con{_, _} +ws0 e _:
      Empty.absurd(Holds.all(zs, m, new, old, ws0), e)
    case Sp.Tree.leaf{_} Sp.Tree.leaf{_} +ws0 _ e:
      Empty.absurd(Holds.all(zs, m, new, old, ws0), e)
    case Sp.Tree.leaf{_} Sp.Tree.cell{_, _, _} +ws0 e _:
      Empty.absurd(Holds.all(zs, m, new, old, ws0), e)
    case Sp.Tree.cell{_, _, _} Sp.Tree.nil{} +ws0 e _:
      Empty.absurd(Holds.all(zs, m, new, old, ws0), e)
    case Sp.Tree.cell{_, _, _} Sp.Tree.con{_, _} +ws0 e _:
      Empty.absurd(Holds.all(zs, m, new, old, ws0), e)
    case Sp.Tree.cell{_, _, _} Sp.Tree.leaf{_} +ws0 _ e:
      Empty.absurd(Holds.all(zs, m, new, old, ws0), e)
    case Sp.Tree.cell{_, _, _} Sp.Tree.cell{_, _, _} +ws0 _ e:
      Empty.absurd(Holds.all(zs, m, new, old, ws0), e)

# Laws: what a word holds
# -----------------------

def Keeps(+m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +n: List<&2, Nt.Wd>, +new2: List<&2, Sp.Spot>, +old2: List<&2, Sp.Spot>) -> Data:
  Sp.And(Hp.Keeps(m, new, old, n, new2, old2), Grows(m, n))

# LAWS: gc_heap.bend, keep and keep.all
def keep(+x: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +n: List<&2, Nt.Wd>, +new2: List<&2, Sp.Spot>, +old2: List<&2, Sp.Spot>, keeps: Keeps(m, new, old, n, new2, old2), +w: Nt.Wd, h: Holds(x, m, new, old, w)) -> Holds(x, n, new2, old2, w):
  (+k, g) = keeps
  stand.map(y => Sp.Holds(y, m, new, old, w), y => Sp.Holds(y, n, new2, old2, w), m, n, x, g, y => p => Hp.keep(y, m, new, old, n, new2, old2, k, w, p), h)

def keep.all(+xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +n: List<&2, Nt.Wd>, +new2: List<&2, Sp.Spot>, +old2: List<&2, Sp.Spot>, keeps: Keeps(m, new, old, n, new2, old2), +ws: List<&2, Nt.Wd>, h: Holds.all(xs, m, new, old, ws)) -> Holds.all(xs, n, new2, old2, ws):
  (+k, g) = keeps
  {\{Inl: a => all.of(xs, n, new2, old2, ws, a); \{Inr: \{Tuple: ds => \{Tuple: d => \{Tuple: ys => \{Tuple: r => a => rep.all(xs, ys, ds, n, new2, old2, ws, d, r, a); \{}}; \{}}; \{}}; \{}}; \{}}} : @h2: Holds.each(xs, n, new2, old2, ws) -> Holds.all(xs, n, new2, old2, ws)}(stand.map(y => Sp.Holds.all(y, m, new, old, ws), y => Sp.Holds.all(y, n, new2, old2, ws), m, n, xs, g, y => p => Hp.keep.all(y, m, new, old, n, new2, old2, k, ws, p), all.each(xs, m, new, old, ws, h)))

def keeps.refl(+m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>) -> Keeps(m, new, old, m, new, old):
  (Hp.keeps.refl(m, new, old), grows.refl(m))

def keeps.trans(+m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +n: List<&2, Nt.Wd>, +new2: List<&2, Sp.Spot>, +old2: List<&2, Sp.Spot>, +o: List<&2, Nt.Wd>, +new3: List<&2, Sp.Spot>, +old3: List<&2, Sp.Spot>,
  a: Keeps(m, new, old, n, new2, old2), b: Keeps(n, new2, old2, o, new3, old3)) -> Keeps(m, new, old, o, new3, old3):
  (+k, g) = a
  (+l, h) = b
  (Hp.keeps.trans(m, new, old, n, new2, old2, o, new3, old3, k, l), {\{Inl: +e => \{Inl: f => Inl{Equal.trans(Nt.Wd, Nt.Mem.get(o, Nt.Flat.at()), Nt.Mem.get(n, Nt.Flat.at()), Nt.Mem.get(m, Nt.Flat.at()), f, e)}; \{Inr: \{Tuple: +ds2 => \{Tuple: es4 => \{Tuple: h3 => more2 => Inr{(ds2, (es4, (dir.of.move(n, m, ds2, Equal.sym(Nt.Wd, Nt.Mem.get(n, Nt.Flat.at()), Nt.Mem.get(m, Nt.Flat.at()), e), h3), more2)))}; \{}}; \{}}; \{}}; \{}}}; \{Inr: \{Tuple: +ds => \{Tuple: es => \{Tuple: h1 => \{Tuple: hn => after => b2 => {\{Tuple: es2 => \{Tuple: hn2 => after2 => Inr{(ds, (es2, (h1, (hn2, after2))))}; \{}}; \{}} : @g2: Grown(o, ds) -> Grows(m, o)}({\{Tuple: +es3 => \{Tuple: hn3 => after3 => {\{Tuple: +xs => \{Tuple: ho => more => (xs, (ho, Ad.after.trans(ds, es3, xs, after3, more))); \{}}; \{}} : @g22: Grown(o, es3) -> Grown(o, ds)}(grows.dir(n, o, es3, b2, hn3)); \{}}; \{}} : @h2: Grown(n, ds) -> Grown(o, ds)}((es, (hn, after)))); \{}}; \{}}; \{}}; \{}}; \{}}} : @a2: Grows(m, n) -> @+b2: Grows(n, o) -> Grows(m, o)}(g, h))

# Trees that no flat array stands for
# -----------------------------------

# a kind of cell that a flat array can not be
def Cell.is_solid(t: Nt.Cell) -> Bool:
  match t:
    case Nt.Cell.ctor{+k, +n}:
      Bool.not(Te3.same.leaf(k) && Nat.is_eq(n, 1n)) && Bool.not(Te3.same.node(k) && Nat.is_eq(n, 2n))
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

def arr.kind(+ds: List<&2, A.Blk>, +a: Nat, +s: Nat, +k: Nat, +t: Nt.Cell, +d: Bool, +xs: Sp.Tree, h: A.Arr(ds, a, s, k, Sp.Tree.cell{t, d, xs})) -> {t == Cell.flat(k) : Nt.Cell}:
  (+g, (+es, (_, (_, (_, e))))) = h
  %Sz.nat(k, k2 => {Tree.kind(A.Els.tree(g, k2, s, es)) == Cell.flat(k2) : Nt.Cell}, {==}, _ => {==}) : {t == _ : Nt.Cell}
  %e : {Tree.kind(Sp.Tree.cell{t, d, xs}) == Tree.kind(_) : Nt.Cell}
  {==}

def Tree.data(z: Sp.Tree) -> Bool:
  match z:
    case Sp.Tree.cell{_, d, _}:
      d
    case _:
      True{}

# the word w is a cell of the kind t, whose words hold trees that stand for those of xs
def Cell(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +w: Nt.Wd) -> Data:
  Stand.of(Sp.Holds(Sp.Tree.cell{t, d, xs}, m, new, old, w), ys => Sp.Holds(Sp.Tree.cell{t, d, ys}, m, new, old, w), m, xs)

# Cells
# -----

# the word w is a flat array that is the tree z
def Flat(+z: Sp.Tree, +m: List<&2, Nt.Wd>, +w: Nt.Wd) -> Data:
  Hp.Ex(List<&2, A.Blk>, ds => Hp.Ex(Nat, a => Hp.Ex(Nat, s => Hp.Ex(Nat, k => Hp.Ex(Bool, u => Sp.And({w == Nt.Wd.arr{a, s, k, u} : Nt.Wd}, Sp.And(Dir.of(m, ds), A.Arr(ds, a, s, k, z))))))))

def absurd.Flat(-t: Nt.Cell, -d: Bool, -xs: Sp.Tree, -m: List<&2, Nt.Wd>, -w: Nt.Wd, -new: List<&2, Sp.Spot>, -old: List<&2, Sp.Spot>, r0: Empty) -> Sp.Alt(Flat(Sp.Tree.cell{t, d, xs}, m, w), Cell(t, d, xs, m, new, old, w)):
  Empty.absurd(Sp.Alt(Flat(Sp.Tree.cell{t, d, xs}, m, w), Cell(t, d, xs, m, new, old, w)), r0)


# LAW: the word of a cell is a flat array or a cell
def open(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +w: Nt.Wd, h: Holds(Sp.Tree.cell{t, d, xs}, m, new, old, w)) -> Sp.Alt(Flat(Sp.Tree.cell{t, d, xs}, m, w), Cell(t, d, xs, m, new, old, w)):
  match h:
    case Inl{_}:
      Inr{h}
    case Inr{Tuple{+ds, Tuple{+dir, Tuple{+y, Tuple{r, p}}}}}:
      {\{Sp.Tree.cell: +u => e => +ys => \{Tuple: a => \{Tuple: b => c => q => Inr{Inr{(ds, (dir, (ys, (c, (%Equal.sym(Nt.Cell, t, u, a) : Sp.Holds(Sp.Tree.cell{_, d, ys}, m, new, old, w); %Equal.sym(Bool, d, e, b) : Sp.Holds(Sp.Tree.cell{u, _, ys}, m, new, old, w); q)))))}}; \{}}; \{}}; \{Sp.Tree.leaf: \{Nt.Wd.arr: +a => +s => +k => +uw1705 => r0 => q => (-t1: Nt.Wd = Nt.Wd.arr{a, s, k, uw1705}; Inl{(ds, (a, (s, (k, (uw1705, ({\{Tuple: e2 => _ => Equal.sym(Nt.Wd, t1, w, e2); \{}} : @h2: Sp.Holds(Sp.Tree.leaf{t1}, m, new, old, w) -> {w == t1 : Nt.Wd}}(q), (dir, r0)))))))}); \{Nt.Wd.ptr: _ => _ => _ => _ => r0 => _ => absurd.Flat(t, d, xs, m, w, new, old, r0); \{Nt.Wd.ctor: _ => r0 => _ => absurd.Flat(t, d, xs, m, w, new, old, r0); \{Nt.Wd.odd: _ => r0 => _ => absurd.Flat(t, d, xs, m, w, new, old, r0); \{Nt.Wd.lab: _ => r0 => _ => absurd.Flat(t, d, xs, m, w, new, old, r0); \{Nt.Wd.rfl: r0 => _ => absurd.Flat(t, d, xs, m, w, new, old, r0); \{Nt.Wd.opq: r0 => _ => absurd.Flat(t, d, xs, m, w, new, old, r0); \{Nt.Wd.nil: r0 => _ => absurd.Flat(t, d, xs, m, w, new, old, r0); \{Nt.Wd.nat: _ => r0 => _ => absurd.Flat(t, d, xs, m, w, new, old, r0); \{Nt.Wd.word: _ => _ => r0 => _ => absurd.Flat(t, d, xs, m, w, new, old, r0); \{Nt.Wd.u32: _ => r0 => _ => absurd.Flat(t, d, xs, m, w, new, old, r0); \{Nt.Wd.fun: _ => r0 => _ => absurd.Flat(t, d, xs, m, w, new, old, r0); \{Nt.Wd.exp: _ => r0 => _ => absurd.Flat(t, d, xs, m, w, new, old, r0); \{Nt.Wd.none: r0 => _ => absurd.Flat(t, d, xs, m, w, new, old, r0); \{Nt.Wd.hdr: _ => _ => r0 => _ => absurd.Flat(t, d, xs, m, w, new, old, r0); \{Nt.Wd.fwd: _ => r0 => _ => absurd.Flat(t, d, xs, m, w, new, old, r0); \{Nt.Wd.adr: _ => r0 => _ => absurd.Flat(t, d, xs, m, w, new, old, r0); \{Nt.Wd.num: _ => r0 => _ => absurd.Flat(t, d, xs, m, w, new, old, r0); \{Nt.Wd.flat: _ => _ => r0 => _ => absurd.Flat(t, d, xs, m, w, new, old, r0); \{Nt.Wd.slot: _ => _ => r0 => _ => absurd.Flat(t, d, xs, m, w, new, old, r0); \{Nt.Wd.raw: _ => r0 => _ => absurd.Flat(t, d, xs, m, w, new, old, r0); \{}}}}}}}}}}}}}}}}}}}}}}; \{Sp.Tree.nil: r0 => _ => absurd.Flat(t, d, xs, m, w, new, old, r0); \{Sp.Tree.con: _ => _ => r0 => _ => absurd.Flat(t, d, xs, m, w, new, old, r0); \{}}}}} : @y2: Sp.Tree -> @r2: A.Rep(ds, Sp.Tree.cell{t, d, xs}, y2) -> @p2: Sp.Holds(y2, m, new, old, w) -> Sp.Alt(Flat(Sp.Tree.cell{t, d, xs}, m, w), Cell(t, d, xs, m, new, old, w))}(y, r, p)

def solid(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +w: Nt.Wd, +solid: K.Yes(Cell.is_solid(t)), h: Holds(Sp.Tree.cell{t, d, xs}, m, new, old, w)) -> Cell(t, d, xs, m, new, old, w):
  -t1 = Cell(t, d, xs, m, new, old, w)
  {\{Inl: \{Tuple: ds => \{Tuple: a => \{Tuple: s => \{Tuple: +k => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => r => K.ff(t1, (%Sz.nat(k, k2 => K.No(Cell.is_solid(Cell.flat(k2))), {==}, _ => {==}) : {_ == True{} : Bool}; (%arr.kind(ds, a, s, k, t, d, xs, r) : K.Yes(Cell.is_solid(_)); solid))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{Inr: c => c; \{}}} : @h2: Sp.Alt(Flat(Sp.Tree.cell{t, d, xs}, m, w), t1) -> t1}(open(t, d, xs, m, new, old, w, h))

def rep.leaf(+ds: List<&2, A.Blk>, +v: Nt.Wd, y: Sp.Tree, h: A.Rep(ds, Sp.Tree.leaf{v}, y)) -> {y == Sp.Tree.leaf{v} : Sp.Tree}:
  match y h:
    case Sp.Tree.leaf{_} e:
      %e : {Sp.Tree.leaf{_} == Sp.Tree.leaf{v} : Sp.Tree}
      {==}
    case Sp.Tree.nil{} e0:
      Empty.absurd({y == Sp.Tree.leaf{v} : Sp.Tree}, e0)
    case Sp.Tree.con{_, _} e0:
      Empty.absurd({y == Sp.Tree.leaf{v} : Sp.Tree}, e0)
    case Sp.Tree.cell{_, _, _} e0:
      Empty.absurd({y == Sp.Tree.leaf{v} : Sp.Tree}, e0)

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

def item.not(-G: Data, +x: Sp.Tree, e: {None{} == Some{x} : Maybe<&2, Sp.Tree>}) -> G:
  K.none.some(Sp.Tree, G, x, e)

def rep.item(+ds: List<&2, A.Blk>, xs: Sp.Tree, ys: Sp.Tree, i: Nat, +x: Sp.Tree, e: {Hp.Tree.at(xs, i) == Some{x} : Maybe<&2, Sp.Tree>}, r: A.Rep(ds, xs, ys)) -> Item(ds, ys, i, x):
  match xs ys i e r:
    case Sp.Tree.con{+x1, _} Sp.Tree.con{+y1, +ys1} 0n e0 Tuple{r1, _}:
      (y1, ({==}, (%K.some.inj(Sp.Tree, x1, x, e0) : A.Rep(ds, _, y1); r1)))
    case Sp.Tree.con{_, +xs1} Sp.Tree.con{_, +ys1} 1n+(+p) e0 Tuple{_, r2}:
      rep.item(ds, xs1, ys1, p, x, e0, r2)
    case Sp.Tree.con{_, _} Sp.Tree.nil{} 0n _ r0:
      Empty.absurd(Item(ds, ys, 0n, x), r0)
    case Sp.Tree.con{_, _} Sp.Tree.nil{} 1n+(+p) _ r0:
      Empty.absurd(Item(ds, ys, 1n+p, x), r0)
    case Sp.Tree.con{_, _} Sp.Tree.leaf{_} 0n _ r0:
      Empty.absurd(Item(ds, ys, 0n, x), r0)
    case Sp.Tree.con{_, _} Sp.Tree.leaf{_} 1n+(+p) _ r0:
      Empty.absurd(Item(ds, ys, 1n+p, x), r0)
    case Sp.Tree.con{_, _} Sp.Tree.cell{_, _, _} 0n _ r0:
      Empty.absurd(Item(ds, ys, 0n, x), r0)
    case Sp.Tree.con{_, _} Sp.Tree.cell{_, _, _} 1n+(+p) _ r0:
      Empty.absurd(Item(ds, ys, 1n+p, x), r0)
    case Sp.Tree.nil{} +y0 +i0 e0 _:
      item.not(Item(ds, y0, i0, x), x, e0)
    case Sp.Tree.leaf{_} +y0 +i0 e0 _:
      item.not(Item(ds, y0, i0, x), x, e0)
    case Sp.Tree.cell{_, _, _} +y0 +i0 e0 _:
      item.not(Item(ds, y0, i0, x), x, e0)

def ex.of(-A: Data, -B: @-x: A -> Data, h: Sigma<A, x => B(x)>) -> Hp.Ex(A, B):
  (x, b) = h
  (x, b)

def ptr.of(+t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +w: Nt.Wd, +p: Sp.Holds(Sp.Tree.cell{t, d, xs}, m, new, old, w)) -> Hp.Ex(Nat, a => Hp.Ex(Bool, u => {w == Nt.Wd.ptr{t, d, a, u} : Nt.Wd})):
  {\{Tuple: a2 => \{Tuple: u2 => e => (a2, (u2, e)); \{}}; \{}} : @h2: Sigma<Nat, a3 => Sigma<Bool, u3 => {w == Nt.Wd.ptr{t, d, a3, u3} : Nt.Wd}>> -> Hp.Ex(Nat, a3 => Hp.Ex(Bool, u3 => {w == Nt.Wd.ptr{t, d, a3, u3} : Nt.Wd}))}(Hp.pointer(t, d, xs, m, new, old, w, p))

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

# a flat array is at an address of the memory of arrays
def arr.fits(+m: List<&2, Nt.Wd>, +ds: List<&2, A.Blk>, +a: Nat, +s: Nat, +k: Nat, +z: Sp.Tree, dir: Dir.of(m, ds), h: A.Arr(ds, a, s, k, z)) -> K.Yes(Nt.Nat.fits8(a)):
  (+max, (+most, +flat)) = dir
  -t1: Nt.Wd = Nt.Wd.arr{a, s, k, False{}}
  Sz.bool(Nt.Nat.fits8(a), b => @h2: {Nt.Op.fit(b && Nt.Flat.fits(s, k), t1) == Some{t1} : Maybe<&2, Nt.Wd>} -> K.Yes(b), h2 => {==}, h2 => K.none.some(Nt.Wd, K.Yes(False{}), t1, h2))(Afh.fit(Nt.Mem.get(m, Nt.Flat.at()), ds, max, a, s, k, z, Ft.upto.le(max, Sp.Pages.most(), most), flat, h))

def Raw(+l: Maybe<&2, Nt.Wd>, +t: Nt.Cell, +x: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>) -> Data:
  Hp.Ex(Nt.Wd, v => Sp.And({l == Some{v} : Maybe<&2, Nt.Wd>}, Sp.Alt(Sp.Holds(x, m, new, old, v), Sp.And({t == Nt.Cell.frame{} : Nt.Cell}, {x == Sp.Tree.leaf{v} : Sp.Tree}))))

def frame.of(+t: Nt.Cell, +ds: List<&2, A.Blk>, x: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, v: Nt.Wd, +dir: Dir.of(m, ds), f: {t == Nt.Cell.frame{} : Nt.Cell}, r: A.Rep(ds, x, Sp.Tree.leaf{v})) -> Part(t, x, m, new, old, v):
  match x v r:
    case Sp.Tree.leaf{+u} +w e:
      Inr{(f, (%Equal.sym(Nt.Wd, u, w, e) : {Sp.Tree.leaf{_} == Sp.Tree.leaf{w} : Sp.Tree}; {==}))}
    case Sp.Tree.cell{+t1, +d, +xs} Nt.Wd.arr{+a, +s, +k, +uw1707} +r0:
      Inl{Inr{(ds, (dir, (Sp.Tree.leaf{v}, (r0, ({==}, arr.fits(m, ds, a, s, k, x, dir, r0))))))}}
    case Sp.Tree.nil{} +w e0:
      Empty.absurd(Part(t, x, m, new, old, w), e0)
    case Sp.Tree.con{_, _} +w e0:
      Empty.absurd(Part(t, x, m, new, old, w), e0)
    case Sp.Tree.cell{_, _, _} Nt.Wd.ptr{_, _, _, _} e0:
      Empty.absurd(Part(t, x, m, new, old, v), e0)
    case Sp.Tree.cell{_, _, _} Nt.Wd.ctor{_} e0:
      Empty.absurd(Part(t, x, m, new, old, v), e0)
    case Sp.Tree.cell{_, _, _} Nt.Wd.odd{_} e0:
      Empty.absurd(Part(t, x, m, new, old, v), e0)
    case Sp.Tree.cell{_, _, _} Nt.Wd.lab{_} e0:
      Empty.absurd(Part(t, x, m, new, old, v), e0)
    case Sp.Tree.cell{_, _, _} Nt.Wd.rfl{} e0:
      Empty.absurd(Part(t, x, m, new, old, v), e0)
    case Sp.Tree.cell{_, _, _} Nt.Wd.opq{} e0:
      Empty.absurd(Part(t, x, m, new, old, v), e0)
    case Sp.Tree.cell{_, _, _} Nt.Wd.nil{} e0:
      Empty.absurd(Part(t, x, m, new, old, v), e0)
    case Sp.Tree.cell{_, _, _} Nt.Wd.nat{_} e0:
      Empty.absurd(Part(t, x, m, new, old, v), e0)
    case Sp.Tree.cell{_, _, _} Nt.Wd.word{_, _} e0:
      Empty.absurd(Part(t, x, m, new, old, v), e0)
    case Sp.Tree.cell{_, _, _} Nt.Wd.u32{_} e0:
      Empty.absurd(Part(t, x, m, new, old, v), e0)
    case Sp.Tree.cell{_, _, _} Nt.Wd.fun{_} e0:
      Empty.absurd(Part(t, x, m, new, old, v), e0)
    case Sp.Tree.cell{_, _, _} Nt.Wd.exp{_} e0:
      Empty.absurd(Part(t, x, m, new, old, v), e0)
    case Sp.Tree.cell{_, _, _} Nt.Wd.none{} e0:
      Empty.absurd(Part(t, x, m, new, old, v), e0)
    case Sp.Tree.cell{_, _, _} Nt.Wd.hdr{_, _} e0:
      Empty.absurd(Part(t, x, m, new, old, v), e0)
    case Sp.Tree.cell{_, _, _} Nt.Wd.fwd{_} e0:
      Empty.absurd(Part(t, x, m, new, old, v), e0)
    case Sp.Tree.cell{_, _, _} Nt.Wd.adr{_} e0:
      Empty.absurd(Part(t, x, m, new, old, v), e0)
    case Sp.Tree.cell{_, _, _} Nt.Wd.num{_} e0:
      Empty.absurd(Part(t, x, m, new, old, v), e0)
    case Sp.Tree.cell{_, _, _} Nt.Wd.flat{_, _} e0:
      Empty.absurd(Part(t, x, m, new, old, v), e0)
    case Sp.Tree.cell{_, _, _} Nt.Wd.slot{_, _} e0:
      Empty.absurd(Part(t, x, m, new, old, v), e0)
    case Sp.Tree.cell{_, _, _} Nt.Wd.raw{_} e0:
      Empty.absurd(Part(t, x, m, new, old, v), e0)

# LAW: gc_heap.bend, load
def load(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Hp.Live(y, q, max, r, g, new, old),
  +t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +w: Nt.Wd, h: Cell(t, d, xs, m, new, old, w), +i: Nat, +x: Sp.Tree, +at: {Hp.Tree.at(xs, i) == Some{x} : Maybe<&2, Sp.Tree>}) -> Loaded(Nt.Mem.load(m, Hp.Eng.pages(g), w, i), t, x, m, new, old):
  match h:
    case Inl{p}:
      -t1 = Nt.Mem.load(m, Hp.Eng.pages(g), w, i)
      {\{Tuple: +v22 => \{Tuple: e3 => p22 => (v22, (e3, {\{Inl: w1171 => Inl{Inl{w1171}}; \{Inr: w1172 => Inr{w1172}; \{}}} : @h22: Sp.Alt(Sp.Holds(x, m, new, old, v22), Sp.And({t == Nt.Cell.frame{} : Nt.Cell}, {x == Sp.Tree.leaf{v22} : Sp.Tree})) -> Part(t, x, m, new, old, v22)}(p22))); \{}}; \{}} : @h32: Raw(t1, t, x, m, new, old) -> Loaded(t1, t, x, m, new, old)}(ex.of(Nt.Wd, v3 => Sp.And({t1 == Some{v3} : Maybe<&2, Nt.Wd>}, Sp.Alt(Sp.Holds(x, m, new, old, v3), Sp.And({t == Nt.Cell.frame{} : Nt.Cell}, {x == Sp.Tree.leaf{v3} : Sp.Tree}))), Hp.load(y, fine, q, max, m, r, g, new, old, live, t, d, xs, w, p, i, x, at)))
    case Inr{Tuple{+ds, Tuple{dir, Tuple{+ys, Tuple{rep, p}}}}}:
      -t2 = Nt.Mem.load(m, Hp.Eng.pages(g), w, i)
      {\{Tuple: +z => \{Tuple: at2 => rep2 => {\{Tuple: +v2 => \{Tuple: e => p3 => (v2, (e, {\{Inl: p2 => Inl{Inr{(ds, (dir, (z, (rep2, p2))))}}; \{Inr: \{Tuple: f => e2 => frame.of(t, ds, x, m, new, old, v2, dir, f, (%e2 : A.Rep(ds, x, _); rep2)); \{}}; \{}}} : @h2: Sp.Alt(Sp.Holds(z, m, new, old, v2), Sp.And({t == Nt.Cell.frame{} : Nt.Cell}, {z == Sp.Tree.leaf{v2} : Sp.Tree})) -> Part(t, x, m, new, old, v2)}(p3))); \{}}; \{}} : @h3: Raw(t2, t, z, m, new, old) -> Loaded(t2, t, x, m, new, old)}(ex.of(Nt.Wd, v => Sp.And({t2 == Some{v} : Maybe<&2, Nt.Wd>}, Sp.Alt(Sp.Holds(z, m, new, old, v), Sp.And({t == Nt.Cell.frame{} : Nt.Cell}, {z == Sp.Tree.leaf{v} : Sp.Tree}))), Hp.load(y, fine, q, max, m, r, g, new, old, live, t, d, ys, w, p, i, z, at2))); \{}}; \{}} : @it2: Item(ds, ys, i, x) -> Loaded(t2, t, x, m, new, old)}(rep.item(ds, xs, ys, i, x, at, rep))

# Lists in memory
# ---------------

# LAWS: gc_heap.bend, words.hold, holds.words and holds.count
def words.hold(xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, a: Nat, h: Holds.list(xs, m, new, old, a)) -> Holds.all(xs, m, new, old, Hp.words.count(xs, m, a)):
  match xs a h:
    case Sp.Tree.nil{} _ _:
      Unit{}
    case Sp.Tree.con{_, +rest} +a0 Tuple{p, q}:
      (p, words.hold(rest, m, new, old, 1n+a0, q))
    case Sp.Tree.leaf{_} +a0 e:
      Empty.absurd(Holds.all(xs, m, new, old, Nil{}), e)
    case Sp.Tree.cell{+t, +d, +xs} +a0 e:
      Empty.absurd(Holds.all(Sp.Tree.cell{t, d, xs}, m, new, old, Nil{}), e)

def holds.words(xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, a: Nat, h: Holds.all(xs, m, new, old, Hp.words.count(xs, m, a))) -> Holds.list(xs, m, new, old, a):
  match xs a h:
    case Sp.Tree.nil{} _ _:
      Unit{}
    case Sp.Tree.con{_, +rest} +a0 Tuple{p, q}:
      (p, holds.words(rest, m, new, old, 1n+a0, q))
    case Sp.Tree.leaf{_} +a0 e:
      Empty.absurd(Holds.list(xs, m, new, old, a0), e)
    case Sp.Tree.cell{+t, +d, +xs} +a0 e:
      Empty.absurd(Holds.list(Sp.Tree.cell{t, d, xs}, m, new, old, a0), e)

# the words from a on hold trees that stand for those of xs
def Listed(+xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +a: Nat) -> Data:
  Stand.of(Sp.Holds.list(xs, m, new, old, a), y => Sp.Holds.list(y, m, new, old, a), m, xs)

def listed.raw(+xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +a: Nat, +h: Sp.Holds.all(xs, m, new, old, Hp.words.count(xs, m, a))) -> Sp.Holds.list(xs, m, new, old, a):
  Hp.holds.words(xs, m, new, old, a, h)

def less.count(+x: Sp.Tree, +y: Sp.Tree, h: Less(x, y)) -> {Sp.Tree.count(y) == Sp.Tree.count(x) : Nat}:
  (e, _) = h
  e

# LAW: gc_heap.bend, load.at
def load.at(xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +a: Nat, h: Holds.list(xs, m, new, old, a), i: Nat, +x: Sp.Tree, at: {Hp.Tree.at(xs, i) == Some{x} : Maybe<&2, Sp.Tree>}) -> Holds(x, m, new, old, Nt.Mem.get(m, Nat.add(i, a))):
  match xs h i at:
    case Sp.Tree.con{+x1, _} Tuple{p, _} 0n e:
      %K.some.inj(Sp.Tree, x1, x, e) : Holds(_, m, new, old, Nt.Mem.get(m, a))
      p
    case Sp.Tree.con{_, +rest} Tuple{_, q} 1n+(+p) e:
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
  same: {Hp.words.count(xs, n, a) == Hp.words.count(xs, m, a) : List<&2, Nt.Wd>}, h: Holds.list(xs, m, new, old, a)) -> Holds.list(xs, n, new2, old2, a):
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

def low.hp(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Hp.Live(y, q, max, r, g, new, old)) -> Sp.Le(4n, Sp.Regs.hp(r)):
  Gce.low.of(y, fine, r, new, old, Gwr.live.fit(y, q, max, r, g, new, old, live))

def cell.back(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +xs: Sp.Tree, +ys: Sp.Tree,
  h: Hp.Cell.made(y, q, max, m, r, g, new, old, t, ws, ys), f: Sp.Holds(Sp.Tree.cell{t, Nt.Cell.is_data(t, ws), ys}, Nt.Mem.put(ws, m, Sp.Regs.hp(r)), Hp.New.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), List.length(&2, Nt.Wd, ws)}, new), Hp.Old.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), List.length(&2, Nt.Wd, ws)}, old), Nt.Wd.ptr{t, Nt.Cell.is_data(t, ws), Sp.Regs.hp(r), True{}}) ->
    Holds(Sp.Tree.cell{t, Nt.Cell.is_data(t, ws), xs}, Nt.Mem.put(ws, m, Sp.Regs.hp(r)), Hp.New.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), List.length(&2, Nt.Wd, ws)}, new), Hp.Old.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), List.length(&2, Nt.Wd, ws)}, old), Nt.Wd.ptr{t, Nt.Cell.is_data(t, ws), Sp.Regs.hp(r), True{}})) ->
  Cell.made(y, q, max, m, r, g, new, old, t, ws, xs):
  (e, (l, (k, p))) = h
  (e, (l, ((k, grows.put(ws, m, Sp.Regs.hp(r), low.hp(y, fine, q, max, r, g, new, old, live))), f(p))))

def cell.raw(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +xs: Sp.Tree,
  +h: Sp.Holds.all(xs, m, new, old, ws), +shape: Hp.Cell.shape(t, ws), +room: Sp.Le(Nat.add(List.length(&2, Nt.Wd, ws), Sp.Regs.hp(r)), Hp.Regs.most(y, r))) -> Hp.Cell.made(y, q, max, m, r, g, new, old, t, ws, xs):
  Hp.cell(y, fine, q, max, m, r, g, new, old, live, t, ws, xs, h, shape, room)

# LAW: gc_heap.bend, cell
def cell(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +xs: Sp.Tree,
  h: Holds.all(xs, m, new, old, ws), +shape: Hp.Cell.shape(t, ws), +room: Sp.Le(Nat.add(List.length(&2, Nt.Wd, ws), Sp.Regs.hp(r)), Hp.Regs.most(y, r))) -> Cell.made(y, q, max, m, r, g, new, old, t, ws, xs):
  {\{Inl: p => cell.back(y, fine, q, max, m, r, g, new, old, live, t, ws, xs, xs, cell.raw(y, fine, q, max, m, r, g, new, old, live, t, ws, xs, p, shape, room), u => Inl{u}); \{Inr: \{Tuple: +ds => \{Tuple: +dir => \{Tuple: +ys => \{Tuple: rep => p => cell.back(y, fine, q, max, m, r, g, new, old, live, t, ws, xs, ys, cell.raw(y, fine, q, max, m, r, g, new, old, live, t, ws, ys, p, shape, room), u => Inr{(ds, (dir.of.move(m, Nt.Mem.put(ws, m, Sp.Regs.hp(r)), ds, Mm.get.low(ws, m, Sp.Regs.hp(r), Nt.Flat.at(), K.le.trans(2n, 4n, Sp.Regs.hp(r), {==}, low.hp(y, fine, q, max, r, g, new, old, live))), dir), (Sp.Tree.cell{t, Nt.Cell.is_data(t, ws), ys}, (rep.cell(ds, t, Nt.Cell.is_data(t, ws), xs, ys, rep), u))))}); \{}}; \{}}; \{}}; \{}}; \{}}} : @h2: Holds.each(xs, m, new, old, ws) -> Cell.made(y, q, max, m, r, g, new, old, t, ws, xs)}(all.each(xs, m, new, old, ws, h))

def up.raw(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +t: Nt.Cell, +d: Bool, +ub: Bool, +ys: Sp.Tree, +k: Nat, +c: {Sp.Tree.count(ys) == k : Nat},
  +size: {Nt.Op.size.of(t, Nt.Mem.get(m, Sp.Regs.hp(r))) == Some{Nt.Wd.num{k}} : Maybe<&2, Nt.Wd>}, +some: Sp.Le(1n, k), +h: Sp.Holds.list(ys, m, new, old, Sp.Regs.hp(r))) ->
  Sp.Holds(Sp.Tree.cell{t, d, ys}, m, Hp.New.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), k}, new), Hp.Old.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), k}, old), Nt.Wd.ptr{t, d, Sp.Regs.hp(r), ub}):
  %c : Sp.Holds(Sp.Tree.cell{t, d, ys}, m, Hp.New.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), _}, new), Hp.Old.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), _}, old), Nt.Wd.ptr{t, d, Sp.Regs.hp(r), ub})
  Hp.up.holds(y, fine, q, max, m, r, g, new, old, live, t, d, ys, h, (%Equal.sym(Nat, Sp.Tree.count(ys), k, c) : {Nt.Op.size.of(t, Nt.Mem.get(m, Sp.Regs.hp(r))) == Some{Nt.Wd.num{_}} : Maybe<&2, Nt.Wd>}; size), (%Equal.sym(Nat, Sp.Tree.count(ys), k, c) : Sp.Le(1n, _); some), ub)

# Calls of the runtime
# --------------------

def asks.less(q: Sp.Lim, +xs: Sp.Tree, +ys: Sp.Tree, +a: Nat, less: Less(xs, ys), h: Sp.Lim.asks(q, xs, a)) -> Sp.Lim.asks(q, ys, a):
  match q less h:
    case Sp.Lim.none{} _ _:
      Unit{}
    case Sp.Lim.most{+l, _} Tuple{_, le} Tuple{l1, l2}:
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
      K.Yes(Hp.Lim.is_none(q))

# after a collection the words stand for the same trees, which have no arrays in them
def kept.rep(+max: Nat, +most: Sp.le.most(max), +f: Nt.Wd, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +xs: Sp.Tree, +ys: Sp.Tree, +zs: Sp.Tree, +pure: Ak.Pure(xs), +flat: A.Flat.is(f, ds, max), r: A.Rep(ds, xs, ys), h: Ke.Sims(ys, zs, ds, es)) -> A.Rep(es, xs, zs):
  Ak.rep.sims(ds, es, f, Ag.flat.reads(ds, f, max, As.flat.cap(f, ds, max, most, flat), flat), {\{Tuple: in => _ => in; \{}} : @h2: A.Flat.is(f, ds, max) -> A.Dir.in(ds, Nt.Flat.ws(f))}(flat), xs, ys, zs, pure, r, h)

# gc_kept.bend, Input.is, without the arrays from before
def Input.is(+y: Rt.Layout, +q: Sp.Lim, +max: Nat, +x: Sp.Tree, +bs: List<&2, Word(8n)>, +a: Nat, e: Hp.Turned) -> Data:
  match e:
    case Hp.Turned.goes{ws, +m, +r, +g, +new, +old}:
      +b = List.length(&2, Word(8n), bs)
      Sp.And(Hp.Live(y, q, max, r, g, new, old), Sp.And(Holds(x, m, new, old, Sp.Regs.next(r)), Sp.And({ws == [Nt.Wd.adr{a}] : List<&2, Nt.Wd>},
        Sp.And({Hp.Mem.words(Nt.Byte.words(b), m, a) == Nt.Bytes.words(bs) : List<&2, Nt.Wd>}, Sp.And(Sp.Regs.room(r, Nat.add(b, b)), Sp.And(Sp.Le(Nat.add(Nt.Byte.words(b), a), Sp.Regs.hp(r)), Sp.And(Flats(m, max), Sp.Le(4n, a))))))))
    case Hp.Turned.full{_}:
      K.Yes(Hp.Lim.is_none(q))

def Enters(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +f: Nt.Fn, +n: Nat, +a: Nat, +c: Nt.Ins, +ws: List<&2, Nt.Wd>, +xs: Sp.Tree) -> Type:
  Sigma<&1, &1, Hp.Turned, e => Sigma<&1, &1, Nat, k => Sigma<&1, &1, Turned.is(y, q, max, xs, n, 1n+a, e), u => Sigma<&1, &1, Sp.Le(k, 2n), l =>
    Sigma<&1, &1, (@+p: Nat -> Sp.Runs(p, max, Sp.Fn.run(Nat.add(k, p), f, ws, Hp.State.of(m, r, g), fs), Hp.Turned.code(e, p, c, fs))), v =>
      (@+p: Nat -> Sp.Lt(p, k) -> {Sp.Fn.run(p, f, ws, Hp.State.of(m, r, g), fs) == Nt.Res.more{} : Nt.Res})>>>>>

# the arrays that the trees speak of are those of the memory
def arrays.same(+m: List<&2, Nt.Wd>, +max: Nat, +most: Sp.le.most(max), +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +flat: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, max), d: Dir.of(m, es)) -> A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), es, max):
  %dir.of.same(m, ds, es, dir.in(m, ds, max, most, flat), d) : A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), _, max)
  flat

def live.most(+y: Rt.Layout, +q: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, live: Hp.Live(y, q, max, r, g, new, old)) -> Sp.le.most(max):
  ((_, (_, (_, (_, h)))), (_, e)) = live
  %e : Sp.Le(_, U32.to_nat(Sp.Pages.most()))
  Ft.upto.le(Hp.Eng.max(g), Sp.Pages.most(), h)

def enter.rep(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +fs: List<&2, Nt.Fun>, +linked: Sp.in.of(y, fs), +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +ds: List<&2, A.Blk>, +flat: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, max), +f: Nt.Fn, +n: Nat, +few: Sp.Le(n, Sp.Roots.most()), +a: Nat, +small: Sp.Le(1n+a, U32.to_nat(Sp.Ask.most())), +c: Nt.Ins, +found: {Nt.Fun.find(fs, f) == Some{Sl.Fun.of(1n+a, f, n, c)} : Maybe<&2, Nt.Fun>}, +ws: List<&2, Nt.Wd>, +all: {List.length(&2, Nt.Wd, ws) == n : Nat}, +xs: Sp.Tree, +pure: Ak.Pure(xs), +ys: Sp.Tree, +rep: A.Rep(ds, xs, ys), +p: Sp.Holds.all(ys, m, new, old, ws), +asks: Sp.Lim.asks(q, xs, 1n+a)) -> Enters(y, fs, q, max, m, r, g, f, n, a, c, ws, xs):
  +most = live.most(y, q, max, r, g, new, old, live)
  {\{Tuple: +e3 => \{Tuple: k => \{Tuple: t2 => \{Tuple: l => \{Tuple: u => v => (e3, (k, ({\{Hp.Turned.goes: ws2 => +m2 => _ => _ => new2 => old2 => \{Tuple: +zs => \{Tuple: live2 => \{Tuple: p2 => \{Tuple: len => \{Tuple: \{Tuple: +es => \{Tuple: +flat2 => sims => room => (live2, (rep.all(xs, zs, es, m2, new2, old2, ws2, dir.in(m2, es, max, most, flat2), kept.rep(max, most, Nt.Mem.get(m, Nt.Flat.at()), ds, es, xs, ys, zs, pure, flat, rep, sims), p2), (len, ((es, flat2), room)))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{Hp.Turned.full: _ => h0 => h0; \{}}} : @e2: Hp.Turned -> @h2: Ke.Turned.is(y, q, max, ds, ys, n, 1n+a, e2) -> Turned.is(y, q, max, xs, n, 1n+a, e2)}(e3, t2), (l, (u, v))))); \{}}; \{}}; \{}}; \{}}; \{}} : @h3: Gen.Enters(y, fs, q, max, m, r, g, f, n, a, c, ws, ys, ds) -> Enters(y, fs, q, max, m, r, g, f, n, a, c, ws, xs)}(Ke.enter(y, fine, fs, linked, q, max, m, r, g, new, old, live, ds, flat, f, n, few, a, small, c, found, ws, all, ys, p, Ak.rep.valid(ds, xs, ys, pure, rep), asks.less(q, xs, ys, 1n+a, rep.less(ds, xs, ys, rep), asks)))

# LAW: gc_kept.bend, enter
def enter(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +fs: List<&2, Nt.Fun>, +linked: Sp.in.of(y, fs), +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), flats: Flats(m, max), +f: Nt.Fn, +n: Nat, +few: Sp.Le(n, Sp.Roots.most()), +a: Nat, +small: Sp.Le(1n+a, U32.to_nat(Sp.Ask.most())), +c: Nt.Ins, +found: {Nt.Fun.find(fs, f) == Some{Sl.Fun.of(1n+a, f, n, c)} : Maybe<&2, Nt.Fun>}, +ws: List<&2, Nt.Wd>, +all: {List.length(&2, Nt.Wd, ws) == n : Nat}, +xs: Sp.Tree, +pure: Ak.Pure(xs), holds: Holds.all(xs, m, new, old, ws), +asks: Sp.Lim.asks(q, xs, 1n+a)) -> Enters(y, fs, q, max, m, r, g, f, n, a, c, ws, xs):
  (+ds, flat_c) = flats
  -t2 = Te.default.raw(m)
  -t1 = Nt.Flat.ws(t2)
  -t7 = Maybe.default(&2, Nt.Wd, Nt.Wds.get(t1, 1n), Nt.Wd.num{0n})
  -t6 = Maybe.default(&2, Nt.Wd, Nt.Wds.get(t1, 5n), Nt.Wd.num{0n})
  -t5 = Maybe.default(&2, Nt.Wd, Nt.Wds.get(t1, 3n), Nt.Wd.num{0n})
  -t4 = Maybe.default(&2, Nt.Wd, Nt.Wds.get(t1, 2n), Nt.Wd.num{0n})
  -t3 = Maybe.default(&2, Nt.Wd, Nt.Wds.get(t1, 0n), Nt.Wd.num{0n})
  +flat = {flat_c : Sigma<&2, &2, A.Dir.in(ds, t1), _ => Sigma<&2, &2, Sigma<&2, &2, Either<&2, &2, Sigma<&2, &2, {t3 == Nt.Wd.num{0n} : Nt.Wd}, _ => {ds == [] : List<&2, A.Blk>}>, {t3 == Nt.Wd.num{A.Dir.end(ds)} : Nt.Wd}>, _ => Sigma<&2, &2, Either<&2, &2, Sigma<&2, &2, {t4 == Nt.Wd.num{0n} : Nt.Wd}, _ => {t5 == Nt.Wd.num{0n} : Nt.Wd}>, Sigma<&2, &2, Nat, b => Sigma<&2, &2, Nat, n => Sigma<&2, &2, A.Dir.has(ds, b, A.Gap{n}), _ => Sigma<&2, &2, {t4 == Nt.Wd.num{b} : Nt.Wd}, _ => {t5 == Nt.Wd.num{2n+Nat.add(n, b)} : Nt.Wd}>>>>>, _ => Sigma<&2, &2, Sigma<&2, &2, Nat, n => Sigma<&2, &2, {Maybe.default(&2, Nt.Wd, Nt.Wds.get(t1, 4n), Nt.Wd.num{0n}) == Nt.Wd.num{n} : Nt.Wd}, _ => {Te.is_eq.of2(n) == True{} : Bool}>>, _ => Sigma<&2, &2, Sigma<&2, &2, Either<&2, &2, {t6 == Nt.Wd.num{0n} : Nt.Wd}, Sigma<&2, &2, Nat, c => Sigma<&2, &2, Nat, n => Sigma<&2, &2, List<&2, A.Ent>, vs => Sigma<&2, &2, A.Dir.has(ds, c, A.Log{n, vs}), _ => {t6 == Nt.Wd.num{c} : Nt.Wd}>>>>>, _ => Sigma<&2, &2, A.Dir.linked(ds, ds), _ => {Cmp.is_le(Nat.cmp(A.Dir.vers(ds), A.Dir.ents(ds))) == True{} : Bool}>>, _ => Sigma<&2, &2, Nat, n => Sigma<&2, &2, {Maybe.default(&2, Nt.Wd, Nt.Wds.get(t1, 6n), Nt.Wd.num{0n}) == Nt.Wd.num{n} : Nt.Wd}, _ => {Te.is_eq.of2(n) == True{} : Bool}>>>>>>, _ => Sigma<&2, &2, Either<&2, &2, Sigma<&2, &2, {t7 == Nt.Wd.num{0n} : Nt.Wd}, _ => {Nt.Flat.pages(t2) == 1n : Nat}>, {t7 == Nt.Wd.num{Nat.mul(Nt.Flat.pages(t2), 8192n)} : Nt.Wd}>, _ => Sigma<&2, &2, {Cmp.is_le(Nat.cmp(A.Dir.end(ds), Nat.mul(Nt.Flat.pages(t2), 8192n))) == True{} : Bool}, _ => Sigma<&2, &2, {Cmp.is_le(Nat.cmp(1n, Nt.Flat.pages(t2))) == True{} : Bool}, _ => {Cmp.is_le(Nat.cmp(Nt.Flat.pages(t2), max)) == True{} : Bool}>>>>>}
  {\{Inl: p => enter.rep(y, fine, fs, linked, q, max, m, r, g, new, old, live, ds, flat, f, n, few, a, small, c, found, ws, all, xs, pure, xs, rep.refl(ds, xs), p, asks); \{Inr: \{Tuple: +ds2 => \{Tuple: dir => \{Tuple: ys => \{Tuple: rep => p => enter.rep(y, fine, fs, linked, q, max, m, r, g, new, old, live, ds2, arrays.same(m, max, live.most(y, q, max, r, g, new, old, live), ds, ds2, flat, dir), f, n, few, a, small, c, found, ws, all, xs, pure, ys, rep, p, asks); \{}}; \{}}; \{}}; \{}}; \{}}} : @h2: Holds.each(xs, m, new, old, ws) -> Enters(y, fs, q, max, m, r, g, f, n, a, c, ws, xs)}(all.each(xs, m, new, old, ws, holds))

def Inputs(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +x: Sp.Tree, +bs: List<&2, Word(8n)>) -> Type:
  Sigma<&1, &1, Hp.Turned, e => Sigma<&1, &1, Nat, a => Sigma<&1, &1, Nt.State, t => Sigma<&1, &1, Input.is(y, q, max, x, bs, a, e), u => Sigma<&1, &1, Hp.Input.run(e, bs, a, t), v =>
    (@+p: Nat -> Sp.Runs(p, max, By.Alloc(1n+p, List.length(&2, Word(8n), bs), Hp.State.of(m, r, g), fs), Nt.Res.ret{Hp.Input.word(e, a), t}))>>>>>

def input.each(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +fs: List<&2, Nt.Fun>, +linked: Sp.in.of(y, fs), +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +ds: List<&2, A.Blk>, +flat: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, max), +x: Sp.Tree, +pure: Ak.Pure(x), +z: Sp.Tree, +rep: A.Rep(ds, x, z), +p: Sp.Holds(z, m, new, old, Sp.Regs.next(r)), +bs: List<&2, Word(8n)>, +fits: K.Yes(Te2.fits.of2(bs)), +asks: Sp.Lim.asks(q, x, Sp.words.of2(bs))) -> Inputs(y, fs, q, max, m, r, g, x, bs):
  +most = live.most(y, q, max, r, g, new, old, live)
  {\{Tuple: +e3 => \{Tuple: +a2 => \{Tuple: t => \{Tuple: i2 => \{Tuple: u => v => (e3, (a2, (t, ({\{Hp.Turned.goes: _ => m2 => _ => _ => _ => _ => \{Tuple: +z2 => \{Tuple: live2 => \{Tuple: p2 => \{Tuple: one => \{Tuple: b => \{Tuple: room => \{Tuple: l => \{Tuple: \{Tuple: +es => \{Tuple: +flat2 => sims => low => (live2, (Inr{(es, (dir.in(m2, es, max, most, flat2), (z2, (kept.rep(max, most, Nt.Mem.get(m, Nt.Flat.at()), ds, es, x, z, z2, pure, flat, rep, sims), p2))))}, (one, (b, (room, (l, ((es, flat2), low))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{Hp.Turned.full: _ => h0 => h0; \{}}} : @e2: Hp.Turned -> @h2: Ke.Input.is(y, q, max, ds, z, bs, a2, e2) -> Input.is(y, q, max, x, bs, a2, e2)}(e3, i2), (u, v))))); \{}}; \{}}; \{}}; \{}}; \{}} : @h3: Gin.Inputs(y, fs, q, max, m, r, g, z, bs, ds) -> Inputs(y, fs, q, max, m, r, g, x, bs)}(Ke.input(y, fine, fs, linked, q, max, m, r, g, new, old, live, ds, flat, z, p, Ak.rep.valid(ds, x, z, pure, rep), bs, fits, asks.less(q, x, z, Sp.words.of2(bs), rep.less(ds, x, z, rep), asks)))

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

# the engine i is g, which may have answered for the memory of arrays
def Asked(g: Hp.Eng, i: Hp.Eng) -> Data:
  match g i:
    case Hp.Eng{pages, max, +oks} Hp.Eng{pages2, max2, +ans}:
      Sp.And({pages2 == pages : Nat}, Sp.And({max2 == max : Nat}, Drops(oks, ans)))

def asked.refl(g: Hp.Eng) -> Asked(g, g):
  match g:
    case Hp.Eng{_, _, +oks}:
      ({==}, ({==}, As.drops.refl(oks)))

def asked.trans(g: Hp.Eng, i: Hp.Eng, k: Hp.Eng, a: Asked(g, i), b: Asked(i, k)) -> Asked(g, k):
  match g i k a b:
    case Hp.Eng{+p1, +m1, +o1} Hp.Eng{+p2, +m2, +o2} Hp.Eng{+p3, +m3, +o3} Tuple{ep, Tuple{em, d}} Tuple{fp, Tuple{fm, e}}:
      (Equal.trans(Nat, p3, p2, p1, fp, ep), (Equal.trans(Nat, m3, m2, m1, fm, em), As.drops.trans(o1, o2, o3, d, e)))

# A flat array is held
# --------------------

def Tree.is_cell(z: Sp.Tree) -> Bool:
  match z:
    case Sp.Tree.cell{_, _, _}:
      True{}
    case _:
      False{}

def arr.cell(+ds: List<&2, A.Blk>, +a: Nat, +s: Nat, +k: Nat, +z: Sp.Tree, h: A.Arr(ds, a, s, k, z)) -> K.Yes(Tree.is_cell(z)):
  (+g, (+es, (_, (_, (_, e))))) = h
  %Equal.sym(Sp.Tree, z, A.Els.tree(g, k, s, es), e) : K.Yes(Tree.is_cell(_))
  Sz.nat(k, k2 => K.Yes(Tree.is_cell(A.Els.tree(g, k2, s, es))), {==}, _ => {==})

def arr.in(z: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +ds: List<&2, A.Blk>, +a: Nat, +s: Nat, +k: Nat, +u: Bool, +dir: Dir.of(m, ds), +h: A.Arr(ds, a, s, k, z)) -> Holds(z, m, new, old, Nt.Wd.arr{a, s, k, u}):
  match z:
    case Sp.Tree.cell{+t, +d, +xs}:
      Inr{(ds, (dir, (Sp.Tree.leaf{Nt.Wd.arr{a, s, k, u}}, (h, ({==}, arr.fits(m, ds, a, s, k, z, dir, h))))))}
    case Sp.Tree.leaf{+w}:
      K.ff(Holds(z, m, new, old, Nt.Wd.arr{a, s, k, u}), arr.cell(ds, a, s, k, z, h))
    case Sp.Tree.nil{}:
      K.ff(Holds(z, m, new, old, Nt.Wd.arr{a, s, k, u}), arr.cell(ds, a, s, k, z, h))
    case Sp.Tree.con{+x, +y}:
      K.ff(Holds(z, m, new, old, Nt.Wd.arr{a, s, k, u}), arr.cell(ds, a, s, k, z, h))

# a flat array is such a cell, of Data
def arr.shape(+ds: List<&2, A.Blk>, +a: Nat, +s: Nat, +k: Nat, +t: Nt.Cell, +d: Bool, +xs: Sp.Tree, +h: A.Arr(ds, a, s, k, Sp.Tree.cell{t, d, xs})) -> Sp.And({t == Cell.flat(k) : Nt.Cell}, K.Yes(d)):
  (arr.kind(ds, a, s, k, t, d, xs, h), {\{Tuple: +g => \{Tuple: +es => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => e => Equal.trans(Bool, d, Tree.data(A.Els.tree(g, k, s, es)), True{}, Equal.cong(Sp.Tree, Bool, z => Tree.data(z), Sp.Tree.cell{t, d, xs}, A.Els.tree(g, k, s, es), e), Sz.nat(k, k2 => K.Yes(Tree.data(A.Els.tree(g, k2, s, es))), {==}, _ => {==})); \{}}; \{}}; \{}}; \{}}; \{}} : @h2: A.Arr(ds, a, s, k, Sp.Tree.cell{t, d, xs}) -> K.Yes(d)}(h))

def listed.of(+xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +a: Nat, h: Holds.each(xs, m, new, old, Hp.Mem.words(Sp.Tree.count(xs), m, a))) -> Listed(xs, m, new, old, a):
  match h:
    case Inl{p}:
      Inl{listed.raw(xs, m, new, old, a, p)}
    case Inr{Tuple{+ds, Tuple{d, Tuple{+y, Tuple{+r, p}}}}}:
      Inr{(ds, (d, (y, (r, listed.raw(y, m, new, old, a, (%Equal.sym(Nat, Sp.Tree.count(y), Sp.Tree.count(xs), less.count(xs, y, rep.less(ds, xs, y, r))) : Sp.Holds.all(y, m, new, old, Hp.Mem.words(_, m, a)); p))))))}

def list.in(+xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +a: Nat, h: Holds.list(xs, m, new, old, a)) -> Listed(xs, m, new, old, a):
  listed.of(xs, m, new, old, a, all.each(xs, m, new, old, Hp.Mem.words(Sp.Tree.count(xs), m, a), words.hold(xs, m, new, old, a, h)))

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
