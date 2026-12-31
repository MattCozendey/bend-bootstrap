# The roots of a collection of a lane
# ===================================
#
# The roots are the words of the function and the frames that the machine watches; a word may be a flat array where the tree says a cell (A.Rep of ../../../../Compiler/Runtime/proofs/arr_spec.bend). A collection says
# what it does to both lists in one (Li.Tree.app). FACT split: this holds for each of the two. FACT back: the trees that a word stands for are the same after it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_list.bend as Li
import ../../../../Compiler/Runtime/proofs/gc_kept.bend as Ke
import ../../../../Compiler/Runtime/proofs/gc_went.bend as Gw
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/arr_kept.bend as Ak
import ../../../../Compiler/Runtime/proofs/lane_hold.bend as H
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh
import ../../../../Compiler/Runtime/proofs/lane_collect.bend as Lc

def Words() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

def Blks() -> Data:
  List<&2, A.Blk>

# the tree z stands for a tree in the memory of arrays ds
def Stood(-P: Gc.Tree -> Data, +ds: Blks(), +z: Gc.Tree) -> Data:
  Hp.Ex(Gc.Tree, y => Gc.And(A.Rep(ds, z, y), P(y)))

def stood(-P: Gc.Tree -> Data, +m: Words(), +ds: Blks(), +z: Gc.Tree, +dir: Ah.Dir.of(m, ds), h: Ah.Stand(P, m, z)) -> Stood(P, ds, z):
  match h:
    case Inl{p}:
      (z, (Ah.rep.refl(ds, z), p))
    case Inr{Tuple{+es, Tuple{+hm, Tuple{+y, Tuple{rep, p}}}}}:
      (y, ((%Ah.dir.of.same(m, es, ds, hm, dir) : A.Rep(_, z, y); rep), p))

# Lists
# -----

def rep.take(n: Nat, zs: Gc.Tree, ys: Gc.Tree, +ds: Blks(), h: A.Rep(ds, zs, ys)) -> A.Rep(ds, Lc.take(n, zs), Lc.take(n, ys)):
  match n zs ys h:
    case 0n +a +b _:
      Unit{}
    case 1n+(+p) Gc.Tree.con{+z, +rest} Gc.Tree.con{+y, +more} Tuple{a, b}:
      (a, rep.take(p, rest, more, ds, b))
    case 1n+(+p) Gc.Tree.nil{} Gc.Tree.nil{} _:
      Unit{}
    case 1n+(+p) Gc.Tree.leaf{+v} Gc.Tree.leaf{+w} _:
      Unit{}
    case 1n+(+p) Gc.Tree.cell{+t, +d, +xs} Gc.Tree.cell{+u, +e, +js} _:
      Unit{}
    case 1n+(+p) Gc.Tree.cell{+t, +d, +xs} Gc.Tree.leaf{+w} _:
      Unit{}
    case 1n+(+p) Gc.Tree.nil{} Gc.Tree.leaf{+w} no:
      Unit{}
    case 1n+(+p) Gc.Tree.nil{} Gc.Tree.cell{+t, +d, +xs} no:
      Unit{}
    case 1n+(+p) Gc.Tree.leaf{+v} Gc.Tree.nil{} no:
      Unit{}
    case 1n+(+p) Gc.Tree.leaf{+v} Gc.Tree.cell{+t, +d, +xs} no:
      Unit{}
    case 1n+(+p) Gc.Tree.cell{+t, +d, +xs} Gc.Tree.nil{} no:
      Unit{}
    case 1n+(+p) Gc.Tree.nil{} Gc.Tree.con{+y, +more} no:
      Empty.absurd(A.Rep(ds, Lc.take(1n+p, Gc.Tree.nil{}), Lc.take(1n+p, Gc.Tree.con{y, more})), no)
    case 1n+(+p) Gc.Tree.leaf{+v} Gc.Tree.con{+y, +more} no:
      Empty.absurd(A.Rep(ds, Lc.take(1n+p, Gc.Tree.leaf{v}), Lc.take(1n+p, Gc.Tree.con{y, more})), no)
    case 1n+(+p) Gc.Tree.cell{+t, +d, +xs} Gc.Tree.con{+y, +more} no:
      Empty.absurd(A.Rep(ds, Lc.take(1n+p, Gc.Tree.cell{t, d, xs}), Lc.take(1n+p, Gc.Tree.con{y, more})), no)
    case 1n+(+p) Gc.Tree.con{+z, +rest} Gc.Tree.nil{} no:
      Empty.absurd(A.Rep(ds, Lc.take(1n+p, Gc.Tree.con{z, rest}), Lc.take(1n+p, Gc.Tree.nil{})), no)
    case 1n+(+p) Gc.Tree.con{+z, +rest} Gc.Tree.leaf{+w} no:
      Empty.absurd(A.Rep(ds, Lc.take(1n+p, Gc.Tree.con{z, rest}), Lc.take(1n+p, Gc.Tree.leaf{w})), no)
    case 1n+(+p) Gc.Tree.con{+z, +rest} Gc.Tree.cell{+t, +d, +xs} no:
      Empty.absurd(A.Rep(ds, Lc.take(1n+p, Gc.Tree.con{z, rest}), Lc.take(1n+p, Gc.Tree.cell{t, d, xs})), no)

def pure.take(n: Nat, zs: Gc.Tree, h: Ak.Pure(zs)) -> Ak.Pure(Lc.take(n, zs)):
  match n zs h:
    case 0n +a _:
      Unit{}
    case 1n+(+p) Gc.Tree.con{+z, +rest} Tuple{a, b}:
      (a, pure.take(p, rest, b))
    case 1n+(+p) Gc.Tree.nil{} _:
      Unit{}
    case 1n+(+p) Gc.Tree.leaf{+v} _:
      Unit{}
    case 1n+(+p) Gc.Tree.cell{+t, +d, +xs} _:
      Unit{}

def lists.take(n: Nat, zs: Gc.Tree, h: H.Lists(zs)) -> H.Lists(Lc.take(n, zs)):
  match n zs h:
    case 0n +a _:
      Unit{}
    case 1n+(+p) Gc.Tree.con{+z, +rest} b:
      lists.take(p, rest, b)
    case 1n+(+p) Gc.Tree.nil{} _:
      Unit{}
    case 1n+(+p) Gc.Tree.leaf{+v} _:
      Unit{}
    case 1n+(+p) Gc.Tree.cell{+t, +d, +xs} _:
      Unit{}

def count.take(n: Nat, zs: Gc.Tree, +most: Nat, h: Gc.Le(Gc.Tree.count(zs), most)) -> Gc.Le(Gc.Tree.count(Lc.take(n, zs)), most):
  match n zs most h:
    case 0n +a +b _:
      K.le.of_zero(b)
    case 1n+(+p) Gc.Tree.con{+z, +rest} 1n+(+b) h0:
      count.take(p, rest, b, h0)
    case 1n+(+p) Gc.Tree.con{+z, +rest} 0n h0:
      K.ff(Gc.Le(Gc.Tree.count(Lc.take(1n+p, Gc.Tree.con{z, rest})), 0n), h0)
    case 1n+(+p) Gc.Tree.nil{} +b _:
      K.le.of_zero(b)
    case 1n+(+p) Gc.Tree.leaf{+v} +b _:
      K.le.of_zero(b)
    case 1n+(+p) Gc.Tree.cell{+t, +d, +xs} +b _:
      K.le.of_zero(b)

def con.eq(+z: Gc.Tree, -xs: Gc.Tree, -ys: Gc.Tree, e: {xs == ys : Gc.Tree}) -> {Gc.Tree.con{z, xs} == Gc.Tree.con{z, ys} : Gc.Tree}:
  %e : {Gc.Tree.con{z, xs} == Gc.Tree.con{z, _} : Gc.Tree}
  {==}

def take.all(zs: Gc.Tree, h: H.Lists(zs)) -> {Lc.take(Gc.Tree.count(zs), zs) == zs : Gc.Tree}:
  match zs h:
    case Gc.Tree.nil{} _:
      {==}
    case Gc.Tree.con{+z, +rest} b:
      con.eq(z, Lc.take(Gc.Tree.count(rest), rest), rest, take.all(rest, b))
    case Gc.Tree.leaf{+v} no:
      Empty.absurd({Lc.take(Gc.Tree.count(Gc.Tree.leaf{v}), Gc.Tree.leaf{v}) == Gc.Tree.leaf{v} : Gc.Tree}, no)
    case Gc.Tree.cell{+t, +d, +xs} no:
      Empty.absurd({Lc.take(Gc.Tree.count(Gc.Tree.cell{t, d, xs}), Gc.Tree.cell{t, d, xs}) == Gc.Tree.cell{t, d, xs} : Gc.Tree}, no)

def rep.lists(zs: Gc.Tree, ys: Gc.Tree, +ds: Blks(), r: A.Rep(ds, zs, ys), h: H.Lists(ys)) -> H.Lists(zs):
  match zs ys r h:
    case Gc.Tree.nil{} +b _ _:
      Unit{}
    case Gc.Tree.con{+z, +rest} Gc.Tree.con{+y, +more} Tuple{_, b} h0:
      rep.lists(rest, more, ds, b, h0)
    case Gc.Tree.con{+z, +rest} Gc.Tree.nil{} no _:
      Empty.absurd(H.Lists(Gc.Tree.con{z, rest}), no)
    case Gc.Tree.con{+z, +rest} Gc.Tree.leaf{+w} no _:
      Empty.absurd(H.Lists(Gc.Tree.con{z, rest}), no)
    case Gc.Tree.con{+z, +rest} Gc.Tree.cell{+t, +d, +xs} no _:
      Empty.absurd(H.Lists(Gc.Tree.con{z, rest}), no)
    case Gc.Tree.leaf{+v} Gc.Tree.leaf{+w} _ no:
      Empty.absurd(H.Lists(Gc.Tree.leaf{v}), no)
    case Gc.Tree.leaf{+v} Gc.Tree.nil{} no _:
      Empty.absurd(H.Lists(Gc.Tree.leaf{v}), no)
    case Gc.Tree.leaf{+v} Gc.Tree.con{+y, +more} no _:
      Empty.absurd(H.Lists(Gc.Tree.leaf{v}), no)
    case Gc.Tree.leaf{+v} Gc.Tree.cell{+t, +d, +xs} no _:
      Empty.absurd(H.Lists(Gc.Tree.leaf{v}), no)
    case Gc.Tree.cell{+t, +d, +js} Gc.Tree.leaf{+w} _ no:
      Empty.absurd(H.Lists(Gc.Tree.cell{t, d, js}), no)
    case Gc.Tree.cell{+t, +d, +js} Gc.Tree.cell{+u, +e, +xs} _ no:
      Empty.absurd(H.Lists(Gc.Tree.cell{t, d, js}), no)
    case Gc.Tree.cell{+t, +d, +js} Gc.Tree.nil{} no _:
      Empty.absurd(H.Lists(Gc.Tree.cell{t, d, js}), no)
    case Gc.Tree.cell{+t, +d, +js} Gc.Tree.con{+y, +more} no _:
      Empty.absurd(H.Lists(Gc.Tree.cell{t, d, js}), no)

# an array stands for one tree, so there are as many
def rep.count(+ds: Blks(), z: Gc.Tree, x: Gc.Tree, h: A.Rep(ds, z, x)) -> {Gc.Tree.count(z) == Gc.Tree.count(x) : Nat}:
  match z x h:
    case Gc.Tree.nil{} Gc.Tree.nil{} _:
      {==}
    case Gc.Tree.con{_, +zs} Gc.Tree.con{_, +xs} Tuple{_, r}:
      Equal.cong(Nat, Nat, n => 1n+n, Gc.Tree.count(zs), Gc.Tree.count(xs), rep.count(ds, zs, xs, r))
    case Gc.Tree.leaf{_} Gc.Tree.leaf{_} _:
      {==}
    case Gc.Tree.cell{_, _, _} Gc.Tree.cell{_, _, _} _:
      {==}
    case Gc.Tree.cell{_, _, _} Gc.Tree.leaf{_} _:
      {==}
    case Gc.Tree.nil{} Gc.Tree.con{_, _} g:
      match g:
    case Gc.Tree.nil{} Gc.Tree.leaf{_} g:
      match g:
    case Gc.Tree.nil{} Gc.Tree.cell{_, _, _} g:
      match g:
    case Gc.Tree.con{_, _} Gc.Tree.nil{} g:
      match g:
    case Gc.Tree.con{_, _} Gc.Tree.leaf{_} g:
      match g:
    case Gc.Tree.con{_, _} Gc.Tree.cell{_, _, _} g:
      match g:
    case Gc.Tree.leaf{_} Gc.Tree.nil{} g:
      match g:
    case Gc.Tree.leaf{_} Gc.Tree.con{_, _} g:
      match g:
    case Gc.Tree.leaf{_} Gc.Tree.cell{_, _, _} g:
      match g:
    case Gc.Tree.cell{_, _, _} Gc.Tree.nil{} _:
      {==}
    case Gc.Tree.cell{_, _, _} Gc.Tree.con{_, _} g:
      match g:

def list.lists(zs: Gc.Tree, +m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +a: Nat, h: Sh.Sees.list(zs, m, new, old, ks, a)) -> H.Lists(zs):
  match zs h:
    case Gc.Tree.nil{} _:
      Unit{}
    case Gc.Tree.con{+z, +rest} Tuple{_, b}:
      list.lists(rest, m, new, old, ks, 1n+a, b)
    case Gc.Tree.leaf{+v} no:
      Empty.absurd(H.Lists(Gc.Tree.leaf{v}), no)
    case Gc.Tree.cell{+t, +d, +xs} no:
      Empty.absurd(H.Lists(Gc.Tree.cell{t, d, xs}), no)

# Both lists in one
# -----------------

def first(-X: Data, -Y: Data, -Z: Data, x: X, h: Gc.And(Y, Z)) -> Gc.And(Gc.And(X, Y), Z):
  (y, z) = h
  ((x, y), z)

def split(xs: Gc.Tree, ys: Gc.Tree, +zs: Gc.Tree, +vs: Gc.Tree, +ds: Blks(), +es: Blks(), a: H.Lists(xs), b: H.Lists(ys), c: {Gc.Tree.count(ys) == Gc.Tree.count(xs) : Nat}, h: Ke.Sims(Li.Tree.app(xs, zs), Li.Tree.app(ys, vs), ds, es)) ->
  Gc.And(Ke.Sims(xs, ys, ds, es), Ke.Sims(zs, vs, ds, es)):
  match xs ys a b c h:
    case Gc.Tree.nil{} Gc.Tree.nil{} _ _ _ h0:
      (Unit{}, h0)
    case Gc.Tree.con{+x, +rest} Gc.Tree.con{+y, +more} a0 b0 c0 Tuple{h1, h2}:
      first(Ke.Sims(x, y, ds, es), Ke.Sims(rest, more, ds, es), Ke.Sims(zs, vs, ds, es), h1, split(rest, more, zs, vs, ds, es, a0, b0, K.succ.inj(Gc.Tree.count(more), Gc.Tree.count(rest), c0), h2))
    case Gc.Tree.nil{} Gc.Tree.con{+y, +more} _ _ c0 _:
      K.zero.succ(Gc.And(Ke.Sims(Gc.Tree.nil{}, Gc.Tree.con{y, more}, ds, es), Ke.Sims(zs, vs, ds, es)), Gc.Tree.count(more), Equal.sym(Nat, 1n+Gc.Tree.count(more), 0n, c0))
    case Gc.Tree.con{+x, +rest} Gc.Tree.nil{} _ _ c0 _:
      K.zero.succ(Gc.And(Ke.Sims(Gc.Tree.con{x, rest}, Gc.Tree.nil{}, ds, es), Ke.Sims(zs, vs, ds, es)), Gc.Tree.count(rest), c0)
    case Gc.Tree.leaf{+v} +y no _ _ _:
      Empty.absurd(Gc.And(Ke.Sims(Gc.Tree.leaf{v}, y, ds, es), Ke.Sims(zs, vs, ds, es)), no)
    case Gc.Tree.cell{+t, +d, +js} +y no _ _ _:
      Empty.absurd(Gc.And(Ke.Sims(Gc.Tree.cell{t, d, js}, y, ds, es), Ke.Sims(zs, vs, ds, es)), no)
    case Gc.Tree.nil{} Gc.Tree.leaf{+v} _ no _ _:
      Empty.absurd(Gc.And(Ke.Sims(Gc.Tree.nil{}, Gc.Tree.leaf{v}, ds, es), Ke.Sims(zs, vs, ds, es)), no)
    case Gc.Tree.nil{} Gc.Tree.cell{+t, +d, +js} _ no _ _:
      Empty.absurd(Gc.And(Ke.Sims(Gc.Tree.nil{}, Gc.Tree.cell{t, d, js}, ds, es), Ke.Sims(zs, vs, ds, es)), no)
    case Gc.Tree.con{+x, +rest} Gc.Tree.leaf{+v} _ no _ _:
      Empty.absurd(Gc.And(Ke.Sims(Gc.Tree.con{x, rest}, Gc.Tree.leaf{v}, ds, es), Ke.Sims(zs, vs, ds, es)), no)
    case Gc.Tree.con{+x, +rest} Gc.Tree.cell{+t, +d, +js} _ no _ _:
      Empty.absurd(Gc.And(Ke.Sims(Gc.Tree.con{x, rest}, Gc.Tree.cell{t, d, js}, ds, es), Ke.Sims(zs, vs, ds, es)), no)

def sims.count(xs: Gc.Tree, ys: Gc.Tree, +ds: Blks(), +es: Blks(), a: H.Lists(xs), h: Ke.Sims(xs, ys, ds, es)) -> {Gc.Tree.count(ys) == Gc.Tree.count(xs) : Nat}:
  match xs ys a h:
    case Gc.Tree.nil{} Gc.Tree.nil{} _ _:
      {==}
    case Gc.Tree.con{+x, +rest} Gc.Tree.con{+y, +more} a0 Tuple{_, h2}:
      Equal.cong(Nat, Nat, n => 1n+n, Gc.Tree.count(more), Gc.Tree.count(rest), sims.count(rest, more, ds, es, a0, h2))
    case Gc.Tree.leaf{+v} +y no _:
      Empty.absurd({Gc.Tree.count(y) == Gc.Tree.count(Gc.Tree.leaf{v}) : Nat}, no)
    case Gc.Tree.cell{+t, +d, +js} +y no _:
      Empty.absurd({Gc.Tree.count(y) == Gc.Tree.count(Gc.Tree.cell{t, d, js}) : Nat}, no)
    case Gc.Tree.nil{} Gc.Tree.con{+y, +more} _ no:
      Empty.absurd({Gc.Tree.count(Gc.Tree.con{y, more}) == 0n : Nat}, no)
    case Gc.Tree.nil{} Gc.Tree.leaf{+v} _ no:
      Empty.absurd({Gc.Tree.count(Gc.Tree.leaf{v}) == 0n : Nat}, no)
    case Gc.Tree.nil{} Gc.Tree.cell{+t, +d, +js} _ no:
      Empty.absurd({Gc.Tree.count(Gc.Tree.cell{t, d, js}) == 0n : Nat}, no)
    case Gc.Tree.con{+x, +rest} Gc.Tree.nil{} _ no:
      Empty.absurd({0n == Gc.Tree.count(Gc.Tree.con{x, rest}) : Nat}, no)
    case Gc.Tree.con{+x, +rest} Gc.Tree.leaf{+v} _ no:
      Empty.absurd({Gc.Tree.count(Gc.Tree.leaf{v}) == Gc.Tree.count(Gc.Tree.con{x, rest}) : Nat}, no)
    case Gc.Tree.con{+x, +rest} Gc.Tree.cell{+t, +d, +js} _ no:
      Empty.absurd({Gc.Tree.count(Gc.Tree.cell{t, d, js}) == Gc.Tree.count(Gc.Tree.con{x, rest}) : Nat}, no)

# the function gets as many words as it had
def went.length(xs: Gc.Tree, +ss: Gw.Steps(), +m: Words(), ws: Words(), +n: Words(), vs: Words(), h: Lc.Went.all(xs, ss, m, ws, n, vs)) -> {Nv.Wds.length(vs) == Nv.Wds.length(ws) : Nat}:
  match xs ws vs h:
    case Gc.Tree.nil{} Nil{} Nil{} _:
      {==}
    case Gc.Tree.con{+x, +rest} Con{+w, +more} Con{+v, +moved} Tuple{_, b}:
      Equal.cong(Nat, Nat, k => 1n+k, Nv.Wds.length(moved), Nv.Wds.length(more), went.length(rest, ss, m, more, n, moved, b))
    case Gc.Tree.nil{} Nil{} Con{+v, +moved} no:
      Empty.absurd({Nv.Wds.length(Con{v, moved}) == Nv.Wds.length(Nil{}) : Nat}, no)
    case Gc.Tree.nil{} Con{+w, +more} +vs0 no:
      Empty.absurd({Nv.Wds.length(vs0) == Nv.Wds.length(Con{w, more}) : Nat}, no)
    case Gc.Tree.con{+x, +rest} Nil{} +vs0 no:
      Empty.absurd({Nv.Wds.length(vs0) == Nv.Wds.length(Nil{}) : Nat}, no)
    case Gc.Tree.con{+x, +rest} Con{+w, +more} Nil{} no:
      Empty.absurd({Nv.Wds.length(Nil{}) == Nv.Wds.length(Con{w, more}) : Nat}, no)
    case Gc.Tree.leaf{+u} +ws0 +vs0 no:
      Empty.absurd({Nv.Wds.length(vs0) == Nv.Wds.length(ws0) : Nat}, no)
    case Gc.Tree.cell{+t, +d, +js} +ws0 +vs0 no:
      Empty.absurd({Nv.Wds.length(vs0) == Nv.Wds.length(ws0) : Nat}, no)
