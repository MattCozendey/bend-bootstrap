# selection: words that hold no frame
# ===================================
#
# Rt.run writes the bottom frame at the beginning of a turn. A tree without a frame has its
# words in the cells of the heap, so its word holds it still. The trees of values are such trees.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_keep.bend as Hk
import ../../Runtime/proofs/arr_spec.bend as A
import ../../Runtime/proofs/arr_hold.bend as Ah
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./turn_spec.bend as Ts

# Values
# ------

# the tree x has no frame
def Free(x: Gc.Tree) -> Data:
  Ss.T(Ts.Tree.is_free(x))

def free.two(+x: Gc.Tree, +y: Gc.Tree, hx: Free(x), hy: Free(y)) -> Free(Re.Pair.trees(x, y)):
  K.and.i(Ts.Tree.is_free(x), Bool.and(Ts.Tree.is_free(y), True{}), hx, K.and.i(Ts.Tree.is_free(y), True{}, hy, {==}))

def free.list(b: Fl.Val, +x: Gc.Tree, +y: Gc.Tree, hx: Free(x), hy: Free(y)) -> Free(Re.List.tree(b, x, y)):
  match b:
    case Fl.Val.nil{}:
      hx
    case Fl.Val.lab{_}:
      free.two(x, y, hx, hy)
    case Fl.Val.rfl{}:
      free.two(x, y, hx, hy)
    case Fl.Val.opq{}:
      free.two(x, y, hx, hy)
    case Fl.Val.tup{_, _, _}:
      free.two(x, y, hx, hy)
    case Fl.Val.ctor{_, _}:
      free.two(x, y, hx, hy)
    case Fl.Val.nat{_}:
      free.two(x, y, hx, hy)
    case Fl.Val.u32{_}:
      free.two(x, y, hx, hy)
    case Fl.Val.word{_, _}:
      free.two(x, y, hx, hy)
    case Fl.Val.odd{_}:
      free.two(x, y, hx, hy)
    case Fl.Val.fun{_, _}:
      free.two(x, y, hx, hy)
    case Fl.Val.exp{_, _}:
      free.two(x, y, hx, hy)
    case Fl.Val.con{_, _}:
      free.two(x, y, hx, hy)

def free.ctor(n: Nat, +k: List<&2, Word(8n)>, +d: Bool, +xs: Gc.Tree, h: Free(xs)) -> Free(Re.Ctor.tree(n, k, d, xs)):
  match n:
    case 0n:
      {==}
    case 1n+_:
      h

def free.fun(n: Nat, +w: Nt.Wd, +f: Nt.Fn, +xs: Gc.Tree, h: Free(xs)) -> Free(Re.Held.tree(n, w, Nt.Cell.fun{}, f, xs)):
  match n:
    case 0n:
      {==}
    case 1n+_:
      h

def free.exp(n: Nat, +w: Nt.Wd, +f: Nt.Fn, +xs: Gc.Tree, h: Free(xs)) -> Free(Re.Held.tree(n, w, Nt.Cell.exp{}, f, xs)):
  match n:
    case 0n:
      {==}
    case 1n+_:
      h

# LAW: no cell of the tree of a value is a frame
def free(v: Fl.Val, +in: Bool) -> Free(Re.Val.tree(v, in)):
  match v in:
    case Fl.Val.con{+a, +b} True{}:
      K.and.i(Ts.Tree.is_free(Re.Val.tree(a, False{})), Ts.Tree.is_free(Re.Val.tree(b, True{})), free(a, False{}), free(b, True{}))
    case Fl.Val.nil{} True{}:
      {==}
    case Fl.Val.con{+a, +b} False{}:
      free.list(b, Re.Val.tree(a, False{}), Re.Val.tree(b, False{}), free(a, False{}), free(b, False{}))
    case Fl.Val.nil{} False{}:
      {==}
    case Fl.Val.tup{_, +a, +b} +in0:
      free.two(Re.Val.tree(a, False{}), Re.Val.tree(b, False{}), free(a, False{}), free(b, False{}))
    case Fl.Val.ctor{+k, +vs} +in0:
      free.ctor(Fl.Val.length(vs), k, Fl.Val.is_data(Fl.Val.ctor{k, vs}), Re.Val.tree(vs, True{}), free(vs, True{}))
    case Fl.Val.fun{+f, +vs} +in0:
      free.fun(Fl.Val.length(vs), Nt.Wd.fun{f}, f, Re.Val.tree(vs, True{}), free(vs, True{}))
    case Fl.Val.exp{+f, +vs} +in0:
      free.exp(Fl.Val.length(vs), Nt.Wd.exp{f}, f, Re.Val.tree(vs, True{}), free(vs, True{}))
    case Fl.Val.lab{_} _:
      {==}
    case Fl.Val.rfl{} _:
      {==}
    case Fl.Val.opq{} _:
      {==}
    case Fl.Val.nat{_} _:
      {==}
    case Fl.Val.u32{_} _:
      {==}
    case Fl.Val.word{_, _} _:
      {==}
    case Fl.Val.odd{_} _:
      {==}

# Words that stay
# ---------------

# the cells new and old have the same words in m and in n
def Stay(+new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>) -> Data:
  Gc.And(Hp.Spots.same(new, m, n), Hp.Spots.same(old, m, n))

# the words of a cell stay when its list does
def Kept(+xs: Gc.Tree, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>) -> Type:
  @+new: List<&2, Gc.Spot> -> @+old: List<&2, Gc.Spot> -> Stay(new, old, m, n) -> @+a: Nat -> Hk.Same(xs, m, n, Gc.At.list{a}) -> Gc.Holds.list(xs, m, new, old, a) -> Gc.Holds.list(xs, n, new, old, a)

def cell.free(t: Nt.Cell, -d: Bool, -xs: Gc.Tree, h: Free(Gc.Tree.cell{t, d, xs})) -> Free(xs):
  match t:
    case Nt.Cell.ctor{_, _}:
      h
    case Nt.Cell.pair{_}:
      h
    case Nt.Cell.con{}:
      h
    case Nt.Cell.fun{}:
      h
    case Nt.Cell.exp{}:
      h
    case Nt.Cell.frame{}:
      K.ff(Free(xs), h)

def cell.stays(+t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, stay: Stay(new, old, m, n), +w: Nt.Wd, no: Free(Gc.Tree.cell{t, d, xs}),
  c: Hp.Ex(Nat, a => Hp.Ex(Bool, o => Gc.And({w == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, Hk.Cell.in(t, xs, m, new, old, a)))), ih: Kept(xs, m, n)) -> Gc.Holds(Gc.Tree.cell{t, d, xs}, n, new, old, w):
  (+sn, +so) = stay
  (+a, (+o, (e, (+size, (+some, wh))))) = c
  match wh:
    case Inl{(+has, kids)}:
      +k = Gc.Tree.count(xs)
      +same = Hk.same.at(new, m, n, a, k, sn, has)
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : Gc.Holds(Gc.Tree.cell{t, d, xs}, n, new, old, _)
      Hk.cell.out(t, d, xs, n, new, old, a, o, (Hk.size.keep(t, k, m, n, a, some, same, size), (some, Inl{(has, ih(new, old, (sn, so), a, same, kids))})))
    case Inr{Inl{(+has, kids)}}:
      +k = Gc.Tree.count(xs)
      +same = Hk.same.at(old, m, n, a, k, so, has)
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : Gc.Holds(Gc.Tree.cell{t, d, xs}, n, new, old, _)
      Hk.cell.out(t, d, xs, n, new, old, a, o, (Hk.size.keep(t, k, m, n, a, some, same, size), (some, Inr{Inl{(has, ih(Nil{}, Gc.Spots.gen(old, a), (Unit{}, Hk.same.gen(old, a, m, n, so)), a, same, kids))}})))
    case Inr{Inr{(f, _)}}:
      K.ff(Gc.Holds(Gc.Tree.cell{t, d, xs}, n, new, old, w), (%f : Free(Gc.Tree.cell{_, d, xs}); no : Free(Gc.Tree.cell{Nt.Cell.frame{}, d, xs})))

def stays.at(x: Gc.Tree, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +stay: Stay(new, old, m, n), +no: Free(x), p: Gc.At, same: Hk.Same(x, m, n, p), h: Gc.Holds.at(x, m, new, old, p)) -> Gc.Holds.at(x, n, new, old, p):
  match x p:
    case Gc.Tree.leaf{_} Gc.At.word{_}:
      h
    case Gc.Tree.leaf{_} Gc.At.list{_}:
      match h:
    case Gc.Tree.cell{+t, +d, +xs} Gc.At.word{+w}:
      cell.stays(t, d, xs, new, old, m, n, stay, w, no, Hk.cell.inv(t, d, xs, m, new, old, w, h), +new0 => +old0 => s0 => +a => e0 => h0 => stays.at(xs, new0, old0, m, n, s0, cell.free(t, d, xs, no), Gc.At.list{a}, e0, h0))
    case Gc.Tree.cell{_, _, _} Gc.At.list{_}:
      match h:
    case Gc.Tree.nil{} Gc.At.word{_}:
      match h:
    case Gc.Tree.nil{} Gc.At.list{_}:
      Unit{}
    case Gc.Tree.con{_, _} Gc.At.word{_}:
      match h:
    case Gc.Tree.con{+z, +xs} Gc.At.list{+a}:
      (hz, ht) = h
      +k = Gc.Tree.count(xs)
      +s = same
      ((%Equal.sym(Nt.Wd, Nt.Mem.get(n, a), Nt.Mem.get(m, a), Hk.words.first(1n+k, m, n, a, K.le.of_zero(k), s)) : Gc.Holds(z, n, new, old, _);
        stays.at(z, new, old, m, n, stay, K.and.l(Ts.Tree.is_free(z), Ts.Tree.is_free(xs), no), Gc.At.word{Nt.Mem.get(m, a)}, Unit{}, hz) : Gc.Holds(z, n, new, old, Nt.Mem.get(n, a))),
        stays.at(xs, new, old, m, n, stay, K.and.r(Ts.Tree.is_free(z), Ts.Tree.is_free(xs), no), Gc.At.list{1n+a}, Hk.words.rest(k, m, n, a, s), ht))

def cell.other(t: Nt.Cell, -d: Bool, -e: Bool, -xs: Gc.Tree, -ys: Gc.Tree, f: Free(xs) -> Free(ys), h: Free(Gc.Tree.cell{t, d, xs})) -> Free(Gc.Tree.cell{t, e, ys}):
  match t:
    case Nt.Cell.ctor{_, _}:
      f(h)
    case Nt.Cell.pair{_}:
      f(h)
    case Nt.Cell.con{}:
      f(h)
    case Nt.Cell.fun{}:
      f(h)
    case Nt.Cell.exp{}:
      f(h)
    case Nt.Cell.frame{}:
      K.ff(Free(Gc.Tree.cell{Nt.Cell.frame{}, e, ys}), h)

# a tree with a flat array in the place of a cell has no frame either
def rep.free(+ds: List<&2, A.Blk>, x: Gc.Tree, y: Gc.Tree, h: Free(x), r: A.Rep(ds, x, y)) -> Free(y):
  match x y:
    case _ Gc.Tree.leaf{_}:
      {==}
    case _ Gc.Tree.nil{}:
      {==}
    case Gc.Tree.con{+z, +xs} Gc.Tree.con{+w, +ys}:
      (r1, r2) = r
      +no = {h : Free(Gc.Tree.con{z, xs})}
      K.and.i(Ts.Tree.is_free(w), Ts.Tree.is_free(ys), rep.free(ds, z, w, K.and.l(Ts.Tree.is_free(z), Ts.Tree.is_free(xs), no), r1), rep.free(ds, xs, ys, K.and.r(Ts.Tree.is_free(z), Ts.Tree.is_free(xs), no), r2))
    case Gc.Tree.leaf{_} Gc.Tree.con{_, _}:
      match r:
    case Gc.Tree.cell{_, _, _} Gc.Tree.con{_, _}:
      match r:
    case Gc.Tree.nil{} Gc.Tree.con{_, _}:
      match r:
    case Gc.Tree.cell{+t, +d, +xs} Gc.Tree.cell{+u, +e, +ys}:
      (a, (_, r2)) = r
      %a : Free(Gc.Tree.cell{_, e, ys})
      cell.other(t, d, e, xs, ys, no => rep.free(ds, xs, ys, no, r2), h)
    case Gc.Tree.leaf{_} Gc.Tree.cell{_, _, _}:
      match r:
    case Gc.Tree.con{_, _} Gc.Tree.cell{_, _, _}:
      match r:
    case Gc.Tree.nil{} Gc.Tree.cell{_, _, _}:
      match r:

# LAW: a word holds a tree without a frame still when the words of the cells stay, and so do the
# flat arrays
def stays(+x: Gc.Tree, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +m: List<&2, Nt.Wd>, +n: List<&2, Nt.Wd>, +stay: Stay(new, old, m, n), +flat: {Nt.Mem.get(n, Nt.Flat.at()) == Nt.Mem.get(m, Nt.Flat.at()) : Nt.Wd}, +no: Free(x), +w: Nt.Wd, h: Ah.Holds(x, m, new, old, w)) -> Ah.Holds(x, n, new, old, w):
  match h:
    case Inl{p}:
      Inl{stays.at(x, new, old, m, n, stay, no, Gc.At.word{w}, Unit{}, p)}
    case Inr{Tuple{+ds, Tuple{dir, Tuple{+y, Tuple{+r, p}}}}}:
      Inr{(ds, (Ah.dir.of.move(m, n, ds, flat, dir), (y, (r, stays.at(y, new, old, m, n, stay, rep.free(ds, x, y, no, r), Gc.At.word{w}, Unit{}, p)))))}
