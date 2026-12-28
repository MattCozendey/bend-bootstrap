# selection: the fields of a cell that goes in an array
# =====================================================
#
# A cell of the heap has its fields in the memory, one after the other. A row of an array has
# the same ones, so it stands for the same tree.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_lin.bend as L
import ../../Runtime/proofs/gc_write.bend as Wr
import ../../Runtime/proofs/gc_new.bend as Gn
import ../../Runtime/proofs/gc_grow.bend as Gr
import ../../Runtime/proofs/gc_input.bend as Gi
import ../../Runtime/proofs/gc_major.bend as Mj
import ../../Runtime/proofs/gc_cells.bend as Ce
import ../../Runtime/proofs/gc_fits.bend as Ft
import ../../Runtime/proofs/gc_list.bend as Gl
import ../../Runtime/proofs/gc_size.bend as Gs
import ../../Runtime/proofs/arr_spec.bend as A
import ../../Runtime/proofs/arr_row.bend as Aw
import ../../Runtime/proofs/arr_shape.bend as Ash
import ../../Runtime/proofs/arr_hold.bend as Ah
import ./rel.bend as Re
import ./sim_spec.bend as Ss
import ./sim_node.bend as Nd
import ./sim_make.bend as Sm

# Words
# -----

def Is.ptr(+w: Nt.Wd) -> Data:
  Hp.Ex(Nt.Cell, t => Hp.Ex(Bool, d => Hp.Ex(Nat, p => Hp.Ex(Bool, u => {w == Nt.Wd.ptr{t, d, p, u} : Nt.Wd}))))

# the word w holds a tree that stands for x
def Says(+ds: List<&2, A.Blk>, +x: Gc.Tree, +w: Nt.Wd) -> Data:
  Gc.Alt(Gc.And(A.Rep(ds, x, Gc.Tree.leaf{w}), {Gc.Wd.is_plain(w) == True{} : Bool}), Is.ptr(w))

def Says.all(+ds: List<&2, A.Blk>, xs: Gc.Tree, ws: List<&2, Nt.Wd>) -> Data:
  match xs ws:
    case Gc.Tree.nil{} Nil{}:
      Unit
    case Gc.Tree.con{+x, rest} Con{+w, more}:
      Gc.And(Says(ds, x, w), Says.all(ds, rest, more))
    case _ _:
      Empty

def says.leaf(+ds: List<&2, A.Blk>, +x: Gc.Tree, +v: Nt.Wd, +w: Nt.Wd, r: A.Rep(ds, x, Gc.Tree.leaf{v}), h: Gc.And({v == w : Nt.Wd}, {Gc.Wd.is_plain(w) == True{} : Bool})) -> Says(ds, x, w):
  (e, p) = h
  Inl{((%e : A.Rep(ds, x, Gc.Tree.leaf{_}); r), p)}

def says.cell(-ds: List<&2, A.Blk>, -x: Gc.Tree, +w: Nt.Wd, +t: Nt.Cell, +d: Bool, h: Hp.Ex(Nat, a => Hp.Ex(Bool, u => {w == Nt.Wd.ptr{t, d, a, u} : Nt.Wd}))) -> Says(ds, x, w):
  (+a, (+u, e)) = h
  Inr{(t, (d, (a, (u, e))))}

def says(+ds: List<&2, A.Blk>, +x: Gc.Tree, y: Gc.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +w: Nt.Wd, r: A.Rep(ds, x, y), h: Gc.Holds(y, m, new, old, w)) -> Says(ds, x, w):
  match y r h:
    case Gc.Tree.leaf{+v} r0 h0:
      says.leaf(ds, x, v, w, r0, h0)
    case Gc.Tree.cell{+t, +d, +xs} _ +h0:
      says.cell(ds, x, w, t, d, Ah.ptr.of(t, d, xs, m, new, old, w, h0))
    case Gc.Tree.nil{} _ h0:
      Empty.absurd(Says(ds, x, w), h0)
    case Gc.Tree.con{+a, +b} _ h0:
      Empty.absurd(Says(ds, x, w), h0)

def says.list(+ds: List<&2, A.Blk>, xs: Gc.Tree, ys: Gc.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +a: Nat, r: A.Rep(ds, xs, ys), h: Gc.Holds.list(ys, m, new, old, a)) -> Says.all(ds, xs, Hp.Mem.words(Gc.Tree.count(ys), m, a)):
  match xs ys r h:
    case Gc.Tree.nil{} Gc.Tree.nil{} _ _:
      Unit{}
    case Gc.Tree.con{+x, +xs1} Gc.Tree.con{+y, +ys1} Tuple{r1, r2} Tuple{h1, h2}:
      (says(ds, x, y, m, new, old, Nt.Mem.get(m, a), r1, h1), says.list(ds, xs1, ys1, m, new, old, 1n+a, r2, h2))
    case Gc.Tree.nil{} Gc.Tree.con{+u2, +v2} r0 _:
      Empty.absurd(Says.all(ds, Gc.Tree.nil{}, Hp.Mem.words(Gc.Tree.count(Gc.Tree.con{u2, v2}), m, a)), r0)
    case Gc.Tree.nil{} Gc.Tree.leaf{+u2} _ h0:
      Empty.absurd(Says.all(ds, Gc.Tree.nil{}, Hp.Mem.words(Gc.Tree.count(Gc.Tree.leaf{u2}), m, a)), h0)
    case Gc.Tree.nil{} Gc.Tree.cell{+u2, +v2, +z2} _ h0:
      Empty.absurd(Says.all(ds, Gc.Tree.nil{}, Hp.Mem.words(Gc.Tree.count(Gc.Tree.cell{u2, v2, z2}), m, a)), h0)
    case Gc.Tree.con{+u1, +v1} Gc.Tree.nil{} r0 _:
      Empty.absurd(Says.all(ds, Gc.Tree.con{u1, v1}, Hp.Mem.words(Gc.Tree.count(Gc.Tree.nil{}), m, a)), r0)
    case Gc.Tree.con{+u1, +v1} Gc.Tree.leaf{+u2} _ h0:
      Empty.absurd(Says.all(ds, Gc.Tree.con{u1, v1}, Hp.Mem.words(Gc.Tree.count(Gc.Tree.leaf{u2}), m, a)), h0)
    case Gc.Tree.con{+u1, +v1} Gc.Tree.cell{+u2, +v2, +z2} _ h0:
      Empty.absurd(Says.all(ds, Gc.Tree.con{u1, v1}, Hp.Mem.words(Gc.Tree.count(Gc.Tree.cell{u2, v2, z2}), m, a)), h0)
    case Gc.Tree.leaf{+u1} Gc.Tree.nil{} r0 _:
      Empty.absurd(Says.all(ds, Gc.Tree.leaf{u1}, Hp.Mem.words(Gc.Tree.count(Gc.Tree.nil{}), m, a)), r0)
    case Gc.Tree.leaf{+u1} Gc.Tree.con{+u2, +v2} r0 _:
      Empty.absurd(Says.all(ds, Gc.Tree.leaf{u1}, Hp.Mem.words(Gc.Tree.count(Gc.Tree.con{u2, v2}), m, a)), r0)
    case Gc.Tree.leaf{+u1} Gc.Tree.leaf{+u2} _ h0:
      Empty.absurd(Says.all(ds, Gc.Tree.leaf{u1}, Hp.Mem.words(Gc.Tree.count(Gc.Tree.leaf{u2}), m, a)), h0)
    case Gc.Tree.leaf{+u1} Gc.Tree.cell{+u2, +v2, +z2} _ h0:
      Empty.absurd(Says.all(ds, Gc.Tree.leaf{u1}, Hp.Mem.words(Gc.Tree.count(Gc.Tree.cell{u2, v2, z2}), m, a)), h0)
    case Gc.Tree.cell{+u1, +v1, +z1} Gc.Tree.nil{} r0 _:
      Empty.absurd(Says.all(ds, Gc.Tree.cell{u1, v1, z1}, Hp.Mem.words(Gc.Tree.count(Gc.Tree.nil{}), m, a)), r0)
    case Gc.Tree.cell{+u1, +v1, +z1} Gc.Tree.con{+u2, +v2} r0 _:
      Empty.absurd(Says.all(ds, Gc.Tree.cell{u1, v1, z1}, Hp.Mem.words(Gc.Tree.count(Gc.Tree.con{u2, v2}), m, a)), r0)
    case Gc.Tree.cell{+u1, +v1, +z1} Gc.Tree.leaf{+u2} _ h0:
      Empty.absurd(Says.all(ds, Gc.Tree.cell{u1, v1, z1}, Hp.Mem.words(Gc.Tree.count(Gc.Tree.leaf{u2}), m, a)), h0)
    case Gc.Tree.cell{+u1, +v1, +z1} Gc.Tree.cell{+u2, +v2, +z2} _ h0:
      Empty.absurd(Says.all(ds, Gc.Tree.cell{u1, v1, z1}, Hp.Mem.words(Gc.Tree.count(Gc.Tree.cell{u2, v2, z2}), m, a)), h0)

# Scalars
# -------

def ptr.scalar(+t: Nt.Cell, d: Bool, +a: Nat, +o: Bool, s: {A.Wd.is_scalar(Nt.Wd.ptr{t, d, a, o}) == True{} : Bool}) -> {False{} == True{} : Bool}:
  match d s:
    case True{} e:
      e
    case False{} e:
      e

def no.scalar(-G: Data, +w: Nt.Wd, h: Is.ptr(w), +s: {A.Wd.is_scalar(w) == True{} : Bool}) -> G:
  (+t, (+d, (+a, (+o, e)))) = h
  K.ff(G, ptr.scalar(t, d, a, o, (%e : {A.Wd.is_scalar(_) == True{} : Bool}; s)))

# a scalar stands for no more than itself
def leaf.of(+ds: List<&2, A.Blk>, x: Gc.Tree, w: Nt.Wd, s: {A.Wd.is_scalar(w) == True{} : Bool}, r: A.Rep(ds, x, Gc.Tree.leaf{w})) -> {x == Gc.Tree.leaf{w} : Gc.Tree}:
  match x w s r:
    case Gc.Tree.leaf{+v} +w0 _ e:
      Equal.cong(Nt.Wd, Gc.Tree, u => Gc.Tree.leaf{u}, v, w0, e)
    case Gc.Tree.nil{} +w0 _ e:
      Empty.absurd({Gc.Tree.nil{} == Gc.Tree.leaf{w0} : Gc.Tree}, e)
    case Gc.Tree.con{+y, +ys} +w0 _ e:
      Empty.absurd({Gc.Tree.con{y, ys} == Gc.Tree.leaf{w0} : Gc.Tree}, e)
    case Gc.Tree.cell{+t, +d, +xs} Nt.Wd.arr{+a, +b, +c, +uw1783} s0 _:
      K.ff({Gc.Tree.cell{t, d, xs} == Gc.Tree.leaf{Nt.Wd.arr{a, b, c, uw1783}} : Gc.Tree}, K.and.r(Nt.Nat.fits8(a), False{}, s0))
    case Gc.Tree.cell{+t, +d, +xs} Nt.Wd.ptr{+p0, +p1, +p2, +uw1784} _ e0:
      Empty.absurd({Gc.Tree.cell{t, d, xs} == Gc.Tree.leaf{Nt.Wd.ptr{p0, p1, p2, uw1784}} : Gc.Tree}, e0)
    case Gc.Tree.cell{+t, +d, +xs} Nt.Wd.ctor{+a} _ e0:
      Empty.absurd({Gc.Tree.cell{t, d, xs} == Gc.Tree.leaf{Nt.Wd.ctor{a}} : Gc.Tree}, e0)
    case Gc.Tree.cell{+t, +d, +xs} Nt.Wd.odd{+a} _ e0:
      Empty.absurd({Gc.Tree.cell{t, d, xs} == Gc.Tree.leaf{Nt.Wd.odd{a}} : Gc.Tree}, e0)
    case Gc.Tree.cell{+t, +d, +xs} Nt.Wd.lab{+a} _ e0:
      Empty.absurd({Gc.Tree.cell{t, d, xs} == Gc.Tree.leaf{Nt.Wd.lab{a}} : Gc.Tree}, e0)
    case Gc.Tree.cell{+t, +d, +xs} Nt.Wd.rfl{} _ e0:
      Empty.absurd({Gc.Tree.cell{t, d, xs} == Gc.Tree.leaf{Nt.Wd.rfl{}} : Gc.Tree}, e0)
    case Gc.Tree.cell{+t, +d, +xs} Nt.Wd.opq{} _ e0:
      Empty.absurd({Gc.Tree.cell{t, d, xs} == Gc.Tree.leaf{Nt.Wd.opq{}} : Gc.Tree}, e0)
    case Gc.Tree.cell{+t, +d, +xs} Nt.Wd.nil{} _ e0:
      Empty.absurd({Gc.Tree.cell{t, d, xs} == Gc.Tree.leaf{Nt.Wd.nil{}} : Gc.Tree}, e0)
    case Gc.Tree.cell{+t, +d, +xs} Nt.Wd.nat{+a} _ e0:
      Empty.absurd({Gc.Tree.cell{t, d, xs} == Gc.Tree.leaf{Nt.Wd.nat{a}} : Gc.Tree}, e0)
    case Gc.Tree.cell{+t, +d, +xs} Nt.Wd.word{+a, +b} _ e0:
      Empty.absurd({Gc.Tree.cell{t, d, xs} == Gc.Tree.leaf{Nt.Wd.word{a, b}} : Gc.Tree}, e0)
    case Gc.Tree.cell{+t, +d, +xs} Nt.Wd.u32{+a} _ e0:
      Empty.absurd({Gc.Tree.cell{t, d, xs} == Gc.Tree.leaf{Nt.Wd.u32{a}} : Gc.Tree}, e0)
    case Gc.Tree.cell{+t, +d, +xs} Nt.Wd.fun{+a} _ e0:
      Empty.absurd({Gc.Tree.cell{t, d, xs} == Gc.Tree.leaf{Nt.Wd.fun{a}} : Gc.Tree}, e0)
    case Gc.Tree.cell{+t, +d, +xs} Nt.Wd.exp{+a} _ e0:
      Empty.absurd({Gc.Tree.cell{t, d, xs} == Gc.Tree.leaf{Nt.Wd.exp{a}} : Gc.Tree}, e0)
    case Gc.Tree.cell{+t, +d, +xs} Nt.Wd.none{} _ e0:
      Empty.absurd({Gc.Tree.cell{t, d, xs} == Gc.Tree.leaf{Nt.Wd.none{}} : Gc.Tree}, e0)
    case Gc.Tree.cell{+t, +d, +xs} Nt.Wd.hdr{+a, +b} _ e0:
      Empty.absurd({Gc.Tree.cell{t, d, xs} == Gc.Tree.leaf{Nt.Wd.hdr{a, b}} : Gc.Tree}, e0)
    case Gc.Tree.cell{+t, +d, +xs} Nt.Wd.fwd{+a} _ e0:
      Empty.absurd({Gc.Tree.cell{t, d, xs} == Gc.Tree.leaf{Nt.Wd.fwd{a}} : Gc.Tree}, e0)
    case Gc.Tree.cell{+t, +d, +xs} Nt.Wd.adr{+a} _ e0:
      Empty.absurd({Gc.Tree.cell{t, d, xs} == Gc.Tree.leaf{Nt.Wd.adr{a}} : Gc.Tree}, e0)
    case Gc.Tree.cell{+t, +d, +xs} Nt.Wd.num{+a} _ e0:
      Empty.absurd({Gc.Tree.cell{t, d, xs} == Gc.Tree.leaf{Nt.Wd.num{a}} : Gc.Tree}, e0)
    case Gc.Tree.cell{+t, +d, +xs} Nt.Wd.flat{+a, +b} _ e0:
      Empty.absurd({Gc.Tree.cell{t, d, xs} == Gc.Tree.leaf{Nt.Wd.flat{a, b}} : Gc.Tree}, e0)
    case Gc.Tree.cell{+t, +d, +xs} Nt.Wd.slot{+a, +b} _ e0:
      Empty.absurd({Gc.Tree.cell{t, d, xs} == Gc.Tree.leaf{Nt.Wd.slot{a, b}} : Gc.Tree}, e0)
    case Gc.Tree.cell{+t, +d, +xs} Nt.Wd.raw{+a} _ e0:
      Empty.absurd({Gc.Tree.cell{t, d, xs} == Gc.Tree.leaf{Nt.Wd.raw{a}} : Gc.Tree}, e0)

def says.scalar(+ds: List<&2, A.Blk>, +x: Gc.Tree, +w: Nt.Wd, +s: {A.Wd.is_scalar(w) == True{} : Bool}, h: Says(ds, x, w)) -> {x == Gc.Tree.leaf{w} : Gc.Tree}:
  match h:
    case Inl{Tuple{r, _}}:
      leaf.of(ds, x, w, s, r)
    case Inr{p}:
      no.scalar({x == Gc.Tree.leaf{w} : Gc.Tree}, w, p, s)

# LAW: a list of scalars stands for no more than its leaves
def says.row(+ds: List<&2, A.Blk>, xs: Gc.Tree, ws: List<&2, Nt.Wd>, h: Says.all(ds, xs, ws), f: A.Row.fine(ws)) -> {xs == A.Row.leaves(ws) : Gc.Tree}:
  match xs ws h f:
    case Gc.Tree.nil{} Nil{} _ _:
      {==}
    case Gc.Tree.con{+x, +rest} Con{+w, +more} Tuple{h1, h2} Tuple{+f1, f2}:
      %Equal.sym(Gc.Tree, x, Gc.Tree.leaf{w}, says.scalar(ds, x, w, f1, h1)) : {Gc.Tree.con{_, rest} == Gc.Tree.con{Gc.Tree.leaf{w}, A.Row.leaves(more)} : Gc.Tree}
      Equal.cong(Gc.Tree, Gc.Tree, z => Gc.Tree.con{Gc.Tree.leaf{w}, z}, rest, A.Row.leaves(more), says.row(ds, rest, more, h2, f2))
    case Gc.Tree.nil{} Con{+w, +more} e _:
      Empty.absurd({Gc.Tree.nil{} == A.Row.leaves(Con{w, more}) : Gc.Tree}, e)
    case Gc.Tree.con{+x, +rest} Nil{} e _:
      Empty.absurd({Gc.Tree.con{x, rest} == A.Row.leaves(Nil{}) : Gc.Tree}, e)
    case Gc.Tree.leaf{+u} +ws0 e _:
      Empty.absurd({Gc.Tree.leaf{u} == A.Row.leaves(ws0) : Gc.Tree}, e)
    case Gc.Tree.cell{+u, +v, +z} +ws0 e _:
      Empty.absurd({Gc.Tree.cell{u, v, z} == A.Row.leaves(ws0) : Gc.Tree}, e)

# Values
# ------

def Wholes(xs: Gc.Tree) -> Data:
  match xs:
    case Gc.Tree.con{x, rest}:
      Gc.And(Ss.T(Nd.Is.whole(x)), Wholes(rest))
    case _:
      Unit

def whole.value(w: Nt.Wd, h: Ss.T(Nd.Wd.is_whole(w))) -> Ash.Value(w):
  match w h:
    case Nt.Wd.arr{+a, +b, +c, +uw1785} _:
      {==}
    case Nt.Wd.ptr{+p0, +p1, +p2, +uw1786} _:
      {==}
    case Nt.Wd.ctor{+a} _:
      {==}
    case Nt.Wd.odd{+a} _:
      {==}
    case Nt.Wd.lab{+a} _:
      {==}
    case Nt.Wd.rfl{} _:
      {==}
    case Nt.Wd.opq{} _:
      {==}
    case Nt.Wd.nil{} _:
      {==}
    case Nt.Wd.nat{+a} _:
      {==}
    case Nt.Wd.word{+a, +b} _:
      {==}
    case Nt.Wd.u32{+a} _:
      {==}
    case Nt.Wd.fun{+a} _:
      {==}
    case Nt.Wd.exp{+a} _:
      {==}
    case Nt.Wd.none{} h0:
      K.ff(Ash.Value(Nt.Wd.none{}), h0)
    case Nt.Wd.hdr{+a, +b} h0:
      K.ff(Ash.Value(Nt.Wd.hdr{a, b}), h0)
    case Nt.Wd.fwd{+a} h0:
      K.ff(Ash.Value(Nt.Wd.fwd{a}), h0)
    case Nt.Wd.adr{+a} h0:
      K.ff(Ash.Value(Nt.Wd.adr{a}), h0)
    case Nt.Wd.num{+a} h0:
      K.ff(Ash.Value(Nt.Wd.num{a}), h0)
    case Nt.Wd.flat{+a, +b} h0:
      K.ff(Ash.Value(Nt.Wd.flat{a, b}), h0)
    case Nt.Wd.slot{+a, +b} h0:
      K.ff(Ash.Value(Nt.Wd.slot{a, b}), h0)
    case Nt.Wd.raw{+a} h0:
      K.ff(Ash.Value(Nt.Wd.raw{a}), h0)

# a tree that stands in the word w and is no head of a cell: w is a value
def rep.value(+ds: List<&2, A.Blk>, x: Gc.Tree, w: Nt.Wd, whole: Ss.T(Nd.Is.whole(x)), r: A.Rep(ds, x, Gc.Tree.leaf{w})) -> Ash.Value(w):
  match x w whole r:
    case Gc.Tree.leaf{+v} +w0 +h0 e:
      whole.value(w0, (%e : Ss.T(Nd.Wd.is_whole(_)); h0))
    case Gc.Tree.nil{} +w0 _ e:
      Empty.absurd(Ash.Value(w0), e)
    case Gc.Tree.con{+y, +ys} +w0 _ e:
      Empty.absurd(Ash.Value(w0), e)
    case Gc.Tree.cell{+t, +d, +xs} Nt.Wd.arr{+a, +b, +c, +uw1787} _ _:
      {==}
    case Gc.Tree.cell{+t, +d, +xs} Nt.Wd.ptr{+p0, +p1, +p2, +uw1788} _ e0:
      Empty.absurd(Ash.Value(Nt.Wd.ptr{p0, p1, p2, uw1788}), e0)
    case Gc.Tree.cell{+t, +d, +xs} Nt.Wd.ctor{+a} _ e0:
      Empty.absurd(Ash.Value(Nt.Wd.ctor{a}), e0)
    case Gc.Tree.cell{+t, +d, +xs} Nt.Wd.odd{+a} _ e0:
      Empty.absurd(Ash.Value(Nt.Wd.odd{a}), e0)
    case Gc.Tree.cell{+t, +d, +xs} Nt.Wd.lab{+a} _ e0:
      Empty.absurd(Ash.Value(Nt.Wd.lab{a}), e0)
    case Gc.Tree.cell{+t, +d, +xs} Nt.Wd.rfl{} _ e0:
      Empty.absurd(Ash.Value(Nt.Wd.rfl{}), e0)
    case Gc.Tree.cell{+t, +d, +xs} Nt.Wd.opq{} _ e0:
      Empty.absurd(Ash.Value(Nt.Wd.opq{}), e0)
    case Gc.Tree.cell{+t, +d, +xs} Nt.Wd.nil{} _ e0:
      Empty.absurd(Ash.Value(Nt.Wd.nil{}), e0)
    case Gc.Tree.cell{+t, +d, +xs} Nt.Wd.nat{+a} _ e0:
      Empty.absurd(Ash.Value(Nt.Wd.nat{a}), e0)
    case Gc.Tree.cell{+t, +d, +xs} Nt.Wd.word{+a, +b} _ e0:
      Empty.absurd(Ash.Value(Nt.Wd.word{a, b}), e0)
    case Gc.Tree.cell{+t, +d, +xs} Nt.Wd.u32{+a} _ e0:
      Empty.absurd(Ash.Value(Nt.Wd.u32{a}), e0)
    case Gc.Tree.cell{+t, +d, +xs} Nt.Wd.fun{+a} _ e0:
      Empty.absurd(Ash.Value(Nt.Wd.fun{a}), e0)
    case Gc.Tree.cell{+t, +d, +xs} Nt.Wd.exp{+a} _ e0:
      Empty.absurd(Ash.Value(Nt.Wd.exp{a}), e0)
    case Gc.Tree.cell{+t, +d, +xs} Nt.Wd.none{} _ e0:
      Empty.absurd(Ash.Value(Nt.Wd.none{}), e0)
    case Gc.Tree.cell{+t, +d, +xs} Nt.Wd.hdr{+a, +b} _ e0:
      Empty.absurd(Ash.Value(Nt.Wd.hdr{a, b}), e0)
    case Gc.Tree.cell{+t, +d, +xs} Nt.Wd.fwd{+a} _ e0:
      Empty.absurd(Ash.Value(Nt.Wd.fwd{a}), e0)
    case Gc.Tree.cell{+t, +d, +xs} Nt.Wd.adr{+a} _ e0:
      Empty.absurd(Ash.Value(Nt.Wd.adr{a}), e0)
    case Gc.Tree.cell{+t, +d, +xs} Nt.Wd.num{+a} _ e0:
      Empty.absurd(Ash.Value(Nt.Wd.num{a}), e0)
    case Gc.Tree.cell{+t, +d, +xs} Nt.Wd.flat{+a, +b} _ e0:
      Empty.absurd(Ash.Value(Nt.Wd.flat{a, b}), e0)
    case Gc.Tree.cell{+t, +d, +xs} Nt.Wd.slot{+a, +b} _ e0:
      Empty.absurd(Ash.Value(Nt.Wd.slot{a, b}), e0)
    case Gc.Tree.cell{+t, +d, +xs} Nt.Wd.raw{+a} _ e0:
      Empty.absurd(Ash.Value(Nt.Wd.raw{a}), e0)

def ptr.value(+w: Nt.Wd, h: Is.ptr(w)) -> Ash.Value(w):
  (+t, (+d, (+a, (+o, e)))) = h
  %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : Ash.Value(_)
  {==}

def says.value(+ds: List<&2, A.Blk>, +x: Gc.Tree, +w: Nt.Wd, whole: Ss.T(Nd.Is.whole(x)), h: Says(ds, x, w)) -> Ash.Value(w):
  match h:
    case Inl{Tuple{r, _}}:
      rep.value(ds, x, w, whole, r)
    case Inr{p}:
      ptr.value(w, p)

def says.values(+ds: List<&2, A.Blk>, xs: Gc.Tree, ws: List<&2, Nt.Wd>, whole: Wholes(xs), h: Says.all(ds, xs, ws)) -> Ash.Values(ws):
  match xs ws whole h:
    case Gc.Tree.nil{} Nil{} _ _:
      Unit{}
    case Gc.Tree.con{+x, +rest} Con{+w, +more} Tuple{h1, h2} Tuple{s1, s2}:
      (says.value(ds, x, w, h1, s1), says.values(ds, rest, more, h2, s2))
    case Gc.Tree.nil{} Con{+w, +more} _ e:
      Empty.absurd(Ash.Values(Con{w, more}), e)
    case Gc.Tree.con{+x, +rest} Nil{} _ e:
      Empty.absurd(Ash.Values(Nil{}), e)
    case Gc.Tree.leaf{+u} +ws0 _ e:
      Empty.absurd(Ash.Values(ws0), e)
    case Gc.Tree.cell{+u, +v, +z} +ws0 _ e:
      Empty.absurd(Ash.Values(ws0), e)

# Cells
# -----

# the n words from a on are in the memory
def cells.in(n: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Gc.Pages.most(), end), +a: Nat, +le: Gc.Le(Nat.add(n, a), end)) -> Aw.Cells(Hp.State.of(m, r, g), Hp.Mem.words(n, m, a), a):
  match n:
    case 0n:
      Unit{}
    case 1n+(+p):
      +lt = {L.lin([a, p, end], L.P{L.C{1n}, L.V{0n}}, L.V{2n}, [L.F{L.P{L.C{1n}, L.P{L.V{1n}, L.V{0n}}}, L.V{2n}}], (le, Unit{}), {==}) : Gc.Le(1n+a, end)}
      ((Ft.below(a, end, c, L.lin([a, end], L.V{0n}, L.V{1n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}], (lt, Unit{}), {==})),
        (%Equal.sym(Bool, Nt.Mem.has(a, Hp.Eng.pages(g)), True{}, Ce.has.end(a, end, Hp.Eng.pages(g), e, lt)) : {Nt.Mem.load.if(_, m, a) == Some{Nt.Mem.get(m, a)} : Maybe<&2, Nt.Wd>}; {==})),
        cells.in(p, m, r, g, end, e, c, 1n+a, (%Equal.sym(Nat, Nat.add(p, 1n+a), 1n+Nat.add(p, a), K.add.succ(p, a)) : Gc.Le(_, end); le)))

# the same words in the same place
def some.inj(+a: Nt.Wd, +b: Nt.Wd, -o: Maybe<&2, Nt.Wd>, e: {o == Some{a} : Maybe<&2, Nt.Wd>}, +f: {o == Some{b} : Maybe<&2, Nt.Wd>}) -> {a == b : Nt.Wd}:
  K.some.inj(Nt.Wd, a, b, (%e : {_ == Some{b} : Maybe<&2, Nt.Wd>}; f))

def cells.same(+s: Nt.State, us: List<&2, Nt.Wd>, ws: List<&2, Nt.Wd>, +a: Nat, +len: {List.length(&2, Nt.Wd, us) == List.length(&2, Nt.Wd, ws) : Nat}, h: Aw.Cells(s, us, a), k: Aw.Cells(s, ws, a)) -> {us == ws : List<&2, Nt.Wd>}:
  match us ws h k:
    case Nil{} Nil{} _ _:
      {==}
    case Con{+u, +us1} Con{+w, +ws1} Tuple{Tuple{_, e}, h1} Tuple{Tuple{_, f}, k1}:
      %some.inj(u, w, Aw.State.at(s, a), e, f) : {Con{u, us1} == Con{_, ws1} : List<&2, Nt.Wd>}
      Equal.cong(List<&2, Nt.Wd>, List<&2, Nt.Wd>, x => Con{u, x}, us1, ws1, cells.same(s, us1, ws1, 1n+a, K.succ.inj(List.length(&2, Nt.Wd, us1), List.length(&2, Nt.Wd, ws1), len), h1, k1))
    case Nil{} Con{+w, +ws1} _ _:
      K.zero.succ({Nil{} == Con{w, ws1} : List<&2, Nt.Wd>}, List.length(&2, Nt.Wd, ws1), len)
    case Con{+u, +us1} Nil{} _ _:
      K.zero.succ({Con{u, us1} == Nil{} : List<&2, Nt.Wd>}, List.length(&2, Nt.Wd, us1), Equal.sym(Nat, 1n+List.length(&2, Nt.Wd, us1), 0n, len))

# where a cell starts, and that it ends in the memory
def Placed(+a: Nat, +n: Nat, +end: Nat) -> Data:
  Gc.And(Gc.Le(2n, a), Gc.Le(Nat.add(n, a), end))

def start.two(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +a: Nat, h: Gc.Le(Rt.Layout.start(y), a)) -> Gc.Le(2n, a):
  K.le.trans(2n, 4n, a, {==}, K.le.trans(4n, Rt.Layout.start(y), a, Mj.fine.start(y, fine), h))

def old.two(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +a: Nat, h: Gc.Le(Rt.Layout.old(y), a)) -> Gc.Le(2n, a):
  start.two(y, fine, a, K.le.trans(Rt.Layout.start(y), Rt.Layout.old(y), a, K.le.add(Rt.Layout.start(y), Rt.Layout.nursery(y)), h))

def new.two(+y: Rt.Layout, +fine: Gc.Layout.fine(y), r: Gc.Regs, new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +fit: Gc.Regs.fit(y, r, new, old), +a: Nat, +k: Nat, has: Gc.Spots.has(new, a, k)) -> Gc.Le(2n, a):
  match r new fit:
    case Gc.Regs{+hp, _, _, _, _, _, _, _} +new0 Inl{in}:
      (_, (fn, _)) = in
      start.two(y, fine, a, Wr.has.start(new0, Rt.Layout.start(y), hp, a, k, fn, has))
    case Gc.Regs{_, _, _, _, _, _, _, _} Nil{} Inr{_}:
      match has:
    case Gc.Regs{_, _, _, _, _, _, _, _} Con{+p, +rest} Inr{in}:
      (_, (e, _)) = in
      K.ff(Gc.Le(2n, a), Equal.cong(List<&2, Gc.Spot>, Bool, ps => Gn.is_none(ps), Con{p, rest}, Nil{}, e))

def aged.two(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +from: Nt.Wd, -to: Nt.Wd, +old: List<&2, Gc.Spot>, +hi: Nat, h: Gc.Regs.aged(from, to, old, Rt.Layout.old(y), hi), +a: Nat, +k: Nat, +some: Gc.Le(1n, k), has: Gc.Spots.has(old, a, k)) -> Gc.Le(2n, a):
  (_, (_, g)) = h
  old.two(y, fine, a, L.fst(Gc.Le(Rt.Layout.old(y), a), Gc.Le(Nat.add(k, a), hi), Wr.aged.has(old, Rt.Layout.old(y), hi, Gc.Wd.place(from), a, k, some, g, has)))

def old.start(+y: Rt.Layout, +fine: Gc.Layout.fine(y), r: Gc.Regs, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +fit: Gc.Regs.fit(y, r, new, old), +a: Nat, +k: Nat, +some: Gc.Le(1n, k), has: Gc.Spots.has(old, a, k)) -> Gc.Le(2n, a):
  match r fit:
    case Gc.Regs{_, _, +from, +to, +top, _, _, _} Inl{in}:
      (_, (_, (_, (fo, _)))) = in
      aged.two(y, fine, from, to, old, top, fo, a, k, some, has)
    case Gc.Regs{+hp, _, +from, +to, _, _, _, _} Inr{in}:
      (_, (_, (fo, _))) = in
      aged.two(y, fine, from, to, old, hp, fo, a, k, some, has)

# the words of a cell of a constructor with the trees ys
def Found(+y: Rt.Layout, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +k: List<&2, Word(8n)>, +n: Nat, +ds: List<&2, A.Blk>, +xs: Gc.Tree, +a: Nat) -> Data:
  Gc.And({List.length(&2, Nt.Wd, Hp.Mem.words(n, m, a)) == n : Nat}, Gc.And(Gc.Le(1n, n), Gc.And(Placed(a, n, Gc.Regs.end(r)), Says.all(ds, xs, Hp.Mem.words(n, m, a)))))

def num.get(x: Maybe<&2, Nt.Wd>) -> Nat:
  match x:
    case Some{Nt.Wd.num{n}}:
      n
    case _:
      0n

def is_frame(t: Nt.Cell) -> Bool:
  match t:
    case Nt.Cell.frame{}:
      True{}
    case _:
      False{}

def num.inj(+a: Nat, +b: Nat, e: {Some{Nt.Wd.num{a}} == Some{Nt.Wd.num{b}} : Maybe<&2, Nt.Wd>}) -> {a == b : Nat}:
  Equal.cong(Maybe<&2, Nt.Wd>, Nat, x => num.get(x), Some{Nt.Wd.num{a}}, Some{Nt.Wd.num{b}}, e)

def found.of(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +fit: Gc.Regs.fit(y, r, new, old), +k: List<&2, Word(8n)>, +ds: List<&2, A.Blk>, +xs: Gc.Tree, +ys: Gc.Tree, +a: Nat, +rep: A.Rep(ds, xs, ys), +some: Gc.Le(1n, Gc.Tree.count(ys)),
  h: Gc.Alt(Gc.And(Gc.Spots.has(new, a, Gc.Tree.count(ys)), Gc.Holds.list(ys, m, new, old, a)), Gc.Alt(Gc.And(Gc.Spots.has(old, a, Gc.Tree.count(ys)), Gc.Holds.list(ys, m, Nil{}, Gc.Spots.gen(old, a), a)),
    Gc.And({Nt.Cell.ctor{k, Gc.Tree.count(ys)} == Nt.Cell.frame{} : Nt.Cell}, Gc.And({a == Rt.Bottom.frame() : Nat}, Gc.And({Gc.Tree.count(ys) == 2n : Nat}, Gc.Holds.leaves(ys, m, a))))))) -> Found(y, m, r, k, Gc.Tree.count(ys), ds, xs, a):
  match h:
    case Inl{Tuple{+has, l}}:
      (Gl.len.words(Gc.Tree.count(ys), m, a), (some, ((new.two(y, fine, r, new, old, fit, a, Gc.Tree.count(ys), has), Gn.new.end(y, fine, r, new, old, fit, a, Gc.Tree.count(ys), has)), says.list(ds, xs, ys, m, new, old, a, rep, l))))
    case Inr{Inl{Tuple{+has, l}}}:
      (Gl.len.words(Gc.Tree.count(ys), m, a), (some, ((old.start(y, fine, r, new, old, fit, a, Gc.Tree.count(ys), some, has), Gn.old.end(y, r, new, old, fit, a, Gc.Tree.count(ys), some, has)), says.list(ds, xs, ys, m, Nil{}, Gc.Spots.gen(old, a), a, rep, l))))
    case Inr{Inr{Tuple{e, _}}}:
      K.ff(Found(y, m, r, k, Gc.Tree.count(ys), ds, xs, a), Equal.cong(Nt.Cell, Bool, c => is_frame(c), Nt.Cell.ctor{k, Gc.Tree.count(ys)}, Nt.Cell.frame{}, e))

def Open(+y: Rt.Layout, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +k: List<&2, Word(8n)>, +n: Nat, +e: Bool, +a: Nat) -> Data:
  Gc.And({t == Nt.Cell.ctor{k, n} : Nt.Cell}, Gc.And({d == e : Bool}, Hp.Ex(List<&2, A.Blk>, ds => Found(y, m, r, k, n, ds, xs, a))))

def open.of(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +fit: Gc.Regs.fit(y, r, new, old), +t: Nt.Cell, +d: Bool, +k: List<&2, Word(8n)>, +n: Nat, +e: Bool, +a: Nat, +ds: List<&2, A.Blk>, +xs: Gc.Tree, +ys: Gc.Tree, +rep: A.Rep(ds, xs, ys),
  h: Gc.Holds(Gc.Tree.cell{t, d, ys}, m, new, old, Nt.Wd.ptr{Nt.Cell.ctor{k, n}, e, a, False{}})) -> Open(y, m, r, t, d, xs, k, n, e, a):
  (e1, (e2, (sz, (+some, cs)))) = h
  +en = num.inj(n, Gc.Tree.count(ys), (%Gs.size.ctor(k, n, Nt.Mem.get(m, a)) : {_ == Some{Nt.Wd.num{Gc.Tree.count(ys)}} : Maybe<&2, Nt.Wd>}; sz))
  (e1, (e2, (ds, (%Equal.sym(Nat, n, Gc.Tree.count(ys), en) : Found(y, m, r, k, _, ds, xs, a);
    found.of(y, fine, m, r, new, old, fit, k, ds, xs, ys, a, rep, some, (%en : Gc.Alt(Gc.And(Gc.Spots.has(new, a, Gc.Tree.count(ys)), Gc.Holds.list(ys, m, new, old, a)), Gc.Alt(Gc.And(Gc.Spots.has(old, a, Gc.Tree.count(ys)), Gc.Holds.list(ys, m, Nil{}, Gc.Spots.gen(old, a), a)),
      Gc.And({Nt.Cell.ctor{k, _} == Nt.Cell.frame{} : Nt.Cell}, Gc.And({a == Rt.Bottom.frame() : Nat}, Gc.And({Gc.Tree.count(ys) == 2n : Nat}, Gc.Holds.leaves(ys, m, a)))))); cs))))))

def ptr.arr(-G: Data, +t: Nt.Cell, +d: Bool, +a: Nat, +o: Bool, +b: Nat, +c: Nat, +i: Nat, +o2: Bool, e: {Nt.Wd.ptr{t, d, a, o} == Nt.Wd.arr{b, c, i, o2} : Nt.Wd}) -> G:
  K.ff(G, Equal.cong(Nt.Wd, Bool, w => Gc.Wd.is_arr(w), Nt.Wd.ptr{t, d, a, o}, Nt.Wd.arr{b, c, i, o2}, e))

def open.cell(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +fit: Gc.Regs.fit(y, r, new, old), +t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +k: List<&2, Word(8n)>, +n: Nat, +e: Bool, +a: Nat, +ou: Bool,
  h: Gc.Alt(Ah.Flat(Gc.Tree.cell{t, d, xs}, m, Nt.Wd.ptr{Nt.Cell.ctor{k, n}, e, a, ou}), Ah.Cell(t, d, xs, m, new, old, Nt.Wd.ptr{Nt.Cell.ctor{k, n}, e, a, ou}))) -> Open(y, m, r, t, d, xs, k, n, e, a):
  match h:
    case Inl{Tuple{+ds, Tuple{+b, Tuple{+c, Tuple{+i, Tuple{+uq, Tuple{q, _}}}}}}}:
      ptr.arr(Open(y, m, r, t, d, xs, k, n, e, a), Nt.Cell.ctor{k, n}, e, a, ou, b, c, i, uq, q)
    case Inr{Inl{p}}:
      open.of(y, fine, m, r, new, old, fit, t, d, k, n, e, a, Nil{}, xs, xs, Ah.rep.refl(Nil{}, xs), p)
    case Inr{Inr{Tuple{+ds, Tuple{_, Tuple{+ys, Tuple{+rep, p}}}}}}:
      open.of(y, fine, m, r, new, old, fit, t, d, k, n, e, a, ds, xs, ys, rep, p)

# LAW: the fields of a cell of a constructor, which the word w of h holds
def open(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +fit: Gc.Regs.fit(y, r, new, old), +t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +k: List<&2, Word(8n)>, +n: Nat, +e: Bool, +a: Nat, +ou: Bool,
  h: Ah.Holds(Gc.Tree.cell{t, d, xs}, m, new, old, Nt.Wd.ptr{Nt.Cell.ctor{k, n}, e, a, ou})) -> Open(y, m, r, t, d, xs, k, n, e, a):
  open.cell(y, fine, m, r, new, old, fit, t, d, xs, k, n, e, a, ou, Ah.open(t, d, xs, m, new, old, Nt.Wd.ptr{Nt.Cell.ctor{k, n}, e, a, ou}, h))

# What is known of the word of a value
# ------------------------------------

def Inner(z: Gc.Tree) -> Data:
  match z:
    case Gc.Tree.cell{Nt.Cell.ctor{_, _}, _, xs}:
      Wholes(xs)
    case _:
      Unit

def ctor.inner(n: Nat, +k: List<&2, Word(8n)>, +d: Bool, +xs: Gc.Tree, h: Wholes(xs)) -> Inner(Re.Ctor.tree(n, k, d, xs)):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      h

def is_ctor(t: Nt.Cell) -> Bool:
  match t:
    case Nt.Cell.ctor{_, _}:
      True{}
    case _:
      False{}

def held.inner(n: Nat, +w: Nt.Wd, t: Nt.Cell, +f: Nt.Fn, +xs: Gc.Tree, h: Ss.T(Bool.not(is_ctor(t)))) -> Inner(Re.Held.tree(n, w, t, f, xs)):
  match n t h:
    case 0n _ _:
      Unit{}
    case 1n+p Nt.Cell.fun{} _:
      Unit{}
    case 1n+p Nt.Cell.exp{} _:
      Unit{}
    case 1n+p Nt.Cell.con{} _:
      Unit{}
    case 1n+p Nt.Cell.pair{_} _:
      Unit{}
    case 1n+p Nt.Cell.frame{} _:
      Unit{}
    case 1n+(+p) Nt.Cell.ctor{+k, +r} e:
      K.ff(Inner(Re.Held.tree(1n+p, w, Nt.Cell.ctor{k, r}, f, xs)), e)

def list.inner(b: Fl.Val, +x: Gc.Tree, +y: Gc.Tree, h: Inner(x)) -> Inner(Re.List.tree(b, x, y)):
  match b:
    case Fl.Val.nil{}:
      h
    case Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.u32{_}:
      Unit{}
    case Fl.Val.con{_, _}:
      Unit{}
    case Fl.Val.ctor{_, _}:
      Unit{}
    case Fl.Val.fun{_, _}:
      Unit{}
    case Fl.Val.exp{_, _}:
      Unit{}

def tree.ctor(n: Nat, +k: List<&2, Word(8n)>, +d: Bool, +xs: Gc.Tree) -> Wholes(Re.Ctor.tree(n, k, d, xs)):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      Unit{}

def tree.held(n: Nat, +w: Nt.Wd, +t: Nt.Cell, +f: Nt.Fn, +xs: Gc.Tree) -> Wholes(Re.Held.tree(n, w, t, f, xs)):
  match n:
    case 0n:
      Unit{}
    case 1n+p:
      Unit{}

def list.wholes(v: Fl.Val) -> Wholes(Re.Val.tree(v, True{})):
  match v:
    case Fl.Val.con{+a, +b}:
      (Sm.tree.whole(a), list.wholes(b))
    case Fl.Val.ctor{+k, +vs}:
      tree.ctor(Fl.Val.length(vs), k, Fl.Val.is_data(Fl.Val.ctor{k, vs}), Re.Val.tree(vs, True{}))
    case Fl.Val.fun{+f, +vs}:
      tree.held(Fl.Val.length(vs), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, Re.Val.tree(vs, True{}))
    case Fl.Val.exp{+f, +vs}:
      tree.held(Fl.Val.length(vs), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, Re.Val.tree(vs, True{}))
    case Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.u32{_}:
      Unit{}

def val.inner(v: Fl.Val) -> Inner(Re.Tree.of(v)):
  match v:
    case Fl.Val.con{+a, +b}:
      list.inner(b, Re.Tree.of(a), Re.Tree.of(b), val.inner(a))
    case Fl.Val.ctor{+k, +vs}:
      ctor.inner(Fl.Val.length(vs), k, Fl.Val.is_data(Fl.Val.ctor{k, vs}), Re.Val.tree(vs, True{}), list.wholes(vs))
    case Fl.Val.fun{+f, +vs}:
      held.inner(Fl.Val.length(vs), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, Re.Val.tree(vs, True{}), {==})
    case Fl.Val.exp{+f, +vs}:
      held.inner(Fl.Val.length(vs), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, Re.Val.tree(vs, True{}), {==})
    case Fl.Val.lab{_}:
      Unit{}
    case Fl.Val.rfl{}:
      Unit{}
    case Fl.Val.opq{}:
      Unit{}
    case Fl.Val.tup{_, _, _}:
      Unit{}
    case Fl.Val.nat{_}:
      Unit{}
    case Fl.Val.word{_, _}:
      Unit{}
    case Fl.Val.odd{_}:
      Unit{}
    case Fl.Val.nil{}:
      Unit{}
    case Fl.Val.u32{_}:
      Unit{}

# the memory ends where a word can say
def end.cap(-y: Rt.Layout, -q: Gc.Lim, -max: Nat, -r: Gc.Regs, +g: Hp.Eng, -new: List<&2, Gc.Spot>, -old: List<&2, Gc.Spot>, live: Hp.Live(y, q, max, r, g, new, old)) -> Ft.Cap(Gc.Pages.most(), Nat.mul(Hp.Eng.pages(g), Nt.Page.words())):
  ((_, (_, (_, (le, h)))), _) = live
  Ft.cap.of(Gc.Pages.most(), Hp.Eng.pages(g), L.tr(Hp.Eng.pages(g), Hp.Eng.max(g), U32.to_nat(Gc.Pages.most()), le, Ft.upto.le(Hp.Eng.max(g), Gc.Pages.most(), h)))

def Whole.cell(z: Gc.Tree, +k: List<&2, Word(8n)>, +n: Nat) -> Data:
  match z:
    case Gc.Tree.cell{+t, +d, +xs}:
      Gc.And({t == Nt.Cell.ctor{k, n} : Nt.Cell}, Wholes(xs))
    case _:
      Unit

def inside.of(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +k: List<&2, Word(8n)>, +n: Nat, +e: Bool, +a: Nat,
  +inner: Inner(Gc.Tree.cell{t, d, xs}), h: Open(y, m, r, t, d, xs, k, n, e, a)) -> Ash.Inside(Hp.State.of(m, r, g), Nt.Cell.ctor{k, n}, a):
  (+et, (_, (+ds, (len, (+some, (+pl, says)))))) = h
  +two = {L.fst(Gc.Le(2n, a), Gc.Le(Nat.add(n, a), Gc.Regs.end(r)), pl) : Gc.Le(2n, a)}
  +le = {L.snd(Gc.Le(2n, a), Gc.Le(Nat.add(n, a), Gc.Regs.end(r)), pl) : Gc.Le(Nat.add(n, a), Gc.Regs.end(r))}
  +end = {Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}
  +cap = {end.cap(y, q, max, r, g, new, old, live) : Ft.Cap(Gc.Pages.most(), end)}
  +pg = Gr.live.pages(y, q, max, r, g, new, old, live)
  +le1 = {(%pg : Gc.Le(Nat.add(n, a), _); le) : Gc.Le(Nat.add(n, a), end)}
  +ws = {(%et : Inner(Gc.Tree.cell{_, d, xs}); inner) : Wholes(xs)}
  (Hp.Mem.words(n, m, a), ((some, Ft.below(n, end, cap, L.lin([n, a, end], L.V{0n}, L.V{2n}, [L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}], (le1, Unit{}), {==}))), (len,
    ((two, Ft.below(a, end, cap, L.lin([n, a, end], L.V{1n}, L.V{2n}, [L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}], (le1, Unit{}), {==}))),
      (cells.in(n, m, r, g, end, {==}, cap, a, le1), says.values(ds, xs, Hp.Mem.words(n, m, a), ws, says))))))

# no leaf is a pointer
def leaf.sp(-G: Data, -v: Nt.Wd, -m: List<&2, Nt.Wd>, -new: List<&2, Gc.Spot>, -old: List<&2, Gc.Spot>, -t: Nt.Cell, -e: Bool, -a: Nat, +ou: Bool, h: Gc.And({v == Nt.Wd.ptr{t, e, a, ou} : Nt.Wd}, {False{} == True{} : Bool})) -> G:
  (_, p) = h
  K.ff(G, p)

def leaf.no(-G: Data, +v: Nt.Wd, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +t: Nt.Cell, +e: Bool, +a: Nat, +ou: Bool, h: Ah.Holds(Gc.Tree.leaf{v}, m, new, old, Nt.Wd.ptr{t, e, a, ou})) -> G:
  leaf.sp(G, v, m, new, old, t, e, a, ou, Ah.leaf(v, m, new, old, Nt.Wd.ptr{t, e, a, ou}, h))

def inside.cell(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), z: Gc.Tree, u: Nt.Cell, +e: Bool, +a: Nat, +ou: Bool,
  +inner: Inner(z), +whole: Ss.T(Nd.Is.whole(z)), h: Ah.Holds(z, m, new, old, Nt.Wd.ptr{u, e, a, ou})) -> Ash.Inside(Hp.State.of(m, r, g), u, a):
  match z u inner whole h:
    case Gc.Tree.cell{+t, +d, +xs} Nt.Cell.ctor{+k, +n} in _ h0:
      inside.of(y, fine, q, max, m, r, g, new, old, live, t, d, xs, k, n, e, a, in, open(y, fine, m, r, new, old, Wr.live.fit(y, q, max, r, g, new, old, live), t, d, xs, k, n, e, a, ou, h0))
    case Gc.Tree.leaf{+v} Nt.Cell.ctor{+k, +n} _ _ h0:
      leaf.no(Ash.Inside(Hp.State.of(m, r, g), Nt.Cell.ctor{k, n}, a), v, m, new, old, Nt.Cell.ctor{k, n}, e, a, ou, h0)
    case Gc.Tree.nil{} Nt.Cell.ctor{+k, +n} _ w0 _:
      K.ff(Ash.Inside(Hp.State.of(m, r, g), Nt.Cell.ctor{k, n}, a), w0)
    case Gc.Tree.con{+x, +ys} Nt.Cell.ctor{+k, +n} _ w0 _:
      K.ff(Ash.Inside(Hp.State.of(m, r, g), Nt.Cell.ctor{k, n}, a), w0)
    case +z0 Nt.Cell.con{} _ _ _:
      Unit{}
    case +z0 Nt.Cell.pair{_} _ _ _:
      Unit{}
    case +z0 Nt.Cell.fun{} _ _ _:
      Unit{}
    case +z0 Nt.Cell.exp{} _ _ _:
      Unit{}
    case +z0 Nt.Cell.frame{} _ _ _:
      Unit{}

def known.ptr(x: Ss.Fix, +fine: Ss.Fix.fine(x), h: Ss.Here, +live: Ss.Here.live(x, h), +v: Fl.Val, +t: Nt.Cell, d: Bool, +a: Nat, +o: Bool, +data: {d == True{} : Bool}, +holds: Ss.Here.holds(h, Re.Tree.of(v), Nt.Wd.ptr{t, d, a, o})) -> Ash.Known(Ss.Here.state(h), Nt.Wd.ptr{t, d, a, o}):
  match x fine h live d data holds:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old} Tuple{+lv, _} True{} _ hs:
      Inr{(t, (a, (o, ({==}, inside.cell(y, layout, q, max, m, r, g, new, old, lv, Re.Tree.of(v), t, True{}, a, o, val.inner(v), Sm.tree.whole(v), hs)))))}
    case +x0 _ +h0 _ False{} e _:
      K.ff(Ash.Known(Ss.Here.state(h0), Nt.Wd.ptr{t, False{}, a, o}), e)

def known.eq(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +v: Fl.Val, +w: Nt.Wd, +data: {Nt.Wd.is_data(w) == True{} : Bool}, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), +t: Nt.Cell, +d: Bool, +a: Nat, +o: Bool, +e: {w == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}) -> Ash.Known(Ss.Here.state(h), w):
  %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : Ash.Known(Ss.Here.state(h), _)
  known.ptr(x, fine, h, live, v, t, d, a, o, (%e : {Nt.Wd.is_data(_) == True{} : Bool}; data), (%e : Ss.Here.holds(h, Re.Tree.of(v), _); holds))

# LAW: a word of Data that is a scalar or a pointer is known
def known(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +v: Fl.Val, +w: Nt.Wd, +data: {Nt.Wd.is_data(w) == True{} : Bool}, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), k: Gc.Alt({A.Wd.is_scalar(w) == True{} : Bool}, Is.ptr(w))) -> Ash.Known(Ss.Here.state(h), w):
  match k:
    case Inl{s}:
      Inl{s}
    case Inr{Tuple{+t, Tuple{+d, Tuple{+a, Tuple{+o, e}}}}}:
      known.eq(x, fine, h, live, v, w, data, holds, t, d, a, o, e)

# The tree of a row
# -----------------

def holds.scalar(+z: Gc.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +w: Nt.Wd, +s: {A.Wd.is_scalar(w) == True{} : Bool}, h: Ah.Holds(z, m, new, old, w)) -> {z == Gc.Tree.leaf{w} : Gc.Tree}:
  match h:
    case Inl{p}:
      says.scalar(Nil{}, z, w, s, says(Nil{}, z, z, m, new, old, w, Ah.rep.refl(Nil{}, z), p))
    case Inr{Tuple{+ds, Tuple{_, Tuple{+y, Tuple{r, p}}}}}:
      says.scalar(ds, z, w, s, says(ds, z, y, m, new, old, w, r, p))

def row.of(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +k: List<&2, Word(8n)>, +n: Nat, +a: Nat, +w: List<&2, Nt.Wd>, +cells: Aw.Cells(Hp.State.of(m, r, g), w, a), +row: A.Row.is(n, w),
  h: Open(y, m, r, t, d, xs, k, n, True{}, a)) -> {Gc.Tree.cell{t, d, xs} == A.Row.tree(A.Sh{k, n, True{}}, w) : Gc.Tree}:
  (+lw, +sc) = row
  (et, (ed, (+ds, (+len, (_, (pl, says)))))) = h
  +le = {L.snd(Gc.Le(2n, a), Gc.Le(Nat.add(n, a), Gc.Regs.end(r)), pl) : Gc.Le(Nat.add(n, a), Gc.Regs.end(r))}
  +end = {Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}
  +cap = {end.cap(y, q, max, r, g, new, old, live) : Ft.Cap(Gc.Pages.most(), end)}
  +pg = Gr.live.pages(y, q, max, r, g, new, old, live)
  +le1 = {(%pg : Gc.Le(Nat.add(n, a), _); le) : Gc.Le(Nat.add(n, a), end)}
  +us = {Hp.Mem.words(n, m, a) : List<&2, Nt.Wd>}
  +eq = {cells.same(Hp.State.of(m, r, g), us, w, a, Equal.trans(Nat, List.length(&2, Nt.Wd, us), n, List.length(&2, Nt.Wd, w), len, Equal.sym(Nat, List.length(&2, Nt.Wd, w), n, lw)), cells.in(n, m, r, g, end, {==}, cap, a, le1), cells) : {us == w : List<&2, Nt.Wd>}}
  %Equal.sym(Nt.Cell, t, Nt.Cell.ctor{k, n}, et) : {Gc.Tree.cell{_, d, xs} == A.Row.tree(A.Sh{k, n, True{}}, w) : Gc.Tree}
  %Equal.sym(Bool, d, True{}, ed) : {Gc.Tree.cell{Nt.Cell.ctor{k, n}, _, xs} == A.Row.tree(A.Sh{k, n, True{}}, w) : Gc.Tree}
  Equal.cong(Gc.Tree, Gc.Tree, z => Gc.Tree.cell{Nt.Cell.ctor{k, n}, True{}, z}, xs, A.Row.leaves(w), says.row(ds, xs, w, (%eq : Says.all(ds, xs, _); says), sc))

def row.cell(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), z: Gc.Tree, +k: List<&2, Word(8n)>, +n: Nat, +a: Nat, +ou: Bool, +w: List<&2, Nt.Wd>, +cells: Aw.Cells(Hp.State.of(m, r, g), w, a), +row: A.Row.is(n, w),
  +whole: Ss.T(Nd.Is.whole(z)), h: Ah.Holds(z, m, new, old, Nt.Wd.ptr{Nt.Cell.ctor{k, n}, True{}, a, ou})) -> {z == A.Row.tree(A.Sh{k, n, True{}}, w) : Gc.Tree}:
  match z whole h:
    case Gc.Tree.cell{+t, +d, +xs} _ h0:
      row.of(y, q, max, m, r, g, new, old, live, t, d, xs, k, n, a, w, cells, row, open(y, fine, m, r, new, old, Wr.live.fit(y, q, max, r, g, new, old, live), t, d, xs, k, n, True{}, a, ou, h0))
    case Gc.Tree.leaf{+v} _ h0:
      leaf.no({Gc.Tree.leaf{v} == A.Row.tree(A.Sh{k, n, True{}}, w) : Gc.Tree}, v, m, new, old, Nt.Cell.ctor{k, n}, True{}, a, ou, h0)
    case Gc.Tree.nil{} w0 _:
      K.ff({Gc.Tree.nil{} == A.Row.tree(A.Sh{k, n, True{}}, w) : Gc.Tree}, w0)
    case Gc.Tree.con{+x, +ys} w0 _:
      K.ff({Gc.Tree.con{x, ys} == A.Row.tree(A.Sh{k, n, True{}}, w) : Gc.Tree}, w0)

def one.of(+z: Gc.Tree, h: Ss.Here, +v: Nt.Wd, holds: Ss.Here.holds(h, z, v), row: A.Row.is(1n, [v])) -> {z == Gc.Tree.leaf{v} : Gc.Tree}:
  match h:
    case Ss.Here{+m, _, _, +new, +old}:
      (_, (s, _)) = row
      holds.scalar(z, m, new, old, v, s, holds)

def one.eq(+z: Gc.Tree, +h: Ss.Here, +v: Nt.Wd, +holds: Ss.Here.holds(h, z, v), +t: A.Sh, +w: List<&2, Nt.Wd>, +row: A.Row.is(A.Sh.r(t), w), +et: {t == A.Sh.one() : A.Sh}, +ew: {w == [v] : List<&2, Nt.Wd>}) -> {z == A.Row.tree(t, w) : Gc.Tree}:
  %Equal.sym(A.Sh, t, A.Sh.one(), et) : {z == A.Row.tree(_, w) : Gc.Tree}
  %Equal.sym(List<&2, Nt.Wd>, w, [v], ew) : {z == A.Row.tree(A.Sh.one(), _) : Gc.Tree}
  one.of(z, h, v, holds, (%ew : A.Row.is(1n, _); (%et : A.Row.is(A.Sh.r(_), w); row)))

def many.of(x: Ss.Fix, +fine: Ss.Fix.fine(x), h: Ss.Here, +live: Ss.Here.live(x, h), +z: Gc.Tree, +whole: Ss.T(Nd.Is.whole(z)), +k: List<&2, Word(8n)>, +n: Nat, +a: Nat, +ou: Bool, +w: List<&2, Nt.Wd>, +cells: Aw.Cells(Ss.Here.state(h), w, a), +row: A.Row.is(n, w), +holds: Ss.Here.holds(h, z, Nt.Wd.ptr{Nt.Cell.ctor{k, n}, True{}, a, ou})) -> {z == A.Row.tree(A.Sh{k, n, True{}}, w) : Gc.Tree}:
  match x fine h live cells holds:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old} Tuple{+lv, _} +cs hs:
      row.cell(y, layout, q, max, m, r, g, new, old, lv, z, k, n, a, ou, w, cs, row, whole, hs)

# LAW: the tree of a value is that of the row that it is in an array
def tree.row(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +z: Gc.Tree, +whole: Ss.T(Nd.Is.whole(z)), +v: Nt.Wd, +holds: Ss.Here.holds(h, z, v), +t: A.Sh, +w: List<&2, Nt.Wd>, +row: A.Row.is(A.Sh.r(t), w), e: Ash.Elem(Ss.Here.state(h), v, t, w)) -> {z == A.Row.tree(t, w) : Gc.Tree}:
  match e:
    case Inl{Tuple{et, ew}}:
      one.eq(z, h, v, holds, t, w, row, et, ew)
    case Inr{Tuple{+k, Tuple{+n, Tuple{+a, Tuple{+ou, Tuple{+et, Tuple{+ev, cells}}}}}}}:
      %Equal.sym(A.Sh, t, A.Sh{k, n, True{}}, et) : {z == A.Row.tree(_, w) : Gc.Tree}
      many.of(x, fine, h, live, z, whole, k, n, a, ou, w, cells, (%et : A.Row.is(A.Sh.r(_), w); row), (%ev : Ss.Here.holds(h, z, _); holds))
