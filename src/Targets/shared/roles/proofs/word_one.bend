# A word holds one tree
# =====================
#
# FACT word: when one word holds the trees of two values, they are one tree. A flat array can stand for a part of a tree, and it stands for one tree only
# (arr_kept.bend). The bottom frame is the one cell whose words can be read in two ways, so the trees here have no frame, as those of values.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/arr_get.bend as Ag
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/arr_kept.bend as Ak
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../Compiler/Runtime/proofs/arr_state.bend as As
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Ke
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/rel_pure.bend as Pu

def Tr() -> Data:
  Gc.Tree

def Mem() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

def Kind.is_frame(t: Nt.Cell) -> Bool:
  match t:
    case Nt.Cell.frame{}:
      True{}
    case _:
      False{}

def No.frame(z: Gc.Tree) -> Data:
  match z:
    case Gc.Tree.leaf{_}:
      Unit
    case Gc.Tree.nil{}:
      Unit
    case Gc.Tree.con{x, xs}:
      Gc.And(No.frame(x), No.frame(xs))
    case Gc.Tree.cell{t, _, xs}:
      Gc.And({Kind.is_frame(t) == False{} : Bool}, No.frame(xs))

def no.kind(-t: Nt.Cell, -d: Bool, -xs: Gc.Tree, h: No.frame(Gc.Tree.cell{t, d, xs})) -> {Kind.is_frame(t) == False{} : Bool}:
  (a, _) = h
  a

def no.under(-t: Nt.Cell, -d: Bool, -xs: Gc.Tree, h: No.frame(Gc.Tree.cell{t, d, xs})) -> No.frame(xs):
  (_, b) = h
  b

def no.first(-z: Gc.Tree, -xs: Gc.Tree, h: No.frame(Gc.Tree.con{z, xs})) -> No.frame(z):
  (a, _) = h
  a

def no.rest(-z: Gc.Tree, -xs: Gc.Tree, h: No.frame(Gc.Tree.con{z, xs})) -> No.frame(xs):
  (_, b) = h
  b

# Equal trees
# -----------

def zero(n: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+_:
      False{}

def less.one(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def pred(+a: Nat, +b: Nat, e: {1n+a == 1n+b : Nat}) -> {a == b : Nat}:
  Equal.cong(Nat, Nat, n => less.one(n), 1n+a, 1n+b, e)

def leaves(+v: Nt.Wd, +u: Nt.Wd, +w: Nt.Wd, e: {v == w : Nt.Wd}, g: {u == w : Nt.Wd}) -> {Gc.Tree.leaf{v} == Gc.Tree.leaf{u} : Tr()}:
  Equal.cong(Nt.Wd, Tr(), x => Gc.Tree.leaf{x}, v, u, Equal.trans(Nt.Wd, v, w, u, e, Equal.sym(Nt.Wd, u, w, g)))

def cons(+x: Gc.Tree, +xs: Gc.Tree, +y: Gc.Tree, +ys: Gc.Tree, e: {x == y : Tr()}, g: {xs == ys : Tr()}) -> {Gc.Tree.con{x, xs} == Gc.Tree.con{y, ys} : Tr()}:
  %e : {Gc.Tree.con{x, xs} == Gc.Tree.con{_, ys} : Tr()}
  %g : {Gc.Tree.con{x, xs} == Gc.Tree.con{x, _} : Tr()}
  {==}

def cell.eq(+t0: Nt.Cell, +d0: Bool, +t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +u: Nt.Cell, +e: Bool, +ys: Gc.Tree, a: {t == t0 : Nt.Cell}, b: {d == d0 : Bool}, a2: {u == t0 : Nt.Cell}, b2: {e == d0 : Bool}, g: {xs == ys : Tr()}) ->
  {Gc.Tree.cell{t, d, xs} == Gc.Tree.cell{u, e, ys} : Tr()}:
  %Equal.trans(Nt.Cell, t, t0, u, a, Equal.sym(Nt.Cell, u, t0, a2)) : {Gc.Tree.cell{t, d, xs} == Gc.Tree.cell{_, e, ys} : Tr()}
  %Equal.trans(Bool, d, d0, e, b, Equal.sym(Bool, e, d0, b2)) : {Gc.Tree.cell{t, d, xs} == Gc.Tree.cell{t, _, ys} : Tr()}
  %g : {Gc.Tree.cell{t, d, xs} == Gc.Tree.cell{t, d, _} : Tr()}
  {==}

# Words that are cells
# --------------------

def Ptr(+t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +m: Mem(), +new: Spots(), +old: Spots(), +w: Nt.Wd) -> Data:
  Hp.Ex(Nat, a => Hp.Ex(Bool, o => Gc.And({w == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, Ke.Cell.in(t, xs, m, new, old, a))))

def ptr.not(-X: Data, +t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +m: Mem(), +new: Spots(), +old: Spots(), +w: Nt.Wd, p: {Gc.Wd.is_plain(w) == True{} : Bool}, h: Ptr(t, d, xs, m, new, old, w)) -> X:
  (+a, (+o, (e, _))) = h
  K.ff(X, (%e : {Gc.Wd.is_plain(_) == True{} : Bool}; p))

def Wd.kind(w: Nt.Wd, +t: Nt.Cell) -> Nt.Cell:
  match w:
    case Nt.Wd.ptr{u, _, _, _}:
      u
    case _:
      t

def Wd.data(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.ptr{_, d, _, _}:
      d
    case _:
      False{}

def Wd.place(w: Nt.Wd) -> Nat:
  match w:
    case Nt.Wd.ptr{_, _, a, _}:
      a
    case _:
      0n

def Wd.number(w: Maybe<&2, Nt.Wd>) -> Nat:
  match w:
    case Some{Nt.Wd.num{n}}:
      n
    case _:
      0n

# a cell that is no frame has its words in one of the spaces
def Listed(+t: Nt.Cell, +xs: Gc.Tree, +m: Mem(), +a: Nat) -> Data:
  Gc.And({Nt.Op.size.of(t, Nt.Mem.get(m, a)) == Some{Nt.Wd.num{Gc.Tree.count(xs)}} : Maybe<&2, Nt.Wd>}, Hp.Ex(Spots(), p => Hp.Ex(Spots(), q => Gc.Holds.list(xs, m, p, q, a))))

def where.list(+t: Nt.Cell, +xs: Gc.Tree, +m: Mem(), +new: Spots(), +old: Spots(), +a: Nat, no: {Kind.is_frame(t) == False{} : Bool}, h: Ke.Where(t, xs, m, new, old, a)) -> Hp.Ex(Spots(), p => Hp.Ex(Spots(), q => Gc.Holds.list(xs, m, p, q, a))):
  match h:
    case Inl{Tuple{_, l}}:
      (new, (old, l))
    case Inr{Inl{Tuple{_, l}}}:
      (Nil{}, (Gc.Spots.gen(old, a), l))
    case Inr{Inr{Tuple{e, _}}}:
      K.ft(Hp.Ex(Spots(), p => Hp.Ex(Spots(), q => Gc.Holds.list(xs, m, p, q, a))), (%e : {Kind.is_frame(_) == False{} : Bool}; no))

def in.list(+t: Nt.Cell, +xs: Gc.Tree, +m: Mem(), +new: Spots(), +old: Spots(), +a: Nat, no: {Kind.is_frame(t) == False{} : Bool}, h: Ke.Cell.in(t, xs, m, new, old, a)) -> Listed(t, xs, m, a):
  (e, (_, w)) = h
  (e, where.list(t, xs, m, new, old, a, no, w))

def cells.go(+t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +u: Nt.Cell, +e: Bool, +ys: Gc.Tree, +m: Mem(), +a: Nat, +et: {t == u : Nt.Cell}, +ed: {d == e : Bool}, x: Listed(t, xs, m, a), y: Listed(u, ys, m, a),
  go: @+a: Nat -> @+p1: Spots() -> @+q1: Spots() -> @+p2: Spots() -> @+q2: Spots() -> {Gc.Tree.count(xs) == Gc.Tree.count(ys) : Nat} -> Gc.Holds.list(xs, m, p1, q1, a) -> Gc.Holds.list(ys, m, p2, q2, a) -> {xs == ys : Tr()}) ->
  {Gc.Tree.cell{t, d, xs} == Gc.Tree.cell{u, e, ys} : Tr()}:
  (sx, (+p1, (+q1, lx))) = x
  (sy, (+p2, (+q2, ly))) = y
  +z = {Nt.Op.size.of(t, Nt.Mem.get(m, a)) : Maybe<&2, Nt.Wd>}
  +c = {Equal.cong(Maybe<&2, Nt.Wd>, Nat, w => Wd.number(w), Some{Nt.Wd.num{Gc.Tree.count(xs)}}, Some{Nt.Wd.num{Gc.Tree.count(ys)}},
    Equal.trans(Maybe<&2, Nt.Wd>, Some{Nt.Wd.num{Gc.Tree.count(xs)}}, z, Some{Nt.Wd.num{Gc.Tree.count(ys)}}, Equal.sym(Maybe<&2, Nt.Wd>, z, Some{Nt.Wd.num{Gc.Tree.count(xs)}}, sx),
      (%Equal.sym(Nt.Cell, t, u, et) : {Nt.Op.size.of(_, Nt.Mem.get(m, a)) == Some{Nt.Wd.num{Gc.Tree.count(ys)}} : Maybe<&2, Nt.Wd>}; sy))) : {Gc.Tree.count(xs) == Gc.Tree.count(ys) : Nat}}
  cell.eq(u, e, t, d, xs, u, e, ys, et, ed, {==}, {==}, go(a)(p1)(q1)(p2)(q2)(c)(lx)(ly))

def cells(+t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +u: Nt.Cell, +e: Bool, +ys: Gc.Tree, +m: Mem(), +w: Nt.Wd, +no: {Kind.is_frame(t) == False{} : Bool}, +n1: Spots(), +o1: Spots(), +n2: Spots(), +o2: Spots(), x: Ptr(t, d, xs, m, n1, o1, w), y: Ptr(u, e, ys, m, n2, o2, w),
  go: @+a: Nat -> @+p1: Spots() -> @+q1: Spots() -> @+p2: Spots() -> @+q2: Spots() -> {Gc.Tree.count(xs) == Gc.Tree.count(ys) : Nat} -> Gc.Holds.list(xs, m, p1, q1, a) -> Gc.Holds.list(ys, m, p2, q2, a) -> {xs == ys : Tr()}) ->
  {Gc.Tree.cell{t, d, xs} == Gc.Tree.cell{u, e, ys} : Tr()}:
  (+a, (+o, (+ex, ix))) = x
  (+b, (+q, (+ey, iy))) = y
  +g = {Equal.trans(Nt.Wd, Nt.Wd.ptr{t, d, a, o}, w, Nt.Wd.ptr{u, e, b, q}, Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, ex), ey) : {Nt.Wd.ptr{t, d, a, o} == Nt.Wd.ptr{u, e, b, q} : Nt.Wd}}
  +et = {Equal.cong(Nt.Wd, Nt.Cell, z => Wd.kind(z, t), Nt.Wd.ptr{t, d, a, o}, Nt.Wd.ptr{u, e, b, q}, g) : {t == u : Nt.Cell}}
  +ed = {Equal.cong(Nt.Wd, Bool, z => Wd.data(z), Nt.Wd.ptr{t, d, a, o}, Nt.Wd.ptr{u, e, b, q}, g) : {d == e : Bool}}
  +ea = {Equal.cong(Nt.Wd, Nat, z => Wd.place(z), Nt.Wd.ptr{t, d, a, o}, Nt.Wd.ptr{u, e, b, q}, g) : {a == b : Nat}}
  cells.go(t, d, xs, u, e, ys, m, a, et, ed, in.list(t, xs, m, n1, o1, a, no, ix),
    (%Equal.sym(Nat, a, b, ea) : Listed(u, ys, m, _); in.list(u, ys, m, n2, o2, b, (%et : {Kind.is_frame(_) == False{} : Bool}; no), iy)), go)

# lists have as many words
def Long(p: Gc.At, +x: Gc.Tree, +y: Gc.Tree) -> Data:
  match p:
    case Gc.At.word{_}:
      Unit
    case Gc.At.list{_}:
      {Gc.Tree.count(x) == Gc.Tree.count(y) : Nat}

# FACT: with no flat arrays, one place has one tree, whatever the spaces are
def once(x: Gc.Tree, y: Gc.Tree, p: Gc.At, +m: Mem(), +n1: Spots(), +o1: Spots(), +n2: Spots(), +o2: Spots(), +nx: No.frame(x), c: Long(p, x, y), hx: Gc.Holds.at(x, m, n1, o1, p), hy: Gc.Holds.at(y, m, n2, o2, p)) -> {x == y : Tr()}:
  match x y p c hx hy:
    case Gc.Tree.leaf{+v1} Gc.Tree.leaf{+v2} Gc.At.word{+w} _ Tuple{e, _} Tuple{g, _}:
      leaves(v1, v2, w, e, g)
    case Gc.Tree.leaf{+v1} Gc.Tree.leaf{+v2} Gc.At.list{+a} _ hx _:
      Empty.absurd({Gc.Tree.leaf{v1} == Gc.Tree.leaf{v2} : Tr()}, hx)
    case Gc.Tree.leaf{+v1} Gc.Tree.cell{+t2, +d2, +xs2} Gc.At.word{+w} _ Tuple{_, p} hy:
      ptr.not({Gc.Tree.leaf{v1} == Gc.Tree.cell{t2, d2, xs2} : Tr()}, t2, d2, xs2, m, n2, o2, w, p, Ke.cell.inv(t2, d2, xs2, m, n2, o2, w, hy))
    case Gc.Tree.leaf{+v1} Gc.Tree.cell{+t2, +d2, +xs2} Gc.At.list{+a} _ hx _:
      Empty.absurd({Gc.Tree.leaf{v1} == Gc.Tree.cell{t2, d2, xs2} : Tr()}, hx)
    case Gc.Tree.leaf{+v1} Gc.Tree.nil{} Gc.At.word{+w} _ _ hy:
      Empty.absurd({Gc.Tree.leaf{v1} == Gc.Tree.nil{} : Tr()}, hy)
    case Gc.Tree.leaf{+v1} Gc.Tree.nil{} Gc.At.list{+a} _ hx _:
      Empty.absurd({Gc.Tree.leaf{v1} == Gc.Tree.nil{} : Tr()}, hx)
    case Gc.Tree.leaf{+v1} Gc.Tree.con{+z2, +xs2} Gc.At.word{+w} _ _ hy:
      Empty.absurd({Gc.Tree.leaf{v1} == Gc.Tree.con{z2, xs2} : Tr()}, hy)
    case Gc.Tree.leaf{+v1} Gc.Tree.con{+z2, +xs2} Gc.At.list{+a} _ hx _:
      Empty.absurd({Gc.Tree.leaf{v1} == Gc.Tree.con{z2, xs2} : Tr()}, hx)
    case Gc.Tree.cell{+t1, +d1, +xs1} Gc.Tree.leaf{+v2} Gc.At.word{+w} _ hx Tuple{_, p}:
      ptr.not({Gc.Tree.cell{t1, d1, xs1} == Gc.Tree.leaf{v2} : Tr()}, t1, d1, xs1, m, n1, o1, w, p, Ke.cell.inv(t1, d1, xs1, m, n1, o1, w, hx))
    case Gc.Tree.cell{+t1, +d1, +xs1} Gc.Tree.leaf{+v2} Gc.At.list{+a} _ hx _:
      Empty.absurd({Gc.Tree.cell{t1, d1, xs1} == Gc.Tree.leaf{v2} : Tr()}, hx)
    case Gc.Tree.cell{+t1, +d1, +xs1} Gc.Tree.cell{+t2, +d2, +xs2} Gc.At.word{+w} _ hx hy:
      cells(t1, d1, xs1, t2, d2, xs2, m, w, no.kind(t1, d1, xs1, nx), n1, o1, n2, o2, Ke.cell.inv(t1, d1, xs1, m, n1, o1, w, hx), Ke.cell.inv(t2, d2, xs2, m, n2, o2, w, hy),
        +a => +p1 => +q1 => +p2 => +q2 => +c => k => l => once(xs1, xs2, Gc.At.list{a}, m, p1, q1, p2, q2, no.under(t1, d1, xs1, nx), c, k, l))
    case Gc.Tree.cell{+t1, +d1, +xs1} Gc.Tree.cell{+t2, +d2, +xs2} Gc.At.list{+a} _ hx _:
      Empty.absurd({Gc.Tree.cell{t1, d1, xs1} == Gc.Tree.cell{t2, d2, xs2} : Tr()}, hx)
    case Gc.Tree.cell{+t1, +d1, +xs1} Gc.Tree.nil{} Gc.At.word{+w} _ _ hy:
      Empty.absurd({Gc.Tree.cell{t1, d1, xs1} == Gc.Tree.nil{} : Tr()}, hy)
    case Gc.Tree.cell{+t1, +d1, +xs1} Gc.Tree.nil{} Gc.At.list{+a} _ hx _:
      Empty.absurd({Gc.Tree.cell{t1, d1, xs1} == Gc.Tree.nil{} : Tr()}, hx)
    case Gc.Tree.cell{+t1, +d1, +xs1} Gc.Tree.con{+z2, +xs2} Gc.At.word{+w} _ _ hy:
      Empty.absurd({Gc.Tree.cell{t1, d1, xs1} == Gc.Tree.con{z2, xs2} : Tr()}, hy)
    case Gc.Tree.cell{+t1, +d1, +xs1} Gc.Tree.con{+z2, +xs2} Gc.At.list{+a} _ hx _:
      Empty.absurd({Gc.Tree.cell{t1, d1, xs1} == Gc.Tree.con{z2, xs2} : Tr()}, hx)
    case Gc.Tree.nil{} Gc.Tree.leaf{+v2} Gc.At.word{+w} _ hx _:
      Empty.absurd({Gc.Tree.nil{} == Gc.Tree.leaf{v2} : Tr()}, hx)
    case Gc.Tree.nil{} Gc.Tree.leaf{+v2} Gc.At.list{+a} _ _ hy:
      Empty.absurd({Gc.Tree.nil{} == Gc.Tree.leaf{v2} : Tr()}, hy)
    case Gc.Tree.nil{} Gc.Tree.cell{+t2, +d2, +xs2} Gc.At.word{+w} _ hx _:
      Empty.absurd({Gc.Tree.nil{} == Gc.Tree.cell{t2, d2, xs2} : Tr()}, hx)
    case Gc.Tree.nil{} Gc.Tree.cell{+t2, +d2, +xs2} Gc.At.list{+a} _ _ hy:
      Empty.absurd({Gc.Tree.nil{} == Gc.Tree.cell{t2, d2, xs2} : Tr()}, hy)
    case Gc.Tree.nil{} Gc.Tree.nil{} Gc.At.word{+w} _ hx _:
      Empty.absurd({Gc.Tree.nil{} == Gc.Tree.nil{} : Tr()}, hx)
    case Gc.Tree.nil{} Gc.Tree.nil{} Gc.At.list{+a} _ _ _:
      {==}
    case Gc.Tree.nil{} Gc.Tree.con{+z2, +xs2} Gc.At.word{+w} _ hx _:
      Empty.absurd({Gc.Tree.nil{} == Gc.Tree.con{z2, xs2} : Tr()}, hx)
    case Gc.Tree.nil{} Gc.Tree.con{+z2, +xs2} Gc.At.list{+a} c _ _:
      K.ft({Gc.Tree.nil{} == Gc.Tree.con{z2, xs2} : Tr()}, Equal.cong(Nat, Bool, n => zero(n), 0n, 1n+Gc.Tree.count(xs2), c))
    case Gc.Tree.con{+z1, +xs1} Gc.Tree.leaf{+v2} Gc.At.word{+w} _ hx _:
      Empty.absurd({Gc.Tree.con{z1, xs1} == Gc.Tree.leaf{v2} : Tr()}, hx)
    case Gc.Tree.con{+z1, +xs1} Gc.Tree.leaf{+v2} Gc.At.list{+a} _ _ hy:
      Empty.absurd({Gc.Tree.con{z1, xs1} == Gc.Tree.leaf{v2} : Tr()}, hy)
    case Gc.Tree.con{+z1, +xs1} Gc.Tree.cell{+t2, +d2, +xs2} Gc.At.word{+w} _ hx _:
      Empty.absurd({Gc.Tree.con{z1, xs1} == Gc.Tree.cell{t2, d2, xs2} : Tr()}, hx)
    case Gc.Tree.con{+z1, +xs1} Gc.Tree.cell{+t2, +d2, +xs2} Gc.At.list{+a} _ _ hy:
      Empty.absurd({Gc.Tree.con{z1, xs1} == Gc.Tree.cell{t2, d2, xs2} : Tr()}, hy)
    case Gc.Tree.con{+z1, +xs1} Gc.Tree.nil{} Gc.At.word{+w} _ hx _:
      Empty.absurd({Gc.Tree.con{z1, xs1} == Gc.Tree.nil{} : Tr()}, hx)
    case Gc.Tree.con{+z1, +xs1} Gc.Tree.nil{} Gc.At.list{+a} c _ _:
      K.ft({Gc.Tree.con{z1, xs1} == Gc.Tree.nil{} : Tr()}, Equal.cong(Nat, Bool, n => zero(n), 0n, 1n+Gc.Tree.count(xs1), Equal.sym(Nat, 1n+Gc.Tree.count(xs1), 0n, c)))
    case Gc.Tree.con{+z1, +xs1} Gc.Tree.con{+z2, +xs2} Gc.At.word{+w} _ hx _:
      Empty.absurd({Gc.Tree.con{z1, xs1} == Gc.Tree.con{z2, xs2} : Tr()}, hx)
    case Gc.Tree.con{+z1, +xs1} Gc.Tree.con{+z2, +xs2} Gc.At.list{+a} c Tuple{kx, lx} Tuple{ky, ly}:
      cons(z1, xs1, z2, xs2, once(z1, z2, Gc.At.word{Nt.Mem.get(m, a)}, m, n1, o1, n2, o2, no.first(z1, xs1, nx), Unit{}, kx, ky), once(xs1, xs2, Gc.At.list{1n+a}, m, n1, o1, n2, o2, no.rest(z1, xs1, nx), pred(Gc.Tree.count(xs1), Gc.Tree.count(xs2), c), lx, ly))

# Flat arrays
# -----------

def arr.not(-X: Data, +v: Nt.Wd, +w: Nt.Wd, +ds: List<&2, A.Blk>, +t: Nt.Cell, +d: Bool, +xs: Gc.Tree, p: {Gc.Wd.is_arr(v) == False{} : Bool}, e: {v == w : Nt.Wd}, h: Ak.Arr.of(ds, Gc.Tree.cell{t, d, xs}, w)) -> X:
  (+a, (+s, (+k, (+u, (g, _))))) = h
  K.ft(X, (%Equal.trans(Nt.Wd, v, w, Nt.Wd.arr{a, s, k, u}, e, g) : {Gc.Wd.is_arr(_) == False{} : Bool}; p))

def arr.go(+m: Mem(), +ds: List<&2, A.Blk>, dir: Ah.Dir.of(m, ds), +y: Gc.Tree, +z: Gc.Tree, +a: Nat, +s: Nat, +k: Nat, h: A.Arr(ds, a, s, k, y), g: A.Arr(ds, a, s, k, z)) -> {y == z : Tr()}:
  (+max, (+most, +flat)) = dir
  +f = {Nt.Mem.get(m, Nt.Flat.at()) : Nt.Wd}
  Ak.arr.same(ds, f, Ag.flat.reads(ds, f, max, As.flat.cap(f, ds, max, Ft.upto.le(max, Gc.Pages.most(), most), flat), flat), Ah.flat.dir(f, ds, max, flat), a, s, k, y, z, h, g)

def arr.one(+m: Mem(), +ds: List<&2, A.Blk>, dir: Ah.Dir.of(m, ds), +y: Gc.Tree, +z: Gc.Tree, +w: Nt.Wd, h: Ak.Arr.of(ds, y, w), g: Ak.Arr.of(ds, z, w)) -> {y == z : Tr()}:
  (+a, (+s, (+k, (+u, (e, x))))) = h
  (+b, (+r, (+j, (+v, (i, t))))) = g
  +q = {Equal.trans(Nt.Wd, Nt.Wd.arr{a, s, k, u}, w, Nt.Wd.arr{b, r, j, v}, Equal.sym(Nt.Wd, w, Nt.Wd.arr{a, s, k, u}, e), i) : {Nt.Wd.arr{a, s, k, u} == Nt.Wd.arr{b, r, j, v} : Nt.Wd}}
  +ea = {Equal.cong(Nt.Wd, Nat, z => Ak.Wd.at(z), Nt.Wd.arr{a, s, k, u}, Nt.Wd.arr{b, r, j, v}, q) : {a == b : Nat}}
  +es = {Equal.cong(Nt.Wd, Nat, z => Ak.Wd.from(z), Nt.Wd.arr{a, s, k, u}, Nt.Wd.arr{b, r, j, v}, q) : {s == r : Nat}}
  +ek = {Equal.cong(Nt.Wd, Nat, z => Ak.Wd.size(z), Nt.Wd.arr{a, s, k, u}, Nt.Wd.arr{b, r, j, v}, q) : {k == j : Nat}}
  arr.go(m, ds, dir, y, z, a, s, k, x, (%Equal.sym(Nat, a, b, ea) : A.Arr(ds, _, s, k, z); %Equal.sym(Nat, s, r, es) : A.Arr(ds, b, _, k, z); %Equal.sym(Nat, k, j, ek) : A.Arr(ds, b, r, _, z); t))

# FACT: a tree with flat arrays stands for one tree that has none
def rep.one(y: Gc.Tree, z: Gc.Tree, u: Gc.Tree, +m: Mem(), +ds: List<&2, A.Blk>, +dir: Ah.Dir.of(m, ds), p: Ak.Pure(z), q: Ak.Pure(u), h: A.Rep(ds, z, y), g: A.Rep(ds, u, y)) -> {z == u : Tr()}:
  match y z u p q h g:
    case Gc.Tree.leaf{+v0} Gc.Tree.leaf{+v1} Gc.Tree.leaf{+v2} _ _ e g:
      leaves(v1, v2, v0, e, g)
    case Gc.Tree.leaf{+v0} Gc.Tree.leaf{+v1} Gc.Tree.cell{+t2, +d2, +xs2} p1 _ e g:
      arr.not({Gc.Tree.leaf{v1} == Gc.Tree.cell{t2, d2, xs2} : Tr()}, v1, v0, ds, t2, d2, xs2, p1, e, Ak.arr.of(ds, t2, d2, xs2, v0, g))
    case Gc.Tree.leaf{+v0} Gc.Tree.leaf{+v1} Gc.Tree.nil{} _ _ _ hy:
      Empty.absurd({Gc.Tree.leaf{v1} == Gc.Tree.nil{} : Tr()}, hy)
    case Gc.Tree.leaf{+v0} Gc.Tree.leaf{+v1} Gc.Tree.con{+z2, +xs2} _ _ _ hy:
      Empty.absurd({Gc.Tree.leaf{v1} == Gc.Tree.con{z2, xs2} : Tr()}, hy)
    case Gc.Tree.leaf{+v0} Gc.Tree.cell{+t1, +d1, +xs1} Gc.Tree.leaf{+v2} _ p2 e g:
      arr.not({Gc.Tree.cell{t1, d1, xs1} == Gc.Tree.leaf{v2} : Tr()}, v2, v0, ds, t1, d1, xs1, p2, g, Ak.arr.of(ds, t1, d1, xs1, v0, e))
    case Gc.Tree.leaf{+v0} Gc.Tree.cell{+t1, +d1, +xs1} Gc.Tree.cell{+t2, +d2, +xs2} _ _ e g:
      arr.one(m, ds, dir, Gc.Tree.cell{t1, d1, xs1}, Gc.Tree.cell{t2, d2, xs2}, v0, Ak.arr.of(ds, t1, d1, xs1, v0, e), Ak.arr.of(ds, t2, d2, xs2, v0, g))
    case Gc.Tree.leaf{+v0} Gc.Tree.cell{+t1, +d1, +xs1} Gc.Tree.nil{} _ _ _ hy:
      Empty.absurd({Gc.Tree.cell{t1, d1, xs1} == Gc.Tree.nil{} : Tr()}, hy)
    case Gc.Tree.leaf{+v0} Gc.Tree.cell{+t1, +d1, +xs1} Gc.Tree.con{+z2, +xs2} _ _ _ hy:
      Empty.absurd({Gc.Tree.cell{t1, d1, xs1} == Gc.Tree.con{z2, xs2} : Tr()}, hy)
    case Gc.Tree.leaf{+v0} Gc.Tree.nil{} Gc.Tree.leaf{+v2} _ _ hx _:
      Empty.absurd({Gc.Tree.nil{} == Gc.Tree.leaf{v2} : Tr()}, hx)
    case Gc.Tree.leaf{+v0} Gc.Tree.nil{} Gc.Tree.cell{+t2, +d2, +xs2} _ _ hx _:
      Empty.absurd({Gc.Tree.nil{} == Gc.Tree.cell{t2, d2, xs2} : Tr()}, hx)
    case Gc.Tree.leaf{+v0} Gc.Tree.nil{} Gc.Tree.nil{} _ _ hx _:
      Empty.absurd({Gc.Tree.nil{} == Gc.Tree.nil{} : Tr()}, hx)
    case Gc.Tree.leaf{+v0} Gc.Tree.nil{} Gc.Tree.con{+z2, +xs2} _ _ hx _:
      Empty.absurd({Gc.Tree.nil{} == Gc.Tree.con{z2, xs2} : Tr()}, hx)
    case Gc.Tree.leaf{+v0} Gc.Tree.con{+z1, +xs1} Gc.Tree.leaf{+v2} _ _ hx _:
      Empty.absurd({Gc.Tree.con{z1, xs1} == Gc.Tree.leaf{v2} : Tr()}, hx)
    case Gc.Tree.leaf{+v0} Gc.Tree.con{+z1, +xs1} Gc.Tree.cell{+t2, +d2, +xs2} _ _ hx _:
      Empty.absurd({Gc.Tree.con{z1, xs1} == Gc.Tree.cell{t2, d2, xs2} : Tr()}, hx)
    case Gc.Tree.leaf{+v0} Gc.Tree.con{+z1, +xs1} Gc.Tree.nil{} _ _ hx _:
      Empty.absurd({Gc.Tree.con{z1, xs1} == Gc.Tree.nil{} : Tr()}, hx)
    case Gc.Tree.leaf{+v0} Gc.Tree.con{+z1, +xs1} Gc.Tree.con{+z2, +xs2} _ _ hx _:
      Empty.absurd({Gc.Tree.con{z1, xs1} == Gc.Tree.con{z2, xs2} : Tr()}, hx)
    case Gc.Tree.cell{+t0, +d0, +xs0} Gc.Tree.leaf{+v1} Gc.Tree.leaf{+v2} _ _ hx _:
      Empty.absurd({Gc.Tree.leaf{v1} == Gc.Tree.leaf{v2} : Tr()}, hx)
    case Gc.Tree.cell{+t0, +d0, +xs0} Gc.Tree.leaf{+v1} Gc.Tree.cell{+t2, +d2, +xs2} _ _ hx _:
      Empty.absurd({Gc.Tree.leaf{v1} == Gc.Tree.cell{t2, d2, xs2} : Tr()}, hx)
    case Gc.Tree.cell{+t0, +d0, +xs0} Gc.Tree.leaf{+v1} Gc.Tree.nil{} _ _ hx _:
      Empty.absurd({Gc.Tree.leaf{v1} == Gc.Tree.nil{} : Tr()}, hx)
    case Gc.Tree.cell{+t0, +d0, +xs0} Gc.Tree.leaf{+v1} Gc.Tree.con{+z2, +xs2} _ _ hx _:
      Empty.absurd({Gc.Tree.leaf{v1} == Gc.Tree.con{z2, xs2} : Tr()}, hx)
    case Gc.Tree.cell{+t0, +d0, +xs0} Gc.Tree.cell{+t1, +d1, +xs1} Gc.Tree.leaf{+v2} _ _ _ hy:
      Empty.absurd({Gc.Tree.cell{t1, d1, xs1} == Gc.Tree.leaf{v2} : Tr()}, hy)
    case Gc.Tree.cell{+t0, +d0, +xs0} Gc.Tree.cell{+t1, +d1, +xs1} Gc.Tree.cell{+t2, +d2, +xs2} p1 p2 Tuple{a1, Tuple{b1, c1}} Tuple{a2, Tuple{b2, c2}}:
      cell.eq(t0, d0, t1, d1, xs1, t2, d2, xs2, a1, b1, a2, b2, rep.one(xs0, xs1, xs2, m, ds, dir, p1, p2, c1, c2))
    case Gc.Tree.cell{+t0, +d0, +xs0} Gc.Tree.cell{+t1, +d1, +xs1} Gc.Tree.nil{} _ _ _ hy:
      Empty.absurd({Gc.Tree.cell{t1, d1, xs1} == Gc.Tree.nil{} : Tr()}, hy)
    case Gc.Tree.cell{+t0, +d0, +xs0} Gc.Tree.cell{+t1, +d1, +xs1} Gc.Tree.con{+z2, +xs2} _ _ _ hy:
      Empty.absurd({Gc.Tree.cell{t1, d1, xs1} == Gc.Tree.con{z2, xs2} : Tr()}, hy)
    case Gc.Tree.cell{+t0, +d0, +xs0} Gc.Tree.nil{} Gc.Tree.leaf{+v2} _ _ hx _:
      Empty.absurd({Gc.Tree.nil{} == Gc.Tree.leaf{v2} : Tr()}, hx)
    case Gc.Tree.cell{+t0, +d0, +xs0} Gc.Tree.nil{} Gc.Tree.cell{+t2, +d2, +xs2} _ _ hx _:
      Empty.absurd({Gc.Tree.nil{} == Gc.Tree.cell{t2, d2, xs2} : Tr()}, hx)
    case Gc.Tree.cell{+t0, +d0, +xs0} Gc.Tree.nil{} Gc.Tree.nil{} _ _ hx _:
      Empty.absurd({Gc.Tree.nil{} == Gc.Tree.nil{} : Tr()}, hx)
    case Gc.Tree.cell{+t0, +d0, +xs0} Gc.Tree.nil{} Gc.Tree.con{+z2, +xs2} _ _ hx _:
      Empty.absurd({Gc.Tree.nil{} == Gc.Tree.con{z2, xs2} : Tr()}, hx)
    case Gc.Tree.cell{+t0, +d0, +xs0} Gc.Tree.con{+z1, +xs1} Gc.Tree.leaf{+v2} _ _ hx _:
      Empty.absurd({Gc.Tree.con{z1, xs1} == Gc.Tree.leaf{v2} : Tr()}, hx)
    case Gc.Tree.cell{+t0, +d0, +xs0} Gc.Tree.con{+z1, +xs1} Gc.Tree.cell{+t2, +d2, +xs2} _ _ hx _:
      Empty.absurd({Gc.Tree.con{z1, xs1} == Gc.Tree.cell{t2, d2, xs2} : Tr()}, hx)
    case Gc.Tree.cell{+t0, +d0, +xs0} Gc.Tree.con{+z1, +xs1} Gc.Tree.nil{} _ _ hx _:
      Empty.absurd({Gc.Tree.con{z1, xs1} == Gc.Tree.nil{} : Tr()}, hx)
    case Gc.Tree.cell{+t0, +d0, +xs0} Gc.Tree.con{+z1, +xs1} Gc.Tree.con{+z2, +xs2} _ _ hx _:
      Empty.absurd({Gc.Tree.con{z1, xs1} == Gc.Tree.con{z2, xs2} : Tr()}, hx)
    case Gc.Tree.nil{} Gc.Tree.leaf{+v1} Gc.Tree.leaf{+v2} _ _ hx _:
      Empty.absurd({Gc.Tree.leaf{v1} == Gc.Tree.leaf{v2} : Tr()}, hx)
    case Gc.Tree.nil{} Gc.Tree.leaf{+v1} Gc.Tree.cell{+t2, +d2, +xs2} _ _ hx _:
      Empty.absurd({Gc.Tree.leaf{v1} == Gc.Tree.cell{t2, d2, xs2} : Tr()}, hx)
    case Gc.Tree.nil{} Gc.Tree.leaf{+v1} Gc.Tree.nil{} _ _ hx _:
      Empty.absurd({Gc.Tree.leaf{v1} == Gc.Tree.nil{} : Tr()}, hx)
    case Gc.Tree.nil{} Gc.Tree.leaf{+v1} Gc.Tree.con{+z2, +xs2} _ _ hx _:
      Empty.absurd({Gc.Tree.leaf{v1} == Gc.Tree.con{z2, xs2} : Tr()}, hx)
    case Gc.Tree.nil{} Gc.Tree.cell{+t1, +d1, +xs1} Gc.Tree.leaf{+v2} _ _ hx _:
      Empty.absurd({Gc.Tree.cell{t1, d1, xs1} == Gc.Tree.leaf{v2} : Tr()}, hx)
    case Gc.Tree.nil{} Gc.Tree.cell{+t1, +d1, +xs1} Gc.Tree.cell{+t2, +d2, +xs2} _ _ hx _:
      Empty.absurd({Gc.Tree.cell{t1, d1, xs1} == Gc.Tree.cell{t2, d2, xs2} : Tr()}, hx)
    case Gc.Tree.nil{} Gc.Tree.cell{+t1, +d1, +xs1} Gc.Tree.nil{} _ _ hx _:
      Empty.absurd({Gc.Tree.cell{t1, d1, xs1} == Gc.Tree.nil{} : Tr()}, hx)
    case Gc.Tree.nil{} Gc.Tree.cell{+t1, +d1, +xs1} Gc.Tree.con{+z2, +xs2} _ _ hx _:
      Empty.absurd({Gc.Tree.cell{t1, d1, xs1} == Gc.Tree.con{z2, xs2} : Tr()}, hx)
    case Gc.Tree.nil{} Gc.Tree.nil{} Gc.Tree.leaf{+v2} _ _ _ hy:
      Empty.absurd({Gc.Tree.nil{} == Gc.Tree.leaf{v2} : Tr()}, hy)
    case Gc.Tree.nil{} Gc.Tree.nil{} Gc.Tree.cell{+t2, +d2, +xs2} _ _ _ hy:
      Empty.absurd({Gc.Tree.nil{} == Gc.Tree.cell{t2, d2, xs2} : Tr()}, hy)
    case Gc.Tree.nil{} Gc.Tree.nil{} Gc.Tree.nil{} _ _ _ _:
      {==}
    case Gc.Tree.nil{} Gc.Tree.nil{} Gc.Tree.con{+z2, +xs2} _ _ _ hy:
      Empty.absurd({Gc.Tree.nil{} == Gc.Tree.con{z2, xs2} : Tr()}, hy)
    case Gc.Tree.nil{} Gc.Tree.con{+z1, +xs1} Gc.Tree.leaf{+v2} _ _ hx _:
      Empty.absurd({Gc.Tree.con{z1, xs1} == Gc.Tree.leaf{v2} : Tr()}, hx)
    case Gc.Tree.nil{} Gc.Tree.con{+z1, +xs1} Gc.Tree.cell{+t2, +d2, +xs2} _ _ hx _:
      Empty.absurd({Gc.Tree.con{z1, xs1} == Gc.Tree.cell{t2, d2, xs2} : Tr()}, hx)
    case Gc.Tree.nil{} Gc.Tree.con{+z1, +xs1} Gc.Tree.nil{} _ _ hx _:
      Empty.absurd({Gc.Tree.con{z1, xs1} == Gc.Tree.nil{} : Tr()}, hx)
    case Gc.Tree.nil{} Gc.Tree.con{+z1, +xs1} Gc.Tree.con{+z2, +xs2} _ _ hx _:
      Empty.absurd({Gc.Tree.con{z1, xs1} == Gc.Tree.con{z2, xs2} : Tr()}, hx)
    case Gc.Tree.con{+z0, +xs0} Gc.Tree.leaf{+v1} Gc.Tree.leaf{+v2} _ _ hx _:
      Empty.absurd({Gc.Tree.leaf{v1} == Gc.Tree.leaf{v2} : Tr()}, hx)
    case Gc.Tree.con{+z0, +xs0} Gc.Tree.leaf{+v1} Gc.Tree.cell{+t2, +d2, +xs2} _ _ hx _:
      Empty.absurd({Gc.Tree.leaf{v1} == Gc.Tree.cell{t2, d2, xs2} : Tr()}, hx)
    case Gc.Tree.con{+z0, +xs0} Gc.Tree.leaf{+v1} Gc.Tree.nil{} _ _ hx _:
      Empty.absurd({Gc.Tree.leaf{v1} == Gc.Tree.nil{} : Tr()}, hx)
    case Gc.Tree.con{+z0, +xs0} Gc.Tree.leaf{+v1} Gc.Tree.con{+z2, +xs2} _ _ hx _:
      Empty.absurd({Gc.Tree.leaf{v1} == Gc.Tree.con{z2, xs2} : Tr()}, hx)
    case Gc.Tree.con{+z0, +xs0} Gc.Tree.cell{+t1, +d1, +xs1} Gc.Tree.leaf{+v2} _ _ hx _:
      Empty.absurd({Gc.Tree.cell{t1, d1, xs1} == Gc.Tree.leaf{v2} : Tr()}, hx)
    case Gc.Tree.con{+z0, +xs0} Gc.Tree.cell{+t1, +d1, +xs1} Gc.Tree.cell{+t2, +d2, +xs2} _ _ hx _:
      Empty.absurd({Gc.Tree.cell{t1, d1, xs1} == Gc.Tree.cell{t2, d2, xs2} : Tr()}, hx)
    case Gc.Tree.con{+z0, +xs0} Gc.Tree.cell{+t1, +d1, +xs1} Gc.Tree.nil{} _ _ hx _:
      Empty.absurd({Gc.Tree.cell{t1, d1, xs1} == Gc.Tree.nil{} : Tr()}, hx)
    case Gc.Tree.con{+z0, +xs0} Gc.Tree.cell{+t1, +d1, +xs1} Gc.Tree.con{+z2, +xs2} _ _ hx _:
      Empty.absurd({Gc.Tree.cell{t1, d1, xs1} == Gc.Tree.con{z2, xs2} : Tr()}, hx)
    case Gc.Tree.con{+z0, +xs0} Gc.Tree.nil{} Gc.Tree.leaf{+v2} _ _ hx _:
      Empty.absurd({Gc.Tree.nil{} == Gc.Tree.leaf{v2} : Tr()}, hx)
    case Gc.Tree.con{+z0, +xs0} Gc.Tree.nil{} Gc.Tree.cell{+t2, +d2, +xs2} _ _ hx _:
      Empty.absurd({Gc.Tree.nil{} == Gc.Tree.cell{t2, d2, xs2} : Tr()}, hx)
    case Gc.Tree.con{+z0, +xs0} Gc.Tree.nil{} Gc.Tree.nil{} _ _ hx _:
      Empty.absurd({Gc.Tree.nil{} == Gc.Tree.nil{} : Tr()}, hx)
    case Gc.Tree.con{+z0, +xs0} Gc.Tree.nil{} Gc.Tree.con{+z2, +xs2} _ _ hx _:
      Empty.absurd({Gc.Tree.nil{} == Gc.Tree.con{z2, xs2} : Tr()}, hx)
    case Gc.Tree.con{+z0, +xs0} Gc.Tree.con{+z1, +xs1} Gc.Tree.leaf{+v2} _ _ _ hy:
      Empty.absurd({Gc.Tree.con{z1, xs1} == Gc.Tree.leaf{v2} : Tr()}, hy)
    case Gc.Tree.con{+z0, +xs0} Gc.Tree.con{+z1, +xs1} Gc.Tree.cell{+t2, +d2, +xs2} _ _ _ hy:
      Empty.absurd({Gc.Tree.con{z1, xs1} == Gc.Tree.cell{t2, d2, xs2} : Tr()}, hy)
    case Gc.Tree.con{+z0, +xs0} Gc.Tree.con{+z1, +xs1} Gc.Tree.nil{} _ _ _ hy:
      Empty.absurd({Gc.Tree.con{z1, xs1} == Gc.Tree.nil{} : Tr()}, hy)
    case Gc.Tree.con{+z0, +xs0} Gc.Tree.con{+z1, +xs1} Gc.Tree.con{+z2, +xs2} Tuple{p1, q1} Tuple{p2, q2} Tuple{a1, b1} Tuple{a2, b2}:
      cons(z1, xs1, z2, xs2, rep.one(z0, z1, z2, m, ds, dir, p1, p2, a1, a2), rep.one(xs0, xs1, xs2, m, ds, dir, q1, q2, b1, b2))

def rep.no(+ds: List<&2, A.Blk>, z: Gc.Tree, y: Gc.Tree, n: No.frame(z), h: A.Rep(ds, z, y)) -> No.frame(y):
  match z y n h:
    case Gc.Tree.leaf{+v1} Gc.Tree.leaf{+v0} _ _:
      Unit{}
    case Gc.Tree.leaf{+v1} Gc.Tree.cell{+t0, +d0, +xs0} _ e:
      Empty.absurd(No.frame(Gc.Tree.cell{t0, d0, xs0}), e)
    case Gc.Tree.leaf{+v1} Gc.Tree.nil{} _ e:
      Empty.absurd(No.frame(Gc.Tree.nil{}), e)
    case Gc.Tree.leaf{+v1} Gc.Tree.con{+z0, +xs0} _ e:
      Empty.absurd(No.frame(Gc.Tree.con{z0, xs0}), e)
    case Gc.Tree.cell{+t1, +d1, +xs1} Gc.Tree.leaf{+v0} _ _:
      Unit{}
    case Gc.Tree.cell{+t1, +d1, +xs1} Gc.Tree.cell{+t0, +d0, +xs0} Tuple{p, q} Tuple{e, Tuple{_, b}}:
      ((%e : {Kind.is_frame(_) == False{} : Bool}; p), rep.no(ds, xs1, xs0, q, b))
    case Gc.Tree.cell{+t1, +d1, +xs1} Gc.Tree.nil{} _ e:
      Empty.absurd(No.frame(Gc.Tree.nil{}), e)
    case Gc.Tree.cell{+t1, +d1, +xs1} Gc.Tree.con{+z0, +xs0} _ e:
      Empty.absurd(No.frame(Gc.Tree.con{z0, xs0}), e)
    case Gc.Tree.nil{} Gc.Tree.leaf{+v0} _ _:
      Unit{}
    case Gc.Tree.nil{} Gc.Tree.cell{+t0, +d0, +xs0} _ e:
      Empty.absurd(No.frame(Gc.Tree.cell{t0, d0, xs0}), e)
    case Gc.Tree.nil{} Gc.Tree.nil{} _ _:
      Unit{}
    case Gc.Tree.nil{} Gc.Tree.con{+z0, +xs0} _ e:
      Empty.absurd(No.frame(Gc.Tree.con{z0, xs0}), e)
    case Gc.Tree.con{+z1, +xs1} Gc.Tree.leaf{+v0} _ _:
      Unit{}
    case Gc.Tree.con{+z1, +xs1} Gc.Tree.cell{+t0, +d0, +xs0} _ e:
      Empty.absurd(No.frame(Gc.Tree.cell{t0, d0, xs0}), e)
    case Gc.Tree.con{+z1, +xs1} Gc.Tree.nil{} _ e:
      Empty.absurd(No.frame(Gc.Tree.nil{}), e)
    case Gc.Tree.con{+z1, +xs1} Gc.Tree.con{+z0, +xs0} Tuple{p, q} Tuple{a, b}:
      (rep.no(ds, z1, z0, p, a), rep.no(ds, xs1, xs0, q, b))

# The trees of values
# -------------------

def list.no(b: Fl.Val, +x: Gc.Tree, +y: Gc.Tree, hx: No.frame(x), hy: No.frame(y)) -> No.frame(Re.List.tree(b, x, y)):
  match b:
    case Fl.Val.nil{}:
      hx
    case Fl.Val.lab{_}:
      ({==}, (hx, (hy, Unit{})))
    case Fl.Val.rfl{}:
      ({==}, (hx, (hy, Unit{})))
    case Fl.Val.opq{}:
      ({==}, (hx, (hy, Unit{})))
    case Fl.Val.nat{_}:
      ({==}, (hx, (hy, Unit{})))
    case Fl.Val.u32{_}:
      ({==}, (hx, (hy, Unit{})))
    case Fl.Val.word{_, _}:
      ({==}, (hx, (hy, Unit{})))
    case Fl.Val.odd{_}:
      ({==}, (hx, (hy, Unit{})))
    case Fl.Val.tup{_, _, _}:
      ({==}, (hx, (hy, Unit{})))
    case Fl.Val.ctor{_, _}:
      ({==}, (hx, (hy, Unit{})))
    case Fl.Val.fun{_, _}:
      ({==}, (hx, (hy, Unit{})))
    case Fl.Val.exp{_, _}:
      ({==}, (hx, (hy, Unit{})))
    case Fl.Val.con{_, _}:
      ({==}, (hx, (hy, Unit{})))

def ctor.no(n: Nat, +k: List<&2, Word(8n)>, +d: Bool, +xs: Gc.Tree, h: No.frame(xs)) -> No.frame(Re.Ctor.tree(n, k, d, xs)):
  match n:
    case 0n:
      Unit{}
    case 1n+_:
      ({==}, h)

def held.no(n: Nat, +w: Nt.Wd, +t: Nt.Cell, +f: Nt.Fn, +xs: Gc.Tree, no: {Kind.is_frame(t) == False{} : Bool}, h: No.frame(xs)) -> No.frame(Re.Held.tree(n, w, t, f, xs)):
  match n:
    case 0n:
      Unit{}
    case 1n+_:
      (no, (Unit{}, h))

def value(v: Fl.Val, in: Bool) -> No.frame(Re.Val.tree(v, in)):
  match v in:
    case Fl.Val.con{+a, +b} True{}:
      (value(a, False{}), value(b, True{}))
    case Fl.Val.con{+a, +b} False{}:
      list.no(b, Re.Val.tree(a, False{}), Re.Val.tree(b, False{}), value(a, False{}), value(b, False{}))
    case Fl.Val.nil{} True{}:
      Unit{}
    case Fl.Val.nil{} False{}:
      Unit{}
    case Fl.Val.tup{+q, +a, +b} True{}:
      ({==}, (value(a, False{}), (value(b, False{}), Unit{})))
    case Fl.Val.tup{+q, +a, +b} False{}:
      ({==}, (value(a, False{}), (value(b, False{}), Unit{})))
    case Fl.Val.ctor{+k, +vs} True{}:
      ctor.no(Fl.Val.length(vs), k, Fl.Val.is_data(Fl.Val.ctor{k, vs}), Re.Val.tree(vs, True{}), value(vs, True{}))
    case Fl.Val.ctor{+k, +vs} False{}:
      ctor.no(Fl.Val.length(vs), k, Fl.Val.is_data(Fl.Val.ctor{k, vs}), Re.Val.tree(vs, True{}), value(vs, True{}))
    case Fl.Val.fun{+f, +vs} True{}:
      held.no(Fl.Val.length(vs), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, Re.Val.tree(vs, True{}), {==}, value(vs, True{}))
    case Fl.Val.fun{+f, +vs} False{}:
      held.no(Fl.Val.length(vs), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, Re.Val.tree(vs, True{}), {==}, value(vs, True{}))
    case Fl.Val.exp{+f, +vs} True{}:
      held.no(Fl.Val.length(vs), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, Re.Val.tree(vs, True{}), {==}, value(vs, True{}))
    case Fl.Val.exp{+f, +vs} False{}:
      held.no(Fl.Val.length(vs), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, Re.Val.tree(vs, True{}), {==}, value(vs, True{}))
    case Fl.Val.lab{_} True{}:
      Unit{}
    case Fl.Val.lab{_} False{}:
      Unit{}
    case Fl.Val.rfl{} True{}:
      Unit{}
    case Fl.Val.rfl{} False{}:
      Unit{}
    case Fl.Val.opq{} True{}:
      Unit{}
    case Fl.Val.opq{} False{}:
      Unit{}
    case Fl.Val.nat{_} True{}:
      Unit{}
    case Fl.Val.nat{_} False{}:
      Unit{}
    case Fl.Val.u32{_} True{}:
      Unit{}
    case Fl.Val.u32{_} False{}:
      Unit{}
    case Fl.Val.word{_, _} True{}:
      Unit{}
    case Fl.Val.word{_, _} False{}:
      Unit{}
    case Fl.Val.odd{_} True{}:
      Unit{}
    case Fl.Val.odd{_} False{}:
      Unit{}

# One word
# --------

def same(+z: Gc.Tree, +u: Gc.Tree, +y: Gc.Tree, +x: Gc.Tree, +m: Mem(), +new: Spots(), +old: Spots(), +w: Nt.Wd, +ds: List<&2, A.Blk>, +dir: Ah.Dir.of(m, ds), +n: No.frame(z), p: Ak.Pure(z), q: Ak.Pure(u), +r: A.Rep(ds, z, y), s: A.Rep(ds, u, x),
  h: Gc.Holds(y, m, new, old, w), g: Gc.Holds(x, m, new, old, w)) -> {z == u : Tr()}:
  rep.one(y, z, u, m, ds, dir, p, q, r, (%Equal.sym(Tr(), y, x, once(y, x, Gc.At.word{w}, m, new, old, new, old, rep.no(ds, z, y, n, r), Unit{}, h, g)) : A.Rep(ds, u, _); s))

# FACT: one word holds one tree
def tree(+z: Gc.Tree, +u: Gc.Tree, +m: Mem(), +new: Spots(), +old: Spots(), +w: Nt.Wd, +n: No.frame(z), p: Ak.Pure(z), q: Ak.Pure(u), h: Ah.Holds(z, m, new, old, w), g: Ah.Holds(u, m, new, old, w)) -> {z == u : Tr()}:
  match h g:
    case Inl{a} Inl{b}:
      once(z, u, Gc.At.word{w}, m, new, old, new, old, n, Unit{}, a, b)
    case Inl{a} Inr{Tuple{+ds, Tuple{+dir, Tuple{+x, Tuple{s, b}}}}}:
      same(z, u, z, x, m, new, old, w, ds, dir, n, p, q, Ah.rep.refl(ds, z), s, a, b)
    case Inr{Tuple{+ds, Tuple{+dir, Tuple{+y, Tuple{+r, a}}}}} Inl{b}:
      same(z, u, y, u, m, new, old, w, ds, dir, n, p, q, r, Ah.rep.refl(ds, u), a, b)
    case Inr{Tuple{+ds, Tuple{+dir, Tuple{+y, Tuple{+r, a}}}}} Inr{Tuple{+es, Tuple{+dir2, Tuple{+x, Tuple{s, b}}}}}:
      same(z, u, y, x, m, new, old, w, ds, dir, n, p, q, r, (%Ah.dir.of.same(m, es, ds, dir2, dir) : A.Rep(_, u, x); s), a, b)

# FACT: so it holds the tree of one value
def word(+v: Fl.Val, +u: Fl.Val, +m: Mem(), +new: Spots(), +old: Spots(), +w: Nt.Wd, h: Ah.Holds(Re.Tree.of(v), m, new, old, w), g: Ah.Holds(Re.Tree.of(u), m, new, old, w)) -> {Re.Tree.of(v) == Re.Tree.of(u) : Tr()}:
  tree(Re.Tree.of(v), Re.Tree.of(u), m, new, old, w, value(v, False{}), Pu.value(v, False{}), Pu.value(u, False{}), h, g)
