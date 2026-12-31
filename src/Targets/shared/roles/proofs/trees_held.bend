# A word of the memory holds one tree
# ===================================
#
# This is so for trees with no word of an array (Ak.Pure) and no frame (Bare): a flat array can stand for a cell, and what the
# bottom frame has can be any words. The trees of values are such trees.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../Compiler/Runtime/proofs/arr_state.bend as As
import ../../../../Compiler/Runtime/proofs/arr_get.bend as Ag
import ../../../../Compiler/Runtime/proofs/arr_kept.bend as Ak
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Select/proofs/rel_pure.bend as Rp
import ./trees_one.bend as O

def Mem() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

# No frames
# ---------

def Cell.is_bare(t: Nt.Cell) -> Bool:
  match t:
    case Nt.Cell.frame{}:
      False{}
    case _:
      True{}

# no cell of the tree is a frame
def Bare(x: Gc.Tree) -> Data:
  match x:
    case Gc.Tree.leaf{_}:
      Unit
    case Gc.Tree.nil{}:
      Unit
    case Gc.Tree.con{y, rest}:
      Gc.And(Bare(y), Bare(rest))
    case Gc.Tree.cell{t, _, xs}:
      Gc.And({Cell.is_bare(t) == True{} : Bool}, Bare(xs))

def bare.ctor(n: Nat, +k: List<&2, Word(8n)>, +d: Bool, +xs: Gc.Tree, h: Bare(xs)) -> Bare(Re.Ctor.tree(n, k, d, xs)):
  match n:
    case 0n:
      Unit{}
    case 1n+_:
      ({==}, h)

def bare.held(n: Nat, +w: Nt.Wd, +t: Nt.Cell, +f: Nt.Fn, +xs: Gc.Tree, t0: {Cell.is_bare(t) == True{} : Bool}, h: Bare(xs)) -> Bare(Re.Held.tree(n, w, t, f, xs)):
  match n:
    case 0n:
      Unit{}
    case 1n+_:
      (t0, (Unit{}, h))

def bare.list(b: Fl.Val, +x: Gc.Tree, +y: Gc.Tree, hx: Bare(x), hy: Bare(y)) -> Bare(Re.List.tree(b, x, y)):
  match b:
    case Fl.Val.nil{}:
      hx
    case Fl.Val.lab{_}:
      ({==}, (hx, (hy, Unit{})))
    case Fl.Val.rfl{}:
      ({==}, (hx, (hy, Unit{})))
    case Fl.Val.opq{}:
      ({==}, (hx, (hy, Unit{})))
    case Fl.Val.tup{_, _, _}:
      ({==}, (hx, (hy, Unit{})))
    case Fl.Val.ctor{_, _}:
      ({==}, (hx, (hy, Unit{})))
    case Fl.Val.nat{_}:
      ({==}, (hx, (hy, Unit{})))
    case Fl.Val.u32{_}:
      ({==}, (hx, (hy, Unit{})))
    case Fl.Val.word{_, _}:
      ({==}, (hx, (hy, Unit{})))
    case Fl.Val.odd{_}:
      ({==}, (hx, (hy, Unit{})))
    case Fl.Val.fun{_, _}:
      ({==}, (hx, (hy, Unit{})))
    case Fl.Val.exp{_, _}:
      ({==}, (hx, (hy, Unit{})))
    case Fl.Val.con{_, _}:
      ({==}, (hx, (hy, Unit{})))

# LAW: the tree of a value has no frame
def value.bare(v: Fl.Val, in: Bool) -> Bare(Re.Val.tree(v, in)):
  match v in:
    case Fl.Val.con{+a, +b} True{}:
      (value.bare(a, False{}), value.bare(b, True{}))
    case Fl.Val.con{+a, +b} False{}:
      bare.list(b, Re.Val.tree(a, False{}), Re.Val.tree(b, False{}), value.bare(a, False{}), value.bare(b, False{}))
    case Fl.Val.nil{} True{}:
      Unit{}
    case Fl.Val.nil{} False{}:
      Unit{}
    case Fl.Val.tup{_, +a, +b} _:
      ({==}, (value.bare(a, False{}), (value.bare(b, False{}), Unit{})))
    case Fl.Val.ctor{+k, +vs} _:
      bare.ctor(Fl.Val.length(vs), k, Fl.Val.is_data(Fl.Val.ctor{k, vs}), Re.Val.tree(vs, True{}), value.bare(vs, True{}))
    case Fl.Val.fun{+f, +vs} _:
      bare.held(Fl.Val.length(vs), Nt.Wd.fun{f}, Nt.Cell.fun{}, f, Re.Val.tree(vs, True{}), {==}, value.bare(vs, True{}))
    case Fl.Val.exp{+f, +vs} _:
      bare.held(Fl.Val.length(vs), Nt.Wd.exp{f}, Nt.Cell.exp{}, f, Re.Val.tree(vs, True{}), {==}, value.bare(vs, True{}))
    case Fl.Val.lab{_} _:
      Unit{}
    case Fl.Val.rfl{} _:
      Unit{}
    case Fl.Val.opq{} _:
      Unit{}
    case Fl.Val.nat{_} _:
      Unit{}
    case Fl.Val.u32{U32{_}} _:
      Unit{}
    case Fl.Val.word{_, _} _:
      Unit{}
    case Fl.Val.odd{_} _:
      Unit{}

# One word
# --------

def cell.con(+t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +u: Nt.Cell, +e: Bool, +ys: Gc.Tree, a: {t == u : Nt.Cell}, b: {d == e : Bool}, c: {xs == ys : Gc.Tree}) -> {Gc.Tree.cell{t, d, xs} == Gc.Tree.cell{u, e, ys} : Gc.Tree}:
  %Equal.sym(Nt.Cell, t, u, a) : {Gc.Tree.cell{_, d, xs} == Gc.Tree.cell{u, e, ys} : Gc.Tree}
  %Equal.sym(Bool, d, e, b) : {Gc.Tree.cell{u, _, xs} == Gc.Tree.cell{u, e, ys} : Gc.Tree}
  Equal.cong(Gc.Tree, Gc.Tree, z => Gc.Tree.cell{u, e, z}, xs, ys, c)

def tree.con(+x: Gc.Tree, +xs: Gc.Tree, +y: Gc.Tree, +ys: Gc.Tree, a: {x == y : Gc.Tree}, b: {xs == ys : Gc.Tree}) -> {Gc.Tree.con{x, xs} == Gc.Tree.con{y, ys} : Gc.Tree}:
  K.cong2(Gc.Tree, Gc.Tree, Gc.Tree, p => q => Gc.Tree.con{p, q}, x, y, xs, ys, a, b)

def Wd.cell(w: Nt.Wd) -> Nt.Cell:
  match w:
    case Nt.Wd.ptr{t, _, _, _}:
      t
    case _:
      Nt.Cell.con{}

def Wd.data(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.ptr{_, d, _, _}:
      d
    case _:
      False{}

def Wd.addr(w: Nt.Wd) -> Nat:
  match w:
    case Nt.Wd.ptr{_, _, a, _}:
      a
    case _:
      0n

def Wd.count(w: Maybe<&2, Nt.Wd>) -> Nat:
  match w:
    case Some{Nt.Wd.num{n}}:
      n
    case _:
      0n

# where a list is, in some spaces
def Kids(+xs: Gc.Tree, +m: Mem(), +a: Nat) -> Data:
  Hp.Ex(Spots(), new => Hp.Ex(Spots(), old => Gc.Holds.at(xs, m, new, old, Gc.At.list{a})))

def frame.no(-G: Data, +t: Nt.Cell, b: {Cell.is_bare(t) == True{} : Bool}, e: {t == Nt.Cell.frame{} : Nt.Cell}) -> G:
  K.ff(G, (%e : {Cell.is_bare(_) == True{} : Bool}; b))

# what the word of a cell says of it
def Opened(+t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +m: Mem(), +w: Nt.Wd) -> Data:
  Gc.And({t == Wd.cell(w) : Nt.Cell}, Gc.And({d == Wd.data(w) : Bool}, Gc.And({Gc.Tree.count(xs) == Wd.count(Nt.Op.size.of(Wd.cell(w), Nt.Mem.get(m, Wd.addr(w)))) : Nat}, Kids(xs, m, Wd.addr(w)))))

def opened.kids(+t: Nt.Cell, +xs: Gc.Tree, +m: Mem(), +new: Spots(), +old: Spots(), +a: Nat, b: {Cell.is_bare(t) == True{} : Bool}, h: Kp.Where(t, xs, m, new, old, a)) -> Kids(xs, m, a):
  match h:
    case Inl{Tuple{_, g}}:
      (new, (old, g))
    case Inr{Inl{Tuple{_, g}}}:
      (Nil{}, (Gc.Spots.gen(old, a), g))
    case Inr{Inr{Tuple{e, _}}}:
      frame.no(Kids(xs, m, a), t, b, e)

def opened.at(+t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +m: Mem(), +new: Spots(), +old: Spots(), +w: Nt.Wd, +b: {Cell.is_bare(t) == True{} : Bool},
  h: Hp.Ex(Nat, a => Hp.Ex(Bool, o => Gc.And({w == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}, Kp.Cell.in(t, xs, m, new, old, a))))) -> Opened(t, d, xs, m, w):
  (+a, (+o, (+e, (s, (_, k))))) = h
  %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : Opened(t, d, xs, m, _)
  ({==}, ({==}, (Equal.cong(Maybe<&2, Nt.Wd>, Nat, x => Wd.count(x), Some{Nt.Wd.num{Gc.Tree.count(xs)}}, Nt.Op.size.of(t, Nt.Mem.get(m, a)), Equal.sym(Maybe<&2, Nt.Wd>, Nt.Op.size.of(t, Nt.Mem.get(m, a)), Some{Nt.Wd.num{Gc.Tree.count(xs)}}, s)),
    opened.kids(t, xs, m, new, old, a, b, k))))

def opened(+t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +m: Mem(), +new: Spots(), +old: Spots(), +w: Nt.Wd, +b: {Cell.is_bare(t) == True{} : Bool}, h: Gc.Holds(Gc.Tree.cell{t, d, xs}, m, new, old, w)) -> Opened(t, d, xs, m, w):
  opened.at(t, d, xs, m, new, old, w, b, Kp.cell.inv(t, d, xs, m, new, old, w, h))

# a word with a cell is no plain one
def leaf.no.at(-G: Data, +t: Nt.Cell, +d: Bool, +w: Nt.Wd, p: {Gc.Wd.is_plain(w) == True{} : Bool}, h: Hp.Ex(Nat, a => Hp.Ex(Bool, u => {w == Nt.Wd.ptr{t, d, a, u} : Nt.Wd}))) -> G:
  (_, (_, e)) = h
  K.ff(G, (%e : {Gc.Wd.is_plain(_) == True{} : Bool}; p))

def leaf.no(-G: Data, +v: Nt.Wd, +t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +m: Mem(), +new: Spots(), +old: Spots(), +w: Nt.Wd, h: Gc.And({v == w : Nt.Wd}, {Gc.Wd.is_plain(w) == True{} : Bool}), g: Gc.Holds(Gc.Tree.cell{t, d, xs}, m, new, old, w)) -> G:
  (_, p) = h
  leaf.no.at(G, t, d, w, p, Ah.ptr.of(t, d, xs, m, new, old, w, g))

def leaf.one(+v: Nt.Wd, +u: Nt.Wd, +w: Nt.Wd, h: Gc.And({v == w : Nt.Wd}, {Gc.Wd.is_plain(w) == True{} : Bool}), g: Gc.And({u == w : Nt.Wd}, {Gc.Wd.is_plain(w) == True{} : Bool})) -> {Gc.Tree.leaf{v} == Gc.Tree.leaf{u} : Gc.Tree}:
  (a, _) = h
  (b, _) = g
  Equal.cong(Nt.Wd, Gc.Tree, x => Gc.Tree.leaf{x}, v, u, Equal.trans(Nt.Wd, v, w, u, a, Equal.sym(Nt.Wd, u, w, b)))

# lists at one address have as many trees
def Even(+x: Gc.Tree, +y: Gc.Tree, p: Gc.At) -> Data:
  match p:
    case Gc.At.word{_}:
      Unit
    case Gc.At.list{_}:
      {Gc.Tree.count(x) == Gc.Tree.count(y) : Nat}

# what is said of the words of a cell
def Below(+xs: Gc.Tree, +m: Mem()) -> Type:
  @+y: Gc.Tree -> @+n1: Spots() -> @+o1: Spots() -> @+n2: Spots() -> @+o2: Spots() -> @+a: Nat -> Bare(y) -> Even(xs, y, Gc.At.list{a}) ->
    Gc.Holds.at(xs, m, n1, o1, Gc.At.list{a}) -> Gc.Holds.at(y, m, n2, o2, Gc.At.list{a}) -> {xs == y : Gc.Tree}

def kids.one(+xs: Gc.Tree, +ys: Gc.Tree, +m: Mem(), +a: Nat, below: Below(xs, m), b: Bare(ys), +e: {Gc.Tree.count(xs) == Gc.Tree.count(ys) : Nat}, h: Kids(xs, m, a), g: Kids(ys, m, a)) -> {xs == ys : Gc.Tree}:
  (+n1, (+o1, k)) = h
  (+n2, (+o2, l)) = g
  below(ys, n1, o1, n2, o2, a, b, e, k, l)

def cells.one(+t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +u: Nt.Cell, +e: Bool, +ys: Gc.Tree, +m: Mem(), +w: Nt.Wd, below: Below(xs, m), b: Bare(ys), h: Opened(t, d, xs, m, w), g: Opened(u, e, ys, m, w)) -> {Gc.Tree.cell{t, d, xs} == Gc.Tree.cell{u, e, ys} : Gc.Tree}:
  (a1, (a2, (a3, a4))) = h
  (b1, (b2, (b3, b4))) = g
  +n = Wd.count(Nt.Op.size.of(Wd.cell(w), Nt.Mem.get(m, Wd.addr(w))))
  cell.con(t, d, xs, u, e, ys, Equal.trans(Nt.Cell, t, Wd.cell(w), u, a1, Equal.sym(Nt.Cell, u, Wd.cell(w), b1)), Equal.trans(Bool, d, Wd.data(w), e, a2, Equal.sym(Bool, e, Wd.data(w), b2)),
    kids.one(xs, ys, m, Wd.addr(w), below, b, Equal.trans(Nat, Gc.Tree.count(xs), n, Gc.Tree.count(ys), a3, Equal.sym(Nat, Gc.Tree.count(ys), n, b3)), a4, b4))

# trees at one place are one tree
def at.one(x: Gc.Tree, y: Gc.Tree, +m: Mem(), +n1: Spots(), +o1: Spots(), +n2: Spots(), +o2: Spots(), p: Gc.At, bx: Bare(x), by: Bare(y), e: Even(x, y, p), h: Gc.Holds.at(x, m, n1, o1, p), g: Gc.Holds.at(y, m, n2, o2, p)) -> {x == y : Gc.Tree}:
  match x y p bx by e h g:
    case Gc.Tree.leaf{+v1} Gc.Tree.leaf{+v2} Gc.At.word{+w} _ _ _ h0 g0:
      leaf.one(v1, v2, w, h0, g0)
    case Gc.Tree.leaf{+v1} Gc.Tree.leaf{+v2} Gc.At.list{+a} _ _ _ h0 _:
      Empty.absurd({Gc.Tree.leaf{v1} == Gc.Tree.leaf{v2} : Gc.Tree}, h0)
    case Gc.Tree.leaf{+v1} Gc.Tree.cell{+t2, +d2, +k2} Gc.At.word{+w} _ _ _ h0 g0:
      leaf.no({Gc.Tree.leaf{v1} == Gc.Tree.cell{t2, d2, k2} : Gc.Tree}, v1, t2, d2, k2, m, n2, o2, w, h0, g0)
    case Gc.Tree.leaf{+v1} Gc.Tree.cell{+t2, +d2, +k2} Gc.At.list{+a} _ _ _ h0 _:
      Empty.absurd({Gc.Tree.leaf{v1} == Gc.Tree.cell{t2, d2, k2} : Gc.Tree}, h0)
    case Gc.Tree.leaf{+v1} Gc.Tree.nil{} Gc.At.word{+w} _ _ _ _ h0:
      Empty.absurd({Gc.Tree.leaf{v1} == Gc.Tree.nil{} : Gc.Tree}, h0)
    case Gc.Tree.leaf{+v1} Gc.Tree.nil{} Gc.At.list{+a} _ _ _ h0 _:
      Empty.absurd({Gc.Tree.leaf{v1} == Gc.Tree.nil{} : Gc.Tree}, h0)
    case Gc.Tree.leaf{+v1} Gc.Tree.con{+x2, +xs2} Gc.At.word{+w} _ _ _ _ h0:
      Empty.absurd({Gc.Tree.leaf{v1} == Gc.Tree.con{x2, xs2} : Gc.Tree}, h0)
    case Gc.Tree.leaf{+v1} Gc.Tree.con{+x2, +xs2} Gc.At.list{+a} _ _ _ h0 _:
      Empty.absurd({Gc.Tree.leaf{v1} == Gc.Tree.con{x2, xs2} : Gc.Tree}, h0)
    case Gc.Tree.cell{+t1, +d1, +k1} Gc.Tree.leaf{+v2} Gc.At.word{+w} _ _ _ h0 g0:
      leaf.no({Gc.Tree.cell{t1, d1, k1} == Gc.Tree.leaf{v2} : Gc.Tree}, v2, t1, d1, k1, m, n1, o1, w, g0, h0)
    case Gc.Tree.cell{+t1, +d1, +k1} Gc.Tree.leaf{+v2} Gc.At.list{+a} _ _ _ h0 _:
      Empty.absurd({Gc.Tree.cell{t1, d1, k1} == Gc.Tree.leaf{v2} : Gc.Tree}, h0)
    case Gc.Tree.cell{+t1, +d1, +k1} Gc.Tree.cell{+t2, +d2, +k2} Gc.At.word{+w} Tuple{+f1, +c1} Tuple{f2, c2} _ h0 g0:
      cells.one(t1, d1, k1, t2, d2, k2, m, w, +z => +n3 => +o3 => +n4 => +o4 => +a0 => bz => e0 => h1 => g1 => at.one(k1, z, m, n3, o3, n4, o4, Gc.At.list{a0}, c1, bz, e0, h1, g1), c2, opened(t1, d1, k1, m, n1, o1, w, f1, h0), opened(t2, d2, k2, m, n2, o2, w, f2, g0))
    case Gc.Tree.cell{+t1, +d1, +k1} Gc.Tree.cell{+t2, +d2, +k2} Gc.At.list{+a} _ _ _ h0 _:
      Empty.absurd({Gc.Tree.cell{t1, d1, k1} == Gc.Tree.cell{t2, d2, k2} : Gc.Tree}, h0)
    case Gc.Tree.cell{+t1, +d1, +k1} Gc.Tree.nil{} Gc.At.word{+w} _ _ _ _ h0:
      Empty.absurd({Gc.Tree.cell{t1, d1, k1} == Gc.Tree.nil{} : Gc.Tree}, h0)
    case Gc.Tree.cell{+t1, +d1, +k1} Gc.Tree.nil{} Gc.At.list{+a} _ _ _ h0 _:
      Empty.absurd({Gc.Tree.cell{t1, d1, k1} == Gc.Tree.nil{} : Gc.Tree}, h0)
    case Gc.Tree.cell{+t1, +d1, +k1} Gc.Tree.con{+x2, +xs2} Gc.At.word{+w} _ _ _ _ h0:
      Empty.absurd({Gc.Tree.cell{t1, d1, k1} == Gc.Tree.con{x2, xs2} : Gc.Tree}, h0)
    case Gc.Tree.cell{+t1, +d1, +k1} Gc.Tree.con{+x2, +xs2} Gc.At.list{+a} _ _ _ h0 _:
      Empty.absurd({Gc.Tree.cell{t1, d1, k1} == Gc.Tree.con{x2, xs2} : Gc.Tree}, h0)
    case Gc.Tree.nil{} Gc.Tree.leaf{+v2} Gc.At.word{+w} _ _ _ h0 _:
      Empty.absurd({Gc.Tree.nil{} == Gc.Tree.leaf{v2} : Gc.Tree}, h0)
    case Gc.Tree.nil{} Gc.Tree.leaf{+v2} Gc.At.list{+a} _ _ _ _ h0:
      Empty.absurd({Gc.Tree.nil{} == Gc.Tree.leaf{v2} : Gc.Tree}, h0)
    case Gc.Tree.nil{} Gc.Tree.cell{+t2, +d2, +k2} Gc.At.word{+w} _ _ _ h0 _:
      Empty.absurd({Gc.Tree.nil{} == Gc.Tree.cell{t2, d2, k2} : Gc.Tree}, h0)
    case Gc.Tree.nil{} Gc.Tree.cell{+t2, +d2, +k2} Gc.At.list{+a} _ _ _ _ h0:
      Empty.absurd({Gc.Tree.nil{} == Gc.Tree.cell{t2, d2, k2} : Gc.Tree}, h0)
    case Gc.Tree.nil{} Gc.Tree.nil{} Gc.At.word{+w} _ _ _ h0 _:
      Empty.absurd({Gc.Tree.nil{} == Gc.Tree.nil{} : Gc.Tree}, h0)
    case Gc.Tree.nil{} Gc.Tree.nil{} Gc.At.list{+a} _ _ _ _ _:
      {==}
    case Gc.Tree.nil{} Gc.Tree.con{+x2, +xs2} Gc.At.word{+w} _ _ _ h0 _:
      Empty.absurd({Gc.Tree.nil{} == Gc.Tree.con{x2, xs2} : Gc.Tree}, h0)
    case Gc.Tree.nil{} Gc.Tree.con{+x2, +xs2} Gc.At.list{+a} _ _ e0 _ _:
      K.zero.succ({Gc.Tree.nil{} == Gc.Tree.con{x2, xs2} : Gc.Tree}, Gc.Tree.count(xs2), e0)
    case Gc.Tree.con{+x1, +xs1} Gc.Tree.leaf{+v2} Gc.At.word{+w} _ _ _ h0 _:
      Empty.absurd({Gc.Tree.con{x1, xs1} == Gc.Tree.leaf{v2} : Gc.Tree}, h0)
    case Gc.Tree.con{+x1, +xs1} Gc.Tree.leaf{+v2} Gc.At.list{+a} _ _ _ _ h0:
      Empty.absurd({Gc.Tree.con{x1, xs1} == Gc.Tree.leaf{v2} : Gc.Tree}, h0)
    case Gc.Tree.con{+x1, +xs1} Gc.Tree.cell{+t2, +d2, +k2} Gc.At.word{+w} _ _ _ h0 _:
      Empty.absurd({Gc.Tree.con{x1, xs1} == Gc.Tree.cell{t2, d2, k2} : Gc.Tree}, h0)
    case Gc.Tree.con{+x1, +xs1} Gc.Tree.cell{+t2, +d2, +k2} Gc.At.list{+a} _ _ _ _ h0:
      Empty.absurd({Gc.Tree.con{x1, xs1} == Gc.Tree.cell{t2, d2, k2} : Gc.Tree}, h0)
    case Gc.Tree.con{+x1, +xs1} Gc.Tree.nil{} Gc.At.word{+w} _ _ _ h0 _:
      Empty.absurd({Gc.Tree.con{x1, xs1} == Gc.Tree.nil{} : Gc.Tree}, h0)
    case Gc.Tree.con{+x1, +xs1} Gc.Tree.nil{} Gc.At.list{+a} _ _ e0 _ _:
      K.zero.succ({Gc.Tree.con{x1, xs1} == Gc.Tree.nil{} : Gc.Tree}, Gc.Tree.count(xs1), Equal.sym(Nat, 1n+Gc.Tree.count(xs1), 0n, e0))
    case Gc.Tree.con{+x1, +xs1} Gc.Tree.con{+x2, +xs2} Gc.At.word{+w} _ _ _ h0 _:
      Empty.absurd({Gc.Tree.con{x1, xs1} == Gc.Tree.con{x2, xs2} : Gc.Tree}, h0)
    case Gc.Tree.con{+x1, +xs1} Gc.Tree.con{+x2, +xs2} Gc.At.list{+a} Tuple{b1, c1} Tuple{b2, c2} e0 Tuple{h1, h2} Tuple{g1, g2}:
      tree.con(x1, xs1, x2, xs2, at.one(x1, x2, m, n1, o1, n2, o2, Gc.At.word{Nt.Mem.get(m, a)}, b1, b2, Unit{}, h1, g1), at.one(xs1, xs2, m, n1, o1, n2, o2, Gc.At.list{1n+a}, c1, c2, K.succ.inj(Gc.Tree.count(xs1), Gc.Tree.count(xs2), e0), h2, g2))

# Flat arrays
# -----------

# what an array of the directory ds stands for
def Knows(+ds: List<&2, A.Blk>) -> Data:
  Hp.Ex(Nt.Wd, f => Gc.And(Ag.Reads(ds, f), A.Dir.in(ds, Nt.Flat.ws(f))))

def flat.dir(+f: Nt.Wd, +ds: List<&2, A.Blk>, +max: Nat, h: A.Flat.is(f, ds, max)) -> A.Dir.in(ds, Nt.Flat.ws(f)):
  (in, _) = h
  in

def knows.of(+ds: List<&2, A.Blk>, +f: Nt.Wd, +max: Nat, +most: Gc.Le(max, U32.to_nat(Gc.Pages.most())), +h: A.Flat.is(f, ds, max)) -> Knows(ds):
  (f, (Ag.flat.reads(ds, f, max, As.flat.cap(f, ds, max, most, h), h), flat.dir(f, ds, max, h)))

def knows(+m: Mem(), +ds: List<&2, A.Blk>, h: Ah.Dir.of(m, ds)) -> Knows(ds):
  (+max, (+most, +flat)) = h
  knows.of(ds, Nt.Mem.get(m, Nt.Flat.at()), max, Ft.upto.le(max, Gc.Pages.most(), most), flat)

# a tree with no array is not at the word of one
def leaf.arr(-G: Data, +ds: List<&2, A.Blk>, +v: Nt.Wd, +w: Nt.Wd, +z: Gc.Tree, p: {Gc.Wd.is_arr(v) == False{} : Bool}, e: {v == w : Nt.Wd}, h: Ak.Arr.of(ds, z, w)) -> G:
  (_, (_, (_, (_, (g, _))))) = h
  K.ft(G, (%g : {Gc.Wd.is_arr(_) == False{} : Bool}; %e : {Gc.Wd.is_arr(_) == False{} : Bool}; p))

def arrs.at(+ds: List<&2, A.Blk>, +f: Nt.Wd, +rd: Ag.Reads(ds, f), +in: A.Dir.in(ds, Nt.Flat.ws(f)), +y: Gc.Tree, +z: Gc.Tree, +a: Nat, +s: Nat, +k: Nat, +u: Bool, +b: Nat, +t: Nat, +j: Nat, +o: Bool,
  +e: {Nt.Wd.arr{a, s, k, u} == Nt.Wd.arr{b, t, j, o} : Nt.Wd}, h: A.Arr(ds, a, s, k, y), g: A.Arr(ds, b, t, j, z)) -> {y == z : Gc.Tree}:
  Ak.arr.same(ds, f, rd, in, b, t, j, y, z,
    (%Equal.cong(Nt.Wd, Nat, w => Ak.Wd.at(w), Nt.Wd.arr{a, s, k, u}, Nt.Wd.arr{b, t, j, o}, e) : A.Arr(ds, _, t, j, y);
     %Equal.cong(Nt.Wd, Nat, w => Ak.Wd.from(w), Nt.Wd.arr{a, s, k, u}, Nt.Wd.arr{b, t, j, o}, e) : A.Arr(ds, a, _, j, y);
     %Equal.cong(Nt.Wd, Nat, w => Ak.Wd.size(w), Nt.Wd.arr{a, s, k, u}, Nt.Wd.arr{b, t, j, o}, e) : A.Arr(ds, a, s, _, y); h), g)

def arrs.one(+ds: List<&2, A.Blk>, +y: Gc.Tree, +z: Gc.Tree, +w: Nt.Wd, k: Knows(ds), h: Ak.Arr.of(ds, y, w), g: Ak.Arr.of(ds, z, w)) -> {y == z : Gc.Tree}:
  (+f, (+rd, +in)) = k
  (+a, (+s, (+i, (+u, (+e1, h1))))) = h
  (+b, (+t, (+j, (+o, (+e2, g1))))) = g
  arrs.at(ds, f, rd, in, y, z, a, s, i, u, b, t, j, o, K.sym_trans(Nt.Wd, w, Nt.Wd.arr{a, s, i, u}, Nt.Wd.arr{b, t, j, o}, e1, e2), h1, g1)

# trees that one tree stands for are one tree
def rep.one(+ds: List<&2, A.Blk>, +k: Knows(ds), x: Gc.Tree, z: Gc.Tree, y: Gc.Tree, px: Ak.Pure(x), pz: Ak.Pure(z), h: A.Rep(ds, x, y), g: A.Rep(ds, z, y)) -> {x == z : Gc.Tree}:
  match x z y px pz h g:
    case Gc.Tree.leaf{+v1} Gc.Tree.leaf{+v2} Gc.Tree.leaf{+v3} _ _ h0 g0:
      Equal.cong(Nt.Wd, Gc.Tree, q => Gc.Tree.leaf{q}, v1, v2, Equal.trans(Nt.Wd, v1, v3, v2, h0, Equal.sym(Nt.Wd, v2, v3, g0)))
    case Gc.Tree.leaf{+v1} Gc.Tree.leaf{+v2} Gc.Tree.cell{+t3, +d3, +k3} _ _ h0 _:
      Empty.absurd({Gc.Tree.leaf{v1} == Gc.Tree.leaf{v2} : Gc.Tree}, h0)
    case Gc.Tree.leaf{+v1} Gc.Tree.leaf{+v2} Gc.Tree.nil{} _ _ h0 _:
      Empty.absurd({Gc.Tree.leaf{v1} == Gc.Tree.leaf{v2} : Gc.Tree}, h0)
    case Gc.Tree.leaf{+v1} Gc.Tree.leaf{+v2} Gc.Tree.con{+x3, +xs3} _ _ h0 _:
      Empty.absurd({Gc.Tree.leaf{v1} == Gc.Tree.leaf{v2} : Gc.Tree}, h0)
    case Gc.Tree.leaf{+v1} Gc.Tree.cell{+t2, +d2, +k2} Gc.Tree.leaf{+v3} p0 _ h0 g0:
      leaf.arr({Gc.Tree.leaf{v1} == Gc.Tree.cell{t2, d2, k2} : Gc.Tree}, ds, v1, v3, Gc.Tree.cell{t2, d2, k2}, p0, h0, Ak.arr.of(ds, t2, d2, k2, v3, g0))
    case Gc.Tree.leaf{+v1} Gc.Tree.cell{+t2, +d2, +k2} Gc.Tree.cell{+t3, +d3, +k3} _ _ h0 _:
      Empty.absurd({Gc.Tree.leaf{v1} == Gc.Tree.cell{t2, d2, k2} : Gc.Tree}, h0)
    case Gc.Tree.leaf{+v1} Gc.Tree.cell{+t2, +d2, +k2} Gc.Tree.nil{} _ _ h0 _:
      Empty.absurd({Gc.Tree.leaf{v1} == Gc.Tree.cell{t2, d2, k2} : Gc.Tree}, h0)
    case Gc.Tree.leaf{+v1} Gc.Tree.cell{+t2, +d2, +k2} Gc.Tree.con{+x3, +xs3} _ _ h0 _:
      Empty.absurd({Gc.Tree.leaf{v1} == Gc.Tree.cell{t2, d2, k2} : Gc.Tree}, h0)
    case Gc.Tree.leaf{+v1} Gc.Tree.nil{} Gc.Tree.leaf{+v3} _ _ _ g0:
      Empty.absurd({Gc.Tree.leaf{v1} == Gc.Tree.nil{} : Gc.Tree}, g0)
    case Gc.Tree.leaf{+v1} Gc.Tree.nil{} Gc.Tree.cell{+t3, +d3, +k3} _ _ h0 _:
      Empty.absurd({Gc.Tree.leaf{v1} == Gc.Tree.nil{} : Gc.Tree}, h0)
    case Gc.Tree.leaf{+v1} Gc.Tree.nil{} Gc.Tree.nil{} _ _ h0 _:
      Empty.absurd({Gc.Tree.leaf{v1} == Gc.Tree.nil{} : Gc.Tree}, h0)
    case Gc.Tree.leaf{+v1} Gc.Tree.nil{} Gc.Tree.con{+x3, +xs3} _ _ h0 _:
      Empty.absurd({Gc.Tree.leaf{v1} == Gc.Tree.nil{} : Gc.Tree}, h0)
    case Gc.Tree.leaf{+v1} Gc.Tree.con{+x2, +xs2} Gc.Tree.leaf{+v3} _ _ _ g0:
      Empty.absurd({Gc.Tree.leaf{v1} == Gc.Tree.con{x2, xs2} : Gc.Tree}, g0)
    case Gc.Tree.leaf{+v1} Gc.Tree.con{+x2, +xs2} Gc.Tree.cell{+t3, +d3, +k3} _ _ h0 _:
      Empty.absurd({Gc.Tree.leaf{v1} == Gc.Tree.con{x2, xs2} : Gc.Tree}, h0)
    case Gc.Tree.leaf{+v1} Gc.Tree.con{+x2, +xs2} Gc.Tree.nil{} _ _ h0 _:
      Empty.absurd({Gc.Tree.leaf{v1} == Gc.Tree.con{x2, xs2} : Gc.Tree}, h0)
    case Gc.Tree.leaf{+v1} Gc.Tree.con{+x2, +xs2} Gc.Tree.con{+x3, +xs3} _ _ h0 _:
      Empty.absurd({Gc.Tree.leaf{v1} == Gc.Tree.con{x2, xs2} : Gc.Tree}, h0)
    case Gc.Tree.cell{+t1, +d1, +k1} Gc.Tree.leaf{+v2} Gc.Tree.leaf{+v3} _ p0 h0 g0:
      leaf.arr({Gc.Tree.cell{t1, d1, k1} == Gc.Tree.leaf{v2} : Gc.Tree}, ds, v2, v3, Gc.Tree.cell{t1, d1, k1}, p0, g0, Ak.arr.of(ds, t1, d1, k1, v3, h0))
    case Gc.Tree.cell{+t1, +d1, +k1} Gc.Tree.leaf{+v2} Gc.Tree.cell{+t3, +d3, +k3} _ _ _ g0:
      Empty.absurd({Gc.Tree.cell{t1, d1, k1} == Gc.Tree.leaf{v2} : Gc.Tree}, g0)
    case Gc.Tree.cell{+t1, +d1, +k1} Gc.Tree.leaf{+v2} Gc.Tree.nil{} _ _ h0 _:
      Empty.absurd({Gc.Tree.cell{t1, d1, k1} == Gc.Tree.leaf{v2} : Gc.Tree}, h0)
    case Gc.Tree.cell{+t1, +d1, +k1} Gc.Tree.leaf{+v2} Gc.Tree.con{+x3, +xs3} _ _ h0 _:
      Empty.absurd({Gc.Tree.cell{t1, d1, k1} == Gc.Tree.leaf{v2} : Gc.Tree}, h0)
    case Gc.Tree.cell{+t1, +d1, +k1} Gc.Tree.cell{+t2, +d2, +k2} Gc.Tree.leaf{+v3} _ _ h0 g0:
      arrs.one(ds, Gc.Tree.cell{t1, d1, k1}, Gc.Tree.cell{t2, d2, k2}, v3, k, Ak.arr.of(ds, t1, d1, k1, v3, h0), Ak.arr.of(ds, t2, d2, k2, v3, g0))
    case Gc.Tree.cell{+t1, +d1, +k1} Gc.Tree.cell{+t2, +d2, +k2} Gc.Tree.cell{+t3, +d3, +k3} p1 p2 Tuple{a1, Tuple{b1, h1}} Tuple{a2, Tuple{b2, g1}}:
      cell.con(t1, d1, k1, t2, d2, k2, Equal.trans(Nt.Cell, t1, t3, t2, a1, Equal.sym(Nt.Cell, t2, t3, a2)), Equal.trans(Bool, d1, d3, d2, b1, Equal.sym(Bool, d2, d3, b2)), rep.one(ds, k, k1, k2, k3, p1, p2, h1, g1))
    case Gc.Tree.cell{+t1, +d1, +k1} Gc.Tree.cell{+t2, +d2, +k2} Gc.Tree.nil{} _ _ h0 _:
      Empty.absurd({Gc.Tree.cell{t1, d1, k1} == Gc.Tree.cell{t2, d2, k2} : Gc.Tree}, h0)
    case Gc.Tree.cell{+t1, +d1, +k1} Gc.Tree.cell{+t2, +d2, +k2} Gc.Tree.con{+x3, +xs3} _ _ h0 _:
      Empty.absurd({Gc.Tree.cell{t1, d1, k1} == Gc.Tree.cell{t2, d2, k2} : Gc.Tree}, h0)
    case Gc.Tree.cell{+t1, +d1, +k1} Gc.Tree.nil{} Gc.Tree.leaf{+v3} _ _ _ g0:
      Empty.absurd({Gc.Tree.cell{t1, d1, k1} == Gc.Tree.nil{} : Gc.Tree}, g0)
    case Gc.Tree.cell{+t1, +d1, +k1} Gc.Tree.nil{} Gc.Tree.cell{+t3, +d3, +k3} _ _ _ g0:
      Empty.absurd({Gc.Tree.cell{t1, d1, k1} == Gc.Tree.nil{} : Gc.Tree}, g0)
    case Gc.Tree.cell{+t1, +d1, +k1} Gc.Tree.nil{} Gc.Tree.nil{} _ _ h0 _:
      Empty.absurd({Gc.Tree.cell{t1, d1, k1} == Gc.Tree.nil{} : Gc.Tree}, h0)
    case Gc.Tree.cell{+t1, +d1, +k1} Gc.Tree.nil{} Gc.Tree.con{+x3, +xs3} _ _ h0 _:
      Empty.absurd({Gc.Tree.cell{t1, d1, k1} == Gc.Tree.nil{} : Gc.Tree}, h0)
    case Gc.Tree.cell{+t1, +d1, +k1} Gc.Tree.con{+x2, +xs2} Gc.Tree.leaf{+v3} _ _ _ g0:
      Empty.absurd({Gc.Tree.cell{t1, d1, k1} == Gc.Tree.con{x2, xs2} : Gc.Tree}, g0)
    case Gc.Tree.cell{+t1, +d1, +k1} Gc.Tree.con{+x2, +xs2} Gc.Tree.cell{+t3, +d3, +k3} _ _ _ g0:
      Empty.absurd({Gc.Tree.cell{t1, d1, k1} == Gc.Tree.con{x2, xs2} : Gc.Tree}, g0)
    case Gc.Tree.cell{+t1, +d1, +k1} Gc.Tree.con{+x2, +xs2} Gc.Tree.nil{} _ _ h0 _:
      Empty.absurd({Gc.Tree.cell{t1, d1, k1} == Gc.Tree.con{x2, xs2} : Gc.Tree}, h0)
    case Gc.Tree.cell{+t1, +d1, +k1} Gc.Tree.con{+x2, +xs2} Gc.Tree.con{+x3, +xs3} _ _ h0 _:
      Empty.absurd({Gc.Tree.cell{t1, d1, k1} == Gc.Tree.con{x2, xs2} : Gc.Tree}, h0)
    case Gc.Tree.nil{} Gc.Tree.leaf{+v2} Gc.Tree.leaf{+v3} _ _ h0 _:
      Empty.absurd({Gc.Tree.nil{} == Gc.Tree.leaf{v2} : Gc.Tree}, h0)
    case Gc.Tree.nil{} Gc.Tree.leaf{+v2} Gc.Tree.cell{+t3, +d3, +k3} _ _ h0 _:
      Empty.absurd({Gc.Tree.nil{} == Gc.Tree.leaf{v2} : Gc.Tree}, h0)
    case Gc.Tree.nil{} Gc.Tree.leaf{+v2} Gc.Tree.nil{} _ _ _ g0:
      Empty.absurd({Gc.Tree.nil{} == Gc.Tree.leaf{v2} : Gc.Tree}, g0)
    case Gc.Tree.nil{} Gc.Tree.leaf{+v2} Gc.Tree.con{+x3, +xs3} _ _ h0 _:
      Empty.absurd({Gc.Tree.nil{} == Gc.Tree.leaf{v2} : Gc.Tree}, h0)
    case Gc.Tree.nil{} Gc.Tree.cell{+t2, +d2, +k2} Gc.Tree.leaf{+v3} _ _ h0 _:
      Empty.absurd({Gc.Tree.nil{} == Gc.Tree.cell{t2, d2, k2} : Gc.Tree}, h0)
    case Gc.Tree.nil{} Gc.Tree.cell{+t2, +d2, +k2} Gc.Tree.cell{+t3, +d3, +k3} _ _ h0 _:
      Empty.absurd({Gc.Tree.nil{} == Gc.Tree.cell{t2, d2, k2} : Gc.Tree}, h0)
    case Gc.Tree.nil{} Gc.Tree.cell{+t2, +d2, +k2} Gc.Tree.nil{} _ _ _ g0:
      Empty.absurd({Gc.Tree.nil{} == Gc.Tree.cell{t2, d2, k2} : Gc.Tree}, g0)
    case Gc.Tree.nil{} Gc.Tree.cell{+t2, +d2, +k2} Gc.Tree.con{+x3, +xs3} _ _ h0 _:
      Empty.absurd({Gc.Tree.nil{} == Gc.Tree.cell{t2, d2, k2} : Gc.Tree}, h0)
    case Gc.Tree.nil{} Gc.Tree.nil{} Gc.Tree.leaf{+v3} _ _ h0 _:
      Empty.absurd({Gc.Tree.nil{} == Gc.Tree.nil{} : Gc.Tree}, h0)
    case Gc.Tree.nil{} Gc.Tree.nil{} Gc.Tree.cell{+t3, +d3, +k3} _ _ h0 _:
      Empty.absurd({Gc.Tree.nil{} == Gc.Tree.nil{} : Gc.Tree}, h0)
    case Gc.Tree.nil{} Gc.Tree.nil{} Gc.Tree.nil{} _ _ _ _:
      {==}
    case Gc.Tree.nil{} Gc.Tree.nil{} Gc.Tree.con{+x3, +xs3} _ _ h0 _:
      Empty.absurd({Gc.Tree.nil{} == Gc.Tree.nil{} : Gc.Tree}, h0)
    case Gc.Tree.nil{} Gc.Tree.con{+x2, +xs2} Gc.Tree.leaf{+v3} _ _ h0 _:
      Empty.absurd({Gc.Tree.nil{} == Gc.Tree.con{x2, xs2} : Gc.Tree}, h0)
    case Gc.Tree.nil{} Gc.Tree.con{+x2, +xs2} Gc.Tree.cell{+t3, +d3, +k3} _ _ h0 _:
      Empty.absurd({Gc.Tree.nil{} == Gc.Tree.con{x2, xs2} : Gc.Tree}, h0)
    case Gc.Tree.nil{} Gc.Tree.con{+x2, +xs2} Gc.Tree.nil{} _ _ _ g0:
      Empty.absurd({Gc.Tree.nil{} == Gc.Tree.con{x2, xs2} : Gc.Tree}, g0)
    case Gc.Tree.nil{} Gc.Tree.con{+x2, +xs2} Gc.Tree.con{+x3, +xs3} _ _ h0 _:
      Empty.absurd({Gc.Tree.nil{} == Gc.Tree.con{x2, xs2} : Gc.Tree}, h0)
    case Gc.Tree.con{+x1, +xs1} Gc.Tree.leaf{+v2} Gc.Tree.leaf{+v3} _ _ h0 _:
      Empty.absurd({Gc.Tree.con{x1, xs1} == Gc.Tree.leaf{v2} : Gc.Tree}, h0)
    case Gc.Tree.con{+x1, +xs1} Gc.Tree.leaf{+v2} Gc.Tree.cell{+t3, +d3, +k3} _ _ h0 _:
      Empty.absurd({Gc.Tree.con{x1, xs1} == Gc.Tree.leaf{v2} : Gc.Tree}, h0)
    case Gc.Tree.con{+x1, +xs1} Gc.Tree.leaf{+v2} Gc.Tree.nil{} _ _ h0 _:
      Empty.absurd({Gc.Tree.con{x1, xs1} == Gc.Tree.leaf{v2} : Gc.Tree}, h0)
    case Gc.Tree.con{+x1, +xs1} Gc.Tree.leaf{+v2} Gc.Tree.con{+x3, +xs3} _ _ _ g0:
      Empty.absurd({Gc.Tree.con{x1, xs1} == Gc.Tree.leaf{v2} : Gc.Tree}, g0)
    case Gc.Tree.con{+x1, +xs1} Gc.Tree.cell{+t2, +d2, +k2} Gc.Tree.leaf{+v3} _ _ h0 _:
      Empty.absurd({Gc.Tree.con{x1, xs1} == Gc.Tree.cell{t2, d2, k2} : Gc.Tree}, h0)
    case Gc.Tree.con{+x1, +xs1} Gc.Tree.cell{+t2, +d2, +k2} Gc.Tree.cell{+t3, +d3, +k3} _ _ h0 _:
      Empty.absurd({Gc.Tree.con{x1, xs1} == Gc.Tree.cell{t2, d2, k2} : Gc.Tree}, h0)
    case Gc.Tree.con{+x1, +xs1} Gc.Tree.cell{+t2, +d2, +k2} Gc.Tree.nil{} _ _ h0 _:
      Empty.absurd({Gc.Tree.con{x1, xs1} == Gc.Tree.cell{t2, d2, k2} : Gc.Tree}, h0)
    case Gc.Tree.con{+x1, +xs1} Gc.Tree.cell{+t2, +d2, +k2} Gc.Tree.con{+x3, +xs3} _ _ _ g0:
      Empty.absurd({Gc.Tree.con{x1, xs1} == Gc.Tree.cell{t2, d2, k2} : Gc.Tree}, g0)
    case Gc.Tree.con{+x1, +xs1} Gc.Tree.nil{} Gc.Tree.leaf{+v3} _ _ h0 _:
      Empty.absurd({Gc.Tree.con{x1, xs1} == Gc.Tree.nil{} : Gc.Tree}, h0)
    case Gc.Tree.con{+x1, +xs1} Gc.Tree.nil{} Gc.Tree.cell{+t3, +d3, +k3} _ _ h0 _:
      Empty.absurd({Gc.Tree.con{x1, xs1} == Gc.Tree.nil{} : Gc.Tree}, h0)
    case Gc.Tree.con{+x1, +xs1} Gc.Tree.nil{} Gc.Tree.nil{} _ _ h0 _:
      Empty.absurd({Gc.Tree.con{x1, xs1} == Gc.Tree.nil{} : Gc.Tree}, h0)
    case Gc.Tree.con{+x1, +xs1} Gc.Tree.nil{} Gc.Tree.con{+x3, +xs3} _ _ _ g0:
      Empty.absurd({Gc.Tree.con{x1, xs1} == Gc.Tree.nil{} : Gc.Tree}, g0)
    case Gc.Tree.con{+x1, +xs1} Gc.Tree.con{+x2, +xs2} Gc.Tree.leaf{+v3} _ _ h0 _:
      Empty.absurd({Gc.Tree.con{x1, xs1} == Gc.Tree.con{x2, xs2} : Gc.Tree}, h0)
    case Gc.Tree.con{+x1, +xs1} Gc.Tree.con{+x2, +xs2} Gc.Tree.cell{+t3, +d3, +k3} _ _ h0 _:
      Empty.absurd({Gc.Tree.con{x1, xs1} == Gc.Tree.con{x2, xs2} : Gc.Tree}, h0)
    case Gc.Tree.con{+x1, +xs1} Gc.Tree.con{+x2, +xs2} Gc.Tree.nil{} _ _ h0 _:
      Empty.absurd({Gc.Tree.con{x1, xs1} == Gc.Tree.con{x2, xs2} : Gc.Tree}, h0)
    case Gc.Tree.con{+x1, +xs1} Gc.Tree.con{+x2, +xs2} Gc.Tree.con{+x3, +xs3} Tuple{p1, q1} Tuple{p2, q2} Tuple{h1, h2} Tuple{g1, g2}:
      tree.con(x1, xs1, x2, xs2, rep.one(ds, k, x1, x2, x3, p1, p2, h1, g1), rep.one(ds, k, xs1, xs2, xs3, q1, q2, h2, g2))

# what stands for a tree with no frame has none
def rep.bare(+ds: List<&2, A.Blk>, x: Gc.Tree, y: Gc.Tree, b: Bare(x), h: A.Rep(ds, x, y)) -> Bare(y):
  match x y b h:
    case Gc.Tree.leaf{+v1} Gc.Tree.leaf{+v3} _ _:
      Unit{}
    case Gc.Tree.leaf{+v1} Gc.Tree.cell{+t3, +d3, +k3} _ h0:
      Empty.absurd(Bare(Gc.Tree.cell{t3, d3, k3}), h0)
    case Gc.Tree.leaf{+v1} Gc.Tree.nil{} _ h0:
      Empty.absurd(Bare(Gc.Tree.nil{}), h0)
    case Gc.Tree.leaf{+v1} Gc.Tree.con{+x3, +xs3} _ h0:
      Empty.absurd(Bare(Gc.Tree.con{x3, xs3}), h0)
    case Gc.Tree.cell{+t1, +d1, +k1} Gc.Tree.leaf{+v3} _ _:
      Unit{}
    case Gc.Tree.cell{+t1, +d1, +k1} Gc.Tree.cell{+t3, +d3, +k3} Tuple{b1, b2} Tuple{e0, Tuple{_, h1}}:
      ((%e0 : {Cell.is_bare(_) == True{} : Bool}; b1), rep.bare(ds, k1, k3, b2, h1))
    case Gc.Tree.cell{+t1, +d1, +k1} Gc.Tree.nil{} _ h0:
      Empty.absurd(Bare(Gc.Tree.nil{}), h0)
    case Gc.Tree.cell{+t1, +d1, +k1} Gc.Tree.con{+x3, +xs3} _ h0:
      Empty.absurd(Bare(Gc.Tree.con{x3, xs3}), h0)
    case Gc.Tree.nil{} Gc.Tree.leaf{+v3} _ h0:
      Empty.absurd(Bare(Gc.Tree.leaf{v3}), h0)
    case Gc.Tree.nil{} Gc.Tree.cell{+t3, +d3, +k3} _ h0:
      Empty.absurd(Bare(Gc.Tree.cell{t3, d3, k3}), h0)
    case Gc.Tree.nil{} Gc.Tree.nil{} _ _:
      Unit{}
    case Gc.Tree.nil{} Gc.Tree.con{+x3, +xs3} _ h0:
      Empty.absurd(Bare(Gc.Tree.con{x3, xs3}), h0)
    case Gc.Tree.con{+x1, +xs1} Gc.Tree.leaf{+v3} _ h0:
      Empty.absurd(Bare(Gc.Tree.leaf{v3}), h0)
    case Gc.Tree.con{+x1, +xs1} Gc.Tree.cell{+t3, +d3, +k3} _ h0:
      Empty.absurd(Bare(Gc.Tree.cell{t3, d3, k3}), h0)
    case Gc.Tree.con{+x1, +xs1} Gc.Tree.nil{} _ h0:
      Empty.absurd(Bare(Gc.Tree.nil{}), h0)
    case Gc.Tree.con{+x1, +xs1} Gc.Tree.con{+x3, +xs3} Tuple{b1, b2} Tuple{h1, h2}:
      (rep.bare(ds, x1, x3, b1, h1), rep.bare(ds, xs1, xs3, b2, h2))

# Both
# ----

def Fine(+x: Gc.Tree) -> Data:
  Gc.And(Ak.Pure(x), Bare(x))

# the word w holds y in the memory without a word on arrays, and y stands for x
def Stands(+x: Gc.Tree, +m: Mem(), +new: Spots(), +old: Spots(), +w: Nt.Wd, +ds: List<&2, A.Blk>) -> Data:
  Hp.Ex(Gc.Tree, y => Gc.And(A.Rep(ds, x, y), Gc.Holds(y, m, new, old, w)))

def stands.one(+x: Gc.Tree, +z: Gc.Tree, +m: Mem(), +n1: Spots(), +o1: Spots(), +n2: Spots(), +o2: Spots(), +w: Nt.Wd, +ds: List<&2, A.Blk>, +dir: Ah.Dir.of(m, ds), fx: Fine(x), fz: Fine(z), h: Stands(x, m, n1, o1, w, ds), g: Stands(z, m, n2, o2, w, ds)) -> {x == z : Gc.Tree}:
  (px, bx) = fx
  (pz, bz) = fz
  (+y, (+r, k)) = h
  (+v, (+s, l)) = g
  rep.one(ds, knows(m, ds, dir), x, z, y, px, pz, r, (%Equal.sym(Gc.Tree, y, v, at.one(y, v, m, n1, o1, n2, o2, Gc.At.word{w}, rep.bare(ds, x, y, bx, r), rep.bare(ds, z, v, bz, s), Unit{}, k, l)) : A.Rep(ds, z, _); s))

# LAW: a word holds one tree, whatever the cells of the two spaces are
def held.one(+x: Gc.Tree, +z: Gc.Tree, +m: Mem(), +n1: Spots(), +o1: Spots(), +n2: Spots(), +o2: Spots(), +w: Nt.Wd, fx: Fine(x), fz: Fine(z), h: Ah.Holds(x, m, n1, o1, w), g: Ah.Holds(z, m, n2, o2, w)) -> {x == z : Gc.Tree}:
  match fx fz h g:
    case Tuple{_, bx} Tuple{_, bz} Inl{k} Inl{l}:
      at.one(x, z, m, n1, o1, n2, o2, Gc.At.word{w}, bx, bz, Unit{}, k, l)
    case +f1 +f2 Inl{k} Inr{Tuple{+ds, Tuple{+dir, l}}}:
      stands.one(x, z, m, n1, o1, n2, o2, w, ds, dir, f1, f2, (x, (Ah.rep.refl(ds, x), k)), l)
    case +f1 +f2 Inr{Tuple{+ds, Tuple{+dir, k}}} Inl{l}:
      stands.one(x, z, m, n1, o1, n2, o2, w, ds, dir, f1, f2, k, (z, (Ah.rep.refl(ds, z), l)))
    case +f1 +f2 Inr{Tuple{+ds, Tuple{+dir, k}}} Inr{Tuple{+es, Tuple{+dir2, l}}}:
      stands.one(x, z, m, n1, o1, n2, o2, w, ds, dir, f1, f2, k, (%Ah.dir.of.same(m, es, ds, dir2, dir) : Stands(z, m, n2, o2, w, _); l))

def value.fine(+v: Fl.Val) -> Fine(Re.Tree.of(v)):
  (Rp.value(v, False{}), value.bare(v, False{}))

# LAW: values in one word have one tree
def value.tree(+v: Fl.Val, +u: Fl.Val, +m: Mem(), +n1: Spots(), +o1: Spots(), +n2: Spots(), +o2: Spots(), +w: Nt.Wd, h: Ah.Holds(Re.Tree.of(v), m, n1, o1, w), g: Ah.Holds(Re.Tree.of(u), m, n2, o2, w)) -> {Re.Tree.of(v) == Re.Tree.of(u) : Gc.Tree}:
  held.one(Re.Tree.of(v), Re.Tree.of(u), m, n1, o1, n2, o2, w, value.fine(v), value.fine(u), h, g)

# LAW: so they differ only by lists of one value
def value.one(+v: Fl.Val, +u: Fl.Val, +m: Mem(), +n1: Spots(), +o1: Spots(), +n2: Spots(), +o2: Spots(), +w: Nt.Wd, h: Ah.Holds(Re.Tree.of(v), m, n1, o1, w), g: Ah.Holds(Re.Tree.of(u), m, n2, o2, w)) -> {O.Val.norm(v, False{}) == O.Val.norm(u, False{}) : Fl.Val}:
  O.tree.one(v, u, value.tree(v, u, m, n1, o1, n2, o2, w, h, g))

# LAW: and not at all when they have none
def value.same(+v: Fl.Val, +u: Fl.Val, +m: Mem(), +n1: Spots(), +o1: Spots(), +n2: Spots(), +o2: Spots(), +w: Nt.Wd, fv: {O.Val.is_full(v, False{}) == True{} : Bool}, fu: {O.Val.is_full(u, False{}) == True{} : Bool}, h: Ah.Holds(Re.Tree.of(v), m, n1, o1, w), g: Ah.Holds(Re.Tree.of(u), m, n2, o2, w)) -> {v == u : Fl.Val}:
  O.full.one(v, u, fv, fu, value.tree(v, u, m, n1, o1, n2, o2, w, h, g))
