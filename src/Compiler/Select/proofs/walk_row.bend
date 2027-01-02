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
import ../../../Shared/proofs/lin.bend as L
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
import ../../../Shared/proofs/split.bend as By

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

def says(+ds: List<&2, A.Blk>, +x: Gc.Tree, y: Gc.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +w: Nt.Wd, r: A.Rep(ds, x, y), h: Gc.Holds(y, m, new, old, w)) -> Says(ds, x, w):
  match y r h:
    case Gc.Tree.leaf{+v} r0 h0:
      (e, p) = h0
      Inl{((%e : A.Rep(ds, x, Gc.Tree.leaf{_}); r0), p)}
    case Gc.Tree.cell{+t, +d, +xs} _ +h0:
      {\{Tuple: +a => \{Tuple: +u => e2 => Inr{(t, (d, (a, (u, e2))))}; \{}}; \{}} : @h2: Hp.Ex(Nat, a2 => Hp.Ex(Bool, u2 => {w == Nt.Wd.ptr{t, d, a2, u2} : Nt.Wd})) -> Says(ds, x, w)}(Ah.ptr.of(t, d, xs, m, new, old, w, h0))
    case Gc.Tree.nil{} _ h0:
      Empty.absurd(Says(ds, x, w), h0)
    case Gc.Tree.con{_, _} _ h0:
      Empty.absurd(Says(ds, x, w), h0)

def says.list(+ds: List<&2, A.Blk>, xs: Gc.Tree, ys: Gc.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +a: Nat, r: A.Rep(ds, xs, ys), h: Gc.Holds.list(ys, m, new, old, a)) -> Says.all(ds, xs, Hp.Mem.words(Gc.Tree.count(ys), m, a)):
  match xs ys r h:
    case Gc.Tree.nil{} Gc.Tree.nil{} _ _:
      Unit{}
    case Gc.Tree.con{+x, +xs1} Gc.Tree.con{+y, +ys1} Tuple{r1, r2} Tuple{h1, h2}:
      (says(ds, x, y, m, new, old, Nt.Mem.get(m, a), r1, h1), says.list(ds, xs1, ys1, m, new, old, 1n+a, r2, h2))
    case Gc.Tree.nil{} Gc.Tree.con{_, _} r0 _:
      Empty.absurd(Says.all(ds, xs, Hp.Mem.words(Gc.Tree.count(ys), m, a)), r0)
    case Gc.Tree.nil{} Gc.Tree.leaf{_} _ h0:
      Empty.absurd(Says.all(ds, xs, Hp.Mem.words(Gc.Tree.count(ys), m, a)), h0)
    case Gc.Tree.nil{} Gc.Tree.cell{_, _, _} _ h0:
      Empty.absurd(Says.all(ds, xs, Hp.Mem.words(Gc.Tree.count(ys), m, a)), h0)
    case Gc.Tree.con{_, _} Gc.Tree.nil{} r0 _:
      Empty.absurd(Says.all(ds, xs, Hp.Mem.words(Gc.Tree.count(ys), m, a)), r0)
    case Gc.Tree.con{_, _} Gc.Tree.leaf{_} _ h0:
      Empty.absurd(Says.all(ds, xs, Hp.Mem.words(Gc.Tree.count(ys), m, a)), h0)
    case Gc.Tree.con{_, _} Gc.Tree.cell{_, _, _} _ h0:
      Empty.absurd(Says.all(ds, xs, Hp.Mem.words(Gc.Tree.count(ys), m, a)), h0)
    case Gc.Tree.leaf{_} Gc.Tree.nil{} r0 _:
      Empty.absurd(Says.all(ds, xs, Hp.Mem.words(Gc.Tree.count(ys), m, a)), r0)
    case Gc.Tree.leaf{_} Gc.Tree.con{_, _} r0 _:
      Empty.absurd(Says.all(ds, xs, Hp.Mem.words(Gc.Tree.count(ys), m, a)), r0)
    case Gc.Tree.leaf{_} Gc.Tree.leaf{_} _ h0:
      Empty.absurd(Says.all(ds, xs, Hp.Mem.words(Gc.Tree.count(ys), m, a)), h0)
    case Gc.Tree.leaf{_} Gc.Tree.cell{_, _, _} _ h0:
      Empty.absurd(Says.all(ds, xs, Hp.Mem.words(Gc.Tree.count(ys), m, a)), h0)
    case Gc.Tree.cell{_, _, _} Gc.Tree.nil{} r0 _:
      Empty.absurd(Says.all(ds, xs, Hp.Mem.words(Gc.Tree.count(ys), m, a)), r0)
    case Gc.Tree.cell{_, _, _} Gc.Tree.con{_, _} r0 _:
      Empty.absurd(Says.all(ds, xs, Hp.Mem.words(Gc.Tree.count(ys), m, a)), r0)
    case Gc.Tree.cell{_, _, _} Gc.Tree.leaf{_} _ h0:
      Empty.absurd(Says.all(ds, xs, Hp.Mem.words(Gc.Tree.count(ys), m, a)), h0)
    case Gc.Tree.cell{_, _, _} Gc.Tree.cell{_, _, _} _ h0:
      Empty.absurd(Says.all(ds, xs, Hp.Mem.words(Gc.Tree.count(ys), m, a)), h0)

# a scalar stands for no more than itself
def leaf.of(+ds: List<&2, A.Blk>, x: Gc.Tree, w: Nt.Wd, s: {A.Wd.is_scalar(w) == True{} : Bool}, r: A.Rep(ds, x, Gc.Tree.leaf{w})) -> {x == Gc.Tree.leaf{w} : Gc.Tree}:
  match x w s r:
    case Gc.Tree.leaf{+v} +w0 _ e:
      Equal.cong(Nt.Wd, Gc.Tree, u => Gc.Tree.leaf{u}, v, w0, e)
    case Gc.Tree.nil{} +w0 _ e:
      Empty.absurd({x == Gc.Tree.leaf{w0} : Gc.Tree}, e)
    case Gc.Tree.con{_, _} +w0 _ e:
      Empty.absurd({x == Gc.Tree.leaf{w0} : Gc.Tree}, e)
    case Gc.Tree.cell{_, _, _} Nt.Wd.arr{+a, _, _, _} s0 _:
      K.ff({x == Gc.Tree.leaf{w} : Gc.Tree}, K.and.r(Nt.Nat.fits8(a), False{}, s0))
    case Gc.Tree.cell{_, _, _} Nt.Wd.ptr{_, _, _, _} _ e0:
      Empty.absurd({x == Gc.Tree.leaf{w} : Gc.Tree}, e0)
    case Gc.Tree.cell{_, _, _} Nt.Wd.ctor{_} _ e0:
      Empty.absurd({x == Gc.Tree.leaf{w} : Gc.Tree}, e0)
    case Gc.Tree.cell{_, _, _} Nt.Wd.odd{_} _ e0:
      Empty.absurd({x == Gc.Tree.leaf{w} : Gc.Tree}, e0)
    case Gc.Tree.cell{_, _, _} Nt.Wd.lab{_} _ e0:
      Empty.absurd({x == Gc.Tree.leaf{w} : Gc.Tree}, e0)
    case Gc.Tree.cell{_, _, _} Nt.Wd.rfl{} _ e0:
      Empty.absurd({x == Gc.Tree.leaf{w} : Gc.Tree}, e0)
    case Gc.Tree.cell{_, _, _} Nt.Wd.opq{} _ e0:
      Empty.absurd({x == Gc.Tree.leaf{w} : Gc.Tree}, e0)
    case Gc.Tree.cell{_, _, _} Nt.Wd.nil{} _ e0:
      Empty.absurd({x == Gc.Tree.leaf{w} : Gc.Tree}, e0)
    case Gc.Tree.cell{_, _, _} Nt.Wd.nat{_} _ e0:
      Empty.absurd({x == Gc.Tree.leaf{w} : Gc.Tree}, e0)
    case Gc.Tree.cell{_, _, _} Nt.Wd.word{_, _} _ e0:
      Empty.absurd({x == Gc.Tree.leaf{w} : Gc.Tree}, e0)
    case Gc.Tree.cell{_, _, _} Nt.Wd.u32{_} _ e0:
      Empty.absurd({x == Gc.Tree.leaf{w} : Gc.Tree}, e0)
    case Gc.Tree.cell{_, _, _} Nt.Wd.fun{_} _ e0:
      Empty.absurd({x == Gc.Tree.leaf{w} : Gc.Tree}, e0)
    case Gc.Tree.cell{_, _, _} Nt.Wd.exp{_} _ e0:
      Empty.absurd({x == Gc.Tree.leaf{w} : Gc.Tree}, e0)
    case Gc.Tree.cell{_, _, _} Nt.Wd.none{} _ e0:
      Empty.absurd({x == Gc.Tree.leaf{w} : Gc.Tree}, e0)
    case Gc.Tree.cell{_, _, _} Nt.Wd.hdr{_, _} _ e0:
      Empty.absurd({x == Gc.Tree.leaf{w} : Gc.Tree}, e0)
    case Gc.Tree.cell{_, _, _} Nt.Wd.fwd{_} _ e0:
      Empty.absurd({x == Gc.Tree.leaf{w} : Gc.Tree}, e0)
    case Gc.Tree.cell{_, _, _} Nt.Wd.adr{_} _ e0:
      Empty.absurd({x == Gc.Tree.leaf{w} : Gc.Tree}, e0)
    case Gc.Tree.cell{_, _, _} Nt.Wd.num{_} _ e0:
      Empty.absurd({x == Gc.Tree.leaf{w} : Gc.Tree}, e0)
    case Gc.Tree.cell{_, _, _} Nt.Wd.flat{_, _} _ e0:
      Empty.absurd({x == Gc.Tree.leaf{w} : Gc.Tree}, e0)
    case Gc.Tree.cell{_, _, _} Nt.Wd.slot{_, _} _ e0:
      Empty.absurd({x == Gc.Tree.leaf{w} : Gc.Tree}, e0)
    case Gc.Tree.cell{_, _, _} Nt.Wd.raw{_} _ e0:
      Empty.absurd({x == Gc.Tree.leaf{w} : Gc.Tree}, e0)

def says.scalar(+ds: List<&2, A.Blk>, +x: Gc.Tree, +w: Nt.Wd, +s: {A.Wd.is_scalar(w) == True{} : Bool}, h: Says(ds, x, w)) -> {x == Gc.Tree.leaf{w} : Gc.Tree}:
  match h:
    case Inl{Tuple{r, _}}:
      leaf.of(ds, x, w, s, r)
    case Inr{p}:
      (+t, (+d, (+a, (+o, e)))) = p
      K.ff({x == Gc.Tree.leaf{w} : Gc.Tree}, {\{True: e2 => e2; \{False: e2 => e2; \{}}} : @d2: Bool -> @s2: {A.Wd.is_scalar(Nt.Wd.ptr{t, d2, a, o}) == True{} : Bool} -> {False{} == True{} : Bool}}(d, (%e : {A.Wd.is_scalar(_) == True{} : Bool}; s)))

# LAW: a list of scalars stands for no more than its leaves
def says.row(+ds: List<&2, A.Blk>, xs: Gc.Tree, ws: List<&2, Nt.Wd>, h: Says.all(ds, xs, ws), f: A.Row.fine(ws)) -> {xs == A.Row.leaves(ws) : Gc.Tree}:
  match xs ws h f:
    case Gc.Tree.nil{} Nil{} _ _:
      {==}
    case Gc.Tree.con{+x, +rest} Con{+w, +more} Tuple{h1, h2} Tuple{+f1, f2}:
      %Equal.sym(Gc.Tree, x, Gc.Tree.leaf{w}, says.scalar(ds, x, w, f1, h1)) : {Gc.Tree.con{_, rest} == Gc.Tree.con{Gc.Tree.leaf{w}, A.Row.leaves(more)} : Gc.Tree}
      Equal.cong(Gc.Tree, Gc.Tree, z => Gc.Tree.con{Gc.Tree.leaf{w}, z}, rest, A.Row.leaves(more), says.row(ds, rest, more, h2, f2))
    case Gc.Tree.nil{} Con{_, _} e _:
      Empty.absurd({xs == A.Row.leaves(ws) : Gc.Tree}, e)
    case Gc.Tree.con{_, _} Nil{} e _:
      Empty.absurd({xs == A.Row.leaves(ws) : Gc.Tree}, e)
    case Gc.Tree.leaf{_} +ws0 e _:
      Empty.absurd({xs == A.Row.leaves(ws0) : Gc.Tree}, e)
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
    case Nt.Wd.arr{_, _, _, _} _:
      {==}
    case Nt.Wd.ptr{_, _, _, _} _:
      {==}
    case Nt.Wd.ctor{_} _:
      {==}
    case Nt.Wd.odd{_} _:
      {==}
    case Nt.Wd.lab{_} _:
      {==}
    case Nt.Wd.rfl{} _:
      {==}
    case Nt.Wd.opq{} _:
      {==}
    case Nt.Wd.nil{} _:
      {==}
    case Nt.Wd.nat{_} _:
      {==}
    case Nt.Wd.word{_, _} _:
      {==}
    case Nt.Wd.u32{_} _:
      {==}
    case Nt.Wd.fun{_} _:
      {==}
    case Nt.Wd.exp{_} _:
      {==}
    case Nt.Wd.none{} h0:
      K.ff(Ash.Value(w), h0)
    case Nt.Wd.hdr{_, _} h0:
      K.ff(Ash.Value(w), h0)
    case Nt.Wd.fwd{_} h0:
      K.ff(Ash.Value(w), h0)
    case Nt.Wd.adr{_} h0:
      K.ff(Ash.Value(w), h0)
    case Nt.Wd.num{_} h0:
      K.ff(Ash.Value(w), h0)
    case Nt.Wd.flat{_, _} h0:
      K.ff(Ash.Value(w), h0)
    case Nt.Wd.slot{_, _} h0:
      K.ff(Ash.Value(w), h0)
    case Nt.Wd.raw{+a} h0:
      K.ff(Ash.Value(w), h0)

def says.values(+ds: List<&2, A.Blk>, xs: Gc.Tree, ws: List<&2, Nt.Wd>, whole: Wholes(xs), h: Says.all(ds, xs, ws)) -> Ash.Values(ws):
  match xs ws whole h:
    case Gc.Tree.nil{} Nil{} _ _:
      Unit{}
    case Gc.Tree.con{+x, +rest} Con{+w, +more} Tuple{h1, h2} Tuple{s1, s2}:
      ({\{Inl: \{Tuple: r => _ => {\{Gc.Tree.leaf: _ => +w0 => +h0 => e3 => whole.value(w0, (%e3 : Ss.T(Nd.Wd.is_whole(_)); h0)); \{Gc.Tree.nil: +w0 => _ => e3 => Empty.absurd(Ash.Value(w0), e3); \{Gc.Tree.con: _ => _ => +w0 => _ => e3 => Empty.absurd(Ash.Value(w0), e3); \{Gc.Tree.cell: _ => _ => _ => \{Nt.Wd.arr: _ => _ => _ => _ => _ => _ => {==}; \{Nt.Wd.ptr: +w2048 => +w2049 => +w2050 => +w2051 => _ => e0 => Empty.absurd(Ash.Value(Nt.Wd.ptr{w2048, w2049, w2050, w2051}), e0); \{Nt.Wd.ctor: +w2052 => _ => e0 => Empty.absurd(Ash.Value(Nt.Wd.ctor{w2052}), e0); \{Nt.Wd.odd: +w2053 => _ => e0 => Empty.absurd(Ash.Value(Nt.Wd.odd{w2053}), e0); \{Nt.Wd.lab: +w2054 => _ => e0 => Empty.absurd(Ash.Value(Nt.Wd.lab{w2054}), e0); \{Nt.Wd.rfl: _ => e0 => Empty.absurd(Ash.Value(Nt.Wd.rfl{}), e0); \{Nt.Wd.opq: _ => e0 => Empty.absurd(Ash.Value(Nt.Wd.opq{}), e0); \{Nt.Wd.nil: _ => e0 => Empty.absurd(Ash.Value(Nt.Wd.nil{}), e0); \{Nt.Wd.nat: +w2055 => _ => e0 => Empty.absurd(Ash.Value(Nt.Wd.nat{w2055}), e0); \{Nt.Wd.word: +w2056 => +w2057 => _ => e0 => Empty.absurd(Ash.Value(Nt.Wd.word{w2056, w2057}), e0); \{Nt.Wd.u32: +w2058 => _ => e0 => Empty.absurd(Ash.Value(Nt.Wd.u32{w2058}), e0); \{Nt.Wd.fun: +w2059 => _ => e0 => Empty.absurd(Ash.Value(Nt.Wd.fun{w2059}), e0); \{Nt.Wd.exp: +w2060 => _ => e0 => Empty.absurd(Ash.Value(Nt.Wd.exp{w2060}), e0); \{Nt.Wd.none: _ => e0 => Empty.absurd(Ash.Value(Nt.Wd.none{}), e0); \{Nt.Wd.hdr: +w2061 => +w2062 => _ => e0 => Empty.absurd(Ash.Value(Nt.Wd.hdr{w2061, w2062}), e0); \{Nt.Wd.fwd: +w2063 => _ => e0 => Empty.absurd(Ash.Value(Nt.Wd.fwd{w2063}), e0); \{Nt.Wd.adr: +w2064 => _ => e0 => Empty.absurd(Ash.Value(Nt.Wd.adr{w2064}), e0); \{Nt.Wd.num: +w2065 => _ => e0 => Empty.absurd(Ash.Value(Nt.Wd.num{w2065}), e0); \{Nt.Wd.flat: +w2066 => +w2067 => _ => e0 => Empty.absurd(Ash.Value(Nt.Wd.flat{w2066, w2067}), e0); \{Nt.Wd.slot: +w2068 => +w2069 => _ => e0 => Empty.absurd(Ash.Value(Nt.Wd.slot{w2068, w2069}), e0); \{Nt.Wd.raw: +w2070 => _ => e0 => Empty.absurd(Ash.Value(Nt.Wd.raw{w2070}), e0); \{}}}}}}}}}}}}}}}}}}}}}}; \{}}}}} : @x2: Gc.Tree -> @w2: Nt.Wd -> @whole2: Ss.T(Nd.Is.whole(x2)) -> @r2: A.Rep(ds, x2, Gc.Tree.leaf{w2}) -> Ash.Value(w2)}(x, w, h1, r); \{}}; \{Inr: \{Tuple: +t => \{Tuple: +d => \{Tuple: +a => \{Tuple: +o => e2 => (%Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e2) : Ash.Value(_); {==}); \{}}; \{}}; \{}}; \{}}; \{}}} : @h3: Says(ds, x, w) -> Ash.Value(w)}(s1), says.values(ds, rest, more, h2, s2))
    case Gc.Tree.nil{} Con{_, _} _ e:
      Empty.absurd(Ash.Values(ws), e)
    case Gc.Tree.con{_, _} Nil{} _ e:
      Empty.absurd(Ash.Values(ws), e)
    case Gc.Tree.leaf{_} +ws0 _ e:
      Empty.absurd(Ash.Values(ws0), e)
    case Gc.Tree.cell{_, _, _} +ws0 _ e:
      Empty.absurd(Ash.Values(ws0), e)

# Cells
# -----

# the n words from a on are in the memory
def cells.in(n: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +end: Nat, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Gc.Pages.most(), end), +a: Nat, +le: Gc.Le(Nat.add(n, a), end)) -> Aw.Cells(Hp.State.of(m, r, g), Hp.Mem.words(n, m, a), a):
  match n:
    case 0n:
      Unit{}
    case 1n+(+p):
      +lt = {L.le([a, p, end], [L.F{L.P{L.C{1n}, L.P{L.V{1n}, L.V{0n}}}, L.V{2n}}], L.P{L.C{1n}, L.V{0n}}, L.V{2n}, (le, {==})) : Gc.Le(1n+a, end)}
      ((Ft.below(a, end, c, L.le([a, end], [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}], L.V{0n}, L.V{1n}, (lt, {==}))),
        (%Equal.sym(Bool, Nt.Mem.has(a, Hp.Eng.pages(g)), True{}, Ce.has.end(a, end, Hp.Eng.pages(g), e, lt)) : {Nt.Mem.load.if(_, m, a) == Some{Nt.Mem.get(m, a)} : Maybe<&2, Nt.Wd>}; {==})),
        cells.in(p, m, r, g, end, e, c, 1n+a, (%Equal.sym(Nat, Nat.add(p, 1n+a), 1n+Nat.add(p, a), K.add.succ(p, a)) : Gc.Le(_, end); le)))

def cells.same(+s: Nt.State, us: List<&2, Nt.Wd>, ws: List<&2, Nt.Wd>, +a: Nat, +len: {List.length(&2, Nt.Wd, us) == List.length(&2, Nt.Wd, ws) : Nat}, h: Aw.Cells(s, us, a), k: Aw.Cells(s, ws, a)) -> {us == ws : List<&2, Nt.Wd>}:
  match us ws h k:
    case Nil{} Nil{} _ _:
      {==}
    case Con{+u, +us1} Con{+w, +ws1} Tuple{Tuple{_, e}, h1} Tuple{Tuple{_, f}, k1}:
      %K.some.inj(Nt.Wd, u, w, (%e : {_ == Some{w} : Maybe<&2, Nt.Wd>}; f)) : {us == Con{_, ws1} : List<&2, Nt.Wd>}
      Equal.cong(List<&2, Nt.Wd>, List<&2, Nt.Wd>, x => Con{u, x}, us1, ws1, cells.same(s, us1, ws1, 1n+a, K.succ.inj(List.length(&2, Nt.Wd, us1), List.length(&2, Nt.Wd, ws1), len), h1, k1))
    case Nil{} Con{+w, +ws1} _ _:
      K.zero.succ({us == ws : List<&2, Nt.Wd>}, List.length(&2, Nt.Wd, ws1), len)
    case Con{+u, +us1} Nil{} _ _:
      K.zero.succ({us == ws : List<&2, Nt.Wd>}, List.length(&2, Nt.Wd, us1), Equal.sym(Nat, 1n+List.length(&2, Nt.Wd, us1), 0n, len))

def start.two(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +a: Nat, h: Gc.Le(Rt.Layout.start(y), a)) -> Gc.Le(2n, a):
  K.le.trans(2n, 4n, a, {==}, K.le.trans(4n, Rt.Layout.start(y), a, Mj.fine.start(y, fine), h))

def new.two(+y: Rt.Layout, +fine: Gc.Layout.fine(y), r: Gc.Regs, new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +fit: Gc.Regs.fit(y, r, new, old), +a: Nat, +k: Nat, has: Gc.Spots.has(new, a, k)) -> Gc.Le(2n, a):
  match r new fit:
    case Gc.Regs{+hp, _, _, _, _, _, _, _} +new0 Inl{in}:
      (_, (fn, _)) = in
      start.two(y, fine, a, Wr.has.start(new0, Rt.Layout.start(y), hp, a, k, fn, has))
    case Gc.Regs{_, _, _, _, _, _, _, _} Nil{} Inr{_}:
      match has:
    case Gc.Regs{_, _, _, _, _, _, _, _} Con{+p, +rest} Inr{in}:
      (_, (e, _)) = in
      K.ff(Gc.Le(2n, a), Equal.cong(List<&2, Gc.Spot>, Bool, ps => Gn.is_none(ps), new, Nil{}, e))

def aged.two(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +from: Nt.Wd, -to: Nt.Wd, +old: List<&2, Gc.Spot>, +hi: Nat, h: Gc.Regs.aged(from, to, old, Rt.Layout.old(y), hi), +a: Nat, +k: Nat, +some: Gc.Le(1n, k), has: Gc.Spots.has(old, a, k)) -> Gc.Le(2n, a):
  (_, (_, g)) = h
  start.two(y, fine, a, K.le.trans(Rt.Layout.start(y), Rt.Layout.old(y), a, K.le.add(Rt.Layout.start(y), Rt.Layout.nursery(y)), K.p2.fst(Gc.Le(Rt.Layout.old(y), a), Gc.Le(Nat.add(k, a), hi), Wr.aged.has(old, Rt.Layout.old(y), hi, Gc.Wd.place(from), a, k, some, g, has))))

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
  Gc.And({List.length(&2, Nt.Wd, Hp.Mem.words(n, m, a)) == n : Nat}, Gc.And(Gc.Le(1n, n), Gc.And(Gc.And(Gc.Le(2n, a), Gc.Le(Nat.add(n, a), Gc.Regs.end(r))), Says.all(ds, xs, Hp.Mem.words(n, m, a)))))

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

def Open(+y: Rt.Layout, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +k: List<&2, Word(8n)>, +n: Nat, +e: Bool, +a: Nat) -> Data:
  Gc.And({t == Nt.Cell.ctor{k, n} : Nt.Cell}, Gc.And({d == e : Bool}, Hp.Ex(List<&2, A.Blk>, ds => Found(y, m, r, k, n, ds, xs, a))))

def open.of(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +fit: Gc.Regs.fit(y, r, new, old), +t: Nt.Cell, +d: Bool, +k: List<&2, Word(8n)>, +n: Nat, +e: Bool, +a: Nat, +ds: List<&2, A.Blk>, +xs: Gc.Tree, +ys: Gc.Tree, +rep: A.Rep(ds, xs, ys),
  h: Gc.Holds(Gc.Tree.cell{t, d, ys}, m, new, old, Nt.Wd.ptr{Nt.Cell.ctor{k, n}, e, a, False{}})) -> Open(y, m, r, t, d, xs, k, n, e, a):
  (e1, (e2, (sz, (+some, cs)))) = h
  +en = Equal.cong(Maybe<&2, Nt.Wd>, Nat, x => num.get(x), Some{Nt.Wd.num{n}}, Some{Nt.Wd.num{Gc.Tree.count(ys)}}, (%Gs.size.ctor(k, n, Nt.Mem.get(m, a)) : {_ == Some{Nt.Wd.num{Gc.Tree.count(ys)}} : Maybe<&2, Nt.Wd>}; sz))
  (e1, (e2, (ds, (%Equal.sym(Nat, n, Gc.Tree.count(ys), en) : Found(y, m, r, k, _, ds, xs, a);
    {\{Inl: \{Tuple: +has => l => (Gl.len.words(Gc.Tree.count(ys), m, a), (some, ((new.two(y, fine, r, new, old, fit, a, Gc.Tree.count(ys), has), Gn.new.end(y, fine, r, new, old, fit, a, Gc.Tree.count(ys), has)), says.list(ds, xs, ys, m, new, old, a, rep, l)))); \{}}; \{Inr: \{Inl: \{Tuple: +has => l => (Gl.len.words(Gc.Tree.count(ys), m, a), (some, ((old.start(y, fine, r, new, old, fit, a, Gc.Tree.count(ys), some, has), Gn.old.end(y, r, new, old, fit, a, Gc.Tree.count(ys), some, has)), says.list(ds, xs, ys, m, Nil{}, Gc.Spots.gen(old, a), a, rep, l)))); \{}}; \{Inr: \{Tuple: e3 => _ => K.ff(Found(y, m, r, k, Gc.Tree.count(ys), ds, xs, a), Equal.cong(Nt.Cell, Bool, c => is_frame(c), Nt.Cell.ctor{k, Gc.Tree.count(ys)}, Nt.Cell.frame{}, e3)); \{}}; \{}}}; \{}}} : @h2: Gc.Alt(Gc.And(Gc.Spots.has(new, a, Gc.Tree.count(ys)), Gc.Holds.list(ys, m, new, old, a)), Gc.Alt(Gc.And(Gc.Spots.has(old, a, Gc.Tree.count(ys)), Gc.Holds.list(ys, m, Nil{}, Gc.Spots.gen(old, a), a)), Gc.And({Nt.Cell.ctor{k, Gc.Tree.count(ys)} == Nt.Cell.frame{} : Nt.Cell}, Gc.And({a == Rt.Bottom.frame() : Nat}, Gc.And({Gc.Tree.count(ys) == 2n : Nat}, Gc.Holds.leaves(ys, m, a)))))) -> Found(y, m, r, k, Gc.Tree.count(ys), ds, xs, a)}((%en : Gc.Alt(Gc.And(Gc.Spots.has(new, a, Gc.Tree.count(ys)), Gc.Holds.list(ys, m, new, old, a)), Gc.Alt(Gc.And(Gc.Spots.has(old, a, Gc.Tree.count(ys)), Gc.Holds.list(ys, m, Nil{}, Gc.Spots.gen(old, a), a)), Gc.And({Nt.Cell.ctor{k, _} == Nt.Cell.frame{} : Nt.Cell}, Gc.And({a == Rt.Bottom.frame() : Nat}, Gc.And({Gc.Tree.count(ys) == 2n : Nat}, Gc.Holds.leaves(ys, m, a)))))); cs))))))

# LAW: the fields of a cell of a constructor, which the word w of h holds
def open(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +m: List<&2, Nt.Wd>, +r: Gc.Regs, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +fit: Gc.Regs.fit(y, r, new, old), +t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +k: List<&2, Word(8n)>, +n: Nat, +e: Bool, +a: Nat, +ou: Bool,
  h: Ah.Holds(Gc.Tree.cell{t, d, xs}, m, new, old, Nt.Wd.ptr{Nt.Cell.ctor{k, n}, e, a, ou})) -> Open(y, m, r, t, d, xs, k, n, e, a):
  {\{Inl: \{Tuple: _ => \{Tuple: +b => \{Tuple: +c => \{Tuple: +i => \{Tuple: +uq => \{Tuple: q => _ => K.ff(Open(y, m, r, t, d, xs, k, n, e, a), Equal.cong(Nt.Wd, Bool, w => Gc.Wd.is_arr(w), Nt.Wd.ptr{Nt.Cell.ctor{k, n}, e, a, ou}, Nt.Wd.arr{b, c, i, uq}, q)); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{Inr: \{Inl: p => open.of(y, fine, m, r, new, old, fit, t, d, k, n, e, a, Nil{}, xs, xs, Ah.rep.refl(Nil{}, xs), p); \{Inr: \{Tuple: +ds => \{Tuple: _ => \{Tuple: +ys => \{Tuple: +rep => p => open.of(y, fine, m, r, new, old, fit, t, d, k, n, e, a, ds, xs, ys, rep, p); \{}}; \{}}; \{}}; \{}}; \{}}}; \{}}} : @h2: Gc.Alt(Ah.Flat(Gc.Tree.cell{t, d, xs}, m, Nt.Wd.ptr{Nt.Cell.ctor{k, n}, e, a, ou}), Ah.Cell(t, d, xs, m, new, old, Nt.Wd.ptr{Nt.Cell.ctor{k, n}, e, a, ou})) -> Open(y, m, r, t, d, xs, k, n, e, a)}(Ah.open(t, d, xs, m, new, old, Nt.Wd.ptr{Nt.Cell.ctor{k, n}, e, a, ou}, h))

# What is known of the word of a value
# ------------------------------------

def Inner(z: Gc.Tree) -> Data:
  match z:
    case Gc.Tree.cell{Nt.Cell.ctor{_, _}, _, xs}:
      Wholes(xs)
    case _:
      Unit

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
    case 1n+(+p) Nt.Cell.ctor{_, _} e:
      K.ff(Inner(Re.Held.tree(1n+p, w, t, f, xs)), e)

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
      By.nat(Fl.Val.length(vs), n => Wholes(Re.Ctor.tree(n, k, Fl.Val.is_data(v), Re.Val.tree(vs, True{}))), Unit{}, p => Unit{})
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
      match b:
        case Fl.Val.nil{}:
          val.inner(a)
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
    case Fl.Val.ctor{+k, +vs}:
      By.nat(Fl.Val.length(vs), n => Inner(Re.Ctor.tree(n, k, Fl.Val.is_data(v), Re.Val.tree(vs, True{}))), Unit{}, p => list.wholes(vs))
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
  Ft.cap.of(Gc.Pages.most(), Hp.Eng.pages(g), K.le.trans(Hp.Eng.pages(g), Hp.Eng.max(g), U32.to_nat(Gc.Pages.most()), le, Ft.upto.le(Hp.Eng.max(g), Gc.Pages.most(), h)))

def leaf.no(-G: Data, +v: Nt.Wd, +m: List<&2, Nt.Wd>, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +t: Nt.Cell, +e: Bool, +a: Nat, +ou: Bool, h: Ah.Holds(Gc.Tree.leaf{v}, m, new, old, Nt.Wd.ptr{t, e, a, ou})) -> G:
  {\{Tuple: _ => p => K.ff(G, p); \{}} : @h2: Gc.And({v == Nt.Wd.ptr{t, e, a, ou} : Nt.Wd}, {False{} == True{} : Bool}) -> G}(Ah.leaf(v, m, new, old, Nt.Wd.ptr{t, e, a, ou}, h))

def inside.cell(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), z: Gc.Tree, u: Nt.Cell, +e: Bool, +a: Nat, +ou: Bool,
  +inner: Inner(z), +whole: Ss.T(Nd.Is.whole(z)), h: Ah.Holds(z, m, new, old, Nt.Wd.ptr{u, e, a, ou})) -> Ash.Inside(Hp.State.of(m, r, g), u, a):
  match z u inner whole h:
    case Gc.Tree.cell{+t, +d, +xs} Nt.Cell.ctor{+k, +n} in _ h0:
      {\{Tuple: +et => \{Tuple: _ => \{Tuple: +ds => \{Tuple: len => \{Tuple: +some => \{Tuple: +pl => says => (+two = {K.p2.fst(Gc.Le(2n, a), Gc.Le(Nat.add(n, a), Gc.Regs.end(r)), pl) : Gc.Le(2n, a)}; +le = {K.p2.snd(Gc.Le(2n, a), Gc.Le(Nat.add(n, a), Gc.Regs.end(r)), pl) : Gc.Le(Nat.add(n, a), Gc.Regs.end(r))}; +end = {Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}; +cap = {end.cap(y, q, max, r, g, new, old, live) : Ft.Cap(Gc.Pages.most(), end)}; +pg = Gr.live.pages(y, q, max, r, g, new, old, live); +le1 = {(%pg : Gc.Le(Nat.add(n, a), _); le) : Gc.Le(Nat.add(n, a), end)}; +ws = {(%et : Inner(Gc.Tree.cell{_, d, xs}); in) : Wholes(xs)}; (Hp.Mem.words(n, m, a), ((some, Ft.below(n, end, cap, L.le([n, a, end], [L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}], L.V{0n}, L.V{2n}, (le1, {==})))), (len, ((two, Ft.below(a, end, cap, L.le([n, a, end], [L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}], L.V{1n}, L.V{2n}, (le1, {==})))), (cells.in(n, m, r, g, end, {==}, cap, a, le1), says.values(ds, xs, Hp.Mem.words(n, m, a), ws, says))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @h2: Open(y, m, r, t, d, xs, k, n, e, a) -> Ash.Inside(Hp.State.of(m, r, g), Nt.Cell.ctor{k, n}, a)}(open(y, fine, m, r, new, old, Wr.live.fit(y, q, max, r, g, new, old, live), t, d, xs, k, n, e, a, ou, h0))
    case Gc.Tree.leaf{+v} Nt.Cell.ctor{+k, +n} _ _ h0:
      leaf.no(Ash.Inside(Hp.State.of(m, r, g), u, a), v, m, new, old, u, e, a, ou, h0)
    case Gc.Tree.nil{} Nt.Cell.ctor{_, _} _ w0 _:
      K.ff(Ash.Inside(Hp.State.of(m, r, g), u, a), w0)
    case Gc.Tree.con{_, _} Nt.Cell.ctor{_, _} _ w0 _:
      K.ff(Ash.Inside(Hp.State.of(m, r, g), u, a), w0)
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
    case Ss.Fix{+y, +q, +max, _, _} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old} Tuple{+lv, _} True{} _ hs:
      Inr{(t, (a, (o, ({==}, inside.cell(y, layout, q, max, m, r, g, new, old, lv, Re.Tree.of(v), t, d, a, o, val.inner(v), Sm.tree.whole(v), hs)))))}
    case +x0 _ +h0 _ False{} e _:
      K.ff(Ash.Known(Ss.Here.state(h0), Nt.Wd.ptr{t, d, a, o}), e)

# LAW: a word of Data that is a scalar or a pointer is known
def known(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +v: Fl.Val, +w: Nt.Wd, +data: {Nt.Wd.is_data(w) == True{} : Bool}, +holds: Ss.Here.holds(h, Re.Tree.of(v), w), k: Gc.Alt({A.Wd.is_scalar(w) == True{} : Bool}, Is.ptr(w))) -> Ash.Known(Ss.Here.state(h), w):
  match k:
    case Inl{_}:
      k
    case Inr{Tuple{+t, Tuple{+d, Tuple{+a, Tuple{+o, +e}}}}}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : Ash.Known(Ss.Here.state(h), _)
      known.ptr(x, fine, h, live, v, t, d, a, o, (%e : {Nt.Wd.is_data(_) == True{} : Bool}; data), (%e : Ss.Here.holds(h, Re.Tree.of(v), _); holds))

# LAW: the tree of a value is that of the row that it is in an array
def tree.row(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +h: Ss.Here, +live: Ss.Here.live(x, h), +z: Gc.Tree, +whole: Ss.T(Nd.Is.whole(z)), +v: Nt.Wd, +holds: Ss.Here.holds(h, z, v), +t: A.Sh, +w: List<&2, Nt.Wd>, +row: A.Row.is(A.Sh.r(t), w), e: Ash.Elem(Ss.Here.state(h), v, t, w)) -> {z == A.Row.tree(t, w) : Gc.Tree}:
  match e:
    case Inl{Tuple{+et, +ew}}:
      %Equal.sym(A.Sh, t, A.Sh.one(), et) : {z == A.Row.tree(_, w) : Gc.Tree}
      %Equal.sym(List<&2, Nt.Wd>, w, [v], ew) : {z == A.Row.tree(A.Sh.one(), _) : Gc.Tree}
      {\{Ss.Here: +m => _ => _ => +new => +old => holds2 => \{Tuple: _ => \{Tuple: +s => _ => {\{Inl: p => says.scalar(Nil{}, z, v, s, says(Nil{}, z, z, m, new, old, v, Ah.rep.refl(Nil{}, z), p)); \{Inr: \{Tuple: +ds => \{Tuple: _ => \{Tuple: +y => \{Tuple: r => p => says.scalar(ds, z, v, s, says(ds, z, y, m, new, old, v, r, p)); \{}}; \{}}; \{}}; \{}}; \{}}} : @h2: Ah.Holds(z, m, new, old, v) -> {z == Gc.Tree.leaf{v} : Gc.Tree}}(holds2); \{}}; \{}}; \{}} : @h3: Ss.Here -> @holds2: Ss.Here.holds(h3, z, v) -> @row2: A.Row.is(1n, [v]) -> {z == Gc.Tree.leaf{v} : Gc.Tree}}(h, holds, (%ew : A.Row.is(1n, _); (%et : A.Row.is(A.Sh.r(_), w); row)))
    case Inr{Tuple{+k, Tuple{+n, Tuple{+a, Tuple{+ou, Tuple{+et, Tuple{+ev, cells}}}}}}}:
      %Equal.sym(A.Sh, t, A.Sh{k, n, True{}}, et) : {z == A.Row.tree(_, w) : Gc.Tree}
      {\{Ss.Fix: +y2 => +q => +max => _ => _ => \{Tuple: +layout => _ => \{Ss.Here: +m2 => +r2 => +g => +new2 => +old2 => \{Tuple: +lv => _ => +cs => hs => {\{Gc.Tree.cell: +t2 => +d => +xs => _ => h0 => {\{Tuple: +lw => +sc => \{Tuple: et2 => \{Tuple: ed => \{Tuple: +ds2 => \{Tuple: +len => \{Tuple: _ => \{Tuple: pl => says2 => (+le = {K.p2.snd(Gc.Le(2n, a), Gc.Le(Nat.add(n, a), Gc.Regs.end(r2)), pl) : Gc.Le(Nat.add(n, a), Gc.Regs.end(r2))}; +end = {Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}; +cap = {end.cap(y2, q, max, r2, g, new2, old2, lv) : Ft.Cap(Gc.Pages.most(), end)}; +pg = Gr.live.pages(y2, q, max, r2, g, new2, old2, lv); +le1 = {(%pg : Gc.Le(Nat.add(n, a), _); le) : Gc.Le(Nat.add(n, a), end)}; +us = {Hp.Mem.words(n, m2, a) : List<&2, Nt.Wd>}; +eq = {cells.same(Hp.State.of(m2, r2, g), us, w, a, Equal.trans(Nat, List.length(&2, Nt.Wd, us), n, List.length(&2, Nt.Wd, w), len, Equal.sym(Nat, List.length(&2, Nt.Wd, w), n, lw)), cells.in(n, m2, r2, g, end, {==}, cap, a, le1), cs) : {us == w : List<&2, Nt.Wd>}}; %Equal.sym(Nt.Cell, t2, Nt.Cell.ctor{k, n}, et2) : {Gc.Tree.cell{_, d, xs} == A.Row.tree(A.Sh{k, n, True{}}, w) : Gc.Tree}; %Equal.sym(Bool, d, True{}, ed) : {Gc.Tree.cell{Nt.Cell.ctor{k, n}, _, xs} == A.Row.tree(A.Sh{k, n, True{}}, w) : Gc.Tree}; Equal.cong(Gc.Tree, Gc.Tree, z2 => Gc.Tree.cell{Nt.Cell.ctor{k, n}, True{}, z2}, xs, A.Row.leaves(w), says.row(ds2, xs, w, (%eq : Says.all(ds2, xs, _); says2), sc))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @+row22: A.Row.is(n, w) -> @h22: Open(y2, m2, r2, t2, d, xs, k, n, True{}, a) -> {Gc.Tree.cell{t2, d, xs} == A.Row.tree(A.Sh{k, n, True{}}, w) : Gc.Tree}}((%et : A.Row.is(A.Sh.r(_), w); row), open(y2, layout, m2, r2, new2, old2, Wr.live.fit(y2, q, max, r2, g, new2, old2, lv), t2, d, xs, k, n, True{}, a, ou, h0)); \{Gc.Tree.leaf: +v2 => _ => h0 => leaf.no({Gc.Tree.leaf{v2} == A.Row.tree(A.Sh{k, n, True{}}, w) : Gc.Tree}, v2, m2, new2, old2, Nt.Cell.ctor{k, n}, True{}, a, ou, h0); \{Gc.Tree.nil: w0 => _ => K.ff({Gc.Tree.nil{} == A.Row.tree(A.Sh{k, n, True{}}, w) : Gc.Tree}, w0); \{Gc.Tree.con: +w2075 => +w2076 => w0 => _ => K.ff({Gc.Tree.con{w2075, w2076} == A.Row.tree(A.Sh{k, n, True{}}, w) : Gc.Tree}, w0); \{}}}}} : @z3: Gc.Tree -> @+whole2: Ss.T(Nd.Is.whole(z3)) -> @h32: Ah.Holds(z3, m2, new2, old2, Nt.Wd.ptr{Nt.Cell.ctor{k, n}, True{}, a, ou}) -> {z3 == A.Row.tree(A.Sh{k, n, True{}}, w) : Gc.Tree}}(z, whole, hs); \{}}; \{}}; \{}}; \{}} : @x2: Ss.Fix -> @+fine2: Ss.Fix.fine(x2) -> @h4: Ss.Here -> @+live2: Ss.Here.live(x2, h4) -> @+cells2: Aw.Cells(Ss.Here.state(h4), w, a) -> @+holds3: Ss.Here.holds(h4, z, Nt.Wd.ptr{Nt.Cell.ctor{k, n}, True{}, a, ou}) -> {z == A.Row.tree(A.Sh{k, n, True{}}, w) : Gc.Tree}}(x, fine, h, live, cells, (%ev : Ss.Here.holds(h, z, _); holds))
