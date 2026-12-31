# roles: the words of good values
# ===============================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../Compiler/Runtime/proofs/arr_half.bend as Afh
import ./block_state.bend as T
import ./block_load.bend as Ld

def Mem() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

# No word is none
# ---------------

def plain.some(w: Nt.Wd, h: {Gc.Wd.is_plain(w) == True{} : Bool}) -> {Nt.Wd.is_none(w) == False{} : Bool}:
  match w h:
    case Nt.Wd.ptr{_, _, _, _} _: {==}
    case Nt.Wd.ctor{_} _: {==}
    case Nt.Wd.odd{_} _: {==}
    case Nt.Wd.lab{_} _: {==}
    case Nt.Wd.rfl{} _: {==}
    case Nt.Wd.opq{} _: {==}
    case Nt.Wd.nil{} _: {==}
    case Nt.Wd.nat{_} _: {==}
    case Nt.Wd.word{_, _} _: {==}
    case Nt.Wd.u32{_} _: {==}
    case Nt.Wd.fun{_} _: {==}
    case Nt.Wd.exp{_} _: {==}
    case Nt.Wd.none{} e: K.ff({True{} == False{} : Bool}, e)
    case Nt.Wd.fwd{_} _: {==}
    case Nt.Wd.adr{_} _: {==}
    case Nt.Wd.num{_} _: {==}
    case Nt.Wd.arr{_, _, _, _} _: {==}
    case Nt.Wd.flat{_, _} _: {==}
    case Nt.Wd.slot{_, _} _: {==}
    case Nt.Wd.raw{_} _: {==}
    case Nt.Wd.hdr{_, _} _: {==}

def leaf.some(+k: Nt.Wd, +m: Mem(), +new: Spots(), +old: Spots(), +w: Nt.Wd, h: Gc.Holds(Gc.Tree.leaf{k}, m, new, old, w)) -> {Nt.Wd.is_none(w) == False{} : Bool}:
  (_, p) = h
  plain.some(w, p)

def ptr.some(+t: Nt.Cell, +d: Bool, +w: Nt.Wd, h: Hp.Ex(Nat, a => Hp.Ex(Bool, u => {w == Nt.Wd.ptr{t, d, a, u} : Nt.Wd}))) -> {Nt.Wd.is_none(w) == False{} : Bool}:
  (+a, (+u, +e)) = h
  %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, u}, e) : {Nt.Wd.is_none(_) == False{} : Bool}
  {==}

def cell.some(+t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +m: Mem(), +new: Spots(), +old: Spots(), +w: Nt.Wd, h: Gc.Alt(Ah.Flat(Gc.Tree.cell{t, d, xs}, m, w), Ah.Cell(t, d, xs, m, new, old, w))) -> {Nt.Wd.is_none(w) == False{} : Bool}:
  match h:
    case Inl{Tuple{_, Tuple{+a, Tuple{+s, Tuple{+k, Tuple{+u, Tuple{+e, _}}}}}}}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.arr{a, s, k, u}, e) : {Nt.Wd.is_none(_) == False{} : Bool}
      {==}
    case Inr{+k}: ptr.some(t, d, w, Ah.pointer(t, d, xs, m, new, old, w, k))

def nil.no(x: Gc.Tree, +m: Mem(), +new: Spots(), +old: Spots(), +w: Nt.Wd, -ds: List<&2, A.Blk>, r: A.Rep(ds, Gc.Tree.nil{}, x), h: Gc.Holds(x, m, new, old, w)) -> {Nt.Wd.is_none(w) == False{} : Bool}:
  match x r h:
    case Gc.Tree.nil{} _ e: Empty.absurd({Nt.Wd.is_none(w) == False{} : Bool}, e)
    case Gc.Tree.con{_, _} e _: Empty.absurd({Nt.Wd.is_none(w) == False{} : Bool}, e)
    case Gc.Tree.leaf{_} e _: Empty.absurd({Nt.Wd.is_none(w) == False{} : Bool}, e)
    case Gc.Tree.cell{_, _, _} e _: Empty.absurd({Nt.Wd.is_none(w) == False{} : Bool}, e)

def con.no(x: Gc.Tree, -a: Gc.Tree, -c: Gc.Tree, -ds: List<&2, A.Blk>, +m: Mem(), +new: Spots(), +old: Spots(), +w: Nt.Wd, r: A.Rep(ds, Gc.Tree.con{a, c}, x), h: Gc.Holds(x, m, new, old, w)) -> {Nt.Wd.is_none(w) == False{} : Bool}:
  match x r h:
    case Gc.Tree.nil{} e _: Empty.absurd({Nt.Wd.is_none(w) == False{} : Bool}, e)
    case Gc.Tree.con{_, _} _ e: Empty.absurd({Nt.Wd.is_none(w) == False{} : Bool}, e)
    case Gc.Tree.leaf{_} e _: Empty.absurd({Nt.Wd.is_none(w) == False{} : Bool}, e)
    case Gc.Tree.cell{_, _, _} e _: Empty.absurd({Nt.Wd.is_none(w) == False{} : Bool}, e)

# FACT: a word that holds a tree is not none
def some(z: Gc.Tree, +m: Mem(), +new: Spots(), +old: Spots(), +w: Nt.Wd, h: Ah.Holds(z, m, new, old, w)) -> {Nt.Wd.is_none(w) == False{} : Bool}:
  match z h:
    case Gc.Tree.leaf{+k} k1: leaf.some(k, m, new, old, w, Ah.leaf(k, m, new, old, w, k1))
    case Gc.Tree.cell{+t, +d, +xs} k1: cell.some(t, d, xs, m, new, old, w, Ah.open(t, d, xs, m, new, old, w, k1))
    case Gc.Tree.nil{} Inl{e}: Empty.absurd({Nt.Wd.is_none(w) == False{} : Bool}, e)
    case Gc.Tree.nil{} Inr{Tuple{+ds, Tuple{_, Tuple{+x, Tuple{r, p}}}}}: nil.no(x, m, new, old, w, ds, r, p)
    case Gc.Tree.con{_, _} Inl{e}: Empty.absurd({Nt.Wd.is_none(w) == False{} : Bool}, e)
    case Gc.Tree.con{+a, +c} Inr{Tuple{+ds, Tuple{_, Tuple{+x, Tuple{r, p}}}}}: con.no(x, a, c, ds, m, new, old, w, r, p)

# The flag of data
# ----------------

def ptr.data(+t: Nt.Cell, +d: Bool, +w: Nt.Wd, h: Hp.Ex(Nat, a => Hp.Ex(Bool, u => {w == Nt.Wd.ptr{t, d, a, u} : Nt.Wd}))) -> {Nt.Wd.is_data(w) == d : Bool}:
  (+a, (+u, +e)) = h
  %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, u}, e) : {Nt.Wd.is_data(_) == d : Bool}
  {==}

def cell.data.of(+t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +m: Mem(), +new: Spots(), +old: Spots(), +w: Nt.Wd, h: Gc.Alt(Ah.Flat(Gc.Tree.cell{t, d, xs}, m, w), Ah.Cell(t, d, xs, m, new, old, w))) -> {Nt.Wd.is_data(w) == d : Bool}:
  match h:
    case Inl{Tuple{+ds, Tuple{+a, Tuple{+s, Tuple{+k, Tuple{+u, Tuple{+e, Tuple{_, r}}}}}}}}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.arr{a, s, k, u}, e) : {Nt.Wd.is_data(_) == d : Bool}
      Equal.sym(Bool, d, True{}, Ah.arr.data(ds, a, s, k, t, d, xs, r))
    case Inr{+k}: ptr.data(t, d, w, Ah.pointer(t, d, xs, m, new, old, w, k))

def cell.data(+t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +m: Mem(), +new: Spots(), +old: Spots(), +w: Nt.Wd, h: Ah.Holds(Gc.Tree.cell{t, d, xs}, m, new, old, w)) -> {Nt.Wd.is_data(w) == d : Bool}:
  cell.data.of(t, d, xs, m, new, old, w, Ah.open(t, d, xs, m, new, old, w, h))

def leaf.is(+k: Nt.Wd, +m: Mem(), +new: Spots(), +old: Spots(), +w: Nt.Wd, h: Ah.Holds(Gc.Tree.leaf{k}, m, new, old, w)) -> {w == k : Nt.Wd}:
  Ah.holds.arr(m, new, old, k, w, Ah.leaf(k, m, new, old, w, h))

def leaf.data(+k: Nt.Wd, +m: Mem(), +new: Spots(), +old: Spots(), +w: Nt.Wd, h: Ah.Holds(Gc.Tree.leaf{k}, m, new, old, w)) -> {Nt.Wd.is_data(w) == Nt.Wd.is_data(k) : Bool}:
  Equal.cong(Nt.Wd, Bool, x => Nt.Wd.is_data(x), w, k, leaf.is(k, m, new, old, w, h))

# FACT: the word of a value of a term says whether it is data
def data(u: Fl.Val, +m: Mem(), +new: Spots(), +old: Spots(), +w: Nt.Wd, t: {Fl.Val.is_term(u) == True{} : Bool}, good: {Re.Val.is_good(u, Re.Place.value{}) == True{} : Bool}, h: Ah.Holds(Re.Tree.of(u), m, new, old, w)) -> {Nt.Wd.is_data(w) == Fl.Val.is_data(u) : Bool}:
  match u t good h:
    case Fl.Val.lab{+k} _ _ h1: leaf.data(Nt.Wd.lab{k}, m, new, old, w, h1)
    case Fl.Val.rfl{} _ _ h1: leaf.data(Nt.Wd.rfl{}, m, new, old, w, h1)
    case Fl.Val.opq{} _ _ h1: leaf.data(Nt.Wd.opq{}, m, new, old, w, h1)
    case Fl.Val.tup{+q0, +x1, +x2} _ _ h1: cell.data(Nt.Cell.pair{q0}, Fl.Val.is_data(Fl.Val.tup{q0, x1, x2}), Re.Pair.trees(Re.Tree.of(x1), Re.Tree.of(x2)), m, new, old, w, h1)
    case Fl.Val.ctor{+k0, Fl.Val.nil{}} _ _ h1: leaf.data(Nt.Wd.ctor{k0}, m, new, old, w, h1)
    case Fl.Val.ctor{+k0, Fl.Val.con{+x1, +x2}} _ _ h1: cell.data(Nt.Cell.ctor{k0, 1n+Fl.Val.length(x2)}, Fl.Val.is_data(Fl.Val.ctor{k0, Fl.Val.con{x1, x2}}), Re.Val.tree(Fl.Val.con{x1, x2}, True{}), m, new, old, w, h1)
    case Fl.Val.ctor{+k0, Fl.Val.lab{+k8}} _ no _: K.ff({Nt.Wd.is_data(w) == Fl.Val.is_data(Fl.Val.ctor{k0, Fl.Val.lab{k8}}) : Bool}, no)
    case Fl.Val.ctor{+k0, Fl.Val.rfl{}} _ no _: K.ff({Nt.Wd.is_data(w) == Fl.Val.is_data(Fl.Val.ctor{k0, Fl.Val.rfl{}}) : Bool}, no)
    case Fl.Val.ctor{+k0, Fl.Val.opq{}} _ no _: K.ff({Nt.Wd.is_data(w) == Fl.Val.is_data(Fl.Val.ctor{k0, Fl.Val.opq{}}) : Bool}, no)
    case Fl.Val.ctor{+k0, Fl.Val.tup{+q8, +x8, +y8}} _ no _: K.ff({Nt.Wd.is_data(w) == Fl.Val.is_data(Fl.Val.ctor{k0, Fl.Val.tup{q8, x8, y8}}) : Bool}, no)
    case Fl.Val.ctor{+k0, Fl.Val.ctor{+k8, +ws8}} _ no _: K.ff({Nt.Wd.is_data(w) == Fl.Val.is_data(Fl.Val.ctor{k0, Fl.Val.ctor{k8, ws8}}) : Bool}, no)
    case Fl.Val.ctor{+k0, Fl.Val.nat{+n8}} _ no _: K.ff({Nt.Wd.is_data(w) == Fl.Val.is_data(Fl.Val.ctor{k0, Fl.Val.nat{n8}}) : Bool}, no)
    case Fl.Val.ctor{+k0, Fl.Val.u32{+u8}} _ no _: K.ff({Nt.Wd.is_data(w) == Fl.Val.is_data(Fl.Val.ctor{k0, Fl.Val.u32{u8}}) : Bool}, no)
    case Fl.Val.ctor{+k0, Fl.Val.word{+n8, +w8}} _ no _: K.ff({Nt.Wd.is_data(w) == Fl.Val.is_data(Fl.Val.ctor{k0, Fl.Val.word{n8, w8}}) : Bool}, no)
    case Fl.Val.ctor{+k0, Fl.Val.odd{+k8}} _ no _: K.ff({Nt.Wd.is_data(w) == Fl.Val.is_data(Fl.Val.ctor{k0, Fl.Val.odd{k8}}) : Bool}, no)
    case Fl.Val.ctor{+k0, Fl.Val.fun{+f8, +ws8}} _ no _: K.ff({Nt.Wd.is_data(w) == Fl.Val.is_data(Fl.Val.ctor{k0, Fl.Val.fun{f8, ws8}}) : Bool}, no)
    case Fl.Val.ctor{+k0, Fl.Val.exp{+f8, +ws8}} _ no _: K.ff({Nt.Wd.is_data(w) == Fl.Val.is_data(Fl.Val.ctor{k0, Fl.Val.exp{f8, ws8}}) : Bool}, no)
    case Fl.Val.nat{+n} _ _ h1: leaf.data(Nt.Wd.nat{n}, m, new, old, w, h1)
    case Fl.Val.u32{U32{+u1}} _ _ h1: leaf.data(Nt.Wd.u32{u1}, m, new, old, w, h1)
    case Fl.Val.word{+n, +w1} _ _ h1: leaf.data(Nt.Wd.word{n, w1}, m, new, old, w, h1)
    case Fl.Val.odd{+k} no _ _: K.ff({Nt.Wd.is_data(w) == Fl.Val.is_data(Fl.Val.odd{k}) : Bool}, no)
    case Fl.Val.fun{+k0, Fl.Val.nil{}} _ _ h1: leaf.data(Nt.Wd.fun{k0}, m, new, old, w, h1)
    case Fl.Val.fun{+k0, Fl.Val.con{+x1, +x2}} _ _ h1: cell.data(Nt.Cell.fun{}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(x2), k0}}, Re.Val.tree(Fl.Val.con{x1, x2}, True{})}, m, new, old, w, h1)
    case Fl.Val.fun{+k0, Fl.Val.lab{+k8}} _ no _: K.ff({Nt.Wd.is_data(w) == Fl.Val.is_data(Fl.Val.fun{k0, Fl.Val.lab{k8}}) : Bool}, no)
    case Fl.Val.fun{+k0, Fl.Val.rfl{}} _ no _: K.ff({Nt.Wd.is_data(w) == Fl.Val.is_data(Fl.Val.fun{k0, Fl.Val.rfl{}}) : Bool}, no)
    case Fl.Val.fun{+k0, Fl.Val.opq{}} _ no _: K.ff({Nt.Wd.is_data(w) == Fl.Val.is_data(Fl.Val.fun{k0, Fl.Val.opq{}}) : Bool}, no)
    case Fl.Val.fun{+k0, Fl.Val.tup{+q8, +x8, +y8}} _ no _: K.ff({Nt.Wd.is_data(w) == Fl.Val.is_data(Fl.Val.fun{k0, Fl.Val.tup{q8, x8, y8}}) : Bool}, no)
    case Fl.Val.fun{+k0, Fl.Val.ctor{+k8, +ws8}} _ no _: K.ff({Nt.Wd.is_data(w) == Fl.Val.is_data(Fl.Val.fun{k0, Fl.Val.ctor{k8, ws8}}) : Bool}, no)
    case Fl.Val.fun{+k0, Fl.Val.nat{+n8}} _ no _: K.ff({Nt.Wd.is_data(w) == Fl.Val.is_data(Fl.Val.fun{k0, Fl.Val.nat{n8}}) : Bool}, no)
    case Fl.Val.fun{+k0, Fl.Val.u32{+u8}} _ no _: K.ff({Nt.Wd.is_data(w) == Fl.Val.is_data(Fl.Val.fun{k0, Fl.Val.u32{u8}}) : Bool}, no)
    case Fl.Val.fun{+k0, Fl.Val.word{+n8, +w8}} _ no _: K.ff({Nt.Wd.is_data(w) == Fl.Val.is_data(Fl.Val.fun{k0, Fl.Val.word{n8, w8}}) : Bool}, no)
    case Fl.Val.fun{+k0, Fl.Val.odd{+k8}} _ no _: K.ff({Nt.Wd.is_data(w) == Fl.Val.is_data(Fl.Val.fun{k0, Fl.Val.odd{k8}}) : Bool}, no)
    case Fl.Val.fun{+k0, Fl.Val.fun{+f8, +ws8}} _ no _: K.ff({Nt.Wd.is_data(w) == Fl.Val.is_data(Fl.Val.fun{k0, Fl.Val.fun{f8, ws8}}) : Bool}, no)
    case Fl.Val.fun{+k0, Fl.Val.exp{+f8, +ws8}} _ no _: K.ff({Nt.Wd.is_data(w) == Fl.Val.is_data(Fl.Val.fun{k0, Fl.Val.exp{f8, ws8}}) : Bool}, no)
    case Fl.Val.exp{+k0, Fl.Val.nil{}} _ _ h1: leaf.data(Nt.Wd.exp{k0}, m, new, old, w, h1)
    case Fl.Val.exp{+k0, Fl.Val.con{+x1, +x2}} _ _ h1: cell.data(Nt.Cell.exp{}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(x2), k0}}, Re.Val.tree(Fl.Val.con{x1, x2}, True{})}, m, new, old, w, h1)
    case Fl.Val.exp{+k0, Fl.Val.lab{+k8}} _ no _: K.ff({Nt.Wd.is_data(w) == Fl.Val.is_data(Fl.Val.exp{k0, Fl.Val.lab{k8}}) : Bool}, no)
    case Fl.Val.exp{+k0, Fl.Val.rfl{}} _ no _: K.ff({Nt.Wd.is_data(w) == Fl.Val.is_data(Fl.Val.exp{k0, Fl.Val.rfl{}}) : Bool}, no)
    case Fl.Val.exp{+k0, Fl.Val.opq{}} _ no _: K.ff({Nt.Wd.is_data(w) == Fl.Val.is_data(Fl.Val.exp{k0, Fl.Val.opq{}}) : Bool}, no)
    case Fl.Val.exp{+k0, Fl.Val.tup{+q8, +x8, +y8}} _ no _: K.ff({Nt.Wd.is_data(w) == Fl.Val.is_data(Fl.Val.exp{k0, Fl.Val.tup{q8, x8, y8}}) : Bool}, no)
    case Fl.Val.exp{+k0, Fl.Val.ctor{+k8, +ws8}} _ no _: K.ff({Nt.Wd.is_data(w) == Fl.Val.is_data(Fl.Val.exp{k0, Fl.Val.ctor{k8, ws8}}) : Bool}, no)
    case Fl.Val.exp{+k0, Fl.Val.nat{+n8}} _ no _: K.ff({Nt.Wd.is_data(w) == Fl.Val.is_data(Fl.Val.exp{k0, Fl.Val.nat{n8}}) : Bool}, no)
    case Fl.Val.exp{+k0, Fl.Val.u32{+u8}} _ no _: K.ff({Nt.Wd.is_data(w) == Fl.Val.is_data(Fl.Val.exp{k0, Fl.Val.u32{u8}}) : Bool}, no)
    case Fl.Val.exp{+k0, Fl.Val.word{+n8, +w8}} _ no _: K.ff({Nt.Wd.is_data(w) == Fl.Val.is_data(Fl.Val.exp{k0, Fl.Val.word{n8, w8}}) : Bool}, no)
    case Fl.Val.exp{+k0, Fl.Val.odd{+k8}} _ no _: K.ff({Nt.Wd.is_data(w) == Fl.Val.is_data(Fl.Val.exp{k0, Fl.Val.odd{k8}}) : Bool}, no)
    case Fl.Val.exp{+k0, Fl.Val.fun{+f8, +ws8}} _ no _: K.ff({Nt.Wd.is_data(w) == Fl.Val.is_data(Fl.Val.exp{k0, Fl.Val.fun{f8, ws8}}) : Bool}, no)
    case Fl.Val.exp{+k0, Fl.Val.exp{+f8, +ws8}} _ no _: K.ff({Nt.Wd.is_data(w) == Fl.Val.is_data(Fl.Val.exp{k0, Fl.Val.exp{f8, ws8}}) : Bool}, no)
    case Fl.Val.nil{} no _ _: K.ff({Nt.Wd.is_data(w) == Fl.Val.is_data(Fl.Val.nil{}) : Bool}, no)
    case Fl.Val.con{+x1, +x2} no _ _: K.ff({Nt.Wd.is_data(w) == Fl.Val.is_data(Fl.Val.con{x1, x2}) : Bool}, no)

# The word that is shared
# -----------------------

# what Op.share gives for w
def Shares(+w: Nt.Wd) -> Data:
  {Nt.Op.run(Nt.Op.share{}, w, Nt.Wd.none{}) == Some{Nt.Wd.with_u(w, False{})} : Maybe<&2, Nt.Wd>}

def Shared(+z: Gc.Tree, +m: Mem(), +new: Spots(), +old: Spots(), +w: Nt.Wd) -> Data:
  Gc.And(Shares(w), Ah.Holds(z, m, new, old, Nt.Wd.with_u(w, False{})))

def leaf.share(+k: Nt.Wd, +m: Mem(), +new: Spots(), +old: Spots(), +w: Nt.Wd, +s: Shares(k), +i: {Nt.Wd.with_u(k, False{}) == k : Nt.Wd}, +h: Ah.Holds(Gc.Tree.leaf{k}, m, new, old, w)) -> Shared(Gc.Tree.leaf{k}, m, new, old, w):
  +e = {Equal.sym(Nt.Wd, w, k, leaf.is(k, m, new, old, w, h)) : {k == w : Nt.Wd}}
  ((%e : Shares(_); s), (%e : Ah.Holds(Gc.Tree.leaf{k}, m, new, old, Nt.Wd.with_u(_, False{})); %Equal.sym(Nt.Wd, Nt.Wd.with_u(k, False{}), k, i) : Ah.Holds(Gc.Tree.leaf{k}, m, new, old, _); %leaf.is(k, m, new, old, w, h) : Ah.Holds(Gc.Tree.leaf{k}, m, new, old, _); h))

def end.of(+r: Gc.Regs, +new: Spots(), +old: Spots(), +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +g: Hp.Eng, +live: Hp.Live(y, q, max, r, g, new, old)) -> Gc.And({Gc.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Ft.Cap(Gc.Pages.most(), Gc.Regs.end(r))):
  T.pages.of(r, new, old, y, q, max, g, live)

def bound(+m: Mem(), +g: Hp.Eng, +end: Nat, +a: Nat, +w: Nt.Wd, +e: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +h: {Nt.Mem.load.if(Nt.Mem.has(a, Hp.Eng.pages(g)), m, a) == Some{w} : Maybe<&2, Nt.Wd>}) -> Gc.Le(1n+a, end):
  %Equal.sym(Nat, end, Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), e) : Gc.Le(1n+a, _)
  Ld.lt.le(a, Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), Ld.has.of(Nt.Mem.has(a, Hp.Eng.pages(g)), m, a, w, h))

def loaded.eq(-l: Maybe<&2, Nt.Wd>, +t: Nt.Cell, +x: Gc.Tree, +m: Mem(), +new: Spots(), +old: Spots(), h: Ah.Loaded(l, t, x, m, new, old)) -> Hp.Ex(Nt.Wd, w => {l == Some{w} : Maybe<&2, Nt.Wd>}):
  (+w, (e, _)) = h
  (w, e)

def ptr.eight(+m: Mem(), +g: Hp.Eng, +r: Gc.Regs, +a: Nat, +e: Gc.And({Gc.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Ft.Cap(Gc.Pages.most(), Gc.Regs.end(r))), h: Hp.Ex(Nt.Wd, w => {Nt.Mem.load.if(Nt.Mem.has(a, Hp.Eng.pages(g)), m, a) == Some{w} : Maybe<&2, Nt.Wd>})) -> {Nt.Nat.fits8(a) == True{} : Bool}:
  match e h:
    case Tuple{+e1, +cap} Tuple{+w, +l}: Ft.eight(a, Gc.Regs.end(r), cap, bound(m, g, Gc.Regs.end(r), a, w, e1, l))

def cell.back(+t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +m: Mem(), +new: Spots(), +old: Spots(), +a: Nat, +u: Bool, h: Ah.Cell(t, d, xs, m, new, old, Nt.Wd.ptr{t, d, a, u})) -> Ah.Holds(Gc.Tree.cell{t, d, xs}, m, new, old, Nt.Wd.ptr{t, d, a, False{}}):
  match h:
    case Inl{k}: Inl{k}
    case Inr{Tuple{+ds, Tuple{dir, Tuple{+ys, Tuple{r, p}}}}}: Inr{(ds, (dir, (Gc.Tree.cell{t, d, ys}, (Ah.rep.cell(ds, t, d, xs, ys, r), p))))}

def ptr.share(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +x: Gc.Tree, +at: {Hp.Tree.at(xs, 0n) == Some{x} : Maybe<&2, Gc.Tree>}, +w: Nt.Wd, +k: Ah.Cell(t, d, xs, m, new, old, w), h: Hp.Ex(Nat, a => Hp.Ex(Bool, u => {w == Nt.Wd.ptr{t, d, a, u} : Nt.Wd}))) -> Shared(Gc.Tree.cell{t, d, xs}, m, new, old, w):
  (+a, (+u, +e)) = h
  +k1 = {(%e : Ah.Cell(t, d, xs, m, new, old, _); k) : Ah.Cell(t, d, xs, m, new, old, Nt.Wd.ptr{t, d, a, u})}
  +f8 = ptr.eight(m, g, r, a, end.of(r, new, old, y, q, max, g, live), loaded.eq(Nt.Mem.load(m, Hp.Eng.pages(g), Nt.Wd.ptr{t, d, a, u}, 0n), t, x, m, new, old, Ah.load(y, fine, q, max, m, r, g, new, old, live, t, d, xs, Nt.Wd.ptr{t, d, a, u}, k1, 0n, x, at)))
  %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, u}, e) : Shared(Gc.Tree.cell{t, d, xs}, m, new, old, _)
  (O.fit.yes(Nt.Wd.ptr{t, d, a, False{}}, Nt.Nat.fits8(a), f8), cell.back(t, d, xs, m, new, old, a, u, k1))

def arr.fit(+m: Mem(), +ds: List<&2, A.Blk>, +a: Nat, +s: Nat, +k: Nat, +z: Gc.Tree, dir: Ah.Dir.of(m, ds), h: A.Arr(ds, a, s, k, z)) -> {Nt.Wd.fit(Nt.Wd.arr{a, s, k, False{}}) == Some{Nt.Wd.arr{a, s, k, False{}}} : Maybe<&2, Nt.Wd>}:
  (+max, (+most, +flat)) = dir
  Afh.fit(Nt.Mem.get(m, Nt.Flat.at()), ds, max, a, s, k, z, Ft.upto.le(max, Gc.Pages.most(), most), flat, h)

def arr.share(+m: Mem(), +new: Spots(), +old: Spots(), +z: Gc.Tree, +ds: List<&2, A.Blk>, +a: Nat, +s: Nat, +k: Nat, +u: Bool, +dir: Ah.Dir.of(m, ds), +h: A.Arr(ds, a, s, k, z)) -> Shared(z, m, new, old, Nt.Wd.arr{a, s, k, u}):
  (arr.fit(m, ds, a, s, k, z, dir, h), Ah.arr.in(z, m, new, old, ds, a, s, k, False{}, dir, h))

def cell.share.of(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +x: Gc.Tree, +at: {Hp.Tree.at(xs, 0n) == Some{x} : Maybe<&2, Gc.Tree>}, +w: Nt.Wd, h: Gc.Alt(Ah.Flat(Gc.Tree.cell{t, d, xs}, m, w), Ah.Cell(t, d, xs, m, new, old, w))) -> Shared(Gc.Tree.cell{t, d, xs}, m, new, old, w):
  match h:
    case Inl{Tuple{+ds, Tuple{+a, Tuple{+s, Tuple{+k, Tuple{+u, Tuple{+e, Tuple{+dir, +r1}}}}}}}}:
      %Equal.sym(Nt.Wd, w, Nt.Wd.arr{a, s, k, u}, e) : Shared(Gc.Tree.cell{t, d, xs}, m, new, old, _)
      arr.share(m, new, old, Gc.Tree.cell{t, d, xs}, ds, a, s, k, u, dir, r1)
    case Inr{+k}: ptr.share(y, fine, q, max, m, r, g, new, old, live, t, d, xs, x, at, w, k, Ah.pointer(t, d, xs, m, new, old, w, k))

def cell.share(+y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +t: Nt.Cell, +d: Bool, +xs: Gc.Tree, +x: Gc.Tree, +at: {Hp.Tree.at(xs, 0n) == Some{x} : Maybe<&2, Gc.Tree>}, +w: Nt.Wd, h: Ah.Holds(Gc.Tree.cell{t, d, xs}, m, new, old, w)) -> Shared(Gc.Tree.cell{t, d, xs}, m, new, old, w):
  cell.share.of(y, fine, q, max, m, r, g, new, old, live, t, d, xs, x, at, w, Ah.open(t, d, xs, m, new, old, w, h))

# FACT: the word of a good value can be shared, and holds it then, too
def share(u: Fl.Val, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Hp.Live(y, q, max, r, g, new, old), +w: Nt.Wd, good: {Re.Val.is_good(u, Re.Place.value{}) == True{} : Bool}, h: Ah.Holds(Re.Tree.of(u), m, new, old, w)) -> Shared(Re.Tree.of(u), m, new, old, w):
  match u good h:
    case Fl.Val.lab{+k} _ h1: leaf.share(Nt.Wd.lab{k}, m, new, old, w, {==}, {==}, h1)
    case Fl.Val.rfl{} _ h1: leaf.share(Nt.Wd.rfl{}, m, new, old, w, {==}, {==}, h1)
    case Fl.Val.opq{} _ h1: leaf.share(Nt.Wd.opq{}, m, new, old, w, {==}, {==}, h1)
    case Fl.Val.tup{+q0, +x1, +x2} _ h1: cell.share(y, fine, q, max, m, r, g, new, old, live, Nt.Cell.pair{q0}, Fl.Val.is_data(Fl.Val.tup{q0, x1, x2}), Re.Pair.trees(Re.Tree.of(x1), Re.Tree.of(x2)), Re.Tree.of(x1), {==}, w, h1)
    case Fl.Val.ctor{+k0, Fl.Val.nil{}} _ h1: leaf.share(Nt.Wd.ctor{k0}, m, new, old, w, {==}, {==}, h1)
    case Fl.Val.ctor{+k0, Fl.Val.con{+x1, +x2}} _ h1: cell.share(y, fine, q, max, m, r, g, new, old, live, Nt.Cell.ctor{k0, 1n+Fl.Val.length(x2)}, Fl.Val.is_data(Fl.Val.ctor{k0, Fl.Val.con{x1, x2}}), Re.Val.tree(Fl.Val.con{x1, x2}, True{}), Re.Tree.of(x1), {==}, w, h1)
    case Fl.Val.ctor{+k0, Fl.Val.lab{+k8}} no _: K.ff(Shared(Re.Tree.of(Fl.Val.ctor{k0, Fl.Val.lab{k8}}), m, new, old, w), no)
    case Fl.Val.ctor{+k0, Fl.Val.rfl{}} no _: K.ff(Shared(Re.Tree.of(Fl.Val.ctor{k0, Fl.Val.rfl{}}), m, new, old, w), no)
    case Fl.Val.ctor{+k0, Fl.Val.opq{}} no _: K.ff(Shared(Re.Tree.of(Fl.Val.ctor{k0, Fl.Val.opq{}}), m, new, old, w), no)
    case Fl.Val.ctor{+k0, Fl.Val.tup{+q8, +x8, +y8}} no _: K.ff(Shared(Re.Tree.of(Fl.Val.ctor{k0, Fl.Val.tup{q8, x8, y8}}), m, new, old, w), no)
    case Fl.Val.ctor{+k0, Fl.Val.ctor{+k8, +ws8}} no _: K.ff(Shared(Re.Tree.of(Fl.Val.ctor{k0, Fl.Val.ctor{k8, ws8}}), m, new, old, w), no)
    case Fl.Val.ctor{+k0, Fl.Val.nat{+n8}} no _: K.ff(Shared(Re.Tree.of(Fl.Val.ctor{k0, Fl.Val.nat{n8}}), m, new, old, w), no)
    case Fl.Val.ctor{+k0, Fl.Val.u32{+u8}} no _: K.ff(Shared(Re.Tree.of(Fl.Val.ctor{k0, Fl.Val.u32{u8}}), m, new, old, w), no)
    case Fl.Val.ctor{+k0, Fl.Val.word{+n8, +w8}} no _: K.ff(Shared(Re.Tree.of(Fl.Val.ctor{k0, Fl.Val.word{n8, w8}}), m, new, old, w), no)
    case Fl.Val.ctor{+k0, Fl.Val.odd{+k8}} no _: K.ff(Shared(Re.Tree.of(Fl.Val.ctor{k0, Fl.Val.odd{k8}}), m, new, old, w), no)
    case Fl.Val.ctor{+k0, Fl.Val.fun{+f8, +ws8}} no _: K.ff(Shared(Re.Tree.of(Fl.Val.ctor{k0, Fl.Val.fun{f8, ws8}}), m, new, old, w), no)
    case Fl.Val.ctor{+k0, Fl.Val.exp{+f8, +ws8}} no _: K.ff(Shared(Re.Tree.of(Fl.Val.ctor{k0, Fl.Val.exp{f8, ws8}}), m, new, old, w), no)
    case Fl.Val.nat{+n} fi h1: leaf.share(Nt.Wd.nat{n}, m, new, old, w, O.fit.yes(Nt.Wd.nat{n}, Nt.Nat.fits(n), fi), {==}, h1)
    case Fl.Val.u32{U32{+u1}} _ h1: leaf.share(Nt.Wd.u32{u1}, m, new, old, w, {==}, {==}, h1)
    case Fl.Val.word{+n, +w1} fi h1: leaf.share(Nt.Wd.word{n, w1}, m, new, old, w, O.fit.yes(Nt.Wd.word{n, w1}, Nat.is_le(n, 32n), fi), {==}, h1)
    case Fl.Val.odd{+k} _ h1: leaf.share(Nt.Wd.odd{k}, m, new, old, w, {==}, {==}, h1)
    case Fl.Val.fun{+k0, Fl.Val.nil{}} _ h1: leaf.share(Nt.Wd.fun{k0}, m, new, old, w, {==}, {==}, h1)
    case Fl.Val.fun{+k0, Fl.Val.con{+x1, +x2}} _ h1: cell.share(y, fine, q, max, m, r, g, new, old, live, Nt.Cell.fun{}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(x2), k0}}, Re.Val.tree(Fl.Val.con{x1, x2}, True{})}, Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(x2), k0}}, {==}, w, h1)
    case Fl.Val.fun{+k0, Fl.Val.lab{+k8}} no _: K.ff(Shared(Re.Tree.of(Fl.Val.fun{k0, Fl.Val.lab{k8}}), m, new, old, w), no)
    case Fl.Val.fun{+k0, Fl.Val.rfl{}} no _: K.ff(Shared(Re.Tree.of(Fl.Val.fun{k0, Fl.Val.rfl{}}), m, new, old, w), no)
    case Fl.Val.fun{+k0, Fl.Val.opq{}} no _: K.ff(Shared(Re.Tree.of(Fl.Val.fun{k0, Fl.Val.opq{}}), m, new, old, w), no)
    case Fl.Val.fun{+k0, Fl.Val.tup{+q8, +x8, +y8}} no _: K.ff(Shared(Re.Tree.of(Fl.Val.fun{k0, Fl.Val.tup{q8, x8, y8}}), m, new, old, w), no)
    case Fl.Val.fun{+k0, Fl.Val.ctor{+k8, +ws8}} no _: K.ff(Shared(Re.Tree.of(Fl.Val.fun{k0, Fl.Val.ctor{k8, ws8}}), m, new, old, w), no)
    case Fl.Val.fun{+k0, Fl.Val.nat{+n8}} no _: K.ff(Shared(Re.Tree.of(Fl.Val.fun{k0, Fl.Val.nat{n8}}), m, new, old, w), no)
    case Fl.Val.fun{+k0, Fl.Val.u32{+u8}} no _: K.ff(Shared(Re.Tree.of(Fl.Val.fun{k0, Fl.Val.u32{u8}}), m, new, old, w), no)
    case Fl.Val.fun{+k0, Fl.Val.word{+n8, +w8}} no _: K.ff(Shared(Re.Tree.of(Fl.Val.fun{k0, Fl.Val.word{n8, w8}}), m, new, old, w), no)
    case Fl.Val.fun{+k0, Fl.Val.odd{+k8}} no _: K.ff(Shared(Re.Tree.of(Fl.Val.fun{k0, Fl.Val.odd{k8}}), m, new, old, w), no)
    case Fl.Val.fun{+k0, Fl.Val.fun{+f8, +ws8}} no _: K.ff(Shared(Re.Tree.of(Fl.Val.fun{k0, Fl.Val.fun{f8, ws8}}), m, new, old, w), no)
    case Fl.Val.fun{+k0, Fl.Val.exp{+f8, +ws8}} no _: K.ff(Shared(Re.Tree.of(Fl.Val.fun{k0, Fl.Val.exp{f8, ws8}}), m, new, old, w), no)
    case Fl.Val.exp{+k0, Fl.Val.nil{}} _ h1: leaf.share(Nt.Wd.exp{k0}, m, new, old, w, {==}, {==}, h1)
    case Fl.Val.exp{+k0, Fl.Val.con{+x1, +x2}} _ h1: cell.share(y, fine, q, max, m, r, g, new, old, live, Nt.Cell.exp{}, False{}, Gc.Tree.con{Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(x2), k0}}, Re.Val.tree(Fl.Val.con{x1, x2}, True{})}, Gc.Tree.leaf{Nt.Wd.hdr{2n+Fl.Val.length(x2), k0}}, {==}, w, h1)
    case Fl.Val.exp{+k0, Fl.Val.lab{+k8}} no _: K.ff(Shared(Re.Tree.of(Fl.Val.exp{k0, Fl.Val.lab{k8}}), m, new, old, w), no)
    case Fl.Val.exp{+k0, Fl.Val.rfl{}} no _: K.ff(Shared(Re.Tree.of(Fl.Val.exp{k0, Fl.Val.rfl{}}), m, new, old, w), no)
    case Fl.Val.exp{+k0, Fl.Val.opq{}} no _: K.ff(Shared(Re.Tree.of(Fl.Val.exp{k0, Fl.Val.opq{}}), m, new, old, w), no)
    case Fl.Val.exp{+k0, Fl.Val.tup{+q8, +x8, +y8}} no _: K.ff(Shared(Re.Tree.of(Fl.Val.exp{k0, Fl.Val.tup{q8, x8, y8}}), m, new, old, w), no)
    case Fl.Val.exp{+k0, Fl.Val.ctor{+k8, +ws8}} no _: K.ff(Shared(Re.Tree.of(Fl.Val.exp{k0, Fl.Val.ctor{k8, ws8}}), m, new, old, w), no)
    case Fl.Val.exp{+k0, Fl.Val.nat{+n8}} no _: K.ff(Shared(Re.Tree.of(Fl.Val.exp{k0, Fl.Val.nat{n8}}), m, new, old, w), no)
    case Fl.Val.exp{+k0, Fl.Val.u32{+u8}} no _: K.ff(Shared(Re.Tree.of(Fl.Val.exp{k0, Fl.Val.u32{u8}}), m, new, old, w), no)
    case Fl.Val.exp{+k0, Fl.Val.word{+n8, +w8}} no _: K.ff(Shared(Re.Tree.of(Fl.Val.exp{k0, Fl.Val.word{n8, w8}}), m, new, old, w), no)
    case Fl.Val.exp{+k0, Fl.Val.odd{+k8}} no _: K.ff(Shared(Re.Tree.of(Fl.Val.exp{k0, Fl.Val.odd{k8}}), m, new, old, w), no)
    case Fl.Val.exp{+k0, Fl.Val.fun{+f8, +ws8}} no _: K.ff(Shared(Re.Tree.of(Fl.Val.exp{k0, Fl.Val.fun{f8, ws8}}), m, new, old, w), no)
    case Fl.Val.exp{+k0, Fl.Val.exp{+f8, +ws8}} no _: K.ff(Shared(Re.Tree.of(Fl.Val.exp{k0, Fl.Val.exp{f8, ws8}}), m, new, old, w), no)
    case Fl.Val.nil{} _ h1: leaf.share(Nt.Wd.nil{}, m, new, old, w, {==}, {==}, h1)
    case Fl.Val.con{+x1, Fl.Val.nil{}} go h1: share(x1, y, fine, q, max, m, r, g, new, old, live, w, K.and.r(Fl.Val.is_term(x1), Re.Val.is_good(x1, Re.Place.value{}), K.and.l(Fl.Val.is_term(x1) && Re.Val.is_good(x1, Re.Place.value{}), True{}, go)), h1)
    case Fl.Val.con{+x1, Fl.Val.lab{+k8}} _ h1: cell.share(y, fine, q, max, m, r, g, new, old, live, Nt.Cell.con{}, False{}, Re.Pair.trees(Re.Tree.of(x1), Re.Tree.of(Fl.Val.lab{k8})), Re.Tree.of(x1), {==}, w, h1)
    case Fl.Val.con{+x1, Fl.Val.rfl{}} _ h1: cell.share(y, fine, q, max, m, r, g, new, old, live, Nt.Cell.con{}, False{}, Re.Pair.trees(Re.Tree.of(x1), Re.Tree.of(Fl.Val.rfl{})), Re.Tree.of(x1), {==}, w, h1)
    case Fl.Val.con{+x1, Fl.Val.opq{}} _ h1: cell.share(y, fine, q, max, m, r, g, new, old, live, Nt.Cell.con{}, False{}, Re.Pair.trees(Re.Tree.of(x1), Re.Tree.of(Fl.Val.opq{})), Re.Tree.of(x1), {==}, w, h1)
    case Fl.Val.con{+x1, Fl.Val.tup{+q8, +x8, +y8}} _ h1: cell.share(y, fine, q, max, m, r, g, new, old, live, Nt.Cell.con{}, False{}, Re.Pair.trees(Re.Tree.of(x1), Re.Tree.of(Fl.Val.tup{q8, x8, y8})), Re.Tree.of(x1), {==}, w, h1)
    case Fl.Val.con{+x1, Fl.Val.ctor{+k8, +ws8}} _ h1: cell.share(y, fine, q, max, m, r, g, new, old, live, Nt.Cell.con{}, False{}, Re.Pair.trees(Re.Tree.of(x1), Re.Tree.of(Fl.Val.ctor{k8, ws8})), Re.Tree.of(x1), {==}, w, h1)
    case Fl.Val.con{+x1, Fl.Val.nat{+n8}} _ h1: cell.share(y, fine, q, max, m, r, g, new, old, live, Nt.Cell.con{}, False{}, Re.Pair.trees(Re.Tree.of(x1), Re.Tree.of(Fl.Val.nat{n8})), Re.Tree.of(x1), {==}, w, h1)
    case Fl.Val.con{+x1, Fl.Val.u32{+u8}} _ h1: cell.share(y, fine, q, max, m, r, g, new, old, live, Nt.Cell.con{}, False{}, Re.Pair.trees(Re.Tree.of(x1), Re.Tree.of(Fl.Val.u32{u8})), Re.Tree.of(x1), {==}, w, h1)
    case Fl.Val.con{+x1, Fl.Val.word{+n8, +w8}} _ h1: cell.share(y, fine, q, max, m, r, g, new, old, live, Nt.Cell.con{}, False{}, Re.Pair.trees(Re.Tree.of(x1), Re.Tree.of(Fl.Val.word{n8, w8})), Re.Tree.of(x1), {==}, w, h1)
    case Fl.Val.con{+x1, Fl.Val.odd{+k8}} _ h1: cell.share(y, fine, q, max, m, r, g, new, old, live, Nt.Cell.con{}, False{}, Re.Pair.trees(Re.Tree.of(x1), Re.Tree.of(Fl.Val.odd{k8})), Re.Tree.of(x1), {==}, w, h1)
    case Fl.Val.con{+x1, Fl.Val.fun{+f8, +ws8}} _ h1: cell.share(y, fine, q, max, m, r, g, new, old, live, Nt.Cell.con{}, False{}, Re.Pair.trees(Re.Tree.of(x1), Re.Tree.of(Fl.Val.fun{f8, ws8})), Re.Tree.of(x1), {==}, w, h1)
    case Fl.Val.con{+x1, Fl.Val.exp{+f8, +ws8}} _ h1: cell.share(y, fine, q, max, m, r, g, new, old, live, Nt.Cell.con{}, False{}, Re.Pair.trees(Re.Tree.of(x1), Re.Tree.of(Fl.Val.exp{f8, ws8})), Re.Tree.of(x1), {==}, w, h1)
    case Fl.Val.con{+x1, Fl.Val.con{+d1, +d2}} _ h1: cell.share(y, fine, q, max, m, r, g, new, old, live, Nt.Cell.con{}, False{}, Re.Pair.trees(Re.Tree.of(x1), Re.Tree.of(Fl.Val.con{d1, d2})), Re.Tree.of(x1), {==}, w, h1)
