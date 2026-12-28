# collector: the words of a new cell
# ==================================

import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_head.bend as Hd

# Native's test of a new cell, for each first word
# ------------------------------------------------

def test.ctor(+k: List<&2, Word(8n)>, +m: Nat, +n: Nat, w: Nt.Wd, +rest: List<&2, Nt.Wd>) -> {Nt.Cell.fits(Nt.Cell.ctor{k, m}, n, Con{w, rest}) == Bool.and(Bool.and(Bool.and(Nat.is_eq(m, n), Nat.is_lt(0n, n)), Nat.is_lt(n, 16n)), Nt.Wd.all_flagged(Con{w, rest})) : Bool}:
  match w:
    case Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.num{_}:
      {==}
    case Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _}:
      {==}

def test.pair0(+n: Nat, w: Nt.Wd, +rest: List<&2, Nt.Wd>) -> {Nt.Cell.fits(Nt.Cell.pair{Bk.Quan.Q0{}}, n, Con{w, rest}) == Bool.and(Nat.is_eq(n, 2n), Nt.Wd.all_flagged(rest)) : Bool}:
  match w:
    case Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.num{_}:
      {==}
    case Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _}:
      {==}

def test.pair1(+n: Nat, w: Nt.Wd, +rest: List<&2, Nt.Wd>) -> {Nt.Cell.fits(Nt.Cell.pair{Bk.Quan.Q1{}}, n, Con{w, rest}) == Bool.and(Nat.is_eq(n, 2n), Nt.Wd.all_flagged(Con{w, rest})) : Bool}:
  match w:
    case Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.num{_}:
      {==}
    case Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _}:
      {==}

def test.pair2(+n: Nat, w: Nt.Wd, +rest: List<&2, Nt.Wd>) -> {Nt.Cell.fits(Nt.Cell.pair{Bk.Quan.Q2{}}, n, Con{w, rest}) == Bool.and(Nat.is_eq(n, 2n), Nt.Wd.all_flagged(Con{w, rest})) : Bool}:
  match w:
    case Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.num{_}:
      {==}
    case Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _}:
      {==}

def test.con(+n: Nat, w: Nt.Wd, +rest: List<&2, Nt.Wd>) -> {Nt.Cell.fits(Nt.Cell.con{}, n, Con{w, rest}) == Nat.is_eq(n, 2n) : Bool}:
  match w:
    case Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.num{_}:
      {==}
    case Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _}:
      {==}

# Words that hold trees
# ---------------------

# such a word is no none, no address of the host and no bytes
def leaf.plain(-v: Nt.Wd, -w: Nt.Wd, h: Sp.And({v == w : Nt.Wd}, {Sp.Wd.is_plain(w) == True{} : Bool})) -> {Sp.Wd.is_plain(w) == True{} : Bool}:
  (_, p) = h
  p

def held.flagged(x: Sp.Tree, -m: List<&2, Nt.Wd>, -new: List<&2, Sp.Spot>, -old: List<&2, Sp.Spot>, w: Nt.Wd, h: Sp.Holds(x, m, new, old, w)) -> {Nt.Wd.is_flagged(w) == True{} : Bool}:
  match x w:
    case Sp.Tree.leaf{+v} Nt.Wd.none{}:
      K.ff({False{} == True{} : Bool}, leaf.plain(v, Nt.Wd.none{}, h))
    case Sp.Tree.leaf{+v} Nt.Wd.slot{+a, +n}:
      K.ff({False{} == True{} : Bool}, leaf.plain(v, Nt.Wd.slot{a, n}, h))
    case Sp.Tree.leaf{+v} Nt.Wd.raw{+b}:
      K.ff({False{} == True{} : Bool}, leaf.plain(v, Nt.Wd.raw{b}, h))
    case Sp.Tree.cell{_, _, _} Nt.Wd.none{}:
      match h:
    case Sp.Tree.cell{_, _, _} Nt.Wd.slot{_, _}:
      match h:
    case Sp.Tree.cell{_, _, _} Nt.Wd.raw{_}:
      match h:
    case Sp.Tree.nil{} _:
      match h:
    case Sp.Tree.con{_, _} _:
      match h:
    case _ Nt.Wd.ptr{_, _, _, _}:
      {==}
    case _ Nt.Wd.ctor{_}:
      {==}
    case _ Nt.Wd.odd{_}:
      {==}
    case _ Nt.Wd.lab{_}:
      {==}
    case _ Nt.Wd.rfl{}:
      {==}
    case _ Nt.Wd.opq{}:
      {==}
    case _ Nt.Wd.nil{}:
      {==}
    case _ Nt.Wd.nat{_}:
      {==}
    case _ Nt.Wd.word{_, _}:
      {==}
    case _ Nt.Wd.u32{_}:
      {==}
    case _ Nt.Wd.fun{_}:
      {==}
    case _ Nt.Wd.exp{_}:
      {==}
    case _ Nt.Wd.hdr{_, _}:
      {==}
    case _ Nt.Wd.fwd{_}:
      {==}
    case _ Nt.Wd.adr{_}:
      {==}
    case _ Nt.Wd.num{_}:
      {==}
    case Sp.Tree.cell{_, _, _} Nt.Wd.flat{_, _}:
      match h:
    case Sp.Tree.leaf{+v} Nt.Wd.flat{+ws, +pg}:
      K.ff({False{} == True{} : Bool}, leaf.plain(v, Nt.Wd.flat{ws, pg}, h))
    case _ Nt.Wd.arr{_, _, _, _}:
      {==}

def all.flagged(xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, ws: List<&2, Nt.Wd>, h: Sp.Holds.all(xs, m, new, old, ws)) ->
  {Nt.Wd.all_flagged(ws) == True{} : Bool}:
  match xs ws h:
    case _ Nil{} _:
      {==}
    case Sp.Tree.con{+x, +rest} Con{+w, +more} Tuple{g, t}:
      K.and.i(Nt.Wd.is_flagged(w), Nt.Wd.all_flagged(more), held.flagged(x, m, new, old, w, g), all.flagged(rest, m, new, old, more, t))
    case Sp.Tree.nil{} Con{_, _} h0:
      match h0:
    case Sp.Tree.leaf{_} Con{_, _} h0:
      match h0:
    case Sp.Tree.cell{_, _, _} Con{_, _} h0:
      match h0:

# Shapes
# ------

# the words after a header, and what it says
def Headed(+ws: List<&2, Nt.Wd>, +m: Nat, +f: Nt.Fn, +rest: List<&2, Nt.Wd>) -> Data:
  Sp.And({ws == Con{Nt.Wd.hdr{m, f}, rest} : List<&2, Nt.Wd>}, Hp.Head.shape(Con{Nt.Wd.hdr{m, f}, rest}))

def head.inv(ws: List<&2, Nt.Wd>, h: Hp.Head.shape(ws)) -> Hp.Ex(Nat, m => Hp.Ex(Nt.Fn, f => Hp.Ex(List<&2, Nt.Wd>, rest => Headed(ws, m, f, rest)))):
  match ws h:
    case Con{Nt.Wd.hdr{+m, +f}, +rest} h0:
      (m, (f, (rest, ({==}, h0))))
    case Nil{} h0:
      match h0:
    case Con{Nt.Wd.ptr{_, _, _, _}, _} h0:
      match h0:
    case Con{Nt.Wd.ctor{_}, _} h0:
      match h0:
    case Con{Nt.Wd.odd{_}, _} h0:
      match h0:
    case Con{Nt.Wd.lab{_}, _} h0:
      match h0:
    case Con{Nt.Wd.rfl{}, _} h0:
      match h0:
    case Con{Nt.Wd.opq{}, _} h0:
      match h0:
    case Con{Nt.Wd.nil{}, _} h0:
      match h0:
    case Con{Nt.Wd.nat{_}, _} h0:
      match h0:
    case Con{Nt.Wd.word{_, _}, _} h0:
      match h0:
    case Con{Nt.Wd.u32{_}, _} h0:
      match h0:
    case Con{Nt.Wd.fun{_}, _} h0:
      match h0:
    case Con{Nt.Wd.exp{_}, _} h0:
      match h0:
    case Con{Nt.Wd.none{}, _} h0:
      match h0:
    case Con{Nt.Wd.fwd{_}, _} h0:
      match h0:
    case Con{Nt.Wd.adr{_}, _} h0:
      match h0:
    case Con{Nt.Wd.num{_}, _} h0:
      match h0:
    case Con{Nt.Wd.slot{_, _}, _} h0:
      match h0:
    case Con{Nt.Wd.raw{_}, _} h0:
      match h0:
    case Con{Nt.Wd.flat{_, _}, _} h0:
      match h0:
    case Con{Nt.Wd.arr{_, _, _, _}, _} h0:
      match h0:

# a cell of the kind t, whose first word is w, has n words, one at least
def Sized(+t: Nt.Cell, +n: Nat, +w: Nt.Wd) -> Data:
  Sp.And(Sp.Le(1n, n), {Nt.Op.size.of(t, w) == Some{Nt.Wd.num{n}} : Maybe<&2, Nt.Wd>})

def first(ws: List<&2, Nt.Wd>) -> Nt.Wd:
  Nt.Mem.get(ws, 0n)

def len(ws: List<&2, Nt.Wd>) -> Nat:
  List.length(&2, Nt.Wd, ws)

# the size of a cell with no header does not depend on its first word, but Bend asks for it

def size.ctor(+k: List<&2, Word(8n)>, +m: Nat, w: Nt.Wd) -> {Nt.Op.size.of(Nt.Cell.ctor{k, m}, w) == Some{Nt.Wd.num{m}} : Maybe<&2, Nt.Wd>}:
  match w:
    case Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.num{_}:
      {==}
    case Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _}:
      {==}

def size.pair(+q: Bk.Quan, w: Nt.Wd) -> {Nt.Op.size.of(Nt.Cell.pair{q}, w) == Some{Nt.Wd.num{2n}} : Maybe<&2, Nt.Wd>}:
  match w:
    case Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.num{_}:
      {==}
    case Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _}:
      {==}

def size.con(w: Nt.Wd) -> {Nt.Op.size.of(Nt.Cell.con{}, w) == Some{Nt.Wd.num{2n}} : Maybe<&2, Nt.Wd>}:
  match w:
    case Nt.Wd.ptr{_, _, _, _}:
      {==}
    case Nt.Wd.ctor{_}:
      {==}
    case Nt.Wd.odd{_}:
      {==}
    case Nt.Wd.lab{_}:
      {==}
    case Nt.Wd.rfl{}:
      {==}
    case Nt.Wd.opq{}:
      {==}
    case Nt.Wd.nil{}:
      {==}
    case Nt.Wd.nat{_}:
      {==}
    case Nt.Wd.word{_, _}:
      {==}
    case Nt.Wd.u32{_}:
      {==}
    case Nt.Wd.fun{_}:
      {==}
    case Nt.Wd.exp{_}:
      {==}
    case Nt.Wd.none{}:
      {==}
    case Nt.Wd.hdr{_, _}:
      {==}
    case Nt.Wd.fwd{_}:
      {==}
    case Nt.Wd.adr{_}:
      {==}
    case Nt.Wd.num{_}:
      {==}
    case Nt.Wd.slot{_, _}:
      {==}
    case Nt.Wd.raw{_}:
      {==}
    case Nt.Wd.flat{_, _}:
      {==}
    case Nt.Wd.arr{_, _, _, _}:
      {==}

def two.size(-t: Nt.Cell, +n: Nat, -w: Nt.Wd, e: {n == 2n : Nat}, h: {Nt.Op.size.of(t, w) == Some{Nt.Wd.num{2n}} : Maybe<&2, Nt.Wd>}) -> Sized(t, n, w):
  %Equal.sym(Nat, n, 2n, e) : Sized(t, _, w)
  ({==}, h)

# the size of a cell whose header says it. t: a function, a thunk or a frame
def head.size(+t: Nt.Cell, -ws: List<&2, Nt.Wd>, c: @+m: Nat -> @+f: Nt.Fn -> {Nt.Op.size.of(t, Nt.Wd.hdr{m, f}) == Some{Nt.Wd.num{m}} : Maybe<&2, Nt.Wd>},
  h: Hp.Ex(Nat, m => Hp.Ex(Nt.Fn, f => Hp.Ex(List<&2, Nt.Wd>, rest => Headed(ws, m, f, rest))))) -> Sized(t, len(ws), first(ws)):
  (+m, (+f, (+rest, (e, (+g, (_, _)))))) = h
  %Equal.sym(List<&2, Nt.Wd>, ws, Con{Nt.Wd.hdr{m, f}, rest}, e) : Sized(t, len(_), first(_))
  (K.le.of_zero(len(rest)), (%g : {Nt.Op.size.of(t, Nt.Wd.hdr{m, f}) == Some{Nt.Wd.num{_}} : Maybe<&2, Nt.Wd>}; c(m, f) : {Nt.Op.size.of(t, Nt.Wd.hdr{m, f}) == Some{Nt.Wd.num{1n+len(rest)}} : Maybe<&2, Nt.Wd>}))

def shape.size(t: Nt.Cell, +ws: List<&2, Nt.Wd>, h: Hp.Cell.shape(t, ws)) -> Sized(t, len(ws), first(ws)):
  match t:
    case Nt.Cell.ctor{+k, +m}:
      (e, (le, _)) = h
      (le, (%e : {Nt.Op.size.of(Nt.Cell.ctor{k, m}, first(ws)) == Some{Nt.Wd.num{_}} : Maybe<&2, Nt.Wd>}; size.ctor(k, m, first(ws))
        : {Nt.Op.size.of(Nt.Cell.ctor{k, m}, first(ws)) == Some{Nt.Wd.num{len(ws)}} : Maybe<&2, Nt.Wd>}))
    case Nt.Cell.pair{+q}:
      two.size(Nt.Cell.pair{q}, len(ws), first(ws), h, size.pair(q, first(ws)))
    case Nt.Cell.con{}:
      two.size(Nt.Cell.con{}, len(ws), first(ws), h, size.con(first(ws)))
    case Nt.Cell.fun{}:
      head.size(Nt.Cell.fun{}, ws, +m => +f => {==}, head.inv(ws, h))
    case Nt.Cell.exp{}:
      head.size(Nt.Cell.exp{}, ws, +m => +f => {==}, head.inv(ws, h))
    case Nt.Cell.frame{}:
      head.size(Nt.Cell.frame{}, ws, +m => +f => {==}, head.inv(ws, h))

# Native's test
# -------------

def le.bool(-a: Nat, -b: Nat, h: Sp.Le(a, b)) -> {Nat.is_le(a, b) == True{} : Bool}:
  h

def lt.bool(+a: Nat, +b: Nat, h: Sp.Le(1n+a, b)) -> {Nat.is_lt(a, b) == True{} : Bool}:
  K.le.lt(a, b, h)

def eq.bool(+a: Nat, -b: Nat, e: {a == b : Nat}) -> {Nat.is_eq(a, b) == True{} : Bool}:
  %e : {Nat.is_eq(a, _) == True{} : Bool}
  K.eq.refl(a)

def head.test(+t: Nt.Cell, -ws: List<&2, Nt.Wd>, c: @+m: Nat -> @+f: Nt.Fn -> @+rest: List<&2, Nt.Wd> ->
    {Nt.Cell.fits(t, m, Con{Nt.Wd.hdr{m, f}, rest}) == Bool.and(Bool.and(Nat.is_eq(m, m), Nat.is_lt(1n, m)), Nat.is_le(m, Nt.Cell.limit())) : Bool},
  h: Hp.Ex(Nat, m => Hp.Ex(Nt.Fn, f => Hp.Ex(List<&2, Nt.Wd>, rest => Headed(ws, m, f, rest))))) -> {Nt.Cell.fits(t, len(ws), ws) == True{} : Bool}:
  (+m, (+f, (+rest, (e, (g, (+a, b)))))) = h
  %Equal.sym(List<&2, Nt.Wd>, ws, Con{Nt.Wd.hdr{m, f}, rest}, e) : {Nt.Cell.fits(t, len(_), _) == True{} : Bool}
  %g : {Nt.Cell.fits(t, _, Con{Nt.Wd.hdr{m, f}, rest}) == True{} : Bool}
  %Equal.sym(Bool, Nt.Cell.fits(t, m, Con{Nt.Wd.hdr{m, f}, rest}), Bool.and(Bool.and(Nat.is_eq(m, m), Nat.is_lt(1n, m)), Nat.is_le(m, Nt.Cell.limit())), c(m, f, rest)) : {_ == True{} : Bool}
  K.and.i(Bool.and(Nat.is_eq(m, m), Nat.is_lt(1n, m)), Nat.is_le(m, Nt.Cell.limit()), K.and.i(Nat.is_eq(m, m), Nat.is_lt(1n, m), K.eq.refl(m), lt.bool(1n, m, a)), le.bool(m, Nt.Cell.limit(), b))

def flags.rest(+w: Nt.Wd, +rest: List<&2, Nt.Wd>, h: {Nt.Wd.all_flagged(Con{w, rest}) == True{} : Bool}) -> {Nt.Wd.all_flagged(rest) == True{} : Bool}:
  K.and.r(Nt.Wd.is_flagged(w), Nt.Wd.all_flagged(rest), h)

def shape.pair(q: Bk.Quan, +w: Nt.Wd, +rest: List<&2, Nt.Wd>, +h: {Nt.Wd.all_flagged(Con{w, rest}) == True{} : Bool}, +e: {len(Con{w, rest}) == 2n : Nat}) ->
  {Nt.Cell.fits(Nt.Cell.pair{q}, len(Con{w, rest}), Con{w, rest}) == True{} : Bool}:
  match q:
    case Bk.Quan.Q0{}:
      +n = len(Con{w, rest})
      %Equal.sym(Bool, Nt.Cell.fits(Nt.Cell.pair{Bk.Quan.Q0{}}, n, Con{w, rest}), Bool.and(Nat.is_eq(n, 2n), Nt.Wd.all_flagged(rest)), test.pair0(n, w, rest)) : {_ == True{} : Bool}
      K.and.i(Nat.is_eq(n, 2n), Nt.Wd.all_flagged(rest), eq.bool(n, 2n, e), flags.rest(w, rest, h))
    case Bk.Quan.Q1{}:
      +n = len(Con{w, rest})
      %Equal.sym(Bool, Nt.Cell.fits(Nt.Cell.pair{Bk.Quan.Q1{}}, n, Con{w, rest}), Bool.and(Nat.is_eq(n, 2n), Nt.Wd.all_flagged(Con{w, rest})), test.pair1(n, w, rest)) : {_ == True{} : Bool}
      K.and.i(Nat.is_eq(n, 2n), Nt.Wd.all_flagged(Con{w, rest}), eq.bool(n, 2n, e), h)
    case Bk.Quan.Q2{}:
      +n = len(Con{w, rest})
      %Equal.sym(Bool, Nt.Cell.fits(Nt.Cell.pair{Bk.Quan.Q2{}}, n, Con{w, rest}), Bool.and(Nat.is_eq(n, 2n), Nt.Wd.all_flagged(Con{w, rest})), test.pair2(n, w, rest)) : {_ == True{} : Bool}
      K.and.i(Nat.is_eq(n, 2n), Nt.Wd.all_flagged(Con{w, rest}), eq.bool(n, 2n, e), h)

def shape.ctor(+k: List<&2, Word(8n)>, +m: Nat, +w: Nt.Wd, +rest: List<&2, Nt.Wd>, +h: {Nt.Wd.all_flagged(Con{w, rest}) == True{} : Bool}, e: {m == len(Con{w, rest}) : Nat}, le: Sp.Le(len(Con{w, rest}), 15n)) ->
  {Nt.Cell.fits(Nt.Cell.ctor{k, m}, len(Con{w, rest}), Con{w, rest}) == True{} : Bool}:
  +n = len(Con{w, rest})
  +a = Nat.is_eq(m, n)
  +b = Nat.is_lt(0n, n)
  +c = Nat.is_lt(n, 16n)
  +d = Nt.Wd.all_flagged(Con{w, rest})
  %Equal.sym(Bool, Nt.Cell.fits(Nt.Cell.ctor{k, m}, n, Con{w, rest}), Bool.and(Bool.and(Bool.and(a, b), c), d), test.ctor(k, m, n, w, rest)) : {_ == True{} : Bool}
  K.and.i(Bool.and(Bool.and(a, b), c), d, K.and.i(Bool.and(a, b), c, K.and.i(a, b, eq.bool(m, n, e), {==}), lt.bool(n, 16n, le)), h)

def shape.con(+w: Nt.Wd, +rest: List<&2, Nt.Wd>, +e: {len(Con{w, rest}) == 2n : Nat}) -> {Nt.Cell.fits(Nt.Cell.con{}, len(Con{w, rest}), Con{w, rest}) == True{} : Bool}:
  %Equal.sym(Bool, Nt.Cell.fits(Nt.Cell.con{}, len(Con{w, rest}), Con{w, rest}), Nat.is_eq(len(Con{w, rest}), 2n), test.con(len(Con{w, rest}), w, rest)) : {_ == True{} : Bool}
  eq.bool(len(Con{w, rest}), 2n, e)

# words of the right number, which hold trees, are those of a cell
def shape.fits(t: Nt.Cell, ws: List<&2, Nt.Wd>, h: {Nt.Wd.all_flagged(ws) == True{} : Bool}, s: Hp.Cell.shape(t, ws)) -> {Nt.Cell.fits(t, len(ws), ws) == True{} : Bool}:
  match t ws:
    case Nt.Cell.ctor{+k, +m} Nil{}:
      (_, (le, _)) = s
      K.ff({Nt.Cell.fits(Nt.Cell.ctor{k, m}, 0n, Nil{}) == True{} : Bool}, le)
    case Nt.Cell.ctor{+k, +m} Con{+w, +rest}:
      (e, (_, le)) = s
      shape.ctor(k, m, w, rest, h, e, le)
    case Nt.Cell.pair{+q} Nil{}:
      K.zero.succ({Nt.Cell.fits(Nt.Cell.pair{q}, 0n, Nil{}) == True{} : Bool}, 1n, s)
    case Nt.Cell.pair{+q} Con{+w, +rest}:
      shape.pair(q, w, rest, h, s)
    case Nt.Cell.con{} Nil{}:
      K.zero.succ({Nt.Cell.fits(Nt.Cell.con{}, 0n, Nil{}) == True{} : Bool}, 1n, s)
    case Nt.Cell.con{} Con{+w, +rest}:
      shape.con(w, rest, s)
    case Nt.Cell.fun{} +ws0:
      head.test(Nt.Cell.fun{}, ws0, +m => +f => +rest => Hd.test.fun(m, f, rest), head.inv(ws0, s))
    case Nt.Cell.exp{} +ws0:
      head.test(Nt.Cell.exp{}, ws0, +m => +f => +rest => Hd.test.exp(m, f, rest), head.inv(ws0, s))
    case Nt.Cell.frame{} +ws0:
      head.test(Nt.Cell.frame{}, ws0, +m => +f => +rest => Hd.test.frame(m, f, rest), head.inv(ws0, s))
