# collector: words that hold trees
# ================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ../../../Shared/proofs/lin.bend as L
import ./gc_keep.bend as Kp

# the word w does not point to a word between lo and hi
def Still(+lo: Nat, +hi: Nat, w: Nt.Wd) -> Data:
  match w:
    case Nt.Wd.ptr{_, _, +a, +uw1731}:
      Sp.Alt(Sp.Le(1n+a, lo), Sp.Le(hi, a))
    case _:
      Unit

def Wd.is_fwd(w: Nt.Wd) -> Bool:
  match w:
    case Nt.Wd.fwd{_}:
      True{}
    case _:
      False{}

# the word that a test on one word takes besides (Select's Exp.any)
def any() -> Nt.Wd:
  Nt.Wd.none{}

# w is no mark, and the machine finds this out
def Quiet(+w: Nt.Wd) -> Data:
  Sp.And({Wd.is_fwd(w) == False{} : Bool}, {Nt.Test.run(Nt.Test.fwd{}, w, any()) == Some{False{}} : Maybe<&2, Bool>})

# w is no pointer, and the machine finds this out
def Plain(+lo: Nat, +hi: Nat, +w: Nt.Wd) -> Data:
  Sp.And({Nt.Test.run(Nt.Test.ptr{}, w, any()) == Some{False{}} : Maybe<&2, Bool>}, Still(lo, hi, w))

def plain.quiet(w: Nt.Wd, h: {Sp.Wd.is_plain(w) == True{} : Bool}) -> Quiet(w):
  match w:
    case Nt.Wd.ctor{+x}:
      ({==}, {==})
    case Nt.Wd.odd{+x}:
      ({==}, {==})
    case Nt.Wd.lab{+x}:
      ({==}, {==})
    case Nt.Wd.rfl{}:
      ({==}, {==})
    case Nt.Wd.opq{}:
      ({==}, {==})
    case Nt.Wd.nil{}:
      ({==}, {==})
    case Nt.Wd.nat{+x}:
      ({==}, {==})
    case Nt.Wd.word{+x, +z}:
      ({==}, {==})
    case Nt.Wd.u32{+x}:
      ({==}, {==})
    case Nt.Wd.fun{+x}:
      ({==}, {==})
    case Nt.Wd.exp{+x}:
      ({==}, {==})
    case Nt.Wd.hdr{+x, +z}:
      ({==}, {==})
    case Nt.Wd.ptr{+x, +z, +u, +uw1732}:
      K.ff(Quiet(Nt.Wd.ptr{x, z, u, uw1732}), h)
    case Nt.Wd.none{}:
      K.ff(Quiet(Nt.Wd.none{}), h)
    case Nt.Wd.fwd{+x}:
      K.ff(Quiet(Nt.Wd.fwd{x}), h)
    case Nt.Wd.adr{+x}:
      K.ff(Quiet(Nt.Wd.adr{x}), h)
    case Nt.Wd.num{+x}:
      K.ff(Quiet(Nt.Wd.num{x}), h)
    case Nt.Wd.slot{+x, +z}:
      K.ff(Quiet(Nt.Wd.slot{x, z}), h)
    case Nt.Wd.raw{+x}:
      K.ff(Quiet(Nt.Wd.raw{x}), h)
    case Nt.Wd.flat{+ws, +pg}:
      K.ff(Quiet(Nt.Wd.flat{ws, pg}), h)
    case Nt.Wd.arr{+ax, +sx, +kx, +uw1733}:
      ({==}, {==})

def plain.still(+lo: Nat, +hi: Nat, w: Nt.Wd, h: {Sp.Wd.is_plain(w) == True{} : Bool}) -> Plain(lo, hi, w):
  match w:
    case Nt.Wd.ctor{+x}:
      ({==}, Unit{})
    case Nt.Wd.odd{+x}:
      ({==}, Unit{})
    case Nt.Wd.lab{+x}:
      ({==}, Unit{})
    case Nt.Wd.rfl{}:
      ({==}, Unit{})
    case Nt.Wd.opq{}:
      ({==}, Unit{})
    case Nt.Wd.nil{}:
      ({==}, Unit{})
    case Nt.Wd.nat{+x}:
      ({==}, Unit{})
    case Nt.Wd.word{+x, +z}:
      ({==}, Unit{})
    case Nt.Wd.u32{+x}:
      ({==}, Unit{})
    case Nt.Wd.fun{+x}:
      ({==}, Unit{})
    case Nt.Wd.exp{+x}:
      ({==}, Unit{})
    case Nt.Wd.hdr{+x, +z}:
      ({==}, Unit{})
    case Nt.Wd.ptr{+x, +z, +u, +uw1734}:
      K.ff(Plain(lo, hi, Nt.Wd.ptr{x, z, u, uw1734}), h)
    case Nt.Wd.none{}:
      K.ff(Plain(lo, hi, Nt.Wd.none{}), h)
    case Nt.Wd.fwd{+x}:
      K.ff(Plain(lo, hi, Nt.Wd.fwd{x}), h)
    case Nt.Wd.adr{+x}:
      K.ff(Plain(lo, hi, Nt.Wd.adr{x}), h)
    case Nt.Wd.num{+x}:
      K.ff(Plain(lo, hi, Nt.Wd.num{x}), h)
    case Nt.Wd.slot{+x, +z}:
      K.ff(Plain(lo, hi, Nt.Wd.slot{x, z}), h)
    case Nt.Wd.raw{+x}:
      K.ff(Plain(lo, hi, Nt.Wd.raw{x}), h)
    case Nt.Wd.flat{+ws, +pg}:
      K.ff(Plain(lo, hi, Nt.Wd.flat{ws, pg}), h)
    case Nt.Wd.arr{+ax, +sx, +kx, +uw1735}:
      ({==}, Unit{})

def ptr.quiet(-t: Nt.Cell, -d: Bool, -w: Nt.Wd, h: Sigma<Nat, a => Sigma<Bool, o => {w == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}>>) -> Quiet(w):
  (a, (o, e)) = h
  %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : Quiet(_)
  ({==}, {==})

# a word that holds a tree is no mark
def held.quiet(x: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +w: Nt.Wd, h: Sp.Holds(x, m, new, old, w)) -> Quiet(w):
  match x:
    case Sp.Tree.leaf{+v}:
      plain.quiet(w, K.p2.snd({v == w : Nt.Wd}, {Sp.Wd.is_plain(w) == True{} : Bool}, h))
    case Sp.Tree.cell{+t, +d, +xs}:
      ptr.quiet(t, d, w, Hp.pointer(t, d, xs, m, new, old, w, h))
    case Sp.Tree.nil{}:
      match h:
    case Sp.Tree.con{_, _}:
      match h:

# nor is the first word of a list of trees
def first.quiet(xs: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +a: Nat, some: Sp.Le(1n, Sp.Tree.count(xs)), h: Sp.Holds.list(xs, m, new, old, a)) -> Quiet(Nt.Mem.get(m, a)):
  match xs h:
    case Sp.Tree.con{+x, _} Tuple{g, _}:
      held.quiet(x, m, new, old, Nt.Mem.get(m, a), g)
    case Sp.Tree.nil{} _:
      K.ff(Quiet(Nt.Mem.get(m, a)), some)
    case Sp.Tree.leaf{_} g:
      match g:
    case Sp.Tree.cell{_, _, _} g:
      match g:
