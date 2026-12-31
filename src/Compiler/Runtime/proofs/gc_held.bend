# collector: words that hold trees
# ================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Native/proofs/view.bend as Nv
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_keep.bend as Kp
import ../../../Shared/proofs/nums.bend as Nu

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
  Nv.wd.at.f(Nu.n17(), K.P2(Bool, Maybe<&2, Bool>), w,
    u => Bool.pick(K.P2(Bool, Maybe<&2, Bool>), Sp.Wd.is_plain(u), (Wd.is_fwd(u), Nt.Test.run(Nt.Test.fwd{}, u, any())), (False{}, Some{False{}})),
    _ => (False{}, Some{False{}}),
    u => r => {Sp.Wd.is_plain(u) == True{} : Bool} -> {Bool.pick(K.P2(Bool, Maybe<&2, Bool>), Sp.Wd.is_plain(u), (Wd.is_fwd(u), Nt.Test.run(Nt.Test.fwd{}, u, any())), (False{}, Some{False{}})) == r : K.P2(Bool, Maybe<&2, Bool>)} -> Quiet(u),
    +u => hp => eq =>
      +e = {(%hp : {Bool.pick(K.P2(Bool, Maybe<&2, Bool>), _, (Wd.is_fwd(u), Nt.Test.run(Nt.Test.fwd{}, u, any())), (False{}, Some{False{}})) == (False{}, Some{False{}}) : K.P2(Bool, Maybe<&2, Bool>)}; eq) : {(Wd.is_fwd(u), Nt.Test.run(Nt.Test.fwd{}, u, any())) == (False{}, Some{False{}}) : K.P2(Bool, Maybe<&2, Bool>)}}
      (Equal.cong(K.P2(Bool, Maybe<&2, Bool>), Bool, p => K.p2.fst(Bool, Maybe<&2, Bool>, p), (Wd.is_fwd(u), Nt.Test.run(Nt.Test.fwd{}, u, any())), (False{}, Some{False{}}), e),
       Equal.cong(K.P2(Bool, Maybe<&2, Bool>), Maybe<&2, Bool>, p => K.p2.snd(Bool, Maybe<&2, Bool>, p), (Wd.is_fwd(u), Nt.Test.run(Nt.Test.fwd{}, u, any())), (False{}, Some{False{}}), e)),
    {==}, _ => _ => _ => _ => _ => _ => ({==}, {==}))(h, {==})

def plain.still(+lo: Nat, +hi: Nat, +w: Nt.Wd, +h: {Sp.Wd.is_plain(w) == True{} : Bool}) -> Plain(lo, hi, w):
  (Nv.wd.at.f(Nu.n17(), Maybe<&2, Bool>, w,
    u => Bool.pick(Maybe<&2, Bool>, Sp.Wd.is_plain(u), Nt.Test.run(Nt.Test.ptr{}, u, any()), Some{False{}}),
    _ => Some{False{}},
    u => r => {Sp.Wd.is_plain(u) == True{} : Bool} -> {Bool.pick(Maybe<&2, Bool>, Sp.Wd.is_plain(u), Nt.Test.run(Nt.Test.ptr{}, u, any()), Some{False{}}) == r : Maybe<&2, Bool>} -> {Nt.Test.run(Nt.Test.ptr{}, u, any()) == Some{False{}} : Maybe<&2, Bool>},
    +u => hp => eq => (%hp : {Bool.pick(Maybe<&2, Bool>, _, Nt.Test.run(Nt.Test.ptr{}, u, any()), Some{False{}}) == Some{False{}} : Maybe<&2, Bool>}; eq),
    {==}, _ => _ => _ => _ => _ => _ => {==})(h, {==}),
   Nv.wd.at.f(0n, Data, w, u => Still(lo, hi, u), _ => Unit,
    u => R => {Sp.Wd.is_plain(u) == True{} : Bool} -> R,
    +_ => _ => Unit{}, {==},
    +x => +z => +u => +uw => hp => K.ff(Still(lo, hi, Nt.Wd.ptr{x, z, u, uw}), hp))(h))

def ptr.quiet(-t: Nt.Cell, -d: Bool, -w: Nt.Wd, h: Sigma<Nat, a => Sigma<Bool, o => {w == Nt.Wd.ptr{t, d, a, o} : Nt.Wd}>>) -> Quiet(w):
  (a, (o, e)) = h
  %Equal.sym(Nt.Wd, w, Nt.Wd.ptr{t, d, a, o}, e) : Quiet(_)
  ({==}, {==})

# a word that holds a tree is no mark
def held.quiet(x: Sp.Tree, +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +w: Nt.Wd, h: Sp.Holds(x, m, new, old, w)) -> Quiet(w):
  match x:
    case Sp.Tree.leaf{+v}:
      plain.quiet(w, L.snd({v == w : Nt.Wd}, {Sp.Wd.is_plain(w) == True{} : Bool}, h))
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
