# The value that a block has, and those that its word stands for
# ==============================================================
#
# The writer of a block refuses functions and thunks (../block.bend). Without them only the list of a value has the tree of another
# value, as Level.is_like of ../../../Pair/role.bend says it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../names.bend as Nm
import ./block_spec.bend as S
import ./state.bend as St
import ./tree_one.bend as O
import ./word_one.bend as W

# the tree z is that of a term
def Tree.is_term(z: Gc.Tree) -> Bool:
  match z:
    case Gc.Tree.cell{Nt.Cell.con{}, _, _}:
      False{}
    case Gc.Tree.leaf{Nt.Wd.nil{}}:
      False{}
    case Gc.Tree.leaf{Nt.Wd.odd{_}}:
      False{}
    case _:
      True{}

def ctor.term(n: Nat, +k: List<&2, Word(8n)>, +d: Bool, +xs: Gc.Tree) -> O.T(Tree.is_term(Re.Ctor.tree(n, k, d, xs))):
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def fun.term(n: Nat, +f: Nt.Fn, +xs: Gc.Tree) -> O.T(Tree.is_term(Re.Held.tree(n, Nt.Wd.fun{f}, Nt.Cell.fun{}, f, xs))):
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def exp.term(n: Nat, +f: Nt.Fn, +xs: Gc.Tree) -> O.T(Tree.is_term(Re.Held.tree(n, Nt.Wd.exp{f}, Nt.Cell.exp{}, f, xs))):
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def tree.term(v: Fl.Val, t: O.T(Fl.Val.is_term(v))) -> O.T(Tree.is_term(Re.Tree.of(v))):
  match v t:
    case Fl.Val.ctor{+k, +vs} _:
      ctor.term(Fl.Val.length(vs), k, Fl.Val.is_data(Fl.Val.ctor{k, vs}), Re.Val.tree(vs, True{}))
    case Fl.Val.fun{+f, +vs} _:
      fun.term(Fl.Val.length(vs), f, Re.Val.tree(vs, True{}))
    case Fl.Val.exp{+f, +vs} _:
      exp.term(Fl.Val.length(vs), f, Re.Val.tree(vs, True{}))
    case Fl.Val.tup{_, _, _} _:
      {==}
    case Fl.Val.lab{+k} _:
      {==}
    case Fl.Val.rfl{} _:
      {==}
    case Fl.Val.opq{} _:
      {==}
    case Fl.Val.nat{+n} _:
      {==}
    case Fl.Val.u32{U32{+w1}} _:
      {==}
    case Fl.Val.word{+n, +w1} _:
      {==}
    case Fl.Val.odd{+k} e:
      K.ff(O.T(Tree.is_term(Re.Tree.of(Fl.Val.odd{k}))), e)
    case Fl.Val.nil{} e:
      K.ff(O.T(Tree.is_term(Re.Tree.of(Fl.Val.nil{}))), e)
    case Fl.Val.con{+c, +d} e:
      K.ff(O.T(Tree.is_term(Re.Tree.of(Fl.Val.con{c, d}))), e)

def not.term(-G: Data, +v: Fl.Val, +z: Gc.Tree, t: O.T(Fl.Val.is_term(v)), e: {Re.Tree.of(v) == z : Gc.Tree}, no: {Tree.is_term(z) == False{} : Bool}) -> G:
  K.ff(G, Equal.trans(Bool, False{}, Tree.is_term(z), True{}, Equal.sym(Bool, Tree.is_term(z), False{}, no), (%e : O.T(Tree.is_term(_)); tree.term(v, t))))

# what is known of the value v of a row
def Sent(+v: Fl.Val, +ks: List<&2, Nm.Name()>) -> Data:
  Gc.And(O.T(Fl.Val.is_term(v)), Gc.And(O.T(Re.Val.is_good(v, Re.Place.value{})), O.T(S.Val.goes(v, ks))))

def like.term(+v: Fl.Val, +u: Fl.Val, +ks: List<&2, Nm.Name()>, s: Sent(v, ks), +t: O.T(Fl.Val.is_term(u)), +g: O.T(Re.Val.is_good(u, Re.Place.value{})), +e: {Re.Tree.of(v) == Re.Tree.of(u) : Gc.Tree}) -> {v == u : Fl.Val}:
  (+a, (+b, +c)) = s
  O.term(v, u, ks, a, b, c, t, g, e)

def like.con(+v: Fl.Val, +a: Fl.Val, b: Fl.Val, +ks: List<&2, Nm.Name()>, +s: Sent(v, ks), +g: O.T(Re.Val.is_good(Fl.Val.con{a, b}, Re.Place.value{})), +e: {Re.Tree.of(v) == Re.Tree.of(Fl.Val.con{a, b}) : Gc.Tree}) -> St.Level.same(v, Fl.Val.con{a, b}):
  match b g e:
    case Fl.Val.nil{} +g0 +e0:
      +ta = {Fl.Val.is_term(a) : Bool}
      +ga = {Re.Val.is_good(a, Re.Place.value{}) : Bool}
      +h = {K.and.l(ta && ga, True{}, g0) : O.T(ta && ga)}
      Inr{Equal.cong(Fl.Val, Fl.Val, x => Fl.Val.con{x, Fl.Val.nil{}}, v, a, like.term(v, a, ks, s, K.and.l(ta, ga, h), K.and.r(ta, ga, h), e0))}
    case Fl.Val.lab{+k} _ e0:
      not.term(St.Level.same(v, Fl.Val.con{a, Fl.Val.lab{k}}), v, Re.Tree.of(Fl.Val.con{a, Fl.Val.lab{k}}), K.p2.fst(O.T(Fl.Val.is_term(v)), Gc.And(O.T(Re.Val.is_good(v, Re.Place.value{})), O.T(S.Val.goes(v, ks))), s), e0, {==})
    case Fl.Val.rfl{} _ e0:
      not.term(St.Level.same(v, Fl.Val.con{a, Fl.Val.rfl{}}), v, Re.Tree.of(Fl.Val.con{a, Fl.Val.rfl{}}), K.p2.fst(O.T(Fl.Val.is_term(v)), Gc.And(O.T(Re.Val.is_good(v, Re.Place.value{})), O.T(S.Val.goes(v, ks))), s), e0, {==})
    case Fl.Val.opq{} _ e0:
      not.term(St.Level.same(v, Fl.Val.con{a, Fl.Val.opq{}}), v, Re.Tree.of(Fl.Val.con{a, Fl.Val.opq{}}), K.p2.fst(O.T(Fl.Val.is_term(v)), Gc.And(O.T(Re.Val.is_good(v, Re.Place.value{})), O.T(S.Val.goes(v, ks))), s), e0, {==})
    case Fl.Val.nat{+n} _ e0:
      not.term(St.Level.same(v, Fl.Val.con{a, Fl.Val.nat{n}}), v, Re.Tree.of(Fl.Val.con{a, Fl.Val.nat{n}}), K.p2.fst(O.T(Fl.Val.is_term(v)), Gc.And(O.T(Re.Val.is_good(v, Re.Place.value{})), O.T(S.Val.goes(v, ks))), s), e0, {==})
    case Fl.Val.u32{U32{+w1}} _ e0:
      not.term(St.Level.same(v, Fl.Val.con{a, Fl.Val.u32{U32{w1}}}), v, Re.Tree.of(Fl.Val.con{a, Fl.Val.u32{U32{w1}}}), K.p2.fst(O.T(Fl.Val.is_term(v)), Gc.And(O.T(Re.Val.is_good(v, Re.Place.value{})), O.T(S.Val.goes(v, ks))), s), e0, {==})
    case Fl.Val.word{+n, +w1} _ e0:
      not.term(St.Level.same(v, Fl.Val.con{a, Fl.Val.word{n, w1}}), v, Re.Tree.of(Fl.Val.con{a, Fl.Val.word{n, w1}}), K.p2.fst(O.T(Fl.Val.is_term(v)), Gc.And(O.T(Re.Val.is_good(v, Re.Place.value{})), O.T(S.Val.goes(v, ks))), s), e0, {==})
    case Fl.Val.odd{+k} _ e0:
      not.term(St.Level.same(v, Fl.Val.con{a, Fl.Val.odd{k}}), v, Re.Tree.of(Fl.Val.con{a, Fl.Val.odd{k}}), K.p2.fst(O.T(Fl.Val.is_term(v)), Gc.And(O.T(Re.Val.is_good(v, Re.Place.value{})), O.T(S.Val.goes(v, ks))), s), e0, {==})
    case Fl.Val.tup{+q, +c, +d} _ e0:
      not.term(St.Level.same(v, Fl.Val.con{a, Fl.Val.tup{q, c, d}}), v, Re.Tree.of(Fl.Val.con{a, Fl.Val.tup{q, c, d}}), K.p2.fst(O.T(Fl.Val.is_term(v)), Gc.And(O.T(Re.Val.is_good(v, Re.Place.value{})), O.T(S.Val.goes(v, ks))), s), e0, {==})
    case Fl.Val.ctor{+l, +c} _ e0:
      not.term(St.Level.same(v, Fl.Val.con{a, Fl.Val.ctor{l, c}}), v, Re.Tree.of(Fl.Val.con{a, Fl.Val.ctor{l, c}}), K.p2.fst(O.T(Fl.Val.is_term(v)), Gc.And(O.T(Re.Val.is_good(v, Re.Place.value{})), O.T(S.Val.goes(v, ks))), s), e0, {==})
    case Fl.Val.fun{+f, +c} _ e0:
      not.term(St.Level.same(v, Fl.Val.con{a, Fl.Val.fun{f, c}}), v, Re.Tree.of(Fl.Val.con{a, Fl.Val.fun{f, c}}), K.p2.fst(O.T(Fl.Val.is_term(v)), Gc.And(O.T(Re.Val.is_good(v, Re.Place.value{})), O.T(S.Val.goes(v, ks))), s), e0, {==})
    case Fl.Val.exp{+f, +c} _ e0:
      not.term(St.Level.same(v, Fl.Val.con{a, Fl.Val.exp{f, c}}), v, Re.Tree.of(Fl.Val.con{a, Fl.Val.exp{f, c}}), K.p2.fst(O.T(Fl.Val.is_term(v)), Gc.And(O.T(Re.Val.is_good(v, Re.Place.value{})), O.T(S.Val.goes(v, ks))), s), e0, {==})
    case Fl.Val.con{+c, +d} _ e0:
      not.term(St.Level.same(v, Fl.Val.con{a, Fl.Val.con{c, d}}), v, Re.Tree.of(Fl.Val.con{a, Fl.Val.con{c, d}}), K.p2.fst(O.T(Fl.Val.is_term(v)), Gc.And(O.T(Re.Val.is_good(v, Re.Place.value{})), O.T(S.Val.goes(v, ks))), s), e0, {==})

# LAW: v is a term that goes over. Then a good value with its tree is v or the list of v
def tree.like(+v: Fl.Val, u: Fl.Val, +ks: List<&2, Nm.Name()>, +s: Sent(v, ks), g: O.T(Re.Val.is_good(u, Re.Place.value{})), e: {Re.Tree.of(v) == Re.Tree.of(u) : Gc.Tree}) -> St.Level.same(v, u):
  match u g e:
    case Fl.Val.con{+a, +b} +g0 +e0:
      like.con(v, a, b, ks, s, g0, e0)
    case Fl.Val.odd{+k} _ e0:
      not.term(St.Level.same(v, Fl.Val.odd{k}), v, Re.Tree.of(Fl.Val.odd{k}), K.p2.fst(O.T(Fl.Val.is_term(v)), Gc.And(O.T(Re.Val.is_good(v, Re.Place.value{})), O.T(S.Val.goes(v, ks))), s), e0, {==})
    case Fl.Val.nil{} _ e0:
      not.term(St.Level.same(v, Fl.Val.nil{}), v, Re.Tree.of(Fl.Val.nil{}), K.p2.fst(O.T(Fl.Val.is_term(v)), Gc.And(O.T(Re.Val.is_good(v, Re.Place.value{})), O.T(S.Val.goes(v, ks))), s), e0, {==})
    case Fl.Val.lab{+k} +g0 +e0:
      Inl{like.term(v, Fl.Val.lab{k}, ks, s, {==}, g0, e0)}
    case Fl.Val.rfl{} +g0 +e0:
      Inl{like.term(v, Fl.Val.rfl{}, ks, s, {==}, g0, e0)}
    case Fl.Val.opq{} +g0 +e0:
      Inl{like.term(v, Fl.Val.opq{}, ks, s, {==}, g0, e0)}
    case Fl.Val.nat{+n} +g0 +e0:
      Inl{like.term(v, Fl.Val.nat{n}, ks, s, {==}, g0, e0)}
    case Fl.Val.u32{U32{+w1}} +g0 +e0:
      Inl{like.term(v, Fl.Val.u32{U32{w1}}, ks, s, {==}, g0, e0)}
    case Fl.Val.word{+n, +w1} +g0 +e0:
      Inl{like.term(v, Fl.Val.word{n, w1}, ks, s, {==}, g0, e0)}
    case Fl.Val.tup{+q, +c, +d} +g0 +e0:
      Inl{like.term(v, Fl.Val.tup{q, c, d}, ks, s, {==}, g0, e0)}
    case Fl.Val.ctor{+l, +c} +g0 +e0:
      Inl{like.term(v, Fl.Val.ctor{l, c}, ks, s, {==}, g0, e0)}
    case Fl.Val.fun{+f, +c} +g0 +e0:
      Inl{like.term(v, Fl.Val.fun{f, c}, ks, s, {==}, g0, e0)}
    case Fl.Val.exp{+f, +c} +g0 +e0:
      Inl{like.term(v, Fl.Val.exp{f, c}, ks, s, {==}, g0, e0)}

# LAW: so a word that holds such a v stands for each good value u that it holds, as the law of a pair allows
def word.like(+v: Fl.Val, +u: Fl.Val, +ks: List<&2, Nm.Name()>, +m: W.Mem(), +new: W.Spots(), +old: W.Spots(), +w: Nt.Wd, +s: Sent(v, ks), +g: O.T(Re.Val.is_good(u, Re.Place.value{})),
  a: Ah.Holds(Re.Tree.of(v), m, new, old, w), b: Ah.Holds(Re.Tree.of(u), m, new, old, w)) -> St.Level.same(v, u):
  tree.like(v, u, ks, s, g, W.word(v, u, m, new, old, w, a, b))
