# The order of the sets in a tree does not matter
# ===============================================
#
# A tree with measures says only which entries were set, not when.

import Base
import ../../../../Shared/bittree.bend as Bt
import ../../../../Shared/proofs/kit.bend as K

def Put(~M: Data, ~V: Data, ~z: M, ~of_leaf: V -> M, ~op: M -> M -> M, d: Nat, w: Word(d), x: V, t: Bt.MonTree<M, V>) -> Bt.MonTree<M, V>:
  Bt.MonTree.set(~M, ~V, ~z, ~of_leaf, ~op, d, w, x, t)

def twice(~M: Data, ~V: Data, ~z: M, ~of_leaf: V -> M, ~op: M -> M -> M, d: Nat, w: Word(d), +x: V, +y: V, t: Bt.MonTree<M, V>) ->
  {Put(~M, ~V, ~z, ~of_leaf, ~op, d, w, x, Put(~M, ~V, ~z, ~of_leaf, ~op, d, w, y, t)) == Put(~M, ~V, ~z, ~of_leaf, ~op, d, w, x, t) : Bt.MonTree<M, V>}:
  match d w t:
    case 0n WNil{} _:
      {==}
    case 1n++p WCon{False{}, +r} Bt.MonTree.none{}:
      Equal.cong(Bt.MonTree<M, V>, Bt.MonTree<M, V>, s => Bt.MonTree.join(~M, ~V, ~z, ~of_leaf, ~op, s, Bt.MonTree.none{}), Put(~M, ~V, ~z, ~of_leaf, ~op, p, r, x, Put(~M, ~V, ~z, ~of_leaf, ~op, p, r, y, Bt.MonTree.none{})), Put(~M, ~V, ~z, ~of_leaf, ~op, p, r, x, Bt.MonTree.none{}), twice(~M, ~V, ~z, ~of_leaf, ~op, p, r, x, y, Bt.MonTree.none{}))
    case 1n++p WCon{False{}, +r} Bt.MonTree.leaf{_}:
      Equal.cong(Bt.MonTree<M, V>, Bt.MonTree<M, V>, s => Bt.MonTree.join(~M, ~V, ~z, ~of_leaf, ~op, s, Bt.MonTree.none{}), Put(~M, ~V, ~z, ~of_leaf, ~op, p, r, x, Put(~M, ~V, ~z, ~of_leaf, ~op, p, r, y, Bt.MonTree.none{})), Put(~M, ~V, ~z, ~of_leaf, ~op, p, r, x, Bt.MonTree.none{}), twice(~M, ~V, ~z, ~of_leaf, ~op, p, r, x, y, Bt.MonTree.none{}))
    case 1n++p WCon{False{}, +r} Bt.MonTree.node{_, +lo, +hi}:
      Equal.cong(Bt.MonTree<M, V>, Bt.MonTree<M, V>, s => Bt.MonTree.join(~M, ~V, ~z, ~of_leaf, ~op, s, hi), Put(~M, ~V, ~z, ~of_leaf, ~op, p, r, x, Put(~M, ~V, ~z, ~of_leaf, ~op, p, r, y, lo)), Put(~M, ~V, ~z, ~of_leaf, ~op, p, r, x, lo), twice(~M, ~V, ~z, ~of_leaf, ~op, p, r, x, y, lo))
    case 1n++p WCon{True{}, +r} Bt.MonTree.none{}:
      Equal.cong(Bt.MonTree<M, V>, Bt.MonTree<M, V>, s => Bt.MonTree.join(~M, ~V, ~z, ~of_leaf, ~op, Bt.MonTree.none{}, s), Put(~M, ~V, ~z, ~of_leaf, ~op, p, r, x, Put(~M, ~V, ~z, ~of_leaf, ~op, p, r, y, Bt.MonTree.none{})), Put(~M, ~V, ~z, ~of_leaf, ~op, p, r, x, Bt.MonTree.none{}), twice(~M, ~V, ~z, ~of_leaf, ~op, p, r, x, y, Bt.MonTree.none{}))
    case 1n++p WCon{True{}, +r} Bt.MonTree.leaf{_}:
      Equal.cong(Bt.MonTree<M, V>, Bt.MonTree<M, V>, s => Bt.MonTree.join(~M, ~V, ~z, ~of_leaf, ~op, Bt.MonTree.none{}, s), Put(~M, ~V, ~z, ~of_leaf, ~op, p, r, x, Put(~M, ~V, ~z, ~of_leaf, ~op, p, r, y, Bt.MonTree.none{})), Put(~M, ~V, ~z, ~of_leaf, ~op, p, r, x, Bt.MonTree.none{}), twice(~M, ~V, ~z, ~of_leaf, ~op, p, r, x, y, Bt.MonTree.none{}))
    case 1n++p WCon{True{}, +r} Bt.MonTree.node{_, +lo, +hi}:
      Equal.cong(Bt.MonTree<M, V>, Bt.MonTree<M, V>, s => Bt.MonTree.join(~M, ~V, ~z, ~of_leaf, ~op, lo, s), Put(~M, ~V, ~z, ~of_leaf, ~op, p, r, x, Put(~M, ~V, ~z, ~of_leaf, ~op, p, r, y, hi)), Put(~M, ~V, ~z, ~of_leaf, ~op, p, r, x, hi), twice(~M, ~V, ~z, ~of_leaf, ~op, p, r, x, y, hi))

def swap.bit(c: Cmp, b: Bool, h: {Cmp.is_eq(Word.cmp.fin(b, b, c)) == False{} : Bool}) -> {Cmp.is_eq(c) == False{} : Bool}:
  match c b:
    case LT{} _:
      {==}
    case GT{} _:
      {==}
    case EQ{} False{}:
      h
    case EQ{} True{}:
      h

def swap(~M: Data, ~V: Data, ~z: M, ~of_leaf: V -> M, ~op: M -> M -> M, d: Nat, a: Word(d), b: Word(d), +x: V, +y: V, t: Bt.MonTree<M, V>, ne: {Cmp.is_eq(Word.cmp(d, a, b)) == False{} : Bool}) ->
  {Put(~M, ~V, ~z, ~of_leaf, ~op, d, a, x, Put(~M, ~V, ~z, ~of_leaf, ~op, d, b, y, t)) == Put(~M, ~V, ~z, ~of_leaf, ~op, d, b, y, Put(~M, ~V, ~z, ~of_leaf, ~op, d, a, x, t)) : Bt.MonTree<M, V>}:
  match d a b t:
    case 0n WNil{} WNil{} _:
      K.ft({Bt.MonTree.leaf{x} == Bt.MonTree.leaf{y} : Bt.MonTree<M, V>}, ne)
    case 1n++p WCon{False{}, +r} WCon{False{}, +q} Bt.MonTree.none{}:
      Equal.cong(Bt.MonTree<M, V>, Bt.MonTree<M, V>, s => Bt.MonTree.join(~M, ~V, ~z, ~of_leaf, ~op, s, Bt.MonTree.none{}), Put(~M, ~V, ~z, ~of_leaf, ~op, p, r, x, Put(~M, ~V, ~z, ~of_leaf, ~op, p, q, y, Bt.MonTree.none{})), Put(~M, ~V, ~z, ~of_leaf, ~op, p, q, y, Put(~M, ~V, ~z, ~of_leaf, ~op, p, r, x, Bt.MonTree.none{})), swap(~M, ~V, ~z, ~of_leaf, ~op, p, r, q, x, y, Bt.MonTree.none{}, swap.bit(Word.cmp(p, r, q), False{}, ne)))
    case 1n++p WCon{False{}, +r} WCon{False{}, +q} Bt.MonTree.leaf{_}:
      Equal.cong(Bt.MonTree<M, V>, Bt.MonTree<M, V>, s => Bt.MonTree.join(~M, ~V, ~z, ~of_leaf, ~op, s, Bt.MonTree.none{}), Put(~M, ~V, ~z, ~of_leaf, ~op, p, r, x, Put(~M, ~V, ~z, ~of_leaf, ~op, p, q, y, Bt.MonTree.none{})), Put(~M, ~V, ~z, ~of_leaf, ~op, p, q, y, Put(~M, ~V, ~z, ~of_leaf, ~op, p, r, x, Bt.MonTree.none{})), swap(~M, ~V, ~z, ~of_leaf, ~op, p, r, q, x, y, Bt.MonTree.none{}, swap.bit(Word.cmp(p, r, q), False{}, ne)))
    case 1n++p WCon{False{}, +r} WCon{False{}, +q} Bt.MonTree.node{_, +lo, +hi}:
      Equal.cong(Bt.MonTree<M, V>, Bt.MonTree<M, V>, s => Bt.MonTree.join(~M, ~V, ~z, ~of_leaf, ~op, s, hi), Put(~M, ~V, ~z, ~of_leaf, ~op, p, r, x, Put(~M, ~V, ~z, ~of_leaf, ~op, p, q, y, lo)), Put(~M, ~V, ~z, ~of_leaf, ~op, p, q, y, Put(~M, ~V, ~z, ~of_leaf, ~op, p, r, x, lo)), swap(~M, ~V, ~z, ~of_leaf, ~op, p, r, q, x, y, lo, swap.bit(Word.cmp(p, r, q), False{}, ne)))
    case 1n++p WCon{False{}, +r} WCon{True{}, +q} Bt.MonTree.none{}:
      {==}
    case 1n++p WCon{False{}, +r} WCon{True{}, +q} Bt.MonTree.leaf{_}:
      {==}
    case 1n++p WCon{False{}, +r} WCon{True{}, +q} Bt.MonTree.node{_, +lo, +hi}:
      {==}
    case 1n++p WCon{True{}, +r} WCon{False{}, +q} Bt.MonTree.none{}:
      {==}
    case 1n++p WCon{True{}, +r} WCon{False{}, +q} Bt.MonTree.leaf{_}:
      {==}
    case 1n++p WCon{True{}, +r} WCon{False{}, +q} Bt.MonTree.node{_, +lo, +hi}:
      {==}
    case 1n++p WCon{True{}, +r} WCon{True{}, +q} Bt.MonTree.none{}:
      Equal.cong(Bt.MonTree<M, V>, Bt.MonTree<M, V>, s => Bt.MonTree.join(~M, ~V, ~z, ~of_leaf, ~op, Bt.MonTree.none{}, s), Put(~M, ~V, ~z, ~of_leaf, ~op, p, r, x, Put(~M, ~V, ~z, ~of_leaf, ~op, p, q, y, Bt.MonTree.none{})), Put(~M, ~V, ~z, ~of_leaf, ~op, p, q, y, Put(~M, ~V, ~z, ~of_leaf, ~op, p, r, x, Bt.MonTree.none{})), swap(~M, ~V, ~z, ~of_leaf, ~op, p, r, q, x, y, Bt.MonTree.none{}, swap.bit(Word.cmp(p, r, q), True{}, ne)))
    case 1n++p WCon{True{}, +r} WCon{True{}, +q} Bt.MonTree.leaf{_}:
      Equal.cong(Bt.MonTree<M, V>, Bt.MonTree<M, V>, s => Bt.MonTree.join(~M, ~V, ~z, ~of_leaf, ~op, Bt.MonTree.none{}, s), Put(~M, ~V, ~z, ~of_leaf, ~op, p, r, x, Put(~M, ~V, ~z, ~of_leaf, ~op, p, q, y, Bt.MonTree.none{})), Put(~M, ~V, ~z, ~of_leaf, ~op, p, q, y, Put(~M, ~V, ~z, ~of_leaf, ~op, p, r, x, Bt.MonTree.none{})), swap(~M, ~V, ~z, ~of_leaf, ~op, p, r, q, x, y, Bt.MonTree.none{}, swap.bit(Word.cmp(p, r, q), True{}, ne)))
    case 1n++p WCon{True{}, +r} WCon{True{}, +q} Bt.MonTree.node{_, +lo, +hi}:
      Equal.cong(Bt.MonTree<M, V>, Bt.MonTree<M, V>, s => Bt.MonTree.join(~M, ~V, ~z, ~of_leaf, ~op, lo, s), Put(~M, ~V, ~z, ~of_leaf, ~op, p, r, x, Put(~M, ~V, ~z, ~of_leaf, ~op, p, q, y, hi)), Put(~M, ~V, ~z, ~of_leaf, ~op, p, q, y, Put(~M, ~V, ~z, ~of_leaf, ~op, p, r, x, hi)), swap(~M, ~V, ~z, ~of_leaf, ~op, p, r, q, x, y, hi, swap.bit(Word.cmp(p, r, q), True{}, ne)))
