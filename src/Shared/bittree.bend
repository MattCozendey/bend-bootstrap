import Base
import ./path.bend as Pa

# Sparse binary bit-trees and monoid-annotated trees
# ==================================================
#
# BitTree<V>: fixed-depth sparse binary tree over key bits (lowest bit first),
# or variable-depth prefix tree over Path. None stands for an empty subtree,
# so independent subtrees build and merge in parallel with zero extra fields.
#
# MonTree<M, V>: the same sparse binary tree where each internal node caches
# a monoid summary M of its subtree, supporting O(1) subtree queries, O(depth)
# updates, and parallel merges.

# BitTree
# -------

type BitTree<-V: Data> is Data:
  BitTree.none{}
  BitTree.leaf{v: V}
  BitTree.node{lo: BitTree<V>, hi: BitTree<V>}

def BitTree.lo(-V: Data, t: BitTree<V>) -> BitTree<V>:
  match t:
    case BitTree.node{lo, _}:
      lo
    case _:
      BitTree.none{}

def BitTree.hi(-V: Data, t: BitTree<V>) -> BitTree<V>:
  match t:
    case BitTree.node{_, hi}:
      hi
    case _:
      BitTree.none{}

def BitTree.is_none(-V: Data, t: BitTree<V>) -> Bool:
  match t:
    case BitTree.none{}:
      True{}
    case _:
      False{}

# sparse constructor collapsing two empty subtrees
def BitTree.pair(-V: Data, lo: BitTree<V>, hi: BitTree<V>) -> BitTree<V>:
  match lo hi:
    case BitTree.none{} BitTree.none{}:
      BitTree.none{}
    case l h:
      BitTree.node{l, h}

# lookup by d-bit key, lowest bit first
def BitTree.get(-V: Data, d: Nat, k: Word(d), t: BitTree<V>) -> Maybe<&2, V>:
  match d:
    case 0n:
      match t:
        case BitTree.leaf{v}:
          Some{v}
        case _:
          None{}
    case 1n+p:
      match k:
        case WCon{bit, r}:
          match bit t:
            case False{} BitTree.node{lo, _}:
              BitTree.get(V, p, r, lo)
            case True{} BitTree.node{_, hi}:
              BitTree.get(V, p, r, hi)
            case _ _:
              None{}

# update by d-bit key, lowest bit first
def BitTree.set(-V: Data, d: Nat, k: Word(d), x: V, t: BitTree<V>) -> BitTree<V>:
  match d:
    case 0n:
      BitTree.leaf{x}
    case 1n+p:
      match k:
        case WCon{bit, r}:
          match bit t:
            case False{} BitTree.node{lo, hi}:
              BitTree.node{BitTree.set(V, p, r, x, lo), hi}
            case True{} BitTree.node{lo, hi}:
              BitTree.node{lo, BitTree.set(V, p, r, x, hi)}
            case False{} _:
              BitTree.node{BitTree.set(V, p, r, x, BitTree.none{}), BitTree.none{}}
            case True{} _:
              BitTree.node{BitTree.none{}, BitTree.set(V, p, r, x, BitTree.none{})}

# delete by d-bit key, pruning empty branches so canonical shape is kept
def BitTree.del(-V: Data, d: Nat, k: Word(d), t: BitTree<V>) -> BitTree<V>:
  match d:
    case 0n:
      BitTree.none{}
    case 1n+p:
      match k:
        case WCon{bit, r}:
          match bit t:
            case False{} BitTree.node{lo, hi}:
              BitTree.pair(V, BitTree.del(V, p, r, lo), hi)
            case True{} BitTree.node{lo, hi}:
              BitTree.pair(V, lo, BitTree.del(V, p, r, hi))
            case _ _:
              BitTree.none{}

# zero-default lookup by d-bit key (compile-time default z)
def BitTree.get_or(~V: Data, ~z: V, d: Nat, k: Word(d), t: BitTree<V>) -> V:
  match d:
    case 0n:
      match t:
        case BitTree.leaf{v}:
          v
        case _:
          z
    case 1n+p:
      match k:
        case WCon{bit, r}:
          match bit t:
            case False{} BitTree.node{lo, _}:
              BitTree.get_or(~V, ~z, p, r, lo)
            case True{} BitTree.node{_, hi}:
              BitTree.get_or(~V, ~z, p, r, hi)
            case _ _:
              z

# zero-default lookup by the low d bits of a (d + k)-bit word without slicing
def BitTree.get_low_or(~V: Data, ~z: V, d: Nat, k: Nat, w: Word(Nat.add(d, k)), t: BitTree<V>) -> V:
  match d:
    case 0n:
      match t:
        case BitTree.leaf{v}:
          v
        case _:
          z
    case 1n+p:
      match w:
        case WCon{bit, r}:
          match bit t:
            case False{} BitTree.node{lo, _}:
              BitTree.get_low_or(~V, ~z, p, k, r, lo)
            case True{} BitTree.node{_, hi}:
              BitTree.get_low_or(~V, ~z, p, k, r, hi)
            case _ _:
              z

# update by the low d bits of a (d + k)-bit word without slicing
def BitTree.set_low(-V: Data, d: Nat, k: Nat, w: Word(Nat.add(d, k)), x: V, t: BitTree<V>) -> BitTree<V>:
  match d:
    case 0n:
      BitTree.leaf{x}
    case 1n+p:
      match w:
        case WCon{bit, r}:
          match bit t:
            case False{} BitTree.node{lo, hi}:
              BitTree.node{BitTree.set_low(V, p, k, r, x, lo), hi}
            case True{} BitTree.node{lo, hi}:
              BitTree.node{lo, BitTree.set_low(V, p, k, r, x, hi)}
            case False{} _:
              BitTree.node{BitTree.set_low(V, p, k, r, x, BitTree.none{}), BitTree.none{}}
            case True{} _:
              BitTree.node{BitTree.none{}, BitTree.set_low(V, p, k, r, x, BitTree.none{})}

# U32 key wrappers (depth 32)
def BitTree.get32(-V: Data, t: BitTree<V>, k: U32) -> Maybe<&2, V>:
  match k:
    case U32{w}:
      BitTree.get(V, 32n, w, t)

def BitTree.set32(-V: Data, t: BitTree<V>, k: U32, x: V) -> BitTree<V>:
  match k:
    case U32{w}:
      BitTree.set(V, 32n, w, x, t)

def BitTree.has32(-V: Data, t: BitTree<V>, k: U32) -> Bool:
  Maybe.is_some(&2, V, BitTree.get32(V, t, k))

def BitTree.map_lo(-V: Data, m: Maybe<&2, BitTree<V>>, hi: BitTree<V>) -> Maybe<&2, BitTree<V>>:
  match m:
    case None{}:
      None{}
    case Some{lo}:
      Some{BitTree.node{lo, hi}}

def BitTree.map_hi(-V: Data, lo: BitTree<V>, m: Maybe<&2, BitTree<V>>) -> Maybe<&2, BitTree<V>>:
  match m:
    case None{}:
      None{}
    case Some{hi}:
      Some{BitTree.node{lo, hi}}

# single-pass insert-if-absent by d-bit key; None when k is already present
def BitTree.add(-V: Data, d: Nat, k: Word(d), x: V, t: BitTree<V>) -> Maybe<&2, BitTree<V>>:
  match d:
    case 0n:
      match t:
        case BitTree.leaf{_}:
          None{}
        case _:
          Some{BitTree.leaf{x}}
    case 1n+p:
      match k:
        case WCon{bit, r}:
          match bit t:
            case False{} BitTree.node{lo, hi}:
              BitTree.map_lo(V, BitTree.add(V, p, r, x, lo), hi)
            case True{} BitTree.node{lo, hi}:
              BitTree.map_hi(V, lo, BitTree.add(V, p, r, x, hi))
            case False{} _:
              Some{BitTree.node{BitTree.set(V, p, r, x, BitTree.none{}), BitTree.none{}}}
            case True{} _:
              Some{BitTree.node{BitTree.none{}, BitTree.set(V, p, r, x, BitTree.none{})}}

def BitTree.add32(-V: Data, t: BitTree<V>, k: U32, x: V) -> Maybe<&2, BitTree<V>>:
  match k:
    case U32{w}:
      BitTree.add(V, 32n, w, x, t)

# variable-depth prefix insertion over Path (leaf absorbs deeper paths)
def BitTree.put_path(-V: Data, p: Pa.Path, x: V, t: BitTree<V>) -> BitTree<V>:
  match p t:
    case Pa.Path.here{} _:
      BitTree.leaf{x}
    case Pa.Path.lo{_} BitTree.leaf{v}:
      BitTree.leaf{v}
    case Pa.Path.hi{_} BitTree.leaf{v}:
      BitTree.leaf{v}
    case Pa.Path.lo{r} BitTree.none{}:
      BitTree.node{BitTree.put_path(V, r, x, BitTree.none{}), BitTree.none{}}
    case Pa.Path.hi{r} BitTree.none{}:
      BitTree.node{BitTree.none{}, BitTree.put_path(V, r, x, BitTree.none{})}
    case Pa.Path.lo{r} BitTree.node{lo, hi}:
      BitTree.node{BitTree.put_path(V, r, x, lo), hi}
    case Pa.Path.hi{r} BitTree.node{lo, hi}:
      BitTree.node{lo, BitTree.put_path(V, r, x, hi)}

def BitTree.map(~A: Data, ~B: Data, ~f: A -> B, t: BitTree<A>) -> BitTree<B>:
  match t:
    case BitTree.none{}:
      BitTree.none{}
    case BitTree.leaf{v}:
      BitTree.leaf{f(v)}
    case BitTree.node{lo, hi}:
      BitTree.node{BitTree.map(~A, ~B, ~f, lo), BitTree.map(~A, ~B, ~f, hi)}

# parallel pointwise merge; BitTree.none is the identity on both sides
def BitTree.merge(~V: Data, ~f: V -> V -> V, a: BitTree<V>, b: BitTree<V>) -> BitTree<V>:
  match a:
    case BitTree.none{}:
      b
    case BitTree.leaf{x}:
      match b:
        case BitTree.leaf{y}:
          BitTree.leaf{f(x, y)}
        case _:
          BitTree.leaf{x}
    case BitTree.node{l1, r1}:
      match b:
        case BitTree.none{}:
          BitTree.node{l1, r1}
        case BitTree.leaf{y}:
          BitTree.leaf{y}
        case BitTree.node{l2, r2}:
          BitTree.node{BitTree.merge(~V, ~f, l1, l2), BitTree.merge(~V, ~f, r1, r2)}

def BitTree.fold(~V: Data, ~B: Data, ~z: B, ~leaf: V -> B, ~node: B -> B -> B, t: BitTree<V>) -> B:
  match t:
    case BitTree.none{}:
      z
    case BitTree.leaf{v}:
      leaf(v)
    case BitTree.node{lo, hi}:
      node(BitTree.fold(~V, ~B, ~z, ~leaf, ~node, lo), BitTree.fold(~V, ~B, ~z, ~leaf, ~node, hi))

# MonTree
# -------

type MonTree<-M: Data, -V: Data> is Data:
  MonTree.none{}
  MonTree.leaf{v: V}
  MonTree.node{m: M, lo: MonTree<M, V>, hi: MonTree<M, V>}

def MonTree.measure(~M: Data, ~V: Data, ~z: M, ~of_leaf: V -> M, t: MonTree<M, V>) -> M:
  match t:
    case MonTree.none{}:
      z
    case MonTree.leaf{v}:
      of_leaf(v)
    case MonTree.node{m, _, _}:
      m

def MonTree.join(
  ~M: Data, ~V: Data, ~z: M, ~of_leaf: V -> M, ~op: M -> M -> M,
  +lo: MonTree<M, V>, +hi: MonTree<M, V>
) -> MonTree<M, V>:
  MonTree.node{op(MonTree.measure(~M, ~V, ~z, ~of_leaf, lo), MonTree.measure(~M, ~V, ~z, ~of_leaf, hi)), lo, hi}

# join collapsing two empty subtrees
def MonTree.join_sparse(
  ~M: Data, ~V: Data, ~z: M, ~of_leaf: V -> M, ~op: M -> M -> M,
  lo: MonTree<M, V>, hi: MonTree<M, V>
) -> MonTree<M, V>:
  match lo hi:
    case MonTree.none{} MonTree.none{}:
      MonTree.none{}
    case +l +h:
      MonTree.join(~M, ~V, ~z, ~of_leaf, ~op, l, h)

def MonTree.get(-M: Data, -V: Data, d: Nat, k: Word(d), t: MonTree<M, V>) -> Maybe<&2, V>:
  match d:
    case 0n:
      match t:
        case MonTree.leaf{v}:
          Some{v}
        case _:
          None{}
    case 1n+p:
      match k:
        case WCon{bit, r}:
          match bit t:
            case False{} MonTree.node{_, lo, _}:
              MonTree.get(M, V, p, r, lo)
            case True{} MonTree.node{_, _, hi}:
              MonTree.get(M, V, p, r, hi)
            case _ _:
              None{}

def MonTree.set(
  ~M: Data, ~V: Data, ~z: M, ~of_leaf: V -> M, ~op: M -> M -> M,
  d: Nat, k: Word(d), x: V, t: MonTree<M, V>
) -> MonTree<M, V>:
  match d:
    case 0n:
      MonTree.leaf{x}
    case 1n+p:
      match k:
        case WCon{bit, r}:
          match bit t:
            case False{} MonTree.node{_, lo, hi}:
              MonTree.join(~M, ~V, ~z, ~of_leaf, ~op, MonTree.set(~M, ~V, ~z, ~of_leaf, ~op, p, r, x, lo), hi)
            case True{} MonTree.node{_, lo, hi}:
              MonTree.join(~M, ~V, ~z, ~of_leaf, ~op, lo, MonTree.set(~M, ~V, ~z, ~of_leaf, ~op, p, r, x, hi))
            case False{} _:
              MonTree.join(~M, ~V, ~z, ~of_leaf, ~op, MonTree.set(~M, ~V, ~z, ~of_leaf, ~op, p, r, x, MonTree.none{}), MonTree.none{})
            case True{} _:
              MonTree.join(~M, ~V, ~z, ~of_leaf, ~op, MonTree.none{}, MonTree.set(~M, ~V, ~z, ~of_leaf, ~op, p, r, x, MonTree.none{}))

def MonTree.del(
  ~M: Data, ~V: Data, ~z: M, ~of_leaf: V -> M, ~op: M -> M -> M,
  d: Nat, k: Word(d), t: MonTree<M, V>
) -> MonTree<M, V>:
  match d:
    case 0n:
      MonTree.none{}
    case 1n+p:
      match k:
        case WCon{bit, r}:
          match bit t:
            case False{} MonTree.node{_, lo, hi}:
              MonTree.join_sparse(~M, ~V, ~z, ~of_leaf, ~op, MonTree.del(~M, ~V, ~z, ~of_leaf, ~op, p, r, lo), hi)
            case True{} MonTree.node{_, lo, hi}:
              MonTree.join_sparse(~M, ~V, ~z, ~of_leaf, ~op, lo, MonTree.del(~M, ~V, ~z, ~of_leaf, ~op, p, r, hi))
            case _ _:
              MonTree.none{}

# parallel pointwise merge recomputing cached monoid summaries bottom-up
def MonTree.merge(
  ~M: Data, ~V: Data, ~z: M, ~of_leaf: V -> M, ~op: M -> M -> M, ~combine: V -> V -> V,
  a: MonTree<M, V>, b: MonTree<M, V>
) -> MonTree<M, V>:
  match a:
    case MonTree.none{}:
      b
    case MonTree.leaf{x}:
      match b:
        case MonTree.leaf{y}:
          MonTree.leaf{combine(x, y)}
        case _:
          MonTree.leaf{x}
    case MonTree.node{m, l1, r1}:
      match b:
        case MonTree.none{}:
          MonTree.node{m, l1, r1}
        case MonTree.leaf{y}:
          MonTree.leaf{y}
        case MonTree.node{_, l2, r2}:
          MonTree.join(~M, ~V, ~z, ~of_leaf, ~op,
            MonTree.merge(~M, ~V, ~z, ~of_leaf, ~op, ~combine, l1, l2),
            MonTree.merge(~M, ~V, ~z, ~of_leaf, ~op, ~combine, r1, r2))

def MonTree.map(
  ~M: Data, ~A: Data, ~B: Data, ~z: M, ~of_leaf: B -> M, ~op: M -> M -> M, ~f: A -> B,
  t: MonTree<M, A>
) -> MonTree<M, B>:
  match t:
    case MonTree.none{}:
      MonTree.none{}
    case MonTree.leaf{v}:
      MonTree.leaf{f(v)}
    case MonTree.node{_, lo, hi}:
      MonTree.join(~M, ~B, ~z, ~of_leaf, ~op,
        MonTree.map(~M, ~A, ~B, ~z, ~of_leaf, ~op, ~f, lo),
        MonTree.map(~M, ~A, ~B, ~z, ~of_leaf, ~op, ~f, hi))

def MonTree.fold(
  ~M: Data, ~V: Data, ~B: Data, ~z: B, ~leaf: V -> B, ~node: M -> B -> B -> B,
  t: MonTree<M, V>
) -> B:
  match t:
    case MonTree.none{}:
      z
    case MonTree.leaf{v}:
      leaf(v)
    case MonTree.node{m, lo, hi}:
      node(m, MonTree.fold(~M, ~V, ~B, ~z, ~leaf, ~node, lo), MonTree.fold(~M, ~V, ~B, ~z, ~leaf, ~node, hi))
