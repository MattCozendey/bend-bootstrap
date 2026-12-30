import Base

# Trees
# =====
#
# A map from numbers. The number 0 is at the top, and a number 1 + p is the number p / 2 on the first side when p is
# even, else on the second one. So a tree has one shape for what it holds, whatever the order in which that came, and
# its sides can be made apart. z is what a number has when nothing was put at it: a
# compile-time value, so no step passes it on.

type Tree<-A: Data> is Data:
  Tree.none{}
  Tree.node{x: A, lo: Tree<A>, hi: Tree<A>}

def Key.is_odd(k: U32) -> Bool:
  U32.is_eq(U32.and(k, 1), 1)

def Tree.at.in(~A: Data, ~z: A, t: Tree<A>, zero: Bool, odd: Bool, +k: U32) -> A:
  match t zero odd:
    case Tree.none{} _ _:
      z
    case Tree.node{x, _, _} True{} _:
      x
    case Tree.node{_, lo, _} False{} False{}:
      +p = U32.sub(k, 1)
      Tree.at.in(~A, ~z, lo, U32.is_zero(k), Key.is_odd(p), U32.shr(p))
    case Tree.node{_, _, hi} False{} True{}:
      +p = U32.sub(k, 1)
      Tree.at.in(~A, ~z, hi, U32.is_zero(k), Key.is_odd(p), U32.shr(p))

def Tree.at(~A: Data, ~z: A, t: Tree<A>, +k: U32) -> A:
  match t:
    case Tree.none{}:
      z
    case Tree.node{_, _, _}:
      +p = U32.sub(k, 1)
      Tree.at.in(~A, ~z, t, U32.is_zero(k), Key.is_odd(p), U32.shr(p))

def Tree.side(~A: Data, odd: Bool, y: A, sub: Tree<A>, sib: Tree<A>) -> Tree<A>:
  match odd:
    case False{}:
      Tree.node{y, sub, sib}
    case True{}:
      Tree.node{y, sib, sub}

def Tree.put.go(~A: Data, ~z: A, n: Nat, zero: Bool, t: Tree<A>, +k: U32, +x: A) -> Tree<A>:
  match n zero t:
    case 0n _ t0:
      t0
    case 1n+_ True{} Tree.none{}:
      Tree.node{x, Tree.none{}, Tree.none{}}
    case 1n+_ True{} Tree.node{_, lo, hi}:
      Tree.node{x, lo, hi}
    case 1n+m False{} Tree.none{}:
      +p = U32.sub(k, 1)
      +s = U32.shr(p)
      Tree.side(~A, Key.is_odd(p), z, Tree.put.go(~A, ~z, m, U32.is_zero(s), Tree.none{}, s, x), Tree.none{})
    case 1n+m False{} Tree.node{y, +lo, +hi}:
      +p = U32.sub(k, 1)
      +s = U32.shr(p)
      +o = Key.is_odd(p)
      Tree.side(~A, o, y, Tree.put.go(~A, ~z, m, U32.is_zero(s), Bool.pick(Tree<A>, o, hi, lo), s, x), Bool.pick(Tree<A>, o, lo, hi))

# n: more than the bits of k
def Tree.put(~A: Data, ~z: A, n: Nat, t: Tree<A>, +k: U32, x: A) -> Tree<A>:
  Tree.put.go(~A, ~z, n, U32.is_zero(k), t, k, x)

# t with x at k
def Tree.set(~A: Data, ~z: A, t: Tree<A>, k: U32, x: A) -> Tree<A>:
  Tree.put(~A, ~z, 33n, t, k, x)

# Tables
# ------
#
# A tree that says of each number whether it has something

def Tree.get(~V: Data, t: Tree<Maybe<&2, V>>, k: U32) -> Maybe<&2, V>:
  Tree.at(~Maybe<&2, V>, ~None{}, t, k)

def Tree.add(~V: Data, t: Tree<Maybe<&2, V>>, k: U32, v: V) -> Tree<Maybe<&2, V>>:
  Tree.set(~Maybe<&2, V>, ~None{}, t, k, Some{v})

def Tree.drop(~V: Data, t: Tree<Maybe<&2, V>>, k: U32) -> Tree<Maybe<&2, V>>:
  Tree.set(~Maybe<&2, V>, ~None{}, t, k, None{})

# the keys that hold Some, in pre-order, with an accumulator so no append is quadratic
def Tree.keys.go(~V: Data, t: Tree<Maybe<&2, V>>, +at: U32, +by: U32, acc: List<&2, U32>) -> List<&2, U32>:
  match t:
    case Tree.none{}:
      acc
    case Tree.node{None{}, l, r}:
      +by2 = U32.add(by, by)
      Tree.keys.go(~V, l, U32.add(at, by), by2, Tree.keys.go(~V, r, U32.add(at, by2), by2, acc))
    case Tree.node{Some{_}, l, r}:
      +by2 = U32.add(by, by)
      Con{at, Tree.keys.go(~V, l, U32.add(at, by), by2, Tree.keys.go(~V, r, U32.add(at, by2), by2, acc))}

def Tree.keys(~V: Data, t: Tree<Maybe<&2, V>>) -> List<&2, U32>:
  Tree.keys.go(~V, t, 0, 1, Nil{})

def Tree.map(~A: Data, ~B: Data, ~C: Data, ~f: C -> A -> B, +c: C, t: Tree<A>) -> Tree<B>:
  match t:
    case Tree.none{}:
      Tree.none{}
    case Tree.node{x, lo, hi}:
      Tree.node{f(c, x), Tree.map(~A, ~B, ~C, ~f, c, lo), Tree.map(~A, ~B, ~C, ~f, c, hi)}

# pointwise merge where Tree.none is the identity on both sides
def Tree.merge(~A: Data, ~f: A -> A -> A, a: Tree<A>, b: Tree<A>) -> Tree<A>:
  match a b:
    case Tree.none{} b:
      b
    case a Tree.none{}:
      a
    case Tree.node{x, l1, r1} Tree.node{y, l2, r2}:
      Tree.node{f(x, y), Tree.merge(~A, ~f, l1, l2), Tree.merge(~A, ~f, r1, r2)}

def Tree.from_list.go(~A: Data, ~z: A, xs: List<&2, A>, +i: U32, t: Tree<A>) -> Tree<A>:
  match xs:
    case Nil{}:
      t
    case Con{x, rest}:
      Tree.from_list.go(~A, ~z, rest, U32.add(i, 1), Tree.set(~A, ~z, t, i, x))

def Tree.from_list(~A: Data, ~z: A, xs: List<&2, A>) -> Tree<A>:
  Tree.from_list.go(~A, ~z, xs, 0, Tree.none{})
