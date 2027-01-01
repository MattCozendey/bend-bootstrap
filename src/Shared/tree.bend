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

def Tree.if(-R: Data, zero: Bool, odd: Bool, here: Unit -> R, lo: Unit -> R, hi: Unit -> R) -> R:
  match zero odd:
    case True{} _:
      here(Unit{})
    case False{} False{}:
      lo(Unit{})
    case False{} True{}:
      hi(Unit{})

def Key.is_odd(k: U32) -> Bool:
  U32.is_eq(U32.and(k, 1), 1)

def Tree.at(~A: Data, ~z: A, t: Tree<A>, +k: U32) -> A:
  match t:
    case Tree.none{}:
      z
    case Tree.node{x, lo, hi}:
      +p = U32.sub(k, 1)
      Tree.if(A, U32.is_zero(k), Key.is_odd(p), u => x, u => Tree.at(~A, ~z, lo, U32.shr(p)), u => Tree.at(~A, ~z, hi, U32.shr(p)))

# n: more than the bits of k
def Tree.put(~A: Data, ~z: A, n: Nat, t: Tree<A>, +k: U32, +x: A) -> Tree<A>:
  match n t:
    case 0n t0:
      t0
    case 1n++m Tree.none{}:
      +p = U32.sub(k, 1)
      Tree.if(Tree<A>, U32.is_zero(k), Key.is_odd(p),
        u => Tree.node{x, Tree.none{}, Tree.none{}},
        u => Tree.node{z, Tree.put(~A, ~z, m, Tree.none{}, U32.shr(p), x), Tree.none{}},
        u => Tree.node{z, Tree.none{}, Tree.put(~A, ~z, m, Tree.none{}, U32.shr(p), x)})
    case 1n++m Tree.node{+y, +lo, +hi}:
      +p = U32.sub(k, 1)
      Tree.if(Tree<A>, U32.is_zero(k), Key.is_odd(p),
        u => Tree.node{x, lo, hi},
        u => Tree.node{y, Tree.put(~A, ~z, m, lo, U32.shr(p), x), hi},
        u => Tree.node{y, lo, Tree.put(~A, ~z, m, hi, U32.shr(p), x)})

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

def Tree.join(-V: Data, x: Maybe<&2, V>, lo: Tree<Maybe<&2, V>>, hi: Tree<Maybe<&2, V>>) -> Tree<Maybe<&2, V>>:
  match x lo hi:
    case None{} Tree.none{} Tree.none{}:
      Tree.none{}
    case y l h:
      Tree.node{y, l, h}

# as Tree.drop, but no empty branch stays. So a table that numbers come to and go from does not grow
def Tree.del(~V: Data, t: Tree<Maybe<&2, V>>, +k: U32) -> Tree<Maybe<&2, V>>:
  match t:
    case Tree.none{}:
      Tree.none{}
    case Tree.node{+x, +lo, +hi}:
      +p = U32.sub(k, 1)
      Tree.if(Tree<Maybe<&2, V>>, U32.is_zero(k), Key.is_odd(p), u => Tree.join(V, None{}, lo, hi),
        u => Tree.join(V, x, Tree.del(~V, lo, U32.shr(p)), hi), u => Tree.join(V, x, lo, Tree.del(~V, hi, U32.shr(p))))

def Tree.first.or(a: Maybe<&2, U32>, more: Unit -> Maybe<&2, U32>) -> Maybe<&2, U32>:
  match a:
    case Some{k}:
      Some{k}
    case None{}:
      more(Unit{})

def Tree.first.go(~V: Data, t: Tree<Maybe<&2, V>>, +at: U32, +by: U32) -> Maybe<&2, U32>:
  match t:
    case Tree.none{}:
      None{}
    case Tree.node{Some{_}, _, _}:
      Some{at}
    case Tree.node{None{}, l, r}:
      +by2 = U32.add(by, by)
      Tree.first.or(Tree.first.go(~V, l, U32.add(at, by), by2), u => Tree.first.go(~V, r, U32.add(at, by2), by2))

# some key that holds Some. In a tree without empty branches this looks at one branch only
def Tree.first(~V: Data, t: Tree<Maybe<&2, V>>) -> Maybe<&2, U32>:
  Tree.first.go(~V, t, 0, 1)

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
