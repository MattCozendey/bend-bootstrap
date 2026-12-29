import Base

# Trees
# =====
#
# A map from numbers. The number 0 is at the top, and a number 1 + p is the number p / 2 on the first side when p is
# even, else on the second one. So a tree has one shape for what it holds, whatever the order in which that came, and
# its sides can be made apart. z is what a number has when nothing was put at it.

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

def Tree.at(-A: Data, t: Tree<A>, +k: U32, +z: A) -> A:
  match t:
    case Tree.none{}:
      z
    case Tree.node{x, lo, hi}:
      +p = U32.sub(k, 1)
      Tree.if(A, U32.is_zero(k), Key.is_odd(p), u => x, u => Tree.at(A, lo, U32.shr(p), z), u => Tree.at(A, hi, U32.shr(p), z))

# n: more than the bits of k
def Tree.put(-A: Data, n: Nat, t: Tree<A>, +k: U32, +x: A, +z: A) -> Tree<A>:
  match n t:
    case 0n t0:
      t0
    case 1n++m Tree.none{}:
      +p = U32.sub(k, 1)
      Tree.if(Tree<A>, U32.is_zero(k), Key.is_odd(p),
        u => Tree.node{x, Tree.none{}, Tree.none{}},
        u => Tree.node{z, Tree.put(A, m, Tree.none{}, U32.shr(p), x, z), Tree.none{}},
        u => Tree.node{z, Tree.none{}, Tree.put(A, m, Tree.none{}, U32.shr(p), x, z)})
    case 1n++m Tree.node{+y, +lo, +hi}:
      +p = U32.sub(k, 1)
      Tree.if(Tree<A>, U32.is_zero(k), Key.is_odd(p),
        u => Tree.node{x, lo, hi},
        u => Tree.node{y, Tree.put(A, m, lo, U32.shr(p), x, z), hi},
        u => Tree.node{y, lo, Tree.put(A, m, hi, U32.shr(p), x, z)})

# t with x at k
def Tree.set(-A: Data, t: Tree<A>, k: U32, x: A, z: A) -> Tree<A>:
  Tree.put(A, 33n, t, k, x, z)

# Tables
# ------
#
# A tree that says of each number whether it has something

def Tree.get(-V: Data, t: Tree<Maybe<&2, V>>, k: U32) -> Maybe<&2, V>:
  Tree.at(Maybe<&2, V>, t, k, None{})

def Tree.add(-V: Data, t: Tree<Maybe<&2, V>>, k: U32, v: V) -> Tree<Maybe<&2, V>>:
  Tree.set(Maybe<&2, V>, t, k, Some{v}, None{})

def Tree.drop(-V: Data, t: Tree<Maybe<&2, V>>, k: U32) -> Tree<Maybe<&2, V>>:
  Tree.set(Maybe<&2, V>, t, k, None{}, None{})
