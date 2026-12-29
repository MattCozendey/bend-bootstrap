import Base

# A map from numbers of 32 bits
# =============================
#
# A tree over the bits of the number, the lowest first, 32 deep. It holds the ids of a module, the words of a buffer and
# what is known of each lane.

type Tree<-V: Data> is Data:
  Tree.none{}
  Tree.leaf{x: V}
  Tree.node{lo: Tree<V>, hi: Tree<V>}

def Tree.get.go(-V: Data, d: Nat, k: Word(d), t: Tree<V>) -> Maybe<&2, V>:
  match d:
    case 0n:
      match t:
        case Tree.leaf{x}:
          Some{x}
        case _:
          None{}
    case 1n+p:
      match k:
        case WCon{bit, r}:
          match bit t:
            case False{} Tree.node{lo, _}:
              Tree.get.go(V, p, r, lo)
            case True{} Tree.node{_, hi}:
              Tree.get.go(V, p, r, hi)
            case _ _:
              None{}

def Tree.set.go(-V: Data, d: Nat, k: Word(d), x: V, t: Tree<V>) -> Tree<V>:
  match d:
    case 0n:
      Tree.leaf{x}
    case 1n+p:
      match k:
        case WCon{bit, r}:
          match bit t:
            case False{} Tree.node{lo, hi}:
              Tree.node{Tree.set.go(V, p, r, x, lo), hi}
            case True{} Tree.node{lo, hi}:
              Tree.node{lo, Tree.set.go(V, p, r, x, hi)}
            case False{} _:
              Tree.node{Tree.set.go(V, p, r, x, Tree.none{}), Tree.none{}}
            case True{} _:
              Tree.node{Tree.none{}, Tree.set.go(V, p, r, x, Tree.none{})}

def Tree.get(-V: Data, t: Tree<V>, k: U32) -> Maybe<&2, V>:
  match k:
    case U32{w}:
      Tree.get.go(V, 32n, w, t)

def Tree.set(-V: Data, t: Tree<V>, k: U32, x: V) -> Tree<V>:
  match k:
    case U32{w}:
      Tree.set.go(V, 32n, w, x, t)

def Tree.has(-V: Data, t: Tree<V>, k: U32) -> Bool:
  Maybe.is_some(&2, V, Tree.get(V, t, k))

# the tree with x at k, when there is nothing at k yet
def Tree.add.if(-V: Data, taken: Bool, t: Tree<V>, k: U32, x: V) -> Maybe<&2, Tree<V>>:
  match taken:
    case True{}:
      None{}
    case False{}:
      Some{Tree.set(V, t, k, x)}

def Tree.add(-V: Data, +t: Tree<V>, +k: U32, x: V) -> Maybe<&2, Tree<V>>:
  Tree.add.if(V, Tree.has(V, t, k), t, k, x)
