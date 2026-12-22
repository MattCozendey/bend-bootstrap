import Base

# Levels
# ======
#
# What a compiler knows of each level of a block, which can have many: a list that grows
# at its end, and where each element is quick to find. It is a list of trees, the last
# element first. A tree has its last element, then those before it in two trees of w
# elements each. So a new element makes one tree of the two last ones when these have the
# same size.

type Tree<-A: Data> is Data:
  Tree.tip{}
  Tree.node{w: Nat, x: A, a: Tree<A>, b: Tree<A>}

# trees with their sizes
type Trees<-A: Data> is Data:
  Trees.nil{}
  Trees.con{w: Nat, t: Tree<A>, rest: Trees<A>}

# n elements
type Levels<-A: Data> is Data:
  Levels{n: Nat, ts: Trees<A>}

def Levels.none(-A: Data) -> Levels<A>:
  Levels{0n, Trees.nil{}}

def Trees.push.if(-A: Data, same: Bool, x: A, +w: Nat, t: Tree<A>, v: Nat, u: Tree<A>, rest: Trees<A>) -> Trees<A>:
  match same:
    case True{}:
      Trees.con{1n+Nat.add(w, v), Tree.node{w, x, t, u}, rest}
    case False{}:
      Trees.con{1n, Tree.node{0n, x, Tree.tip{}, Tree.tip{}}, Trees.con{w, t, Trees.con{v, u, rest}}}

def Trees.push(-A: Data, ts: Trees<A>, x: A) -> Trees<A>:
  match ts:
    case Trees.con{+w, t, Trees.con{+v, u, rest}}:
      Trees.push.if(A, Nat.is_eq(w, v), x, w, t, v, u, rest)
    case ts0:
      Trees.con{1n, Tree.node{0n, x, Tree.tip{}, Tree.tip{}}, ts0}

# l, then x
def Levels.push(-A: Data, l: Levels<A>, x: A) -> Levels<A>:
  match l:
    case Levels{n, ts}:
      Levels{1n+n, Trees.push(A, ts, x)}

def Near.if(-A: Data, near: Bool, a: Unit -> A, b: Unit -> A) -> A:
  match near:
    case True{}:
      a(Unit{})
    case False{}:
      b(Unit{})

# the element with i others after it, or z
def Tree.at(-A: Data, t: Tree<A>, i: Nat, +z: A) -> A:
  match t i:
    case Tree.tip{} _:
      z
    case Tree.node{_, x, _, _} 0n:
      x
    case Tree.node{+w, _, a, b} 1n+(+j):
      Near.if(A, Nat.is_lt(j, w), u => Tree.at(A, a, j, z), u => Tree.at(A, b, Nat.sub(j, w), z))

def Trees.at(-A: Data, ts: Trees<A>, +i: Nat, +z: A) -> A:
  match ts:
    case Trees.nil{}:
      z
    case Trees.con{+w, t, rest}:
      Near.if(A, Nat.is_lt(i, w), u => Tree.at(A, t, i, z), u => Trees.at(A, rest, Nat.sub(i, w), z))

def Levels.at.of(-A: Data, ts: Trees<A>, i: Nat, z: A) -> A:
  match i:
    case 0n:
      z
    case 1n+j:
      Trees.at(A, ts, j, z)

# the element i of l, or z when it has none
def Levels.at(-A: Data, l: Levels<A>, i: Nat, z: A) -> A:
  match l:
    case Levels{n, ts}:
      Levels.at.of(A, ts, Nat.sub(n, i), z)

def Tree.set.if(-A: Data, near: Bool, w: Nat, x: A, a: Tree<A>, b: Tree<A>, a2: Unit -> Tree<A>, b2: Unit -> Tree<A>) -> Tree<A>:
  match near:
    case True{}:
      Tree.node{w, x, a2(Unit{}), b}
    case False{}:
      Tree.node{w, x, a, b2(Unit{})}

def Tree.set(-A: Data, t: Tree<A>, i: Nat, +y: A) -> Tree<A>:
  match t i:
    case Tree.tip{} _:
      Tree.tip{}
    case Tree.node{w, _, a, b} 0n:
      Tree.node{w, y, a, b}
    case Tree.node{+w, x, +a, +b} 1n+(+j):
      Tree.set.if(A, Nat.is_lt(j, w), w, x, a, b, u => Tree.set(A, a, j, y), u => Tree.set(A, b, Nat.sub(j, w), y))

def Trees.set.if(-A: Data, near: Bool, w: Nat, t: Tree<A>, rest: Trees<A>, t2: Unit -> Tree<A>, rest2: Unit -> Trees<A>) -> Trees<A>:
  match near:
    case True{}:
      Trees.con{w, t2(Unit{}), rest}
    case False{}:
      Trees.con{w, t, rest2(Unit{})}

def Trees.set(-A: Data, ts: Trees<A>, +i: Nat, +y: A) -> Trees<A>:
  match ts:
    case Trees.nil{}:
      Trees.nil{}
    case Trees.con{+w, +t, +rest}:
      Trees.set.if(A, Nat.is_lt(i, w), w, t, rest, u => Tree.set(A, t, i, y), u => Trees.set(A, rest, Nat.sub(i, w), y))

def Levels.set.of(-A: Data, ts: Trees<A>, i: Nat, y: A) -> Trees<A>:
  match i:
    case 0n:
      ts
    case 1n+j:
      Trees.set(A, ts, j, y)

# l with y as its element i, when it has one
def Levels.set(-A: Data, l: Levels<A>, i: Nat, y: A) -> Levels<A>:
  match l:
    case Levels{+n, ts}:
      Levels{n, Levels.set.of(A, ts, Nat.sub(n, i), y)}
