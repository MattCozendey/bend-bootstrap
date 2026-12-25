import Base

# The laws of Base's arrays
# =========================
#
# What a get gives and what a set changes, by the way down that an index takes.

def is_true(b: Bool) -> Type:
  match b:
    case True{}:
      Unit
    case False{}:
      Empty

def no(-G: Type, e: {False{} == True{} : Bool}) -> G:
  Empty.absurd(G, (%Equal.sym(Bool, False{}, True{}, e) : is_true(_); Unit{} : Empty))

# An array is used once, also in a proof. So the proofs speak of a tree that is Data, and of the array
# that it stands for.
type Tree<-T: Data> is Data:
  Leaf{value: T}
  Node{xs: Tree<T>, ys: Tree<T>}

def arr(-T: Data, a: Tree<T>) -> Array<T>:
  match a:
    case Leaf{x}:
      ALeaf{x}
    case Node{xs, ys}:
      ANode{arr(T, xs), arr(T, ys)}

# the element on the way down of the index i in a, a part of n elements. z: the way goes to the first half
def Look(-T: Data, a: Tree<T>, n: U32, +i: U32, z: Bool) -> T:
  match a z:
    case Leaf{x} _:
      x
    case Node{xs, _} True{}:
      +h = U32.shr(n)
      Look(T, xs, h, i, U32.is_lt(i, U32.shr(h)))
    case Node{_, ys} False{}:
      +h = U32.shr(n)
      +j = U32.sub(i, h)
      Look(T, ys, h, j, U32.is_lt(j, U32.shr(h)))

# a get gives the array back, and the element
def get_go(-T: Data, a: Tree<T>, +n: U32, +i: U32, z: Bool) -> {Array.get.go(T, arr(T, a), n, i, z) == (arr(T, a), Look(T, a, n, i, z)) : Array<T> & T}:
  match a z:
    case Leaf{_} _:
      {==}
    case Node{+xs, +ys} True{}:
      +h = U32.shr(n)
      +z2 = U32.is_lt(i, U32.shr(h))
      %Equal.sym(Array<T> & T, Array.get.go(T, arr(T, xs), h, i, z2), (arr(T, xs), Look(T, xs, h, i, z2)), get_go(T, xs, h, i, z2)) : {Array.swap.lo(T, arr(T, ys), _) == (arr(T, Node{xs, ys}), Look(T, xs, h, i, z2)) : Array<T> & T}
      {==}
    case Node{+xs, +ys} False{}:
      +h = U32.shr(n)
      +j = U32.sub(i, h)
      +z2 = U32.is_lt(j, U32.shr(h))
      %Equal.sym(Array<T> & T, Array.get.go(T, arr(T, ys), h, j, z2), (arr(T, ys), Look(T, ys, h, j, z2)), get_go(T, ys, h, j, z2)) : {Array.swap.hi(T, arr(T, xs), _) == (arr(T, Node{xs, ys}), Look(T, ys, h, j, z2)) : Array<T> & T}
      {==}

# a with v on the way down of i
def Put(-T: Data, a: Tree<T>, n: U32, +i: U32, v: T, z: Bool) -> Tree<T>:
  match a z:
    case Leaf{_} _:
      Leaf{v}
    case Node{xs, ys} True{}:
      +h = U32.shr(n)
      Node{Put(T, xs, h, i, v, U32.is_lt(i, U32.shr(h))), ys}
    case Node{xs, ys} False{}:
      +h = U32.shr(n)
      +j = U32.sub(i, h)
      Node{xs, Put(T, ys, h, j, v, U32.is_lt(j, U32.shr(h)))}

# a set makes that array
def swap_go(-T: Data, a: Tree<T>, +n: U32, +i: U32, +v: T, z: Bool) -> {Array.swap.go(T, arr(T, a), n, i, v, z) == (arr(T, Put(T, a, n, i, v, z)), Look(T, a, n, i, z)) : Array<T> & T}:
  match a z:
    case Leaf{_} _:
      {==}
    case Node{+xs, +ys} True{}:
      +h = U32.shr(n)
      +z2 = U32.is_lt(i, U32.shr(h))
      %Equal.sym(Array<T> & T, Array.swap.go(T, arr(T, xs), h, i, v, z2), (arr(T, Put(T, xs, h, i, v, z2)), Look(T, xs, h, i, z2)), swap_go(T, xs, h, i, v, z2)) : {Array.swap.lo(T, arr(T, ys), _) == (arr(T, Node{Put(T, xs, h, i, v, z2), ys}), Look(T, xs, h, i, z2)) : Array<T> & T}
      {==}
    case Node{+xs, +ys} False{}:
      +h = U32.shr(n)
      +j = U32.sub(i, h)
      +z2 = U32.is_lt(j, U32.shr(h))
      %Equal.sym(Array<T> & T, Array.swap.go(T, arr(T, ys), h, j, v, z2), (arr(T, Put(T, ys, h, j, v, z2)), Look(T, ys, h, j, z2)), swap_go(T, ys, h, j, v, z2)) : {Array.swap.hi(T, arr(T, xs), _) == (arr(T, Node{xs, Put(T, ys, h, j, v, z2)}), Look(T, ys, h, j, z2)) : Array<T> & T}
      {==}

# the element that was put is there
def look_put_same(-T: Data, a: Tree<T>, +n: U32, +i: U32, -v: T, z: Bool) -> {Look(T, Put(T, a, n, i, v, z), n, i, z) == v : T}:
  match a z:
    case Leaf{_} _:
      {==}
    case Node{xs, _} True{}:
      +h = U32.shr(n)
      look_put_same(T, xs, h, i, v, U32.is_lt(i, U32.shr(h)))
    case Node{_, ys} False{}:
      +h = U32.shr(n)
      +j = U32.sub(i, h)
      look_put_same(T, ys, h, j, v, U32.is_lt(j, U32.shr(h)))

# the ways of i and j part in a
def Apart(-T: Data, a: Tree<T>, n: U32, +i: U32, +j: U32, y: Bool, z: Bool) -> Bool:
  match a y z:
    case Leaf{_} _ _:
      False{}
    case Node{xs, _} True{} True{}:
      +h = U32.shr(n)
      +q = U32.shr(h)
      Apart(T, xs, h, i, j, U32.is_lt(i, q), U32.is_lt(j, q))
    case Node{_, ys} False{} False{}:
      +h = U32.shr(n)
      +q = U32.shr(h)
      +i2 = U32.sub(i, h)
      +j2 = U32.sub(j, h)
      Apart(T, ys, h, i2, j2, U32.is_lt(i2, q), U32.is_lt(j2, q))
    case Node{_, _} _ _:
      True{}

# each other element stays
def look_put_other(-T: Data, a: Tree<T>, +n: U32, +i: U32, +j: U32, -v: T, y: Bool, z: Bool, e: {Apart(T, a, n, i, j, y, z) == True{} : Bool}) -> {Look(T, Put(T, a, n, i, v, y), n, j, z) == Look(T, a, n, j, z) : T}:
  match a y z:
    case Leaf{x} _ _:
      no({Look(T, Put(T, Leaf{x}, n, i, v, y), n, j, z) == Look(T, Leaf{x}, n, j, z) : T}, e)
    case Node{xs, _} True{} True{}:
      +h = U32.shr(n)
      +q = U32.shr(h)
      look_put_other(T, xs, h, i, j, v, U32.is_lt(i, q), U32.is_lt(j, q), e)
    case Node{_, ys} False{} False{}:
      +h = U32.shr(n)
      +q = U32.shr(h)
      +i2 = U32.sub(i, h)
      +j2 = U32.sub(j, h)
      look_put_other(T, ys, h, i2, j2, v, U32.is_lt(i2, q), U32.is_lt(j2, q), e)
    case Node{_, _} True{} False{}:
      {==}
    case Node{_, _} False{} True{}:
      {==}

type Both<-A: Data, -B: Data> is Data:
  Both{l: A, r: B}

# the array of Array.new
def Fill(-T: Data, d: Nat, +x: T) -> Tree<T>:
  match d:
    case 0n:
      Leaf{x}
    case 1n++p:
      Node{Fill(T, p, x), Fill(T, p, x)}

# P holds of each element
type All<-T: Data, -P: T -> Data, -a: Tree<T>> is Data:
  All.leaf{x: T, p: P(x), e: {a == Leaf{x} : Tree<T>}}
  All.node{xs: Tree<T>, ys: Tree<T>, l: All<T, P, xs>, r: All<T, P, ys>, e: {a == Node{xs, ys} : Tree<T>}}

def look_all(-T: Data, -P: T -> Data, -a: Tree<T>, p: All<T, P, a>, +n: U32, +i: U32, z: Bool) -> P(Look(T, a, n, i, z)):
  match p z:
    case All.leaf{x, px, e} True{}:
      %Equal.sym(Tree<T>, a, Leaf{x}, e) : P(Look(T, _, n, i, True{}))
      px
    case All.leaf{x, px, e} False{}:
      %Equal.sym(Tree<T>, a, Leaf{x}, e) : P(Look(T, _, n, i, False{}))
      px
    case All.node{xs, ys, l, _, e} True{}:
      %Equal.sym(Tree<T>, a, Node{xs, ys}, e) : P(Look(T, _, n, i, True{}))
      +h = U32.shr(n)
      look_all(T, P, xs, l, h, i, U32.is_lt(i, U32.shr(h)))
    case All.node{xs, ys, _, r, e} False{}:
      %Equal.sym(Tree<T>, a, Node{xs, ys}, e) : P(Look(T, _, n, i, False{}))
      +h = U32.shr(n)
      +j = U32.sub(i, h)
      look_all(T, P, ys, r, h, j, U32.is_lt(j, U32.shr(h)))

def put_all(-T: Data, -P: T -> Data, -a: Tree<T>, p: All<T, P, a>, +n: U32, +i: U32, +v: T, z: Bool, pv: P(v)) -> All<T, P, Put(T, a, n, i, v, z)>:
  match p z:
    case All.leaf{x, _, e} True{}:
      %Equal.sym(Tree<T>, a, Leaf{x}, e) : All<T, P, Put(T, _, n, i, v, True{})>
      All.leaf{v, pv, {==}}
    case All.leaf{x, _, e} False{}:
      %Equal.sym(Tree<T>, a, Leaf{x}, e) : All<T, P, Put(T, _, n, i, v, False{})>
      All.leaf{v, pv, {==}}
    case All.node{+xs, +ys, l, r, e} True{}:
      %Equal.sym(Tree<T>, a, Node{xs, ys}, e) : All<T, P, Put(T, _, n, i, v, True{})>
      +h = U32.shr(n)
      +y = U32.is_lt(i, U32.shr(h))
      All.node{Put(T, xs, h, i, v, y), ys, put_all(T, P, xs, l, h, i, v, y, pv), r, {==}}
    case All.node{+xs, +ys, l, r, e} False{}:
      %Equal.sym(Tree<T>, a, Node{xs, ys}, e) : All<T, P, Put(T, _, n, i, v, False{})>
      +h = U32.shr(n)
      +j = U32.sub(i, h)
      +y = U32.is_lt(j, U32.shr(h))
      All.node{xs, Put(T, ys, h, j, v, y), l, put_all(T, P, ys, r, h, j, v, y, pv), {==}}

# each element is again one with the property when P gives Q
def new_all(-T: Data, -P: T -> Data, d: Nat, +x: T, +px: P(x)) -> All<T, P, Fill(T, d, x)>:
  match d:
    case 0n:
      All.leaf{x, px, {==}}
    case 1n++p:
      All.node{Fill(T, p, x), Fill(T, p, x), new_all(T, P, p, x, px), new_all(T, P, p, x, px), {==}}
