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

# P holds of each element
def All(~T: Data, ~P: T -> Data, a: Tree<T>) -> Data:
  match a:
    case Leaf{x}:
      P(x)
    case Node{xs, ys}:
      Both<All(~T, ~P, xs), All(~T, ~P, ys)>

def look_all(~T: Data, ~P: T -> Data, a: Tree<T>, +n: U32, +i: U32, z: Bool, p: All(~T, ~P, a)) -> P(Look(T, a, n, i, z)):
  match a z:
    case Leaf{_} _:
      p
    case Node{xs, _} True{}:
      Both{l, _} = p
      +h = U32.shr(n)
      look_all(~T, ~P, xs, h, i, U32.is_lt(i, U32.shr(h)), l)
    case Node{_, ys} False{}:
      Both{_, r} = p
      +h = U32.shr(n)
      +j = U32.sub(i, h)
      look_all(~T, ~P, ys, h, j, U32.is_lt(j, U32.shr(h)), r)

def put_all(~T: Data, ~P: T -> Data, a: Tree<T>, +n: U32, +i: U32, -v: T, z: Bool, p: All(~T, ~P, a), pv: P(v)) -> All(~T, ~P, Put(T, a, n, i, v, z)):
  match a z:
    case Leaf{_} _:
      pv
    case Node{xs, _} True{}:
      Both{l, r} = p
      +h = U32.shr(n)
      Both{put_all(~T, ~P, xs, h, i, v, U32.is_lt(i, U32.shr(h)), l, pv), r}
    case Node{_, ys} False{}:
      Both{l, r} = p
      +h = U32.shr(n)
      +j = U32.sub(i, h)
      Both{l, put_all(~T, ~P, ys, h, j, v, U32.is_lt(j, U32.shr(h)), r, pv)}
