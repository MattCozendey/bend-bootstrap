import Base
import ../tree.bend as T
import ./kit.bend as K
import ./numop.bend as Q
import ./tree_key.bend as B

# Trees
# =====
#
# Each law is proven once, on ways: what a number says at each node, True for the second side. A walk by some kind of
# number is then the walk by its way.

def Way() -> Data:
  List<&2, Bool>

def at(-A: Data, w: Way(), t: T.Tree<A>, z: A) -> A:
  match w t:
    case _ T.Tree.none{}:
      z
    case Nil{} T.Tree.node{x, _, _}:
      x
    case Con{False{}, r} T.Tree.node{_, lo, _}:
      at(A, r, lo, z)
    case Con{True{}, r} T.Tree.node{_, _, hi}:
      at(A, r, hi, z)

def set(-A: Data, w: Way(), t: T.Tree<A>, x: A, +z: A) -> T.Tree<A>:
  match w t:
    case Nil{} T.Tree.none{}:
      T.Tree.node{x, T.Tree.none{}, T.Tree.none{}}
    case Nil{} T.Tree.node{_, lo, hi}:
      T.Tree.node{x, lo, hi}
    case Con{False{}, r} T.Tree.none{}:
      T.Tree.node{z, set(A, r, T.Tree.none{}, x, z), T.Tree.none{}}
    case Con{True{}, r} T.Tree.none{}:
      T.Tree.node{z, T.Tree.none{}, set(A, r, T.Tree.none{}, x, z)}
    case Con{False{}, r} T.Tree.node{y, lo, hi}:
      T.Tree.node{y, set(A, r, lo, x, z), hi}
    case Con{True{}, r} T.Tree.node{y, lo, hi}:
      T.Tree.node{y, lo, set(A, r, hi, x, z)}

def same(v: Way(), w: Way()) -> Bool:
  match v w:
    case Nil{} Nil{}:
      True{}
    case Con{False{}, r} Con{False{}, s}:
      same(r, s)
    case Con{True{}, r} Con{True{}, s}:
      same(r, s)
    case _ _:
      False{}

# LAW: what was put is there
def set.same(-A: Data, w: Way(), t: T.Tree<A>, -x: A, +z: A) -> {at(A, w, set(A, w, t, x, z), z) == x : A}:
  match w t:
    case Nil{} T.Tree.none{}:
      {==}
    case Nil{} T.Tree.node{_, _, _}:
      {==}
    case Con{False{}, r} T.Tree.none{}:
      set.same(A, r, T.Tree.none{}, x, z)
    case Con{True{}, r} T.Tree.none{}:
      set.same(A, r, T.Tree.none{}, x, z)
    case Con{False{}, r} T.Tree.node{_, lo, _}:
      set.same(A, r, lo, x, z)
    case Con{True{}, r} T.Tree.node{_, _, hi}:
      set.same(A, r, hi, x, z)

def at.none(-A: Data, w: Way(), -z: A) -> {at(A, w, T.Tree.none{}, z) == z : A}:
  match w:
    case Nil{}:
      {==}
    case Con{False{}, _}:
      {==}
    case Con{True{}, _}:
      {==}

# LAW: and nothing else changed
def set.other(-A: Data, v: Way(), w: Way(), t: T.Tree<A>, -x: A, +z: A, h: {same(v, w) == False{} : Bool}) -> {at(A, w, set(A, v, t, x, z), z) == at(A, w, t, z) : A}:
  match v w t:
    case Nil{} Nil{} t0:
      K.ft({at(A, Nil{}, set(A, Nil{}, t0, x, z), z) == at(A, Nil{}, t0, z) : A}, h)
    case Nil{} Con{False{}, s} T.Tree.none{}:
      at.none(A, s, z)
    case Nil{} Con{True{}, s} T.Tree.none{}:
      at.none(A, s, z)
    case Nil{} Con{False{}, _} T.Tree.node{_, _, _}:
      {==}
    case Nil{} Con{True{}, _} T.Tree.node{_, _, _}:
      {==}
    case Con{False{}, _} Nil{} T.Tree.none{}:
      {==}
    case Con{True{}, _} Nil{} T.Tree.none{}:
      {==}
    case Con{False{}, _} Nil{} T.Tree.node{_, _, _}:
      {==}
    case Con{True{}, _} Nil{} T.Tree.node{_, _, _}:
      {==}
    case Con{False{}, _} Con{True{}, s} T.Tree.none{}:
      at.none(A, s, z)
    case Con{True{}, _} Con{False{}, s} T.Tree.none{}:
      at.none(A, s, z)
    case Con{False{}, _} Con{True{}, _} T.Tree.node{_, _, _}:
      {==}
    case Con{True{}, _} Con{False{}, _} T.Tree.node{_, _, _}:
      {==}
    case Con{False{}, r} Con{False{}, +s} T.Tree.none{}:
      %at.none(A, s, z) : {at(A, s, set(A, r, T.Tree.none{}, x, z), z) == _ : A}
      set.other(A, r, s, T.Tree.none{}, x, z, h)
    case Con{True{}, r} Con{True{}, +s} T.Tree.none{}:
      %at.none(A, s, z) : {at(A, s, set(A, r, T.Tree.none{}, x, z), z) == _ : A}
      set.other(A, r, s, T.Tree.none{}, x, z, h)
    case Con{False{}, r} Con{False{}, s} T.Tree.node{_, lo, _}:
      set.other(A, r, s, lo, x, z, h)
    case Con{True{}, r} Con{True{}, s} T.Tree.node{_, _, hi}:
      set.other(A, r, s, hi, x, z, h)

# LAW: the last one put is the one that counts
def set.again(-A: Data, w: Way(), t: T.Tree<A>, -x: A, -y: A, +z: A) -> {set(A, w, set(A, w, t, x, z), y, z) == set(A, w, t, y, z) : T.Tree<A>}:
  match w t:
    case Nil{} T.Tree.none{}:
      {==}
    case Nil{} T.Tree.node{_, _, _}:
      {==}
    case Con{False{}, +r} T.Tree.none{}:
      Equal.cong(T.Tree<A>, T.Tree<A>, u => T.Tree.node{z, u, T.Tree.none{}}, set(A, r, set(A, r, T.Tree.none{}, x, z), y, z), set(A, r, T.Tree.none{}, y, z), set.again(A, r, T.Tree.none{}, x, y, z))
    case Con{True{}, +r} T.Tree.none{}:
      Equal.cong(T.Tree<A>, T.Tree<A>, u => T.Tree.node{z, T.Tree.none{}, u}, set(A, r, set(A, r, T.Tree.none{}, x, z), y, z), set(A, r, T.Tree.none{}, y, z), set.again(A, r, T.Tree.none{}, x, y, z))
    case Con{False{}, +r} T.Tree.node{+q, +lo, +hi}:
      Equal.cong(T.Tree<A>, T.Tree<A>, u => T.Tree.node{q, u, hi}, set(A, r, set(A, r, lo, x, z), y, z), set(A, r, lo, y, z), set.again(A, r, lo, x, y, z))
    case Con{True{}, +r} T.Tree.node{+q, +lo, +hi}:
      Equal.cong(T.Tree<A>, T.Tree<A>, u => T.Tree.node{q, lo, u}, set(A, r, set(A, r, hi, x, z), y, z), set(A, r, hi, y, z), set.again(A, r, hi, x, y, z))

# LAW: at two ways, the order does not count
def set.swap(-A: Data, v: Way(), w: Way(), t: T.Tree<A>, -x: A, -y: A, +z: A, h: {same(v, w) == False{} : Bool}) -> {set(A, w, set(A, v, t, x, z), y, z) == set(A, v, set(A, w, t, y, z), x, z) : T.Tree<A>}:
  match v w t:
    case Nil{} Nil{} t0:
      K.ft({set(A, Nil{}, set(A, Nil{}, t0, x, z), y, z) == set(A, Nil{}, set(A, Nil{}, t0, y, z), x, z) : T.Tree<A>}, h)
    case Nil{} Con{False{}, _} T.Tree.none{}:
      {==}
    case Nil{} Con{False{}, _} T.Tree.node{_, _, _}:
      {==}
    case Nil{} Con{True{}, _} T.Tree.none{}:
      {==}
    case Nil{} Con{True{}, _} T.Tree.node{_, _, _}:
      {==}
    case Con{False{}, _} Nil{} T.Tree.none{}:
      {==}
    case Con{False{}, _} Nil{} T.Tree.node{_, _, _}:
      {==}
    case Con{False{}, _} Con{True{}, _} T.Tree.none{}:
      {==}
    case Con{False{}, _} Con{True{}, _} T.Tree.node{_, _, _}:
      {==}
    case Con{True{}, _} Nil{} T.Tree.none{}:
      {==}
    case Con{True{}, _} Nil{} T.Tree.node{_, _, _}:
      {==}
    case Con{True{}, _} Con{False{}, _} T.Tree.none{}:
      {==}
    case Con{True{}, _} Con{False{}, _} T.Tree.node{_, _, _}:
      {==}
    case Con{False{}, +r} Con{False{}, +s} T.Tree.none{}:
      Equal.cong(T.Tree<A>, T.Tree<A>, u => T.Tree.node{z, u, T.Tree.none{}}, set(A, s, set(A, r, T.Tree.none{}, x, z), y, z), set(A, r, set(A, s, T.Tree.none{}, y, z), x, z), set.swap(A, r, s, T.Tree.none{}, x, y, z, h))
    case Con{False{}, +r} Con{False{}, +s} T.Tree.node{+q, +lo, +hi}:
      Equal.cong(T.Tree<A>, T.Tree<A>, u => T.Tree.node{q, u, hi}, set(A, s, set(A, r, lo, x, z), y, z), set(A, r, set(A, s, lo, y, z), x, z), set.swap(A, r, s, lo, x, y, z, h))
    case Con{True{}, +r} Con{True{}, +s} T.Tree.none{}:
      Equal.cong(T.Tree<A>, T.Tree<A>, u => T.Tree.node{z, T.Tree.none{}, u}, set(A, s, set(A, r, T.Tree.none{}, x, z), y, z), set(A, r, set(A, s, T.Tree.none{}, y, z), x, z), set.swap(A, r, s, T.Tree.none{}, x, y, z, h))
    case Con{True{}, +r} Con{True{}, +s} T.Tree.node{+q, +lo, +hi}:
      Equal.cong(T.Tree<A>, T.Tree<A>, u => T.Tree.node{q, lo, u}, set(A, s, set(A, r, hi, x, z), y, z), set(A, r, set(A, s, hi, y, z), x, z), set.swap(A, r, s, hi, x, y, z, h))

# Numbers of 32 bits
# ------------------

def way.if(zero: Bool, odd: Bool, rest: Way()) -> Way():
  match zero odd:
    case True{} _:
      Nil{}
    case False{} True{}:
      Con{True{}, rest}
    case False{} False{}:
      Con{False{}, rest}

# n: more than the bits of k
def way(n: Nat, +k: U32) -> Way():
  match n:
    case 0n:
      Nil{}
    case 1n+m:
      way.if(U32.is_zero(k), T.Key.is_odd(U32.sub(k, 1)), way(m, U32.shr(U32.sub(k, 1))))

def Of(k: U32) -> Way():
  way(33n, k)

def zero.no(-G: Type, +k: U32, hb: {B.u32.hi_zero(0n, k) == True{} : Bool}, g: {U32.is_zero(k) == False{} : Bool}) -> G:
  K.ff(G, Equal.trans(Bool, False{}, U32.is_zero(k), True{}, Equal.sym(Bool, U32.is_zero(k), False{}, g), B.u32.hi_zero.zero(k, hb)))

def at.is.if(-A: Data, zero: Bool, odd: Bool, w: Way(), -x: A, lo: T.Tree<A>, hi: T.Tree<A>, +s: U32, +z: A,
  ih: {zero == False{} : Bool} -> @+t: T.Tree<A> -> {T.Tree.at(~A, ~z, t, s) == at(A, w, t, z) : A})
  -> {T.Tree.if(A, zero, odd, u => x, u => T.Tree.at(~A, ~z, lo, s), u => T.Tree.at(~A, ~z, hi, s)) == at(A, way.if(zero, odd, w), T.Tree.node{x, lo, hi}, z) : A}:
  match zero odd:
    case True{} _:
      {==}
    case False{} True{}:
      ih({==}, hi)
    case False{} False{}:
      ih({==}, lo)

# FACT: the walk by k is the one by its way
def at.is(-A: Data, d: Nat, t: T.Tree<A>, +k: U32, +z: A, +hb: {B.u32.hi_zero(d, k) == True{} : Bool}) -> {T.Tree.at(~A, ~z, t, k) == at(A, way(1n+d, k), t, z) : A}:
  match d t:
    case +d0 T.Tree.none{}:
      Equal.sym(A, at(A, way(1n+d0, k), T.Tree.none{}, z), z, at.none(A, way(1n+d0, k), z))
    case 0n T.Tree.node{x, lo, hi}:
      +s = U32.shr(U32.sub(k, 1))
      at.is.if(A, U32.is_zero(k), T.Key.is_odd(U32.sub(k, 1)), Nil{}, x, lo, hi, s, z, g => +t0 => zero.no({T.Tree.at(~A, ~z, t0, s) == at(A, Nil{}, t0, z) : A}, k, hb, g))
    case 1n++p T.Tree.node{x, lo, hi}:
      +s = U32.shr(U32.sub(k, 1))
      at.is.if(A, U32.is_zero(k), T.Key.is_odd(U32.sub(k, 1)), way(1n+p, s), x, lo, hi, s, z, g => +t0 => at.is(A, p, t0, s, z, B.u32.hi_zero.step(k, p, hb, g)))

def put.none.if(-A: Data, zero: Bool, odd: Bool, +m: Nat, +w: Way(), +s: U32, +x: A, +z: A,
  ih: {zero == False{} : Bool} -> @+t: T.Tree<A> -> {T.Tree.put(~A, ~z, m, t, s, x) == set(A, w, t, x, z) : T.Tree<A>})
  -> {T.Tree.if(T.Tree<A>, zero, odd, u => T.Tree.node{x, T.Tree.none{}, T.Tree.none{}}, u => T.Tree.node{z, T.Tree.put(~A, ~z, m, T.Tree.none{}, s, x), T.Tree.none{}}, u => T.Tree.node{z, T.Tree.none{}, T.Tree.put(~A, ~z, m, T.Tree.none{}, s, x)}) == set(A, way.if(zero, odd, w), T.Tree.none{}, x, z) : T.Tree<A>}:
  match zero odd:
    case True{} _:
      {==}
    case False{} True{}:
      Equal.cong(T.Tree<A>, T.Tree<A>, u => T.Tree.node{z, T.Tree.none{}, u}, T.Tree.put(~A, ~z, m, T.Tree.none{}, s, x), set(A, w, T.Tree.none{}, x, z), ih({==}, T.Tree.none{}))
    case False{} False{}:
      Equal.cong(T.Tree<A>, T.Tree<A>, u => T.Tree.node{z, u, T.Tree.none{}}, T.Tree.put(~A, ~z, m, T.Tree.none{}, s, x), set(A, w, T.Tree.none{}, x, z), ih({==}, T.Tree.none{}))

def put.node.if(-A: Data, zero: Bool, odd: Bool, +m: Nat, +w: Way(), +s: U32, +q: A, +lo: T.Tree<A>, +hi: T.Tree<A>, +x: A, +z: A,
  ih: {zero == False{} : Bool} -> @+t: T.Tree<A> -> {T.Tree.put(~A, ~z, m, t, s, x) == set(A, w, t, x, z) : T.Tree<A>})
  -> {T.Tree.if(T.Tree<A>, zero, odd, u => T.Tree.node{x, lo, hi}, u => T.Tree.node{q, T.Tree.put(~A, ~z, m, lo, s, x), hi}, u => T.Tree.node{q, lo, T.Tree.put(~A, ~z, m, hi, s, x)}) == set(A, way.if(zero, odd, w), T.Tree.node{q, lo, hi}, x, z) : T.Tree<A>}:
  match zero odd:
    case True{} _:
      {==}
    case False{} True{}:
      Equal.cong(T.Tree<A>, T.Tree<A>, u => T.Tree.node{q, lo, u}, T.Tree.put(~A, ~z, m, hi, s, x), set(A, w, hi, x, z), ih({==}, hi))
    case False{} False{}:
      Equal.cong(T.Tree<A>, T.Tree<A>, u => T.Tree.node{q, u, hi}, T.Tree.put(~A, ~z, m, lo, s, x), set(A, w, lo, x, z), ih({==}, lo))

# FACT: and so is the change
def put.is(-A: Data, d: Nat, t: T.Tree<A>, +k: U32, +x: A, +z: A, +hb: {B.u32.hi_zero(d, k) == True{} : Bool}) -> {T.Tree.put(~A, ~z, 1n+d, t, k, x) == set(A, way(1n+d, k), t, x, z) : T.Tree<A>}:
  match d t:
    case 0n T.Tree.none{}:
      +s = U32.shr(U32.sub(k, 1))
      put.none.if(A, U32.is_zero(k), T.Key.is_odd(U32.sub(k, 1)), 0n, Nil{}, s, x, z, g => +t0 => zero.no({t0 == set(A, Nil{}, t0, x, z) : T.Tree<A>}, k, hb, g))
    case 0n T.Tree.node{q, lo, hi}:
      +s = U32.shr(U32.sub(k, 1))
      put.node.if(A, U32.is_zero(k), T.Key.is_odd(U32.sub(k, 1)), 0n, Nil{}, s, q, lo, hi, x, z, g => +t0 => zero.no({t0 == set(A, Nil{}, t0, x, z) : T.Tree<A>}, k, hb, g))
    case 1n++p T.Tree.none{}:
      +s = U32.shr(U32.sub(k, 1))
      put.none.if(A, U32.is_zero(k), T.Key.is_odd(U32.sub(k, 1)), 1n+p, way(1n+p, s), s, x, z, g => +t0 => put.is(A, p, t0, s, x, z, B.u32.hi_zero.step(k, p, hb, g)))
    case 1n++p T.Tree.node{q, lo, hi}:
      +s = U32.shr(U32.sub(k, 1))
      put.node.if(A, U32.is_zero(k), T.Key.is_odd(U32.sub(k, 1)), 1n+p, way(1n+p, s), s, q, lo, hi, x, z, g => +t0 => put.is(A, p, t0, s, x, z, B.u32.hi_zero.step(k, p, hb, g)))

def small(k: U32) -> {B.u32.hi_zero(32n, k) == True{} : Bool}:
  match k:
    case U32{w}:
      B.hi_zero.all(32n, w)

def zero.of(+k: U32, h: {U32.is_zero(k) == True{} : Bool}) -> {k == 0 : U32}:
  Q.eq.of(k, 0, h)

# FACT: two numbers with one way are one number
def way.one.if(z: Bool, o: Bool, y: Bool, q: Bool, +a: U32, +b: U32, v: Way(), w: Way(),
  +ez: {U32.is_zero(a) == z : Bool}, +eo: {T.Key.is_odd(U32.sub(a, 1)) == o : Bool}, +ey: {U32.is_zero(b) == y : Bool}, +eq: {T.Key.is_odd(U32.sub(b, 1)) == q : Bool},
  h: {same(way.if(z, o, v), way.if(y, q, w)) == True{} : Bool},
  ih: {U32.is_zero(a) == False{} : Bool} -> {U32.is_zero(b) == False{} : Bool} -> {same(v, w) == True{} : Bool} -> {U32.shr(U32.sub(a, 1)) == U32.shr(U32.sub(b, 1)) : U32}) -> {a == b : U32}:
  match z o y q:
    case True{} _ True{} _:
      Equal.trans(U32, a, 0, b, zero.of(a, ez), Equal.sym(U32, b, 0, zero.of(b, ey)))
    case False{} True{} False{} True{}:
      B.u32.sub_inj(a, b, B.u32.bits_inj(U32.sub(a, 1), U32.sub(b, 1), Equal.trans(Bool, T.Key.is_odd(U32.sub(a, 1)), True{}, T.Key.is_odd(U32.sub(b, 1)), eo, Equal.sym(Bool, T.Key.is_odd(U32.sub(b, 1)), True{}, eq)), ih(ez, ey, h)))
    case False{} False{} False{} False{}:
      B.u32.sub_inj(a, b, B.u32.bits_inj(U32.sub(a, 1), U32.sub(b, 1), Equal.trans(Bool, T.Key.is_odd(U32.sub(a, 1)), False{}, T.Key.is_odd(U32.sub(b, 1)), eo, Equal.sym(Bool, T.Key.is_odd(U32.sub(b, 1)), False{}, eq)), ih(ez, ey, h)))
    case True{} _ False{} True{}:
      K.ff({a == b : U32}, h)
    case True{} _ False{} False{}:
      K.ff({a == b : U32}, h)
    case False{} True{} True{} _:
      K.ff({a == b : U32}, h)
    case False{} False{} True{} _:
      K.ff({a == b : U32}, h)
    case False{} True{} False{} False{}:
      K.ff({a == b : U32}, h)
    case False{} False{} False{} True{}:
      K.ff({a == b : U32}, h)

def way.one(d: Nat, +a: U32, +b: U32, +ha: {B.u32.hi_zero(d, a) == True{} : Bool}, +hb: {B.u32.hi_zero(d, b) == True{} : Bool}, h: {same(way(1n+d, a), way(1n+d, b)) == True{} : Bool}) -> {a == b : U32}:
  match d:
    case 0n:
      Equal.trans(U32, a, 0, b, zero.of(a, B.u32.hi_zero.zero(a, ha)), Equal.sym(U32, b, 0, zero.of(b, B.u32.hi_zero.zero(b, hb))))
    case 1n++p:
      +s = U32.shr(U32.sub(a, 1))
      +t = U32.shr(U32.sub(b, 1))
      way.one.if(U32.is_zero(a), T.Key.is_odd(U32.sub(a, 1)), U32.is_zero(b), T.Key.is_odd(U32.sub(b, 1)), a, b, way(1n+p, s), way(1n+p, t), {==}, {==}, {==}, {==}, h,
        g => f => e => way.one(p, s, t, B.u32.hi_zero.step(a, p, ha, g), B.u32.hi_zero.step(b, p, hb, f), e))

def way.apart.if(c: Bool, +a: U32, +b: U32, e: {same(Of(a), Of(b)) == c : Bool}, h: {U32.is_eq(a, b) == False{} : Bool}) -> {c == False{} : Bool}:
  match c:
    case False{}:
      {==}
    case True{}:
      K.ft({True{} == False{} : Bool}, Equal.trans(Bool, True{}, U32.is_eq(a, a), False{}, Equal.sym(Bool, U32.is_eq(a, a), True{}, Q.eq.same(a)),
        (%Equal.sym(U32, a, b, way.one(32n, a, b, small(a), small(b), e)) : {U32.is_eq(a, _) == False{} : Bool}; h)))

def way.apart(+a: U32, +b: U32, h: {U32.is_eq(a, b) == False{} : Bool}) -> {same(Of(a), Of(b)) == False{} : Bool}:
  way.apart.if(same(Of(a), Of(b)), a, b, {==}, h)

def at.of(-A: Data, t: T.Tree<A>, +k: U32, +z: A) -> {T.Tree.at(~A, ~z, t, k) == at(A, Of(k), t, z) : A}:
  at.is(A, 32n, t, k, z, small(k))

def set.of(-A: Data, t: T.Tree<A>, +k: U32, +x: A, +z: A) -> {T.Tree.set(~A, ~z, t, k, x) == set(A, Of(k), t, x, z) : T.Tree<A>}:
  put.is(A, 32n, t, k, x, z, small(k))

# The laws of a tree
# ------------------

# LAW: what was put at k is there
def tree.same(~A: Data, ~z: A, +t: T.Tree<A>, +k: U32, +x: A) -> {T.Tree.at(~A, ~z, T.Tree.set(~A, ~z, t, k, x), k) == x : A}:
  %Equal.sym(A, T.Tree.at(~A, ~z, T.Tree.set(~A, ~z, t, k, x), k), at(A, Of(k), T.Tree.set(~A, ~z, t, k, x), z), at.of(A, T.Tree.set(~A, ~z, t, k, x), k, z)) : {_ == x : A}
  %Equal.sym(T.Tree<A>, T.Tree.set(~A, ~z, t, k, x), set(A, Of(k), t, x, z), set.of(A, t, k, x, z)) : {at(A, Of(k), _, z) == x : A}
  set.same(A, Of(k), t, x, z)

# LAW: and any other number has what it had
def tree.other(~A: Data, ~z: A, +t: T.Tree<A>, +j: U32, +k: U32, +x: A, h: {U32.is_eq(j, k) == False{} : Bool}) -> {T.Tree.at(~A, ~z, T.Tree.set(~A, ~z, t, j, x), k) == T.Tree.at(~A, ~z, t, k) : A}:
  %Equal.sym(A, T.Tree.at(~A, ~z, T.Tree.set(~A, ~z, t, j, x), k), at(A, Of(k), T.Tree.set(~A, ~z, t, j, x), z), at.of(A, T.Tree.set(~A, ~z, t, j, x), k, z)) : {_ == T.Tree.at(~A, ~z, t, k) : A}
  %Equal.sym(A, T.Tree.at(~A, ~z, t, k), at(A, Of(k), t, z), at.of(A, t, k, z)) : {at(A, Of(k), T.Tree.set(~A, ~z, t, j, x), z) == _ : A}
  %Equal.sym(T.Tree<A>, T.Tree.set(~A, ~z, t, j, x), set(A, Of(j), t, x, z), set.of(A, t, j, x, z)) : {at(A, Of(k), _, z) == at(A, Of(k), t, z) : A}
  set.other(A, Of(j), Of(k), t, x, z, way.apart(j, k, h))

# LAW: the last one put at k is the one that counts
def tree.again(~A: Data, ~z: A, +t: T.Tree<A>, +k: U32, +x: A, +y: A) -> {T.Tree.set(~A, ~z, T.Tree.set(~A, ~z, t, k, x), k, y) == T.Tree.set(~A, ~z, t, k, y) : T.Tree<A>}:
  %Equal.sym(T.Tree<A>, T.Tree.set(~A, ~z, T.Tree.set(~A, ~z, t, k, x), k, y), set(A, Of(k), T.Tree.set(~A, ~z, t, k, x), y, z), set.of(A, T.Tree.set(~A, ~z, t, k, x), k, y, z)) : {_ == T.Tree.set(~A, ~z, t, k, y) : T.Tree<A>}
  %Equal.sym(T.Tree<A>, T.Tree.set(~A, ~z, t, k, x), set(A, Of(k), t, x, z), set.of(A, t, k, x, z)) : {set(A, Of(k), _, y, z) == T.Tree.set(~A, ~z, t, k, y) : T.Tree<A>}
  %Equal.sym(T.Tree<A>, T.Tree.set(~A, ~z, t, k, y), set(A, Of(k), t, y, z), set.of(A, t, k, y, z)) : {set(A, Of(k), set(A, Of(k), t, x, z), y, z) == _ : T.Tree<A>}
  set.again(A, Of(k), t, x, y, z)

# LAW: at two numbers, the order does not count
def tree.swap(~A: Data, ~z: A, +t: T.Tree<A>, +j: U32, +k: U32, +x: A, +y: A, h: {U32.is_eq(j, k) == False{} : Bool}) -> {T.Tree.set(~A, ~z, T.Tree.set(~A, ~z, t, j, x), k, y) == T.Tree.set(~A, ~z, T.Tree.set(~A, ~z, t, k, y), j, x) : T.Tree<A>}:
  %Equal.sym(T.Tree<A>, T.Tree.set(~A, ~z, T.Tree.set(~A, ~z, t, j, x), k, y), set(A, Of(k), T.Tree.set(~A, ~z, t, j, x), y, z), set.of(A, T.Tree.set(~A, ~z, t, j, x), k, y, z)) : {_ == T.Tree.set(~A, ~z, T.Tree.set(~A, ~z, t, k, y), j, x) : T.Tree<A>}
  %Equal.sym(T.Tree<A>, T.Tree.set(~A, ~z, T.Tree.set(~A, ~z, t, k, y), j, x), set(A, Of(j), T.Tree.set(~A, ~z, t, k, y), x, z), set.of(A, T.Tree.set(~A, ~z, t, k, y), j, x, z)) : {set(A, Of(k), T.Tree.set(~A, ~z, t, j, x), y, z) == _ : T.Tree<A>}
  %Equal.sym(T.Tree<A>, T.Tree.set(~A, ~z, t, j, x), set(A, Of(j), t, x, z), set.of(A, t, j, x, z)) : {set(A, Of(k), _, y, z) == set(A, Of(j), T.Tree.set(~A, ~z, t, k, y), x, z) : T.Tree<A>}
  %Equal.sym(T.Tree<A>, T.Tree.set(~A, ~z, t, k, y), set(A, Of(k), t, y, z), set.of(A, t, k, y, z)) : {set(A, Of(k), set(A, Of(j), t, x, z), y, z) == set(A, Of(j), _, x, z) : T.Tree<A>}
  set.swap(A, Of(j), Of(k), t, x, y, z, way.apart(j, k, h))

# The laws of a table
# -------------------

def get.same(~V: Data, +t: T.Tree<Maybe<&2, V>>, +k: U32, +v: V) -> {T.Tree.get(~V, T.Tree.add(~V, t, k, v), k) == Some{v} : Maybe<&2, V>}:
  tree.same(~Maybe<&2, V>, ~None{}, t, k, Some{v})

def get.other(~V: Data, +t: T.Tree<Maybe<&2, V>>, +j: U32, +k: U32, +v: V, h: {U32.is_eq(j, k) == False{} : Bool}) -> {T.Tree.get(~V, T.Tree.add(~V, t, j, v), k) == T.Tree.get(~V, t, k) : Maybe<&2, V>}:
  tree.other(~Maybe<&2, V>, ~None{}, t, j, k, Some{v}, h)

def add.swap(~V: Data, +t: T.Tree<Maybe<&2, V>>, +j: U32, +k: U32, +v: V, +w: V, h: {U32.is_eq(j, k) == False{} : Bool}) -> {T.Tree.add(~V, T.Tree.add(~V, t, j, v), k, w) == T.Tree.add(~V, T.Tree.add(~V, t, k, w), j, v) : T.Tree<Maybe<&2, V>>}:
  tree.swap(~Maybe<&2, V>, ~None{}, t, j, k, Some{v}, Some{w}, h)

def add.again(~V: Data, +t: T.Tree<Maybe<&2, V>>, +k: U32, +v: V, +w: V) -> {T.Tree.add(~V, T.Tree.add(~V, t, k, v), k, w) == T.Tree.add(~V, t, k, w) : T.Tree<Maybe<&2, V>>}:
  tree.again(~Maybe<&2, V>, ~None{}, t, k, Some{v}, Some{w})

def drop.same(~V: Data, +t: T.Tree<Maybe<&2, V>>, +k: U32) -> {T.Tree.get(~V, T.Tree.drop(~V, t, k), k) == None{} : Maybe<&2, V>}:
  tree.same(~Maybe<&2, V>, ~None{}, t, k, None{})

def drop.other(~V: Data, +t: T.Tree<Maybe<&2, V>>, +j: U32, +k: U32, h: {U32.is_eq(j, k) == False{} : Bool}) -> {T.Tree.get(~V, T.Tree.drop(~V, t, j), k) == T.Tree.get(~V, t, k) : Maybe<&2, V>}:
  tree.other(~Maybe<&2, V>, ~None{}, t, j, k, None{}, h)
