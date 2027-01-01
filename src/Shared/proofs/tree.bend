import Base
import ../path.bend as Pa
import ../tree.bend as T
import ./kit.bend as K
import ./numop.bend as Q
import ./tree_key.bend as B
import ./nums.bend as Nu

# Trees
# =====
#
# Each law is proven once, on Shared/path.bend paths. A walk by some kind of
# number is then the walk by its path.

def at(-A: Data, w: Pa.Path, t: T.Tree<A>, z: A) -> A:
  match w t:
    case _ T.Tree.none{}: z
    case Pa.Path.here{} T.Tree.node{x, _, _}: x
    case Pa.Path.lo{r} T.Tree.node{_, lo, _}: at(A, r, lo, z)
    case Pa.Path.hi{r} T.Tree.node{_, _, hi}: at(A, r, hi, z)

def set(-A: Data, w: Pa.Path, t: T.Tree<A>, x: A, +z: A) -> T.Tree<A>:
  match w t:
    case Pa.Path.here{} T.Tree.none{}: T.Tree.node{x, T.Tree.none{}, T.Tree.none{}}
    case Pa.Path.here{} T.Tree.node{_, lo, hi}: T.Tree.node{x, lo, hi}
    case Pa.Path.lo{r} T.Tree.none{}: T.Tree.node{z, set(A, r, T.Tree.none{}, x, z), T.Tree.none{}}
    case Pa.Path.hi{r} T.Tree.none{}: T.Tree.node{z, T.Tree.none{}, set(A, r, T.Tree.none{}, x, z)}
    case Pa.Path.lo{r} T.Tree.node{y, lo, hi}: T.Tree.node{y, set(A, r, lo, x, z), hi}
    case Pa.Path.hi{r} T.Tree.node{y, lo, hi}: T.Tree.node{y, lo, set(A, r, hi, x, z)}

# LAW: what was put is there
def set.same(-A: Data, w: Pa.Path, t: T.Tree<A>, -x: A, +z: A) -> {at(A, w, set(A, w, t, x, z), z) == x : A}:
  match w t:
    case Pa.Path.here{} T.Tree.none{}: {==}
    case Pa.Path.here{} T.Tree.node{_, _, _}: {==}
    case Pa.Path.lo{r} T.Tree.none{}: set.same(A, r, T.Tree.none{}, x, z)
    case Pa.Path.hi{r} T.Tree.none{}: set.same(A, r, T.Tree.none{}, x, z)
    case Pa.Path.lo{r} T.Tree.node{_, lo, _}: set.same(A, r, lo, x, z)
    case Pa.Path.hi{r} T.Tree.node{_, _, hi}: set.same(A, r, hi, x, z)

def at.none(-A: Data, w: Pa.Path, -z: A) -> {at(A, w, T.Tree.none{}, z) == z : A}:
  match w:
    case Pa.Path.here{}: {==}
    case Pa.Path.lo{_}: {==}
    case Pa.Path.hi{_}: {==}

# LAW: and nothing else changed
def set.other(-A: Data, v: Pa.Path, w: Pa.Path, t: T.Tree<A>, -x: A, +z: A, h: {Pa.Path.is_eq(v, w) == False{} : Bool}) -> {at(A, w, set(A, v, t, x, z), z) == at(A, w, t, z) : A}:
  match v w t:
    case Pa.Path.here{} Pa.Path.here{} t0: K.ft({at(A, Pa.Path.here{}, set(A, Pa.Path.here{}, t0, x, z), z) == at(A, Pa.Path.here{}, t0, z) : A}, h)
    case Pa.Path.here{} Pa.Path.lo{s} T.Tree.none{}: at.none(A, s, z)
    case Pa.Path.here{} Pa.Path.hi{s} T.Tree.none{}: at.none(A, s, z)
    case Pa.Path.here{} Pa.Path.lo{_} T.Tree.node{_, _, _}: {==}
    case Pa.Path.here{} Pa.Path.hi{_} T.Tree.node{_, _, _}: {==}
    case Pa.Path.lo{_} Pa.Path.here{} T.Tree.none{}: {==}
    case Pa.Path.hi{_} Pa.Path.here{} T.Tree.none{}: {==}
    case Pa.Path.lo{_} Pa.Path.here{} T.Tree.node{_, _, _}: {==}
    case Pa.Path.hi{_} Pa.Path.here{} T.Tree.node{_, _, _}: {==}
    case Pa.Path.lo{_} Pa.Path.hi{s} T.Tree.none{}: at.none(A, s, z)
    case Pa.Path.hi{_} Pa.Path.lo{s} T.Tree.none{}: at.none(A, s, z)
    case Pa.Path.lo{_} Pa.Path.hi{_} T.Tree.node{_, _, _}: {==}
    case Pa.Path.hi{_} Pa.Path.lo{_} T.Tree.node{_, _, _}: {==}
    case Pa.Path.lo{r} Pa.Path.lo{+s} T.Tree.none{}:
      %at.none(A, s, z) : {at(A, s, set(A, r, T.Tree.none{}, x, z), z) == _ : A}
      set.other(A, r, s, T.Tree.none{}, x, z, h)
    case Pa.Path.hi{r} Pa.Path.hi{+s} T.Tree.none{}:
      %at.none(A, s, z) : {at(A, s, set(A, r, T.Tree.none{}, x, z), z) == _ : A}
      set.other(A, r, s, T.Tree.none{}, x, z, h)
    case Pa.Path.lo{r} Pa.Path.lo{s} T.Tree.node{_, lo, _}: set.other(A, r, s, lo, x, z, h)
    case Pa.Path.hi{r} Pa.Path.hi{s} T.Tree.node{_, _, hi}: set.other(A, r, s, hi, x, z, h)

# LAW: the last one put is the one that counts
def set.again(-A: Data, w: Pa.Path, t: T.Tree<A>, -x: A, -y: A, +z: A) -> {set(A, w, set(A, w, t, x, z), y, z) == set(A, w, t, y, z) : T.Tree<A>}:
  match w t:
    case Pa.Path.here{} T.Tree.none{}: {==}
    case Pa.Path.here{} T.Tree.node{_, _, _}: {==}
    case Pa.Path.lo{+r} T.Tree.none{}:
      %set.again(A, r, T.Tree.none{}, x, y, z) : {T.Tree.node{z, set(A, r, set(A, r, T.Tree.none{}, x, z), y, z), T.Tree.none{}} == T.Tree.node{z, _, T.Tree.none{}} : T.Tree<A>}
      {==}
    case Pa.Path.hi{+r} T.Tree.none{}:
      %set.again(A, r, T.Tree.none{}, x, y, z) : {T.Tree.node{z, T.Tree.none{}, set(A, r, set(A, r, T.Tree.none{}, x, z), y, z)} == T.Tree.node{z, T.Tree.none{}, _} : T.Tree<A>}
      {==}
    case Pa.Path.lo{+r} T.Tree.node{+q, +lo, +hi}:
      %set.again(A, r, lo, x, y, z) : {T.Tree.node{q, set(A, r, set(A, r, lo, x, z), y, z), hi} == T.Tree.node{q, _, hi} : T.Tree<A>}
      {==}
    case Pa.Path.hi{+r} T.Tree.node{+q, +lo, +hi}:
      %set.again(A, r, hi, x, y, z) : {T.Tree.node{q, lo, set(A, r, set(A, r, hi, x, z), y, z)} == T.Tree.node{q, lo, _} : T.Tree<A>}
      {==}

# LAW: at two paths, the order does not count
def set.swap(-A: Data, v: Pa.Path, w: Pa.Path, t: T.Tree<A>, -x: A, -y: A, +z: A, h: {Pa.Path.is_eq(v, w) == False{} : Bool}) -> {set(A, w, set(A, v, t, x, z), y, z) == set(A, v, set(A, w, t, y, z), x, z) : T.Tree<A>}:
  match v w t:
    case Pa.Path.here{} Pa.Path.here{} t0: K.ft({set(A, Pa.Path.here{}, set(A, Pa.Path.here{}, t0, x, z), y, z) == set(A, Pa.Path.here{}, set(A, Pa.Path.here{}, t0, y, z), x, z) : T.Tree<A>}, h)
    case Pa.Path.here{} Pa.Path.lo{_} T.Tree.none{}: {==}
    case Pa.Path.here{} Pa.Path.lo{_} T.Tree.node{_, _, _}: {==}
    case Pa.Path.here{} Pa.Path.hi{_} T.Tree.none{}: {==}
    case Pa.Path.here{} Pa.Path.hi{_} T.Tree.node{_, _, _}: {==}
    case Pa.Path.lo{_} Pa.Path.here{} T.Tree.none{}: {==}
    case Pa.Path.lo{_} Pa.Path.here{} T.Tree.node{_, _, _}: {==}
    case Pa.Path.lo{_} Pa.Path.hi{_} T.Tree.none{}: {==}
    case Pa.Path.lo{_} Pa.Path.hi{_} T.Tree.node{_, _, _}: {==}
    case Pa.Path.hi{_} Pa.Path.here{} T.Tree.none{}: {==}
    case Pa.Path.hi{_} Pa.Path.here{} T.Tree.node{_, _, _}: {==}
    case Pa.Path.hi{_} Pa.Path.lo{_} T.Tree.none{}: {==}
    case Pa.Path.hi{_} Pa.Path.lo{_} T.Tree.node{_, _, _}: {==}
    case Pa.Path.lo{+r} Pa.Path.lo{+s} T.Tree.none{}:
      %set.swap(A, r, s, T.Tree.none{}, x, y, z, h) : {T.Tree.node{z, set(A, s, set(A, r, T.Tree.none{}, x, z), y, z), T.Tree.none{}} == T.Tree.node{z, _, T.Tree.none{}} : T.Tree<A>}
      {==}
    case Pa.Path.lo{+r} Pa.Path.lo{+s} T.Tree.node{+q, +lo, +hi}:
      %set.swap(A, r, s, lo, x, y, z, h) : {T.Tree.node{q, set(A, s, set(A, r, lo, x, z), y, z), hi} == T.Tree.node{q, _, hi} : T.Tree<A>}
      {==}
    case Pa.Path.hi{+r} Pa.Path.hi{+s} T.Tree.none{}:
      %set.swap(A, r, s, T.Tree.none{}, x, y, z, h) : {T.Tree.node{z, T.Tree.none{}, set(A, s, set(A, r, T.Tree.none{}, x, z), y, z)} == T.Tree.node{z, T.Tree.none{}, _} : T.Tree<A>}
      {==}
    case Pa.Path.hi{+r} Pa.Path.hi{+s} T.Tree.node{+q, +lo, +hi}:
      %set.swap(A, r, s, hi, x, y, z, h) : {T.Tree.node{q, lo, set(A, s, set(A, r, hi, x, z), y, z)} == T.Tree.node{q, lo, _} : T.Tree<A>}
      {==}

# Numbers of 32 bits
# ------------------

def way.if(zero: Bool, odd: Bool, rest: Pa.Path) -> Pa.Path:
  match zero odd:
    case True{} _: Pa.Path.here{}
    case False{} False{}: Pa.Path.lo{rest}
    case False{} True{}: Pa.Path.hi{rest}

# n: more than the bits of k
def way(n: Nat, +k: U32) -> Pa.Path:
  match n:
    case 0n: Pa.Path.here{}
    case 1n+m: way.if(U32.is_zero(k), T.Key.is_odd(U32.sub(k, 1)), way(m, U32.shr(U32.sub(k, 1))))

def zero.no(-G: Type, +k: U32, hb: {B.u32.hi_zero(0n, k) == True{} : Bool}, g: {U32.is_zero(k) == False{} : Bool}) -> G:
  K.ff(G, Equal.trans(Bool, False{}, U32.is_zero(k), True{}, Equal.sym(Bool, U32.is_zero(k), False{}, g), B.u32.hi_zero.zero(k, hb)))

def at.is.if(~A: Data, ~z: A, zero: Bool, odd: Bool, w: Pa.Path, -x: A, lo: T.Tree<A>, hi: T.Tree<A>, +s: U32,
  ih: {zero == False{} : Bool} -> @+t: T.Tree<A> -> {T.Tree.at(~A, ~z, t, s) == at(A, w, t, z) : A})
  -> {T.Tree.if(A, zero, odd, u => x, u => T.Tree.at(~A, ~z, lo, s), u => T.Tree.at(~A, ~z, hi, s)) == at(A, way.if(zero, odd, w), T.Tree.node{x, lo, hi}, z) : A}:
  match zero odd:
    case True{} _:
      {==}
    case False{} True{}:
      ih({==}, hi)
    case False{} False{}:
      ih({==}, lo)

# FACT: the walk by k is the one by its path
def at.is(~A: Data, ~z: A, d: Nat, t: T.Tree<A>, +k: U32, +hb: {B.u32.hi_zero(d, k) == True{} : Bool}) -> {T.Tree.at(~A, ~z, t, k) == at(A, way(1n+d, k), t, z) : A}:
  match d t:
    case +d0 T.Tree.none{}:
      Equal.sym(A, at(A, way(1n+d0, k), T.Tree.none{}, z), z, at.none(A, way(1n+d0, k), z))
    case 0n T.Tree.node{x, lo, hi}:
      +s = U32.shr(U32.sub(k, 1))
      at.is.if(~A, ~z, U32.is_zero(k), T.Key.is_odd(U32.sub(k, 1)), Pa.Path.here{}, x, lo, hi, s, g => +t0 => zero.no({T.Tree.at(~A, ~z, t0, s) == at(A, Pa.Path.here{}, t0, z) : A}, k, hb, g))
    case 1n++p T.Tree.node{x, lo, hi}:
      +s = U32.shr(U32.sub(k, 1))
      at.is.if(~A, ~z, U32.is_zero(k), T.Key.is_odd(U32.sub(k, 1)), way(1n+p, s), x, lo, hi, s, g => +t0 => at.is(~A, ~z, p, t0, s, B.u32.hi_zero.step(k, p, hb, g)))

def put.none.if(~A: Data, ~z: A, zero: Bool, odd: Bool, +m: Nat, +w: Pa.Path, +s: U32, +x: A,
  ih: {zero == False{} : Bool} -> @+t: T.Tree<A> -> {T.Tree.put(~A, ~z, m, t, s, x) == set(A, w, t, x, z) : T.Tree<A>})
  -> {T.Tree.if(T.Tree<A>, zero, odd, u => T.Tree.node{x, T.Tree.none{}, T.Tree.none{}}, u => T.Tree.node{z, T.Tree.put(~A, ~z, m, T.Tree.none{}, s, x), T.Tree.none{}}, u => T.Tree.node{z, T.Tree.none{}, T.Tree.put(~A, ~z, m, T.Tree.none{}, s, x)}) == set(A, way.if(zero, odd, w), T.Tree.none{}, x, z) : T.Tree<A>}:
  match zero odd:
    case True{} _:
      {==}
    case False{} True{}:
      Equal.cong(T.Tree<A>, T.Tree<A>, u => T.Tree.node{z, T.Tree.none{}, u}, T.Tree.put(~A, ~z, m, T.Tree.none{}, s, x), set(A, w, T.Tree.none{}, x, z), ih({==}, T.Tree.none{}))
    case False{} False{}:
      Equal.cong(T.Tree<A>, T.Tree<A>, u => T.Tree.node{z, u, T.Tree.none{}}, T.Tree.put(~A, ~z, m, T.Tree.none{}, s, x), set(A, w, T.Tree.none{}, x, z), ih({==}, T.Tree.none{}))

def put.node.if(~A: Data, ~z: A, zero: Bool, odd: Bool, +m: Nat, +w: Pa.Path, +s: U32, +q: A, +lo: T.Tree<A>, +hi: T.Tree<A>, +x: A,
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
def put.is(~A: Data, ~z: A, d: Nat, t: T.Tree<A>, +k: U32, +x: A, +hb: {B.u32.hi_zero(d, k) == True{} : Bool}) -> {T.Tree.put(~A, ~z, 1n+d, t, k, x) == set(A, way(1n+d, k), t, x, z) : T.Tree<A>}:
  match d t:
    case 0n T.Tree.none{}:
      +s = U32.shr(U32.sub(k, 1))
      put.none.if(~A, ~z, U32.is_zero(k), T.Key.is_odd(U32.sub(k, 1)), 0n, Pa.Path.here{}, s, x, g => +t0 => zero.no({t0 == set(A, Pa.Path.here{}, t0, x, z) : T.Tree<A>}, k, hb, g))
    case 0n T.Tree.node{q, lo, hi}:
      +s = U32.shr(U32.sub(k, 1))
      put.node.if(~A, ~z, U32.is_zero(k), T.Key.is_odd(U32.sub(k, 1)), 0n, Pa.Path.here{}, s, q, lo, hi, x, g => +t0 => zero.no({t0 == set(A, Pa.Path.here{}, t0, x, z) : T.Tree<A>}, k, hb, g))
    case 1n++p T.Tree.none{}:
      +s = U32.shr(U32.sub(k, 1))
      put.none.if(~A, ~z, U32.is_zero(k), T.Key.is_odd(U32.sub(k, 1)), 1n+p, way(1n+p, s), s, x, g => +t0 => put.is(~A, ~z, p, t0, s, x, B.u32.hi_zero.step(k, p, hb, g)))
    case 1n++p T.Tree.node{q, lo, hi}:
      +s = U32.shr(U32.sub(k, 1))
      put.node.if(~A, ~z, U32.is_zero(k), T.Key.is_odd(U32.sub(k, 1)), 1n+p, way(1n+p, s), s, q, lo, hi, x, g => +t0 => put.is(~A, ~z, p, t0, s, x, B.u32.hi_zero.step(k, p, hb, g)))

def small(k: U32) -> {B.u32.hi_zero(Nu.n32(), k) == True{} : Bool}:
  match k:
    case U32{w}: B.hi_zero.all(Nu.n32(), w)

# FACT: two numbers with one path are one number
def way.one.if(z: Bool, o: Bool, y: Bool, q: Bool, +a: U32, +b: U32, v: Pa.Path, w: Pa.Path,
  +ez: {U32.is_zero(a) == z : Bool}, +eo: {T.Key.is_odd(U32.sub(a, 1)) == o : Bool}, +ey: {U32.is_zero(b) == y : Bool}, +eq: {T.Key.is_odd(U32.sub(b, 1)) == q : Bool},
  h: {Pa.Path.is_eq(way.if(z, o, v), way.if(y, q, w)) == True{} : Bool},
  ih: {U32.is_zero(a) == False{} : Bool} -> {U32.is_zero(b) == False{} : Bool} -> {Pa.Path.is_eq(v, w) == True{} : Bool} -> {U32.shr(U32.sub(a, 1)) == U32.shr(U32.sub(b, 1)) : U32}) -> {a == b : U32}:
  match z o y q:
    case True{} _ True{} _: Equal.trans(U32, a, 0, b, Q.eq.of(a, 0, ez), Equal.sym(U32, b, 0, Q.eq.of(b, 0, ey)))
    case False{} True{} False{} True{}: B.u32.sub_inj(a, b, B.u32.bits_inj(U32.sub(a, 1), U32.sub(b, 1), Equal.trans(Bool, T.Key.is_odd(U32.sub(a, 1)), True{}, T.Key.is_odd(U32.sub(b, 1)), eo, Equal.sym(Bool, T.Key.is_odd(U32.sub(b, 1)), True{}, eq)), ih(ez, ey, h)))
    case False{} False{} False{} False{}: B.u32.sub_inj(a, b, B.u32.bits_inj(U32.sub(a, 1), U32.sub(b, 1), Equal.trans(Bool, T.Key.is_odd(U32.sub(a, 1)), False{}, T.Key.is_odd(U32.sub(b, 1)), eo, Equal.sym(Bool, T.Key.is_odd(U32.sub(b, 1)), False{}, eq)), ih(ez, ey, h)))
    case True{} _ False{} True{}: K.ff({a == b : U32}, h)
    case True{} _ False{} False{}: K.ff({a == b : U32}, h)
    case False{} True{} True{} _: K.ff({a == b : U32}, h)
    case False{} False{} True{} _: K.ff({a == b : U32}, h)
    case False{} True{} False{} False{}: K.ff({a == b : U32}, h)
    case False{} False{} False{} True{}: K.ff({a == b : U32}, h)

def way.one(d: Nat, +a: U32, +b: U32, +ha: {B.u32.hi_zero(d, a) == True{} : Bool}, +hb: {B.u32.hi_zero(d, b) == True{} : Bool}, h: {Pa.Path.is_eq(way(1n+d, a), way(1n+d, b)) == True{} : Bool}) -> {a == b : U32}:
  match d:
    case 0n: Equal.trans(U32, a, 0, b, Q.eq.of(a, 0, B.u32.hi_zero.zero(a, ha)), Equal.sym(U32, b, 0, Q.eq.of(b, 0, B.u32.hi_zero.zero(b, hb))))
    case 1n++p:
      +s = U32.shr(U32.sub(a, 1))
      +t = U32.shr(U32.sub(b, 1))
      way.one.if(U32.is_zero(a), T.Key.is_odd(U32.sub(a, 1)), U32.is_zero(b), T.Key.is_odd(U32.sub(b, 1)), a, b, way(1n+p, s), way(1n+p, t), {==}, {==}, {==}, {==}, h,
        g => f => e => way.one(p, s, t, B.u32.hi_zero.step(a, p, ha, g), B.u32.hi_zero.step(b, p, hb, f), e))

# Keep way(33n, k) visible on both sides. Expanding a path alias during conversion
# forces the checker through all 33 steps for each new table type.
def way.apart.if(c: Bool, +a: U32, +b: U32, e: {Pa.Path.is_eq(way(Nu.n33(), a), way(Nu.n33(), b)) == c : Bool}, h: {U32.is_eq(a, b) == False{} : Bool}) -> {c == False{} : Bool}:
  match c:
    case False{}: {==}
    case True{}:
      K.ft({True{} == False{} : Bool}, Equal.trans(Bool, True{}, U32.is_eq(a, a), False{}, Equal.sym(Bool, U32.is_eq(a, a), True{}, Q.eq.same(a)),
        (%Equal.sym(U32, a, b, way.one(Nu.n32(), a, b, small(a), small(b), e)) : {U32.is_eq(a, _) == False{} : Bool}; h)))

def way.apart(+a: U32, +b: U32, h: {U32.is_eq(a, b) == False{} : Bool}) -> {Pa.Path.is_eq(way(Nu.n33(), a), way(Nu.n33(), b)) == False{} : Bool}:
  way.apart.if(Pa.Path.is_eq(way(Nu.n33(), a), way(Nu.n33(), b)), a, b, {==}, h)

def at.of(~A: Data, ~z: A, t: T.Tree<A>, +k: U32) -> {T.Tree.at(~A, ~z, t, k) == at(A, way(Nu.n33(), k), t, z) : A}:
  at.is(~A, ~z, Nu.n32(), t, k, small(k))

# Expose the single set-to-put step before applying the recursive proof.
def set.of(~A: Data, ~z: A, t: T.Tree<A>, +k: U32, +x: A) -> {T.Tree.set(~A, ~z, t, k, x) == set(A, way(Nu.n33(), k), t, x, z) : T.Tree<A>}:
  Equal.trans(T.Tree<A>, T.Tree.set(~A, ~z, t, k, x), T.Tree.put(~A, ~z, Nu.n33(), t, k, x),
    set(A, way(Nu.n33(), k), t, x, z), {==}, put.is(~A, ~z, Nu.n32(), t, k, x, small(k)))

# The laws of a tree
# ------------------

# LAW: what was put at k is there
def tree.same(~A: Data, ~z: A, +t: T.Tree<A>, +k: U32, +x: A) -> {T.Tree.at(~A, ~z, T.Tree.set(~A, ~z, t, k, x), k) == x : A}:
  %Equal.sym(A, T.Tree.at(~A, ~z, T.Tree.set(~A, ~z, t, k, x), k), at(A, way(Nu.n33(), k), T.Tree.set(~A, ~z, t, k, x), z), at.of(~A, ~z, T.Tree.set(~A, ~z, t, k, x), k)) : {_ == x : A}
  %Equal.sym(T.Tree<A>, T.Tree.set(~A, ~z, t, k, x), set(A, way(Nu.n33(), k), t, x, z), set.of(~A, ~z, t, k, x)) : {at(A, way(Nu.n33(), k), _, z) == x : A}
  set.same(A, way(Nu.n33(), k), t, x, z)

# LAW: and any other number has what it had
def tree.other(~A: Data, ~z: A, +t: T.Tree<A>, +j: U32, +k: U32, +x: A, h: {U32.is_eq(j, k) == False{} : Bool}) -> {T.Tree.at(~A, ~z, T.Tree.set(~A, ~z, t, j, x), k) == T.Tree.at(~A, ~z, t, k) : A}:
  %Equal.sym(A, T.Tree.at(~A, ~z, T.Tree.set(~A, ~z, t, j, x), k), at(A, way(Nu.n33(), k), T.Tree.set(~A, ~z, t, j, x), z), at.of(~A, ~z, T.Tree.set(~A, ~z, t, j, x), k)) : {_ == T.Tree.at(~A, ~z, t, k) : A}
  %Equal.sym(A, T.Tree.at(~A, ~z, t, k), at(A, way(Nu.n33(), k), t, z), at.of(~A, ~z, t, k)) : {at(A, way(Nu.n33(), k), T.Tree.set(~A, ~z, t, j, x), z) == _ : A}
  %Equal.sym(T.Tree<A>, T.Tree.set(~A, ~z, t, j, x), set(A, way(Nu.n33(), j), t, x, z), set.of(~A, ~z, t, j, x)) : {at(A, way(Nu.n33(), k), _, z) == at(A, way(Nu.n33(), k), t, z) : A}
  set.other(A, way(Nu.n33(), j), way(Nu.n33(), k), t, x, z, way.apart(j, k, h))

# LAW: the last one put at k is the one that counts
def tree.again(~A: Data, ~z: A, +t: T.Tree<A>, +k: U32, +x: A, +y: A) -> {T.Tree.set(~A, ~z, T.Tree.set(~A, ~z, t, k, x), k, y) == T.Tree.set(~A, ~z, t, k, y) : T.Tree<A>}:
  %Equal.sym(T.Tree<A>, T.Tree.set(~A, ~z, T.Tree.set(~A, ~z, t, k, x), k, y), set(A, way(Nu.n33(), k), T.Tree.set(~A, ~z, t, k, x), y, z), set.of(~A, ~z, T.Tree.set(~A, ~z, t, k, x), k, y)) : {_ == T.Tree.set(~A, ~z, t, k, y) : T.Tree<A>}
  %Equal.sym(T.Tree<A>, T.Tree.set(~A, ~z, t, k, x), set(A, way(Nu.n33(), k), t, x, z), set.of(~A, ~z, t, k, x)) : {set(A, way(Nu.n33(), k), _, y, z) == T.Tree.set(~A, ~z, t, k, y) : T.Tree<A>}
  %Equal.sym(T.Tree<A>, T.Tree.set(~A, ~z, t, k, y), set(A, way(Nu.n33(), k), t, y, z), set.of(~A, ~z, t, k, y)) : {set(A, way(Nu.n33(), k), set(A, way(Nu.n33(), k), t, x, z), y, z) == _ : T.Tree<A>}
  set.again(A, way(Nu.n33(), k), t, x, y, z)

# LAW: at two numbers, the order does not count
def tree.swap(~A: Data, ~z: A, +t: T.Tree<A>, +j: U32, +k: U32, +x: A, +y: A, h: {U32.is_eq(j, k) == False{} : Bool}) -> {T.Tree.set(~A, ~z, T.Tree.set(~A, ~z, t, j, x), k, y) == T.Tree.set(~A, ~z, T.Tree.set(~A, ~z, t, k, y), j, x) : T.Tree<A>}:
  %Equal.sym(T.Tree<A>, T.Tree.set(~A, ~z, T.Tree.set(~A, ~z, t, j, x), k, y), set(A, way(Nu.n33(), k), T.Tree.set(~A, ~z, t, j, x), y, z), set.of(~A, ~z, T.Tree.set(~A, ~z, t, j, x), k, y)) : {_ == T.Tree.set(~A, ~z, T.Tree.set(~A, ~z, t, k, y), j, x) : T.Tree<A>}
  %Equal.sym(T.Tree<A>, T.Tree.set(~A, ~z, T.Tree.set(~A, ~z, t, k, y), j, x), set(A, way(Nu.n33(), j), T.Tree.set(~A, ~z, t, k, y), x, z), set.of(~A, ~z, T.Tree.set(~A, ~z, t, k, y), j, x)) : {set(A, way(Nu.n33(), k), T.Tree.set(~A, ~z, t, j, x), y, z) == _ : T.Tree<A>}
  %Equal.sym(T.Tree<A>, T.Tree.set(~A, ~z, t, j, x), set(A, way(Nu.n33(), j), t, x, z), set.of(~A, ~z, t, j, x)) : {set(A, way(Nu.n33(), k), _, y, z) == set(A, way(Nu.n33(), j), T.Tree.set(~A, ~z, t, k, y), x, z) : T.Tree<A>}
  %Equal.sym(T.Tree<A>, T.Tree.set(~A, ~z, t, k, y), set(A, way(Nu.n33(), k), t, y, z), set.of(~A, ~z, t, k, y)) : {set(A, way(Nu.n33(), k), set(A, way(Nu.n33(), j), t, x, z), y, z) == set(A, way(Nu.n33(), j), _, x, z) : T.Tree<A>}
  set.swap(A, way(Nu.n33(), j), way(Nu.n33(), k), t, x, y, z, way.apart(j, k, h))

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

# Tables that get smaller again
# -----------------------------

def MV(-V: Data) -> Data:
  Maybe<&2, V>

def cut(-V: Data, w: Pa.Path, t: T.Tree<Maybe<&2, V>>) -> T.Tree<Maybe<&2, V>>:
  match w t:
    case _ T.Tree.none{}: T.Tree.none{}
    case Pa.Path.here{} T.Tree.node{_, lo, hi}: T.Tree.join(V, None{}, lo, hi)
    case Pa.Path.lo{r} T.Tree.node{x, lo, hi}: T.Tree.join(V, x, cut(V, r, lo), hi)
    case Pa.Path.hi{r} T.Tree.node{x, lo, hi}: T.Tree.join(V, x, lo, cut(V, r, hi))

# an empty branch that is gone holds what it held
def join.at(-V: Data, w: Pa.Path, x: Maybe<&2, V>, lo: T.Tree<Maybe<&2, V>>, hi: T.Tree<Maybe<&2, V>>) ->
  {at(MV(V), w, T.Tree.join(V, x, lo, hi), None{}) == at(MV(V), w, T.Tree.node{x, lo, hi}, None{}) : Maybe<&2, V>}:
  match w x lo hi:
    case Pa.Path.here{} None{} T.Tree.none{} T.Tree.none{}: {==}
    case Pa.Path.lo{s} None{} T.Tree.none{} T.Tree.none{}: Equal.sym(MV(V), at(MV(V), s, T.Tree.none{}, None{}), None{}, at.none(MV(V), s, None{}))
    case Pa.Path.hi{s} None{} T.Tree.none{} T.Tree.none{}: Equal.sym(MV(V), at(MV(V), s, T.Tree.none{}, None{}), None{}, at.none(MV(V), s, None{}))
    case _ None{} T.Tree.none{} T.Tree.node{_, _, _}: {==}
    case _ None{} T.Tree.node{_, _, _} _: {==}
    case _ Some{_} _ _: {==}

def cut.same(-V: Data, w: Pa.Path, t: T.Tree<Maybe<&2, V>>) -> {at(MV(V), w, cut(V, w, t), None{}) == None{} : Maybe<&2, V>}:
  match w t:
    case +w0 T.Tree.none{}: at.none(MV(V), w0, None{})
    case Pa.Path.here{} T.Tree.node{_, +lo, +hi}: join.at(V, Pa.Path.here{}, None{}, lo, hi)
    case Pa.Path.lo{+r} T.Tree.node{+x, +lo, +hi}:
      Equal.trans(MV(V), at(MV(V), Pa.Path.lo{r}, T.Tree.join(V, x, cut(V, r, lo), hi), None{}), at(MV(V), r, cut(V, r, lo), None{}), None{}, join.at(V, Pa.Path.lo{r}, x, cut(V, r, lo), hi), cut.same(V, r, lo))
    case Pa.Path.hi{+r} T.Tree.node{+x, +lo, +hi}:
      Equal.trans(MV(V), at(MV(V), Pa.Path.hi{r}, T.Tree.join(V, x, lo, cut(V, r, hi)), None{}), at(MV(V), r, cut(V, r, hi), None{}), None{}, join.at(V, Pa.Path.hi{r}, x, lo, cut(V, r, hi)), cut.same(V, r, hi))

def cut.other(-V: Data, v: Pa.Path, w: Pa.Path, t: T.Tree<Maybe<&2, V>>, h: {Pa.Path.is_eq(v, w) == False{} : Bool}) -> {at(MV(V), w, cut(V, v, t), None{}) == at(MV(V), w, t, None{}) : Maybe<&2, V>}:
  match v w t:
    case _ _ T.Tree.none{}: {==}
    case Pa.Path.here{} Pa.Path.here{} T.Tree.node{x, lo, hi}: K.ft({at(MV(V), Pa.Path.here{}, T.Tree.join(V, None{}, lo, hi), None{}) == x : Maybe<&2, V>}, h)
    case Pa.Path.here{} Pa.Path.lo{+s} T.Tree.node{_, +lo, +hi}: join.at(V, Pa.Path.lo{s}, None{}, lo, hi)
    case Pa.Path.here{} Pa.Path.hi{+s} T.Tree.node{_, +lo, +hi}: join.at(V, Pa.Path.hi{s}, None{}, lo, hi)
    case Pa.Path.lo{+r} Pa.Path.here{} T.Tree.node{+x, +lo, +hi}: join.at(V, Pa.Path.here{}, x, cut(V, r, lo), hi)
    case Pa.Path.hi{+r} Pa.Path.here{} T.Tree.node{+x, +lo, +hi}: join.at(V, Pa.Path.here{}, x, lo, cut(V, r, hi))
    case Pa.Path.lo{+r} Pa.Path.hi{+s} T.Tree.node{+x, +lo, +hi}: join.at(V, Pa.Path.hi{s}, x, cut(V, r, lo), hi)
    case Pa.Path.hi{+r} Pa.Path.lo{+s} T.Tree.node{+x, +lo, +hi}: join.at(V, Pa.Path.lo{s}, x, lo, cut(V, r, hi))
    case Pa.Path.lo{+r} Pa.Path.lo{+s} T.Tree.node{+x, +lo, +hi}:
      Equal.trans(MV(V), at(MV(V), Pa.Path.lo{s}, T.Tree.join(V, x, cut(V, r, lo), hi), None{}), at(MV(V), s, cut(V, r, lo), None{}), at(MV(V), s, lo, None{}), join.at(V, Pa.Path.lo{s}, x, cut(V, r, lo), hi), cut.other(V, r, s, lo, h))
    case Pa.Path.hi{+r} Pa.Path.hi{+s} T.Tree.node{+x, +lo, +hi}:
      Equal.trans(MV(V), at(MV(V), Pa.Path.hi{s}, T.Tree.join(V, x, lo, cut(V, r, hi)), None{}), at(MV(V), s, cut(V, r, hi), None{}), at(MV(V), s, hi, None{}), join.at(V, Pa.Path.hi{s}, x, lo, cut(V, r, hi)), cut.other(V, r, s, hi, h))

def del.is.if(~V: Data, zero: Bool, odd: Bool, +w: Pa.Path, +x: Maybe<&2, V>, +lo: T.Tree<Maybe<&2, V>>, +hi: T.Tree<Maybe<&2, V>>, +s: U32,
  ih: {zero == False{} : Bool} -> @+t: T.Tree<Maybe<&2, V>> -> {T.Tree.del(~V, t, s) == cut(V, w, t) : T.Tree<Maybe<&2, V>>}) ->
  {T.Tree.if(T.Tree<Maybe<&2, V>>, zero, odd, u => T.Tree.join(V, None{}, lo, hi), u => T.Tree.join(V, x, T.Tree.del(~V, lo, s), hi), u => T.Tree.join(V, x, lo, T.Tree.del(~V, hi, s))) ==
    cut(V, way.if(zero, odd, w), T.Tree.node{x, lo, hi}) : T.Tree<Maybe<&2, V>>}:
  match zero odd:
    case True{} _:
      {==}
    case False{} True{}:
      Equal.cong(T.Tree<Maybe<&2, V>>, T.Tree<Maybe<&2, V>>, u => T.Tree.join(V, x, lo, u), T.Tree.del(~V, hi, s), cut(V, w, hi), ih({==}, hi))
    case False{} False{}:
      Equal.cong(T.Tree<Maybe<&2, V>>, T.Tree<Maybe<&2, V>>, u => T.Tree.join(V, x, u, hi), T.Tree.del(~V, lo, s), cut(V, w, lo), ih({==}, lo))

def cut.none(-V: Data, w: Pa.Path) -> {T.Tree.none{} == cut(V, w, T.Tree.none{}) : T.Tree<Maybe<&2, V>>}:
  match w:
    case Pa.Path.here{}: {==}
    case Pa.Path.lo{_}: {==}
    case Pa.Path.hi{_}: {==}

def del.is(~V: Data, d: Nat, t: T.Tree<Maybe<&2, V>>, +k: U32, +hb: {B.u32.hi_zero(d, k) == True{} : Bool}) -> {T.Tree.del(~V, t, k) == cut(V, way(1n+d, k), t) : T.Tree<Maybe<&2, V>>}:
  match d t:
    case +d0 T.Tree.none{}: cut.none(V, way(1n+d0, k))
    case 0n T.Tree.node{+x, +lo, +hi}:
      +s = U32.shr(U32.sub(k, 1))
      del.is.if(~V, U32.is_zero(k), T.Key.is_odd(U32.sub(k, 1)), Pa.Path.here{}, x, lo, hi, s, g => +t0 => zero.no({T.Tree.del(~V, t0, s) == cut(V, Pa.Path.here{}, t0) : T.Tree<Maybe<&2, V>>}, k, hb, g))
    case 1n++p T.Tree.node{+x, +lo, +hi}:
      +s = U32.shr(U32.sub(k, 1))
      del.is.if(~V, U32.is_zero(k), T.Key.is_odd(U32.sub(k, 1)), way(1n+p, s), x, lo, hi, s, g => +t0 => del.is(~V, p, t0, s, B.u32.hi_zero.step(k, p, hb, g)))

# LAW: what was taken out is gone
def del.same(~V: Data, +t: T.Tree<Maybe<&2, V>>, +k: U32) -> {T.Tree.get(~V, T.Tree.del(~V, t, k), k) == None{} : Maybe<&2, V>}:
  +w = way(Nu.n33(), k)
  %Equal.sym(MV(V), T.Tree.at(~MV(V), ~None{}, T.Tree.del(~V, t, k), k), at(MV(V), w, T.Tree.del(~V, t, k), None{}), at.of(~MV(V), ~None{}, T.Tree.del(~V, t, k), k)) : {_ == None{} : Maybe<&2, V>}
  %Equal.sym(T.Tree<Maybe<&2, V>>, T.Tree.del(~V, t, k), cut(V, w, t), del.is(~V, Nu.n32(), t, k, small(k))) : {at(MV(V), w, _, None{}) == None{} : Maybe<&2, V>}
  cut.same(V, w, t)

# LAW: and nothing else is
def del.other(~V: Data, +t: T.Tree<Maybe<&2, V>>, +j: U32, +k: U32, h: {U32.is_eq(j, k) == False{} : Bool}) -> {T.Tree.get(~V, T.Tree.del(~V, t, j), k) == T.Tree.get(~V, t, k) : Maybe<&2, V>}:
  +w = way(Nu.n33(), k)
  %Equal.sym(MV(V), T.Tree.at(~MV(V), ~None{}, T.Tree.del(~V, t, j), k), at(MV(V), w, T.Tree.del(~V, t, j), None{}), at.of(~MV(V), ~None{}, T.Tree.del(~V, t, j), k)) : {_ == T.Tree.get(~V, t, k) : Maybe<&2, V>}
  %Equal.sym(MV(V), T.Tree.at(~MV(V), ~None{}, t, k), at(MV(V), w, t, None{}), at.of(~MV(V), ~None{}, t, k)) : {at(MV(V), w, T.Tree.del(~V, t, j), None{}) == _ : Maybe<&2, V>}
  %Equal.sym(T.Tree<Maybe<&2, V>>, T.Tree.del(~V, t, j), cut(V, way(Nu.n33(), j), t), del.is(~V, Nu.n32(), t, j, small(j))) : {at(MV(V), w, _, None{}) == at(MV(V), w, t, None{}) : Maybe<&2, V>}
  cut.other(V, way(Nu.n33(), j), w, t, way.apart(j, k, h))
