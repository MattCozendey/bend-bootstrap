import Base
import ../path.bend as Pa
import ../tree.bend as Tr
import ../tree_nat.bend as Tn
import ./kit.bend as K
import ./divide.bend as Dv
import ./tree.bend as Tp
import ./lin.bend as Li

# Trees indexed by Nat: laws via Shared/proofs/tree.bend
# ======================================================

def way(n: Nat, +i: Nat) -> Pa.Path:
  match n i:
    case 0n _:
      Pa.Path.here{}
    case 1n+_ 0n:
      Pa.Path.here{}
    case 1n+m 1n+(+p):
      Pa.Path.step(Bool.not(Tn.Nat.is_even(p)), way(m, Nat.div(p, 2n)))

def half.le(+p: Nat, +n: Nat, h: Li.Le(p, n)) -> Li.Le(Nat.div(p, 2n), n):
  K.le.trans(Nat.div(p, 2n), p, n, Dv.div.le(p, 2n), h)

def at.step.node(~A: Data, ~z: A, b: Bool, -x: A, lo: Tr.Tree<A>, hi: Tr.Tree<A>, +k: Nat, +w: Pa.Path,
  hl: {Tn.Tree.nat.at(~A, ~z, lo, k) == Tp.at(A, w, lo, z) : A},
  hr: {Tn.Tree.nat.at(~A, ~z, hi, k) == Tp.at(A, w, hi, z) : A}) ->
  {Bool.pick(Unit -> A, b, u => Tn.Tree.nat.at(~A, ~z, lo, k), u => Tn.Tree.nat.at(~A, ~z, hi, k))(Unit{}) ==
   Tp.at(A, Pa.Path.step(Bool.not(b), w), Tr.Tree.node{x, lo, hi}, z) : A}:
  match b:
    case True{}:
      hl
    case False{}:
      hr

def at.is(~A: Data, ~z: A, t: Tr.Tree<A>, n: Nat, +i: Nat, h: Li.Le(i, n)) ->
  {Tn.Tree.nat.at(~A, ~z, t, i) == Tp.at(A, way(1n+n, i), t, z) : A}:
  match t n i:
    case Tr.Tree.none{} _ _:
      Equal.sym(A, Tp.at(A, way(1n+n, i), Tr.Tree.none{}, z), z, Tp.at.none(A, way(1n+n, i), z))
    case Tr.Tree.node{_, _, _} _ 0n:
      {==}
    case Tr.Tree.node{_, _, _} 0n 1n+_:
      K.ff({Tn.Tree.nat.at(~A, ~z, t, i) == Tp.at(A, way(1n, i), t, z) : A}, h)
    case Tr.Tree.node{x, +lo, +hi} 1n+(+m) 1n+(+p):
      +k = Nat.div(p, 2n)
      +hk = half.le(p, m, h)
      at.step.node(~A, ~z, Tn.Nat.is_even(p), x, lo, hi, k, way(1n+m, k),
        at.is(~A, ~z, lo, m, k, hk), at.is(~A, ~z, hi, m, k, hk))

def put.none.step(~A: Data, ~z: A, b: Bool, m: Nat, +k: Nat, +x: A, +w: Pa.Path,
  ih: {Tn.Tree.nat.put(~A, ~z, 1n+m, Tr.Tree.none{}, k, x) == Tp.set(A, w, Tr.Tree.none{}, x, z) : Tr.Tree<A>}) ->
  {Bool.pick(Unit -> Tr.Tree<A>, b,
     u => Tr.Tree.node{z, Tn.Tree.nat.put(~A, ~z, 1n+m, Tr.Tree.none{}, k, x), Tr.Tree.none{}},
     u => Tr.Tree.node{z, Tr.Tree.none{}, Tn.Tree.nat.put(~A, ~z, 1n+m, Tr.Tree.none{}, k, x)})(Unit{}) ==
   Tp.set(A, Pa.Path.step(Bool.not(b), w), Tr.Tree.none{}, x, z) : Tr.Tree<A>}:
  match b:
    case True{}:
      Equal.cong(Tr.Tree<A>, Tr.Tree<A>, u => Tr.Tree.node{z, u, Tr.Tree.none{}},
        Tn.Tree.nat.put(~A, ~z, 1n+m, Tr.Tree.none{}, k, x), Tp.set(A, w, Tr.Tree.none{}, x, z), ih)
    case False{}:
      Equal.cong(Tr.Tree<A>, Tr.Tree<A>, u => Tr.Tree.node{z, Tr.Tree.none{}, u},
        Tn.Tree.nat.put(~A, ~z, 1n+m, Tr.Tree.none{}, k, x), Tp.set(A, w, Tr.Tree.none{}, x, z), ih)

def put.node.step(~A: Data, ~z: A, b: Bool, m: Nat, y: A, lo: Tr.Tree<A>, hi: Tr.Tree<A>, +k: Nat, +x: A, +w: Pa.Path,
  hl: {Tn.Tree.nat.put(~A, ~z, 1n+m, lo, k, x) == Tp.set(A, w, lo, x, z) : Tr.Tree<A>},
  hr: {Tn.Tree.nat.put(~A, ~z, 1n+m, hi, k, x) == Tp.set(A, w, hi, x, z) : Tr.Tree<A>}) ->
  {Bool.pick(Unit -> Tr.Tree<A>, b,
     u => Tr.Tree.node{y, Tn.Tree.nat.put(~A, ~z, 1n+m, lo, k, x), hi},
     u => Tr.Tree.node{y, lo, Tn.Tree.nat.put(~A, ~z, 1n+m, hi, k, x)})(Unit{}) ==
   Tp.set(A, Pa.Path.step(Bool.not(b), w), Tr.Tree.node{y, lo, hi}, x, z) : Tr.Tree<A>}:
  match b:
    case True{}:
      Equal.cong(Tr.Tree<A>, Tr.Tree<A>, u => Tr.Tree.node{y, u, hi},
        Tn.Tree.nat.put(~A, ~z, 1n+m, lo, k, x), Tp.set(A, w, lo, x, z), hl)
    case False{}:
      Equal.cong(Tr.Tree<A>, Tr.Tree<A>, u => Tr.Tree.node{y, lo, u},
        Tn.Tree.nat.put(~A, ~z, 1n+m, hi, k, x), Tp.set(A, w, hi, x, z), hr)

def put.is(~A: Data, ~z: A, n: Nat, t: Tr.Tree<A>, +i: Nat, +x: A, h: Li.Le(i, n)) ->
  {Tn.Tree.nat.put(~A, ~z, 1n+n, t, i, x) == Tp.set(A, way(1n+n, i), t, x, z) : Tr.Tree<A>}:
  match n t i:
    case _ Tr.Tree.none{} 0n:
      {==}
    case _ Tr.Tree.node{_, _, _} 0n:
      {==}
    case 0n _ 1n+_:
      K.ff({Tn.Tree.nat.put(~A, ~z, 1n, t, i, x) == Tp.set(A, way(1n, i), t, x, z) : Tr.Tree<A>}, h)
    case 1n+(+m) Tr.Tree.none{} 1n+(+p):
      +k = Nat.div(p, 2n)
      put.none.step(~A, ~z, Tn.Nat.is_even(p), m, k, x, way(1n+m, k),
        put.is(~A, ~z, m, Tr.Tree.none{}, k, x, half.le(p, m, h)))
    case 1n+(+m) Tr.Tree.node{y, +lo, +hi} 1n+(+p):
      +k = Nat.div(p, 2n)
      +hk = half.le(p, m, h)
      put.node.step(~A, ~z, Tn.Nat.is_even(p), m, y, lo, hi, k, x, way(1n+m, k),
        put.is(~A, ~z, m, lo, k, x, hk), put.is(~A, ~z, m, hi, k, x, hk))

def at.of(~A: Data, ~z: A, t: Tr.Tree<A>, +i: Nat) ->
  {Tn.Tree.nat.at(~A, ~z, t, i) == Tp.at(A, way(1n+i, i), t, z) : A}:
  at.is(~A, ~z, t, i, i, K.le.refl(i))

def set.of(~A: Data, ~z: A, t: Tr.Tree<A>, +i: Nat, +x: A) ->
  {Tn.Tree.nat.set(~A, ~z, t, i, x) == Tp.set(A, way(1n+i, i), t, x, z) : Tr.Tree<A>}:
  put.is(~A, ~z, i, t, i, x, K.le.refl(i))

# Injectivity of way on Nat
# -------------------------

def half(+p: Nat) -> {p == Nat.add(Nat.mul(Nat.div(p, 2n), 2n), Nat.mod(p, 2n)) : Nat}:
  K.p2.fst({p == Nat.add(Nat.mul(Nat.div(p, 2n), 2n), Nat.mod(p, 2n)) : Nat}, Li.Le(Nat.mod(p, 2n), 1n), Dv.divmod.is(p, 1n))

def bit.le(+p: Nat) -> Li.Le(Nat.mod(p, 2n), 1n):
  K.p2.snd({p == Nat.add(Nat.mul(Nat.div(p, 2n), 2n), Nat.mod(p, 2n)) : Nat}, Li.Le(Nat.mod(p, 2n), 1n), Dv.divmod.is(p, 1n))

def bit.one(x: Nat, h: Li.Le(x, 1n), ne: {Nat.is_eq(x, 0n) == False{} : Bool}) -> {x == 1n : Nat}:
  match x:
    case 0n:
      K.ft({0n == 1n : Nat}, ne)
    case 1n:
      {==}
    case 2n+(+y):
      K.ff({2n+y == 1n : Nat}, h)

def half.same(+p: Nat, +q: Nat, h: {Nat.div(p, 2n) == Nat.div(q, 2n) : Nat}, b: {Nat.mod(p, 2n) == Nat.mod(q, 2n) : Nat}) -> {p == q : Nat}:
  +aq = Nat.add(Nat.mul(Nat.div(q, 2n), 2n), Nat.mod(q, 2n))
  +ap = Nat.add(Nat.mul(Nat.div(p, 2n), 2n), Nat.mod(p, 2n))
  +s1 = {(%Equal.sym(Nat, Nat.mod(p, 2n), Nat.mod(q, 2n), b) : {Nat.add(Nat.mul(Nat.div(q, 2n), 2n), _) == aq : Nat}; {==}) : {Nat.add(Nat.mul(Nat.div(q, 2n), 2n), Nat.mod(p, 2n)) == aq : Nat}}
  +s2 = {(%Equal.sym(Nat, Nat.div(p, 2n), Nat.div(q, 2n), h) : {Nat.add(Nat.mul(_, 2n), Nat.mod(p, 2n)) == aq : Nat}; s1) : {ap == aq : Nat}}
  Equal.trans(Nat, p, ap, q, half(p), Equal.trans(Nat, ap, aq, q, s2, Equal.sym(Nat, q, aq, half(q))))

def way.one.step(bp: Bool, bq: Bool, +wp: Pa.Path, +wq: Pa.Path, +p: Nat, +q: Nat,
  ep: {Tn.Nat.is_even(p) == bp : Bool}, eq: {Tn.Nat.is_even(q) == bq : Bool},
  h: {Pa.Path.is_eq(Pa.Path.step(Bool.not(bp), wp), Pa.Path.step(Bool.not(bq), wq)) == True{} : Bool},
  ih: {Pa.Path.is_eq(wp, wq) == True{} : Bool} -> {Nat.div(p, 2n) == Nat.div(q, 2n) : Nat}) -> {p == q : Nat}:
  match bp bq:
    case True{} True{}:
      half.same(p, q, ih(h), Equal.trans(Nat, Nat.mod(p, 2n), 0n, Nat.mod(q, 2n),
        K.eq.nat(Nat.mod(p, 2n), 0n, ep), Equal.sym(Nat, Nat.mod(q, 2n), 0n, K.eq.nat(Nat.mod(q, 2n), 0n, eq))))
    case False{} False{}:
      half.same(p, q, ih(h), Equal.trans(Nat, Nat.mod(p, 2n), 1n, Nat.mod(q, 2n),
        bit.one(Nat.mod(p, 2n), bit.le(p), ep), Equal.sym(Nat, Nat.mod(q, 2n), 1n, bit.one(Nat.mod(q, 2n), bit.le(q), eq))))
    case True{} False{}:
      K.ff({p == q : Nat}, h)
    case False{} True{}:
      K.ff({p == q : Nat}, h)

def way.here.no(-R: Data, b: Bool, -w: Pa.Path, h: {Pa.Path.is_eq(Pa.Path.here{}, Pa.Path.step(Bool.not(b), w)) == True{} : Bool}) -> R:
  match b:
    case True{}:
      K.ff(R, h)
    case False{}:
      K.ff(R, h)

def way.step.no(-R: Data, b: Bool, -w: Pa.Path, h: {Pa.Path.is_eq(Pa.Path.step(Bool.not(b), w), Pa.Path.here{}) == True{} : Bool}) -> R:
  match b:
    case True{}:
      K.ff(R, h)
    case False{}:
      K.ff(R, h)

def way.one(n: Nat, m: Nat, +i: Nat, +j: Nat, hn: Li.Le(i, n), hm: Li.Le(j, m), h: {Pa.Path.is_eq(way(1n+n, i), way(1n+m, j)) == True{} : Bool}) -> {i == j : Nat}:
  match n m i j:
    case _ _ 0n 0n:
      {==}
    case 0n _ 1n+_ _:
      K.ff({i == j : Nat}, hn)
    case _ 0n _ 1n+_:
      K.ff({i == j : Nat}, hm)
    case _ 1n+m1 0n 1n+(+q):
      way.here.no({0n == 1n+q : Nat}, Tn.Nat.is_even(q), way(1n+m1, Nat.div(q, 2n)), h)
    case 1n+n1 _ 1n+(+p) 0n:
      way.step.no({1n+p == 0n : Nat}, Tn.Nat.is_even(p), way(1n+n1, Nat.div(p, 2n)), h)
    case 1n+(+n1) 1n+(+m1) 1n+(+p) 1n+(+q):
      +kp = Nat.div(p, 2n)
      +kq = Nat.div(q, 2n)
      Equal.cong(Nat, Nat, z => 1n+z, p, q,
        way.one.step(Tn.Nat.is_even(p), Tn.Nat.is_even(q), way(1n+n1, kp), way(1n+m1, kq), p, q, {==}, {==}, h,
          hs => way.one(n1, m1, kp, kq, half.le(p, n1, hn), half.le(q, m1, hm), hs)))

def way.apart.if(s: Bool, +i: Nat, +j: Nat, es: {Pa.Path.is_eq(way(1n+i, i), way(1n+j, j)) == s : Bool}, ne: {Nat.is_eq(i, j) == False{} : Bool}) ->
  {Pa.Path.is_eq(way(1n+i, i), way(1n+j, j)) == False{} : Bool}:
  match s:
    case False{}:
      es
    case True{}:
      +eq = way.one(i, j, i, j, K.le.refl(i), K.le.refl(j), es)
      K.ft({Pa.Path.is_eq(way(1n+i, i), way(1n+j, j)) == False{} : Bool},
        Equal.trans(Bool, True{}, Nat.is_eq(i, j), False{},
          (%eq : {True{} == Nat.is_eq(i, _) : Bool}; Equal.sym(Bool, Nat.is_eq(i, i), True{}, K.eq.refl(i))), ne))

def way.apart(+i: Nat, +j: Nat, ne: {Nat.is_eq(i, j) == False{} : Bool}) -> {Pa.Path.is_eq(way(1n+i, i), way(1n+j, j)) == False{} : Bool}:
  way.apart.if(Pa.Path.is_eq(way(1n+i, i), way(1n+j, j)), i, j, {==}, ne)

# Main laws (from Shared/proofs/tree.bend)
# ----------------------------------------

def nat.same(~A: Data, ~z: A, +t: Tr.Tree<A>, +i: Nat, +x: A) ->
  {Tn.Tree.nat.at(~A, ~z, Tn.Tree.nat.set(~A, ~z, t, i, x), i) == x : A}:
  +s = Tn.Tree.nat.set(~A, ~z, t, i, x)
  %Equal.sym(A, Tn.Tree.nat.at(~A, ~z, s, i), Tp.at(A, way(1n+i, i), s, z), at.of(~A, ~z, s, i)) : {_ == x : A}
  %Equal.sym(Tr.Tree<A>, s, Tp.set(A, way(1n+i, i), t, x, z), set.of(~A, ~z, t, i, x)) : {Tp.at(A, way(1n+i, i), _, z) == x : A}
  Tp.set.same(A, way(1n+i, i), t, x, z)

def nat.other(~A: Data, ~z: A, +t: Tr.Tree<A>, +i: Nat, +j: Nat, +x: A, ne: {Nat.is_eq(i, j) == False{} : Bool}) ->
  {Tn.Tree.nat.at(~A, ~z, Tn.Tree.nat.set(~A, ~z, t, i, x), j) == Tn.Tree.nat.at(~A, ~z, t, j) : A}:
  +s = Tn.Tree.nat.set(~A, ~z, t, i, x)
  %Equal.sym(A, Tn.Tree.nat.at(~A, ~z, s, j), Tp.at(A, way(1n+j, j), s, z), at.of(~A, ~z, s, j)) : {_ == Tn.Tree.nat.at(~A, ~z, t, j) : A}
  %Equal.sym(A, Tn.Tree.nat.at(~A, ~z, t, j), Tp.at(A, way(1n+j, j), t, z), at.of(~A, ~z, t, j)) : {Tp.at(A, way(1n+j, j), s, z) == _ : A}
  %Equal.sym(Tr.Tree<A>, s, Tp.set(A, way(1n+i, i), t, x, z), set.of(~A, ~z, t, i, x)) : {Tp.at(A, way(1n+j, j), _, z) == Tp.at(A, way(1n+j, j), t, z) : A}
  Tp.set.other(A, way(1n+i, i), way(1n+j, j), t, x, z, way.apart(i, j, ne))

def get.same(~V: Data, +t: Tr.Tree<Maybe<&2, V>>, +i: Nat, +v: V) ->
  {Tn.Tree.nat.get(~V, Tn.Tree.nat.add(~V, t, i, v), i) == Some{v} : Maybe<&2, V>}:
  nat.same(~Maybe<&2, V>, ~None{}, t, i, Some{v})

def get.other(~V: Data, +t: Tr.Tree<Maybe<&2, V>>, +i: Nat, +j: Nat, +v: V, ne: {Nat.is_eq(i, j) == False{} : Bool}) ->
  {Tn.Tree.nat.get(~V, Tn.Tree.nat.add(~V, t, i, v), j) == Tn.Tree.nat.get(~V, t, j) : Maybe<&2, V>}:
  nat.other(~Maybe<&2, V>, ~None{}, t, i, j, Some{v}, ne)

# LAW: a second put at a number replaces the first
def nat.again(~A: Data, ~z: A, +t: Tr.Tree<A>, +i: Nat, +x: A, +y: A) ->
  {Tn.Tree.nat.set(~A, ~z, Tn.Tree.nat.set(~A, ~z, t, i, x), i, y) == Tn.Tree.nat.set(~A, ~z, t, i, y) : Tr.Tree<A>}:
  +w = way(1n+i, i)
  %Equal.sym(Tr.Tree<A>, Tn.Tree.nat.set(~A, ~z, Tn.Tree.nat.set(~A, ~z, t, i, x), i, y), Tp.set(A, w, Tn.Tree.nat.set(~A, ~z, t, i, x), y, z), set.of(~A, ~z, Tn.Tree.nat.set(~A, ~z, t, i, x), i, y)) :
    {_ == Tn.Tree.nat.set(~A, ~z, t, i, y) : Tr.Tree<A>}
  %Equal.sym(Tr.Tree<A>, Tn.Tree.nat.set(~A, ~z, t, i, x), Tp.set(A, w, t, x, z), set.of(~A, ~z, t, i, x)) : {Tp.set(A, w, _, y, z) == Tn.Tree.nat.set(~A, ~z, t, i, y) : Tr.Tree<A>}
  %Equal.sym(Tr.Tree<A>, Tn.Tree.nat.set(~A, ~z, t, i, y), Tp.set(A, w, t, y, z), set.of(~A, ~z, t, i, y)) : {Tp.set(A, w, Tp.set(A, w, t, x, z), y, z) == _ : Tr.Tree<A>}
  Tp.set.again(A, w, t, x, y, z)

# LAW: at two numbers, the order does not count
def nat.swap(~A: Data, ~z: A, +t: Tr.Tree<A>, +i: Nat, +j: Nat, +x: A, +y: A, ne: {Nat.is_eq(i, j) == False{} : Bool}) ->
  {Tn.Tree.nat.set(~A, ~z, Tn.Tree.nat.set(~A, ~z, t, i, x), j, y) == Tn.Tree.nat.set(~A, ~z, Tn.Tree.nat.set(~A, ~z, t, j, y), i, x) : Tr.Tree<A>}:
  +v = way(1n+i, i)
  +w = way(1n+j, j)
  +s = Tn.Tree.nat.set(~A, ~z, t, i, x)
  +u = Tn.Tree.nat.set(~A, ~z, t, j, y)
  %Equal.sym(Tr.Tree<A>, Tn.Tree.nat.set(~A, ~z, s, j, y), Tp.set(A, w, s, y, z), set.of(~A, ~z, s, j, y)) : {_ == Tn.Tree.nat.set(~A, ~z, u, i, x) : Tr.Tree<A>}
  %Equal.sym(Tr.Tree<A>, Tn.Tree.nat.set(~A, ~z, u, i, x), Tp.set(A, v, u, x, z), set.of(~A, ~z, u, i, x)) : {Tp.set(A, w, s, y, z) == _ : Tr.Tree<A>}
  %Equal.sym(Tr.Tree<A>, s, Tp.set(A, v, t, x, z), set.of(~A, ~z, t, i, x)) : {Tp.set(A, w, _, y, z) == Tp.set(A, v, u, x, z) : Tr.Tree<A>}
  %Equal.sym(Tr.Tree<A>, u, Tp.set(A, w, t, y, z), set.of(~A, ~z, t, j, y)) : {Tp.set(A, w, Tp.set(A, v, t, x, z), y, z) == Tp.set(A, v, _, x, z) : Tr.Tree<A>}
  Tp.set.swap(A, v, w, t, x, y, z, way.apart(i, j, ne))
