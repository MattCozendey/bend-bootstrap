# A property of each value of a tree by numbers, as Data: it can be used more than once
# ======================================================================================

import Base
import ../tree.bend as Tr
import ../tree_nat.bend as Tn
import ./kit.bend as K
import ./tree_nat.bend as Tp

def Holds(-V: Data, m: Maybe<&2, V>, -p: V -> Data) -> Data:
  match m:
    case None{}:
      Unit
    case Some{v}:
      K.P2(p(v), Unit)

# the number of the child of the root on the side c, at k in its own tree
def Child(c: Nat, k: Nat) -> Nat:
  1n+Nat.add(Nat.mul(k, 2n), c)

def All(-V: Data, t: Tr.Tree<Maybe<&2, V>>, -p: Nat -> V -> Data) -> Data:
  match t:
    case Tr.Tree.none{}:
      Unit
    case Tr.Tree.node{x, l, r}:
      K.P2(Holds(V, x, p(0n)), K.P2(All(V, l, k => p(Child(0n, k))), All(V, r, k => p(Child(1n, k)))))

def child.is(+p: Nat, +c: Nat, h: {Nat.mod(p, 2n) == c : Nat}) -> {Child(c, Nat.div(p, 2n)) == 1n+p : Nat}:
  %h : {Child(_, Nat.div(p, 2n)) == 1n+p : Nat}
  Equal.cong(Nat, Nat, z => 1n+z, Nat.add(Nat.mul(Nat.div(p, 2n), 2n), Nat.mod(p, 2n)), p,
    Equal.sym(Nat, p, Nat.add(Nat.mul(Nat.div(p, 2n), 2n), Nat.mod(p, 2n)), Tp.half(p)))

def child.even(+p: Nat, h: {Tn.Nat.is_even(p) == True{} : Bool}) -> {Child(0n, Nat.div(p, 2n)) == 1n+p : Nat}:
  child.is(p, 0n, K.eq.nat(Nat.mod(p, 2n), 0n, h))

def child.odd(+p: Nat, h: {Tn.Nat.is_even(p) == False{} : Bool}) -> {Child(1n, Nat.div(p, 2n)) == 1n+p : Nat}:
  child.is(p, 1n, Tp.bit.one(Nat.mod(p, 2n), Tp.bit.le(p), h))

def get.all.step(~V: Data, b: Bool, +l: Tr.Tree<Maybe<&2, V>>, +r: Tr.Tree<Maybe<&2, V>>, +p: Nat, -q: Nat -> V -> Data, e: {Tn.Nat.is_even(p) == b : Bool},
  hl: Holds(V, Tn.Tree.nat.get(~V, l, Nat.div(p, 2n)), q(Child(0n, Nat.div(p, 2n)))), hr: Holds(V, Tn.Tree.nat.get(~V, r, Nat.div(p, 2n)), q(Child(1n, Nat.div(p, 2n))))) ->
  Holds(V, Bool.pick(Unit -> Maybe<&2, V>, b, u => Tn.Tree.nat.at(~Maybe<&2, V>, ~None{}, l, Nat.div(p, 2n)), u => Tn.Tree.nat.at(~Maybe<&2, V>, ~None{}, r, Nat.div(p, 2n)))(Unit{}), q(1n+p)):
  match b:
    case True{}:
      %child.even(p, e) : Holds(V, Tn.Tree.nat.get(~V, l, Nat.div(p, 2n)), q(_))
      hl
    case False{}:
      %child.odd(p, e) : Holds(V, Tn.Tree.nat.get(~V, r, Nat.div(p, 2n)), q(_))
      hr

# LAW: the property holds for the value at each number
def get.all(~V: Data, t: Tr.Tree<Maybe<&2, V>>, -q: Nat -> V -> Data, +i: Nat, h: All(V, t, q)) -> Holds(V, Tn.Tree.nat.get(~V, t, i), q(i)):
  match t i h:
    case Tr.Tree.none{} _ _:
      Unit{}
    case Tr.Tree.node{_, _, _} 0n Tuple{here, _}:
      here
    case Tr.Tree.node{_, +l, +r} 1n+(+p) Tuple{_, Tuple{hl, hr}}:
      get.all.step(~V, Tn.Nat.is_even(p), l, r, p, q, {==},
        get.all(~V, l, k => q(Child(0n, k)), Nat.div(p, 2n), hl), get.all(~V, r, k => q(Child(1n, k)), Nat.div(p, 2n), hr))

def put.all.step(~V: Data, b: Bool, +m: Nat, y: Maybe<&2, V>, l: Tr.Tree<Maybe<&2, V>>, r: Tr.Tree<Maybe<&2, V>>, +p: Nat, +x: Maybe<&2, V>, -q: Nat -> V -> Data, e: {Tn.Nat.is_even(p) == b : Bool},
  hx: Holds(V, x, q(1n+p)), hy: Holds(V, y, q(0n)), hl: All(V, l, k => q(Child(0n, k))), hr: All(V, r, k => q(Child(1n, k))),
  fl: Holds(V, x, q(Child(0n, Nat.div(p, 2n)))) -> All(V, l, k => q(Child(0n, k))) -> All(V, Tn.Tree.nat.put(~Maybe<&2, V>, ~None{}, m, l, Nat.div(p, 2n), x), k => q(Child(0n, k))),
  fr: Holds(V, x, q(Child(1n, Nat.div(p, 2n)))) -> All(V, r, k => q(Child(1n, k))) -> All(V, Tn.Tree.nat.put(~Maybe<&2, V>, ~None{}, m, r, Nat.div(p, 2n), x), k => q(Child(1n, k)))) ->
  All(V, Bool.pick(Unit -> Tr.Tree<Maybe<&2, V>>, b,
    u => Tr.Tree.node{y, Tn.Tree.nat.put(~Maybe<&2, V>, ~None{}, m, l, Nat.div(p, 2n), x), r},
    u => Tr.Tree.node{y, l, Tn.Tree.nat.put(~Maybe<&2, V>, ~None{}, m, r, Nat.div(p, 2n), x)})(Unit{}), q):
  match b:
    case True{}:
      Tuple{hy, Tuple{fl((%Equal.sym(Nat, Child(0n, Nat.div(p, 2n)), 1n+p, child.even(p, e)) : Holds(V, x, q(_)); hx))(hl), hr}}
    case False{}:
      Tuple{hy, Tuple{hl, fr((%Equal.sym(Nat, Child(1n, Nat.div(p, 2n)), 1n+p, child.odd(p, e)) : Holds(V, x, q(_)); hx))(hr)}}

def put.all(~V: Data, n: Nat, t: Tr.Tree<Maybe<&2, V>>, -q: Nat -> V -> Data, +i: Nat, +x: Maybe<&2, V>, hx: Holds(V, x, q(i)), h: All(V, t, q)) ->
  All(V, Tn.Tree.nat.put(~Maybe<&2, V>, ~None{}, n, t, i, x), q):
  match n t i h:
    case 0n _ _ old:
      old
    case 1n+_ Tr.Tree.none{} 0n _:
      Tuple{hx, Tuple{Unit{}, Unit{}}}
    case 1n+_ Tr.Tree.node{_, _, _} 0n Tuple{_, rest}:
      Tuple{hx, rest}
    case 1n+(+m) Tr.Tree.none{} 1n+(+p) _:
      put.all.step(~V, Tn.Nat.is_even(p), m, None{}, Tr.Tree.none{}, Tr.Tree.none{}, p, x, q, {==}, hx, Unit{}, Unit{}, Unit{},
        hx => old => put.all(~V, m, Tr.Tree.none{}, k => q(Child(0n, k)), Nat.div(p, 2n), x, hx, old),
        hx => old => put.all(~V, m, Tr.Tree.none{}, k => q(Child(1n, k)), Nat.div(p, 2n), x, hx, old))
    case 1n+(+m) Tr.Tree.node{y, +l, +r} 1n+(+p) Tuple{hy, Tuple{hl, hr}}:
      put.all.step(~V, Tn.Nat.is_even(p), m, y, l, r, p, x, q, {==}, hx, hy, hl, hr,
        hx => old => put.all(~V, m, l, k => q(Child(0n, k)), Nat.div(p, 2n), x, hx, old),
        hx => old => put.all(~V, m, r, k => q(Child(1n, k)), Nat.div(p, 2n), x, hx, old))

# LAW: a value that has the property can be put at its number
def set.all(~V: Data, t: Tr.Tree<Maybe<&2, V>>, -q: Nat -> V -> Data, +i: Nat, +x: Maybe<&2, V>, hx: Holds(V, x, q(i)), h: All(V, t, q)) ->
  All(V, Tn.Tree.nat.set(~Maybe<&2, V>, ~None{}, t, i, x), q):
  put.all(~V, 1n+i, t, q, i, x, hx, h)

def map.here(~V: Data, ~C: Data, ~p: C -> Nat -> V -> Data, ~q: C -> Nat -> V -> Data, ~f: @+c: C -> @-i: Nat -> @+v: V -> p(c)(i)(v) -> q(c)(i)(v),
  x: Maybe<&2, V>, -i: Nat, +c: C, h: Holds(V, x, p(c)(i))) -> Holds(V, x, q(c)(i)):
  match x:
    case None{}:
      Unit{}
    case Some{+v}:
      Tuple{f(c)(i)(v)(K.p2.fst(p(c)(i)(v), Unit, h)), Unit{}}

def map.at(~V: Data, ~C: Data, ~p: C -> Nat -> V -> Data, ~q: C -> Nat -> V -> Data, ~f: @+c: C -> @-i: Nat -> @+v: V -> p(c)(i)(v) -> q(c)(i)(v),
  t: Tr.Tree<Maybe<&2, V>>, -g: Nat -> Nat, +c: C, h: All(V, t, k => p(c)(g(k)))) -> All(V, t, k => q(c)(g(k))):
  match t h:
    case Tr.Tree.none{} _:
      Unit{}
    case Tr.Tree.node{x, l, r} Tuple{here, Tuple{hl, hr}}:
      Tuple{map.here(~V, ~C, ~p, ~q, ~f, x, g(0n), c, here),
        Tuple{map.at(~V, ~C, ~p, ~q, ~f, l, k => g(Child(0n, k)), c, hl), map.at(~V, ~C, ~p, ~q, ~f, r, k => g(Child(1n, k)), c, hr)}}

# LAW: a property that follows from another at each number follows for the whole tree
def map.all(~V: Data, ~C: Data, ~p: C -> Nat -> V -> Data, ~q: C -> Nat -> V -> Data, ~f: @+c: C -> @-i: Nat -> @+v: V -> p(c)(i)(v) -> q(c)(i)(v),
  t: Tr.Tree<Maybe<&2, V>>, +c: C, h: All(V, t, p(c))) -> All(V, t, q(c)):
  map.at(~V, ~C, ~p, ~q, ~f, t, k => k, c, h)
