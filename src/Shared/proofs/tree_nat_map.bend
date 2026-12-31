# A tree by numbers with a function on each of its values
# =======================================================

import Base
import ../tree.bend as Tr
import ../tree_nat.bend as Tn
import ./kit.bend as K

def Img(~A: Data, ~B: Data, ~f: A -> B, t: Tr.Tree<Maybe<&2, A>>) -> Tr.Tree<Maybe<&2, B>>:
  match t:
    case Tr.Tree.none{}: Tr.Tree.none{}
    case Tr.Tree.node{x, l, r}: Tr.Tree.node{Maybe.map(&2, A, B, a => f(a), x), Img(~A, ~B, ~f, l), Img(~A, ~B, ~f, r)}

def get.if(~A: Data, ~B: Data, ~f: A -> B, b: Bool, +l: Tr.Tree<Maybe<&2, A>>, +r: Tr.Tree<Maybe<&2, A>>, +k: Nat,
  hl: {Tn.Tree.nat.get(~B, Img(~A, ~B, ~f, l), k) == Maybe.map(&2, A, B, a => f(a), Tn.Tree.nat.get(~A, l, k)) : Maybe<&2, B>},
  hr: {Tn.Tree.nat.get(~B, Img(~A, ~B, ~f, r), k) == Maybe.map(&2, A, B, a => f(a), Tn.Tree.nat.get(~A, r, k)) : Maybe<&2, B>}) ->
  {Bool.pick(Unit -> Maybe<&2, B>, b, u => Tn.Tree.nat.get(~B, Img(~A, ~B, ~f, l), k), u => Tn.Tree.nat.get(~B, Img(~A, ~B, ~f, r), k))(Unit{}) ==
    Maybe.map(&2, A, B, a => f(a), Bool.pick(Unit -> Maybe<&2, A>, b, u => Tn.Tree.nat.get(~A, l, k), u => Tn.Tree.nat.get(~A, r, k))(Unit{})) : Maybe<&2, B>}:
  match b:
    case True{}: hl
    case False{}: hr

# LAW: what is at a number is the function of what was there
def get.is(~A: Data, ~B: Data, ~f: A -> B, t: Tr.Tree<Maybe<&2, A>>, +i: Nat) -> {Tn.Tree.nat.get(~B, Img(~A, ~B, ~f, t), i) == Maybe.map(&2, A, B, a => f(a), Tn.Tree.nat.get(~A, t, i)) : Maybe<&2, B>}:
  match t i:
    case Tr.Tree.none{} _: {==}
    case Tr.Tree.node{_, _, _} 0n: {==}
    case Tr.Tree.node{_, +l, +r} 1n+(+p): get.if(~A, ~B, ~f, Tn.Nat.is_even(p), l, r, Nat.div(p, 2n), get.is(~A, ~B, ~f, l, Nat.div(p, 2n)), get.is(~A, ~B, ~f, r, Nat.div(p, 2n)))

def put.if(~A: Data, ~B: Data, ~f: A -> B, b: Bool, +y: Maybe<&2, A>, +l: Tr.Tree<Maybe<&2, A>>, +r: Tr.Tree<Maybe<&2, A>>, +l2: Tr.Tree<Maybe<&2, A>>, +r2: Tr.Tree<Maybe<&2, A>>, +ml: Tr.Tree<Maybe<&2, B>>, +mr: Tr.Tree<Maybe<&2, B>>,
  hl: {Img(~A, ~B, ~f, l2) == ml : Tr.Tree<Maybe<&2, B>>}, hr: {Img(~A, ~B, ~f, r2) == mr : Tr.Tree<Maybe<&2, B>>}) ->
  {Img(~A, ~B, ~f, Bool.pick(Unit -> Tr.Tree<Maybe<&2, A>>, b, u => Tr.Tree.node{y, l2, r}, u => Tr.Tree.node{y, l, r2})(Unit{})) ==
    Bool.pick(Unit -> Tr.Tree<Maybe<&2, B>>, b, u => Tr.Tree.node{Maybe.map(&2, A, B, a => f(a), y), ml, Img(~A, ~B, ~f, r)}, u => Tr.Tree.node{Maybe.map(&2, A, B, a => f(a), y), Img(~A, ~B, ~f, l), mr})(Unit{}) : Tr.Tree<Maybe<&2, B>>}:
  match b:
    case True{}: Equal.cong(Tr.Tree<Maybe<&2, B>>, Tr.Tree<Maybe<&2, B>>, z => Tr.Tree.node{Maybe.map(&2, A, B, a => f(a), y), z, Img(~A, ~B, ~f, r)}, Img(~A, ~B, ~f, l2), ml, hl)
    case False{}: Equal.cong(Tr.Tree<Maybe<&2, B>>, Tr.Tree<Maybe<&2, B>>, z => Tr.Tree.node{Maybe.map(&2, A, B, a => f(a), y), Img(~A, ~B, ~f, l), z}, Img(~A, ~B, ~f, r2), mr, hr)

def put.is(~A: Data, ~B: Data, ~f: A -> B, n: Nat, t: Tr.Tree<Maybe<&2, A>>, +i: Nat, +x: Maybe<&2, A>) ->
  {Img(~A, ~B, ~f, Tn.Tree.nat.put(~Maybe<&2, A>, ~None{}, n, t, i, x)) == Tn.Tree.nat.put(~Maybe<&2, B>, ~None{}, n, Img(~A, ~B, ~f, t), i, Maybe.map(&2, A, B, a => f(a), x)) : Tr.Tree<Maybe<&2, B>>}:
  match n t i:
    case 0n _ _: {==}
    case 1n+_ Tr.Tree.none{} 0n: {==}
    case 1n+_ Tr.Tree.node{_, _, _} 0n: {==}
    case 1n+(+m) Tr.Tree.none{} 1n+(+p):
      +k = Nat.div(p, 2n)
      +y = Tn.Tree.nat.put(~Maybe<&2, A>, ~None{}, m, Tr.Tree.none{}, k, x)
      +z = Tn.Tree.nat.put(~Maybe<&2, B>, ~None{}, m, Tr.Tree.none{}, k, Maybe.map(&2, A, B, a => f(a), x))
      put.if(~A, ~B, ~f, Tn.Nat.is_even(p), None{}, Tr.Tree.none{}, Tr.Tree.none{}, y, y, z, z, put.is(~A, ~B, ~f, m, Tr.Tree.none{}, k, x), put.is(~A, ~B, ~f, m, Tr.Tree.none{}, k, x))
    case 1n+(+m) Tr.Tree.node{+y, +l, +r} 1n+(+p):
      +k = Nat.div(p, 2n)
      put.if(~A, ~B, ~f, Tn.Nat.is_even(p), y, l, r, Tn.Tree.nat.put(~Maybe<&2, A>, ~None{}, m, l, k, x), Tn.Tree.nat.put(~Maybe<&2, A>, ~None{}, m, r, k, x),
        Tn.Tree.nat.put(~Maybe<&2, B>, ~None{}, m, Img(~A, ~B, ~f, l), k, Maybe.map(&2, A, B, a => f(a), x)), Tn.Tree.nat.put(~Maybe<&2, B>, ~None{}, m, Img(~A, ~B, ~f, r), k, Maybe.map(&2, A, B, a => f(a), x)),
        put.is(~A, ~B, ~f, m, l, k, x), put.is(~A, ~B, ~f, m, r, k, x))

# LAW: the function of the new value is put at the same number
def set.is(~A: Data, ~B: Data, ~f: A -> B, t: Tr.Tree<Maybe<&2, A>>, +i: Nat, +x: Maybe<&2, A>) ->
  {Img(~A, ~B, ~f, Tn.Tree.nat.set(~Maybe<&2, A>, ~None{}, t, i, x)) == Tn.Tree.nat.set(~Maybe<&2, B>, ~None{}, Img(~A, ~B, ~f, t), i, Maybe.map(&2, A, B, a => f(a), x)) : Tr.Tree<Maybe<&2, B>>}:
  put.is(~A, ~B, ~f, 1n+i, t, i, x)

def add.is(~A: Data, ~B: Data, ~f: A -> B, t: Tr.Tree<Maybe<&2, A>>, +i: Nat, +x: A) ->
  {Img(~A, ~B, ~f, Tn.Tree.nat.add(~A, t, i, x)) == Tn.Tree.nat.add(~B, Img(~A, ~B, ~f, t), i, f(x)) : Tr.Tree<Maybe<&2, B>>}:
  put.is(~A, ~B, ~f, 1n+i, t, i, Some{x})

# What is there already
# ---------------------

def same.if(~V: Data, b: Bool, +y: Maybe<&2, V>, +l: Tr.Tree<Maybe<&2, V>>, +r: Tr.Tree<Maybe<&2, V>>, +l2: Tr.Tree<Maybe<&2, V>>, +r2: Tr.Tree<Maybe<&2, V>>, +k: Nat, +v: V,
  e: {Bool.pick(Unit -> Maybe<&2, V>, b, u => Tn.Tree.nat.get(~V, l, k), u => Tn.Tree.nat.get(~V, r, k))(Unit{}) == Some{v} : Maybe<&2, V>},
  hl: {Tn.Tree.nat.get(~V, l, k) == Some{v} : Maybe<&2, V>} -> {l2 == l : Tr.Tree<Maybe<&2, V>>}, hr: {Tn.Tree.nat.get(~V, r, k) == Some{v} : Maybe<&2, V>} -> {r2 == r : Tr.Tree<Maybe<&2, V>>}) ->
  {Bool.pick(Unit -> Tr.Tree<Maybe<&2, V>>, b, u => Tr.Tree.node{y, l2, r}, u => Tr.Tree.node{y, l, r2})(Unit{}) == Tr.Tree.node{y, l, r} : Tr.Tree<Maybe<&2, V>>}:
  match b:
    case True{}: Equal.cong(Tr.Tree<Maybe<&2, V>>, Tr.Tree<Maybe<&2, V>>, z => Tr.Tree.node{y, z, r}, l2, l, hl(e))
    case False{}: Equal.cong(Tr.Tree<Maybe<&2, V>>, Tr.Tree<Maybe<&2, V>>, z => Tr.Tree.node{y, l, z}, r2, r, hr(e))

def put.same(~V: Data, n: Nat, t: Tr.Tree<Maybe<&2, V>>, +i: Nat, +v: V, e: {Tn.Tree.nat.get(~V, t, i) == Some{v} : Maybe<&2, V>}) ->
  {Tn.Tree.nat.put(~Maybe<&2, V>, ~None{}, n, t, i, Some{v}) == t : Tr.Tree<Maybe<&2, V>>}:
  match n t i:
    case 0n _ _: {==}
    case 1n+(+m) Tr.Tree.none{} +j: K.none.some(V, {Tn.Tree.nat.put(~Maybe<&2, V>, ~None{}, 1n+m, Tr.Tree.none{}, j, Some{v}) == Tr.Tree.none{} : Tr.Tree<Maybe<&2, V>>}, v, e)
    case 1n+_ Tr.Tree.node{+x, +l, +r} 0n: Equal.cong(Maybe<&2, V>, Tr.Tree<Maybe<&2, V>>, z => Tr.Tree.node{z, l, r}, Some{v}, x, Equal.sym(Maybe<&2, V>, x, Some{v}, e))
    case 1n+(+m) Tr.Tree.node{+y, +l, +r} 1n+(+p):
      +k = Nat.div(p, 2n)
      same.if(~V, Tn.Nat.is_even(p), y, l, r, Tn.Tree.nat.put(~Maybe<&2, V>, ~None{}, m, l, k, Some{v}), Tn.Tree.nat.put(~Maybe<&2, V>, ~None{}, m, r, k, Some{v}), k, v, e,
        h => put.same(~V, m, l, k, v, h), h => put.same(~V, m, r, k, v, h))

# LAW: a value that is at a number already changes nothing
def add.same(~V: Data, t: Tr.Tree<Maybe<&2, V>>, +i: Nat, +v: V, e: {Tn.Tree.nat.get(~V, t, i) == Some{v} : Maybe<&2, V>}) -> {Tn.Tree.nat.add(~V, t, i, v) == t : Tr.Tree<Maybe<&2, V>>}:
  put.same(~V, 1n+i, t, i, v, e)
