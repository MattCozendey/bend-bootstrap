# From one property of a tree by numbers to another, where each number may be looked up
# ======================================================================================

import Base
import ../tree.bend as Tr
import ../tree_nat.bend as Tn
import ./kit.bend as K
import ./divide.bend as Dv
import ./tree_nat_all.bend as Ta

def bit(b: Bool) -> Nat:
  Bool.pick(Nat, b, 1n, 0n)

# the number in the whole tree of the number k in the part that cs leads to. The last step comes first
def climb(cs: List<&2, Bool>, k: Nat) -> Nat:
  match cs:
    case Nil{}: k
    case Con{b, rest}: climb(rest, Ta.Child(bit(b), k))

def side(~V: Data, b: Bool, t: Tr.Tree<Maybe<&2, V>>) -> Tr.Tree<Maybe<&2, V>>:
  match b t:
    case _ Tr.Tree.none{}: Tr.Tree.none{}
    case False{} Tr.Tree.node{_, l, _}: l
    case True{} Tr.Tree.node{_, _, r}: r

def part(~V: Data, t: Tr.Tree<Maybe<&2, V>>, cs: List<&2, Bool>) -> Tr.Tree<Maybe<&2, V>>:
  match cs:
    case Nil{}: t
    case Con{b, rest}: side(~V, b, part(~V, t, rest))

def halves(+k: Nat, b: Bool) -> K.P2({Nat.div(Nat.add(Nat.mul(k, 2n), bit(b)), 2n) == k : Nat}, {Nat.mod(Nat.add(Nat.mul(k, 2n), bit(b)), 2n) == bit(b) : Nat}):
  match b:
    case False{}: Dv.divmod.of(Nat.add(Nat.mul(k, 2n), 0n), k, 1n, 0n, ({==}, {==}))
    case True{}: Dv.divmod.of(Nat.add(Nat.mul(k, 2n), 1n), k, 1n, 1n, ({==}, {==}))

def picked(~V: Data, b: Bool, +l: Tr.Tree<Maybe<&2, V>>, +r: Tr.Tree<Maybe<&2, V>>, +k: Nat, +p: Nat, +hd: {Nat.div(p, 2n) == k : Nat}, hm: {Nat.mod(p, 2n) == bit(b) : Nat}, -x: Maybe<&2, V>) ->
  {Tn.Tree.nat.get(~V, side(~V, b, Tr.Tree.node{x, l, r}), k) == Bool.pick(Unit -> Maybe<&2, V>, Nat.is_eq(Nat.mod(p, 2n), 0n), u => Tn.Tree.nat.get(~V, l, Nat.div(p, 2n)), u => Tn.Tree.nat.get(~V, r, Nat.div(p, 2n)))(Unit{}) : Maybe<&2, V>}:
  match b:
    case False{}:
      %Equal.sym(Nat, Nat.mod(p, 2n), 0n, hm) : {Tn.Tree.nat.get(~V, l, k) == Bool.pick(Unit -> Maybe<&2, V>, Nat.is_eq(_, 0n), u => Tn.Tree.nat.get(~V, l, Nat.div(p, 2n)), u => Tn.Tree.nat.get(~V, r, Nat.div(p, 2n)))(Unit{}) : Maybe<&2, V>}
      %Equal.sym(Nat, Nat.div(p, 2n), k, hd) : {Tn.Tree.nat.get(~V, l, k) == Tn.Tree.nat.get(~V, l, _) : Maybe<&2, V>}
      {==}
    case True{}:
      %Equal.sym(Nat, Nat.mod(p, 2n), 1n, hm) : {Tn.Tree.nat.get(~V, r, k) == Bool.pick(Unit -> Maybe<&2, V>, Nat.is_eq(_, 0n), u => Tn.Tree.nat.get(~V, l, Nat.div(p, 2n)), u => Tn.Tree.nat.get(~V, r, Nat.div(p, 2n)))(Unit{}) : Maybe<&2, V>}
      %Equal.sym(Nat, Nat.div(p, 2n), k, hd) : {Tn.Tree.nat.get(~V, r, k) == Tn.Tree.nat.get(~V, r, _) : Maybe<&2, V>}
      {==}

def none.side(~V: Data, b: Bool, -k: Nat) -> {Tn.Tree.nat.get(~V, side(~V, b, Tr.Tree.none{}), k) == None{} : Maybe<&2, V>}:
  match b:
    case True{}: {==}
    case False{}: {==}

def get.side(~V: Data, +b: Bool, t: Tr.Tree<Maybe<&2, V>>, +k: Nat) -> {Tn.Tree.nat.get(~V, side(~V, b, t), k) == Tn.Tree.nat.get(~V, t, Ta.Child(bit(b), k)) : Maybe<&2, V>}:
  match t:
    case Tr.Tree.none{}: none.side(~V, b, k)
    case Tr.Tree.node{+x, +l, +r}:
      +h = halves(k, b)
      picked(~V, b, l, r, k, Nat.add(Nat.mul(k, 2n), bit(b)), K.p2.fst({Nat.div(Nat.add(Nat.mul(k, 2n), bit(b)), 2n) == k : Nat}, {Nat.mod(Nat.add(Nat.mul(k, 2n), bit(b)), 2n) == bit(b) : Nat}, h),
        K.p2.snd({Nat.div(Nat.add(Nat.mul(k, 2n), bit(b)), 2n) == k : Nat}, {Nat.mod(Nat.add(Nat.mul(k, 2n), bit(b)), 2n) == bit(b) : Nat}, h), x)

def get.part(~V: Data, +t: Tr.Tree<Maybe<&2, V>>, cs: List<&2, Bool>, +k: Nat) -> {Tn.Tree.nat.get(~V, t, climb(cs, k)) == Tn.Tree.nat.get(~V, part(~V, t, cs), k) : Maybe<&2, V>}:
  match cs:
    case Nil{}: {==}
    case Con{+b, +rest}:
      Equal.trans(Maybe<&2, V>, Tn.Tree.nat.get(~V, t, climb(rest, Ta.Child(bit(b), k))), Tn.Tree.nat.get(~V, part(~V, t, rest), Ta.Child(bit(b), k)), Tn.Tree.nat.get(~V, side(~V, b, part(~V, t, rest)), k),
        get.part(~V, t, rest, Ta.Child(bit(b), k)),
        Equal.sym(Maybe<&2, V>, Tn.Tree.nat.get(~V, side(~V, b, part(~V, t, rest)), k), Tn.Tree.nat.get(~V, part(~V, t, rest), Ta.Child(bit(b), k)), get.side(~V, b, part(~V, t, rest), k)))

def map.here(~V: Data, ~C: Data, ~tree: C -> Tr.Tree<Maybe<&2, V>>, ~p: C -> Nat -> V -> Data, ~q: C -> Nat -> V -> Data,
  ~f: @+c: C -> @+i: Nat -> @+v: V -> {Tn.Tree.nat.get(~V, tree(c), i) == Some{v} : Maybe<&2, V>} -> p(c)(i)(v) -> q(c)(i)(v),
  x: Maybe<&2, V>, +i: Nat, +c: C, at: {Tn.Tree.nat.get(~V, tree(c), i) == x : Maybe<&2, V>}, h: Ta.Holds(V, x, p(c)(i))) -> Ta.Holds(V, x, q(c)(i)):
  match x:
    case None{}: Unit{}
    case Some{+v}: (f(c)(i)(v)(at)(K.p2.fst(p(c)(i)(v), Unit, h)), Unit{})

def map.at(~V: Data, ~C: Data, ~tree: C -> Tr.Tree<Maybe<&2, V>>, ~p: C -> Nat -> V -> Data, ~q: C -> Nat -> V -> Data,
  ~f: @+c: C -> @+i: Nat -> @+v: V -> {Tn.Tree.nat.get(~V, tree(c), i) == Some{v} : Maybe<&2, V>} -> p(c)(i)(v) -> q(c)(i)(v),
  t: Tr.Tree<Maybe<&2, V>>, +c: C, +cs: List<&2, Bool>, +e: {part(~V, tree(c), cs) == t : Tr.Tree<Maybe<&2, V>>}, h: Ta.All(V, t, k => p(c)(climb(cs, k)))) -> Ta.All(V, t, k => q(c)(climb(cs, k))):
  match t h:
    case Tr.Tree.none{} _: Unit{}
    case Tr.Tree.node{+x, +l, +r} Tuple{here, Tuple{hl, hr}}:
      (map.here(~V, ~C, ~tree, ~p, ~q, ~f, x, climb(cs, 0n), c, Equal.trans(Maybe<&2, V>, Tn.Tree.nat.get(~V, tree(c), climb(cs, 0n)), Tn.Tree.nat.get(~V, part(~V, tree(c), cs), 0n), x, get.part(~V, tree(c), cs, 0n),
          Equal.cong(Tr.Tree<Maybe<&2, V>>, Maybe<&2, V>, z => Tn.Tree.nat.get(~V, z, 0n), part(~V, tree(c), cs), Tr.Tree.node{x, l, r}, e)), here),
        (map.at(~V, ~C, ~tree, ~p, ~q, ~f, l, c, Con{False{}, cs}, Equal.cong(Tr.Tree<Maybe<&2, V>>, Tr.Tree<Maybe<&2, V>>, z => side(~V, False{}, z), part(~V, tree(c), cs), Tr.Tree.node{x, l, r}, e), hl),
          map.at(~V, ~C, ~tree, ~p, ~q, ~f, r, c, Con{True{}, cs}, Equal.cong(Tr.Tree<Maybe<&2, V>>, Tr.Tree<Maybe<&2, V>>, z => side(~V, True{}, z), part(~V, tree(c), cs), Tr.Tree.node{x, l, r}, e), hr)))

# LAW: a property that follows from another at each number that is in the tree follows for the whole tree
def map.got(~V: Data, ~C: Data, ~tree: C -> Tr.Tree<Maybe<&2, V>>, ~p: C -> Nat -> V -> Data, ~q: C -> Nat -> V -> Data,
  ~f: @+c: C -> @+i: Nat -> @+v: V -> {Tn.Tree.nat.get(~V, tree(c), i) == Some{v} : Maybe<&2, V>} -> p(c)(i)(v) -> q(c)(i)(v),
  +c: C, h: Ta.All(V, tree(c), p(c))) -> Ta.All(V, tree(c), q(c)):
  map.at(~V, ~C, ~tree, ~p, ~q, ~f, tree(c), c, Nil{}, {==}, h)

def some.is(-V: Data, m: Maybe<&2, V>, -v: V, -q: V -> Data, e: {m == Some{v} : Maybe<&2, V>}, h: Ta.Holds(V, m, q)) -> q(v):
  K.p2.fst(q(v), Unit, (%e : Ta.Holds(V, _, q); h))

# LAW: what holds for each value holds for the one at i
def one.got(~V: Data, +t: Tr.Tree<Maybe<&2, V>>, -q: Nat -> V -> Data, +i: Nat, -v: V, e: {Tn.Tree.nat.get(~V, t, i) == Some{v} : Maybe<&2, V>}, h: Ta.All(V, t, q)) -> q(i)(v):
  some.is(V, Tn.Tree.nat.get(~V, t, i), v, q(i), e, Ta.get.all(~V, t, q, i, h))
