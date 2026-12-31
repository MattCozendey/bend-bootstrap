# What the pruned tree of the storage keeps
# =========================================

import Base
import ../control.bend as C
import ../../../Shared/tree.bend as Tr
import ../../../Shared/tree_nat.bend as Tn
import ../../../Shared/proofs/tree_nat.bend as Tp
import ../../../Shared/proofs/tree_nat_all.bend as Ta
import ../../../Shared/proofs/kit.bend as K

def At(~V: Data, m: Tr.Tree<Maybe<&2, V>>, a: Nat) -> Maybe<&2, V>:
  Tn.Tree.nat.get(~V, m, a)

def none.at(~V: Data, b: Bool) -> {None{} == Bool.pick(Unit -> Maybe<&2, V>, b, _ => None{}, _ => None{})(Unit{}) : Maybe<&2, V>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# a pruned node gives what the node gives
def node.is(~V: Data, x: Maybe<&2, V>, l: Tr.Tree<Maybe<&2, V>>, r: Tr.Tree<Maybe<&2, V>>, i: Nat) -> {At(~V, C.Tree.node(~V, x, l, r), i) == At(~V, Tr.Tree.node{x, l, r}, i) : Maybe<&2, V>}:
  match x l r i:
    case Some{_} _ _ _:
      {==}
    case None{} Tr.Tree.node{_, _, _} _ _:
      {==}
    case None{} Tr.Tree.none{} Tr.Tree.node{_, _, _} _:
      {==}
    case None{} Tr.Tree.none{} Tr.Tree.none{} 0n:
      {==}
    case None{} Tr.Tree.none{} Tr.Tree.none{} 1n+(+p):
      none.at(~V, Tn.Nat.is_even(p))

def halves.if(s: Bool, +p: Nat, +q: Nat, es: {Nat.is_eq(Nat.div(p, 2n), Nat.div(q, 2n)) == s : Bool}, em: {Nat.mod(p, 2n) == Nat.mod(q, 2n) : Nat}, ne: {Nat.is_eq(p, q) == False{} : Bool}) -> {s == False{} : Bool}:
  match s:
    case False{}:
      {==}
    case True{}:
      +eq = Tp.half.same(p, q, K.eq.nat(Nat.div(p, 2n), Nat.div(q, 2n), es), em)
      Equal.trans(Bool, True{}, Nat.is_eq(p, q), False{}, (%eq : {True{} == Nat.is_eq(p, _) : Bool}; Equal.sym(Bool, Nat.is_eq(p, p), True{}, K.eq.refl(p))), ne)

# two numbers on the same side have two halves
def halves(+p: Nat, +q: Nat, em: {Nat.mod(p, 2n) == Nat.mod(q, 2n) : Nat}, ne: {Nat.is_eq(p, q) == False{} : Bool}) -> {Nat.is_eq(Nat.div(p, 2n), Nat.div(q, 2n)) == False{} : Bool}:
  halves.if(Nat.is_eq(Nat.div(p, 2n), Nat.div(q, 2n)), p, q, {==}, em, ne)

def side(~V: Data, b: Bool, x: Maybe<&2, V>, l: Tr.Tree<Maybe<&2, V>>, r: Tr.Tree<Maybe<&2, V>>, l2: Tr.Tree<Maybe<&2, V>>, r2: Tr.Tree<Maybe<&2, V>>) ->
  {At(~V, Bool.pick(Unit -> Tr.Tree<Maybe<&2, V>>, b, _ => C.Tree.node(~V, x, l2, r), _ => C.Tree.node(~V, x, l, r2))(Unit{}), 0n) == x : Maybe<&2, V>}:
  match b:
    case True{}:
      node.is(~V, x, l2, r, 0n)
    case False{}:
      node.is(~V, x, l, r2, 0n)

def Pick(~V: Data, b: Bool, l: Maybe<&2, V>, r: Maybe<&2, V>) -> Maybe<&2, V>:
  match b:
    case True{}:
      l
    case False{}:
      r

def below.if(~V: Data, c: Bool, x: Maybe<&2, V>, +l: Tr.Tree<Maybe<&2, V>>, +r: Tr.Tree<Maybe<&2, V>>, +q: Nat, e: {Tn.Nat.is_even(q) == c : Bool}) ->
  {At(~V, Tr.Tree.node{x, l, r}, 1n+q) == Pick(~V, c, At(~V, l, Nat.div(q, 2n)), At(~V, r, Nat.div(q, 2n))) : Maybe<&2, V>}:
  match c:
    case True{}:
      %Equal.sym(Bool, Tn.Nat.is_even(q), True{}, e) : {Bool.pick(Unit -> Maybe<&2, V>, _, u => At(~V, l, Nat.div(q, 2n)), u => At(~V, r, Nat.div(q, 2n)))(Unit{}) == At(~V, l, Nat.div(q, 2n)) : Maybe<&2, V>}
      {==}
    case False{}:
      %Equal.sym(Bool, Tn.Nat.is_even(q), False{}, e) : {Bool.pick(Unit -> Maybe<&2, V>, _, u => At(~V, l, Nat.div(q, 2n)), u => At(~V, r, Nat.div(q, 2n)))(Unit{}) == At(~V, r, Nat.div(q, 2n)) : Maybe<&2, V>}
      {==}

def below(~V: Data, +c: Bool, +x: Maybe<&2, V>, +l: Tr.Tree<Maybe<&2, V>>, +r: Tr.Tree<Maybe<&2, V>>, +q: Nat, e: {Tn.Nat.is_even(q) == c : Bool}) ->
  {At(~V, C.Tree.node(~V, x, l, r), 1n+q) == Pick(~V, c, At(~V, l, Nat.div(q, 2n)), At(~V, r, Nat.div(q, 2n))) : Maybe<&2, V>}:
  Equal.trans(Maybe<&2, V>, At(~V, C.Tree.node(~V, x, l, r), 1n+q), At(~V, Tr.Tree.node{x, l, r}, 1n+q), Pick(~V, c, At(~V, l, Nat.div(q, 2n)), At(~V, r, Nat.div(q, 2n))),
    node.is(~V, x, l, r, 1n+q), below.if(~V, c, x, l, r, q, e))

def mod.one(+p: Nat, h: {Tn.Nat.is_even(p) == False{} : Bool}) -> {Nat.mod(p, 2n) == 1n : Nat}:
  Tp.bit.one(Nat.mod(p, 2n), Tp.bit.le(p), h)

def erase.step(~V: Data, b: Bool, c: Bool, +x: Maybe<&2, V>, +l: Tr.Tree<Maybe<&2, V>>, +r: Tr.Tree<Maybe<&2, V>>, +l2: Tr.Tree<Maybe<&2, V>>, +r2: Tr.Tree<Maybe<&2, V>>, +p: Nat, +q: Nat,
  +ep: {Tn.Nat.is_even(p) == b : Bool}, +eq: {Tn.Nat.is_even(q) == c : Bool}, ne: {Nat.is_eq(p, q) == False{} : Bool},
  hl: {Nat.is_eq(Nat.div(p, 2n), Nat.div(q, 2n)) == False{} : Bool} -> {At(~V, l2, Nat.div(q, 2n)) == At(~V, l, Nat.div(q, 2n)) : Maybe<&2, V>},
  hr: {Nat.is_eq(Nat.div(p, 2n), Nat.div(q, 2n)) == False{} : Bool} -> {At(~V, r2, Nat.div(q, 2n)) == At(~V, r, Nat.div(q, 2n)) : Maybe<&2, V>}) ->
  {At(~V, Bool.pick(Unit -> Tr.Tree<Maybe<&2, V>>, b, _ => C.Tree.node(~V, x, l2, r), _ => C.Tree.node(~V, x, l, r2))(Unit{}), 1n+q) ==
   Pick(~V, c, At(~V, l, Nat.div(q, 2n)), At(~V, r, Nat.div(q, 2n))) : Maybe<&2, V>}:
  match b c:
    case True{} True{}:
      Equal.trans(Maybe<&2, V>, At(~V, C.Tree.node(~V, x, l2, r), 1n+q), At(~V, l2, Nat.div(q, 2n)), At(~V, l, Nat.div(q, 2n)), below(~V, True{}, x, l2, r, q, eq),
        hl(halves(p, q, Equal.trans(Nat, Nat.mod(p, 2n), 0n, Nat.mod(q, 2n), K.eq.nat(Nat.mod(p, 2n), 0n, ep), Equal.sym(Nat, Nat.mod(q, 2n), 0n, K.eq.nat(Nat.mod(q, 2n), 0n, eq))), ne)))
    case True{} False{}:
      below(~V, False{}, x, l2, r, q, eq)
    case False{} True{}:
      below(~V, True{}, x, l, r2, q, eq)
    case False{} False{}:
      Equal.trans(Maybe<&2, V>, At(~V, C.Tree.node(~V, x, l, r2), 1n+q), At(~V, r2, Nat.div(q, 2n)), At(~V, r, Nat.div(q, 2n)), below(~V, False{}, x, l, r2, q, eq),
        hr(halves(p, q, Equal.trans(Nat, Nat.mod(p, 2n), 1n, Nat.mod(q, 2n), mod.one(p, ep), Equal.sym(Nat, Nat.mod(q, 2n), 1n, mod.one(q, eq))), ne)))

# the release of one address keeps each other address
def erase.other(~V: Data, m: Tr.Tree<Maybe<&2, V>>, +d: Nat, +a: Nat, ne: {Nat.is_eq(d, a) == False{} : Bool}) -> {At(~V, C.Tree.erase(~V, m, d), a) == At(~V, m, a) : Maybe<&2, V>}:
  match m d a:
    case Tr.Tree.none{} _ _:
      {==}
    case Tr.Tree.node{x, l, r} 0n 0n:
      K.ft({At(~V, C.Tree.erase(~V, Tr.Tree.node{x, l, r}, 0n), 0n) == At(~V, Tr.Tree.node{x, l, r}, 0n) : Maybe<&2, V>}, ne)
    case Tr.Tree.node{x, l, r} 0n 1n+(+q):
      node.is(~V, None{}, l, r, 1n+q)
    case Tr.Tree.node{x, +l, +r} 1n+(+p) 0n:
      side(~V, Tn.Nat.is_even(p), x, l, r, C.Tree.erase(~V, l, Nat.div(p, 2n)), C.Tree.erase(~V, r, Nat.div(p, 2n)))
    case Tr.Tree.node{+x, +l, +r} 1n+(+p) 1n+(+q):
      +c = Tn.Nat.is_even(q)
      +l2 = C.Tree.erase(~V, l, Nat.div(p, 2n))
      +r2 = C.Tree.erase(~V, r, Nat.div(p, 2n))
      Equal.trans(Maybe<&2, V>, At(~V, C.Tree.erase(~V, Tr.Tree.node{x, l, r}, 1n+p), 1n+q), Pick(~V, c, At(~V, l, Nat.div(q, 2n)), At(~V, r, Nat.div(q, 2n))), At(~V, Tr.Tree.node{x, l, r}, 1n+q),
        erase.step(~V, Tn.Nat.is_even(p), c, x, l, r, l2, r2, p, q, {==}, {==}, ne,
          no => erase.other(~V, l, Nat.div(p, 2n), Nat.div(q, 2n), no), no => erase.other(~V, r, Nat.div(p, 2n), Nat.div(q, 2n), no)),
        Equal.sym(Maybe<&2, V>, At(~V, Tr.Tree.node{x, l, r}, 1n+q), Pick(~V, c, At(~V, l, Nat.div(q, 2n)), At(~V, r, Nat.div(q, 2n))), below.if(~V, c, x, l, r, q, {==})))

def node.all(~V: Data, x: Maybe<&2, V>, l: Tr.Tree<Maybe<&2, V>>, r: Tr.Tree<Maybe<&2, V>>, -q: Nat -> V -> Data, h: Ta.All(V, Tr.Tree.node{x, l, r}, q)) -> Ta.All(V, C.Tree.node(~V, x, l, r), q):
  match x l r:
    case Some{_} _ _: h
    case None{} Tr.Tree.node{_, _, _} _: h
    case None{} Tr.Tree.none{} Tr.Tree.node{_, _, _}: h
    case None{} Tr.Tree.none{} Tr.Tree.none{}: Unit{}

def side.all(~V: Data, b: Bool, +x: Maybe<&2, V>, +l: Tr.Tree<Maybe<&2, V>>, +r: Tr.Tree<Maybe<&2, V>>, +l2: Tr.Tree<Maybe<&2, V>>, +r2: Tr.Tree<Maybe<&2, V>>, -q: Nat -> V -> Data, hx: Ta.Holds(V, x, q(0n)),
  hl: Ta.All(V, l, k => q(Ta.Child(0n, k))), hr: Ta.All(V, r, k => q(Ta.Child(1n, k))),
  fl: Ta.All(V, l, k => q(Ta.Child(0n, k))) -> Ta.All(V, l2, k => q(Ta.Child(0n, k))), fr: Ta.All(V, r, k => q(Ta.Child(1n, k))) -> Ta.All(V, r2, k => q(Ta.Child(1n, k)))) ->
  Ta.All(V, Bool.pick(Unit -> Tr.Tree<Maybe<&2, V>>, b, _ => C.Tree.node(~V, x, l2, r), _ => C.Tree.node(~V, x, l, r2))(Unit{}), q):
  match b:
    case True{}: node.all(~V, x, l2, r, q, (hx, (fl(hl), hr)))
    case False{}: node.all(~V, x, l, r2, q, (hx, (hl, fr(hr))))

def root.all(~V: Data, x: Maybe<&2, V>, l: Tr.Tree<Maybe<&2, V>>, r: Tr.Tree<Maybe<&2, V>>, -q: Nat -> V -> Data, h: Ta.All(V, Tr.Tree.node{x, l, r}, q)) -> Ta.All(V, C.Tree.node(~V, None{}, l, r), q):
  match h:
    case (_, rest): node.all(~V, None{}, l, r, q, (Unit{}, rest))

# LAW: what holds for each value holds for each one that is left
def erase.all(~V: Data, t: Tr.Tree<Maybe<&2, V>>, -q: Nat -> V -> Data, +d: Nat, h: Ta.All(V, t, q)) -> Ta.All(V, C.Tree.erase(~V, t, d), q):
  match t d h:
    case Tr.Tree.none{} _ _: Unit{}
    case Tr.Tree.node{x, l, r} 0n here: root.all(~V, x, l, r, q, here)
    case Tr.Tree.node{+x, +l, +r} 1n+(+p) Tuple{hx, Tuple{hl, hr}}:
      side.all(~V, Tn.Nat.is_even(p), x, l, r, C.Tree.erase(~V, l, Nat.div(p, 2n)), C.Tree.erase(~V, r, Nat.div(p, 2n)), q, hx, hl, hr,
        h => erase.all(~V, l, k => q(Ta.Child(0n, k)), Nat.div(p, 2n), h), h => erase.all(~V, r, k => q(Ta.Child(1n, k)), Nat.div(p, 2n), h))

def same.step(~V: Data, b: Bool, +x: Maybe<&2, V>, +l: Tr.Tree<Maybe<&2, V>>, +r: Tr.Tree<Maybe<&2, V>>, +l2: Tr.Tree<Maybe<&2, V>>, +r2: Tr.Tree<Maybe<&2, V>>, +p: Nat, +e: {Tn.Nat.is_even(p) == b : Bool},
  hl: {At(~V, l2, Nat.div(p, 2n)) == None{} : Maybe<&2, V>}, hr: {At(~V, r2, Nat.div(p, 2n)) == None{} : Maybe<&2, V>}) ->
  {At(~V, Bool.pick(Unit -> Tr.Tree<Maybe<&2, V>>, b, _ => C.Tree.node(~V, x, l2, r), _ => C.Tree.node(~V, x, l, r2))(Unit{}), 1n+p) == None{} : Maybe<&2, V>}:
  match b:
    case True{}: Equal.trans(Maybe<&2, V>, At(~V, C.Tree.node(~V, x, l2, r), 1n+p), At(~V, l2, Nat.div(p, 2n)), None{}, below(~V, True{}, x, l2, r, p, e), hl)
    case False{}: Equal.trans(Maybe<&2, V>, At(~V, C.Tree.node(~V, x, l, r2), 1n+p), At(~V, r2, Nat.div(p, 2n)), None{}, below(~V, False{}, x, l, r2, p, e), hr)

# LAW: nothing is left at the number itself
def erase.same(~V: Data, t: Tr.Tree<Maybe<&2, V>>, +d: Nat) -> {At(~V, C.Tree.erase(~V, t, d), d) == None{} : Maybe<&2, V>}:
  match t d:
    case Tr.Tree.none{} _: {==}
    case Tr.Tree.node{_, l, r} 0n: node.is(~V, None{}, l, r, 0n)
    case Tr.Tree.node{+x, +l, +r} 1n+(+p):
      same.step(~V, Tn.Nat.is_even(p), x, l, r, C.Tree.erase(~V, l, Nat.div(p, 2n)), C.Tree.erase(~V, r, Nat.div(p, 2n)), p, {==}, erase.same(~V, l, Nat.div(p, 2n)), erase.same(~V, r, Nat.div(p, 2n)))
