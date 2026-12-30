import Base
import ./tree.bend as Tr

# Trees indexed by Nat
# ====================
#
# Same canonical shape as Shared/tree.bend: 0 at the root, 1 + p at p / 2 on
# lo when p is even, else on hi. Reuses Shared/tree.bend's Tree and proofs.

def Nat.is_even(p: Nat) -> Bool:
  Nat.is_eq(Nat.mod(p, 2n), 0n)

def Tree.nat.at.in(~A: Data, ~z: A, t: Tr.Tree<A>, zero: Bool, even: Bool, q: Nat) -> A:
  match t zero even:
    case Tr.Tree.none{} _ _:
      z
    case Tr.Tree.node{x, _, _} True{} _:
      x
    case Tr.Tree.node{_, lo, _} False{} True{}:
      match q:
        case 0n:
          Tree.nat.at.in(~A, ~z, lo, True{}, True{}, 0n)
        case 1n+(+p):
          Tree.nat.at.in(~A, ~z, lo, False{}, Nat.is_even(p), Nat.div(p, 2n))
    case Tr.Tree.node{_, _, hi} False{} False{}:
      match q:
        case 0n:
          Tree.nat.at.in(~A, ~z, hi, True{}, True{}, 0n)
        case 1n+(+p):
          Tree.nat.at.in(~A, ~z, hi, False{}, Nat.is_even(p), Nat.div(p, 2n))

def Tree.nat.at(~A: Data, ~z: A, t: Tr.Tree<A>, i: Nat) -> A:
  match t i:
    case Tr.Tree.none{} _:
      z
    case Tr.Tree.node{x, _, _} 0n:
      x
    case Tr.Tree.node{_, _, _} 1n+(+p):
      Tree.nat.at.in(~A, ~z, t, False{}, Nat.is_even(p), Nat.div(p, 2n))

def Tree.nat.side(~A: Data, even: Bool, y: A, sub: Tr.Tree<A>, sib: Tr.Tree<A>) -> Tr.Tree<A>:
  match even:
    case True{}:
      Tr.Tree.node{y, sub, sib}
    case False{}:
      Tr.Tree.node{y, sib, sub}

# n: strictly more steps than the path takes (1n + i always suffices)
def Tree.nat.put(~A: Data, ~z: A, n: Nat, t: Tr.Tree<A>, +i: Nat, +x: A) -> Tr.Tree<A>:
  match n t i:
    case 0n t0 _:
      t0
    case 1n+_ Tr.Tree.none{} 0n:
      Tr.Tree.node{x, Tr.Tree.none{}, Tr.Tree.none{}}
    case 1n+m Tr.Tree.none{} 1n+(+p):
      Tree.nat.side(~A, Nat.is_even(p), z,
        Tree.nat.put(~A, ~z, m, Tr.Tree.none{}, Nat.div(p, 2n), x), Tr.Tree.none{})
    case 1n+_ Tr.Tree.node{_, lo, hi} 0n:
      Tr.Tree.node{x, lo, hi}
    case 1n+m Tr.Tree.node{y, +lo, +hi} 1n+(+p):
      +e = Nat.is_even(p)
      Tree.nat.side(~A, e, y,
        Tree.nat.put(~A, ~z, m, Bool.pick(Tr.Tree<A>, e, lo, hi), Nat.div(p, 2n), x),
        Bool.pick(Tr.Tree<A>, e, hi, lo))

def Tree.nat.set(~A: Data, ~z: A, t: Tr.Tree<A>, +i: Nat, x: A) -> Tr.Tree<A>:
  Tree.nat.put(~A, ~z, 1n+i, t, i, x)

def Tree.nat.get(~V: Data, t: Tr.Tree<Maybe<&2, V>>, i: Nat) -> Maybe<&2, V>:
  Tree.nat.at(~Maybe<&2, V>, ~None{}, t, i)

def Tree.nat.add(~V: Data, t: Tr.Tree<Maybe<&2, V>>, i: Nat, v: V) -> Tr.Tree<Maybe<&2, V>>:
  Tree.nat.set(~Maybe<&2, V>, ~None{}, t, i, Some{v})
