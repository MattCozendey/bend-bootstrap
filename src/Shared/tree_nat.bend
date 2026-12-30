import Base
import ./tree.bend as Tr

# Trees indexed by Nat
# ====================
#
# Same canonical shape as Shared/tree.bend: 0 at the root, 1 + p at p / 2 on
# lo when p is even, else on hi. Reuses Shared/tree.bend's Tree and proofs.

def Nat.is_even(p: Nat) -> Bool:
  Nat.is_eq(Nat.mod(p, 2n), 0n)

def Tree.nat.at(~A: Data, ~z: A, t: Tr.Tree<A>, +i: Nat) -> A:
  match t i:
    case Tr.Tree.none{} _:
      z
    case Tr.Tree.node{x, _, _} 0n:
      x
    case Tr.Tree.node{_, +lo, +hi} 1n+(+p):
      Bool.pick(Unit -> A, Nat.is_even(p),
        u => Tree.nat.at(~A, ~z, lo, Nat.div(p, 2n)),
        u => Tree.nat.at(~A, ~z, hi, Nat.div(p, 2n)))(Unit{})

# n: strictly more steps than the path takes (1n + i always suffices)
def Tree.nat.put(~A: Data, ~z: A, n: Nat, t: Tr.Tree<A>, +i: Nat, +x: A) -> Tr.Tree<A>:
  match n t i:
    case 0n t0 _:
      t0
    case 1n+m Tr.Tree.none{} 0n:
      Tr.Tree.node{x, Tr.Tree.none{}, Tr.Tree.none{}}
    case 1n+(+m) Tr.Tree.none{} 1n+(+p):
      Bool.pick(Unit -> Tr.Tree<A>, Nat.is_even(p),
        u => Tr.Tree.node{z, Tree.nat.put(~A, ~z, m, Tr.Tree.none{}, Nat.div(p, 2n), x), Tr.Tree.none{}},
        u => Tr.Tree.node{z, Tr.Tree.none{}, Tree.nat.put(~A, ~z, m, Tr.Tree.none{}, Nat.div(p, 2n), x)})(Unit{})
    case 1n+m Tr.Tree.node{_, lo, hi} 0n:
      Tr.Tree.node{x, lo, hi}
    case 1n+(+m) Tr.Tree.node{+y, +lo, +hi} 1n+(+p):
      Bool.pick(Unit -> Tr.Tree<A>, Nat.is_even(p),
        u => Tr.Tree.node{y, Tree.nat.put(~A, ~z, m, lo, Nat.div(p, 2n), x), hi},
        u => Tr.Tree.node{y, lo, Tree.nat.put(~A, ~z, m, hi, Nat.div(p, 2n), x)})(Unit{})

def Tree.nat.set(~A: Data, ~z: A, t: Tr.Tree<A>, +i: Nat, x: A) -> Tr.Tree<A>:
  Tree.nat.put(~A, ~z, 1n+i, t, i, x)

def Tree.nat.get(~V: Data, t: Tr.Tree<Maybe<&2, V>>, i: Nat) -> Maybe<&2, V>:
  Tree.nat.at(~Maybe<&2, V>, ~None{}, t, i)

def Tree.nat.add(~V: Data, t: Tr.Tree<Maybe<&2, V>>, i: Nat, v: V) -> Tr.Tree<Maybe<&2, V>>:
  Tree.nat.set(~Maybe<&2, V>, ~None{}, t, i, Some{v})
