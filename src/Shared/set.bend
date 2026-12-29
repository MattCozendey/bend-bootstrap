import Base
import ./tree.bend as Tr

# Sets of U32
# ===========
#
# Canonical U32 set backed by Shared/tree.bend (Tree<Bool> with compile-time
# False default): shape depends only on membership, not insertion order, so
# sets built in parallel merge with Keys.union.

def Keys() -> Data:
  Tr.Tree<Bool>

def Keys.empty() -> Keys():
  Tr.Tree.none{}

def Keys.has(s: Keys(), k: U32) -> Bool:
  Tr.Tree.at(~Bool, ~False{}, s, k)

def Keys.add(s: Keys(), k: U32) -> Keys():
  Tr.Tree.set(~Bool, ~False{}, s, k, True{})

def Keys.del(s: Keys(), k: U32) -> Keys():
  Tr.Tree.set(~Bool, ~False{}, s, k, False{})

def Keys.union(a: Keys(), b: Keys()) -> Keys():
  Tr.Tree.merge(~Bool, ~Bool.or, a, b)

def Keys.adds(ks: List<&2, U32>, s: Keys()) -> Keys():
  match ks:
    case Nil{}:
      s
    case Con{k, r}:
      Keys.adds(r, Keys.add(s, k))

def Keys.of_list(ks: List<&2, U32>) -> Keys():
  Keys.adds(ks, Keys.empty())
