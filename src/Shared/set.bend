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

def Keys.is_empty(s: Keys()) -> Bool:
  match s:
    case Tr.Tree.none{}:
      True{}
    case Tr.Tree.node{_, _, _}:
      False{}

def Keys.to_list.go(t: Keys(), +at: U32, +by: U32, acc: List<&2, U32>) -> List<&2, U32>:
  match t:
    case Tr.Tree.none{}:
      acc
    case Tr.Tree.node{False{}, l, r}:
      +by2 = U32.add(by, by)
      Keys.to_list.go(l, U32.add(at, by), by2, Keys.to_list.go(r, U32.add(at, by2), by2, acc))
    case Tr.Tree.node{True{}, l, r}:
      +by2 = U32.add(by, by)
      Con{at, Keys.to_list.go(l, U32.add(at, by), by2, Keys.to_list.go(r, U32.add(at, by2), by2, acc))}

def Keys.to_list(s: Keys()) -> List<&2, U32>:
  Keys.to_list.go(s, 0, 1, Nil{})

def U32s.has.go(ks: List<&2, U32>, hit: Bool, +k: U32) -> Bool:
  match ks hit:
    case _ True{}:
      True{}
    case Nil{} False{}:
      False{}
    case Con{j, r} False{}:
      U32s.has.go(r, U32.is_eq(j, k), k)

def U32s.has(ks: List<&2, U32>, k: U32) -> Bool:
  U32s.has.go(ks, False{}, k)
