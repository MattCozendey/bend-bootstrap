import Base
import ../../Shared/shared.bend as Sd
import ../../Shared/bittree.bend as Bt

def Key() -> Data:
  Word(64n)

def Key.of(n: Nat) -> Key():
  Sd.Word.from_nat(64n, n)

def Key.n(k: Key()) -> Nat:
  Word.to_nat(64n, k)

def Index.get(~V: Data, t: Bt.BitTree<V>, k: Key()) -> Maybe<&2, V>:
  Bt.BitTree.get(V, 64n, k, t)

def Index.set(~V: Data, t: Bt.BitTree<V>, k: Key(), v: V) -> Bt.BitTree<V>:
  Bt.BitTree.set(V, 64n, k, v, t)

def Index.del(~V: Data, t: Bt.BitTree<V>, k: Key()) -> Bt.BitTree<V>:
  Bt.BitTree.del(V, 64n, k, t)
