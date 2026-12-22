import Base

# Incremental.Trie
# ================
#
# Persistent binary radix trie keyed by Word(n) (instantiated at U32 = Word(32n)).
# O(32) worst-case lookup/update/delete, structural sharing across snapshots for
# multi-agent reads, and in-place mutation under Step 5's RC-with-reuse when rc==1.

type Trie<-V: Data> is Data:
  Trie.empty{}
  Trie.leaf{val: V}
  Trie.node{lo: Trie<V>, hi: Trie<V>}

def Trie.get_w(-V: Data, n: Nat, w: Word(n), t: Trie<V>) -> Maybe<&2, V>:
  match n w t:
    case _ _ Trie.empty{}:
      None{}
    case 0n WNil{} Trie.leaf{v}:
      Some{v}
    case 0n WNil{} Trie.node{_, _}:
      None{}
    case 1n+_ WCon{_, _} Trie.leaf{_}:
      None{}
    case 1n+p WCon{False{}, rest} Trie.node{lo, _}:
      Trie.get_w(V, p, rest, lo)
    case 1n+p WCon{True{}, rest} Trie.node{_, hi}:
      Trie.get_w(V, p, rest, hi)

def Trie.set_w(-V: Data, n: Nat, w: Word(n), v: V, t: Trie<V>) -> Trie<V>:
  match n w:
    case 0n WNil{}:
      Trie.leaf{v}
    case 1n+p WCon{False{}, rest}:
      match t:
        case Trie.node{lo, hi}:
          Trie.node{Trie.set_w(V, p, rest, v, lo), hi}
        case _:
          Trie.node{Trie.set_w(V, p, rest, v, Trie.empty{}), Trie.empty{}}
    case 1n+p WCon{True{}, rest}:
      match t:
        case Trie.node{lo, hi}:
          Trie.node{lo, Trie.set_w(V, p, rest, v, hi)}
        case _:
          Trie.node{Trie.empty{}, Trie.set_w(V, p, rest, v, Trie.empty{})}

def Trie.node_prune(-V: Data, lo: Trie<V>, hi: Trie<V>) -> Trie<V>:
  match lo hi:
    case Trie.empty{} Trie.empty{}:
      Trie.empty{}
    case a b:
      Trie.node{a, b}

def Trie.del_w(-V: Data, n: Nat, w: Word(n), t: Trie<V>) -> Trie<V>:
  match n w t:
    case _ _ Trie.empty{}:
      Trie.empty{}
    case 0n WNil{} _:
      Trie.empty{}
    case 1n+_ WCon{_, _} Trie.leaf{_}:
      Trie.empty{}
    case 1n+p WCon{False{}, rest} Trie.node{lo, hi}:
      Trie.node_prune(V, Trie.del_w(V, p, rest, lo), hi)
    case 1n+p WCon{True{}, rest} Trie.node{lo, hi}:
      Trie.node_prune(V, lo, Trie.del_w(V, p, rest, hi))

# U32 public interface
def Trie.get(-V: Data, k: U32, t: Trie<V>) -> Maybe<&2, V>:
  match k:
    case U32{w}:
      Trie.get_w(V, 32n, w, t)

def Trie.set(-V: Data, k: U32, v: V, t: Trie<V>) -> Trie<V>:
  match k:
    case U32{w}:
      Trie.set_w(V, 32n, w, v, t)

def Trie.del(-V: Data, k: U32, t: Trie<V>) -> Trie<V>:
  match k:
    case U32{w}:
      Trie.del_w(V, 32n, w, t)
