import Base

# Names
# =====
#
# A map from names (lists of bytes) to Data: a binary trie over a name's bits,
# lowest bit first. The value of a name is at the node that its bits lead to.

type Trie<-V: Data> is Data:
  Trie.empty{}
  Trie.node{v: Maybe<&2, V>, lo: Trie<V>, hi: Trie<V>}

def Trie.value(-V: Data, t: Trie<V>) -> Maybe<&2, V>:
  match t:
    case Trie.empty{}:
      None{}
    case Trie.node{v, _, _}:
      v

# the trie that the n bits w lead to
def Trie.down(-V: Data, n: Nat, w: Word(n), t: Trie<V>) -> Trie<V>:
  match n w t:
    case _ _ Trie.empty{}:
      Trie.empty{}
    case 0n _ t0:
      t0
    case 1n+p WCon{False{}, u} Trie.node{_, lo, _}:
      Trie.down(V, p, u, lo)
    case 1n+p WCon{True{}, u} Trie.node{_, _, hi}:
      Trie.down(V, p, u, hi)

def Trie.get(-V: Data, k: List<&2, Word(8n)>, t: Trie<V>) -> Maybe<&2, V>:
  match k:
    case Nil{}:
      Trie.value(V, t)
    case Con{b, rest}:
      Trie.get(V, rest, Trie.down(V, 8n, b, t))

def Trie.lo(-V: Data, t: Trie<V>) -> Trie<V>:
  match t:
    case Trie.empty{}:
      Trie.empty{}
    case Trie.node{_, lo, _}:
      lo

def Trie.hi(-V: Data, t: Trie<V>) -> Trie<V>:
  match t:
    case Trie.empty{}:
      Trie.empty{}
    case Trie.node{_, _, hi}:
      hi

# t with the trie s in place of the one that the n bits w lead to
def Trie.graft(-V: Data, n: Nat, w: Word(n), +t: Trie<V>, s: Trie<V>) -> Trie<V>:
  match n w:
    case 0n _:
      s
    case 1n+p WCon{False{}, u}:
      Trie.node{Trie.value(V, t), Trie.graft(V, p, u, Trie.lo(V, t), s), Trie.hi(V, t)}
    case 1n+p WCon{True{}, u}:
      Trie.node{Trie.value(V, t), Trie.lo(V, t), Trie.graft(V, p, u, Trie.hi(V, t), s)}

# t with the value v of k
def Trie.set(-V: Data, k: List<&2, Word(8n)>, v: Maybe<&2, V>, +t: Trie<V>) -> Trie<V>:
  match k:
    case Nil{}:
      Trie.node{v, Trie.lo(V, t), Trie.hi(V, t)}
    case Con{+b, rest}:
      Trie.graft(V, 8n, b, t, Trie.set(V, rest, v, Trie.down(V, 8n, b, t)))
