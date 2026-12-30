import Base
import ../../Shared/shared.bend as Sd

# Names
# =====
#
# A map from names (lists of bytes) to Data. It is a binary tree: the bits of a
# name's hash, the lowest one first, say which way to go, and the name is at the
# first node on this way that has it. So a way can hold names of any hashes, and
# only the comparison of the names counts.

type Trie<-V: Data> is Data:
  Trie.empty{}
  # the name k, whose hash is h
  Trie.node{h: U32, k: List<&2, Word(8n)>, v: Maybe<&2, V>, lo: Trie<V>, hi: Trie<V>}

# Hashes
# ------

def Name.hash.go(k: List<&2, Word(8n)>, h: U32) -> U32:
  match k:
    case Nil{}:
      h
    case Con{b, rest}:
      Name.hash.go(rest, U32.mul(U32.xor(h, Sd.Byte.to_u32(b)), 16777619))

# the high bits of FNV-1a are the good ones
def Hash.end(+h: U32) -> U32:
  U32.xor(h, U32.shrn(h, 15n))

def Name.hash(k: List<&2, Word(8n)>) -> U32:
  Hash.end(Name.hash.go(k, 2166136261))

# Ways
# ----

def Same.if(same: Bool, j: List<&2, Word(8n)>, k: List<&2, Word(8n)>) -> Bool:
  match same:
    case True{}:
      Sd.Name.same(j, k)
    case False{}:
      False{}

# whether a node with the hash i and the name j has the name k, whose hash is h
def Node.has(i: U32, j: List<&2, Word(8n)>, h: U32, k: List<&2, Word(8n)>) -> Bool:
  Same.if(U32.is_eq(i, h), j, k)

# whether the lowest bit of b is 0
def Bit.is_zero(b: U32) -> Bool:
  U32.is_zero(U32.and(b, 1))

# Look
# ----

# the value v at a node, or what follows on the way: lo, or hi
def Find.if(-V: Data, has: Bool, zero: Bool, v: Maybe<&2, V>, lo: Unit -> Maybe<&2, V>, hi: Unit -> Maybe<&2, V>) -> Maybe<&2, V>:
  match has zero:
    case True{} _:
      v
    case False{} True{}:
      lo(Unit{})
    case False{} False{}:
      hi(Unit{})

# b: the bits of h that are left
def Trie.find(-V: Data, t: Trie<V>, +b: U32, +h: U32, +k: List<&2, Word(8n)>) -> Maybe<&2, V>:
  match t:
    case Trie.empty{}:
      None{}
    case Trie.node{i, j, v, lo, hi}:
      Find.if(V, Node.has(i, j, h, k), Bit.is_zero(b), v, u => Trie.find(V, lo, U32.shr(b), h, k), u => Trie.find(V, hi, U32.shr(b), h, k))

# The caller already has the hash when one name visits several maps.
def Trie.hashed(-V: Data, k: List<&2, Word(8n)>, t: Trie<V>, +h: U32) -> Maybe<&2, V>:
  match t:
    case Trie.empty{}:
      None{}
    case Trie.node{i, j, v, lo, hi}:
      Trie.find(V, Trie.node{i, j, v, lo, hi}, h, h, k)

def Trie.get(-V: Data, +k: List<&2, Word(8n)>, t: Trie<V>) -> Maybe<&2, V>:
  Trie.hashed(V, k, t, Name.hash(k))

# Change
# ------

def Put.if(-V: Data, has: Bool, zero: Bool, here: Unit -> Trie<V>, lo: Unit -> Trie<V>, hi: Unit -> Trie<V>) -> Trie<V>:
  match has zero:
    case True{} _:
      here(Unit{})
    case False{} True{}:
      lo(Unit{})
    case False{} False{}:
      hi(Unit{})

def Trie.put(-V: Data, t: Trie<V>, +b: U32, +h: U32, +k: List<&2, Word(8n)>, +v: Maybe<&2, V>) -> Trie<V>:
  match t:
    case Trie.empty{}:
      Trie.node{h, k, v, Trie.empty{}, Trie.empty{}}
    case Trie.node{+i, +j, +u, +lo, +hi}:
      Put.if(V, Node.has(i, j, h, k), Bit.is_zero(b),
        x => Trie.node{i, j, v, lo, hi},
        x => Trie.node{i, j, u, Trie.put(V, lo, U32.shr(b), h, k, v), hi},
        x => Trie.node{i, j, u, lo, Trie.put(V, hi, U32.shr(b), h, k, v)})

# t with the value v of k
def Trie.set(-V: Data, +k: List<&2, Word(8n)>, v: Maybe<&2, V>, t: Trie<V>) -> Trie<V>:
  +h = Name.hash(k)
  Trie.put(V, t, h, h, k, v)
