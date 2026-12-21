# incremental trie: persistent map laws
# =====================================
#
# Core persistent map guarantees for Incremental/Trie/impl.bend:
#   1. trie_get_after_set: reading back the key just set returns Some{v}
#   2. trie_set_frame: setting k1 leaves every other key k2 != k1 unchanged
#   3. trie_get_after_del: reading back a deleted key returns None{}

import Base
import ./impl.bend as Tr

law trie_get_after_set:
  for -V: Data
  for +k: U32
  for +v: V
  for +t: Tr.Trie<V>
  {Tr.Trie.get(V, k, Tr.Trie.set(V, k, v, t)) == Some{v} : Maybe<&2, V>}

law trie_set_frame:
  for -V: Data
  for +k1: U32
  for +k2: U32
  for +v: V
  for +t: Tr.Trie<V>
  for neq: {k1 != k2 : U32}
  {Tr.Trie.get(V, k2, Tr.Trie.set(V, k1, v, t)) == Tr.Trie.get(V, k2, t) : Maybe<&2, V>}

law trie_get_after_del:
  for -V: Data
  for +k: U32
  for +t: Tr.Trie<V>
  {Tr.Trie.get(V, k, Tr.Trie.del(V, k, t)) == None{} : Maybe<&2, V>}
