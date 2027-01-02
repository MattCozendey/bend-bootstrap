# names for the terms that the proofs of this area write again and again

import Base
import ../Book/impl.bend as Im
import ../Compiler/Names/impl.bend as Im2

def is_some.of2(k: List<&2, Word(8n)>, t: Im2.Trie<Unit>) -> Bool:
  Maybe.is_some(&2, Unit, Im2.Trie.get(Unit, k, t))

def set.of2(k: List<&2, Word(8n)>, s: Im2.Trie<Unit>) -> Im2.Trie<Unit>:
  Im2.Trie.set(Unit, k, Some{Unit{}}, s)

def append.of2(pre: List<&2, Im.Def>, d: Im.Def, rest: List<&2, Im.Def>) -> List<&2,  Im.Def>:
  List.append(&2, Im.Def, pre, Con{d, rest})

