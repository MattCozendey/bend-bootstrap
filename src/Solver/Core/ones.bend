import Base
import ../../Compiler/Names/impl.bend as Nm

# The defs that the core accepted in a small book
# ===============================================
#
# A small book has some defs of the book, in their order: each one with its type, and with its body or a head in its
# place. A 1 there holds in each book that has the same small book in it (./proofs/small_law.bend). So it stays over
# each change that this small book does not have.

# s: the names of the small book, each with whether it had its body there. stands: the 1 holds. When it fell, s is what
# the last check used, so it is a guess for the next one
type One is Data:
  One{s: Nm.Trie<Bool>, stands: Bool}

def One.stands(o: Maybe<&2, One>) -> Bool:
  match o:
    case Some{One{_, stands}}:
      stands
    case None{}:
      False{}

# the def k has a 1 that stands
def Ones.has(ones: Nm.Trie<One>, +k: List<&2, Word(8n)>) -> Bool:
  One.stands(Nm.Trie.get(One, k, ones))

# whether the small book is still the same when the def n changes. m: how it has this def. typed: n has the type that it had
def Small.stays(m: Maybe<&2, Bool>, typed: Bool) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{body}:
      Bool.and(typed, Bool.not(body))

def One.change(o: Maybe<&2, One>, +n: List<&2, Word(8n)>, typed: Bool) -> Maybe<&2, One>:
  match o:
    case None{}:
      None{}
    case Some{One{+s, stands}}:
      Some{One{s, Bool.and(stands, Small.stays(Nm.Trie.get(Bool, n, s), typed))}}

# what stands after a change of the def n
def Ones.change(ones: Nm.Trie<One>, +n: List<&2, Word(8n)>, +typed: Bool) -> Nm.Trie<One>:
  match ones:
    case Nm.Trie.empty{}:
      Nm.Trie.empty{}
    case Nm.Trie.node{h, k, o, lo, hi}:
      Nm.Trie.node{h, k, One.change(o, n, typed), Ones.change(lo, n, typed), Ones.change(hi, n, typed)}
