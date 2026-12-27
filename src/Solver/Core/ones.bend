import Base
import ../../Compiler/Names/impl.bend as Nm

# The defs that the core accepted in a small book
# ===============================================
#
# A small book has some defs of the book, in their order: each one with its type, and with its body or a head in its
# place. A 1 there holds in each book that has the same small book in it (./proofs/small_law.bend). So it stays over
# each change that this small book does not have.

# s: the names of the small book, each with whether it had its body there. stands: the 1 holds. shown: the defs whose bodies
# the last check read, so it is a guess for the next one
# kept: the core that stays, which got the whole book, said 1 of the def. Its book has all bodies, so a 1 there goes with
# any change
type One is Data:
  One{s: Nm.Trie<Bool>, shown: List<&2, List<&2, Word(8n)>>, stands: Bool}
  One.kept{}

def One.stands(o: Maybe<&2, One>) -> Bool:
  match o:
    case Some{One{_, _, stands}}:
      stands
    case Some{One.kept{}}:
      True{}
    case None{}:
      False{}

def One.is_kept(o: Maybe<&2, One>) -> Bool:
  match o:
    case Some{One.kept{}}:
      True{}
    case _:
      False{}

# the def k has a 1 of the core that stays
def Ones.kept(ones: Nm.Trie<One>, +k: List<&2, Word(8n)>) -> Bool:
  One.is_kept(Nm.Trie.get(One, k, ones))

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
    case Some{One{+s, shown, stands}}:
      Some{One{s, shown, Bool.and(stands, Small.stays(Nm.Trie.get(Bool, n, s), typed))}}
    case Some{One.kept{}}:
      None{}

# what stands after a change of the def n
def Ones.change(ones: Nm.Trie<One>, +n: List<&2, Word(8n)>, +typed: Bool) -> Nm.Trie<One>:
  match ones:
    case Nm.Trie.empty{}:
      Nm.Trie.empty{}
    case Nm.Trie.node{h, k, o, lo, hi}:
      Nm.Trie.node{h, k, One.change(o, n, typed), Ones.change(lo, n, typed), Ones.change(hi, n, typed)}

# a 1 in the small book s. A 1 of the core that stays is the stronger one, and stays
def One.stand(o: Maybe<&2, One>, s: Nm.Trie<Bool>) -> One:
  match o:
    case Some{One{_, shown, _}}:
      One{s, shown, True{}}
    case Some{One.kept{}}:
      One.kept{}
    case None{}:
      One{s, Nil{}, True{}}

def One.read(o: Maybe<&2, One>, shown: List<&2, List<&2, Word(8n)>>) -> One:
  match o:
    case Some{One{s, _, stands}}:
      One{s, shown, stands}
    case Some{One.kept{}}:
      One.kept{}
    case None{}:
      One{Nm.Trie.empty{}, shown, False{}}

# the last check of the def k read the bodies of shown
def Ones.read(+ones: Nm.Trie<One>, +k: List<&2, Word(8n)>, shown: List<&2, List<&2, Word(8n)>>) -> Nm.Trie<One>:
  Nm.Trie.set(One, k, Some{One.read(Nm.Trie.get(One, k, ones), shown)}, ones)

def Ones.more.if(o: Maybe<&2, One>, k: List<&2, Word(8n)>, ks: List<&2, List<&2, Word(8n)>>, ones: Nm.Trie<One>) -> Nm.Trie<One>:
  match o:
    case Some{One{s, shown, stands}}:
      Nm.Trie.set(One, k, Some{One{s, List.append(&2, List<&2, Word(8n)>, ks, shown), stands}}, ones)
    case _:
      ones

# the next check of the def k can read these bodies too
def Ones.more(+ones: Nm.Trie<One>, +k: List<&2, Word(8n)>, ks: List<&2, List<&2, Word(8n)>>) -> Nm.Trie<One>:
  Ones.more.if(Nm.Trie.get(One, k, ones), k, ks, ones)
