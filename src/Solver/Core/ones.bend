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
# kept: the core that stays, which got the whole book, said 1 of the def. It stays over each change of a def that it does
# not rest on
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

def Marks.less.if(out: Bool, v: Maybe<&2, Bool>) -> Maybe<&2, Bool>:
  match out:
    case True{}:
      None{}
    case False{}:
      v

# the names of s that are not in g
def Marks.less(s: Nm.Trie<Bool>, +g: Nm.Trie<Bool>) -> Nm.Trie<Bool>:
  match s:
    case Nm.Trie.empty{}:
      Nm.Trie.empty{}
    case Nm.Trie.node{h, +k, v, lo, hi}:
      Nm.Trie.node{h, k, Marks.less.if(Maybe.is_some(&2, Bool, Nm.Trie.get(Bool, k, g)), v), Marks.less(lo, g), Marks.less(hi, g)}

def Marks.cut(s: Nm.Trie<Bool>, gone: Maybe<&2, Nm.Trie<Bool>>) -> Nm.Trie<Bool>:
  match gone:
    case Some{g}:
      Marks.less(s, g)
    case None{}:
      s

# A 1 of a small book after the change. same: the small book stays the same. far: the def does not rest on the one that
# changes, so the small book without gone, which is all that rests on it, holds the def's check
def One.small(same: Bool, far: Bool, s: Nm.Trie<Bool>, shown: List<&2, List<&2, Word(8n)>>, stands: Bool, gone: Maybe<&2, Nm.Trie<Bool>>) -> Maybe<&2, One>:
  match same far:
    case True{} _:
      Some{One{s, shown, stands}}
    case False{} True{}:
      Some{One{Marks.cut(s, gone), shown, stands}}
    case False{} False{}:
      Some{One{s, shown, False{}}}

# far: the def does not rest on the one that changes. A 1 that stands stays then, of any kind; a 1 of a small book also
# stays when its small book stays the same. gone: the def that changes and all that rests on it, when it is known
def One.change(o: Maybe<&2, One>, +n: List<&2, Word(8n)>, typed: Bool, far: Bool, gone: Maybe<&2, Nm.Trie<Bool>>) -> Maybe<&2, One>:
  match o far:
    case None{} _:
      None{}
    case Some{One{+s, shown, stands}} far:
      One.small(Small.stays(Nm.Trie.get(Bool, n, s), typed), far, s, shown, stands, gone)
    case Some{One.kept{}} True{}:
      Some{One.kept{}}
    case Some{One.kept{}} False{}:
      None{}

# the def k is not one of gone, when it is known what rests on the def that changes
def Kept.far(gone: Maybe<&2, Nm.Trie<Bool>>, +k: List<&2, Word(8n)>) -> Bool:
  match gone:
    case Some{g}:
      Bool.not(Maybe.is_some(&2, Bool, Nm.Trie.get(Bool, k, g)))
    case None{}:
      False{}

# what stands after a change of the def n. gone: n and all that rests on it, when it is known
def Ones.change(ones: Nm.Trie<One>, +n: List<&2, Word(8n)>, +typed: Bool, +gone: Maybe<&2, Nm.Trie<Bool>>) -> Nm.Trie<One>:
  match ones:
    case Nm.Trie.empty{}:
      Nm.Trie.empty{}
    case Nm.Trie.node{h, +k, o, lo, hi}:
      Nm.Trie.node{h, k, One.change(o, n, typed, Kept.far(gone, k), gone), Ones.change(lo, n, typed, gone), Ones.change(hi, n, typed, gone)}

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
