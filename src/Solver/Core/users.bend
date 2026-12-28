import Base
import ../../Compiler/Names/impl.bend as Nm
import ../../Theory/impl.bend as Th
import ./rest.bend as Y

# Who names a name
# ================
#
# The index of the book from a name to the defs that name it. With it an edit finds what rests on the changed def, and
# does not look at the rest of the book (Users.gone). The index can have too many: a def that named the name before an
# edit stays there, so each one is looked up in the index of the names (Y.Index) again.

def Users.get(+k: List<&2, Word(8n)>, by: Nm.Trie<List<&2, List<&2, Word(8n)>>>) -> List<&2, List<&2, Word(8n)>>:
  Y.Refs.list(Nm.Trie.get(List<&2, List<&2, Word(8n)>>, k, by))

def Users.put.if(is_in: Bool, j: List<&2, Word(8n)>, +k: List<&2, Word(8n)>, js: List<&2, List<&2, Word(8n)>>, by: Nm.Trie<List<&2, List<&2, Word(8n)>>>) -> Nm.Trie<List<&2, List<&2, Word(8n)>>>:
  match is_in:
    case True{}:
      by
    case False{}:
      Nm.Trie.set(List<&2, List<&2, Word(8n)>>, k, Some{Con{j, js}}, by)

# is_new: j is in no list yet, so it is not looked for
def Users.has(is_new: Bool, js: List<&2, List<&2, Word(8n)>>, +j: List<&2, Word(8n)>) -> Bool:
  match is_new:
    case True{}:
      False{}
    case False{}:
      Th.Names.has(js, j)

# the def j names the names ks
def Users.put(is_new: Bool, +j: List<&2, Word(8n)>, ks: List<&2, List<&2, Word(8n)>>, +by: Nm.Trie<List<&2, List<&2, Word(8n)>>>) -> Nm.Trie<List<&2, List<&2, Word(8n)>>>:
  match ks:
    case Nil{}:
      by
    case Con{+k, rest}:
      +is_new = is_new
      +js = Users.get(k, by)
      Users.put(is_new, j, rest, Users.put.if(Users.has(is_new, js, j), j, k, js, by))

# refs: what each name names (Y.Index)
def Users.add(is_new: Bool, js: List<&2, List<&2, Word(8n)>>, +refs: Nm.Trie<List<&2, List<&2, Word(8n)>>>, by: Nm.Trie<List<&2, List<&2, Word(8n)>>>) -> Nm.Trie<List<&2, List<&2, Word(8n)>>>:
  match js:
    case Nil{}:
      by
    case Con{+j, rest}:
      +is_new = is_new
      Users.add(is_new, rest, refs, Users.put(is_new, j, Y.Refs.list(Nm.Trie.get(List<&2, List<&2, Word(8n)>>, j, refs)), by))

# What rests on a name
# --------------------

def Near.if(names: Bool, j: List<&2, Word(8n)>, rest: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match names:
    case True{}:
      Con{j, rest}
    case False{}:
      rest

# the ones of js that name k, and then more
def Users.near(js: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +refs: Nm.Trie<List<&2, List<&2, Word(8n)>>>, more: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match js:
    case Nil{}:
      more
    case Con{+j, rest}:
      Near.if(Th.Names.has(Y.Refs.list(Nm.Trie.get(List<&2, List<&2, Word(8n)>>, j, refs)), k), j, Users.near(rest, k, refs, more))

def Todo.if(is_in: Bool, more: List<&2, List<&2, Word(8n)>>, near: Unit -> List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match is_in:
    case True{}:
      more
    case False{}:
      near(Unit{})

# s, with the names todo and all that rests on them. At most n names are looked at
def Users.go(n: Nat, todo: List<&2, List<&2, Word(8n)>>, +s: Nm.Trie<Bool>, +by: Nm.Trie<List<&2, List<&2, Word(8n)>>>, +refs: Nm.Trie<List<&2, List<&2, Word(8n)>>>) -> Maybe<&2, Nm.Trie<Bool>>:
  match n todo:
    case _ Nil{}:
      Some{s}
    case 0n Con{_, _}:
      None{}
    case 1n+m Con{+k, +more}:
      Users.go(m, Todo.if(Y.Marks.has(k, s), more, u => Users.near(Users.get(k, by), k, refs, more)), Y.Marks.put(k, s), by, refs)

# how many users the index by has in all: with one more look than that, Users.go is never none
def Users.weight(by: Nm.Trie<List<&2, List<&2, Word(8n)>>>) -> Nat:
  match by:
    case Nm.Trie.empty{}:
      0n
    case Nm.Trie.node{_, _, v, lo, hi}:
      Nat.add(List.length(&2, List<&2, Word(8n)>, Y.Refs.list(v)), Nat.add(Users.weight(lo), Users.weight(hi)))

def Gone.if(m: Maybe<&2, Nm.Trie<Bool>>, again: Unit -> Maybe<&2, Nm.Trie<Bool>>) -> Maybe<&2, Nm.Trie<Bool>>:
  match m:
    case Some{s}:
      Some{s}
    case None{}:
      again(Unit{})

# the name k, and the defs that rest on it. It is none only when the index by is not there. The first walk has as many
# looks as names; only if they are too few, the walk counts the users and walks again
def Users.gone(by: Maybe<&2, Nm.Trie<List<&2, List<&2, Word(8n)>>>>, x: Y.Index, k: List<&2, Word(8n)>) -> Maybe<&2, Nm.Trie<Bool>>:
  match by x:
    case Some{+by} Y.Index{+refs, n}:
      +k = k
      Gone.if(Users.go(1n+n, [k], Nm.Trie.empty{}, by, refs), u => Users.go(1n+Users.weight(by), [k], Nm.Trie.empty{}, by, refs))
    case None{} _:
      None{}
