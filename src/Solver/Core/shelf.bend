import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Compiler/Names/impl.bend as Nm
import ../spec.bend as D
import ./solver_laws.bend as Sl
import ./rest.bend as Y
import ./users.bend as U

# A book on a shelf
# =================
#
# A book that is read once. To take some defs of it, or to put in other bodies, costs what these defs have, and the
# rest of the book is not looked at (Shelf.take, Shelf.with). The defs are the leaves of a tree, in their order, and
# each name has the ways to its leaves.

type Tree is Data:
  Tree.leaf{ds: List<&2, Bk.Def>}
  Tree.node{l: Tree, r: Tree}

# Some ways from the top of the tree. A way is a Bool for each step, True for the right. here: all that is below
type Ways is Data:
  Ways.none{}
  Ways.here{}
  Ways.node{l: Ways, r: Ways}

# at: for each name of a def, the ways to the leaves that have it. x: what the defs name. by: the
# defs that name a name, once an edit has asked for them (Shelf.users)
type Shelf is Data:
  Shelf{t: Tree, at: Nm.Trie<List<&2, List<&2, Bool>>>, x: Y.Index, by: Maybe<&2, Nm.Trie<List<&2, List<&2, Word(8n)>>>>}

def Shelf.x(s: Shelf) -> Y.Index:
  match s:
    case Shelf{_, _, x, _}:
      x

# The tree of a book
# ------------------

type Split is Data:
  Split{ds: List<&2, Bk.Def>, rest: List<&2, Bk.Def>}

def Split.put(d: Bk.Def, x: Split) -> Split:
  match x:
    case Split{ds, rest}:
      Split{Con{d, ds}, rest}

# the first n defs
def Defs.split(n: Nat, ds: List<&2, Bk.Def>) -> Split:
  match n ds:
    case 1n+m Con{d, rest}:
      Split.put(d, Defs.split(m, rest))
    case _ ds:
      Split{Nil{}, ds}

# a tree, and the defs that it has not
type Built is Data:
  Built{t: Tree, rest: List<&2, Bk.Def>}

def Split.leaf(x: Split) -> Built:
  match x:
    case Split{ds, rest}:
      Built{Tree.leaf{ds}, rest}

def Built.right(l: Tree, x: Built) -> Built:
  match x:
    case Built{r, rest}:
      Built{Tree.node{l, r}, rest}

def Built.left(x: Built, right: List<&2, Bk.Def> -> Built) -> Built:
  match x:
    case Built{l, rest}:
      Built.right(l, right(rest))

# four defs for each leaf
def Tree.build(n: Nat, ds: List<&2, Bk.Def>) -> Built:
  match n ds:
    case _ Nil{}:
      Built{Tree.leaf{Nil{}}, Nil{}}
    case 0n Con{d, rest}:
      Split.leaf(Defs.split(4n, Con{d, rest}))
    case 1n+(+m) Con{d, rest}:
      Built.left(Tree.build(m, Con{d, rest}), ds => Tree.build(m, ds))

def Built.whole(x: Built) -> Tree:
  match x:
    case Built{t, Nil{}}:
      t
    case Built{t, Con{d, rest}}:
      Tree.node{t, Tree.leaf{Con{d, rest}}}

# how deep the tree of n defs is, at most m. small: one leaf has them
def Depth(m: Nat, small: Bool, +n: U32) -> Nat:
  match m small:
    case 1n+m False{}:
      +half = U32.shr(U32.inc(n))
      1n+Depth(m, U32.is_le(half, 4), half)
    case _ _:
      0n

# The last leaf is empty, and new defs at the end go there (Tree.end)
def Tree.of(+ds: List<&2, Bk.Def>) -> Tree:
  +n = U32.from_nat(List.length(&2, Bk.Def, ds))
  Tree.node{Built.whole(Tree.build(Depth(32n, U32.is_le(n, 4), n), ds)), Tree.leaf{Nil{}}}

# all defs, and then more
def Tree.defs(t: Tree, more: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match t:
    case Tree.leaf{ds}:
      List.append(&2, Bk.Def, ds, more)
    case Tree.node{l, r}:
      Tree.defs(l, Tree.defs(r, more))

# Ways
# ----

def Way.back(back: List<&2, Bool>, way: List<&2, Bool>) -> List<&2, Bool>:
  match back:
    case Nil{}:
      way
    case Con{b, rest}:
      Way.back(rest, Con{b, way})

def At.list(m: Maybe<&2, List<&2, List<&2, Bool>>>) -> List<&2, List<&2, Bool>>:
  match m:
    case Some{ways}:
      ways
    case None{}:
      Nil{}

def At.get(at: Nm.Trie<List<&2, List<&2, Bool>>>, +k: List<&2, Word(8n)>) -> List<&2, List<&2, Bool>>:
  At.list(Nm.Trie.get(List<&2, List<&2, Bool>>, k, at))

def At.put(+at: Nm.Trie<List<&2, List<&2, Bool>>>, +k: List<&2, Word(8n)>, ways: List<&2, List<&2, Bool>>) -> Nm.Trie<List<&2, List<&2, Bool>>>:
  Nm.Trie.set(List<&2, List<&2, Bool>>, k, Some{List.append(&2, List<&2, Bool>, ways, At.get(at, k))}, at)

def At.defs(ds: List<&2, Bk.Def>, +way: List<&2, Bool>, at: Nm.Trie<List<&2, List<&2, Bool>>>) -> Nm.Trie<List<&2, List<&2, Bool>>>:
  match ds:
    case Nil{}:
      at
    case Con{Bk.Def{k, _, _, _}, rest}:
      At.defs(rest, way, At.put(at, k, [way]))

# back: the way to the tree, its last step first
def At.of(t: Tree, +back: List<&2, Bool>, at: Nm.Trie<List<&2, List<&2, Bool>>>) -> Nm.Trie<List<&2, List<&2, Bool>>>:
  match t:
    case Tree.leaf{ds}:
      At.defs(ds, Way.back(back, Nil{}), at)
    case Tree.node{l, r}:
      At.of(l, Con{False{}, back}, At.of(r, Con{True{}, back}, at))

def Ways.put(way: List<&2, Bool>, w: Ways) -> Ways:
  match way w:
    case Nil{} _:
      Ways.here{}
    case Con{_, _} Ways.here{}:
      Ways.here{}
    case Con{False{}, rest} Ways.none{}:
      Ways.node{Ways.put(rest, Ways.none{}), Ways.none{}}
    case Con{True{}, rest} Ways.none{}:
      Ways.node{Ways.none{}, Ways.put(rest, Ways.none{})}
    case Con{False{}, rest} Ways.node{l, r}:
      Ways.node{Ways.put(rest, l), r}
    case Con{True{}, rest} Ways.node{l, r}:
      Ways.node{l, Ways.put(rest, r)}

def Ways.all(ways: List<&2, List<&2, Bool>>, w: Ways) -> Ways:
  match ways:
    case Nil{}:
      w
    case Con{way, rest}:
      Ways.put(way, Ways.all(rest, w))

def Ways.of(ks: List<&2, List<&2, Word(8n)>>, +at: Nm.Trie<List<&2, List<&2, Bool>>>) -> Ways:
  match ks:
    case Nil{}:
      Ways.none{}
    case Con{+k, rest}:
      Ways.all(At.get(at, k), Ways.of(rest, at))

# To take some defs
# -----------------

# D.Defs.keep, for the names of the set
def Defs.part(ds: List<&2, Bk.Def>, +s: Nm.Trie<Bool>) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{+k, T, v, o}, rest}:
      D.Defs.keep.if(Y.Marks.has(k, s), Bk.Def{k, T, v, o}, Defs.part(rest, s))

# the defs of the names s on the ways, and then more
def Tree.take(t: Tree, w: Ways, +s: Nm.Trie<Bool>, more: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match t w:
    case _ Ways.none{}:
      more
    case Tree.leaf{ds} _:
      List.append(&2, Bk.Def, Defs.part(ds, s), more)
    case Tree.node{l, r} Ways.here{}:
      Tree.take(l, Ways.here{}, s, Tree.take(r, Ways.here{}, s, more))
    case Tree.node{l, r} Ways.node{a, b}:
      Tree.take(l, a, s, Tree.take(r, b, s, more))

# the defs of the names ks, in the order of the book. s: the set of ks
def Shelf.take(x: Shelf, ks: List<&2, List<&2, Word(8n)>>, s: Nm.Trie<Bool>) -> List<&2, Bk.Def>:
  match x:
    case Shelf{t, at, _, _}:
      Tree.take(t, Ways.of(ks, at), s, Nil{})

def Shelf.defs(x: Shelf) -> List<&2, Bk.Def>:
  match x:
    case Shelf{t, _, _, _}:
      Tree.defs(t, Nil{})

def Shelf.of(+ds: List<&2, Bk.Def>) -> Shelf:
  +t = Tree.of(ds)
  Shelf{t, At.of(t, Nil{}, Nm.Trie.empty{}), Y.Index.of(ds), None{}}

# To put in bodies and new defs
# -----------------------------

# a new def, which stands before the def of the name k
type New is Data:
  New{d: Bk.Def, k: List<&2, Word(8n)>}

def Choice.get(cs: List<&2, Sl.Choice>, +k: List<&2, Word(8n)>, v: Bk.Term) -> Bk.Term:
  match cs:
    case Nil{}:
      v
    case Con{Sl.Choice{j, w}, rest}:
      D.World.body.if(Sd.Name.is_eq(j, k), w, Choice.get(rest, k, v))

def News.put.if(is_it: Bool, d: Bk.Def, rest: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match is_it:
    case True{}:
      Con{d, rest}
    case False{}:
      rest

# the new ones that stand before the def k
def News.put(new: List<&2, New>, +k: List<&2, Word(8n)>, rest: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match new:
    case Nil{}:
      rest
    case Con{New{d, j}, more}:
      News.put.if(Sd.Name.is_eq(j, k), d, News.put(more, k, rest))

# the defs with the bodies of the choices, and with the new ones
def Defs.with(ds: List<&2, Bk.Def>, +cs: List<&2, Sl.Choice>, +new: List<&2, New>) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{+k, T, v, o}, rest}:
      News.put(new, k, Con{Bk.Def{k, T, Choice.get(cs, k, v), o}, Defs.with(rest, cs, new)})

# Defs.with for the leaves on the ways
def Tree.with(t: Tree, w: Ways, +cs: List<&2, Sl.Choice>, +new: List<&2, New>) -> Tree:
  match t w:
    case t Ways.none{}:
      t
    case Tree.leaf{ds} _:
      Tree.leaf{Defs.with(ds, cs, new)}
    case Tree.node{l, r} Ways.here{}:
      Tree.node{Tree.with(l, Ways.here{}, cs, new), Tree.with(r, Ways.here{}, cs, new)}
    case Tree.node{l, r} Ways.node{a, b}:
      Tree.node{Tree.with(l, a, cs, new), Tree.with(r, b, cs, new)}

def Choices.names(cs: List<&2, Sl.Choice>) -> List<&2, List<&2, Word(8n)>>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{Sl.Choice{k, _}, rest}:
      Con{k, Choices.names(rest)}

def Def.name(d: Bk.Def) -> List<&2, Word(8n)>:
  match d:
    case Bk.Def{k, _, _, _}:
      k

def News.names(new: List<&2, New>) -> List<&2, List<&2, Word(8n)>>:
  match new:
    case Nil{}:
      Nil{}
    case Con{New{d, _}, rest}:
      Con{Def.name(d), News.names(rest)}

# the defs that the new ones stand before
def News.places(new: List<&2, New>) -> List<&2, List<&2, Word(8n)>>:
  match new:
    case Nil{}:
      Nil{}
    case Con{New{_, k}, rest}:
      Con{k, News.places(rest)}

# a new def is at the ways of the one that it stands before
def At.news(new: List<&2, New>, +old: Nm.Trie<List<&2, List<&2, Bool>>>, at: Nm.Trie<List<&2, List<&2, Bool>>>) -> Nm.Trie<List<&2, List<&2, Bool>>>:
  match new:
    case Nil{}:
      at
    case Con{New{d, k}, rest}:
      At.news(rest, old, At.put(at, Def.name(d), At.get(old, k)))

# what the defs of the names ks name, after a change of them
def Index.again(ks: List<&2, List<&2, Word(8n)>>, +t: Tree, +at: Nm.Trie<List<&2, List<&2, Bool>>>, x: Y.Index) -> Y.Index:
  match ks:
    case Nil{}:
      x
    case Con{+k, rest}:
      Index.again(rest, t, at, Y.Index.again(k, Tree.take(t, Ways.of([k], at), Y.Marks.put(k, Nm.Trie.empty{}), Nil{}), x))

def By.with(by: Maybe<&2, Nm.Trie<List<&2, List<&2, Word(8n)>>>>, ks: List<&2, List<&2, Word(8n)>>, x: Y.Index) -> Maybe<&2, Nm.Trie<List<&2, List<&2, Word(8n)>>>>:
  match by x:
    case Some{by} Y.Index{refs, _}:
      Some{U.Users.add(False{}, ks, refs, by)}
    case None{} _:
      None{}

def Shelf.at(t: Tree, at: Nm.Trie<List<&2, List<&2, Bool>>>, x: Y.Index, by: Maybe<&2, Nm.Trie<List<&2, List<&2, Word(8n)>>>>, +ks: List<&2, List<&2, Word(8n)>>) -> Shelf:
  +t = t
  +at = at
  +x2 = Index.again(ks, t, at, x)
  Shelf{t, at, x2, By.with(by, ks, x2)}

# The book with the bodies of the choices, and with the new defs. The old book
# stays as it is, and the new one shares with it all that did not change
def Shelf.with(x: Shelf, +cs: List<&2, Sl.Choice>, +new: List<&2, New>) -> Shelf:
  match x:
    case Shelf{t, +at, x, by}:
      +ks = Choices.names(cs)
      Shelf.at(Tree.with(t, Ways.of(List.append(&2, List<&2, Word(8n)>, News.places(new), ks), at), cs, new), At.news(new, at, at), x, by, List.append(&2, List<&2, Word(8n)>, News.names(new), ks))

# To put in a def at the end
# --------------------------

# whether there are less than n defs
def Defs.are_less(n: Nat, ds: List<&2, Bk.Def>) -> Bool:
  match n ds:
    case 0n _:
      False{}
    case 1n+_ Nil{}:
      True{}
    case 1n+m Con{_, rest}:
      Defs.are_less(m, rest)

# a tree, and the way to its new def
type Ended is Data:
  Ended{t: Tree, way: List<&2, Bool>}

def Ended.right(l: Tree, x: Ended) -> Ended:
  match x:
    case Ended{r, way}:
      Ended{Tree.node{l, r}, Con{True{}, way}}

# has_room: whether the last leaf with defs, ds, can have one more. If not, then d gets a leaf of its own
def Ended.last(has_room: Bool, ds: List<&2, Bk.Def>, d: Bk.Def) -> Ended:
  match has_room:
    case True{}:
      Ended{Tree.node{Tree.leaf{List.append(&2, Bk.Def, ds, [d])}, Tree.leaf{Nil{}}}, [False{}]}
    case False{}:
      Ended{Tree.node{Tree.leaf{ds}, Tree.node{Tree.leaf{[d]}, Tree.leaf{Nil{}}}}, [True{}, False{}]}

# The tree with the def d after all others. No other def gets another way, and the last leaf stays empty
def Tree.end(t: Tree, +d: Bk.Def) -> Ended:
  match t:
    case Tree.leaf{Nil{}}:
      Ended{Tree.node{Tree.leaf{[d]}, Tree.leaf{Nil{}}}, [False{}]}
    case Tree.leaf{Con{e, rest}}:
      Ended{Tree.leaf{List.append(&2, Bk.Def, Con{e, rest}, [d])}, Nil{}}
    case Tree.node{Tree.leaf{+ds}, Tree.leaf{Nil{}}}:
      Ended.last(Defs.are_less(64n, ds), ds, d)
    case Tree.node{l, r}:
      Ended.right(l, Tree.end(r, d))

def Shelf.ended(x: Ended, +n: List<&2, Word(8n)>, +at: Nm.Trie<List<&2, List<&2, Bool>>>, ix: Y.Index, by: Maybe<&2, Nm.Trie<List<&2, List<&2, Word(8n)>>>>) -> Shelf:
  match x:
    case Ended{t, way}:
      Shelf.at(t, At.put(at, n, [way]), ix, by, [n])

# the book with the def d after all others, also when the book has a def of its name
def Shelf.end(x: Shelf, +d: Bk.Def) -> Shelf:
  match x:
    case Shelf{t, at, ix, by}:
      Shelf.ended(Tree.end(t, d), Def.name(d), at, ix, by)

# To take a def out
# -----------------

# the tree without the defs of the name n. w: the ways to them
def Tree.less(t: Tree, w: Ways, +n: List<&2, Word(8n)>) -> Tree:
  match t w:
    case t Ways.none{}:
      t
    case Tree.leaf{ds} _:
      Tree.leaf{Sl.Defs.drop(ds, [n])}
    case Tree.node{l, r} Ways.here{}:
      Tree.node{Tree.less(l, Ways.here{}, n), Tree.less(r, Ways.here{}, n)}
    case Tree.node{l, r} Ways.node{a, b}:
      Tree.node{Tree.less(l, a, n), Tree.less(r, b, n)}

# by stays: a name can be in it that does not name the other one any more (Users.near looks)
def Shelf.less(x: Shelf, +n: List<&2, Word(8n)>) -> Shelf:
  match x:
    case Shelf{t, +at, Y.Index{refs, m}, by}:
      Shelf{Tree.less(t, Ways.of([n], at), n), Nm.Trie.set(List<&2, List<&2, Bool>>, n, None{}, at), Y.Index{Nm.Trie.set(List<&2, List<&2, Word(8n)>>, n, None{}, refs), m}, by}

# What rests on a def
# -------------------

def Users.of(by: Maybe<&2, Nm.Trie<List<&2, List<&2, Word(8n)>>>>, x: Y.Index, names: Unit -> List<&2, List<&2, Word(8n)>>) -> Maybe<&2, Nm.Trie<List<&2, List<&2, Word(8n)>>>>:
  match by x:
    case Some{by} _:
      Some{by}
    case None{} Y.Index{refs, _}:
      Some{U.Users.add(True{}, names(Unit{}), refs, Nm.Trie.empty{})}

# the same shelf, with the index of who names a name
def Shelf.users(x: Shelf) -> Shelf:
  match x:
    case Shelf{+t, at, +x, by}:
      Shelf{t, at, x, Users.of(by, x, u => Sl.Defs.names(Tree.defs(t, Nil{})))}

# the name k, and the defs that rest on it
def Shelf.gone(x: Shelf, k: List<&2, Word(8n)>) -> Maybe<&2, Nm.Trie<Bool>>:
  match x:
    case Shelf{_, _, x, by}:
      U.Users.gone(by, x, k)
