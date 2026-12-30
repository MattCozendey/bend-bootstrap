import Base
import ../../Book/impl.bend as Bk
import ../../Theory/live.bend as Lv
import ../../Compiler/Names/impl.bend as Nm
import ./solver_laws.bend as Sl
import ./rest.bend as Y
import ./shelf.bend as Sh

# A small book for some defs
# ==========================
#
# To ask the core about some defs, it gets few defs, and a head in place of each body that the check does not need
# (Small.book). A 1 then holds in each book that has these defs, with any bodies for the heads (./proofs/small_law.bend).
# So the choice of the real bodies can be a guess: a bad one can cost the 1, and never gives a wrong one. What the last
# check of the defs read is a good guess (Ones.read of ./solver.bend).

# The names
# ---------

# s, with True for each of the names
def Names.all(ks: List<&2, List<&2, Word(8n)>>, s: Nm.Trie<Bool>) -> Nm.Trie<Bool>:
  match ks:
    case Nil{}:
      s
    case Con{k, rest}:
      Nm.Trie.set(Bool, k, Some{True{}}, Names.all(rest, s))

# the defs of these names, in the order of the book. Only these are looked at
def Shelf.names(x: Sh.Shelf, +ks: List<&2, List<&2, Word(8n)>>) -> List<&2, Bk.Def>:
  Sh.Shelf.take(x, ks, Names.all(ks, Nm.Trie.empty{}))

# x, and what the types name, and with is_real the bodies too
def Defs.seen(ds: List<&2, Bk.Def>, +is_real: Bool, x: Y.Seen) -> Y.Seen:
  match ds is_real:
    case Nil{} _:
      x
    case Con{Bk.Def{_, T, v, _}, rest} True{}:
      Defs.seen(rest, True{}, Y.Term.seen(v, Y.Term.seen(T, x)))
    case Con{Bk.Def{_, T, _, _}, rest} False{}:
      Defs.seen(rest, False{}, Y.Term.seen(T, x))

# x: the names to look at, and the set of all that were seen. out: the names that were looked at. n: at most so many looks
def Needs.go(n: Nat, x: Y.Seen, +real: Nm.Trie<Bool>, +book: Sh.Shelf, out: List<&2, List<&2, Word(8n)>>) -> Maybe<&2, List<&2, List<&2, Word(8n)>>>:
  match n x:
    case _ Y.Seen{Nil{}, _}:
      Some{out}
    case 0n Y.Seen{Con{_, _}, _}:
      None{}
    case 1n+m Y.Seen{Con{+k, ks}, s}:
      Needs.go(m, Defs.seen(Shelf.names(book, [k]), Y.Marks.has(k, real), Y.Seen{ks, s}), real, book, Con{k, out})

def Index.n(x: Y.Index) -> Nat:
  match x:
    case Y.Index{_, n}:
      n

# These names and all that they need: what each type names, and what each real body names. The cost is that of the small
# book. None: there were more looks than the book has defs
def Small.names(+ks: List<&2, List<&2, Word(8n)>>, real: Nm.Trie<Bool>, +book: Sh.Shelf) -> Maybe<&2, List<&2, List<&2, Word(8n)>>>:
  Needs.go(
    Nat.add(List.length(&2, List<&2, Word(8n)>, ks), Index.n(Sh.Shelf.x(book))), Y.Seen{ks, Names.all(ks, Nm.Trie.empty{})}, real, book,
    Nil{})

# what the 1s of a small book rest on: each of its names, with whether the def has its body there
def Small.marks(ks: List<&2, List<&2, Word(8n)>>, +real: Nm.Trie<Bool>) -> Nm.Trie<Bool>:
  match ks:
    case Nil{}:
      Nm.Trie.empty{}
    case Con{+k, rest}:
      Nm.Trie.set(Bool, k, Some{Y.Marks.has(k, real)}, Small.marks(rest, real))

# The book
# --------

# Some def that has its body is opaque. The core unfolds such a def only when it checks an opaque one, and then it would
# unfold the heads too
def Defs.is_open.go(ds: List<&2, Bk.Def>, b: Bool, +real: Nm.Trie<Bool>) -> Bool:
  match ds b:
    case _ True{}: True{}
    case Nil{} False{}: False{}
    case Con{Bk.Def{_, _, _, False{}}, rest} False{}: Defs.is_open.go(rest, False{}, real)
    case Con{Bk.Def{k, _, _, True{}}, rest} False{}: Defs.is_open.go(rest, Y.Marks.has(k, real), real)

def Defs.is_open(ds: List<&2, Bk.Def>, +real: Nm.Trie<Bool>) -> Bool:
  Defs.is_open.go(ds, False{}, real)

# plain: only the heads are opaque (Sl.Def.headed)
def Defs.small(ds: List<&2, Bk.Def>, +real: Nm.Trie<Bool>, +plain: Bool) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{+k, T, v, o}, rest}:
      Con{Sl.Def.headed(Bool.not(Y.Marks.has(k, real)), plain, k, T, v, o), Defs.small(rest, real, plain)}

# the defs, each with its body or a head
def Defs.made(+ds: List<&2, Bk.Def>, +real: Nm.Trie<Bool>) -> List<&2, Bk.Def>:
  Defs.small(ds, real, Defs.is_open(ds, real))

def Small.book(+ks: List<&2, List<&2, Word(8n)>>, +real: Nm.Trie<Bool>, x: Sh.Shelf) -> List<&2, Bk.Def>:
  Defs.made(Shelf.names(x, ks), real)

# where k is in a small book: the def to ask for
def Small.at(small: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Maybe<&2, Nat>:
  Lv.Book.index(small, k)
