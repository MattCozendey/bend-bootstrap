import Base
import ../../Book/impl.bend as Bk
import ../../Theory/live.bend as Lv
import ../../Compiler/Names/impl.bend as Nm
import ./impl.bend as C
import ./solver_laws.bend as Sl
import ./rest.bend as Y
import ./shelf.bend as Sh

# A small book for some defs
# ==========================
#
# To ask the core about some defs, it gets few defs, and a head in place of each body that the check does not need
# (Small.book). A 1 then holds in each book that has these defs, with any bodies for the heads (./proofs/small_law.bend).
# So the choice of the defs and of the real bodies can be a guess: a bad one can cost the 1, and never gives a wrong one.
# What the last check of the defs read is a good guess (Said.of), or all that the real bodies and the types name
# (Small.more).

# The book
# --------

# s, with b for each of the names
def Names.all(ks: List<&2, List<&2, Word(8n)>>, +b: Bool, s: Nm.Trie<Bool>) -> Nm.Trie<Bool>:
  match ks:
    case Nil{}:
      s
    case Con{k, rest}:
      Nm.Trie.set(Bool, k, Some{b}, Names.all(rest, b, s))

# The names of a small book: True for a def with its body, and False for a head. True where a name is in two of the lists
def Small.marks(asked: List<&2, List<&2, Word(8n)>>, shown: List<&2, List<&2, Word(8n)>>, more: List<&2, List<&2, Word(8n)>>) -> Nm.Trie<Bool>:
  Names.all(asked, True{}, Names.all(shown, True{}, Names.all(more, False{}, Nm.Trie.empty{})))

def Mark.is_real(m: Maybe<&2, Bool>) -> Bool:
  match m:
    case Some{b}:
      b
    case None{}:
      False{}

def Marks.is_real(+k: List<&2, Word(8n)>, s: Nm.Trie<Bool>) -> Bool:
  Mark.is_real(Nm.Trie.get(Bool, k, s))

# Some def that has its body is opaque. The core unfolds such a def only when it checks an opaque one, and then it would
# unfold the heads too
def Defs.is_open(ds: List<&2, Bk.Def>, +s: Nm.Trie<Bool>) -> Bool:
  match ds:
    case Nil{}:
      False{}
    case Con{Bk.Def{k, _, _, False{}}, rest}:
      Defs.is_open(rest, s)
    case Con{Bk.Def{k, _, _, True{}}, rest}:
      Bool.or(Marks.is_real(k, s), Defs.is_open(rest, s))

# plain: only the heads are opaque (Sl.Def.headed)
def Defs.small(ds: List<&2, Bk.Def>, +s: Nm.Trie<Bool>, +plain: Bool) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{+k, T, v, o}, rest}:
      Con{Sl.Def.headed(Bool.not(Marks.is_real(k, s)), plain, k, T, v, o), Defs.small(rest, s, plain)}

def Defs.made(+ds: List<&2, Bk.Def>, +s: Nm.Trie<Bool>) -> List<&2, Bk.Def>:
  Defs.small(ds, s, Defs.is_open(ds, s))

# s: what the 1s of the book rest on (Small.marks)
type Small is Data:
  Small{s: Nm.Trie<Bool>, ds: List<&2, Bk.Def>}

def Small.with(+ds: List<&2, Bk.Def>, +s: Nm.Trie<Bool>) -> Small:
  Small{s, Defs.made(ds, s)}

def Small.names(asked: List<&2, List<&2, Word(8n)>>, shown: List<&2, List<&2, Word(8n)>>, more: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  List.append(&2, List<&2, Word(8n)>, asked, List.append(&2, List<&2, Word(8n)>, shown, more))

def Shelf.names(x: Sh.Shelf, +ks: List<&2, List<&2, Word(8n)>>) -> List<&2, Bk.Def>:
  Sh.Shelf.take(x, ks, Names.all(ks, True{}, Nm.Trie.empty{}))

# The defs asked and shown have their bodies, and the defs more have a head. All are in the order of the book x, and
# only these are looked at
def Small.book(x: Sh.Shelf, +asked: List<&2, List<&2, Word(8n)>>, +shown: List<&2, List<&2, Word(8n)>>, +more: List<&2, List<&2, Word(8n)>>) -> Small:
  Small.with(Shelf.names(x, Small.names(asked, shown, more)), Small.marks(asked, shown, more))

# where k is in a small book: the def to ask for
def Small.at(small: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Maybe<&2, Nat>:
  Lv.Book.index(small, k)

# All that a small book needs
# ---------------------------

# the names of the types, and of the bodies when these are real, that are not in x
def Defs.seen(ds: List<&2, Bk.Def>, +is_real: Bool, x: Y.Seen) -> Y.Seen:
  match ds is_real:
    case Nil{} _:
      x
    case Con{Bk.Def{_, T, v, _}, rest} True{}:
      Defs.seen(rest, True{}, Y.Term.seen(v, Y.Term.seen(T, x)))
    case Con{Bk.Def{_, T, _, _}, rest} False{}:
      Defs.seen(rest, False{}, Y.Term.seen(T, x))

# the same for the defs of the names ks
def Names.seen(ks: List<&2, List<&2, Word(8n)>>, +book: Sh.Shelf, +s: Nm.Trie<Bool>, x: Y.Seen) -> Y.Seen:
  match ks:
    case Nil{}:
      x
    case Con{+k, rest}:
      Names.seen(rest, book, s, Defs.seen(Shelf.names(book, [k]), Marks.is_real(k, s), x))

# new: the names that were not looked at. out: the others
def More.go(n: Nat, new: Y.Seen, +book: Sh.Shelf, +s: Nm.Trie<Bool>, out: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match n new:
    case 0n _:
      out
    case 1n+_ Y.Seen{Nil{}, _}:
      out
    case 1n+m Y.Seen{Con{k, ks}, seen}:
      +new = {Con{k, ks} : List<&2, List<&2, Word(8n)>>}
      More.go(m, Names.seen(new, book, s, Y.Seen{Nil{}, seen}), book, s, List.append(&2, List<&2, Word(8n)>, new, out))

def Index.n(x: Y.Index) -> Nat:
  match x:
    case Y.Index{_, n}:
      n

# The defs asked, and all that they need when only these and the defs shown have bodies: what each type names, and what
# each real body names. The cost is that of the small book
def Small.more(+book: Sh.Shelf, +asked: List<&2, List<&2, Word(8n)>>, shown: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  More.go(1n+Index.n(Sh.Shelf.x(book)), Y.Seen{asked, Names.all(asked, True{}, Nm.Trie.empty{})}, book, Small.marks(asked, shown, Nil{}), Nil{})

# What a check read
# -----------------

# marks: 1 at 2 * i for a read of the type of the def i, and at 2 * i + 1 for one of its body. short: the check asked for
# a name that has no def there
type Marks is Type:
  Marks{marks: Array<U32>, short: Bool}

def Marks.put.if(is_short: Bool, x: U32, m: Marks) -> Marks:
  match is_short m:
    case True{} Marks{marks, _}:
      Marks{marks, True{}}
    case False{} Marks{marks, short}:
      Marks{Array.set(U32, marks, x, 1), short}

def Marks.put(+x: U32, m: Marks) -> Marks:
  Marks.put.if(U32.is_eq(x, 4294967295), x, m)

def Num.x(n: C.Num) -> U32:
  match n:
    case C.Num{x, _}:
      x

# the reply bs of the core to the command R
def Marks.read(bs: List<&2, Word(8n)>, m: Marks) -> Marks:
  match bs:
    case Con{a, Con{b, Con{c, Con{d, rest}}}}:
      Marks.read(rest, Marks.put(Num.x(C.Num.next([a, b, c, d])), m))
    case _:
      m

def Marks.of(bs: List<&2, Word(8n)>, ds: List<&2, Bk.Def>) -> Marks:
  Marks.read(bs, Marks{Array.new(U32, 2n+U32.log2(U32.from_nat(List.length(&2, Bk.Def, ds))), 0), False{}})

# shown: the names of the defs of which the check read the body. more: those of which it read only the type
type Said is Data:
  Said{shown: List<&2, List<&2, Word(8n)>>, more: List<&2, List<&2, Word(8n)>>, short: Bool}

def Said.put(t: Bool, v: Bool, k: List<&2, Word(8n)>, x: Said) -> Said:
  match t v x:
    case _ True{} Said{shown, more, short}:
      Said{Con{k, shown}, more, short}
    case True{} False{} Said{shown, more, short}:
      Said{shown, Con{k, more}, short}
    case False{} False{} x:
      x

def Said.after(v: Array<U32> & U32, t: Bool, go: Array<U32> -> Bool -> Bool -> Said) -> Said:
  (marks, v) = v
  go(marks, t, U32.is_eq(v, 1))

# the marks at i and after it, and then the defs after this one
def Said.next(t: Array<U32> & U32, i: U32, go: Array<U32> -> Bool -> Bool -> Said) -> Said:
  (marks, t) = t
  Said.after(Array.get(U32, marks, U32.inc(i)), U32.is_eq(t, 1), go)

def Said.go(ds: List<&2, Bk.Def>, +i: U32, m: Marks, x: Said) -> Said:
  match ds m x:
    case Nil{} Marks{_, short} Said{shown, more, _}:
      Said{shown, more, short}
    case Con{Bk.Def{k, _, _, _}, rest} Marks{marks, short} x:
      Said.next(Array.get(U32, marks, i), i, marks => t => v => Said.go(rest, U32.add(i, 2), Marks{marks, short}, Said.put(t, v, k, x)))

# ds: the book of the last check. bs: the reply to R after it
def Said.of(+ds: List<&2, Bk.Def>, bs: List<&2, Word(8n)>) -> Said:
  Said.go(ds, 0, Marks.of(bs, ds), Said{Nil{}, Nil{}, False{}})
