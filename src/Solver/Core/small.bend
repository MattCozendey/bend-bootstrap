import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Theory/live.bend as Lv
import ../../Compiler/Names/impl.bend as Nm
import ./impl.bend as C
import ./solver_laws.bend as Sl
import ./rest.bend as Y

# A small book for one def
# ========================
#
# To ask the core about one def k, it gets few defs, and a head in place of each body that the check does not need
# (Small.of). A 1 then holds in each book that has these defs, with any bodies for the heads (./proofs/small_law.bend).
# So the choice of the defs and of the real bodies can be a guess: a bad one can cost the 1, and never gives a wrong
# one. What the last check of k read is a good guess (Said.of).

# The book
# --------

# reals: the names of the defs that keep their bodies, beside k. The flags are those of Sl.Def.headed
def Defs.small(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +reals: Nm.Trie<Bool>, +plain: Bool) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{+j, T, v, o}, rest}:
      Con{Sl.Def.headed(Bool.not(Bool.or(Sd.Name.is_eq(j, k), Y.Marks.has(j, reals))), plain, j, T, v, o), Defs.small(rest, k, reals, plain)}

# the small book of the defs ds, which come in the order of their book
def Small.of(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, reals: Nm.Trie<Bool>) -> List<&2, Bk.Def>:
  Defs.small(ds, k, reals, Sl.Defs.is_opaque(ds, k))

# where k is in a small book: the def to ask for
def Small.at(small: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> Maybe<&2, Nat>:
  Lv.Book.index(small, k)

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

# ks: the names of the defs of which the check read the type or the body, and k. reals: those of which it read the body
type Said is Data:
  Said{ks: List<&2, List<&2, Word(8n)>>, reals: Nm.Trie<Bool>, short: Bool}

def Said.type(is_read: Bool, k: List<&2, Word(8n)>, ks: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match is_read:
    case True{}:
      Con{k, ks}
    case False{}:
      ks

def Said.body(is_read: Bool, +k: List<&2, Word(8n)>, reals: Nm.Trie<Bool>) -> Nm.Trie<Bool>:
  match is_read:
    case True{}:
      Y.Marks.put(k, reals)
    case False{}:
      reals

def Said.after(v: Array<U32> & U32, t: Bool, go: Array<U32> -> Bool -> Bool -> Said) -> Said:
  (marks, v) = v
  go(marks, t, U32.is_eq(v, 1))

# the marks at i and after it, and then the defs after this one
def Said.next(t: Array<U32> & U32, i: U32, go: Array<U32> -> Bool -> Bool -> Said) -> Said:
  (marks, t) = t
  Said.after(Array.get(U32, marks, U32.inc(i)), U32.is_eq(t, 1), go)

def Said.go(ds: List<&2, Bk.Def>, +i: U32, +k: List<&2, Word(8n)>, m: Marks, ks: List<&2, List<&2, Word(8n)>>, reals: Nm.Trie<Bool>) -> Said:
  match ds m:
    case Nil{} Marks{_, short}:
      Said{ks, reals, short}
    case Con{Bk.Def{+j, _, _, _}, rest} Marks{marks, short}:
      Said.next(Array.get(U32, marks, i), i, marks => t => +v =>
        Said.go(rest, U32.add(i, 2), k, Marks{marks, short}, Said.type(Bool.or(Sd.Name.is_eq(j, k), Bool.or(t, v)), j, ks), Said.body(v, j, reals)))

# ds: the book of the last check, which was one of k. bs: the reply to R after it
def Said.of(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, bs: List<&2, Word(8n)>) -> Said:
  Said.go(ds, 0, k, Marks.of(bs, ds), Nil{}, Nm.Trie.empty{})
