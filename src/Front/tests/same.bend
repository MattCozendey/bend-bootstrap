import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Compiler/Names/impl.bend as Nm
import ../../Compiler/Facts/impl.bend as Fa
import ../../Solver/Core/write.bend as Wr
import ../Text/impl.bend as X

# Do two books say the same?
# ==========================
#
# main takes two books of one source, theirs and ours: the size of theirs in four bytes, the highest one first, and the
# bytes of each. Our solver gets one book: theirs, the defs that only ours has, and two claims for each def that is not the
# same in both: its types are equal, and so are its bodies. A name stands for the def of theirs in them. When all claims
# hold, a call gives the same in both books, since each step of it does. The result has a line for each def that the
# solver does not find, the letter that it says and the name, and for each def that only theirs has: - and the name.

# Names
# -----

# no name in a book has these bytes
def Name.type(k: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Con{Sd.Byte.from_u32(58), k}

def Name.body(k: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Con{Sd.Byte.from_u32(61), k}

# Claims
# ------

# an opaque def sees the bodies of the others
def Def.claim(k: List<&2, Word(8n)>, a: Bk.Term, b: Bk.Term, T: Bk.Term) -> Bk.Def:
  Bk.Def{k, Bk.Term.Eql{a, b, T}, Bk.Term.Rfl{}, True{}}

def Def.claims(d: Bk.Def, e: Bk.Def) -> List<&2, Bk.Def>:
  match d e:
    case Bk.Def{+k, +S, v, _} Bk.Def{_, T, w, _}:
      [Def.claim(Name.type(k), S, T, Bk.Term.Typ{Bk.Term.Lab{X.Bytes.of("Q1")}}), Def.claim(Name.body(k), v, w, S)]

# what the def d of ours adds to theirs
def Def.adds(their: Maybe<&2, Bk.Def>, +d: Bk.Def) -> List<&2, Bk.Def>:
  match their:
    case Some{+e}:
      Bool.pick(List<&2, Bk.Def>, Sd.Name.is_eq(Wr.Write.def(e, Nil{}), Wr.Write.def(d, Nil{})), Nil{}, Def.claims(e, d))
    case None{}:
      [d]

def Defs.trie(ds: List<&2, Bk.Def>, t: Nm.Trie<Bk.Def>) -> Nm.Trie<Bk.Def>:
  match ds:
    case Nil{}:
      t
    case Con{Bk.Def{+k, T, v, o}, r}:
      Defs.trie(r, Nm.Trie.set(Bk.Def, k, Some{Bk.Def{k, T, v, o}}, t))

def Defs.add(ds: List<&2, Bk.Def>, +theirs: Nm.Trie<Bk.Def>) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{+k, T, v, o}, r}:
      List.append(&2, Bk.Def, Def.adds(Nm.Trie.get(Bk.Def, k, theirs), Bk.Def{k, T, v, o}), Defs.add(r, theirs))

# a line for each def of ds that ours has not
def Defs.missing(ds: List<&2, Bk.Def>, +ours: Nm.Trie<Bk.Def>) -> List<&2, Word(8n)>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{+k, _, _, _}, r}:
      Bool.pick(List<&2, Word(8n)> -> List<&2, Word(8n)>, Maybe.is_some(&2, Bk.Def, Nm.Trie.get(Bk.Def, k, ours)), l => l,
        l => Con{Sd.Byte.from_u32(45), List.append(&2, Word(8n), k, Con{Sd.Byte.from_u32(10), l})})(Defs.missing(r, ours))

# The question
# ------------

def Marks.lines(ds: List<&2, Bk.Def>, bs: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match ds bs:
    case Con{Bk.Def{k, _, _, _}, r} Con{+b, s}:
      Bool.pick(List<&2, Word(8n)> -> List<&2, Word(8n)>, U32.is_eq(Sd.Byte.to_u32(b), 49), l => l,
        l => Con{b, List.append(&2, Word(8n), k, Con{Sd.Byte.from_u32(10), l})})(Marks.lines(r, s))
    case _ _:
      Nil{}

# n: how often the store may grow
def Same.ask(n: Nat, +rows: U32, +e: U32, +ds: List<&2, Bk.Def>) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      Marks.lines(ds, Fa.Book.marks(rows, e, ds, 0, U32.from_nat(List.length(&2, Bk.Def, ds))))
    case 1n+n:
      +bs = Fa.Book.marks(rows, e, ds, 0, U32.from_nat(List.length(&2, Bk.Def, ds)))
      Bool.pick(Unit -> List<&2, Word(8n)>, Fa.Marks.are_short(bs), u => Same.ask(n, U32.add(rows, 2), U32.add(e, 2), ds), u => Marks.lines(ds, bs))(Unit{})

def Same.start(+ds: List<&2, Bk.Def>) -> List<&2, Word(8n)>:
  +e = U32.max(Fa.Defs.log(ds), 16)
  Same.ask(3n, e, e, ds)

def Same.of(theirs: Maybe<List<&2, Bk.Def>>, ours: Maybe<List<&2, Bk.Def>>) -> List<&2, Word(8n)>:
  match theirs ours:
    case Some{+ds} Some{+es}:
      List.append(&2, Word(8n), Defs.missing(ds, Defs.trie(es, Nm.Trie.empty{})),
        Same.start(List.append(&2, Bk.Def, ds, Defs.add(es, Defs.trie(ds, Nm.Trie.empty{})))))
    case _ _:
      X.Bytes.of("no book")

def Same.split(n: Nat, +bs: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  +m = n
  Same.of(Bk.Book.read(List.take(&2, Word(8n), bs, m)), Bk.Book.read(List.drop(&2, Word(8n), bs, m)))

def Byte.up(n: U32, b: Word(8n)) -> U32:
  U32.or(U32.shln(n, 8n), Sd.Byte.to_u32(b))

def main(p: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match p:
    case Con{a, Con{b, Con{c, Con{d, r}}}}:
      Same.split(U32.to_nat(Byte.up(Byte.up(Byte.up(Sd.Byte.to_u32(a), b), c), d)), r)
    case _:
      Nil{}
