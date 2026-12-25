import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Theory/live.bend as Lv
import ../../../Theory/proofs/part_book.bend as Pb
import ../../spec.bend as D
import ../laws.bend as L
import ../small.bend as Sb
import ./heads_typed.bend as Hd

# A small book for one def
# ========================
#
#   Law.Small    a def that the core accepts in a small book is good in each book that has the defs of the small one
#   Law.Made     what Small.of of ../small.bend makes is such a small book, for any choice of names and real bodies
#   Law.Stands   when each def of a book was accepted so, at any time, the book is good, as in Law.Book
#
# The small book S of a book ds has the defs of the names ks, in their order. Each has the type that it has in ds, and
# the same body, or a head in its place: its own name. The body that ds has for a head can be any. The flags can differ.
# S can lack names that its defs use, and nothing is asked of the other defs of ds.
#
# So one answer stays for all later books in which the defs of S have these types, these bodies and this order. The
# answer rests on the type alone of a head.

def Name() -> Data:
  List<&2, Word(8n)>

# S is the small book of ds for the names ks, and the def i of ds has the index j in it
type Small<-S: List<&2, Bk.Def>, -j: Nat, -ds: List<&2, Bk.Def>, -i: Nat> is Data:
  Small{
    ks: List<&2, Name()>, hd: Hd.Heads(S, D.Defs.keep(ds, ks)),
    ek: {Pb.kept(ds, i, ks) == True{} : Bool}, ej: {j == Pb.rank(ds, i, ks) : Nat}}

def Law.Small() -> Type:
  @+S: List<&2, Bk.Def> -> @+j: Nat -> L.Found<S, j> -> @+ds: List<&2, Bk.Def> -> @+i: Nat -> Small<S, j, ds, i> -> L.Good<ds, i>

# ks and reals can be any. The def k that the core is asked for in the small book is the first of its name in ds
def Law.Made() -> Type:
  @+ds: List<&2, Bk.Def> -> @+ks: List<&2, Name()> -> @+k: Name() -> @+reals: Nm.Trie<Bool> -> @+j: Nat ->
    {Sb.Small.at(Sb.Small.of(D.Defs.keep(ds, ks), k, reals), k) == Some{j} : Maybe<&2, Nat>} ->
    Sigma<&2, &2, Nat, i => Sigma<&2, &2, {Lv.Book.index(ds, k) == Some{i} : Maybe<&2, Nat>}, _ => Small<Sb.Small.of(D.Defs.keep(ds, ks), k, reals), j, ds, i>>>

# the core accepted the def i of ds in a small book of ds
type Stands<-ds: List<&2, Bk.Def>, -i: Nat> is Data:
  Stands{S: List<&2, Bk.Def>, j: Nat, f: L.Found<S, j>, s: Small<S, j, ds, i>}

# the same for each of the first n defs, as L.Founds
def StandsAll(-ds: List<&2, Bk.Def>, n: Nat) -> Data:
  match n:
    case 0n:
      Unit
    case 1n++p:
      Sigma<&2, &2, Stands<ds, p>, _ => StandsAll(ds, p)>

def Law.Stands() -> Type:
  @+ds: List<&2, Bk.Def> -> StandsAll(ds, List.length(&2, Bk.Def, ds)) -> Sigma<D.Defs.Good(ds, 0n, ds), _ => L.Defs.Distinct(ds)>
