import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/live.bend as Lv
import ../../../Compiler/Names/impl.bend as Nm
import ../../spec.bend as D
import ../laws.bend as L
import ../solver_laws.bend as Sl
import ../rest.bend as Y
import ../shelf.bend as Sh
import ../small.bend as Sb
import ./heads_typed.bend as Hd
import ./small.bend as Sm
import ./shelf_tree.bend as Tr

# The small book for many defs
# ============================
#
#   Law.Made     take the defs of any names from a book, and give heads to any of them (Defs.made of ../small.bend). A def
#                that the core accepts in this is good in the book. The caller picks the names and the bodies as it likes
#
# This rests on nothing of the solver.

def Law.Made() -> Type:
  @+ds: List<&2, Bk.Def> -> @+ks: List<&2, List<&2, Word(8n)>> -> @+real: Nm.Trie<Bool> -> @+k: List<&2, Word(8n)> -> @+j: Nat -> L.Found<Sb.Defs.made(D.Defs.keep(ds, ks), real), j> ->
    {Sb.Small.at(Sb.Defs.made(D.Defs.keep(ds, ks), real), k) == Some{j} : Maybe<&2, Nat>} ->
    Sigma<&2, &1, Nat, i => Sigma<&2, &1, {Lv.Book.index(ds, k) == Some{i} : Maybe<&2, Nat>}, _ => L.Good<ds, i>>>

# The defs that are made
# ----------------------

def made_one(b: Bool, -plain: Bool, +k: List<&2, Word(8n)>, +T: Bk.Term, +v: Bk.Term, -o: Bool, -r: List<&2, Bk.Def>, -r2: List<&2, Bk.Def>, ih: Hd.Heads(r, r2)) -> Hd.Heads(Con{Sl.Def.headed(b, plain, k, T, v, o), r}, Con{Bk.Def{k, T, v, o}, r2}):
  match b:
    case True{}:
      ({==}, {==}, Hd.BodyOf.head{{==}}, ih)
    case False{}:
      ({==}, {==}, Hd.BodyOf.same{{==}}, ih)

def made_heads(ds: List<&2, Bk.Def>, +real: Nm.Trie<Bool>, +plain: Bool) -> Hd.Heads(Sb.Defs.small(ds, real, plain), ds):
  match ds:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      made_one(Bool.not(Y.Marks.has(k, real)), plain, k, T, v, o, Sb.Defs.small(rest, real, plain), rest, made_heads(rest, real, plain))

def law_made() -> Law.Made():
  +ds => +ks => +real => +k => +j => f => at =>
    Sm.kept_go(Sb.Defs.made(D.Defs.keep(ds, ks), real), j, ds, ks, k, f, made_heads(D.Defs.keep(ds, ks), real, Sb.Defs.is_open(D.Defs.keep(ds, ks), real)), at)

# FACT: the small book from the shelf of ds is made of the defs of ds
def book_is(+ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, +real: Nm.Trie<Bool>) -> {Sb.Small.book(ks, real, Sh.Shelf.of(ds)) == Sb.Defs.made(D.Defs.keep(ds, ks), real) : List<&2, Bk.Def>}:
  Equal.cong(List<&2, Bk.Def>, List<&2, Bk.Def>, d => Sb.Defs.made(d, real), Sb.Shelf.names(Sh.Shelf.of(ds), ks), D.Defs.keep(ds, ks), Tr.taken(ds, ks))
