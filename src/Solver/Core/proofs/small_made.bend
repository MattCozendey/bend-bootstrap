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
import ../../../Shared/proofs/split.bend as By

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

def made_heads(ds: List<&2, Bk.Def>, +real: Nm.Trie<Bool>, +plain: Bool) -> Hd.Heads(Sb.Defs.small(ds, real, plain), ds):
  match ds:
    case Nil{}:
      Unit{}
    case Con{Bk.Def{+k, +T, +v, +o}, +rest}:
      By.bool(Bool.not(Y.Marks.has(k, real)), b => Hd.Heads(Con{Sl.Def.headed(b, plain, k, T, v, o), Sb.Defs.small(rest, real, plain)}, Con{Bk.Def{k, T, v, o}, rest}), ({==}, {==}, Hd.BodyOf.head{{==}}, made_heads(rest, real, plain)), ({==}, {==}, Hd.BodyOf.same{{==}}, made_heads(rest, real, plain)))

def law_made() -> Law.Made():
  +ds => +ks => +real => k => j => f => at =>
    Sm.kept_go(Sb.Defs.made(D.Defs.keep(ds, ks), real), j, ds, ks, k, f, made_heads(D.Defs.keep(ds, ks), real, Sb.Defs.is_open(D.Defs.keep(ds, ks), real)), at)

# FACT: the small book from the shelf of ds is made of the defs of ds
def book_is(+ds: List<&2, Bk.Def>, +ks: List<&2, List<&2, Word(8n)>>, +real: Nm.Trie<Bool>) -> {Sb.Small.book(ks, real, Sh.Shelf.of(ds)) == Sb.Defs.made(D.Defs.keep(ds, ks), real) : List<&2, Bk.Def>}:
  %{(+t = Sh.Tree.of(ds); +at = Sh.At.of(t, Nil{}, Nm.Trie.empty{}); (%Tr.tree_of(ds) : {Sh.Tree.take(t, Sh.Ways.of(ks, at), Tr.Marks(ks), Nil{}) == D.Defs.keep(_, ks) : Tr.Defs()}; Tr.tree_take(t, Sh.Ways.of(ks, at), ks, Nil{}, Tr.fit(t, Nil{}, ks, at, Tr.of_inv(t, Nil{}, Nm.Trie.empty{}))))) : {Sb.Shelf.names(Sh.Shelf.of(ds), ks) == D.Defs.keep(ds, ks) : Tr.Defs()}} : {Sb.Defs.made(Sb.Shelf.names(Sh.Shelf.of(ds), ks), real) == Sb.Defs.made(_, real) : List<&2, Bk.Def>}
  {==}
