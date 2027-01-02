import Base
import ../../../Book/impl.bend as Bk
import ../../../Theory/proofs/part_book.bend as Pb
import ../../spec.bend as D
import ./heads_typed.bend as Hd

# A small book for one def
# ========================
#
#   Law.Small    a def that the core accepts in a small book is good in each book that has the defs of the small one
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
