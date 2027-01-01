# The list of engine edits, and equality of the resulting books.
# ==============================================================

import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../impl.bend as Inc

# Steps
# -----

# what one does to an engine: give it a book in place of the one it has, edit some
# defs, or compile
type Step is Data:
  Step.load{ds: List<&2, Bk.Def>}
  Step.edit{es: List<&2, Inc.DefDelta>}
  Step.compile{}

# what the steps make of a book that is just a list of defs
def Book.steps(xs: List<&2, Step>, ds: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match xs:
    case Nil{}:
      ds
    case Con{Step.load{es}, rest}:
      Book.steps(rest, es)
    case Con{Step.edit{es}, rest}:
      Book.steps(rest, Inc.Book.apply_deltas(ds, es))
    case Con{Step.compile{}, rest}:
      Book.steps(rest, ds)

# The same defs
# -------------

# the names of the defs ds, then ks
def Book.names(ds: List<&2, Bk.Def>, ks: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match ds:
    case Nil{}:
      ks
    case Con{Bk.Def{k, _, _, _}, rest}:
      Con{k, Book.names(rest, ks)}

# the books ds and es have the same def for each of the names ks
def Books.agree(ks: List<&2, List<&2, Word(8n)>>, -ds: List<&2, Bk.Def>, -es: List<&2, Bk.Def>) -> Data:
  match ks:
    case Nil{}:
      Unit
    case Con{k, rest}:
      Sigma<&2, &2, {El.Book.get(ds, k) == El.Book.get(es, k) : Maybe<Bk.Def>}, _ => Books.agree(rest, ds, es)>

# the books ds and es have the same defs, in whatever order
def Books.same(+ds: List<&2, Bk.Def>, +es: List<&2, Bk.Def>) -> Data:
  Books.agree(Book.names(ds, Book.names(es, Nil{})), ds, es)
