# engine: the incremental law
# ===========================
#
# An engine gives the program that a fresh compile gives: what it held before,
# the edits and their order never show in the bytes. The law says nothing of how
# much work an edit does: that is measured.

import Base
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Compiler/Object/impl.bend as Ob
import ../../Compiler/Build/impl.bend as Bd
import ../impl.bend as Inc
import ./impl.bend as En

# Steps
# -----

# what one does to an engine: give it a book in place of the one it has, edit some
# defs, or compile
type Step is Data:
  Step.load{ds: List<&2, Bk.Def>}
  Step.edit{es: List<&2, Inc.DefDelta>}
  Step.compile{}

def Engine.steps(xs: List<&2, Step>, st: En.Engine) -> En.Engine:
  match xs:
    case Nil{}:
      st
    case Con{Step.load{ds}, rest}:
      Engine.steps(rest, En.Engine.load(ds, st))
    case Con{Step.edit{es}, rest}:
      Engine.steps(rest, En.Engine.edit(es, st))
    case Con{Step.compile{}, rest}:
      Engine.steps(rest, En.Compiled.engine(En.Engine.compile(st)))

# the same, to a book that is just a list of defs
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

# LAW, incremental equals fresh: after any steps xs, an engine of the fuel n gives
# exactly the bytes that a fresh compile with the fuel n gives of the final book;
# or of any book ds that has the same defs as the final one, in whatever order. rt:
# the object of the runtime, which both put into the module
law incremental_equals_fresh:
  for +rt: Ob.Obj
  for +n: Nat
  for +xs: List<&2, Step>
  for +ds: List<&2, Bk.Def>
  for +same: Books.same(ds, Book.steps(xs, Nil{}))
  {En.Compiled.module(En.Engine.compile(Engine.steps(xs, En.Engine.open(rt, n)))) == Bd.Book.build(rt, n, ds) : List<&2, Word(8n)>}
