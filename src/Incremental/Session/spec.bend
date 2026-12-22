# engine: the incremental law
# ===========================
#
# An engine gives the program that a fresh compile gives: what it held before,
# the edits and their order never show in the bytes. The law says nothing of how
# much work an edit does: that is measured.

import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Compiler/Build/impl.bend as Bd
import ../impl.bend as Inc
import ./impl.bend as En

# what one does to an engine: give it a book in place of the one it has, or edit
# some defs
type Step is Data:
  Step.load{ds: List<&2, Bk.Def>}
  Step.edit{es: List<&2, Inc.DefDelta>}

def Engine.steps(xs: List<&2, Step>, st: En.Engine) -> En.Engine:
  match xs:
    case Nil{}:
      st
    case Con{Step.load{ds}, rest}:
      Engine.steps(rest, En.Engine.load(ds, st))
    case Con{Step.edit{es}, rest}:
      Engine.steps(rest, En.Engine.edit(es, st))

# the same, to a book that is just a list of defs
# -----------------------------------------------

def Book.without.if(is_k: Bool, d: Bk.Def, rest: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match is_k:
    case True{}:
      rest
    case False{}:
      Con{d, rest}

# ds without the defs of the name k
def Book.without(ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>) -> List<&2, Bk.Def>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{Bk.Def{+j, t, v, o}, rest}:
      Book.without.if(Sd.Name.is_eq(j, k), Bk.Def{j, t, v, o}, Book.without(rest, k))

def Book.edit(es: List<&2, Inc.DefDelta>, ds: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match es:
    case Nil{}:
      ds
    case Con{Inc.DefDelta.upsert{Bk.Def{+k, t, v, o}}, rest}:
      Book.edit(rest, Con{Bk.Def{k, t, v, o}, Book.without(ds, k)})
    case Con{Inc.DefDelta.remove{k}, rest}:
      Book.edit(rest, Book.without(ds, k))

def Book.steps(xs: List<&2, Step>, ds: List<&2, Bk.Def>) -> List<&2, Bk.Def>:
  match xs:
    case Nil{}:
      ds
    case Con{Step.load{es}, rest}:
      Book.steps(rest, es)
    case Con{Step.edit{es}, rest}:
      Book.steps(rest, Book.edit(es, ds))

# LAW, incremental equals fresh: after any steps xs, an engine of the fuel n gives
# exactly the bytes that a fresh compile with the fuel n gives of the final book;
# or of any book ds that has the same defs as the final one, in whatever order
law incremental_equals_fresh:
  for +n: Nat
  for +xs: List<&2, Step>
  for +ds: List<&2, Bk.Def>
  for same: @+k: List<&2, Word(8n)> -> {El.Book.get(ds, k) == El.Book.get(Book.steps(xs, Nil{}), k) : Maybe<Bk.Def>}
  {En.Engine.compile(Engine.steps(xs, En.Engine.open(n))) == Bd.Book.build(n, ds) : List<&2, Word(8n)>}
