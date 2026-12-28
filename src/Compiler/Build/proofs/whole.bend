# Build: the code of a found book is whole (Bd.Def.code)
# ======================================================
#
# When our solver finds a book, Build compiles each def with Cd.Def.whole on its code.
# The run of that code is the whole of the run of the book (Code/proofs/whole.bend), and the
# bytes at its end are the same, since the solver's types say that main gives bytes.

import Base
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Naive/spec.bend as Sp
import ../../Code/proofs/whole.bend as W
import ../impl.bend as Bd

# the code that Build compiles for the defs ds, when fd says whether our solver found them
def Book.code(fd: Bool, +ds: List<&2, Bk.Def>) -> List<&2, Cd.Def>:
  match fd:
    case True{}:
      W.Defs.whole(Nv.Book.code(ds))
    case False{}:
      Nv.Book.code(ds)

# O4b: the run of the whole book is the whole of the run (W.step.whole, W.begin.whole,
# Code/spec.bend's code.fine)
def run.whole(+n: Nat, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>) ->
  {Cd.State.run(n, W.Defs.whole(Nv.Book.code(ds)), Sp.Book.begin(ds, i)) == W.Step.whole(Sp.Book.run(n, ds, i)) : Cd.Step}:
  ?TODO

# O3b (facts): when our solver finds the book, the value v at the end of its run gives the
# bytes o just when its whole does. With W.bytes.whole, the whole run gives the same result
def bytes.found(+m: Nat, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +n: Nat, +v: Cd.Val, +o: List<&2, Word(8n)>,
  fd: {Bd.Known.found(Bd.Known.of(m, ds)) == True{} : Bool},
  h: {Sp.Book.run(n, ds, i) == Cd.Step.done{v} : Cd.Step},
  b: {Sp.Val.bytes(W.Val.all(v)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) ->
  {Sp.Val.bytes(v) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  ?TODO
