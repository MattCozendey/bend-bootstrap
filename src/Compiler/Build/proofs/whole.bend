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
import ../../Code/proofs/kinds.bend as K
import ../../Code/proofs/fine.bend as F
import ../../Code/proofs/run.bend as R
import ../../Code/proofs/book.bend as Bo
import ../../Names/impl.bend as Nm
import ../../Facts/impl.bend as Fx
import ../impl.bend as Bd

# the code that Build compiles for the defs ds, when fd says whether our solver found them
def Book.code(fd: Bool, +ds: List<&2, Bk.Def>) -> List<&2, Cd.Def>:
  match fd:
    case True{}:
      W.Defs.whole(Nv.Book.code(ds))
    case False{}:
      Nv.Book.code(ds)

# the same from each step s of a program kd whose kinds hold, so that each of its states is fine
def run.go(n: Nat, +kd: List<&2, Cd.Def>, s: Cd.Step, +p: K.Dfs(kd, kd), +w: K.Wp(s, kd)) ->
  {Cd.State.run(n, W.Defs.whole(kd), W.Step.whole(s)) == W.Step.whole(Cd.State.run(n, kd, s)) : Cd.Step}:
  match n s:
    case 0n _:
      {==}
    case 1n+m Cd.Step.next{+t}:
      %Equal.sym(Cd.Step, Cd.State.step(W.Defs.whole(kd), W.State.whole(t)), W.Step.whole(Cd.State.step(kd, t)), W.step.whole(kd, t, F.ws.fine(kd, t, w))) : {Cd.State.run(m, W.Defs.whole(kd), _) == W.Step.whole(Cd.State.run(m, kd, Cd.State.step(kd, t))) : Cd.Step}
      run.go(m, kd, Cd.State.step(kd, t), p, R.step.wp(kd, t, p, w))
    case 1n+_ Cd.Step.done{_}:
      {==}
    case 1n+_ Cd.Step.stuck{}:
      {==}
    case 1n+_ Cd.Step.wrong{}:
      {==}

# what our solver finds of the book ds: Bd.Known.found(Bd.Known.of(n, ds)), for each n
def Book.found(+ds: List<&2, Bk.Def>) -> Bool:
  Fx.Book.is_found(Fx.Trie.steps(Bd.Defs.of(ds)), ds)

# the code of each of the defs ds, as Build compiles it (Bd.Def.code)
def Defs.code(ds: List<&2, Bk.Def>, +fd: Bool, +sg: Nm.Trie<Nv.Sig>) -> List<&2, Cd.Def>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{d, rest}:
      Con{Bd.Def.code(fd, sg, d), Defs.code(rest, fd, sg)}

# the program that Build compiles of the book ds: the program of K (Drive)
def Book.made(+ds: List<&2, Bk.Def>) -> List<&2, Cd.Def>:
  Defs.code(ds, Book.found(ds), Nv.Sigs.of(ds))

# O4b: the run of the whole book is the whole of the run (W.step.whole, W.begin.whole)
def run.whole(+n: Nat, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>) ->
  {Cd.State.run(n, W.Defs.whole(Nv.Book.code(ds)), Sp.Book.begin(ds, i)) == W.Step.whole(Sp.Book.run(n, ds, i)) : Cd.Step}:
  %W.begin.whole(ds, i) : {Cd.State.run(n, W.Defs.whole(Nv.Book.code(ds)), _) == W.Step.whole(Sp.Book.run(n, ds, i)) : Cd.Step}
  run.go(n, Nv.Book.code(ds), Sp.Book.begin(ds, i), Bo.book.k(ds), Bo.begin.wp(ds, i))

# O3b (facts): when our solver finds the book, the value v at the end of its run gives the
# bytes o just when its whole does. With W.bytes.whole, the whole run gives the same result
def bytes.found(+m: Nat, +ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>, +n: Nat, +v: Cd.Val, +o: List<&2, Word(8n)>,
  fd: {Bd.Known.found(Bd.Known.of(m, ds)) == True{} : Bool},
  h: {Sp.Book.run(n, ds, i) == Cd.Step.done{v} : Cd.Step},
  b: {Sp.Val.bytes(W.Val.all(v)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) ->
  {Sp.Val.bytes(v) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  ?TODO
