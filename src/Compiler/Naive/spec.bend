# naive: what the plain code of a book does
# =========================================
#
# The machine of ../Code/impl.bend, on the code of a book and an input, gives
# the bytes that Eval gives, and it never leaves the states that it has rules
# for.

import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../../Eval/impl.bend as El
import ../../Program/impl.bend as Pg
import ../Code/impl.bend as Cd
import ./impl.bend as Nv

# the value of a term that is Data
def Val.of(t: Bk.Term) -> Cd.Val:
  match t:
    case Bk.Term.Lab{k}:
      Cd.Val.lab{k}
    case Bk.Term.Tup{q, a, b}:
      Cd.Val.tup{q, Val.of(a), Val.of(b)}
    case Bk.Term.Rfl{}:
      Cd.Val.rfl{}
    case _:
      Cd.Val.opq{}

# the term of a value; Efq{} for one that no list of bytes holds
def Term.of(v: Cd.Val) -> Bk.Term:
  match v:
    case Cd.Val.lab{k}:
      Bk.Term.Lab{k}
    case Cd.Val.tup{q, a, b}:
      Bk.Term.Tup{q, Term.of(a), Term.of(b)}
    case Cd.Val.rfl{}:
      Bk.Term.Rfl{}
    case _:
      Bk.Term.Efq{}

# the list of bytes that a value is
def Val.bytes(v: Cd.Val) -> Maybe<&2, List<&2, Word(8n)>>:
  Pg.Program.unbytes(Term.of(v))

# the start of the program ds on the input i
def Book.begin(+ds: List<&2, Bk.Def>, i: List<&2, Word(8n)>) -> Cd.Step:
  Cd.Step.next{Cd.State{Nv.Book.start(Nv.Sigs.of(ds), Pg.Program.name.main()),
    Cd.Val.con{Val.of(Pg.Program.bytes(i)), Cd.Val.nil{}}, Nil{}}}

# the end of its run, when it comes within n steps
def Book.run(n: Nat, +ds: List<&2, Bk.Def>, i: List<&2, Word(8n)>) -> Cd.Step:
  Cd.State.run(n, Nv.Book.code(ds), Book.begin(ds, i))

# a list of bytes at the end of the run is Eval's result
law naive.sound:
  for +ds: List<&2, Bk.Def>
  for +i: List<&2, Word(8n)>
  for +n: Nat
  for +v: Cd.Val
  for +o: List<&2, Word(8n)>
  for h: {Book.run(n, ds, i) == Cd.Step.done{v} : Cd.Step}
  for b: {Val.bytes(v) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
  exs m: Nat
  {Pg.Program.result(ds, El.Eval.steps(m, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}

# Eval's result is the list of bytes at the end of the run
law naive.complete:
  for +ds: List<&2, Bk.Def>
  for +i: List<&2, Word(8n)>
  for +m: Nat
  for +o: List<&2, Word(8n)>
  for h: {Pg.Program.result(ds, El.Eval.steps(m, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
  exs n: Nat
  exs v: Cd.Val
  {Book.run(n, ds, i) == Cd.Step.done{v} : Cd.Step} & {Val.bytes(v) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}

# the run never gets to a state that has no rule
law naive.never_wrong:
  for +ds: List<&2, Bk.Def>
  for +i: List<&2, Word(8n)>
  for +n: Nat
  for h: {Book.run(n, ds, i) == Cd.Step.wrong{} : Cd.Step}
  Empty
