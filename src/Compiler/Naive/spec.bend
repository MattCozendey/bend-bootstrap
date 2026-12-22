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

# Memory
# ------
#
# The words that a run holds between two blocks: the machine reserves memory at
# the start of a block, and collects there. A value is a tree here; the heap
# shares its parts, so this is an upper bound.

# a cell for the words n of what a function or a thunk captured
def Cell.words(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+m:
      2n+m

# a list of a value of the words n, then the list b of the words r: the last
# value has no cell
def List.words(b: Cd.Val, n: Nat, r: Nat) -> Nat:
  match b:
    case Cd.Val.nil{}:
      n
    case _:
      2n+Nat.add(n, r)

# the captured value a of the words n, then those of the words r: a list of no
# values takes no place
def Entry.words(a: Cd.Val, n: Nat, r: Nat) -> Nat:
  match a:
    case Cd.Val.nil{}:
      r
    case _:
      1n+Nat.add(n, r)

# the words of v; env: v is the list of what a code captured
def Val.words(v: Cd.Val, env: Bool) -> Nat:
  match v:
    case Cd.Val.tup{_, a, b}:
      2n+Nat.add(Val.words(a, False{}), Val.words(b, False{}))
    case Cd.Val.fun{_, _, vs}:
      Cell.words(Val.words(vs, True{}))
    case Cd.Val.exp{_, vs}:
      Cell.words(Val.words(vs, True{}))
    case Cd.Val.pap{_, _, +vs}:
      List.words(vs, 0n, Val.words(vs, False{}))
    case Cd.Val.con{+a, +b}:
      match env:
        case True{}:
          Entry.words(a, Val.words(a, False{}), Val.words(b, True{}))
        case False{}:
          List.words(b, Val.words(a, False{}), Val.words(b, False{}))
    case _:
      0n

def Frames.words(fs: List<&2, Cd.Frame>) -> Nat:
  match fs:
    case Nil{}:
      0n
    case Con{Cd.Frame{_, vs}, rest}:
      2n+Nat.add(Val.words(vs, True{}), Frames.words(rest))

def Maybe.words(v: Maybe<&2, Cd.Val>) -> Nat:
  match v:
    case Some{x}:
      Val.words(x, False{})
    case None{}:
      0n

# at the end of a block: the values that it hands on, and the frames
def State.words(+ds: List<&2, Cd.Def>, s: Cd.State) -> Maybe<&2, Nat>:
  match s:
    case Cd.State{c, +e, fs}:
      match c:
        case Cd.Code.ret{a}:
          Some{Nat.add(Maybe.words(Cd.Atom.val(ds, e, a)), Frames.words(fs))}
        case Cd.Code.lit{v}:
          Some{Nat.add(Val.words(v, False{}), Frames.words(fs))}
        case Cd.Code.eval{a}:
          Some{Nat.add(Maybe.words(Cd.Atom.val(ds, e, a)), Frames.words(fs))}
        case Cd.Code.app{_, f, x}:
          Some{Nat.add(Nat.add(Maybe.words(Cd.Atom.val(ds, e, f)), Maybe.words(Cd.Atom.val(ds, e, x))), Frames.words(fs))}
        case Cd.Code.apply{_, f, p}:
          Some{Nat.add(Nat.add(Maybe.words(Cd.Atom.val(ds, e, f)), Maybe.words(Cd.Atom.val(ds, e, p))), Frames.words(fs))}
        case Cd.Code.min{a, b}:
          Some{Nat.add(Nat.add(Maybe.words(Cd.Atom.val(ds, e, a)), Maybe.words(Cd.Atom.val(ds, e, b))), Frames.words(fs))}
        case Cd.Code.call{_, as}:
          Some{Nat.add(Maybe.words(Cd.Atom.vals(ds, e, as)), Frames.words(fs))}
        case Cd.Code.jump{_}:
          Some{Frames.words(fs)}
        case _:
          None{}

# on the way to a result, a run holds at the end of each block 5/2 words at most
# for each node of Eval's largest term
law naive.memory:
  for +ds: List<&2, Bk.Def>
  for +i: List<&2, Word(8n)>
  for +m: Nat
  for +o: List<&2, Word(8n)>
  for h: {Pg.Program.result(ds, El.Eval.steps(m, ds, Pg.Program.start(i))) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}
  for +n: Nat
  for +s: Cd.State
  for +w: Nat
  for hs: {Book.run(n, ds, i) == Cd.Step.next{s} : Cd.Step}
  for hw: {State.words(Nv.Book.code(ds), s) == Some{w} : Maybe<&2, Nat>}
  {Nat.is_le(Nat.mul(2n, w), Nat.mul(5n, Pg.Program.largest.go(m, ds, Pg.Program.start(i)))) == True{} : Bool}
