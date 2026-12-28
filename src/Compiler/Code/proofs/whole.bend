# Wholes: a run does not tell a pair of the quantity Q2 from one of Q1
# ====================================================================
#
# A step looks at the quantity of a pair only through Quan.is_dead, and builds each
# pair again with its own quantity. So the run of the book with Cd.Def.whole on each
# def is the run of the book, with Quan.whole on each pair of each state.

import Base
import ../../../Book/impl.bend as Bk
import ../impl.bend as Cd
import ../spec.bend as Ks
import ../../Naive/spec.bend as Sp

# the value v with Quan.whole on each of its pairs, also those of the code of a function
# or a thunk that it holds
def Val.all(v: Cd.Val) -> Cd.Val:
  match v:
    case Cd.Val.tup{q, a, b}:
      Cd.Val.tup{Cd.Quan.whole(q), Val.all(a), Val.all(b)}
    case Cd.Val.fun{d, f, vs}:
      Cd.Val.fun{d, Cd.Code.whole(f), Val.all(vs)}
    case Cd.Val.exp{f, vs}:
      Cd.Val.exp{Cd.Code.whole(f), Val.all(vs)}
    case Cd.Val.pap{k, d, vs}:
      Cd.Val.pap{k, d, Val.all(vs)}
    case Cd.Val.con{a, b}:
      Cd.Val.con{Val.all(a), Val.all(b)}
    case v0:
      v0

def Frames.whole(fs: List<&2, Cd.Frame>) -> List<&2, Cd.Frame>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{Cd.Frame{f, vs}, rest}:
      Con{Cd.Frame{Cd.Code.whole(f), Val.all(vs)}, Frames.whole(rest)}

def State.whole(s: Cd.State) -> Cd.State:
  match s:
    case Cd.State{c, e, fs}:
      Cd.State{Cd.Code.whole(c), Val.all(e), Frames.whole(fs)}

def Step.whole(s: Cd.Step) -> Cd.Step:
  match s:
    case Cd.Step.next{t}:
      Cd.Step.next{State.whole(t)}
    case Cd.Step.done{v}:
      Cd.Step.done{Val.all(v)}
    case s0:
      s0

def Defs.whole(ds: List<&2, Cd.Def>) -> List<&2, Cd.Def>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{d, rest}:
      Con{Cd.Def.whole(d), Defs.whole(rest)}

# O1: a step of the whole book from the whole state is the whole of the step. f: the state
# is fine (Ks.code.fine), so that a constant is Data, where Cd.Val.whole is Val.all
def step.whole(+ds: List<&2, Cd.Def>, +s: Cd.State, f: {Ks.State.is_fine(ds, s) == True{} : Bool}) ->
  {Cd.State.step(Defs.whole(ds), State.whole(s)) == Step.whole(Cd.State.step(ds, s)) : Cd.Step}:
  ?TODO

# O2: the whole state is fine just when the state is
def fine.whole(+ds: List<&2, Cd.Def>, +s: Cd.State) ->
  {Ks.State.is_fine(Defs.whole(ds), State.whole(s)) == Ks.State.is_fine(ds, s) : Bool}:
  ?TODO

# O2': and holds as many words (Sp.naive.memory)
def words.whole(+ds: List<&2, Cd.Def>, +s: Cd.State) ->
  {Sp.State.words(Defs.whole(ds), State.whole(s)) == Sp.State.words(ds, s) : Maybe<&2, Nat>}:
  ?TODO

# O3a: a list of bytes is whole already, so the whole of a value that is bytes is the same
# bytes; for every program
def bytes.whole(+v: Cd.Val, +o: List<&2, Word(8n)>, h: {Sp.Val.bytes(v) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}) ->
  {Sp.Val.bytes(Val.all(v)) == Some{o} : Maybe<&2, List<&2, Word(8n)>>}:
  ?TODO

# O4a: the start of a book holds no pair of the quantity Q2
def begin.whole(+ds: List<&2, Bk.Def>, +i: List<&2, Word(8n)>) ->
  {Step.whole(Sp.Book.begin(ds, i)) == Sp.Book.begin(ds, i) : Cd.Step}:
  ?TODO
