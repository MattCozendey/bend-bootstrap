# code: each value is taken for what it is
# ========================================
#
# In K a list of values is a value too: an environment, or the arguments of a call.
# The code that comes after K stores a list of one value as this value, so a code
# must never look into a list as if it were the value of a term. K itself is only
# stuck there. The law says that this never happens in the code of a book.

import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ../Naive/impl.bend as Nv
import ../Naive/spec.bend as Sp
import ./impl.bend as Cd

# the value of a term: no list
def Val.is_term(v: Cd.Val) -> Bool:
  match v:
    case Cd.Val.nil{}:
      False{}
    case Cd.Val.con{_, _}:
      False{}
    case _:
      True{}

def Val.is_list(v: Cd.Val) -> Bool:
  Bool.not(Val.is_term(v))

# the value of a term, whose components are so too
def Val.is_clean(v: Cd.Val) -> Bool:
  match v:
    case Cd.Val.nil{}:
      False{}
    case Cd.Val.con{_, _}:
      False{}
    case Cd.Val.tup{_, a, b}:
      Bool.and(Val.is_clean(a), Val.is_clean(b))
    case _:
      True{}

# a list of terms
def Val.are_terms(v: Cd.Val) -> Bool:
  match v:
    case Cd.Val.nil{}:
      True{}
    case Cd.Val.con{a, b}:
      Bool.and(Val.is_term(a), Val.are_terms(b))
    case _:
      False{}

# a constant: a label, Rfl, or a pair of constants
def Val.is_const(v: Cd.Val) -> Bool:
  match v:
    case Cd.Val.lab{_}:
      True{}
    case Cd.Val.rfl{}:
      True{}
    case Cd.Val.tup{_, a, b}:
      Bool.and(Val.is_const(a), Val.is_const(b))
    case _:
      False{}

def Maybe.holds(v: Maybe<&2, Cd.Val>, f: Cd.Val -> Bool) -> Bool:
  match v:
    case Some{x}:
      f(x)
    case None{}:
      False{}

def Atom.is_term(ds: List<&2, Cd.Def>, e: Cd.Val, a: Cd.Atom) -> Bool:
  Maybe.holds(Cd.Atom.val(ds, e, a), v => Val.is_term(v))

def Atom.is_list(ds: List<&2, Cd.Def>, e: Cd.Val, a: Cd.Atom) -> Bool:
  Maybe.holds(Cd.Atom.val(ds, e, a), v => Val.is_list(v))

# a list of arguments: terms
def Atom.are_terms(ds: List<&2, Cd.Def>, e: Cd.Val, a: Cd.Atom) -> Bool:
  Maybe.holds(Cd.Atom.val(ds, e, a), v => Val.are_terms(v))

# a frame waits for the value that the code gives
def Frames.wait(fs: List<&2, Cd.Frame>) -> Bool:
  match fs:
    case Nil{}:
      False{}
    case Con{_, _}:
      True{}

# the instruction of the state s takes each value for what it is
def State.is_fine(+ds: List<&2, Cd.Def>, s: Cd.State) -> Bool:
  match s:
    case Cd.State{c, +e, fs}:
      match c:
        # a frame can wait for a list: the arguments of a call so far
        case Cd.Code.ret{+a}:
          Bool.or(Atom.is_term(ds, e, a), Bool.and(Frames.wait(fs), Atom.are_terms(ds, e, a)))
        case Cd.Code.lit{v}:
          Val.is_const(v)
        case Cd.Code.eval{a}:
          Atom.is_term(ds, e, a)
        case Cd.Code.app{_, f, x}:
          Bool.and(Atom.is_term(ds, e, f), Atom.is_term(ds, e, x))
        case Cd.Code.apply{_, f, p}:
          Bool.and(Atom.is_term(ds, e, f), Atom.are_terms(ds, e, p))
        case Cd.Code.call{_, as}:
          Maybe.holds(Cd.Atom.vals(ds, e, as), v => Val.are_terms(v))
        case Cd.Code.tup{_, a, b, _}:
          Bool.and(Atom.is_term(ds, e, a), Atom.is_term(ds, e, b))
        case Cd.Code.con{a, b, _}:
          Bool.and(Atom.is_term(ds, e, a), Atom.is_list(ds, e, b))
        case Cd.Code.pap{_, _, a, _}:
          Atom.are_terms(ds, e, a)
        case Cd.Code.open{a, _}:
          Atom.is_list(ds, e, a)
        case Cd.Code.split{_, a, _}:
          Atom.is_term(ds, e, a)
        case Cd.Code.unpair{a, _}:
          Atom.is_term(ds, e, a)
        case Cd.Code.data{a, _}:
          Atom.is_term(ds, e, a)
        case Cd.Code.mat{a, _, _, _}:
          Atom.is_term(ds, e, a)
        case Cd.Code.case{a, _, _, _, _}:
          Atom.is_term(ds, e, a)
        case Cd.Code.rfl{a, _}:
          Atom.is_term(ds, e, a)
        case Cd.Code.min{a, b}:
          Bool.and(Atom.is_term(ds, e, a), Atom.is_term(ds, e, b))
        case Cd.Code.more{a, _, _}:
          Atom.is_list(ds, e, a)
        case _:
          True{}

# LAW, in the first turn of a book, each state of the run is fine
law code.fine:
  for +ds: List<&2, Bk.Def>
  for +i: List<&2, Word(8n)>
  for +n: Nat
  for +s: Cd.State
  for h: {Sp.Book.run(n, ds, i) == Cd.Step.next{s} : Cd.Step}
  {State.is_fine(Nv.Book.code(ds), s) == True{} : Bool}
