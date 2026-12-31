# The engine: its operations
# ==========================
#
# A function can be used only once in a proof, so "this holds for all names" cannot be
# handed on from one state to the next. Instead a state is given by the list of the
# operations that led to it, and each fact is a def by recursion on this list.

import Base
import ../../../Targets/Wasm/tuning.bend as Tune
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Names/impl.bend as Nm
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Naive/impl.bend as Nv
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Compiler/Build/impl.bend as Bd
import ../../impl.bend as Inc
import ../impl.bend as En
import ../core.bend as Co
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../spec.bend as Sp
import ./moves.bend as Mv
import ../../../Targets/Wasm/Build/impl.bend as Bui
import ../../../Targets/shared/walk.bend as Wk

type Op is Data:
  Op.move{m: Mv.Move}
  # the engine was asked for the side s of the def k
  Op.made{s: Nt.Side, k: List<&2, Word(8n)>}
  # a compile ended with the program la; pl: it was too large
  Op.last{pl: Bool, la: Co.Last<Ob.Obj, Lk.Linked>}

def Ops() -> Data:
  List<&2, Op>

# what an engine is opened with: the fuel, and the object of the runtime
type Seed is Data:
  Seed{f: Nat, rt: Ob.Obj}

def Seed.fuel(n: Seed) -> Nat:
  match n:
    case Seed{f, _}:
      f

def Seed.runtime(n: Seed) -> Ob.Obj:
  match n:
    case Seed{_, rt}:
      rt

def Got.state(g: Wk.Got<En.Engine, Ob.Obj>) -> En.Engine:
  match g:
    case Wk.Got{_, st}:
      st

# the engine after the operations h, the last one first
def run(h: Ops(), +n: Seed) -> En.Engine:
  match h:
    case Nil{}:
      En.Engine.open(Seed.runtime(n), Seed.fuel(n))
    case Con{Op.move{m}, rest}:
      Mv.Move.run(m, run(rest, n))
    case Con{Op.made{s, k}, rest}:
      Got.state(En.Engine.made(run(rest, n), s, k))
    case Con{Op.last{pl, la}, rest}:
      En.Engine.linked(En.Engine.with(run(rest, n), la), pl)

# the book that it has then
def book(h: Ops()) -> List<&2, Bk.Def>:
  match h:
    case Nil{}:
      Nil{}
    case Con{Op.move{Mv.Move.load{ds}}, _}:
      ds
    case Con{Op.move{Mv.Move.edit{es}}, rest}:
      Inc.Book.apply_deltas(book(rest), es)
    case Con{Op.made{_, _}, rest}:
      book(rest)
    case Con{Op.last{_, _}, rest}:
      book(rest)

# h, and then the engine was asked for each of the homes as, the first one last
def asks(as: List<&2, Nt.Home>, h: Ops()) -> Ops():
  match as:
    case Nil{}:
      h
    case Con{Nt.Home.def{s, k}, rest}:
      Con{Op.made{s, k}, asks(rest, h)}
    case Con{Nt.Home.rt{}, rest}:
      asks(rest, h)

# FACT: this does not change the book
def asks.book(as: List<&2, Nt.Home>, +h: Ops()) -> {book(asks(as, h)) == book(h) : List<&2, Bk.Def>}:
  match as:
    case Nil{}:
      {==}
    case Con{Nt.Home.def{_, _}, +rest}:
      asks.book(rest, h)
    case Con{Nt.Home.rt{}, +rest}:
      asks.book(rest, h)

# Fresh compiles
# --------------

# ds is the book of the history h, in some order
def Same(+ds: List<&2, Bk.Def>, +h: Ops()) -> Data:
  Sp.Books.same(ds, book(h))

# what a fresh compile of ds knows, with the fuel f
def Fresh(f: Nat, +ds: List<&2, Bk.Def>) -> Bd.Known:
  Bd.Known.of(~Tune.limits(), f, ds)

def Fresh.book(f: Nat, +ds: List<&2, Bk.Def>) -> Bd.Book:
  Bd.Book{Bd.Defs.of(ds), Fresh(f, ds)}
