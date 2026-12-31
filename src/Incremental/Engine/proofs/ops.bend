# The engine: its operations
# ==========================
#
# A function can be used only once in a proof, so "this holds for all names" cannot be
# handed on from one state to the next. Instead a state is given by the list of the
# operations that led to it, and each fact is a def by recursion on this list.

import Base
import ../../../Book/impl.bend as Bk
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Compiler/Build/impl.bend as Bd
import ../../impl.bend as Inc
import ../core.bend as Co
import ../spec.bend as Sp
import ./moves.bend as Mv
import ../../../Targets/shared/walk.bend as Wk
import ../../../Compiler/shared.bend as Cfg

type Op<-O: Data, -L: Data> is Data:
  Op.move{m: Mv.Move}
  # the engine was asked for the side s of the def k
  Op.made{s: Nt.Side, k: List<&2, Word(8n)>}
  # a compile ended with the program la; pl: it was too large
  Op.last{pl: Bool, la: Co.Last<O, L>}

def Ops(-O: Data, -L: Data) -> Data:
  List<&2, Op<O, L>>

# what an engine is opened with: the fuel, and the object of the runtime
type Seed<-R: Data> is Data:
  Seed{f: Nat, rt: R}

def Seed.fuel(-R: Data, n: Seed<R>) -> Nat:
  match n:
    case Seed{f, _}:
      f

def Seed.runtime(-R: Data, n: Seed<R>) -> R:
  match n:
    case Seed{_, rt}:
      rt

def Got.state(-R: Data, -O: Data, -L: Data, g: Wk.Got<Co.Engine<R, O, L>, O>) -> Co.Engine<R, O, L>:
  match g:
    case Wk.Got{_, st}:
      st

# the engine after the operations h, the last one first
def run(~lim: Cfg.Limits, ~TR: Data, ~TO: Data, ~TL: Data, ~mk: List<&2, Nt.Fun> -> TO, ~hom: TO -> List<&2, Nt.Home>, ~emp: TR -> TL, h: Ops(TO, TL), +n: Seed<TR>) -> Co.Engine<TR, TO, TL>:
  match h:
    case Nil{}:
      Co.Engine.open(TR, TO, TL, Seed.runtime(TR, n), emp(Seed.runtime(TR, n)), Seed.fuel(TR, n))
    case Con{Op.move{m}, rest}:
      Mv.Move.run(~lim, ~TR, ~TO, ~TL, m, run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n))
    case Con{Op.made{s, k}, rest}:
      Got.state(TR, TO, TL, Co.Engine.made(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n), s, k))
    case Con{Op.last{pl, la}, rest}:
      Co.Engine.linked(TR, TO, TL, Co.Engine.with(TR, TO, TL, run(~lim, ~TR, ~TO, ~TL, ~mk, ~hom, ~emp, rest, n), la), pl)

# the book that it has then
def book(-O: Data, -L: Data, h: Ops(O, L)) -> List<&2, Bk.Def>:
  match h:
    case Nil{}:
      Nil{}
    case Con{Op.move{Mv.Move.load{ds}}, _}:
      ds
    case Con{Op.move{Mv.Move.edit{es}}, rest}:
      Inc.Book.apply_deltas(book(O, L, rest), es)
    case Con{Op.made{_, _}, rest}:
      book(O, L, rest)
    case Con{Op.last{_, _}, rest}:
      book(O, L, rest)

# h, and then the engine was asked for each of the homes as, the first one last
def asks(-O: Data, -L: Data, as: List<&2, Nt.Home>, h: Ops(O, L)) -> Ops(O, L):
  match as:
    case Nil{}:
      h
    case Con{Nt.Home.def{s, k}, rest}:
      Con{Op.made{s, k}, asks(O, L, rest, h)}
    case Con{Nt.Home.rt{}, rest}:
      asks(O, L, rest, h)

# FACT: this does not change the book
def asks.book(-O: Data, -L: Data, as: List<&2, Nt.Home>, +h: Ops(O, L)) -> {book(O, L, asks(O, L, as, h)) == book(O, L, h) : List<&2, Bk.Def>}:
  match as:
    case Nil{}:
      {==}
    case Con{Nt.Home.def{_, _}, +rest}:
      asks.book(O, L, rest, h)
    case Con{Nt.Home.rt{}, +rest}:
      asks.book(O, L, rest, h)

# Fresh compiles
# --------------

# ds is the book of the history h, in some order
def Same(-O: Data, -L: Data, +ds: List<&2, Bk.Def>, +h: Ops(O, L)) -> Data:
  Sp.Books.same(ds, book(O, L, h))

# what a fresh compile of ds knows, with the fuel f
def Fresh(~lim: Cfg.Limits, f: Nat, +ds: List<&2, Bk.Def>) -> Bd.Known:
  Bd.Known.of(~lim, f, ds)

def Fresh.book(~lim: Cfg.Limits, f: Nat, +ds: List<&2, Bk.Def>) -> Bd.Book:
  Bd.Book{Bd.Defs.of(ds), Fresh(~lim, f, ds)}
