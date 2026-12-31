# The flags of the headers of frames: what they say, and what they do not say
# ===========================================================================

import Base
import ../../../../Shared/bittree.bend as Bt
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Select/forks.bend as Fk
import ../group.bend as Gb

# A FORK WITHOUT A CALL BESIDE
# ----------------------------
#
# The frame F holds c. When c is True, its block pushes G with the value that came and calls H, so there is a call beside. When c is False, it uses
# the value that came. The table of the forks looks at the code only, so F has one flag 1 for each c: it is set when the code with False gives the value
# back, and not when it adds it

def F() -> Nt.Fn:
  Nt.Fn.rt{101n}

def H() -> Nt.Fn:
  Nt.Fn.rt{102n}

def G() -> Nt.Fn:
  Nt.Fn.rt{103n}

def Both(m: Fl.Code) -> List<&2, Fl.Block>:
  [Fl.Block{F(), Fl.Way.frame{}, 2n, Fl.Code.mat{Fl.Atom.loc{1n}, Nt.Name.bool(True{}), Fl.Code.push{G(), [Fl.Atom.loc{0n}], Fl.Code.jump{H(), Nil{}}}, m}}]

def Fr(c: Bool) -> Fl.Frame:
  Fl.Frame{F(), Fl.Val.con{Fl.Val.lab{Nt.Name.bool(c)}, Fl.Val.nil{}}}

# whether the frame has the flag 1
def flagged(+m: Fl.Code) -> Bool:
  Gb.Entry.is_some(Fk.Frames.at(Fk.Frames.index(Both(m), Bt.BitTree.none{}), F()))

def Back() -> Fl.Code:
  Fl.Code.ret{Fl.Atom.loc{0n}}

def Add() -> Fl.Code:
  Fl.Code.op{Fl.Op.prim{Nt.Prim.u32_add{}, Fl.Atom.loc{0n}, Fl.Atom.loc{0n}}, Fl.Code.ret{Fl.Atom.loc{2n}}}

def flag.back() -> {flagged(Back()) == True{} : Bool}:
  {==}

def flag.add() -> {flagged(Add()) == False{} : Bool}:
  {==}

# with True there is a call beside, with False there is none
def some.back() -> {Maybe.is_some(&2, Nc.Beside, Nc.Frame.beside(9n, Both(Back()), [0n], Fr(True{}), Fl.Val.opq{})) == True{} : Bool}:
  {==}

def none.back() -> {Nc.Frame.beside(9n, Both(Back()), [0n], Fr(False{}), Fl.Val.opq{}) == None{} : Maybe<&2, Nc.Beside>}:
  {==}

def none.add() -> {Nc.Frame.beside(9n, Both(Add()), [0n], Fr(False{}), Fl.Val.opq{}) == None{} : Maybe<&2, Nc.Beside>}:
  {==}

# and a helper that enters F with a hole is wrong in Flow, before it calls anything
def wrong.add() -> {Fl.State.run(9n, Both(Add()), Fl.Step.ret(Both(Add()), Fl.Val.opq{}, [Fr(False{})])) == Fl.Step.wrong{} : Fl.Step}:
  {==}

# The test that leaves such a frame out
# -------------------------------------

def first(bs: List<&2, Fl.Block>) -> Bool:
  match bs:
    case Con{b, _}:
      Fk.Block.is_quiet(b)
    case Nil{}:
      False{}

# giving the hole back is quiet, a number operation on it is not
def quiet.back() -> {first(Both(Back())) == True{} : Bool}:
  {==}

def quiet.add() -> {first(Both(Add())) == False{} : Bool}:
  {==}
