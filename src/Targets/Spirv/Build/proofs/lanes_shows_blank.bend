# A fork that comes to no call beside: no entry of the state says what Show writes for it
# ========================================================================================
#
# The program of ./lanes_flags.bend: with True the frame F pushes G and calls H, with False it gives back what came. The code sets the flag 1 in the header of F for both values.
# So Record of ../../Machine/group.bend gives a frame F with False a record, and its links say the record and the phase 0. The state has two kinds of entries: with a record
# it asks for a call beside (S.Offer.fine), and there is none (`none`); without one the links say the record 0 and the phase 4. COUNTEREXAMPLE to Lc.Shows.law.

import Base
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Flow/impl.bend as Fl
import ./lanes_flags.bend as Lf
import ./lanes_state.bend as S

def No() -> Maybe<&2, Nc.Beside>:
  None{}

def At(+k: Nat) -> Maybe<&2, Nc.Beside>:
  Nc.Frame.beside(k, Lf.Both(Lf.Back()), [0n], Lf.Fr(False{}), Fl.Val.opq{})

def never(+k: Nat) -> {At(k) == No() : Maybe<&2, Nc.Beside>}:
  match k:
    case 0n:
      {==}
    case 1n+0n:
      {==}
    case 1n+1n+0n:
      {==}
    case 1n+1n+1n+m:
      {==}

def is_none(m: Maybe<&2, Nc.Beside>) -> Type:
  match m:
    case None{}:
      Unit
    case Some{_}:
      Empty

def none(+b: Nc.Beside, h: S.Offer.fine(Lf.Both(Lf.Back()), S.Offer{Lf.Fr(False{}), b})) -> Empty:
  (+k, +e) = h
  %Equal.trans(Maybe<&2, Nc.Beside>, No(), At(k), Some{b}, Equal.sym(Maybe<&2, Nc.Beside>, At(k), No(), never(k)), e) : is_none(_)
  Unit{}

# the flag is set all the same
def flag() -> {Lf.flagged(Lf.Back()) == True{} : Bool}:
  Lf.flag.back()

# so a task with such an entry is not fine, whatever it is
def entry(+id: Nat, +b: Nc.Beside, +fs: S.Frames(), +s: Fl.Step, +p: S.Point, h: S.Entry.fine(Lf.Both(Lf.Back()), s, p, S.Entry{id, S.Offer{Lf.Fr(False{}), b}, S.Phase.open{}, fs})) -> Empty:
  (o, _) = h
  none(b, o)
