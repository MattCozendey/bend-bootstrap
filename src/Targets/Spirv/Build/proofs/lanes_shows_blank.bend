# A fork that comes to no call beside: a blank offer
# ==================================================
#
# The program of ./lanes_flags.bend: with True the frame F pushes G and calls H, with False it gives back what came. The code sets the flag 1 in the header of F for both values.
# So Record of ../../Machine/group.bend gives a frame F with False a record, and its links say the record and the phase 0. No b is a call beside of it (`none`), so S.Offer.comes is false for it, and Lc.Shows.law was false while an entry
# with a record asked for that. S.Offer.blank is true for it (`blank`).

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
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

def none(+b: Nc.Beside, h: S.Offer.comes(Lf.Both(Lf.Back()), S.Offer{Lf.Fr(False{}), b})) -> Empty:
  (+k, +e) = h
  %Equal.trans(Maybe<&2, Nc.Beside>, No(), At(k), Some{b}, Equal.sym(Maybe<&2, Nc.Beside>, At(k), No(), never(k)), e) : is_none(_)
  Unit{}

# the flag is set all the same
def flag() -> {Lf.flagged(Lf.Back()) == True{} : Bool}:
  Lf.flag.back()

def blank() -> S.Offer.blank(Lf.Both(Lf.Back()), S.Offer{Lf.Fr(False{}), S.Offer.none(Lf.Fr(False{}))}):
  ({==}, (Fl.Block{Lf.F(), Fl.Way.frame{}, 2n, Fl.Code.mat{Fl.Atom.loc{1n}, Nt.Name.bool(True{}), Fl.Code.push{Lf.G(), [Fl.Atom.loc{0n}], Fl.Code.jump{Lf.H(), Nil{}}}, Lf.Back()}}, ({==}, ({==}, {==}))))

# so a task can have such an entry
def entry(+id: Nat, +s: Fl.Step) -> S.Entry.fine(Lf.Both(Lf.Back()), s, S.Point.call{Ss.Give.call(Fl.Val.opq{}, [Lf.Fr(False{})])}, S.Entry{id, S.Offer{Lf.Fr(False{}), S.Offer.none(Lf.Fr(False{}))}, S.Phase.open{}, Nil{}}):
  (Inr{blank()}, (Nil{}, {==}))
