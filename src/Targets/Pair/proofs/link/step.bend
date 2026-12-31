# One step of what the outside said
# =================================
#
# Here: all that holds between two commands of a row. To: after a command, with some ghosts for it.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/target.bend as T
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./rest.bend as Re
import ./stops.bend as St
import ./tokens.bend as Tk
import ./rows.bend as R
import ./row_start.bend as Rw
import ./talk_says.bend as Sa
import ./wide.bend as Wi
import ./aside.bend as As
import ./says_law.bend as Sl

def Here(+y: R.Fix, +a: Ro.Talk) -> Type:
  Tk.Tokens(R.Fix.r(y), R.Fix.l0(y), R.Fix.d(y)) & K.P2(Sl.Stands(y), Sl.Words(y, a))

# y with another talk, link and heap
def moved(+y: R.Fix, +u: Ro.Talk, +l: L.Link, +names: L.Supply, +b: L.Dict(T.Bytes()), +d: I.Items(), +h: I.Ranks(), +o: I.Ranks()) -> R.Fix:
  As.at(R.Fix.r(y), R.Fix.main(y), u, l, d, R.Fix.g(y), h, o, R.Fix.ns(y), names, b)

def To(+y: R.Fix, +a: Ro.Talk, +u: Ro.Talk, +l: L.Link, +names: L.Supply, +b: L.Dict(T.Bytes())) -> Type:
  Sigma<I.Items(), d => Sigma<I.Ranks(), h => Sigma<I.Ranks(), o => Here(moved(y, u, l, names, b, d, h, o), a) & Sl.Beside(R.Fix.d(y), R.Fix.l0(y), d, l)>>>

# what may be wrong between two commands: nothing
def none() -> I.X:
  I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}

def Stood(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks()) -> Data:
  St.Fine(l, St.Mid{d, g, Re.Held{h, Nil{}}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, Nil{}, 0n, 0n)

def spots(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -h: I.Ranks(), f: Stood(l, d, g, h)) -> Wi.Spots(l, d, g, none()):
  match f:
    case Tuple{a, _}:
      a

# the talk with other cells waits as before
def like.with(t: Ro.Talk, -c: Ro.Blocks()) -> As.Like(t, Sa.with(t, c)):
  match t:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      Tuple{{==}, Tuple{{==}, {==}}}
