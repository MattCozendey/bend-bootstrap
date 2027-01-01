# gc_spec.bend, for an engine that may refuse. Made by handover/inside/told.py

import Base
import ../gc_spec.bend as Me0
import ../../impl.bend as Rt
import ../../../Native/impl.bend as Nt

def Lim.grants(+y: Rt.Layout, q: Me0.Lim, max: Nat, oks: List<&2, Bool>) -> Data:
  match q:
    case Me0.Lim.none{}:
      Unit
    case Me0.Lim.most{l, m}:
      Me0.And({oks == oks : List<&2, Bool>}, Me0.Le(Me0.Need.words(y, l, m), Me0.Need.words(y, l, m)))

def Lim.fits(+y: Rt.Layout, +q: Me0.Lim, s: Nt.State, r: Me0.Regs) -> Data:
  match s:
    case Nt.State{_, _, _, max, oks}:
      Me0.And(Lim.grants(y, q, max, oks), Me0.Lim.bounds(y, q, r))
