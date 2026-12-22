# Drive: the plain version of a block starts right
# ================================================
#
# It goes on from the same values, at the same place of K.

import Base
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./rel.bend as R

# a jump to it gives it the values that the block got
def plain.takes.of(w: Fl.Way, b: Dr.Body, +t2: Dr.Tab, -sl: Bool, +as: List<&2, Fl.Atom>, h: R.True(Nat.is_eq(List.length(&2, Fl.Atom, as), Dr.Tab.vals(t2)))) -> R.True(Dr.Tpl.takes(Dr.Tpl.plain(Dr.Tpl{w, b, t2, sl}), as)):
  match w b:
    case Fl.Way.frame{} Dr.Body.go{_, _, _, _}:
      h
    case Fl.Way.frame{} Dr.Body.fun{_, _}:
      h
    case Fl.Way.frame{} Dr.Body.pap{_, _, _}:
      h
    case Fl.Way.frame{} Dr.Body.frs{_}:
      h
    case Fl.Way.run{} _:
      h
    case Fl.Way.fun{_} _:
      h
    case Fl.Way.exp{} _:
      h
