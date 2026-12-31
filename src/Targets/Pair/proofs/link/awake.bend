# The same flags, so the same rest
# ================================

import Base
import ../../link.bend as L
import ./inv.bend as I
import ./rows.bend as R

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def idle.of(s: L.Side) -> {L.Side.is_idle(s) == (Bool.not(L.Side.runs(s)) && Bool.not(L.Side.is_dead(s))) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, False{}}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, True{}}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, True{}, False{}}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, True{}, True{}}:
      {==}

# the same flags
def awake.eq(+l: L.Link, +m: L.Link, +v: L.Who, er: {I.s.runs(m, v) == I.s.runs(l, v) : Bool}, ed: {I.s.dead(m, v) == I.s.dead(l, v) : Bool}, h: R.Awake(l, v)) -> R.Awake(m, v):
  %Equal.sym(Bool, L.Side.is_idle(L.Link.side(m, v)), Bool.not(I.s.runs(m, v)) && Bool.not(I.s.dead(m, v)), idle.of(L.Link.side(m, v))) : So(_)
  %Equal.sym(Bool, I.s.runs(m, v), I.s.runs(l, v), er) : So(Bool.not(_) && Bool.not(I.s.dead(m, v)))
  %Equal.sym(Bool, I.s.dead(m, v), I.s.dead(l, v), ed) : So(Bool.not(I.s.runs(l, v)) && Bool.not(_))
  %idle.of(L.Link.side(l, v)) : So(_)
  h
