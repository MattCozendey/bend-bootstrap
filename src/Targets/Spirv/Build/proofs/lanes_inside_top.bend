# The five kinds from what is open of them
# ========================================
#
# LAW Inside.law of ./lanes_inside_law.bend from two named premises: Run.law and Halt.law of ./lanes_inside_step.bend for each of the kinds.

import Base
import ./lanes_lane.bend as L
import ./lanes_inside_law.bend as I
import ./lanes_inside_still.bend as Sl
import ./lanes_inside_step.bend as St
import ./lanes_stay_kind.bend as Sk

def Runs.law() -> Type:
  @+q: L.Deed -> {I.Among(q) == True{} : Bool} -> St.Run.law(q)

def Halts.law() -> Type:
  @+q: L.Deed -> {I.Among(q) == True{} : Bool} -> St.Halt.law(q)

# LAW
def inside(runs: Runs.law(), halts: Halts.law()) -> I.Inside.law():
  +q => +a => Sk.turn(q, St.steps(q, runs(q)(a), halts(q)(a), Sl.still()))
