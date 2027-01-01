# The five kinds from what is open of them
# ========================================
#
# LAW Inside.law of ./lanes_inside_law.bend from three named premises: Run.law and Halt.law of ./lanes_inside_step.bend for each of the kinds, and Still.law of ./lanes_inside_off.bend.

import Base
import ./lanes_lane.bend as L
import ./lanes_inside_law.bend as I
import ./lanes_inside_off.bend as Of
import ./lanes_inside_step.bend as St

def Runs.law() -> Type:
  @+q: L.Deed -> {I.Among(q) == True{} : Bool} -> St.Run.law(q)

def Halts.law() -> Type:
  @+q: L.Deed -> {I.Among(q) == True{} : Bool} -> St.Halt.law(q)

# LAW
def inside(runs: Runs.law(), halts: Halts.law(), still: Of.Still.law()) -> I.Inside.law():
  I.inside(+q => +a => St.steps(q, runs(q)(a), halts(q)(a), still))
