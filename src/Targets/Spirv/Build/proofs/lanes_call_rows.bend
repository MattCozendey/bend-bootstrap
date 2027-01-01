# Call.law from the open laws of one lane
# ========================================
#
# ./lanes_call_law.bend asks for the laws of a turn of a lane, once for each pass that is left. They are here from the list of open laws of ./lanes_stay_all.bend. What is left is the law on the first lane when it works (May.copies of ./lanes_near_law.bend).

import Base
import ./lanes_boots_mids.bend as Mi
import ./lanes_call_law.bend as Cl
import ./lanes_lane.bend as L
import ./lanes_near_law.bend as Nl
import ./lanes_stay_all.bend as Al

# LEMMA
def copies(g: Al.Rows(), +k: Nat) -> L.Turn.copies(k):
  Al.turn.copies(k, g(k))

# LAW: Call.law of ./lanes_boots_mids.bend
def calls(mays: @+k: Nat -> Nl.May.copies(k), g: Al.Rows()) -> Mi.Call.law():
  Cl.call.law(mays, +k => copies(g, k))
