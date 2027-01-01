# The way of a lane that left is closed
# =====================================
#
# Way.at of ./lanes_stay_ways.bend for the way "leaves", with no premise: the lane waits (./lanes_waits_top.bend), takes its flag back (./lanes_gives_top.bend), or has the result (./lanes_gone_law.bend).

import Base
import ./lanes_gives_top.bend as Gt
import ./lanes_gone_law.bend as Gl
import ./lanes_lane.bend as La
import ./lanes_left_after.bend as Af
import ./lanes_left_read_law.bend as Lr
import ./lanes_stay_ways.bend as Wz
import ./lanes_waits_top.bend as Wt

# LEMMA
def leaves() -> Wz.Way.at(La.Way.leaves{}):
  Lr.leaves(Af.after(Wt.stay(), Gt.gives(), Gl.back()))
