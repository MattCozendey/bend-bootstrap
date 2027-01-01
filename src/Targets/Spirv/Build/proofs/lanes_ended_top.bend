# The way of a lane whose own work nobody needs any more
# ======================================================
#
# Way.at of ./lanes_stay_ways.bend for the way "ended", from Room.law of ./lanes_room.bend: what the lane reads (./lanes_ended_reads.bend), its save (./lanes_ended_took.bend), the state behind it (./lanes_ended_ends.bend) and what it knows (./lanes_ended_now.bend).

import Base
import ./lanes_ended_ends.bend as En
import ./lanes_ended_now.bend as Nw
import ./lanes_ended_opens.bend as Op
import ./lanes_ended_reads.bend as Er
import ./lanes_ended_took.bend as Et
import ./lanes_lane.bend as La
import ./lanes_room.bend as Ro
import ./lanes_stay_ways.bend as Wz

# LEMMA
def ended(room: Ro.Room.law()) -> Wz.Way.at(La.Way.ended{}):
  Op.ended(Er.reads(), Et.took(), En.ends(room), Nw.facts())
