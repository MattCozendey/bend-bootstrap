# The turn in which the work of a lane fails
# ===========================================
#
# Turn.law of the kind fails. Two premises are open: Room.law of ./lanes_room.bend and Past.law of ./lanes_place_law.bend.

import Base
import ./lanes_lane.bend as L
import ./lanes_fails_law.bend as Fa
import ./lanes_place_law.bend as Pl
import ./lanes_quits_law.bend as Ql
import ./lanes_room.bend as Ro
import ./lanes_settles_law.bend as Sl

# LAW
def fails.law(room: Ro.Room.law(), room2: Ro.Room.law(), past: Pl.Past.law()) -> L.Turn.law(L.Deed.fails{}):
  Fa.fails(Pl.place.law(past), Ql.quits.law(room), Sl.settles.law(room2))
