# What the first lane knows when it takes a turn: the whole law
# =============================================================
#
# LEMMA next: Next.may.law of ./lanes_near_law.bend, from three premises:
#   Nt.Takes.law    the turn of the lane on its way      ./lanes_near_takes.bend
#   Ns.Takes.law    the turn of the lane in a stop       ./lanes_near_stop.bend
#   Ns.Counts.law   the clause of the state to come      number 42 of handover/worker/round.txt

import Base
import ./lanes_near_law.bend as Nl
import ./lanes_near_open.bend as No
import ./lanes_near_stop.bend as Ns
import ./lanes_near_takes.bend as Nt

# LEMMA
def next(way: Nt.Takes.law(), stop: Ns.Takes.law(), counts: Ns.Counts.law()) -> Nl.Next.may.law():
  No.may(Nt.turn(way), Ns.stop(counts, stop))
