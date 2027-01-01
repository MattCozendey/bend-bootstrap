# The kinds joins and pops, whole
# ===============================
#
# LAWs joins, pops: L.Turn.law of ./lanes_lane.bend from the laws that are still open, each by its name.

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ./lanes_behind_empty.bend as Em
import ./lanes_behind_goes.bend as Go
import ./lanes_behind_ground.bend as Bg
import ./lanes_behind_law.bend as Bl2
import ./lanes_behind_leads.bend as Le
import ./lanes_firm_gives.bend as Fg
import ./lanes_host_starts.bend as Hs
import ./lanes_inside_step.bend as St
import ./lanes_lane.bend as L
import ./lanes_lane_named.bend as Ln
import ./lanes_meets.bend as Mt
import ./lanes_next_turn.bend as Nx

# LAW
def joins(+n9: Nat, +big: Gc.Le(Hs.Word.count(), n9), nl1: Nx.Next.law(), nl: Nx.Next.law(), ml: Mt.Meets.law(), free: Go.Free.law(n9), puts: Go.Puts.law(L.Deed.joins{}, n9), trap: Go.Trap.law(L.Deed.joins{}), gathers: Em.Gathers.law(L.Deed.joins{}), lim: Go.Limits.law(), halts: Ln.Halts.at(), wants: Ln.Wants.at(), shows: Ln.Shows.at(), stop: St.Halt.law(L.Deed.joins{})) -> L.Turn.law(L.Deed.joins{}):
  Bg.turn(L.Deed.joins{}, Bl2.open(L.Deed.joins{}, n9, big, nl1, nl, ml, Le.joins(), Le.joins.sure(), free, puts, trap, Em.odd(gathers), Fg.joins(), lim, halts, wants, shows), stop)
