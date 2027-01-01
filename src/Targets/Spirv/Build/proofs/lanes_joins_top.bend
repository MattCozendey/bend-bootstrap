# The kinds joins, pops and skips, whole
# ======================================
#
# LAWs joins, pops, skips: L.Turn.law of ./lanes_lane.bend from the laws that are still open, each by its name.

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ./lanes_behind_empty.bend as Em
import ./lanes_behind_goes.bend as Go
import ./lanes_behind_ground.bend as Bg
import ./lanes_behind_law.bend as Bl2
import ./lanes_behind_leads.bend as Le
import ./lanes_behind_less.bend as Ls
import ./lanes_behind_own.bend as Ow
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

# LAW. Pop forgets the last entry when the lane is in its frame: less gives the entries behind it
def pops(+n9: Nat, +big: Gc.Le(Hs.Word.count(), n9), nl1: Nx.Next.law(), nl: Nx.Next.law(), ml: Mt.Meets.law(), free: Go.Free.law(n9), less: Ls.Less.law(L.Deed.pops{}, n9), trap: Go.Trap.law(L.Deed.pops{}), odd: Bl2.Odd.law(L.Deed.pops{}), lim: Go.Limits.law(), halts: Ln.Halts.at(), wants: Ln.Wants.at(), shows: Ln.Shows.at(), stop: St.Halt.law(L.Deed.pops{})) -> L.Turn.law(L.Deed.pops{}):
  Bg.turn(L.Deed.pops{}, Ow.open(L.Deed.pops{}, n9, big, nl1, nl, ml, Le.pops(), Le.pops.sure(), free, Ls.ends(L.Deed.pops{}, n9, less, halts, wants, shows), trap, odd, Fg.pops(), lim), stop)

# LAW. Back forgets the last entry, which is given. Then the turn goes on as joins, pops, a call, or says (the value of the own work)
def skips(+n9: Nat, +big: Gc.Le(Hs.Word.count(), n9), nl1: Nx.Next.law(), nl: Nx.Next.law(), ml: Mt.Meets.law(), leads: Go.Leads.law(L.Deed.skips{}), heads: Go.Heads.law(L.Deed.skips{}), free: Go.Free.law(n9), puts: Ow.Ends.law(L.Deed.skips{}, n9), trap: Go.Trap.law(L.Deed.skips{}), odd: Bl2.Odd.law(L.Deed.skips{}), rest: Bl2.Rest.law(L.Deed.skips{}), lim: Go.Limits.law(), stop: St.Halt.law(L.Deed.skips{})) -> L.Turn.law(L.Deed.skips{}):
  Bg.turn(L.Deed.skips{}, Ow.open(L.Deed.skips{}, n9, big, nl1, nl, ml, leads, heads, free, puts, trap, odd, rest, lim), stop)
