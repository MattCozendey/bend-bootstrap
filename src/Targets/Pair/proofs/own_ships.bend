# The coordinator that ships, with the machines of the pair
# =========================================================
#
# LEMMA start.is: it starts as low.bend does with the links of own_links.bend, so its routes copy.
# FACTS ships.is_loop, ships.falls: the two laws for its operations. steps.bend sends one more request before the result; these facts
# are about low.bend, before that. own_shipped.bend has the law for steps.bend.

import Base
import ../Model/host.bend as H
import ../Model/raw_loop.bend as Rl
import ../instances.bend as I
import ../low.bend as Lo
import ../steps.bend as St
import ../top.bend as To
import ../Model/raw_fall.bend as Rf
import ./own_links.bend as Re
import ./own_loop.bend as Rr

# LEMMA
def start.is() -> {St.start() == St.State.runs{Lo.Low.start(~To.Top, To.Top.start(St.cap(), St.slots()), Re.links())} : St.State}:
  {==}

def ships.is_loop() ->
  Rl.Session.is_loop(~I.X, ~I.read, ~I.step, ~Re.is_free(), ~I.restore, ~To.Top, ~To.Top.next, ~Lo.Low<To.Top>, ~Lo.Low.start(~To.Top), ~Lo.Low.step(~To.Top, ~To.Top.next)):
  Rr.any.is_loop(~To.Top, ~To.Top.next)

def ships.falls() ->
  Rf.Fall.is_loop(~I.X, ~I.read, ~I.step, ~Re.is_free(), ~I.restore, ~To.Top, ~To.Top.next, ~Lo.Low<To.Top>, ~Lo.Low.start(~To.Top), ~Lo.Low.step(~To.Top, ~To.Top.next)):
  Rr.any.falls(~To.Top, ~To.Top.next)
