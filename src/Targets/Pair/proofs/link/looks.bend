# What a side did not look at yet is something that it waits for
# ==============================================================
#
# Wait.named{cs, wake}: wake is a part of cs, and all of cs is in awaits. So a wake ends the wait. It is an invariant of its own, as the marks are.
# The files looks_*.bend go the way of marks_*.bend.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../link.bend as L
import ./inv.bend as I
import ./every.bend as Ev

def So(b: Bool) -> Data:
  {b == True{} : Bool}

type Seen is Data:
  Seen{wait: L.Wait, awaits: L.Marks()}

def see(s: L.Side) -> Seen:
  match s:
    case L.Side{_, _, _, _, _, wait, awaits, _, _, _, _, _, _, _}:
      Seen{wait, awaits}

def seen(l: L.Link, v: L.Who) -> Seen:
  see(L.Link.side(l, v))

def At(+q: Seen, +c: U32) -> Data:
  match q:
    case Seen{+x, +a}:
      So(Tt.so(I.has(I.Wait.wakes(x), c), I.has(I.Wait.names(x), c) && L.Dict.has(~Unit, a, c)))

def Sees(+q: Seen) -> Data:
  Ev.Every(c => At(q, c))

# LAW: what holds between the steps, for each side v
def Looks(+v: L.Who, +l: L.Link) -> Data:
  Sees(seen(l, v))
