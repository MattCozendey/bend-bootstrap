# The one who offered a call runs it
# ==================================
#
# Link.wake stops an open call that the other role has, and all that it offered. The call gets the answer local, so the one who waits for it goes on.

import Base
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./traces.bend as Tc
import ./stops.bend as St
import ./free.bend as Fr
import ./close.bend as Cs
import ./to_stop.bend as To

# nothing is wrong
def plain(d: I.Items(), g: I.Ranks(), h: Re.Held) -> St.Mid:
  St.Mid{d, g, h, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}

def wake(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: Re.Held, +c: U32, ho: Cs.So(I.c.open(l, c)), old: W.Spots(y => I.Local(l, d, g, I.X.none(), y)), r: Rs.Rest(l, h, 0n, 0n)) ->
  Fr.Then(l, L.Link.wake(l, c), plain(d, g, h), Nil{}, 0n, 0n, Nil{}, Nil{}):
  Cs.stop.all(l, plain(d, g, h), c, 0n, Tuple{To.to_stop(l, d, g, c, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}, old, ho), r})
