# Main goes on when the role that it waits for ends
# =================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../link.bend as L
import ./inv.bend as I
import ./keys.bend as Ks
import ./whole.bend as W
import ./goes.bend as G
import ./goes_wake.bend as Wk
import ./goes_due.bend as Gd
import ./goes_on.bend as On
import ./silent.bend as Si
import ./due.bend as D
import ./pend.bend as Pe
import ./pend_end.bend as En
import ./alone.bend as Al

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def pend(+l: L.Link, +c: U32, a: Wk.Loud(False{}, l), w: G.Awaited(l, c), t: D.Tab(c, L.Link.calls(l)), p: D.Opens(c, D.open2(l))) -> Pe.Pend(c, l):
  match w:
    case Tuple{x, y}:
      Tuple{a, Tuple{Tuple{Si.join(I.call(l, c), x), y}, Tuple{t, p}}}

def work(-s: L.Side, h: W.Fits.side(s)) -> Ks.Fit(Unit, L.Side.work(s)):
  match h:
    case Tuple{a, _}:
      a

# LAW
def died(+l: L.Link, +c: U32, +ts: List<&2, On.Take>, +cs: List<&2, On.Cell>) -> Al.Died.law(l, c, ts, cs):
  h => i => w => t => p => f => b => r =>
    D.runs(c, On.before(cs, On.takes(ts, L.Link.died(l, L.Who.two{}))), On.held(cs, c, On.takes(ts, L.Link.died(l, L.Who.two{})),
      On.tooks(ts, c, L.Link.died(l, L.Who.two{}), En.died(c, l, pend(l, c, Gd.first.loud(l, h, i), w, t, p), b, work(L.Link.side(l, L.Who.two{}), f)), r)))
