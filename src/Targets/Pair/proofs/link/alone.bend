# Main goes on alone when the role beside it ended
# ================================================
#
# Statements, for the Partner law. A role that ended with any outcome, or whose machine is lost, is taken off by Link.died (Both.end of nest.bend).
# So the link promises main four things, whatever role two did before. L9 uses them with the invariant of whole.bend:
#   Died.law    when main waits for a call that role two had, main starts in the same step: the call has the answer local, and main runs it itself.
#   Rest.law    no other offer of main is left behind: each open offer without an answer is with the outside.
#   Idle.law    role two never starts again, and no take asks for it.
#   Offer.law   a later offer of main never goes to role two. Without another place for it main gets local at once.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./every.bend as Ev
import ./whole.bend as W
import ./goes.bend as G
import ./goes_on.bend as On
import ./due.bend as D

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def Died.law(+l: L.Link, +c: U32, +ts: List<&2, On.Take>, +cs: List<&2, On.Cell>) -> Type:
  G.Mine(l) -> So(L.Side.is_idle(G.one(l))) -> G.Awaited(l, c) -> D.Tab(c, L.Link.calls(l)) -> D.Opens(c, D.open2(l)) -> W.Fits.side(L.Link.side(l, L.Who.two{})) ->
    So(I.s.work(l, L.Who.two{}, c)) -> On.Real(ts, L.Link.died(l, L.Who.two{})) ->
    So(L.Side.runs(G.one(G.Launch.link(L.Link.launch(On.before(cs, On.takes(ts, L.Link.died(l, L.Who.two{}))), L.Who.one{})))))

# the offer c of main is with the outside
def Out.has(+l: L.Link, +c: U32) -> Bool:
  I.c.new(l, c, L.Who.out{}) || I.c.at(l, c, L.Who.out{})

def Rest.law(+l: L.Link, +d: I.Items(), +g: I.Ranks()) -> Type:
  W.Spots(y => I.Local(l, d, g, I.X.none(), y)) -> So(L.Link.main(l)) -> So(I.s.dead(l, L.Who.two{})) ->
    Ev.Every(c => So(Tt.so(I.c.open(l, c) && I.c.silent(l, c), Out.has(l, c))))

def Launch.is_none(x: L.Launch) -> Bool:
  match x:
    case L.Launch{_, None{}}:
      True{}
    case L.Launch{_, Some{_}}:
      False{}

def Act.asks_two(x: L.Acting) -> Bool:
  match x:
    case L.Acting{_, L.Act.take{+w}}:
      L.Who.is_same(w, L.Who.two{})
    case L.Acting{_, L.Act.wake{_}}:
      False{}
    case L.Acting{_, L.Act.idle{}}:
      False{}

# runs: False by the clause dead of inv.bend
def Idle.law(+l: L.Link, +w: L.Who) -> Type:
  So(I.s.dead(l, L.Who.two{})) -> So(Bool.not(I.s.runs(l, L.Who.two{}))) -> So(Bool.not(L.Who.is_same(w, L.Who.out{}))) ->
    K.P2(So(Launch.is_none(L.Link.launch(l, L.Who.two{}))), So(Bool.not(Act.asks_two(L.Link.act(l, w)))))

def places(l: L.Link) -> List<&2, L.Who>:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, ws, _, _, _, _}:
      ws

def goes_out(ws: List<&2, L.Who>) -> Bool:
  match ws:
    case Con{L.Who.out{}, _}:
      True{}
    case Con{L.Who.one{}, _}:
      False{}
    case Con{L.Who.two{}, _}:
      False{}
    case Nil{}:
      False{}

# c: the call of the new offer. Its answer is local when it does not go to the outside
def Offer.law(+l: L.Link, +c: U32) -> Type:
  So(I.s.dead(l, L.Who.two{})) -> So(I.c.open(l, c) && I.c.silent(l, c)) -> So(Bool.not(goes_out(places(l)))) ->
    So(Bool.not(I.c.silent(L.Link.offer(True{}, l, c, L.Who.one{}), c)))
