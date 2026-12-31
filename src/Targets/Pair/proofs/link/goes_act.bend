# A take does nothing only when there is nothing to do
# ====================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../link.bend as L
import ./goes.bend as G

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# P: what the later take says
def woken(x: L.Woken, other: L.Link -> L.Acting, -P: L.Link -> Data, h: So(G.Act.is_idle(L.Woken.act(x, other))), ih: @+m: L.Link -> So(G.Act.is_idle(other(m))) -> P(m)) -> K.P2(So(G.Woken.is_none(x)), P(G.Woken.link(x))):
  match x:
    case L.Woken{+l, Some{+c}}:
      K.ff(K.P2(So(False{}), P(l)), h)
    case L.Woken{+l, None{}}:
      Tuple{{==}, ih(l)(h)}

def join(b: Bool, -x: L.Woken, -P: L.Link -> Data, e: {b == False{} : Bool}, h: K.P2(So(G.Woken.is_none(x)), P(G.Woken.link(x)))) -> K.P2(K.P2(So(Bool.not(b)), So(G.Woken.is_none(x))), P(G.Woken.link(x))):
  match b h:
    case False{} Tuple{a, c}:
      Tuple{Tuple{{==}, a}, c}
    case True{} _:
      K.ft(K.P2(K.P2(So(Bool.not(True{})), So(G.Woken.is_none(x))), P(G.Woken.link(x))), e)

def runs(b: Bool, +l: L.Link, +w: L.Who, other: L.Link -> L.Acting, -P: L.Link -> Data, +e: {L.Side.runs(L.Link.side(l, w)) == b : Bool}, h: So(G.Act.is_idle(L.Runs.act(b, l, w, other))), ih: @+m: L.Link -> So(G.Act.is_idle(other(m))) -> P(m)) ->
  K.P2(G.Rests(l, w), P(G.Woken.link(L.Link.near(l, w)))):
  match b:
    case True{}:
      K.ff(K.P2(G.Rests(l, w), P(G.Woken.link(L.Link.near(l, w)))), h)
    case False{}:
      join(L.Side.runs(L.Link.side(l, w)), L.Link.near(l, w), P, e, woken(L.Link.near(l, w), other, P, h, ih))

def first(-l: L.Link, -v: L.Who, h: K.P2(G.Rests(l, v), K.P2(G.Rests(G.Woken.link(L.Link.near(l, v)), L.Who.other(v)), Unit))) -> K.P2(G.Rests(l, v), G.Rests(G.Woken.link(L.Link.near(l, v)), L.Who.other(v))):
  match h:
    case Tuple{a, Tuple{b, _}}:
      Tuple{a, b}

# LAW
def act(+l: L.Link, +v: L.Who) -> G.Act.law(l, v):
  h => first(l, v, runs(L.Side.runs(L.Link.side(l, v)), l, v, m => L.Link.act_of(m, L.Who.other(v), k => L.Acting{k, L.Act.idle{}}), m => K.P2(G.Rests(m, L.Who.other(v)), Unit), {==}, h,
    +m => g => runs(L.Side.runs(L.Link.side(m, L.Who.other(v))), m, L.Who.other(v), k => L.Acting{k, L.Act.idle{}}, k => Unit, {==}, g, +k => _ => Unit{})))
