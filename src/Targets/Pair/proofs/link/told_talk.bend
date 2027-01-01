# The talks after a new offer
# ===========================
#
# The talk of the role has one open offer more. The two others see nothing.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../body.bend as Bo
import ../../partner.bend as Pa
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./atoms.bend as At
import ./tables.bend as Tb
import ./opens.bend as Op
import ./traces.bend as Tc
import ./sees.bend as Se
import ./talks.bend as Ta
import ./told_state.bend as S
import ./told_sight.bend as Si

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# l: before the call c, that w offered with the ticket t. z: after it. v: who looks
type Rev is Data:
  Rev{l: L.Link, z: L.Link, d: I.Items(), g: I.Ranks(), x: I.X, c: U32, w: L.Who, t: U32, v: L.Who}

def Both(+q: Rev) -> Data:
  match q:
    case Rev{+l, +z, +d, +g, +x, +c, +w, +t, _}:
      K.P2(Se.Fine(l, d, g, x), K.P2(Se.Fine(z, d, g, x), K.P2(Se.Turns(z, l, [c], Nil{}), K.P2({Se.tick(z, w, t) == Some{c} : Maybe<&2, U32>}, Si.Same(l, z)))))

def Role.eq(+q: Rev, +k: U32) -> Data:
  match q:
    case Rev{+l, +z, +d, +g, +x, +c, +w, +t, +v}:
      {Ta.role4(d, l, v, k) == Ta.Four{I.role.got(d, z, v, k), I.role.sent(d, z, v, k), Tb.pick(Ro.Open, L.Who.is_same(w, v) && U32.is_eq(t, k), None{}, I.role.open(d, z, v, k)), I.role.work(d, z, v, k)} : Ta.Four}

def role.back(+q: Rev, h: Both(q), +k: U32) -> Role.eq(q, k):
  match q h:
    case Rev{+l, +z, +d, +g, +x, +c, +w, +t, +v} Tuple{+hl, Tuple{+hz, Tuple{+u, Tuple{+hc, +es}}}}:
      +e = {Equal.sym(Tc.CalmSide, Tc.calm.side(L.Link.side(z, v)), Tc.calm.side(L.Link.side(l, v)), Si.side(l, z, v, es)) : {Tc.calm.side(L.Link.side(l, v)) == Tc.calm.side(L.Link.side(z, v)) : Tc.CalmSide}}
      Ta.four.eq(I.role.got(d, l, v, k), I.role.got(d, z, v, k), I.role.sent(d, l, v, k), I.role.sent(d, z, v, k), I.role.open(d, l, v, k), Tb.pick(Ro.Open, L.Who.is_same(w, v) && U32.is_eq(t, k), None{}, I.role.open(d, z, v, k)), I.role.work(d, l, v, k), I.role.work(d, z, v, k),
        Ta.got.calm(d, z, l, v, k, e), Ta.sent.calm(d, z, l, v, k, e), Se.role.open.one(z, l, d, g, x, x, hz, hl, w, t, c, hc, Nil{}, u, v, k), Se.role.work.turn(z, l, d, [c], Nil{}, u, v, k))

def Out.eq(+q: Rev, +k: U32) -> Data:
  match q:
    case Rev{+l, +z, +d, +g, +x, +c, +w, +t, _}:
      {Ta.out4(d, l, k) == Ta.Four{I.out.got(d, z, k), I.out.sent(d, z, k), I.out.open(d, z, k), Tb.pick(Pa.Offer, L.Who.is_same(w, L.Who.out{}) && U32.is_eq(t, k), None{}, I.out.work(d, z, k))} : Ta.Four}

def out.back(+q: Rev, h: Both(q), +k: U32) -> Out.eq(q, k):
  match q h:
    case Rev{+l, +z, +d, +g, +x, +c, +w, +t, _} Tuple{+hl, Tuple{+hz, Tuple{+u, Tuple{+hc, +es}}}}:
      +e = {Equal.sym(Tc.CalmSide, Tc.calm.side(L.Link.side(z, L.Who.out{})), Tc.calm.side(L.Link.side(l, L.Who.out{})), Si.side(l, z, L.Who.out{}, es)) : {Tc.calm.side(L.Link.side(l, L.Who.out{})) == Tc.calm.side(L.Link.side(z, L.Who.out{})) : Tc.CalmSide}}
      Ta.four.eq(I.out.got(d, l, k), I.out.got(d, z, k), I.out.sent(d, l, k), I.out.sent(d, z, k), I.out.open(d, l, k), I.out.open(d, z, k), I.out.work(d, l, k), Tb.pick(Pa.Offer, L.Who.is_same(w, L.Who.out{}) && U32.is_eq(t, k), None{}, I.out.work(d, z, k)),
        Ta.sent.calm(d, z, l, L.Who.out{}, k, e), Ta.got.calm(d, z, l, L.Who.out{}, k, e), Se.out.open.turn(z, l, d, g, x, x, hz, hl, [c], Nil{}, u, k), Se.out.work.one(z, l, d, g, x, x, hz, hl, w, t, c, hc, Nil{}, u, k))

# The others
# ----------

def other.know(+q: Rev) -> Data:
  match q:
    case Rev{+l, +z, +d, +g, +x, +c, +w, +t, +v}:
      K.P2(Both(Rev{l, z, d, g, x, c, w, t, v}), {L.Who.is_same(w, v) == False{} : Bool})

def other.goal(q: Rev, +k: U32) -> Data:
  match q:
    case Rev{+l, +z, +d, _, _, _, _, _, +v}:
      {Ta.side4(d, z, v, k) == Ta.side4(d, l, v, k) : Ta.Four}

def Role.same(q: Rev, +k: U32) -> Data:
  match q:
    case Rev{+l, +z, +d, _, _, _, _, _, +v}:
      {Ta.role4(d, z, v, k) == Ta.role4(d, l, v, k) : Ta.Four}

def other.role(+q: Rev, h: other.know(q), +k: U32) -> Role.same(q, k):
  match q h:
    case Rev{+l, +z, +d, +g, +x, +c, +w, +t, +v} Tuple{+hb, +e}:
      Equal.sym(Ta.Four, Ta.role4(d, l, v, k), Ta.role4(d, z, v, k), (%e : {Ta.role4(d, l, v, k) == Ta.Four{I.role.got(d, z, v, k), I.role.sent(d, z, v, k), Tb.pick(Ro.Open, _ && U32.is_eq(t, k), None{}, I.role.open(d, z, v, k)), I.role.work(d, z, v, k)} : Ta.Four}; role.back(Rev{l, z, d, g, x, c, w, t, v}, hb, k)))

def other.at(v: L.Who, +l: L.Link, +z: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +c: U32, +w: L.Who, +t: U32, h: other.know(Rev{l, z, d, g, x, c, w, t, v}), +k: U32) -> {Ta.side4(d, z, v, k) == Ta.side4(d, l, v, k) : Ta.Four}:
  match v h:
    case L.Who.one{} +h1:
      other.role(Rev{l, z, d, g, x, c, w, t, L.Who.one{}}, h1, k)
    case L.Who.two{} +h1:
      other.role(Rev{l, z, d, g, x, c, w, t, L.Who.two{}}, h1, k)
    case L.Who.out{} Tuple{+hb, +e}:
      Equal.sym(Ta.Four, Ta.out4(d, l, k), Ta.out4(d, z, k), (%e : {Ta.out4(d, l, k) == Ta.Four{I.out.got(d, z, k), I.out.sent(d, z, k), I.out.open(d, z, k), Tb.pick(Pa.Offer, _ && U32.is_eq(t, k), None{}, I.out.work(d, z, k))} : Ta.Four}; out.back(Rev{l, z, d, g, x, c, w, t, L.Who.out{}}, hb, k)))

def other.each(+q: Rev, +h: other.know(q), +k: U32) -> other.goal(q, k):
  match q:
    case Rev{+l, +z, +d, +g, +x, +c, +w, +t, +v}:
      other.at(v, l, z, d, g, x, c, w, t, h, k)

def other.if(b: Bool, +l: L.Link, +z: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +c: U32, +w: L.Who, +t: U32, +v: L.Who, +eb: {L.Who.is_same(w, v) == b : Bool}, +h: Both(Rev{l, z, d, g, x, c, w, t, v})) -> W.Unless(b, Ev.Every(k => Ta.Same.at(d, l, z, v, k))):
  match b:
    case True{}:
      Unit{}
    case False{}:
      Ev.in(~Rev, ~other.know, ~other.goal, ~other.each, Rev{l, z, d, g, x, c, w, t, v}, Tuple{h, eb})

# LAW: the others see nothing of it
def others(+l: L.Link, +z: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +c: U32, +w: L.Who, +t: U32, +h: Both(Rev{l, z, d, g, x, c, w, t, w})) -> Ta.Others(d, l, z, w):
  W.Three{other.if(L.Who.is_same(w, L.Who.one{}), l, z, d, g, x, c, w, t, L.Who.one{}, {==}, h), other.if(L.Who.is_same(w, L.Who.two{}), l, z, d, g, x, c, w, t, L.Who.two{}, {==}, h), other.if(L.Who.is_same(w, L.Who.out{}), l, z, d, g, x, c, w, t, L.Who.out{}, {==}, h)}

# Its own talk
# ------------

# Ro.Told.fork gives this one
def forked(u: Ro.Talk, +t: U32, +o: Ro.Open) -> Ro.Talk:
  match u:
    case Ro.Talk{got, sent, lent, wait, open, work, rest, asked}:
      Ro.Talk{got, sent, lent, wait, Ro.Table.put(~Ro.Open, open, t, o), work, rest, asked}

def forked.kin(u: Ro.Talk, -t: U32, -o: Ro.Open) -> S.Kin(u, forked(u, t, o)):
  match u:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

type Own is Data:
  Own{q: Rev, u: Ro.Talk, o: Ro.Open}

def own.know(+p: Own) -> Data:
  match p:
    case Own{Rev{+l, +z, +d, +g, +x, +c, +w, +t, _}, +u, +o}:
      K.P2(Both(Rev{l, z, d, g, x, c, w, t, w}), K.P2(Ev.Every(k => {Ta.talk4(u, k) == Ta.role4(d, l, w, k) : Ta.Four}), {I.role.open(d, z, w, t) == Some{o} : Maybe<&2, Ro.Open>}))

def own.goal(p: Own, +k: U32) -> Data:
  match p:
    case Own{Rev{_, +z, +d, _, _, _, +w, +t, _}, +u, +o}:
      {Ta.talk4(forked(u, t, o), k) == Ta.role4(d, z, w, k) : Ta.Four}

def open.if(b: Bool, +z: L.Link, +d: I.Items(), +w: L.Who, +t: U32, +k: U32, -o: Ro.Open, -m: Maybe<&2, Ro.Open>, eb: {U32.is_eq(t, k) == b : Bool}, ho: {I.role.open(d, z, w, t) == Some{o} : Maybe<&2, Ro.Open>}, e: {m == Tb.pick(Ro.Open, b, None{}, I.role.open(d, z, w, k)) : Maybe<&2, Ro.Open>}) -> {Tb.pick(Ro.Open, b, Some{o}, m) == I.role.open(d, z, w, k) : Maybe<&2, Ro.Open>}:
  match b:
    case True{}:
      %Q.eq.of(t, k, eb) : {Some{o} == I.role.open(d, z, w, _) : Maybe<&2, Ro.Open>}
      Equal.sym(Maybe<&2, Ro.Open>, I.role.open(d, z, w, t), Some{o}, ho)
    case False{}:
      e

def own.of(u: Ro.Talk, +z: L.Link, +d: I.Items(), +w: L.Who, +t: U32, +k: U32, +o: Ro.Open, +ho: {I.role.open(d, z, w, t) == Some{o} : Maybe<&2, Ro.Open>}, +e: {Ta.talk4(u, k) == Ta.Four{I.role.got(d, z, w, k), I.role.sent(d, z, w, k), Tb.pick(Ro.Open, U32.is_eq(t, k), None{}, I.role.open(d, z, w, k)), I.role.work(d, z, w, k)} : Ta.Four}) -> {Ta.talk4(forked(u, t, o), k) == Ta.role4(d, z, w, k) : Ta.Four}:
  match u:
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked}:
      +a = {Ta.talk4(Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, k) : Ta.Four}
      +p = {Tb.pick(Ro.Open, U32.is_eq(t, k), None{}, I.role.open(d, z, w, k)) : Maybe<&2, Ro.Open>}
      +b = {Ta.Four{I.role.got(d, z, w, k), I.role.sent(d, z, w, k), p, I.role.work(d, z, w, k)} : Ta.Four}
      Ta.four.eq(Ro.Table.get(~Bo.Item, got, k), I.role.got(d, z, w, k), Ro.Table.get(~Bo.Item, sent, k), I.role.sent(d, z, w, k), Ro.Table.get(~Ro.Open, Ro.Table.put(~Ro.Open, open, t, o), k), I.role.open(d, z, w, k), Ro.Table.get(~Pa.Offer, work, k), I.role.work(d, z, w, k),
        Equal.cong(Ta.Four, Maybe<&2, Bo.Item>, r => Ta.Four.got(r), a, b, e), Equal.cong(Ta.Four, Maybe<&2, Bo.Item>, r => Ta.Four.sent(r), a, b, e),
        Equal.trans(Maybe<&2, Ro.Open>, Ro.Table.get(~Ro.Open, Ro.Table.put(~Ro.Open, open, t, o), k), Tb.pick(Ro.Open, U32.is_eq(t, k), Some{o}, Ro.Table.get(~Ro.Open, open, k)), I.role.open(d, z, w, k), Tb.table.put(~Ro.Open, open, t, o, k),
          open.if(U32.is_eq(t, k), z, d, w, t, k, o, Ro.Table.get(~Ro.Open, open, k), {==}, ho, Equal.cong(Ta.Four, Maybe<&2, Ro.Open>, r => Ta.Four.open(r), a, b, e))),
        Equal.cong(Ta.Four, Maybe<&2, Pa.Offer>, r => Ta.Four.work(r), a, b, e))

def own.each(+p: Own, +h: own.know(p), +k: U32) -> own.goal(p, k):
  match p h:
    case Own{Rev{+l, +z, +d, +g, +x, +c, +w, +t, _}, +u, +o} Tuple{+hb, Tuple{+hu, +ho}}:
      own.of(u, z, d, w, t, k, o, ho, Equal.trans(Ta.Four, Ta.talk4(u, k), Ta.role4(d, l, w, k), Ta.Four{I.role.got(d, z, w, k), I.role.sent(d, z, w, k), Tb.pick(Ro.Open, U32.is_eq(t, k), None{}, I.role.open(d, z, w, k)), I.role.work(d, z, w, k)}, Ev.out(j => {Ta.talk4(u, j) == Ta.role4(d, l, w, j) : Ta.Four}, hu, k),
        (%At.who.refl(w) : {Ta.role4(d, l, w, k) == Ta.Four{I.role.got(d, z, w, k), I.role.sent(d, z, w, k), Tb.pick(Ro.Open, _ && U32.is_eq(t, k), None{}, I.role.open(d, z, w, k)), I.role.work(d, z, w, k)} : Ta.Four}; role.back(Rev{l, z, d, g, x, c, w, t, w}, hb, k))))

def once(u: Ro.Talk, +t: U32, +o: Ro.Open, h: W.Once(u)) -> W.Once(forked(u, t, o)):
  match u h:
    case Ro.Talk{_, _, _, _, +open, _, _, _} Tuple{a, Tuple{b, Tuple{c, e}}}:
      Tuple{a, Tuple{b, Tuple{Op.once.put(~Ro.Open, open, t, o, c), e}}}

# LAW: the role has one open offer more
def talks(+l: L.Link, +z: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +c: U32, +w: L.Who, +t: U32, +u: Ro.Talk, +o: Ro.Open, +h: Both(Rev{l, z, d, g, x, c, w, t, w}), +ho: {I.role.open(d, z, w, t) == Some{o} : Maybe<&2, Ro.Open>}, ht: Ta.Talks(l, d, w, u)) -> Ta.Talks(z, d, w, forked(u, t, o)):
  match ht:
    case Tuple{+a, b}:
      Tuple{Ev.in(~Own, ~own.know, ~own.goal, ~own.each, Own{Rev{l, z, d, g, x, c, w, t, w}, u, o}, Tuple{h, Tuple{a, ho}}), once(u, t, o, b)}
