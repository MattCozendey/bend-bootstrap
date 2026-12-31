# A call is over, and can have a value
# ====================================
#
# Written by mkvalue.py from talk_over.bend, for a step after which the call that is over can have a value.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/taut.bend as Tt
import ../../body.bend as Bo
import ../../partner.bend as Pa
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./gets.bend as Ge
import ./atoms.bend as At
import ./tables.bend as Tb
import ./opens.bend as Op
import ./traces.bend as Tc
import ./close.bend as Cs
import ./over.bend as Ov
import ./ends.bend as En
import ./sees.bend as Se
import ./died.bend as Di

import ./talks.bend as Ta
import ./view.bend as Vw
import ./evict.bend as Ec
import ./release_run.bend as Rn
import ./look.bend as Lo

import ./talk_steps.bend as Ts
import ./sees_value.bend as Sv
import ./talk_over.bend as To

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# a call that is done can have a value now
def Turned(-l: L.Link, -m: L.Link, -cut: L.Us(), -done: L.Us()) -> Data:
  Tc.Turns(True{}, l, m, cut, done)

def side.turn(+l: L.Link, +m: L.Link, -cut: L.Us(), -done: L.Us(), +w: L.Who, t: Turned(l, m, cut, done)) -> {Tc.calm.side(L.Link.side(m, w)) == Tc.calm.side(L.Link.side(l, w)) : Tc.CalmSide}:
  match t:
    case Tuple{e, _}:
      %En.side.calm(m, w) : {_ == Tc.calm.side(L.Link.side(l, w)) : Tc.CalmSide}
      %En.side.calm(l, w) : {En.calm.at(Tc.calm(m), w) == _ : Tc.CalmSide}
      Equal.cong(Tc.Calm, Tc.CalmSide, z => En.calm.at(z, w), Tc.calm(m), Tc.calm(l), e)

def turned(-l: L.Link, -m: L.Link, -cut: L.Us(), -done: L.Us(), t: Turned(l, m, cut, done)) -> Sv.Turns(l, m, cut, done):
  match t:
    case Tuple{_, e}:
      e

def role.open.over(+l: L.Link, +m: L.Link, +d: I.Items(), -g: I.Ranks(), -x: I.X, -y: I.X, +hl: Se.Fine(l, d, g, x), +hm: Se.Fine(m, d, g, y), +cut: L.Us(), -done: L.Us(), +t: Sv.Turns(l, m, cut, done), +c: U32, +hc: Se.Parts(l, cut, c), +w: L.Who, +k: U32) ->
  {I.role.open(d, m, w, k) == Op.left(I.role.open(d, l, w, k), c) : Maybe<&2, Ro.Open>}:
  %Equal.sym(Maybe<&2, Ro.Open>, I.role.open(d, l, w, k), Se.by.tick(Ro.Open, Se.tick(l, w, k), l, o => Se.see.open(d, o)), Se.role.open(l, d, g, x, hl, w, k)) : {I.role.open(d, m, w, k) == Op.left(_, c) : Maybe<&2, Ro.Open>}
  Equal.trans(Maybe<&2, Ro.Open>, I.role.open(d, m, w, k), Se.cut.at(Ro.Open, Se.tick(l, w, k), l, cut, o => Se.see.open(d, o)), Op.left(Se.by.tick(Ro.Open, Se.tick(l, w, k), l, o => Se.see.open(d, o)), c),
    Sv.role.open.turn(l, m, d, g, x, y, hl, hm, cut, done, t, w, k), Se.left.at(Se.tick(l, w, k), l, d, cut, c, hc))

type Over is Data:
  Over{d: I.Items(), l: L.Link, m: L.Link, g: I.Ranks(), x: I.X, y: I.X, cut: L.Us(), c: U32, n: U32, w: L.Who, r: Maybe<&2, U32>, v: L.Who}

def over.know(q: Over) -> Data:
  match q:
    case Over{d, l, m, g, x, y, +cut, c, n, w, r, v}:
      K.P2(Se.Fine(l, d, g, x), K.P2(Se.Fine(m, d, g, y), K.P2(Se.Parts(l, cut, c), K.P2({Tc.has(l, c) == Some{Tc.Has{n, w, r}} : Maybe<&2, Tc.Has>}, K.P2(Turned(l, m, cut, [c]), {L.Who.is_same(w, v) == False{} : Bool})))))

def over.goal(q: Over, +k: U32) -> Data:
  match q:
    case Over{d, l, m, _, _, _, _, _, _, _, _, v}:
      Ta.Same.at(d, l, m, v, k)

def over.role(+d: I.Items(), +l: L.Link, +m: L.Link, +g: I.Ranks(), +x: I.X, +y: I.X, +cut: L.Us(), +c: U32, +n: U32, +w: L.Who, +r: Maybe<&2, U32>, +v: L.Who, +k: U32, +h: over.know(Over{d, l, m, g, x, y, cut, c, n, w, r, v})) -> {Ta.role4(d, m, v, k) == Ta.role4(d, l, v, k) : Ta.Four}:
  match h:
    case Tuple{+hl, Tuple{+hm, Tuple{+hp, Tuple{+hc, Tuple{+t, +e}}}}}:
      +s = {side.turn(l, m, cut, [c], v, t) : {Tc.calm.side(L.Link.side(m, v)) == Tc.calm.side(L.Link.side(l, v)) : Tc.CalmSide}}
      +u = {turned(l, m, cut, [c], t) : Sv.Turns(l, m, cut, [c])}
      Ta.four.eq(I.role.got(d, m, v, k), I.role.got(d, l, v, k), I.role.sent(d, m, v, k), I.role.sent(d, l, v, k), I.role.open(d, m, v, k), I.role.open(d, l, v, k), I.role.work(d, m, v, k), I.role.work(d, l, v, k), Ta.got.calm(d, l, m, v, k, s), Ta.sent.calm(d, l, m, v, k, s),
        Equal.trans(Maybe<&2, Ro.Open>, I.role.open(d, m, v, k), Se.cut.at(Ro.Open, Se.tick(l, v, k), l, cut, z => Se.see.open(d, z)), I.role.open(d, l, v, k), Sv.role.open.turn(l, m, d, g, x, y, hl, hm, cut, [c], u, v, k),
          Equal.trans(Maybe<&2, Ro.Open>, Se.cut.at(Ro.Open, Se.tick(l, v, k), l, cut, z => Se.see.open(d, z)), Se.by.tick(Ro.Open, Se.tick(l, v, k), l, z => Se.see.open(d, z)), I.role.open(d, l, v, k), To.cut.none(Se.tick(l, v, k), Ro.Open, l, d, g, x, cut, c, n, w, r, v, k, hl, hp, hc, e, {==}, z => Se.see.open(d, z)),
            Equal.sym(Maybe<&2, Ro.Open>, I.role.open(d, l, v, k), Se.by.tick(Ro.Open, Se.tick(l, v, k), l, z => Se.see.open(d, z)), Se.role.open(l, d, g, x, hl, v, k)))),
        To.pick.this(Pa.Offer, c, k, I.role.work(d, m, v, k), z => I.role.work(d, l, v, z), To.work.none(d, l, c, n, w, r, v, hc, e), Sv.role.work.turn(l, m, d, cut, [c], u, v, k)))

def over.out(+d: I.Items(), +l: L.Link, +m: L.Link, +g: I.Ranks(), +x: I.X, +y: I.X, +cut: L.Us(), +c: U32, +n: U32, +w: L.Who, +r: Maybe<&2, U32>, +k: U32, +h: over.know(Over{d, l, m, g, x, y, cut, c, n, w, r, L.Who.out{}})) -> {Ta.out4(d, m, k) == Ta.out4(d, l, k) : Ta.Four}:
  match h:
    case Tuple{+hl, Tuple{+hm, Tuple{+hp, Tuple{+hc, Tuple{+t, +e}}}}}:
      +v = {L.Who.out{} : L.Who}
      +s = {side.turn(l, m, cut, [c], v, t) : {Tc.calm.side(L.Link.side(m, v)) == Tc.calm.side(L.Link.side(l, v)) : Tc.CalmSide}}
      +u = {turned(l, m, cut, [c], t) : Sv.Turns(l, m, cut, [c])}
      Ta.four.eq(I.out.got(d, m, k), I.out.got(d, l, k), I.out.sent(d, m, k), I.out.sent(d, l, k), I.out.open(d, m, k), I.out.open(d, l, k), I.out.work(d, m, k), I.out.work(d, l, k), Ta.sent.calm(d, l, m, v, k, s), Ta.got.calm(d, l, m, v, k, s),
        To.pick.this(Ro.Open, c, k, I.out.open(d, m, k), z => I.out.open(d, l, z), To.out.none(d, l, g, x, hl, c, n, w, r, hc, e), Sv.out.open.turn(l, m, d, g, x, y, hl, hm, cut, [c], u, k)),
        Equal.trans(Maybe<&2, Pa.Offer>, I.out.work(d, m, k), Se.cut.at(Pa.Offer, Se.tick(l, v, k), l, cut, z => Se.see.offer(d, z)), I.out.work(d, l, k), Sv.out.work.turn(l, m, d, g, x, y, hl, hm, cut, [c], u, k),
          Equal.trans(Maybe<&2, Pa.Offer>, Se.cut.at(Pa.Offer, Se.tick(l, v, k), l, cut, z => Se.see.offer(d, z)), Se.by.tick(Pa.Offer, Se.tick(l, v, k), l, z => Se.see.offer(d, z)), I.out.work(d, l, k), To.cut.none(Se.tick(l, v, k), Pa.Offer, l, d, g, x, cut, c, n, w, r, v, k, hl, hp, hc, e, {==}, z => Se.see.offer(d, z)),
            Equal.sym(Maybe<&2, Pa.Offer>, I.out.work(d, l, k), Se.by.tick(Pa.Offer, Se.tick(l, v, k), l, z => Se.see.offer(d, z)), Se.out.work(l, d, g, x, hl, k)))))

def over.each(+q: Over, +h: over.know(q), +k: U32) -> over.goal(q, k):
  match q:
    case Over{+d, +l, +m, +g, +x, +y, +cut, +c, +n, +w, +r, L.Who.one{}}:
      over.role(d, l, m, g, x, y, cut, c, n, w, r, L.Who.one{}, k, h)
    case Over{+d, +l, +m, +g, +x, +y, +cut, +c, +n, +w, +r, L.Who.two{}}:
      over.role(d, l, m, g, x, y, cut, c, n, w, r, L.Who.two{}, k, h)
    case Over{+d, +l, +m, +g, +x, +y, +cut, +c, +n, +w, +r, L.Who.out{}}:
      over.out(d, l, m, g, x, y, cut, c, n, w, r, k, h)

def over.if(b: Bool, +d: I.Items(), +l: L.Link, +m: L.Link, +g: I.Ranks(), +x: I.X, +y: I.X, +cut: L.Us(), +c: U32, +n: U32, +w: L.Who, +r: Maybe<&2, U32>, +v: L.Who, +h: K.P2(Se.Fine(l, d, g, x), K.P2(Se.Fine(m, d, g, y), K.P2(Se.Parts(l, cut, c), K.P2({Tc.has(l, c) == Some{Tc.Has{n, w, r}} : Maybe<&2, Tc.Has>}, Turned(l, m, cut, [c]))))), +e: {L.Who.is_same(w, v) == b : Bool}) -> W.Unless(b, Ev.Every(k => Ta.Same.at(d, l, m, v, k))):
  match b h:
    case True{} _:
      Unit{}
    case False{} Tuple{+hl, Tuple{+hm, Tuple{+hp, Tuple{+hc, +t}}}}:
      Ev.in(~Over, ~over.know, ~over.goal, ~over.each, Over{d, l, m, g, x, y, cut, c, n, w, r, v}, Tuple{hl, Tuple{hm, Tuple{hp, Tuple{hc, Tuple{t, e}}}}})

def others.over(+d: I.Items(), +l: L.Link, +m: L.Link, +g: I.Ranks(), +x: I.X, +y: I.X, +cut: L.Us(), +c: U32, +n: U32, +w: L.Who, +r: Maybe<&2, U32>, +h: K.P2(Se.Fine(l, d, g, x), K.P2(Se.Fine(m, d, g, y), K.P2(Se.Parts(l, cut, c), K.P2({Tc.has(l, c) == Some{Tc.Has{n, w, r}} : Maybe<&2, Tc.Has>}, Turned(l, m, cut, [c])))))) -> Ta.Others(d, l, m, w):
  W.Three{over.if(L.Who.is_same(w, L.Who.one{}), d, l, m, g, x, y, cut, c, n, w, r, L.Who.one{}, h, {==}), over.if(L.Who.is_same(w, L.Who.two{}), d, l, m, g, x, y, cut, c, n, w, r, L.Who.two{}, h, {==}), over.if(L.Who.is_same(w, L.Who.out{}), d, l, m, g, x, y, cut, c, n, w, r, L.Who.out{}, h, {==})}

def own.over(+d: I.Items(), +l: L.Link, +m: L.Link, +g: I.Ranks(), +x: I.X, +y: I.X, +cut: L.Us(), +c: U32, +n: U32, +w: L.Who, +r: Maybe<&2, U32>, +k: U32, +hl: Se.Fine(l, d, g, x), +hm: Se.Fine(m, d, g, y), +hp: Se.Parts(l, cut, c), +t: Turned(l, m, cut, [c])) ->
  {Ta.role4(d, m, w, k) == Ta.Four{I.role.got(d, l, w, k), I.role.sent(d, l, w, k), Op.left(I.role.open(d, l, w, k), c), Tb.pick(Pa.Offer, I.has([c], k), None{}, I.role.work(d, l, w, k))} : Ta.Four}:
  +s = {side.turn(l, m, cut, [c], w, t) : {Tc.calm.side(L.Link.side(m, w)) == Tc.calm.side(L.Link.side(l, w)) : Tc.CalmSide}}
  +u = {turned(l, m, cut, [c], t) : Sv.Turns(l, m, cut, [c])}
  Ta.four.eq(I.role.got(d, m, w, k), I.role.got(d, l, w, k), I.role.sent(d, m, w, k), I.role.sent(d, l, w, k), I.role.open(d, m, w, k), Op.left(I.role.open(d, l, w, k), c), I.role.work(d, m, w, k), Tb.pick(Pa.Offer, I.has([c], k), None{}, I.role.work(d, l, w, k)), Ta.got.calm(d, l, m, w, k, s), Ta.sent.calm(d, l, m, w, k, s),
    role.open.over(l, m, d, g, x, y, hl, hm, cut, [c], u, c, hp, w, k), Sv.role.work.turn(l, m, d, cut, [c], u, w, k))
