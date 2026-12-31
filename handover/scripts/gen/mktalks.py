# mktalks.py: writes talks.bend
B0='WORKTREE/src/Targets/Pair/proofs/link/'
IT='Maybe<&2, Bo.Item>'; OP='Maybe<&2, Ro.Open>'; OF='Maybe<&2, Pa.Offer>'
Q4=[('got',IT,'I.role.got'),('sent',IT,'I.role.sent'),('open',OP,'I.role.open'),('work',OF,'I.role.work')]
FN='-d: I.Items(), -g: I.Ranks(), -x: I.X, -y: I.X, +hl: Se.Fine(l, d, g, x), +hm: Se.Fine(m, d, g, y)'
TU='{got, sent, lent, wait, open, work, rest, asked}'; TP='{+got, +sent, +lent, +wait, +open, +work, +rest, +asked}'
t=f'''# A talk and its side
# ===================
#
# Written by mktalks.py. The four tables of a talk say what the link says of its side. Here: what a step of the link does to them, and what a command does to the talk.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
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
import ./ends.bend as En
import ./sees.bend as Se
import ./died.bend as Di

def So(b: Bool) -> Data:
  {{b == True{{}} : Bool}}

type Four is Data:
  Four{{got: {IT}, sent: {IT}, open: {OP}, work: {OF}}}

def role4(+d: I.Items(), +l: L.Link, +w: L.Who, +k: U32) -> Four:
  Four{{I.role.got(d, l, w, k), I.role.sent(d, l, w, k), I.role.open(d, l, w, k), I.role.work(d, l, w, k)}}

def out4(+d: I.Items(), +l: L.Link, +k: U32) -> Four:
  Four{{I.out.got(d, l, k), I.out.sent(d, l, k), I.out.open(d, l, k), I.out.work(d, l, k)}}

def talk4(+u: Ro.Talk, +k: U32) -> Four:
  Four{{Ro.Table.get(~Bo.Item, Ro.Talk.got(u), k), Ro.Table.get(~Bo.Item, W.sent(u), k), Ro.Table.get(~Ro.Open, W.open(u), k), Ro.Table.get(~Pa.Offer, W.work(u), k)}}

def side4(+d: I.Items(), +l: L.Link, w: L.Who, +k: U32) -> Four:
  match w:
    case L.Who.one{{}}:
      role4(d, l, L.Who.one{{}}, k)
    case L.Who.two{{}}:
      role4(d, l, L.Who.two{{}}, k)
    case L.Who.out{{}}:
      out4(d, l, k)

# u is the talk of the role w
def Talks(-l: L.Link, -d: I.Items(), -w: L.Who, -u: Ro.Talk) -> Data:
  K.P2(Ev.Every(k => {{talk4(u, k) == role4(d, l, w, k) : Four}}), W.Once(u))

def four.eq(-a: {IT}, -a2: {IT}, -b: {IT}, -b2: {IT}, -c: {OP}, -c2: {OP}, -e: {OF}, -e2: {OF}, h1: {{a == a2 : {IT}}}, h2: {{b == b2 : {IT}}}, h3: {{c == c2 : {OP}}}, h4: {{e == e2 : {OF}}}) -> {{Four{{a, b, c, e}} == Four{{a2, b2, c2, e2}} : Four}}:
  %h1 : {{Four{{a, b, c, e}} == Four{{_, b2, c2, e2}} : Four}}
  %h2 : {{Four{{a, b, c, e}} == Four{{a, _, c2, e2}} : Four}}
  %h3 : {{Four{{a, b, c, e}} == Four{{a, b, _, e2}} : Four}}
  %h4 : {{Four{{a, b, c, e}} == Four{{a, b, c, _}} : Four}}
  {{==}}
'''
for f,ty in (('got',IT),('sent',IT),('open',OP),('work',OF)):
    pat=', '.join('x' if g==f else '_' for g in ('got','sent','open','work'))
    t+=f'''
def Four.{f}(q: Four) -> {ty}:
  match q:
    case Four{{{pat}}}:
      x
'''
t+=f'''
# The blocks stay
# ---------------

def got.calm(+d: I.Items(), +l: L.Link, +m: L.Link, +w: L.Who, +k: U32, e: {{Tc.calm.side(L.Link.side(m, w)) == Tc.calm.side(L.Link.side(l, w)) : Tc.CalmSide}}) -> {{I.role.got(d, m, w, k) == I.role.got(d, l, w, k) : {IT}}}:
  %view.is(L.Link.side(m, w)) : {{I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(_), k), n => I.item(d, n)) == I.role.got(d, l, w, k) : {IT}}}
  %view.is(L.Link.side(l, w)) : {{I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(Di.Calm.view(Tc.calm.side(L.Link.side(m, w)))), k), n => I.item(d, n)) == I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(_), k), n => I.item(d, n)) : {IT}}}
  Equal.cong(Tc.CalmSide, {IT}, z => I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(Di.Calm.view(z)), k), n => I.item(d, n)), Tc.calm.side(L.Link.side(m, w)), Tc.calm.side(L.Link.side(l, w)), e)

def sent.calm(+d: I.Items(), +l: L.Link, +m: L.Link, +w: L.Who, +k: U32, e: {{Tc.calm.side(L.Link.side(m, w)) == Tc.calm.side(L.Link.side(l, w)) : Tc.CalmSide}}) -> {{I.role.sent(d, m, w, k) == I.role.sent(d, l, w, k) : {IT}}}:
  %keys.is(L.Link.side(m, w)) : {{I.by(U32, Bo.Item, Tr.Tree.get(~U32, _, k), n => I.item(d, n)) == I.role.sent(d, l, w, k) : {IT}}}
  %keys.is(L.Link.side(l, w)) : {{I.by(U32, Bo.Item, Tr.Tree.get(~U32, Di.Calm.keys(Tc.calm.side(L.Link.side(m, w))), k), n => I.item(d, n)) == I.by(U32, Bo.Item, Tr.Tree.get(~U32, _, k), n => I.item(d, n)) : {IT}}}
  Equal.cong(Tc.CalmSide, {IT}, z => I.by(U32, Bo.Item, Tr.Tree.get(~U32, Di.Calm.keys(z), k), n => I.item(d, n)), Tc.calm.side(L.Link.side(m, w)), Tc.calm.side(L.Link.side(l, w)), e)

# The call c, that w offered with the ticket t, is closed
# -------------------------------------------------------

def shut.role(+d: I.Items(), +l: L.Link, +m: L.Link, -g: I.Ranks(), -x: I.X, -y: I.X, +hl: Se.Fine(l, d, g, x), +hm: Se.Fine(m, d, g, y), +w: L.Who, +j: U32, +c: U32, +hc: {{Se.tick(l, w, j) == Some{{c}} : Maybe<&2, U32>}}, +t: Tc.Turn(l, m, [c], Nil{{}}), +v: L.Who, +k: U32) ->
  {{role4(d, m, v, k) == Four{{I.role.got(d, l, v, k), I.role.sent(d, l, v, k), Tb.pick(Ro.Open, L.Who.is_same(w, v) && U32.is_eq(j, k), None{{}}, I.role.open(d, l, v, k)), I.role.work(d, l, v, k)}} : Four}}:
  +e = {{En.side.turn(l, m, [c], Nil{{}}, v, t) : {{Tc.calm.side(L.Link.side(m, v)) == Tc.calm.side(L.Link.side(l, v)) : Tc.CalmSide}}}}
  +u = {{Ov.turn.every(l, m, [c], Nil{{}}, t) : Se.Turns(l, m, [c], Nil{{}})}}
  four.eq(I.role.got(d, m, v, k), I.role.got(d, l, v, k), I.role.sent(d, m, v, k), I.role.sent(d, l, v, k), I.role.open(d, m, v, k), Tb.pick(Ro.Open, L.Who.is_same(w, v) && U32.is_eq(j, k), None{{}}, I.role.open(d, l, v, k)), I.role.work(d, m, v, k), I.role.work(d, l, v, k),
    got.calm(d, l, m, v, k, e), sent.calm(d, l, m, v, k, e), Se.role.open.one(l, m, d, g, x, y, hl, hm, w, j, c, hc, Nil{{}}, u, v, k), Se.role.work.turn(l, m, d, [c], Nil{{}}, u, v, k))

def shut.out(+d: I.Items(), +l: L.Link, +m: L.Link, -g: I.Ranks(), -x: I.X, -y: I.X, +hl: Se.Fine(l, d, g, x), +hm: Se.Fine(m, d, g, y), +w: L.Who, +j: U32, +c: U32, +hc: {{Se.tick(l, w, j) == Some{{c}} : Maybe<&2, U32>}}, +t: Tc.Turn(l, m, [c], Nil{{}}), +k: U32) ->
  {{out4(d, m, k) == Four{{I.out.got(d, l, k), I.out.sent(d, l, k), I.out.open(d, l, k), Tb.pick(Pa.Offer, L.Who.is_same(w, L.Who.out{{}}) && U32.is_eq(j, k), None{{}}, I.out.work(d, l, k))}} : Four}}:
  +e = {{En.side.turn(l, m, [c], Nil{{}}, L.Who.out{{}}, t) : {{Tc.calm.side(L.Link.side(m, L.Who.out{{}})) == Tc.calm.side(L.Link.side(l, L.Who.out{{}})) : Tc.CalmSide}}}}
  +u = {{Ov.turn.every(l, m, [c], Nil{{}}, t) : Se.Turns(l, m, [c], Nil{{}})}}
  four.eq(I.out.got(d, m, k), I.out.got(d, l, k), I.out.sent(d, m, k), I.out.sent(d, l, k), I.out.open(d, m, k), I.out.open(d, l, k), I.out.work(d, m, k), Tb.pick(Pa.Offer, L.Who.is_same(w, L.Who.out{{}}) && U32.is_eq(j, k), None{{}}, I.out.work(d, l, k)),
    sent.calm(d, l, m, L.Who.out{{}}, k, e), got.calm(d, l, m, L.Who.out{{}}, k, e), Se.out.open.turn(l, m, d, g, x, y, hl, hm, [c], Nil{{}}, u, k), Se.out.work.one(l, m, d, g, x, y, hl, hm, w, j, c, hc, Nil{{}}, u, k))

# The other sides
# ---------------

def Same.at(-d: I.Items(), -l: L.Link, -m: L.Link, -v: L.Who, +k: U32) -> Data:
  {{side4(d, m, v, k) == side4(d, l, v, k) : Four}}

# no talk but that of w sees a change
def Others(-d: I.Items(), -l: L.Link, -m: L.Link, +w: L.Who) -> Data:
  W.Sides(v => W.Unless(L.Who.is_same(w, v), Ev.Every(k => Same.at(d, l, m, v, k))))
'''
t=t.replace("def got.calm(","""def view.is(s: L.Side) -> {Di.Calm.view(Tc.calm.side(s)) == L.Side.view(s) : L.View}:
  match s:
    case L.Side{%s}:
      {==}

def keys.is(s: L.Side) -> {Di.Calm.keys(Tc.calm.side(s)) == L.Side.keys(s) : L.Dict(U32)}:
  match s:
    case L.Side{%s}:
      {==}

def got.calm("""%((', '.join(['_']*14),)*2),1).replace("import ./ends.bend as En\n","import ./over.bend as Ov\nimport ./ends.bend as En\n")
open(B0+'talks.bend','w').write(t)
