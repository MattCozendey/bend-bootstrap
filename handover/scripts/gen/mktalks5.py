# mktalks5.py: writes talk_rows.bend: the talk of a side after each command
from talkhead import *
WS=('one','two','out')
h=open(B0+'talk_over.bend').read(); imp=h[h.index('import Base'):h.index('def So(')]
FD='d: I.Items(), l: L.Link, m: L.Link, w: L.Who'
def tq(f,u): return {'got':f'Ro.Table.get(~Bo.Item, Ro.Talk.got({u}), k)','sent':f'Ro.Table.get(~Bo.Item, W.sent({u}), k)','open':f'Ro.Table.get(~Ro.Open, W.open({u}), k)','work':f'Ro.Table.get(~Pa.Offer, W.work({u}), k)'}[f]
t=f'''# The talk of a side after each command
# =====================================
#
# Written by mktalks5.py. The command changes the talk, the link changes its side, and both say the same afterwards.

import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
{imp}import ./talk_over.bend as To
import ./talk_says.bend as Sa

def So(b: Bool) -> Data:
  {{b == True{{}} : Bool}}

# The change of one row of the tables
# -----------------------------------

def ended4(q: Ta.Four, g: {IT}, b: Bool) -> Ta.Four:
  match q:
    case Ta.Four{{_, s, o, w}}:
      Ta.Four{{g, s, Tb.pick(Ro.Open, b, None{{}}, o), w}}

def stopped4(q: Ta.Four, +c: U32, b: Bool) -> Ta.Four:
  match q:
    case Ta.Four{{g, s, o, w}}:
      Ta.Four{{g, s, Op.left(o, c), Tb.pick(Pa.Offer, b, None{{}}, w)}}

def begun4(q: Ta.Four, g: {IT}, b: Bool, o: Pa.Offer) -> Ta.Four:
  match q:
    case Ta.Four{{_, s, p, w}}:
      Ta.Four{{g, s, p, Tb.pick(Pa.Offer, b, Some{{o}}, w)}}

def with4(q: Ta.Four, g: {IT}) -> Ta.Four:
  match q:
    case Ta.Four{{_, s, o, w}}:
      Ta.Four{{g, s, o, w}}

def ended.tab(u: Ro.Talk, +j: U32, -g: Ro.Blocks(), +k: U32) -> {{Ta.talk4(Sa.ended(u, j, g), k) == ended4(Ta.talk4(u, k), Ro.Table.get(~Bo.Item, g, k), U32.is_eq(j, k)) : Ta.Four}}:
  match u:
    case {P8()}:
      Equal.cong({OP}, Ta.Four, z => Ta.Four{{Ro.Table.get(~Bo.Item, g, k), Ro.Table.get(~Bo.Item, sent, k), z, Ro.Table.get(~Pa.Offer, work, k)}}, Ro.Table.get(~Ro.Open, Ro.Table.del(~Ro.Open, open, j), k), Tb.pick(Ro.Open, U32.is_eq(j, k), None{{}}, Ro.Table.get(~Ro.Open, open, k)), Tb.table.del(~Ro.Open, open, j, k))

def ended.once(u: Ro.Talk, +j: U32, -g: Ro.Blocks(), hg: Op.Once(~Bo.Item, g), h: W.Once(u)) -> W.Once(Sa.ended(u, j, g)):
  match u h:
    case {P8()} Tuple{{_, Tuple{{b, Tuple{{c, e}}}}}}:
      Tuple{{hg, Tuple{{b, Tuple{{Op.once.del(~Ro.Open, open, j, c), e}}}}}}

def stopped.tab(u: Ro.Talk, +c: U32, +k: U32, h: W.Once(u)) -> {{Ta.talk4(Sa.stopped(u, c), k) == stopped4(Ta.talk4(u, k), c, U32.is_eq(c, k)) : Ta.Four}}:
  match u h:
    case {P8()} Tuple{{_, Tuple{{_, Tuple{{+x, _}}}}}}:
      Ta.four.eq(Ro.Table.get(~Bo.Item, got, k), Ro.Table.get(~Bo.Item, got, k), Ro.Table.get(~Bo.Item, sent, k), Ro.Table.get(~Bo.Item, sent, k), Ro.Table.get(~Ro.Open, Ro.Opens.without(open, c), k), Op.left(Ro.Table.get(~Ro.Open, open, k), c), Ro.Table.get(~Pa.Offer, Ro.Table.del(~Pa.Offer, work, c), k), Tb.pick(Pa.Offer, U32.is_eq(c, k), None{{}}, Ro.Table.get(~Pa.Offer, work, k)),
        {{==}}, {{==}}, Op.without(open, c, k, x), Tb.table.del(~Pa.Offer, work, c, k))

def stopped.once(u: Ro.Talk, +c: U32, h: W.Once(u)) -> W.Once(Sa.stopped(u, c)):
  match u h:
    case {P8()} Tuple{{a, Tuple{{b, Tuple{{x, e}}}}}}:
      Tuple{{a, Tuple{{b, Tuple{{Op.once.without(open, c, x), Op.once.del(~Pa.Offer, work, c, e)}}}}}}

def begun.tab(u: Ro.Talk, +c: U32, -g: Ro.Blocks(), +o: Pa.Offer, +k: U32) -> {{Ta.talk4(Sa.begun(u, c, g, o), k) == begun4(Ta.talk4(u, k), Ro.Table.get(~Bo.Item, g, k), U32.is_eq(c, k), o) : Ta.Four}}:
  match u:
    case {P8()}:
      Equal.cong({OF}, Ta.Four, z => Ta.Four{{Ro.Table.get(~Bo.Item, g, k), Ro.Table.get(~Bo.Item, sent, k), Ro.Table.get(~Ro.Open, open, k), z}}, Ro.Table.get(~Pa.Offer, Ro.Table.put(~Pa.Offer, work, c, o), k), Tb.pick(Pa.Offer, U32.is_eq(c, k), Some{{o}}, Ro.Table.get(~Pa.Offer, work, k)), Tb.table.put(~Pa.Offer, work, c, o, k))

def begun.once(u: Ro.Talk, +c: U32, -g: Ro.Blocks(), -o: Pa.Offer, hg: Op.Once(~Bo.Item, g), h: W.Once(u)) -> W.Once(Sa.begun(u, c, g, o)):
  match u h:
    case {P8()} Tuple{{_, Tuple{{b, Tuple{{x, e}}}}}}:
      Tuple{{hg, Tuple{{b, Tuple{{x, Op.once.put(~Pa.Offer, work, c, o, e)}}}}}}

def with.tab(u: Ro.Talk, -g: Ro.Blocks(), -k: U32) -> {{Ta.talk4(Sa.with(u, g), k) == with4(Ta.talk4(u, k), Ro.Table.get(~Bo.Item, g, k)) : Ta.Four}}:
  match u:
    case {P8()}:
      {{==}}

def with.once(u: Ro.Talk, -g: Ro.Blocks(), hg: Op.Once(~Bo.Item, g), h: W.Once(u)) -> W.Once(Sa.with(u, g)):
  match u h:
    case {P8()} Tuple{{_, b}}:
      Tuple{{hg, b}}

# The link and the talk
# ---------------------

def Same(-u: Ro.Talk, -d: I.Items(), -l: L.Link, -w: L.Who) -> Data:
  Ev.Every(k => {{Ta.talk4(u, k) == Ta.role4(d, l, w, k) : Ta.Four}})

type Row is Data:
  Row{{d: I.Items(), l: L.Link, m: L.Link, w: L.Who, u: Ro.Talk, j: U32, g: Ro.Blocks(), o: Pa.Offer}}
'''
def step(nm,know,use,trans,goal_talk,tab,link,pat):
    global t
    RP='+d, +l, +m, +w, +u, +j, +g, +o'
    t+=f'''
def {nm}.know(q: Row) -> Data:
  match q:
    case Row{{d, l, m, w, u, j, g, o}}:
      {know}

def {nm}.goal(q: Row, +k: U32) -> Data:
  match q:
    case Row{{d, l, m, w, +u, +j, +g, +o}}:
      {{Ta.talk4({goal_talk}, k) == Ta.role4(d, m, w, k) : Ta.Four}}

def {nm}.each(+q: Row, +hs: {nm}.know(q), +k: U32) -> {nm}.goal(q, k):
  match q hs:
    case Row{{{RP}}} {pat}:
      Equal.trans(Ta.Four, Ta.talk4({goal_talk}, k), {trans('Ta.talk4(u, k)')}, Ta.role4(d, m, w, k), {tab},
        Equal.trans(Ta.Four, {trans('Ta.talk4(u, k)')}, {trans('Ta.role4(d, l, w, k)')}, Ta.role4(d, m, w, k), Equal.cong(Ta.Four, Ta.Four, z => {trans('z')}, Ta.talk4(u, k), Ta.role4(d, l, w, k), Ev.out(i => {{Ta.talk4(u, i) == Ta.role4(d, l, w, i) : Ta.Four}}, hu, k)),
          Equal.sym(Ta.Four, Ta.role4(d, m, w, k), {trans('Ta.role4(d, l, w, k)')}, {link})))
'''
GI=lambda g:f'Ro.Table.get(~Bo.Item, {g}, k)'
E4=lambda q:f'ended4({q}, {GI("g")}, U32.is_eq(j, k))'
step('end','K.P2(Same(u, d, l, w), Ev.Every(k => {Ta.role4(d, m, w, k) == ended4(Ta.role4(d, l, w, k), Ro.Table.get(~Bo.Item, g, k), U32.is_eq(j, k)) : Ta.Four}))',None,E4,'Sa.ended(u, j, g)','ended.tab(u, j, g, k)',
 'Ev.out(i => {Ta.role4(d, m, w, i) == ended4(Ta.role4(d, l, w, i), Ro.Table.get(~Bo.Item, g, i), U32.is_eq(j, i)) : Ta.Four}, hm, k)','Tuple{+hu, +hm}')
S4_=lambda q:f'stopped4({q}, j, U32.is_eq(j, k))'
step('stop','K.P2(Same(u, d, l, w), K.P2(W.Once(u), Ev.Every(k => {Ta.role4(d, m, w, k) == stopped4(Ta.role4(d, l, w, k), j, U32.is_eq(j, k)) : Ta.Four})))',None,S4_,'Sa.stopped(u, j)','stopped.tab(u, j, k, ho)',
 'Ev.out(i => {Ta.role4(d, m, w, i) == stopped4(Ta.role4(d, l, w, i), j, U32.is_eq(j, i)) : Ta.Four}, hm, k)','Tuple{+hu, Tuple{+ho, +hm}}')
B4=lambda q:f'begun4({q}, {GI("g")}, U32.is_eq(j, k), o)'
step('begin','K.P2(Same(u, d, l, w), Ev.Every(k => {Ta.role4(d, m, w, k) == begun4(Ta.role4(d, l, w, k), Ro.Table.get(~Bo.Item, g, k), U32.is_eq(j, k), o) : Ta.Four}))',None,B4,'Sa.begun(u, j, g, o)','begun.tab(u, j, g, o, k)',
 'Ev.out(i => {Ta.role4(d, m, w, i) == begun4(Ta.role4(d, l, w, i), Ro.Table.get(~Bo.Item, g, i), U32.is_eq(j, i), o) : Ta.Four}, hm, k)','Tuple{+hu, +hm}')
W4=lambda q:f'with4({q}, {GI("g")})'
step('have','K.P2(Same(u, d, l, w), Ev.Every(k => {Ta.role4(d, m, w, k) == with4(Ta.role4(d, l, w, k), Ro.Table.get(~Bo.Item, g, k)) : Ta.Four}))',None,W4,'Sa.with(u, g)','with.tab(u, g, k)',
 'Ev.out(i => {Ta.role4(d, m, w, i) == with4(Ta.role4(d, l, w, i), Ro.Table.get(~Bo.Item, g, i)) : Ta.Four}, hm, k)','Tuple{+hu, +hm}')
CTX='Row{d, l, m, w, u, j, g, o}'
DO='Pa.Offer{Nt.Fn.rt{0n}, Fl.Val.nil{}, Nil{}}'
t+=f'''
# LAW: after the end of the offer with the ticket j
def ended(+d: I.Items(), +l: L.Link, +m: L.Link, +w: L.Who, +u: Ro.Talk, +j: U32, +g: Ro.Blocks(), hg: Op.Once(~Bo.Item, g), h: Ta.Talks(l, d, w, u), +e: Ev.Every(k => {{Ta.role4(d, m, w, k) == ended4(Ta.role4(d, l, w, k), Ro.Table.get(~Bo.Item, g, k), U32.is_eq(j, k)) : Ta.Four}})) -> Ta.Talks(m, d, w, Sa.ended(u, j, g)):
  match h:
    case Tuple{{+a, b}}:
      Tuple{{Ev.in(~Row, ~end.know, ~end.goal, ~end.each, Row{{d, l, m, w, u, j, g, {DO}}}, Tuple{{a, e}}), ended.once(u, j, g, hg, b)}}

# LAW: after the call j is over
def stopped(+d: I.Items(), +l: L.Link, +m: L.Link, +w: L.Who, +u: Ro.Talk, +j: U32, h: Ta.Talks(l, d, w, u), +e: Ev.Every(k => {{Ta.role4(d, m, w, k) == stopped4(Ta.role4(d, l, w, k), j, U32.is_eq(j, k)) : Ta.Four}})) -> Ta.Talks(m, d, w, Sa.stopped(u, j)):
  match h:
    case Tuple{{+a, +b}}:
      Tuple{{Ev.in(~Row, ~stop.know, ~stop.goal, ~stop.each, Row{{d, l, m, w, u, j, Nil{{}}, {DO}}}, Tuple{{a, Tuple{{b, e}}}}), stopped.once(u, j, b)}}

# LAW: after the new call j
def begun(+d: I.Items(), +l: L.Link, +m: L.Link, +w: L.Who, +u: Ro.Talk, +j: U32, +g: Ro.Blocks(), +o: Pa.Offer, hg: Op.Once(~Bo.Item, g), h: Ta.Talks(l, d, w, u), +e: Ev.Every(k => {{Ta.role4(d, m, w, k) == begun4(Ta.role4(d, l, w, k), Ro.Table.get(~Bo.Item, g, k), U32.is_eq(j, k), o) : Ta.Four}})) -> Ta.Talks(m, d, w, Sa.begun(u, j, g, o)):
  match h:
    case Tuple{{+a, b}}:
      Tuple{{Ev.in(~Row, ~begin.know, ~begin.goal, ~begin.each, Row{{d, l, m, w, u, j, g, o}}, Tuple{{a, e}}), begun.once(u, j, g, o, hg, b)}}

# LAW: after new blocks, or fewer
def having(+d: I.Items(), +l: L.Link, +m: L.Link, +w: L.Who, +u: Ro.Talk, +g: Ro.Blocks(), hg: Op.Once(~Bo.Item, g), h: Ta.Talks(l, d, w, u), +e: Ev.Every(k => {{Ta.role4(d, m, w, k) == with4(Ta.role4(d, l, w, k), Ro.Table.get(~Bo.Item, g, k)) : Ta.Four}})) -> Ta.Talks(m, d, w, Sa.with(u, g)):
  match h:
    case Tuple{{+a, b}}:
      Tuple{{Ev.in(~Row, ~have.know, ~have.goal, ~have.each, Row{{d, l, m, w, u, 0, g, {DO}}}, Tuple{{a, e}}), with.once(u, g, hg, b)}}
'''
open(B0+'talk_rows.bend','w').write(t)
