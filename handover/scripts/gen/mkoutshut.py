# mkoutshut.py: writes out_shut.bend: a call of the outside ends
from talkhead import *
exec(open('mkshut.py').read().split("t=f'''")[0])
OUT='L.Who.out{}'
MH='Maybe<&2, Tc.Has>'; MO='Maybe<&2, Tc.Opn>'
XO='L.Call{node, L.Who.out{}, j, under, root, True{}, runs, ans, parts, away}'
HX=f'{{I.call(l, c) == Some{{{XO}}} : {MC}}}'
DN='Fr.undone(Tr.Tree.keys(~Unit, away))'
AR="+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +y: I.X"
AV='l, m, d, g, x, y'
BR=RC.replace('+c: U32, ','')
BV=RV.replace('c, ','',1)
FF="+hl: Se.Fine(l, d, g, x), +hm: Se.Fine(m, d, g, y)"
TT=f"+t: Se.Turns(l, m, [c], {DN})"
HC=f"+hc: {{Se.tick(l, {OUT}, j) == Some{{c}} : {MU}}}"
t=f'''# A call of the outside ends
# ==========================
#
# Written by mkoutshut.py. With it ends all that the outside has of it: the offers whose parent has its ticket. The roles see nothing of that.

{imp}import ../../../../Shared/proofs/numop.bend as Q
import ./keys.bend as Ks
import ./tables.bend as Tb
import ./over.bend as Ov
import ./sees.bend as Se
import ./talk_rows.bend as Rt

def So(b: Bool) -> Data:
  {{b == True{{}} : Bool}}

# What the outside had of the call c
# ----------------------------------

def same.is(a: Bool, b: Bool, h: So(Tt.same(a, b))) -> {{a == b : Bool}}:
  match a b:
    case True{{}} True{{}}:
      {{==}}
    case False{{}} False{{}}:
      {{==}}
    case True{{}} False{{}}:
      K.ff({{True{{}} == False{{}} : Bool}}, h)
    case False{{}} True{{}}:
      K.ff({{False{{}} == True{{}} : Bool}}, h)

def done.is(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +c: U32, {BR}, +k: U32, +hx: {HX}, +hf: Ks.Fit(Unit, away), +hl: Se.Fine(l, d, g, x)) -> {{I.has({DN}, k) == Se.is_out(Tc.has(l, k), c) : Bool}}:
  Equal.trans(Bool, I.has({DN}, k), I.has(Tr.Tree.keys(~Unit, away), k), Se.is_out(Tc.has(l, k), c), Fr.undone.has(Tr.Tree.keys(~Unit, away), k),
    Equal.trans(Bool, I.has(Tr.Tree.keys(~Unit, away), k), L.Dict.has(~Unit, away, k), Se.is_out(Tc.has(l, k), c), Ks.keys(~Unit, away, k, hf),
      Equal.trans(Bool, L.Dict.has(~Unit, away, k), I.c.away(l, c, k), Se.is_out(Tc.has(l, k), c), Equal.sym(Bool, I.c.away(l, c, k), L.Dict.has(~Unit, away, k), At.of.at(l, c, {XO}, z => L.Dict.has(~Unit, L.Call.away(z), k), hx)),
        Equal.trans(Bool, I.c.away(l, c, k), I.c.root(l, k, c) && (I.c.at(l, k, {OUT}) || I.c.stop(l, k, {OUT})), Se.is_out(Tc.has(l, k), c),
          same.is(I.c.away(l, c, k), I.c.root(l, k, c) && (I.c.at(l, k, {OUT}) || I.c.stop(l, k, {OUT})), Tt.so.get(I.c.has(l, c), Tt.same(I.c.away(l, c, k), I.c.root(l, k, c) && (I.c.at(l, k, {OUT}) || I.c.stop(l, k, {OUT}))),
            (%Equal.sym({MC}, I.call(l, c), Some{{{XO}}}, hx) : So(Maybe.is_some(&2, L.Call, _)); {{==}}), Ge.away(l, d, g, x, hl, L.Who.one{{}}, c, k, 0))),
          Se.out.has(I.call(l, k), c)))))

# The roles
# ---------

def work.case(h: {MH}, b: Bool, +c: U32, -d: I.Items(), v: L.Who, eb: {{b == Se.is_out(h, c) : Bool}}, e: {{L.Who.is_same({OUT}, v) == False{{}} : Bool}}) -> {{Tb.pick(Pa.Offer, b, None{{}}, I.by(Tc.Has, Pa.Offer, h, z => Se.see.work(d, v, z))) == I.by(Tc.Has, Pa.Offer, h, z => Se.see.work(d, v, z)) : {OF}}}:
  match h b v:
    case None{{}} True{{}} _:
      {{==}}
    case None{{}} False{{}} _:
      {{==}}
    case Some{{_}} False{{}} _:
      {{==}}
    case Some{{Tc.Has{{+n, L.Who.out{{}}, +r}}}} True{{}} L.Who.one{{}}:
      {{==}}
    case Some{{Tc.Has{{+n, L.Who.out{{}}, +r}}}} True{{}} L.Who.two{{}}:
      {{==}}
    case Some{{Tc.Has{{+n, L.Who.out{{}}, +r}}}} True{{}} L.Who.out{{}}:
      K.ft({{None{{}} == I.by(Tc.Has, Pa.Offer, Some{{Tc.Has{{n, L.Who.out{{}}, r}}}}, z => Se.see.work(d, L.Who.out{{}}, z)) : {OF}}}, e)
''' + ''.join(f'''    case Some{{Tc.Has{{+n, L.Who.{w}{{}}, +r}}}} True{{}} +v1:
      K.ft({{None{{}} == I.by(Tc.Has, Pa.Offer, Some{{Tc.Has{{n, L.Who.{w}{{}}, r}}}}, z => Se.see.work(d, v1, z)) : {OF}}}, no.out(I.is_at(r, c), eb))
''' for w in ('one','two')) + f'''
def role({AR}, +c: U32, {BR}, +v: L.Who, +k: U32, +e: {{L.Who.is_same({OUT}, v) == False{{}} : Bool}}, +hx: {HX}, +hf: Ks.Fit(Unit, away), {FF}, {HC}, +tt: Tc.Turn(l, m, [c], {DN})) -> {{Ta.role4(d, m, v, k) == Ta.role4(d, l, v, k) : Ta.Four}}:
  +t = {{Ov.turn.every(l, m, [c], {DN}, tt) : Se.Turns(l, m, [c], {DN})}}
  +es = {{En.side.turn(l, m, [c], {DN}, v, tt) : {{Tc.calm.side(L.Link.side(m, v)) == Tc.calm.side(L.Link.side(l, v)) : Tc.CalmSide}}}}
  Ta.four.eq(I.role.got(d, m, v, k), I.role.got(d, l, v, k), I.role.sent(d, m, v, k), I.role.sent(d, l, v, k), I.role.open(d, m, v, k), I.role.open(d, l, v, k), I.role.work(d, m, v, k), I.role.work(d, l, v, k),
    Ta.got.calm(d, l, m, v, k, es), Ta.sent.calm(d, l, m, v, k, es),
    Equal.trans({OP}, I.role.open(d, m, v, k), Tb.pick(Ro.Open, L.Who.is_same({OUT}, v) && U32.is_eq(j, k), None{{}}, I.role.open(d, l, v, k)), I.role.open(d, l, v, k), Se.role.open.one(l, m, d, g, x, y, hl, hm, {OUT}, j, c, hc, {DN}, t, v, k),
      (%Equal.sym(Bool, L.Who.is_same({OUT}, v), False{{}}, e) : {{Tb.pick(Ro.Open, _ && U32.is_eq(j, k), None{{}}, I.role.open(d, l, v, k)) == I.role.open(d, l, v, k) : {OP}}}; {{==}})),
    Equal.trans({OF}, I.role.work(d, m, v, k), Tb.pick(Pa.Offer, I.has({DN}, k), None{{}}, I.role.work(d, l, v, k)), I.role.work(d, l, v, k), Se.role.work.turn(l, m, d, [c], {DN}, t, v, k),
      (%Equal.sym({OF}, I.role.work(d, l, v, k), I.by(Tc.Has, Pa.Offer, Tc.has(l, k), z => Se.see.work(d, v, z)), Se.role.work(d, l, v, k)) : {{Tb.pick(Pa.Offer, I.has({DN}, k), None{{}}, _) == _ : {OF}}};
        work.case(Tc.has(l, k), I.has({DN}, k), c, d, v, done.is(l, d, g, x, c, {BV}, k, hx, hf, hl), e))))

# What the outside sees
# ---------------------

# o: the root of an offer that the outside has. p: its ticket
def under.is(o: {MO}, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +r: U32, +c: U32, +j: U32, +hl: Se.Fine(l, d, g, x), +ho: {{Tc.opn(l, r) == o : {MO}}}, hr: So(Se.is_of(o, {OUT}, TICK)), {HC}, +hj: {{I.by(Tc.Opn, U32, Tc.opn(l, c), Se.Opn.t) == Some{{j}} : {MU}}}) -> Unit:
  Unit{{}}

# r is open and from the outside
def from.out(m: {MC}, h: So(I.there(L.Call, m, x => L.Call.is_open(x)) && I.there(L.Call, m, x => L.Who.is_same(L.Call.from(x), {OUT})))) -> Sigma.No:
  h

def tick.r(+l: L.Link, +r: U32) -> U32:
  Maybe.default(&2, U32, I.by(Tc.Opn, U32, Tc.opn(l, r), Se.Opn.t), 0)

def from.of(m: {MC}, h: So(I.there(L.Call, m, x => L.Call.is_open(x)) && I.there(L.Call, m, x => L.Who.is_same(L.Call.from(x), {OUT})))) ->
  K.P2({{I.by(Tc.Opn, U32, I.by(L.Call, Tc.Opn, m, Tc.Call.opn), Se.Opn.t) == Some{{Maybe.default(&2, U32, I.by(Tc.Opn, U32, I.by(L.Call, Tc.Opn, m, Tc.Call.opn), Se.Opn.t), 0)}} : {MU}}}, So(Se.is_of(I.by(L.Call, Tc.Opn, m, Tc.Call.opn), {OUT}, Maybe.default(&2, U32, I.by(Tc.Opn, U32, I.by(L.Call, Tc.Opn, m, Tc.Call.opn), Se.Opn.t), 0)))):
  match m:
    case None{{}}:
      K.ff(K.P2({{None{{}} == Some{{0}} : {MU}}}, So(False{{}})), h)
    case Some{{L.Call{{+n, +v, +t, +u, +r, True{{}}, _, _, _, _}}}}:
      Tuple{{{{==}}, Wt.and.in(L.Who.is_same(v, {OUT}), U32.is_eq(t, t), h, At.eq.refl(t))}}
    case Some{{L.Call{{+n, +v, +t, +u, +r, False{{}}, _, _, _, _}}}}:
      K.ff(K.P2({{None{{}} == Some{{0}} : {MU}}}, So(False{{}})), h)

def some.eq(a: U32, b: U32, e: {{Some{{a}} == Some{{b}} : {MU}}}) -> {{a == b : U32}}:
  Equal.cong({MU}, U32, z => Maybe.default(&2, U32, z, 0), Some{{a}}, Some{{b}}, e)

def eq.of(a: U32, b: U32, e: {{a == b : U32}}) -> So(U32.is_eq(a, b)):
  %e : So(U32.is_eq(a, _))
  At.eq.refl(a)

def both(a: Bool, b: Bool, h: So(a) -> So(b), g: So(b) -> So(a)) -> {{a == b : Bool}}:
  match a b:
    case True{{}} True{{}}:
      {{==}}
    case False{{}} False{{}}:
      {{==}}
    case True{{}} False{{}}:
      K.ff({{True{{}} == False{{}} : Bool}}, h({{==}}))
    case False{{}} True{{}}:
      K.ff({{False{{}} == True{{}} : Bool}}, g({{==}}))

# the root r is c just when its ticket is j
def root.is(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +r: U32, +c: U32, +j: U32, +hl: Se.Fine(l, d, g, x), +ho: So(I.c.open(l, r) && I.c.from(l, r, {OUT})), {HC}, +hj: {{I.by(Tc.Opn, U32, Tc.opn(l, c), Se.Opn.t) == Some{{j}} : {MU}}}) -> {{U32.is_eq(r, c) == U32.is_eq(tick.r(l, r), j) : Bool}}:
  both(U32.is_eq(r, c), U32.is_eq(tick.r(l, r), j), e => (%Equal.sym(U32, r, c, Q.eq.of(r, c, e)) : So(U32.is_eq(tick.r(l, _), j)); %Equal.sym({MU}, I.by(Tc.Opn, U32, Tc.opn(l, c), Se.Opn.t), Some{{j}}, hj) : So(U32.is_eq(Maybe.default(&2, U32, _, 0), j)); At.eq.refl(j)),
    e => root.back(l, d, g, x, r, c, j, hl, hc, e, from.of(I.call(l, r), ho)))

def root.case(root: {MU}, b: Bool, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +c: U32, +j: U32, +k: U32, +o: Pa.Offer, +hl: Se.Fine(l, d, g, x), eb: {{b == I.is_at(root, c) && True{{}} : Bool}}, +hr: Roots(root, l), {HC}, +hj: {{I.by(Tc.Opn, U32, Tc.opn(l, c), Se.Opn.t) == Some{{j}} : {MU}}}) -> {{Tb.pick(Ro.Open, b, None{{}}, Some{{Ro.Open{{Se.see.ticket(l, root), o}}}}) == Op.left(Some{{Ro.Open{{Se.see.ticket(l, root), o}}}}, j) : {OP}}}:
  match root b hr:
    case None{{}} True{{}} _:
      K.ft({{None{{}} == Some{{Ro.Open{{None{{}}, o}}}} : {OP}}}, eb)
    case None{{}} False{{}} _:
      {{==}}
    case Some{{+r}} +b1 +h1:
      +e = {{Equal.trans(Bool, b1, U32.is_eq(r, c) && True{{}}, U32.is_eq(tick.r(l, r), j), eb, Equal.trans(Bool, U32.is_eq(r, c) && True{{}}, U32.is_eq(r, c), U32.is_eq(tick.r(l, r), j), and.true(U32.is_eq(r, c)), root.is(l, d, g, x, r, c, j, hl, h1, hc, hj))) : {{b1 == U32.is_eq(tick.r(l, r), j) : Bool}}}}
      %Equal.sym(Bool, b1, U32.is_eq(tick.r(l, r), j), e) : {{Tb.pick(Ro.Open, _, None{{}}, Some{{Ro.Open{{I.by(Tc.Opn, U32, Tc.opn(l, r), Se.Opn.t), o}}}}) == Op.left(Some{{Ro.Open{{I.by(Tc.Opn, U32, Tc.opn(l, r), Se.Opn.t), o}}}}, j) : {OP}}}
      ticket.case(l, r, j, o, from.of(I.call(l, r), h1))

# m: what the outside has under the number k
def open.case(h: {MH}, b: Bool, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +c: U32, +j: U32, +k: U32, +hl: Se.Fine(l, d, g, x), +hk: {{Tc.has(l, k) == h : {MH}}}, eb: {{b == Se.is_out(h, c) : Bool}}, {HC}, +hj: {{I.by(Tc.Opn, U32, Tc.opn(l, c), Se.Opn.t) == Some{{j}} : {MU}}}) ->
  {{Tb.pick(Ro.Open, b, None{{}}, I.by(Tc.Has, Ro.Open, h, z => Se.see.out(d, l, z))) == Op.left(I.by(Tc.Has, Ro.Open, h, z => Se.see.out(d, l, z)), j) : {OP}}}:
  match h b:
    case None{{}} True{{}}:
      {{==}}
    case None{{}} False{{}}:
      {{==}}
''' + ''.join(f'''    case Some{{Tc.Has{{_, L.Who.{w}{{}}, _}}}} {b}:
      {{==}}
''' for w in ('one','two') for b in ('True{}','False{}')) + f'''    case Some{{Tc.Has{{+n, L.Who.out{{}}, +root}}}} +b1:
      offer.case(Ro.Item.offer(I.item(d, n)), root, b1, l, d, g, x, c, j, k, hl, eb, roots(root, l, d, g, x, k, n, hl, hk), hc, hj)

# LAW: what the outside sees of it
def out({AR}, +c: U32, {BR}, +k: U32, +hx: {HX}, +hf: Ks.Fit(Unit, away), {FF}, {HC}, +tt: Tc.Turn(l, m, [c], {DN})) -> {{Ta.out4(d, m, k) == Rt.stopped4(Ta.out4(d, l, k), j, U32.is_eq(j, k)) : Ta.Four}}:
  +t = {{Ov.turn.every(l, m, [c], {DN}, tt) : Se.Turns(l, m, [c], {DN})}}
  +es = {{En.side.turn(l, m, [c], {DN}, {OUT}, tt) : {{Tc.calm.side(L.Link.side(m, {OUT})) == Tc.calm.side(L.Link.side(l, {OUT})) : Tc.CalmSide}}}}
  +hj = {{(%Equal.sym({MO}, Tc.opn(l, c), Some{{Tc.Opn{{node, {OUT}, j, under, root}}}}, Tc.ask.at(Tc.Opn, l, c, {XO}, Tc.Call.opn, hx)) : {{I.by(Tc.Opn, U32, _, Se.Opn.t) == Some{{j}} : {MU}}}; {{==}}) : {{I.by(Tc.Opn, U32, Tc.opn(l, c), Se.Opn.t) == Some{{j}} : {MU}}}}}
  Ta.four.eq(I.out.got(d, m, k), I.out.got(d, l, k), I.out.sent(d, m, k), I.out.sent(d, l, k), I.out.open(d, m, k), Op.left(I.out.open(d, l, k), j), I.out.work(d, m, k), Tb.pick(Pa.Offer, U32.is_eq(j, k), None{{}}, I.out.work(d, l, k)),
    Ta.sent.calm(d, l, m, {OUT}, k, es), Ta.got.calm(d, l, m, {OUT}, k, es),
    Equal.trans({OP}, I.out.open(d, m, k), Tb.pick(Ro.Open, I.has({DN}, k), None{{}}, I.out.open(d, l, k)), Op.left(I.out.open(d, l, k), j), Se.out.open.turn(l, m, d, g, x, y, hl, hm, [c], {DN}, t, k),
      (%Equal.sym({OP}, I.out.open(d, l, k), I.by(Tc.Has, Ro.Open, Tc.has(l, k), z => Se.see.out(d, l, z)), Se.out.open(l, d, g, x, hl, k)) : {{Tb.pick(Ro.Open, I.has({DN}, k), None{{}}, _) == Op.left(_, j) : {OP}}};
        open.case(Tc.has(l, k), I.has({DN}, k), l, d, g, x, c, j, k, hl, {{==}}, done.is(l, d, g, x, c, {BV}, k, hx, hf, hl), hc, hj))),
    Se.out.work.one(l, m, d, g, x, y, hl, hm, {OUT}, j, c, hc, {DN}, t, k))
'''
import re
def cutdef(n):
    global t
    i=t.index('def '+n+'('); j=t.index('\n\n',i)+2; b=t[i:j]; t=t[:i]+t[j:]; return b
i=t.index('# o: the root of an offer'); j=t.index('def tick.r('); t=t[:i]+t[j:]
small=f'''# the ticket of an open call of the outside
def root.back(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +r: U32, +c: U32, +j: U32, +hl: Se.Fine(l, d, g, x), hc: {{Se.tick(l, {OUT}, j) == Some{{c}} : {MU}}}, e: So(U32.is_eq(tick.r(l, r), j)), h: K.P2({{I.by(Tc.Opn, U32, Tc.opn(l, r), Se.Opn.t) == Some{{tick.r(l, r)}} : {MU}}}, So(Se.is_of(Tc.opn(l, r), {OUT}, tick.r(l, r))))) -> So(U32.is_eq(r, c)):
  match h:
    case Tuple{{_, o}}:
      eq.of(r, c, some.eq(r, c, Equal.trans({MU}, Some{{r}}, Se.tick(l, {OUT}, j), Some{{c}}, Equal.sym({MU}, Se.tick(l, {OUT}, j), Some{{r}}, (%Q.eq.of(tick.r(l, r), j, e) : {{Se.tick(l, {OUT}, _) == Some{{r}} : {MU}}}; Se.ticket(l, d, g, x, hl, {OUT}, tick.r(l, r), r, o))), hc)))

'''
i=t.index('# the root r is c just when'); t=t[:i]+small+t[i:]
mid=f'''def and.true(b: Bool) -> {{b && True{{}} == b : Bool}}:
  match b:
    case True{{}}:
      {{==}}
    case False{{}}:
      {{==}}

# the root is open, and from the outside
def Roots(root: {MU}, -l: L.Link) -> Data:
  match root:
    case Some{{r}}:
      {{I.c.open(l, r) && I.c.from(l, r, {OUT}) == True{{}} : Bool}}
    case None{{}}:
      Unit

def ticket.case(+l: L.Link, +r: U32, +j: U32, +o: Pa.Offer, h: K.P2({{I.by(Tc.Opn, U32, Tc.opn(l, r), Se.Opn.t) == Some{{tick.r(l, r)}} : {MU}}}, So(Se.is_of(Tc.opn(l, r), {OUT}, tick.r(l, r))))) -> {{Tb.pick(Ro.Open, U32.is_eq(tick.r(l, r), j), None{{}}, Some{{Ro.Open{{I.by(Tc.Opn, U32, Tc.opn(l, r), Se.Opn.t), o}}}}) == Op.left(Some{{Ro.Open{{I.by(Tc.Opn, U32, Tc.opn(l, r), Se.Opn.t), o}}}}, j) : {OP}}}:
  match h:
    case Tuple{{e, _}}:
      %Equal.sym({MU}, I.by(Tc.Opn, U32, Tc.opn(l, r), Se.Opn.t), Some{{tick.r(l, r)}}, e) : {{Tb.pick(Ro.Open, U32.is_eq(tick.r(l, r), j), None{{}}, Some{{Ro.Open{{_, o}}}}) == Op.left(Some{{Ro.Open{{_, o}}}}, j) : {OP}}}
      {{==}}

'''
i=t.index('def root.case('); t=t[:i]+mid+t[i:]
mid2=f'''def offer.case(o: {OF}, root: {MU}, b: Bool, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +c: U32, +j: U32, +k: U32, +hl: Se.Fine(l, d, g, x), eb: {{b == I.is_at(root, c) && True{{}} : Bool}}, +hr: Roots(root, l), {HC}, +hj: {{I.by(Tc.Opn, U32, Tc.opn(l, c), Se.Opn.t) == Some{{j}} : {MU}}}) -> {{Tb.pick(Ro.Open, b, None{{}}, I.opened(Se.see.ticket(l, root), o)) == Op.left(I.opened(Se.see.ticket(l, root), o), j) : {OP}}}:
  match o:
    case Some{{+o1}}:
      root.case(root, b, l, d, g, x, c, j, k, o1, hl, eb, hr, hc, hj)
    case None{{}}:
      pick.none(b)

def pick.none(b: Bool) -> {{Tb.pick(Ro.Open, b, None{{}}, None{{}}) == None{{}} : {OP}}}:
  match b:
    case True{{}}:
      {{==}}
    case False{{}}:
      {{==}}

def roots(root: {MU}, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +k: U32, +n: U32, +hl: Se.Fine(l, d, g, x), +hk: {{Tc.has(l, k) == Some{{Tc.Has{{n, {OUT}, root}}}} : {MH}}}) -> Roots(root, l):
  match root:
    case None{{}}:
      Unit{{}}
    case Some{{+r}}:
      Tt.so.get(I.c.root(l, k, r) && (I.c.at(l, k, {OUT}) || I.c.stop(l, k, {OUT})), I.c.open(l, r) && I.c.from(l, r, {OUT}),
        (%Equal.sym(Bool, I.c.root(l, k, r) && (I.c.at(l, k, {OUT}) || I.c.stop(l, k, {OUT})), Se.is_out(Tc.has(l, k), r), Se.out.has(I.call(l, k), r)) : So(_); %Equal.sym({MH}, Tc.has(l, k), Some{{Tc.Has{{n, {OUT}, Some{{r}}}}}}, hk) : So(Se.is_out(_, r)); %Equal.sym(Bool, U32.is_eq(r, r), True{{}}, At.eq.refl(r)) : So(_ && True{{}}); {{==}}),
        Ge.root(l, d, g, x, hl, L.Who.one{{}}, k, r, 0))

'''
i=t.index('# m: what the outside has under'); t=t[:i]+mid2+t[i:]
b=cutdef('pick.none'); i=t.index('def offer.case('); t=t[:i]+b+t[i:]
t=t.replace('# The roles\n# ---------\n',f'''# The roles
# ---------

def no.out(b: Bool, e: {{True{{}} == b && False{{}} : Bool}}) -> {{True{{}} == False{{}} : Bool}}:
  match b:
    case True{{}}:
      e
    case False{{}}:
      e
''',1)
t=t.replace('import ./rows.bend as R\n','import ./ends.bend as En\n')
# all k
t+=f'''
type Sh is Data:
  Sh{{l: L.Link, m: L.Link, d: I.Items(), g: I.Ranks(), x: I.X, y: I.X, v: L.Who, c: U32, {BR.replace('+','')}}}

def know(q: Sh) -> Data:
  match q:
    case Sh{{+l, +m, +d, +g, +x, +y, +v, +c, {', '.join('+'+z for z in BV.split(', '))}}}:
      K.P2({HX}, K.P2(Ks.Fit(Unit, away), K.P2(Se.Fine(l, d, g, x), K.P2(Se.Fine(m, d, g, y), K.P2({{Se.tick(l, {OUT}, j) == Some{{c}} : {MU}}}, K.P2(Tc.Turn(l, m, [c], {DN}), Unit))))))

def role.goal(q: Sh, +k: U32) -> Data:
  match q:
    case Sh{{l, m, d, _, _, _, v, {', '.join('_' for _ in RV.split(', '))}}}:
      Ta.Same.at(d, l, m, v, k)

def role.at(v: L.Who, {AR}, +c: U32, {BR}, +k: U32, +hx: {HX}, +hf: Ks.Fit(Unit, away), {FF}, {HC}, +tt: Tc.Turn(l, m, [c], {DN})) -> W.Unless(L.Who.is_same({OUT}, v), Ta.Same.at(d, l, m, v, k)):
  match v:
    case L.Who.one{{}}:
      role({AV}, c, {BV}, L.Who.one{{}}, k, {{==}}, hx, hf, hl, hm, hc, tt)
    case L.Who.two{{}}:
      role({AV}, c, {BV}, L.Who.two{{}}, k, {{==}}, hx, hf, hl, hm, hc, tt)
    case L.Who.out{{}}:
      Unit{{}}

def unless(b: Bool, -G: Data, e: {{b == False{{}} : Bool}}, h: W.Unless(b, G)) -> G:
  match b:
    case True{{}}:
      K.ft(G, e)
    case False{{}}:
      h

def one.know(q: Sh) -> Data:
  match q:
    case Sh{{+l, +m, +d, +g, +x, +y, +v, +c, {', '.join('+'+z for z in BV.split(', '))}}}:
      K.P2(know(Sh{{{AV}, v, c, {BV}}}), {{L.Who.is_same({OUT}, v) == False{{}} : Bool}})

def one.each(+q: Sh, +h: one.know(q), +k: U32) -> role.goal(q, k):
  match q h:
    case Sh{{+l, +m, +d, +g, +x, +y, +v, +c, {', '.join('+'+z for z in BV.split(', '))}}} Tuple{{Tuple{{+hx, Tuple{{+hf, Tuple{{+hl, Tuple{{+hm, Tuple{{+hc, Tuple{{+tt, _}}}}}}}}}}}}, +e}}:
      unless(L.Who.is_same({OUT}, v), Ta.Same.at(d, l, m, v, k), e, role.at(v, {AV}, c, {BV}, k, hx, hf, hl, hm, hc, tt))

# LAW: the others see nothing of it
def others({AR}, +c: U32, {BR}, +h: know(Sh{{{AV}, {OUT}, c, {BV}}})) -> Ta.Others(d, l, m, {OUT}):
  W.Three{{Ev.in(~Sh, ~one.know, ~role.goal, ~one.each, Sh{{{AV}, L.Who.one{{}}, c, {BV}}}, Tuple{{h, {{==}}}}), Ev.in(~Sh, ~one.know, ~role.goal, ~one.each, Sh{{{AV}, L.Who.two{{}}, c, {BV}}}, Tuple{{h, {{==}}}}), Unit{{}}}}

def out.goal(q: Sh, +k: U32) -> Data:
  match q:
    case Sh{{+l, +m, +d, _, _, _, _, _, _, +j, {', '.join('_' for _ in RV.split(', ')[3:])}}}:
      {{Ta.out4(d, m, k) == Rt.stopped4(Ta.out4(d, l, k), j, U32.is_eq(j, k)) : Ta.Four}}

def out.each(+q: Sh, +h: know(q), +k: U32) -> out.goal(q, k):
  match q h:
    case Sh{{+l, +m, +d, +g, +x, +y, _, +c, {', '.join('+'+z for z in BV.split(', '))}}} Tuple{{+hx, Tuple{{+hf, Tuple{{+hl, Tuple{{+hm, Tuple{{+hc, Tuple{{+tt, _}}}}}}}}}}}}:
      out({AV}, c, {BV}, k, hx, hf, hl, hm, hc, tt)

# LAW: and for all numbers what the outside sees
def outside({AR}, +c: U32, {BR}, +h: know(Sh{{{AV}, {OUT}, c, {BV}}})) -> Ev.Every(k => {{Ta.out4(d, m, k) == Rt.stopped4(Ta.out4(d, l, k), j, U32.is_eq(j, k)) : Ta.Four}}):
  Ev.in(~Sh, ~know, ~out.goal, ~out.each, Sh{{{AV}, {OUT}, c, {BV}}}, h)
'''
open(B0+'out_shut.bend','w').write(t)
