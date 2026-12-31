# mktalks6.py: writes talk_begin.bend: a role hears of a new call
from talkhead import *
WS=('one','two','out')
h=open(B0+'talk_over.bend').read(); imp=h[h.index('import Base'):h.index('def So(')]
OX="L.Call{node, w1, t0, under, root, is_open, L.Runs.new{w}, ans, parts, away}"
OY=OX.replace('L.Runs.new','L.Runs.at')
RC="+c: U32, +node: U32, +w1: L.Who, +t0: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks()"
RV="c, node, w1, t0, under, root, is_open, ans, parts, away"
HX=f"{{I.call(l, c) == Some{{{OX}}} : Maybe<&2, L.Call>}}"
PT=f"L.Link.put(l, c, {OY})"
NE="{L.Who.is_same(w, L.Who.out{}) == False{} : Bool}"
QW=lambda v:f"(+x) => Bool.pick({OF}, I.is_with(L.Call.runs(x), {v}), I.offer(d, x), None{{}})"
QO=lambda m:f"(+x) => Bool.pick({OP}, I.is_with(L.Call.runs(x), L.Who.out{{}}), I.opened(I.ticket({m}, L.Call.root(x)), I.offer(d, x)), None{{}})"
OFN="Ro.Item.offer(I.item(d, node))"
WK=lambda b,v:f"Bool.pick({OF}, {b}, Tb.pick(Pa.Offer, U32.is_eq(c, k), {OFN}, I.role.work(d, l, {v}, k)), I.role.work(d, l, {v}, k))"
t=f'''# A role hears of a new call
# ==========================
#
# Written by mktalks6.py. The one who gets the call has it from now on. The others see nothing of it.

{imp}import ./talk_rows.bend as Rw

# a question to a call that does not see who runs it
def keep.by(-A: Data, m: Maybe<&2, U32>, +l: L.Link, +w: L.Who, {RC}, -q: L.Call -> Maybe<&2, A>, h: {HX}, e: {{q({OY}) == q({OX}) : Maybe<&2, A>}}) ->
  {{I.by(U32, A, m, k => I.by(L.Call, A, I.call({PT}, k), q)) == I.by(U32, A, m, k => I.by(L.Call, A, I.call(l, k), q)) : Maybe<&2, A>}}:
  match m:
    case Some{{+k}}:
      Tc.ask.keep(A, l, c, {OX}, {OY}, k, q, h, e)
    case None{{}}:
      {{==}}

# b: whether v is the one who gets it
def work(b: Bool, +d: I.Items(), +l: L.Link, +w: L.Who, +v: L.Who, {RC}, +k: U32, +h: {HX}, +e: {{L.Who.is_same(w, v) == b : Bool}}) -> {{I.role.work(d, {PT}, v, k) == {WK('b','v')} : {OF}}}:
  match b:
    case True{{}}:
      %Equal.sym({OF}, I.role.work(d, {PT}, v, k), Tb.pick(Pa.Offer, U32.is_eq(c, k), Bool.pick({OF}, L.Who.is_same(w, v), {OFN}, None{{}}), I.role.work(d, l, v, k)), Tc.ask.put(Pa.Offer, l, c, {OY}, k, {QW('v')})) :
        {{_ == Tb.pick(Pa.Offer, U32.is_eq(c, k), {OFN}, I.role.work(d, l, v, k)) : {OF}}}
      %Equal.sym(Bool, L.Who.is_same(w, v), True{{}}, e) : {{Tb.pick(Pa.Offer, U32.is_eq(c, k), Bool.pick({OF}, _, {OFN}, None{{}}), I.role.work(d, l, v, k)) == Tb.pick(Pa.Offer, U32.is_eq(c, k), {OFN}, I.role.work(d, l, v, k)) : {OF}}}
      {{==}}
    case False{{}}:
      Tc.ask.keep(Pa.Offer, l, c, {OX}, {OY}, k, {QW('v')}, h, (%Equal.sym(Bool, L.Who.is_same(w, v), False{{}}, e) : {{Bool.pick({OF}, _, {OFN}, None{{}}) == None{{}} : {OF}}}; {{==}}))

def role(+d: I.Items(), +l: L.Link, +w: L.Who, +v: L.Who, {RC}, +k: U32, +h: {HX}) ->
  {{Ta.role4(d, {PT}, v, k) == Ta.Four{{I.role.got(d, l, v, k), I.role.sent(d, l, v, k), I.role.open(d, l, v, k), {WK('L.Who.is_same(w, v)','v')}}} : Ta.Four}}:
  +m = {{{PT} : L.Link}}
  +s = {{At.put.side(l, c, {OY}, v) : {{L.Link.side(m, v) == L.Link.side(l, v) : L.Side}}}}
  Ta.four.eq(I.role.got(d, m, v, k), I.role.got(d, l, v, k), I.role.sent(d, m, v, k), I.role.sent(d, l, v, k), I.role.open(d, m, v, k), I.role.open(d, l, v, k), I.role.work(d, m, v, k), {WK('L.Who.is_same(w, v)','v')},
    Equal.cong(L.Side, {IT}, z => I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(L.Side.view(z)), k), n => I.item(d, n)), L.Link.side(m, v), L.Link.side(l, v), s),
    Equal.cong(L.Side, {IT}, z => I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.Side.keys(z), k), n => I.item(d, n)), L.Link.side(m, v), L.Link.side(l, v), s),
    (%Equal.sym(L.Side, L.Link.side(m, v), L.Link.side(l, v), s) : {{I.by(U32, Ro.Open, Tr.Tree.get(~U32, L.Side.open(_), k), i => I.by(L.Call, Ro.Open, I.call(m, i), (+x) => I.opened(L.Call.under(x), I.offer(d, x)))) == I.role.open(d, l, v, k) : {OP}}};
      keep.by(Ro.Open, Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, v)), k), l, w, {RV}, (+x) => I.opened(L.Call.under(x), I.offer(d, x)), h, {{==}})),
    work(L.Who.is_same(w, v), d, l, w, v, {RV}, k, h, {{==}}))

# What the outside runs
# ---------------------

def see(z: Maybe<&2, L.Call>, +d: I.Items(), +l: L.Link, +w: L.Who, {RC}, h: {HX}) -> {{I.by(L.Call, Ro.Open, z, {QO(PT)}) == I.by(L.Call, Ro.Open, z, {QO('l')}) : {OP}}}:
  match z:
    case None{{}}:
      {{==}}
    case Some{{L.Call{{+n, _, _, _, +r, _, +s, _, _, _}}}}:
      Equal.cong(Maybe<&2, U32>, {OP}, y => Bool.pick({OP}, I.is_with(s, L.Who.out{{}}), I.opened(y, Ro.Item.offer(I.item(d, n))), None{{}}), I.ticket({PT}, r), I.ticket(l, r), keep.by(U32, r, l, w, {RV}, x => Some{{L.Call.t(x)}}, h, {{==}}))

def open(+d: I.Items(), +l: L.Link, +w: L.Who, {RC}, +k: U32, +h: {HX}, +e: {NE}) -> {{I.out.open(d, {PT}, k) == I.out.open(d, l, k) : {OP}}}:
  +m = {{{PT} : L.Link}}
  Equal.trans({OP}, I.out.open(d, m, k), I.by(L.Call, Ro.Open, I.call(l, k), {QO('m')}), I.out.open(d, l, k), Tc.ask.keep(Ro.Open, l, c, {OX}, {OY}, k, {QO('m')}, h,
      (%Equal.sym(Bool, L.Who.is_same(w, L.Who.out{{}}), False{{}}, e) : {{Bool.pick({OP}, _, I.opened(I.ticket(m, root), {OFN}), None{{}}) == None{{}} : {OP}}}; {{==}})),
    see(I.call(l, k), d, l, w, {RV}, h))

def out(+d: I.Items(), +l: L.Link, +w: L.Who, {RC}, +k: U32, +h: {HX}, +e: {NE}) -> {{Ta.out4(d, {PT}, k) == Ta.out4(d, l, k) : Ta.Four}}:
  +m = {{{PT} : L.Link}}
  +v = {{L.Who.out{{}} : L.Who}}
  +s = {{At.put.side(l, c, {OY}, v) : {{L.Link.side(m, v) == L.Link.side(l, v) : L.Side}}}}
  Ta.four.eq(I.out.got(d, m, k), I.out.got(d, l, k), I.out.sent(d, m, k), I.out.sent(d, l, k), I.out.open(d, m, k), I.out.open(d, l, k), I.out.work(d, m, k), I.out.work(d, l, k),
    Equal.cong(L.Side, {IT}, z => I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.Side.keys(z), k), n => I.item(d, n)), L.Link.side(m, v), L.Link.side(l, v), s),
    Equal.cong(L.Side, {IT}, z => I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(L.Side.view(z)), k), n => I.item(d, n)), L.Link.side(m, v), L.Link.side(l, v), s),
    open(d, l, w, {RV}, k, h, e),
    (%Equal.sym(L.Side, L.Link.side(m, v), L.Link.side(l, v), s) : {{I.by(U32, Pa.Offer, Tr.Tree.get(~U32, L.Side.open(_), k), i => I.by(L.Call, Pa.Offer, I.call(m, i), x => I.offer(d, x))) == I.out.work(d, l, k) : {OF}}};
      keep.by(Pa.Offer, Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, v)), k), l, w, {RV}, x => I.offer(d, x), h, {{==}})))

# All others
# ----------

type New is Data:
  New{{d: I.Items(), l: L.Link, w: L.Who, {RC.replace('+','')}, v: L.Who}}

def new.know(q: New) -> Data:
  match q:
    case New{{d, l, w, {RV}, v}}:
      K.P2({HX}, K.P2({NE}, {{L.Who.is_same(w, v) == False{{}} : Bool}}))

def new.goal(q: New, +k: U32) -> Data:
  match q:
    case New{{d, l, w, {RV}, v}}:
      Ta.Same.at(d, l, {PT}, v, k)

def new.role(+d: I.Items(), +l: L.Link, +w: L.Who, {RC}, +v: L.Who, +k: U32, +h: {HX}, +e: {{L.Who.is_same(w, v) == False{{}} : Bool}}) -> {{Ta.role4(d, {PT}, v, k) == Ta.role4(d, l, v, k) : Ta.Four}}:
  Equal.trans(Ta.Four, Ta.role4(d, {PT}, v, k), Ta.Four{{I.role.got(d, l, v, k), I.role.sent(d, l, v, k), I.role.open(d, l, v, k), {WK('L.Who.is_same(w, v)','v')}}}, Ta.role4(d, l, v, k), role(d, l, w, v, {RV}, k, h),
    (%Equal.sym(Bool, L.Who.is_same(w, v), False{{}}, e) : {{Ta.Four{{I.role.got(d, l, v, k), I.role.sent(d, l, v, k), I.role.open(d, l, v, k), {WK('_','v')}}} == Ta.role4(d, l, v, k) : Ta.Four}}; {{==}}))

def new.each(+q: New, +hs: new.know(q), +k: U32) -> new.goal(q, k):
  match q hs:
'''
RL=RV.split(', ')
for v in WS:
    f=', '.join('+'+z for z in ['d','l','w']+RL)
    t+=f"    case New{{{f}, L.Who.{v}{{}}}} Tuple{{+h, Tuple{{+e, +n}}}}:\n      "+(f"new.role(d, l, w, {RV}, L.Who.{v}{{}}, k, h, n)" if v!='out' else f"out(d, l, w, {RV}, k, h, e)")+"\n"
t+=f'''
def new.if(b: Bool, +d: I.Items(), +l: L.Link, +w: L.Who, {RC}, +v: L.Who, +h: {HX}, +e: {NE}, +n: {{L.Who.is_same(w, v) == b : Bool}}) -> W.Unless(b, Ev.Every(k => Ta.Same.at(d, l, {PT}, v, k))):
  match b:
    case True{{}}:
      Unit{{}}
    case False{{}}:
      Ev.in(~New, ~new.know, ~new.goal, ~new.each, New{{d, l, w, {RV}, v}}, Tuple{{h, Tuple{{e, n}}}})

# LAW: the others see nothing of it
def others.begin(+d: I.Items(), +l: L.Link, +w: L.Who, {RC}, +h: {HX}, +e: {NE}) -> Ta.Others(d, l, {PT}, w):
  W.Three{{{', '.join(f"new.if(L.Who.is_same(w, L.Who.{v}{{}}), d, l, w, {RV}, L.Who.{v}{{}}, h, e, {{==}})" for v in WS)}}}

def who.refl(w: L.Who) -> {{L.Who.is_same(w, w) == True{{}} : Bool}}:
  match w:
    case L.Who.one{{}}:
      {{==}}
    case L.Who.two{{}}:
      {{==}}
    case L.Who.out{{}}:
      {{==}}

# LAW: what the role w sees. o: the offer of the call
def own.begin(+d: I.Items(), +l: L.Link, +w: L.Who, {RC}, +o: Pa.Offer, +k: U32, +h: {HX}, +e: {{{OFN} == Some{{o}} : {OF}}}) -> {{Ta.role4(d, {PT}, w, k) == Rw.begun4(Ta.role4(d, l, w, k), I.role.got(d, l, w, k), U32.is_eq(c, k), o) : Ta.Four}}:
  Equal.trans(Ta.Four, Ta.role4(d, {PT}, w, k), Ta.Four{{I.role.got(d, l, w, k), I.role.sent(d, l, w, k), I.role.open(d, l, w, k), {WK('L.Who.is_same(w, w)','w')}}}, Rw.begun4(Ta.role4(d, l, w, k), I.role.got(d, l, w, k), U32.is_eq(c, k), o), role(d, l, w, w, {RV}, k, h),
    (%Equal.sym(Bool, L.Who.is_same(w, w), True{{}}, who.refl(w)) : {{Ta.Four{{I.role.got(d, l, w, k), I.role.sent(d, l, w, k), I.role.open(d, l, w, k), {WK('_','w')}}} == Rw.begun4(Ta.role4(d, l, w, k), I.role.got(d, l, w, k), U32.is_eq(c, k), o) : Ta.Four}};
      %Equal.sym({OF}, {OFN}, Some{{o}}, e) : {{Ta.Four{{I.role.got(d, l, w, k), I.role.sent(d, l, w, k), I.role.open(d, l, w, k), Tb.pick(Pa.Offer, U32.is_eq(c, k), _, I.role.work(d, l, w, k))}} == Rw.begun4(Ta.role4(d, l, w, k), I.role.got(d, l, w, k), U32.is_eq(c, k), o) : Ta.Four}}; {{==}}))
'''
open(B0+'talk_begin.bend','w').write(t)
