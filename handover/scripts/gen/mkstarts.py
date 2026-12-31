# mkstarts.py: writes starts.bend: the outside hears of a new call
from talkhead import *
exec(open('mkshut.py').read().split("t=f'''")[0])
OUT='L.Who.out{}'
WS=('one','two','out')
RS="+c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks()"
RSV='c, node, w1, j, under, root, is_open, ans, parts, away'
XN=lambda r:'L.Call{node, w1, j, under, root, is_open, L.Runs.'+r+', ans, parts, away}'
XS=XN('new{'+OUT+'}'); YS=XN('at{'+OUT+'}')
HX=f'{{I.call(l, c) == Some{{{XS}}} : {MC}}}'
PT=f'L.Link.put(l, c, {YS})'
SM=f'started(l, {RSV})'
MB='Maybe<&2, B>'
t=f'''# The outside hears of a new call
# ===============================
#
# Written by mkstarts.py. The outside has the call from now on, and the call of the outside that it is a part of knows that. The roles see nothing of it.

{imp}import ./tables.bend as Tb
import ./edits.bend as Ed
import ./sees.bend as Se

def started(+l: L.Link, {RS}) -> L.Link:
  L.Link.away({PT}, {OUT}, root, c)

# a question that does not see the calls outside
def Blind(-B: Data, -q: L.Call -> {MB}) -> Type:
  @+x: L.Call -> @+a: L.Marks() -> {{q(L.Call.with_away(x, a)) == q(x) : {MB}}}

def ask.sent(-B: Data, +l: L.Link, root: {MU}, +c: U32, +k: U32, -q: L.Call -> {MB}, b: Blind(B, q)) -> {{Tc.ask(B, L.Link.away(l, {OUT}, root, c), k, q) == Tc.ask(B, l, k, q) : {MB}}}:
  match root:
    case Some{{+r}}:
      Tc.ask.edit.at(B, I.call(l, r), l, r, z => Ed.sent.f(c, z), k, q, {{==}}, +x => b(x)(L.Marks.add(L.Call.away(x), c)))
    case None{{}}:
      {{==}}

# what is not seen of the start
def ask.stay(-B: Data, +l: L.Link, {RS}, +k: U32, -q: L.Call -> {MB}, +hx: {HX}, b: Blind(B, q), e: {{q({YS}) == q({XS}) : {MB}}}) -> {{Tc.ask(B, {SM}, k, q) == Tc.ask(B, l, k, q) : {MB}}}:
  Equal.trans({MB}, Tc.ask(B, {SM}, k, q), Tc.ask(B, {PT}, k, q), Tc.ask(B, l, k, q), ask.sent(B, {PT}, root, c, k, q, b), Tc.ask.keep(B, l, c, {XS}, {YS}, k, q, hx, e))

def side(+l: L.Link, {RS}, +v: L.Who) -> {{L.Link.side({SM}, v) == L.Link.side(l, v) : L.Side}}:
  Equal.trans(L.Side, L.Link.side({SM}, v), L.Link.side({PT}, v), L.Link.side(l, v), Ed.sent.side({PT}, {OUT}, root, c, v), At.put.side(l, c, {YS}, v))

# a question behind a ticket
def by.stay(-A: Data, m: {MU}, +l: L.Link, {RS}, -q: L.Call -> Maybe<&2, A>, +hx: {HX}, b: Blind(A, q), e: {{q({YS}) == q({XS}) : Maybe<&2, A>}}) -> {{I.by(U32, A, m, k => I.by(L.Call, A, I.call({SM}, k), q)) == I.by(U32, A, m, k => I.by(L.Call, A, I.call(l, k), q)) : Maybe<&2, A>}}:
  match m:
    case Some{{+k}}:
      ask.stay(A, l, {RSV}, k, q, hx, b, e)
    case None{{}}:
      {{==}}

def is.role(v: L.Who, h: {{L.Who.is_same({OUT}, v) == False{{}} : Bool}}) -> Unit:
  Unit{{}}

def open.blind(d: I.Items()) -> Blind(Ro.Open, (+x) => I.opened(L.Call.under(x), I.offer(d, x))):
  +x => +a => open.with(x, a, d)

def role(+d: I.Items(), +l: L.Link, {RS}, +v: L.Who, +k: U32, +hx: {HX}, +e: {{L.Who.is_same({OUT}, v) == False{{}} : Bool}}) -> {{Ta.role4(d, {SM}, v, k) == Ta.role4(d, l, v, k) : Ta.Four}}:
  +m = {{{SM} : L.Link}}
  +s = {{side(l, {RSV}, v) : {{L.Link.side(m, v) == L.Link.side(l, v) : L.Side}}}}
  Ta.four.eq(I.role.got(d, m, v, k), I.role.got(d, l, v, k), I.role.sent(d, m, v, k), I.role.sent(d, l, v, k), I.role.open(d, m, v, k), I.role.open(d, l, v, k), I.role.work(d, m, v, k), I.role.work(d, l, v, k),
    Equal.cong(L.Side, {IT}, z => I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(L.Side.view(z)), k), n => I.item(d, n)), L.Link.side(m, v), L.Link.side(l, v), s),
    Equal.cong(L.Side, {IT}, z => I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.Side.keys(z), k), n => I.item(d, n)), L.Link.side(m, v), L.Link.side(l, v), s),
    (%Equal.sym(L.Side, L.Link.side(m, v), L.Link.side(l, v), s) : {{I.by(U32, Ro.Open, Tr.Tree.get(~U32, L.Side.open(_), k), i => I.by(L.Call, Ro.Open, I.call(m, i), (+x) => I.opened(L.Call.under(x), I.offer(d, x)))) == I.role.open(d, l, v, k) : {OP}}};
      by.stay(Ro.Open, Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, v)), k), l, {RSV}, (+x) => I.opened(L.Call.under(x), I.offer(d, x)), hx, +x => +a => open.with(x, a, d), {{==}})),
    ask.stay(Pa.Offer, l, {RSV}, k, (+x) => Bool.pick({OF}, I.is_with(L.Call.runs(x), v), I.offer(d, x), None{{}}), hx, +x => +a => work.with(x, a, d, v),
      (%Equal.sym(Bool, L.Who.is_same({OUT}, v), False{{}}, e) : {{Bool.pick({OF}, _, Ro.Item.offer(I.item(d, node)), None{{}}) == None{{}} : {OF}}}; {{==}})))

# What the outside sees
# ---------------------

def by.point(-A: Data, m: {MC}, -q: L.Call -> Maybe<&2, A>, -r: L.Call -> Maybe<&2, A>, h: @+x: L.Call -> {{q(x) == r(x) : Maybe<&2, A>}}) -> {{I.by(L.Call, A, m, q) == I.by(L.Call, A, m, r) : Maybe<&2, A>}}:
  match m:
    case Some{{+x}}:
      h(x)
    case None{{}}:
      {{==}}

def ticket(m: {MU}, +l: L.Link, {RS}, +hx: {HX}) -> {{I.ticket({SM}, m) == I.ticket(l, m) : {MU}}}:
  match m:
    case Some{{+r}}:
      ask.stay(U32, l, {RSV}, r, x => Some{{L.Call.t(x)}}, hx, +x => +a => t.with(x, a), {{==}})
    case None{{}}:
      {{==}}

# with the tickets of l
def seen(d: I.Items(), l: L.Link, +x: L.Call) -> {OP}:
  Bool.pick({OP}, I.is_with(L.Call.runs(x), {OUT}), I.opened(I.ticket(l, L.Call.root(x)), I.offer(d, x)), None{{}})

def open.at(+d: I.Items(), +l: L.Link, {RS}, +k: U32, +hx: {HX}) -> {{I.out.open(d, {SM}, k) == Tb.pick(Ro.Open, U32.is_eq(c, k), I.opened(I.ticket(l, root), Ro.Item.offer(I.item(d, node))), I.out.open(d, l, k)) : {OP}}}:
  +m = {{{SM} : L.Link}}
  Equal.trans({OP}, I.out.open(d, m, k), Tc.ask(Ro.Open, m, k, (+x) => seen(d, l, x)), Tb.pick(Ro.Open, U32.is_eq(c, k), I.opened(I.ticket(l, root), Ro.Item.offer(I.item(d, node))), I.out.open(d, l, k)),
    by.point(Ro.Open, I.call(m, k), (+x) => seen(d, m, x), (+x) => seen(d, l, x), +x => Equal.cong({MU}, {OP}, z => Bool.pick({OP}, I.is_with(L.Call.runs(x), {OUT}), I.opened(z, I.offer(d, x)), None{{}}), I.ticket(m, L.Call.root(x)), I.ticket(l, L.Call.root(x)), ticket(L.Call.root(x), l, {RSV}, hx))),
    Equal.trans({OP}, Tc.ask(Ro.Open, m, k, (+x) => seen(d, l, x)), Tc.ask(Ro.Open, {PT}, k, (+x) => seen(d, l, x)), Tb.pick(Ro.Open, U32.is_eq(c, k), I.opened(I.ticket(l, root), Ro.Item.offer(I.item(d, node))), I.out.open(d, l, k)),
      ask.sent(Ro.Open, {PT}, root, c, k, (+x) => seen(d, l, x), +x => +a => seen.with(x, a, d, l)), Tc.ask.put(Ro.Open, l, c, {YS}, k, (+x) => seen(d, l, x))))

# LAW: what the outside sees
def out(+d: I.Items(), +l: L.Link, {RS}, +o: Pa.Offer, +k: U32, +hx: {HX}, +ho: {{Ro.Item.offer(I.item(d, node)) == Some{{o}} : {OF}}}) -> {{Ta.out4(d, {SM}, k) == Ta.Four{{I.out.got(d, l, k), I.out.sent(d, l, k), Tb.pick(Ro.Open, U32.is_eq(c, k), Some{{Ro.Open{{I.ticket(l, root), o}}}}, I.out.open(d, l, k)), I.out.work(d, l, k)}} : Ta.Four}}:
  +m = {{{SM} : L.Link}}
  +s = {{side(l, {RSV}, {OUT}) : {{L.Link.side(m, {OUT}) == L.Link.side(l, {OUT}) : L.Side}}}}
  Ta.four.eq(I.out.got(d, m, k), I.out.got(d, l, k), I.out.sent(d, m, k), I.out.sent(d, l, k), I.out.open(d, m, k), Tb.pick(Ro.Open, U32.is_eq(c, k), Some{{Ro.Open{{I.ticket(l, root), o}}}}, I.out.open(d, l, k)), I.out.work(d, m, k), I.out.work(d, l, k),
    Equal.cong(L.Side, {IT}, z => I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.Side.keys(z), k), n => I.item(d, n)), L.Link.side(m, {OUT}), L.Link.side(l, {OUT}), s),
    Equal.cong(L.Side, {IT}, z => I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(L.Side.view(z)), k), n => I.item(d, n)), L.Link.side(m, {OUT}), L.Link.side(l, {OUT}), s),
    (%ho : {{I.out.open(d, m, k) == Tb.pick(Ro.Open, U32.is_eq(c, k), I.opened(I.ticket(l, root), _), I.out.open(d, l, k)) : {OP}}}; open.at(d, l, {RSV}, k, hx)),
    (%Equal.sym(L.Side, L.Link.side(m, {OUT}), L.Link.side(l, {OUT}), s) : {{I.by(U32, Pa.Offer, Tr.Tree.get(~U32, L.Side.open(_), k), i => I.by(L.Call, Pa.Offer, I.call(m, i), x => I.offer(d, x))) == I.out.work(d, l, k) : {OF}}};
      by.stay(Pa.Offer, Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, {OUT})), k), l, {RSV}, x => I.offer(d, x), hx, +x => +a => offer.with(x, a, d), {{==}})))

# The roles
# ---------

type Nw is Data:
  Nw{{d: I.Items(), l: L.Link, v: L.Who, {RS.replace('+','')}}}

def others.know(q: Nw) -> Data:
  match q:
    case Nw{{_, +l, +v, {', '.join('+'+x for x in RSV.split(', '))}}}:
      K.P2({HX}, {{L.Who.is_same({OUT}, v) == False{{}} : Bool}})

def others.goal(q: Nw, +k: U32) -> Data:
  match q:
    case Nw{{+d, +l, +v, {', '.join('+'+x for x in RSV.split(', '))}}}:
      Ta.Same.at(d, l, {SM}, v, k)

def others.at(+d: I.Items(), +l: L.Link, v: L.Who, {RS}, +k: U32, +hx: {HX}, e: {{L.Who.is_same({OUT}, v) == False{{}} : Bool}}) -> Ta.Same.at(d, l, {SM}, v, k):
  match v:
    case L.Who.one{{}}:
      role(d, l, {RSV}, L.Who.one{{}}, k, hx, {{==}})
    case L.Who.two{{}}:
      role(d, l, {RSV}, L.Who.two{{}}, k, hx, {{==}})
    case L.Who.out{{}}:
      K.ft(Ta.Same.at(d, l, {SM}, L.Who.out{{}}, k), e)

def others.each(+q: Nw, +h: others.know(q), +k: U32) -> others.goal(q, k):
  match q h:
    case Nw{{+d, +l, +v, {', '.join('+'+x for x in RSV.split(', '))}}} Tuple{{+hx, +e}}:
      others.at(d, l, v, {RSV}, k, hx, e)

# LAW: the others see nothing of it
def others(+d: I.Items(), +l: L.Link, {RS}, +hx: {HX}) -> Ta.Others(d, l, {SM}, {OUT}):
  W.Three{{Ev.in(~Nw, ~others.know, ~others.goal, ~others.each, Nw{{d, l, L.Who.one{{}}, {RSV}}}, Tuple{{hx, {{==}}}}), Ev.in(~Nw, ~others.know, ~others.goal, ~others.each, Nw{{d, l, L.Who.two{{}}, {RSV}}}, Tuple{{hx, {{==}}}}), Unit{{}}}}
'''
blind=f'''def open.with(x: L.Call, -a: L.Marks(), -d: I.Items()) -> {{I.opened(L.Call.under(L.Call.with_away(x, a)), I.offer(d, L.Call.with_away(x, a))) == I.opened(L.Call.under(x), I.offer(d, x)) : {OP}}}:
  match x:
    case L.Call{{{', '.join(['_']*10)}}}:
      {{==}}

def work.with(x: L.Call, -a: L.Marks(), -d: I.Items(), -v: L.Who) -> {{Bool.pick({OF}, I.is_with(L.Call.runs(L.Call.with_away(x, a)), v), I.offer(d, L.Call.with_away(x, a)), None{{}}) == Bool.pick({OF}, I.is_with(L.Call.runs(x), v), I.offer(d, x), None{{}}) : {OF}}}:
  match x:
    case L.Call{{{', '.join(['_']*10)}}}:
      {{==}}

def offer.with(x: L.Call, -a: L.Marks(), -d: I.Items()) -> {{I.offer(d, L.Call.with_away(x, a)) == I.offer(d, x) : {OF}}}:
  match x:
    case L.Call{{{', '.join(['_']*10)}}}:
      {{==}}

def t.with(x: L.Call, -a: L.Marks()) -> {{Some{{L.Call.t(L.Call.with_away(x, a))}} == Some{{L.Call.t(x)}} : {MU}}}:
  match x:
    case L.Call{{{', '.join(['_']*10)}}}:
      {{==}}

'''
i=t.index('# a question that does not see'); t=t[:i]+blind+t[i:]
i=t.index('def is.role('); j=t.index('def role(+d'); t=t[:i]+t[j:]
i=t.index('def open.at('); t=t[:i]+f'''def seen.with(x: L.Call, -a: L.Marks(), -d: I.Items(), -l: L.Link) -> {{seen(d, l, L.Call.with_away(x, a)) == seen(d, l, x) : {OP}}}:
  match x:
    case L.Call{{{', '.join(['_']*10)}}}:
      {{==}}

'''+t[i:]
t=t.replace('import ./rows.bend as R\n','')
open(B0+'starts.bend','w').write(t)
