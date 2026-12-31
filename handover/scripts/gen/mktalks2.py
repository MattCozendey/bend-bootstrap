# mktalks2.py: writes talk_steps.bend
from talkhead import *
from taut import *
U=lambda n:', '.join(['_']*n)
WS=(('one',6),('two',7),('out',8))
def lk(i,s_='L.Side{%s}'%U(14)):
    a=['_']*14; a[i]=s_; return 'L.Link{%s}'%', '.join(a)
h=open(B0+'talks.bend').read(); imp=h[h.index('import Base'):h.index('def So(')]
CT='d, l, m, g, x, y, w, j, c'; CV='+d, +l, +m, +g, +x, +y, +w, +j, +c'
S4=lambda m,v,k='k':f'side4(d, {m}, {v}, {k})'
t=f'''# What a talk and its side do together
# ====================================
#
# Written by mktalks2.py. Each step of the link that belongs to one command, seen by the side that gets it and by the others.

{imp}import ./talks.bend as Ta
import ./view.bend as Vw
import ./evict.bend as Ec
import ./release_run.bend as Rn
import ./look.bend as Lo

def So(b: Bool) -> Data:
  {{b == True{{}} : Bool}}

# Where the tables come from
# --------------------------

type Seen is Data:
  Seen{{view: L.View, keys: L.Dict(U32), open: L.Dict(U32)}}

def seen(s: L.Side) -> Seen:
  match s:
    case L.Side{{view, keys, open, {U(11)}}}:
      Seen{{view, keys, open}}

def role.of(+d: I.Items(), +cs: L.Dict(L.Call), s: Seen, +w: L.Who, +k: U32) -> Ta.Four:
  match s:
    case Seen{{v, ks, o}}:
      Ta.Four{{I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(v), k), n => I.item(d, n)), I.by(U32, Bo.Item, Tr.Tree.get(~U32, ks, k), n => I.item(d, n)),
        I.by(U32, Ro.Open, Tr.Tree.get(~U32, o, k), c => I.by(L.Call, Ro.Open, Tr.Tree.get(~L.Call, cs, c), (+x) => I.opened(L.Call.under(x), I.offer(d, x)))),
        I.by(L.Call, Pa.Offer, Tr.Tree.get(~L.Call, cs, k), (+x) => Bool.pick(Maybe<&2, Pa.Offer>, I.is_with(L.Call.runs(x), w), I.offer(d, x), None{{}}))}}

def out.ticket(cs: L.Dict(L.Call), root: Maybe<&2, U32>) -> Maybe<&2, U32>:
  I.by(U32, U32, root, r => I.by(L.Call, U32, Tr.Tree.get(~L.Call, cs, r), x => Some{{L.Call.t(x)}}))

def out.of(+d: I.Items(), +cs: L.Dict(L.Call), s: Seen, +k: U32) -> Ta.Four:
  match s:
    case Seen{{v, ks, o}}:
      Ta.Four{{I.by(U32, Bo.Item, Tr.Tree.get(~U32, ks, k), n => I.item(d, n)), I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(v), k), n => I.item(d, n)),
        I.by(L.Call, Ro.Open, Tr.Tree.get(~L.Call, cs, k), (+x) => Bool.pick(Maybe<&2, Ro.Open>, I.is_with(L.Call.runs(x), L.Who.out{{}}), I.opened(out.ticket(cs, L.Call.root(x)), I.offer(d, x)), None{{}})),
        I.by(U32, Pa.Offer, Tr.Tree.get(~U32, o, k), c => I.by(L.Call, Pa.Offer, Tr.Tree.get(~L.Call, cs, c), x => I.offer(d, x)))}}

def side.of(+d: I.Items(), +cs: L.Dict(L.Call), s: Seen, w: L.Who, +k: U32) -> Ta.Four:
  match w:
    case L.Who.one{{}}:
      role.of(d, cs, s, L.Who.one{{}}, k)
    case L.Who.two{{}}:
      role.of(d, cs, s, L.Who.two{{}}, k)
    case L.Who.out{{}}:
      out.of(d, cs, s, k)

def side.is(-d: I.Items(), l: L.Link, w: L.Who, -k: U32) -> {{Ta.side4(d, l, w, k) == side.of(d, L.Link.calls(l), seen(L.Link.side(l, w)), w, k) : Ta.Four}}:
  match l w:
'''
t+=''.join(f"    case {lk(i)} L.Who.{w}{{}}:\n      {{==}}\n" for w,i in WS)
t+=f'''
# the same calls, and the same side
def same.at(+d: I.Items(), +l: L.Link, +m: L.Link, +w: L.Who, +k: U32, +ec: {{L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}}, +es: {{seen(L.Link.side(m, w)) == seen(L.Link.side(l, w)) : Seen}}) -> {{Ta.side4(d, m, w, k) == Ta.side4(d, l, w, k) : Ta.Four}}:
  %Equal.sym(Ta.Four, Ta.side4(d, m, w, k), side.of(d, L.Link.calls(m), seen(L.Link.side(m, w)), w, k), side.is(d, m, w, k)) : {{_ == Ta.side4(d, l, w, k) : Ta.Four}}
  %Equal.sym(Ta.Four, Ta.side4(d, l, w, k), side.of(d, L.Link.calls(l), seen(L.Link.side(l, w)), w, k), side.is(d, l, w, k)) : {{side.of(d, L.Link.calls(m), seen(L.Link.side(m, w)), w, k) == _ : Ta.Four}}
  %Equal.sym(L.Dict(L.Call), L.Link.calls(m), L.Link.calls(l), ec) : {{side.of(d, _, seen(L.Link.side(m, w)), w, k) == side.of(d, L.Link.calls(l), seen(L.Link.side(l, w)), w, k) : Ta.Four}}
  %Equal.sym(Seen, seen(L.Link.side(m, w)), seen(L.Link.side(l, w)), es) : {{side.of(d, L.Link.calls(l), _, w, k) == side.of(d, L.Link.calls(l), seen(L.Link.side(l, w)), w, k) : Ta.Four}}
  {{==}}

type Duo is Data:
  Duo{{d: I.Items(), l: L.Link, m: L.Link, w: L.Who}}

def same.know(q: Duo) -> Data:
  match q:
    case Duo{{_, l, m, w}}:
      K.P2({{L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}}, {{seen(L.Link.side(m, w)) == seen(L.Link.side(l, w)) : Seen}})

def same.goal(q: Duo, +k: U32) -> Data:
  match q:
    case Duo{{d, l, m, w}}:
      Ta.Same.at(d, l, m, w, k)

def same.each(+q: Duo, +hs: same.know(q), +k: U32) -> same.goal(q, k):
  match q hs:
    case Duo{{+d, +l, +m, +w}} Tuple{{+a, +b}}:
      same.at(d, l, m, w, k, a, b)

def same.if(b: Bool, +d: I.Items(), +l: L.Link, +m: L.Link, +v: L.Who, +ec: {{L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}}, es: W.Unless(b, {{seen(L.Link.side(m, v)) == seen(L.Link.side(l, v)) : Seen}})) -> W.Unless(b, Ev.Every(k => Ta.Same.at(d, l, m, v, k))):
  match b:
    case True{{}}:
      Unit{{}}
    case False{{}}:
      Ev.in(~Duo, ~same.know, ~same.goal, ~same.each, Duo{{d, l, m, v}}, Tuple{{ec, es}})

# the sides but w look the same
def Looks(-l: L.Link, -m: L.Link, +w: L.Who) -> Data:
  W.Sides(v => W.Unless(L.Who.is_same(w, v), {{seen(L.Link.side(m, v)) == seen(L.Link.side(l, v)) : Seen}}))

# only w changes, and no call
def others.same(+d: I.Items(), +l: L.Link, +m: L.Link, +w: L.Who, +ec: {{L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}}, es: Looks(l, m, w)) -> Ta.Others(d, l, m, w):
  match es:
    case W.Three{{a1, a2, a3}}:
      W.Three{{{', '.join(f"same.if(L.Who.is_same(w, L.Who.{v}{{}}), d, l, m, L.Who.{v}{{}}, ec, a{i+1})" for i,(v,_) in enumerate(WS))}}}

def set.other(l: L.Link, w: L.Who, v: L.Who, -s: L.Side, e: {{L.Who.is_same(w, v) == False{{}} : Bool}}) -> {{L.Link.side(L.Link.set(l, w, s), v) == L.Link.side(l, v) : L.Side}}:
  match l w v:
'''
for w,_ in WS:
    for v,_ in WS:
        t+=f"    case L.Link{{{', '.join(('_' if i!=k else 'z') for i in range(14)) if (k:=dict(WS)[v]) and w==v else U(14)}}} L.Who.{w}{{}} L.Who.{v}{{}}:\n      "+(f"K.ft({{L.Link.side(L.Link.set(L.Link{{ZZ}}, L.Who.{w}{{}}, s), L.Who.{v}{{}}) == L.Link.side(L.Link{{ZZ}}, L.Who.{v}{{}}) : L.Side}}, e)" if w==v else '{==}')+"\n"
names=', '.join('x%d'%i for i in range(14))
import re
t=re.sub(r"case L\.Link\{[^}]*z[^}]*\} L\.Who\.(\w+)\{\} L\.Who\.\1\{\}:",lambda m:f"case L.Link{{{', '.join('+x%d'%i for i in range(14))}}} L.Who.{m.group(1)}{{}} L.Who.{m.group(1)}{{}}:",t).replace('{ZZ}','{'+names+'}')
t+=f'''
def set.if(b: Bool, +l: L.Link, +w: L.Who, +v: L.Who, +s: L.Side, e: {{L.Who.is_same(w, v) == b : Bool}}) -> W.Unless(b, {{seen(L.Link.side(L.Link.set(l, w, s), v)) == seen(L.Link.side(l, v)) : Seen}}):
  match b:
    case True{{}}:
      Unit{{}}
    case False{{}}:
      Equal.cong(L.Side, Seen, z => seen(z), L.Link.side(L.Link.set(l, w, s), v), L.Link.side(l, v), set.other(l, w, v, s, e))

# a change of the side w alone
def others.set(+d: I.Items(), +l: L.Link, +w: L.Who, +s: L.Side) -> Ta.Others(d, l, L.Link.set(l, w, s), w):
  others.same(d, l, L.Link.set(l, w, s), w, At.set.calls(l, w, s), W.Three{{{', '.join(f"set.if(L.Who.is_same(w, L.Who.{v}{{}}), l, w, L.Who.{v}{{}}, s, {{==}})" for v,_ in WS)}}})

def seen.bare(s: L.Side) -> {{seen(Lo.bare(s)) == seen(s) : Seen}}:
  match s:
    case L.Side{{{U(14)}}}:
      {{==}}

def seen.hush(+l: L.Link, +m: L.Link, +v: L.Who, e: {{Rn.hush(m) == Rn.hush(l) : Rn.Hush}}) -> {{seen(L.Link.side(m, v)) == seen(L.Link.side(l, v)) : Seen}}:
  %seen.bare(L.Link.side(m, v)) : {{_ == seen(L.Link.side(l, v)) : Seen}}
  %seen.bare(L.Link.side(l, v)) : {{seen(Lo.bare(L.Link.side(m, v))) == _ : Seen}}
  Equal.cong(L.Side, Seen, z => seen(z), Lo.bare(L.Link.side(m, v)), Lo.bare(L.Link.side(l, v)), Rn.side.eq(l, m, v, e))

def hush.if(b: Bool, +l: L.Link, +m: L.Link, +v: L.Who, e: {{Rn.hush(m) == Rn.hush(l) : Rn.Hush}}) -> W.Unless(b, {{seen(L.Link.side(m, v)) == seen(L.Link.side(l, v)) : Seen}}):
  match b:
    case True{{}}:
      Unit{{}}
    case False{{}}:
      seen.hush(l, m, v, e)

def others.hush(+d: I.Items(), +l: L.Link, +m: L.Link, +w: L.Who, +e: {{Rn.hush(m) == Rn.hush(l) : Rn.Hush}}) -> Ta.Others(d, l, m, w):
  others.same(d, l, m, w, Rn.calls.eq(l, m, e), W.Three{{{', '.join(f"hush.if(L.Who.is_same(w, L.Who.{v}{{}}), l, m, L.Who.{v}{{}}, e)" for v,_ in WS)}}})

# One after the other
# -------------------

type Trio is Data:
  Trio{{d: I.Items(), l: L.Link, m: L.Link, n: L.Link, v: L.Who}}

def then.know(q: Trio) -> Data:
  match q:
    case Trio{{d, l, m, n, v}}:
      K.P2(Ev.Every(k => Ta.Same.at(d, l, m, v, k)), Ev.Every(k => Ta.Same.at(d, m, n, v, k)))

def then.goal(q: Trio, +k: U32) -> Data:
  match q:
    case Trio{{d, l, _, n, v}}:
      Ta.Same.at(d, l, n, v, k)

def then.each(+q: Trio, +hs: then.know(q), +k: U32) -> then.goal(q, k):
  match q hs:
    case Trio{{+d, +l, +m, +n, +v}} Tuple{{+a, +b}}:
      Equal.trans(Ta.Four, Ta.side4(d, n, v, k), Ta.side4(d, m, v, k), Ta.side4(d, l, v, k), Ev.out(j => Ta.Same.at(d, m, n, v, j), b, k), Ev.out(j => Ta.Same.at(d, l, m, v, j), a, k))

def then.if(b: Bool, +d: I.Items(), +l: L.Link, +m: L.Link, +n: L.Link, +v: L.Who, x: W.Unless(b, Ev.Every(k => Ta.Same.at(d, l, m, v, k))), y: W.Unless(b, Ev.Every(k => Ta.Same.at(d, m, n, v, k)))) -> W.Unless(b, Ev.Every(k => Ta.Same.at(d, l, n, v, k))):
  match b:
    case True{{}}:
      Unit{{}}
    case False{{}}:
      Ev.in(~Trio, ~then.know, ~then.goal, ~then.each, Trio{{d, l, m, n, v}}, Tuple{{x, y}})

def others.then(+d: I.Items(), +l: L.Link, +m: L.Link, +n: L.Link, +w: L.Who, a: Ta.Others(d, l, m, w), b: Ta.Others(d, m, n, w)) -> Ta.Others(d, l, n, w):
  match a b:
    case W.Three{{a1, a2, a3}} W.Three{{b1, b2, b3}}:
      W.Three{{{', '.join(f"then.if(L.Who.is_same(w, L.Who.{v}{{}}), d, l, m, n, L.Who.{v}{{}}, a{i+1}, b{i+1})" for i,(v,_) in enumerate(WS))}}}

# w hears the end of its offer c, whose ticket is j
# --------------------------------------------------

type Shut is Data:
  Shut{{d: I.Items(), l: L.Link, m: L.Link, g: I.Ranks(), x: I.X, y: I.X, w: L.Who, j: U32, c: U32, v: L.Who}}

def shut.know(q: Shut) -> Data:
  match q:
    case Shut{{d, l, m, g, x, y, w, j, c, v}}:
      K.P2(Se.Fine(l, d, g, x), K.P2(Se.Fine(m, d, g, y), K.P2({{Se.tick(l, w, j) == Some{{c}} : Maybe<&2, U32>}}, K.P2(Tc.Turn(l, m, [c], Nil{{}}), {{L.Who.is_same(w, v) == False{{}} : Bool}}))))

def shut.goal(q: Shut, +k: U32) -> Data:
  match q:
    case Shut{{d, l, m, _, _, _, _, _, _, v}}:
      Ta.Same.at(d, l, m, v, k)

def shut.role(+d: I.Items(), +l: L.Link, +m: L.Link, +g: I.Ranks(), +x: I.X, +y: I.X, +w: L.Who, +j: U32, +c: U32, +v: L.Who, +k: U32, +h: shut.know(Shut{{d, l, m, g, x, y, w, j, c, v}})) -> {{Ta.role4(d, m, v, k) == Ta.role4(d, l, v, k) : Ta.Four}}:
  match h:
    case Tuple{{+hl, Tuple{{+hm, Tuple{{+hc, Tuple{{+t, +e}}}}}}}}:
      Equal.trans(Ta.Four, Ta.role4(d, m, v, k), Ta.Four{{I.role.got(d, l, v, k), I.role.sent(d, l, v, k), Tb.pick(Ro.Open, L.Who.is_same(w, v) && U32.is_eq(j, k), None{{}}, I.role.open(d, l, v, k)), I.role.work(d, l, v, k)}}, Ta.role4(d, l, v, k),
        Ta.shut.role(d, l, m, g, x, y, hl, hm, w, j, c, hc, t, v, k), (%Equal.sym(Bool, L.Who.is_same(w, v), False{{}}, e) : {{Ta.Four{{I.role.got(d, l, v, k), I.role.sent(d, l, v, k), Tb.pick(Ro.Open, _ && U32.is_eq(j, k), None{{}}, I.role.open(d, l, v, k)), I.role.work(d, l, v, k)}} == Ta.role4(d, l, v, k) : Ta.Four}}; {{==}}))

def shut.out(+d: I.Items(), +l: L.Link, +m: L.Link, +g: I.Ranks(), +x: I.X, +y: I.X, +w: L.Who, +j: U32, +c: U32, +k: U32, +h: shut.know(Shut{{d, l, m, g, x, y, w, j, c, L.Who.out{{}}}})) -> {{Ta.out4(d, m, k) == Ta.out4(d, l, k) : Ta.Four}}:
  match h:
    case Tuple{{+hl, Tuple{{+hm, Tuple{{+hc, Tuple{{+t, +e}}}}}}}}:
      Equal.trans(Ta.Four, Ta.out4(d, m, k), Ta.Four{{I.out.got(d, l, k), I.out.sent(d, l, k), I.out.open(d, l, k), Tb.pick(Pa.Offer, L.Who.is_same(w, L.Who.out{{}}) && U32.is_eq(j, k), None{{}}, I.out.work(d, l, k))}}, Ta.out4(d, l, k),
        Ta.shut.out(d, l, m, g, x, y, hl, hm, w, j, c, hc, t, k), (%Equal.sym(Bool, L.Who.is_same(w, L.Who.out{{}}), False{{}}, e) : {{Ta.Four{{I.out.got(d, l, k), I.out.sent(d, l, k), I.out.open(d, l, k), Tb.pick(Pa.Offer, _ && U32.is_eq(j, k), None{{}}, I.out.work(d, l, k))}} == Ta.out4(d, l, k) : Ta.Four}}; {{==}}))

def shut.each(+q: Shut, +h: shut.know(q), +k: U32) -> shut.goal(q, k):
  match q:
    case Shut{{+d, +l, +m, +g, +x, +y, +w, +j, +c, L.Who.one{{}}}}:
      shut.role(d, l, m, g, x, y, w, j, c, L.Who.one{{}}, k, h)
    case Shut{{+d, +l, +m, +g, +x, +y, +w, +j, +c, L.Who.two{{}}}}:
      shut.role(d, l, m, g, x, y, w, j, c, L.Who.two{{}}, k, h)
    case Shut{{+d, +l, +m, +g, +x, +y, +w, +j, +c, L.Who.out{{}}}}:
      shut.out(d, l, m, g, x, y, w, j, c, k, h)

def shut.if(b: Bool, +d: I.Items(), +l: L.Link, +m: L.Link, +g: I.Ranks(), +x: I.X, +y: I.X, +w: L.Who, +j: U32, +c: U32, +v: L.Who, +hl: Se.Fine(l, d, g, x), +hm: Se.Fine(m, d, g, y), +hc: {{Se.tick(l, w, j) == Some{{c}} : Maybe<&2, U32>}}, +t: Tc.Turn(l, m, [c], Nil{{}}), +e: {{L.Who.is_same(w, v) == b : Bool}}) -> W.Unless(b, Ev.Every(k => Ta.Same.at(d, l, m, v, k))):
  match b:
    case True{{}}:
      Unit{{}}
    case False{{}}:
      Ev.in(~Shut, ~shut.know, ~shut.goal, ~shut.each, Shut{{d, l, m, g, x, y, w, j, c, v}}, Tuple{{hl, Tuple{{hm, Tuple{{hc, Tuple{{t, e}}}}}}}})

# LAW: the others see nothing of it
def others.shut(+d: I.Items(), +l: L.Link, +m: L.Link, +g: I.Ranks(), +x: I.X, +y: I.X, +w: L.Who, +j: U32, +c: U32, +hl: Se.Fine(l, d, g, x), +hm: Se.Fine(m, d, g, y), +hc: {{Se.tick(l, w, j) == Some{{c}} : Maybe<&2, U32>}}, +t: Tc.Turn(l, m, [c], Nil{{}})) -> Ta.Others(d, l, m, w):
  W.Three{{{', '.join(f"shut.if(L.Who.is_same(w, L.Who.{v}{{}}), d, l, m, g, x, y, w, j, c, L.Who.{v}{{}}, hl, hm, hc, t, {{==}})" for v,_ in WS)}}}
'''
open(B0+'talk_steps.bend','w').write(t)
