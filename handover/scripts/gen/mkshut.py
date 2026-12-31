# mkshut.py: writes row_shut.bend: an offer of the role ends
from talkhead import *
MC='Maybe<&2, L.Call>'; MU='Maybe<&2, U32>'
W_='R.Fix.w(f)'; D='R.Fix.d(f)'; G='R.Fix.g(f)'
XC='L.Call{node, '+W_+', j, under, root, True{}, runs, ans, parts, away}'
RC="+c: U32, +node: U32, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks()"
RV='c, node, j, under, root, runs, ans, parts, away'
HX=lambda l='l':f'{{I.call({l}, c) == Some{{{XC}}} : {MC}}}'
MID='R.mid(f, True{}, row)'
XX='I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Some{'+W_+'}, I.Due{None{}, Some{row}}}'
KE='R.Keeps(f, l, True{}, row)'
NW="So(Bool.not(L.Who.is_same("+W_+", L.Who.out{})))"
T4=lambda m,k='k':f'Ta.role4({D}, {m}, {W_}, {k})'
E4=lambda g:f"Rt.ended4({T4('l')}, {g}, U32.is_eq(j, k))"
imp=open('line.tpl').read(); imp=imp[imp.index('import Base'):imp.index('def So(')]
imp=imp.replace('import ./hears.bend as He\n','').replace('import ./row_start.bend as Rw\n','').replace('import ./unheard.bend as Un\n','').replace('import ../../nest.bend as Ne\n','')
t=f'''# An offer of a role ends in its row
# ==================================
#
# Written by mkshut.py. The role gets an answer, so the link closes its call. The talk of the role loses the offer, and nobody else sees it.

{imp}import ./tables.bend as Tb
import ./direct.bend as Dc
import ./to_over.bend as To
import ./over.bend as Ov
import ./close.bend as Cs
import ./ends.bend as En
import ./sees.bend as Se
import ./talk_says.bend as Sa
import ./talk_rows.bend as Rt

def So(b: Bool) -> Data:
  {{b == True{{}} : Bool}}

def closed.nil(+l: L.Link, +q: St.Mid, +c: U32, +zs: L.Us(), +node: U32, +w1: L.Who, +t0: U32, +under: {MU}, +root: {MU}, +runs: L.Runs, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +p: Nat, +hx: {{I.call(l, c) == Some{{L.Call{{node, w1, t0, under, root, True{{}}, runs, ans, parts, away}}}} : {MC}}}, +hw: So(Bool.not(L.Who.is_same(w1, L.Who.out{{}}))),
  +hq: So(Bool.not(I.s.named(l, w1, c)) || (I.s.runs(l, w1) || I.x.over(I.X{{Nil{{}}, zs, Nil{{}}, Nil{{}}, Nil{{}}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}}, w1))), +f: St.Fine(l, Fr.with(q, zs, Nil{{}}, Nil{{}}, Nil{{}}), Nil{{}}, p, 0n)) -> Fr.Then(l, L.Link.close(l, c), Fr.with(q, zs, Nil{{}}, Nil{{}}, Nil{{}}), Nil{{}}, p, 0n, [c], Nil{{}}):
  %Equal.sym({MC}, I.call(l, c), Some{{L.Call{{node, w1, t0, under, root, True{{}}, runs, ans, parts, away}}}}, hx) : Fr.Then(l, Ov.closed.at(_, l, c), Fr.with(q, zs, Nil{{}}, Nil{{}}, Nil{{}}), Nil{{}}, p, 0n, [c], Nil{{}})
  Cs.close.role(l, q, c, zs, Nil{{}}, node, w1, t0, under, root, runs, ans, parts, away, p, p, hx, hw, Cs.listed.of(under, l, q, c, zs, p, L.Call{{node, w1, t0, under, root, True{{}}, runs, ans, parts, away}}, hx, {{==}}, {{==}}, Fr.fine.spots(l, Fr.with(q, zs, Nil{{}}, Nil{{}}, Nil{{}}), Nil{{}}, p, 0n, f)), Cs.to.part(l, q, c, zs, Nil{{}}, L.Call{{node, w1, t0, under, root, True{{}}, runs, ans, parts, away}}, p, hx, hq, f))

# the row has a command now that ends the wait
def spots.over(over: Bool, +f: R.Fix, +l: L.Link, +row: I.Row, +old: St.Spots(l, R.mid(f, over, row), Nil{{}})) -> St.Spots(l, {MID}, Nil{{}}):
  match over:
    case True{{}}:
      old
    case False{{}}:
      To.to_over(l, {D}, {G}, {W_}, Nil{{}}, Nil{{}}, Nil{{}}, Nil{{}}, Nil{{}}, Nil{{}}, I.Due{{None{{}}, Some{{row}}}}, old)

def keeps.over(+f: R.Fix, +l: L.Link, +over: Bool, +row: I.Row, +k: R.Keeps(f, l, over, row)) -> {KE}:
  R.keeps.row(f, l, over, row, True{{}}, row, k, spots.over(over, f, l, row, Fr.fine.spots(l, R.mid(f, over, row), Nil{{}}, 0n, 0n, R.keeps.fine(f, l, over, row, k))))

def over.is(+w: L.Who, -zs: L.Us(), -di: I.Due) -> So(I.x.over(I.X{{Nil{{}}, zs, Nil{{}}, Nil{{}}, Nil{{}}, Nil{{}}, Some{{w}}, di}}, w)):
  At.who.refl(w)

def or.r2(a: Bool, b: Bool, -c: Bool, h: So(c)) -> So(a || (b || c)):
  match a b:
    case True{{}} _:
      {{==}}
    case False{{}} True{{}}:
      {{==}}
    case False{{}} False{{}}:
      h

# What the talk has of the offer
# ------------------------------

def tick(+f: R.Fix, +l: L.Link, +row: I.Row, {RC}, +hx: {HX()}, +old: St.Spots(l, {MID}, Nil{{}})) -> {{Se.tick(l, {W_}, j) == Some{{c}} : {MU}}}:
  Se.ticket(l, {D}, {G}, {XX}, old, {W_}, j, c, (%Equal.sym({'Maybe<&2, Tc.Opn>'}, Tc.opn(l, c), Some{{Tc.Opn{{node, {W_}, j, under, root}}}}, Tc.ask.at(Tc.Opn, l, c, {XC}, Tc.Call.opn, hx)) : So(Se.is_of(_, {W_}, j));
    Wt.and.in(L.Who.is_same({W_}, {W_}), U32.is_eq(j, j), At.who.refl({W_}), At.eq.refl(j))))

def open.is(+f: R.Fix, +l: L.Link, +row: I.Row, {RC}, +o: Pa.Offer, +hx: {HX()}, +old: St.Spots(l, {MID}, Nil{{}}), +ho: {{Ro.Item.offer(I.item({D}, node)) == Some{{o}} : {OF}}}) -> {{I.role.open({D}, l, {W_}, j) == Some{{Ro.Open{{under, o}}}} : {OP}}}:
  %Equal.sym({MU}, Se.tick(l, {W_}, j), Some{{c}}, tick(f, l, row, {RV}, hx, old)) : {{I.by(U32, Ro.Open, _, k => I.by(L.Call, Ro.Open, I.call(l, k), (+x) => I.opened(L.Call.under(x), I.offer({D}, x)))) == Some{{Ro.Open{{under, o}}}} : {OP}}}
  %Equal.sym({MC}, I.call(l, c), Some{{{XC}}}, hx) : {{I.by(L.Call, Ro.Open, _, (+x) => I.opened(L.Call.under(x), I.offer({D}, x))) == Some{{Ro.Open{{under, o}}}} : {OP}}}
  %Equal.sym({OF}, Ro.Item.offer(I.item({D}, node)), Some{{o}}, ho) : {{I.opened(under, _) == Some{{Ro.Open{{under, o}}}} : {OP}}}
  {{==}}

def talks.at(+l: L.Link, +d: I.Items(), +w: L.Who, +u: Ro.Talk, h: Ta.Talks(l, d, w, u), +k: U32) -> {{Ta.talk4(u, k) == Ta.role4(d, l, w, k) : Ta.Four}}:
  match h:
    case Tuple{{+a, _}}:
      Ev.out(j => {{Ta.talk4(u, j) == Ta.role4(d, l, w, j) : Ta.Four}}, a, k)

def talks.once(+l: L.Link, +d: I.Items(), +w: L.Who, +u: Ro.Talk, h: Ta.Talks(l, d, w, u)) -> W.Once(u):
  match h:
    case Tuple{{_, o}}:
      o

def once.got(+u: Ro.Talk, h: W.Once(u)) -> Op.Once(~Bo.Item, Ro.Talk.got(u)):
  match h:
    case Tuple{{a, _}}:
      a

def once.open(+u: Ro.Talk, h: W.Once(u)) -> Op.Once(~Ro.Open, W.open(u)):
  match h:
    case Tuple{{_, Tuple{{_, Tuple{{c, _}}}}}}:
      c

def got.at(+l: L.Link, +d: I.Items(), +w: L.Who, +u: Ro.Talk, h: Ta.Talks(l, d, w, u), +k: U32) -> {{Ro.Table.get(~Bo.Item, Ro.Talk.got(u), k) == I.role.got(d, l, w, k) : {IT}}}:
  Equal.cong(Ta.Four, {IT}, z => Ta.Four.got(z), Ta.talk4(u, k), Ta.role4(d, l, w, k), talks.at(l, d, w, u, h, k))

def open.at(+l: L.Link, +d: I.Items(), +w: L.Who, +u: Ro.Talk, h: Ta.Talks(l, d, w, u), +k: U32) -> {{Ro.Table.get(~Ro.Open, W.open(u), k) == I.role.open(d, l, w, k) : {OP}}}:
  Equal.cong(Ta.Four, {OP}, z => Ta.Four.open(z), Ta.talk4(u, k), Ta.role4(d, l, w, k), talks.at(l, d, w, u, h, k))

def work.at(+l: L.Link, +d: I.Items(), +w: L.Who, +u: Ro.Talk, h: Ta.Talks(l, d, w, u), +k: U32) -> {{Ro.Table.get(~Pa.Offer, W.work(u), k) == I.role.work(d, l, w, k) : {OF}}}:
  Equal.cong(Ta.Four, {OF}, z => Ta.Four.work(z), Ta.talk4(u, k), Ta.role4(d, l, w, k), talks.at(l, d, w, u, h, k))

# The tables without the offer
# ----------------------------

type Row is Data:
  Row{{f: R.Fix, l: L.Link, m: L.Link, u: Ro.Talk, row: I.Row, j: U32, c: U32}}

def shut.know(q: Row) -> Data:
  match q:
    case Row{{+f, +l, +m, +u, +row, +j, +c}}:
      K.P2(St.Spots(l, {MID}, Nil{{}}), K.P2(St.Spots(m, {MID}, Nil{{}}), K.P2(Ta.Talks(l, {D}, {W_}, u), K.P2({{Se.tick(l, {W_}, j) == Some{{c}} : {MU}}}, Tc.Turn(l, m, [c], Nil{{}})))))

def shut.goal(q: Row, +k: U32) -> Data:
  match q:
    case Row{{+f, +l, +m, +u, +row, +j, +c}}:
      {{{T4('m')} == {E4('Ro.Table.get(~Bo.Item, Ro.Talk.got(u), k)')} : Ta.Four}}

def shut.each(+q: Row, +h: shut.know(q), +k: U32) -> shut.goal(q, k):
  match q h:
    case Row{{+f, +l, +m, +u, +row, +j, +c}} Tuple{{+hl, Tuple{{+hm, Tuple{{+ht, Tuple{{+hc, +t}}}}}}}}:
      %Equal.sym({IT}, Ro.Table.get(~Bo.Item, Ro.Talk.got(u), k), I.role.got({D}, l, {W_}, k), got.at(l, {D}, {W_}, u, ht, k)) : {{{T4('m')} == {E4('_')} : Ta.Four}}
      %Equal.sym(Ta.Four, {T4('m')}, Ta.Four{{I.role.got({D}, l, {W_}, k), I.role.sent({D}, l, {W_}, k), Tb.pick(Ro.Open, L.Who.is_same({W_}, {W_}) && U32.is_eq(j, k), None{{}}, I.role.open({D}, l, {W_}, k)), I.role.work({D}, l, {W_}, k)}}, Ta.shut.role({D}, l, m, {G}, {XX}, {XX}, hl, hm, {W_}, j, c, hc, t, {W_}, k)) :
        {{_ == {E4(f'I.role.got({D}, l, {W_}, k)')} : Ta.Four}}
      %Equal.sym(Bool, L.Who.is_same({W_}, {W_}), True{{}}, At.who.refl({W_})) : {{Ta.Four{{I.role.got({D}, l, {W_}, k), I.role.sent({D}, l, {W_}, k), Tb.pick(Ro.Open, _ && U32.is_eq(j, k), None{{}}, I.role.open({D}, l, {W_}, k)), I.role.work({D}, l, {W_}, k)}} == {E4(f'I.role.got({D}, l, {W_}, k)')} : Ta.Four}}
      {{==}}

def ended.wait(u: Ro.Talk, -j: U32, -g: Ro.Blocks()) -> {{W.wait(Sa.ended(u, j, g)) == W.wait(u) : Ro.Wait}}:
  match u:
    case {T8(**{x:'_' for x in F8})}:
      {{==}}

def ended.open(u: Ro.Talk, -j: U32, -g: Ro.Blocks()) -> {{W.open(Sa.ended(u, j, g)) == Ro.Table.del(~Ro.Open, W.open(u), j) : Ro.Table(Ro.Open)}}:
  match u:
    case {T8(**{x:'_' for x in F8})}:
      {{==}}

# Its call has no answer to be told any longer
# --------------------------------------------

def not.due(m: {'Maybe<&2, Tc.Opn>'}, -l: L.Link, +c: U32, +w: L.Who, a: {MC}, h: {{I.by(L.Call, Tc.Opn, a, Tc.Call.opn) == m : Maybe<&2, Tc.Opn>}}, e: {{m == None{{}} : Maybe<&2, Tc.Opn>}}) -> So(Bool.not(I.there(L.Call, a, x => L.Call.is_open(x)))):
  match a:
    case None{{}}:
      {{==}}
    case Some{{L.Call{{_, _, _, _, _, False{{}}, _, _, _, _}}}}:
      {{==}}
    case Some{{L.Call{{+n, +v, +t, +u, +r, True{{}}, _, _, _, _}}}}:
      K.none.some(Tc.Opn, So(False{{}}), Tc.Opn{{n, v, t, u, r}}, Equal.trans(Maybe<&2, Tc.Opn>, None{{}}, m, Some{{Tc.Opn{{n, v, t, u, r}}}}, Equal.sym(Maybe<&2, Tc.Opn>, m, None{{}}, e), Equal.sym(Maybe<&2, Tc.Opn>, Some{{Tc.Opn{{n, v, t, u, r}}}}, m, h)))

def not.and(a: Bool, -b: Bool, h: So(Bool.not(a))) -> So(Bool.not(a && b)):
  match a:
    case True{{}}:
      K.ff(So(Bool.not(b)), h)
    case False{{}}:
      {{==}}

# the call c has nothing more to say to w
def Told(-l: L.Link, -c: U32, -w: L.Who) -> Data:
  {{Bool.not(I.c.open(l, c) && (I.c.from(l, c, w) && Bool.not(I.c.silent(l, c)))) == True{{}} : Bool}}

def cut.opn(+l: L.Link, +m: L.Link, +c: U32, t: Tc.Turn(l, m, [c], Nil{{}})) -> {{Tc.opn(m, c) == None{{}} : Maybe<&2, Tc.Opn>}}:
  Equal.trans(Maybe<&2, Tc.Opn>, Tc.opn(m, c), Tb.pick(Tc.Opn, I.has([c], c), None{{}}, Tc.opn(l, c)), None{{}}, Se.turn.opn(l, m, [c], Nil{{}}, Ov.turn.every(l, m, [c], Nil{{}}, t), c),
    (%Equal.sym(Bool, U32.is_eq(c, c), True{{}}, At.eq.refl(c)) : {{Tb.pick(Tc.Opn, _ || False{{}}, None{{}}, Tc.opn(l, c)) == None{{}} : Maybe<&2, Tc.Opn>}}; {{==}}))

def told.cut(+l: L.Link, +m: L.Link, +c: U32, +w: L.Who, t: Tc.Turn(l, m, [c], Nil{{}})) -> Told(m, c, w):
  not.and(I.c.open(m, c), I.c.from(m, c, w) && Bool.not(I.c.silent(m, c)), not.due(Tc.opn(m, c), m, c, w, I.call(m, c), {{==}}, cut.opn(l, m, c, t)))

# LAW: after the end of the offer with the ticket j
def shut(+f: R.Fix, +l: L.Link, +row: I.Row, +u: Ro.Talk, {RC}, +rev: List<&2, L.Put>, +hx: {HX()}, +hw: {NW}, +k: {KE}, +ht: Ta.Talks(l, {D}, {W_}, u), hr: So(Ro.Wait.is_over(W.wait(u), Ro.Table.del(~Ro.Open, W.open(u), j)))) ->
  K.P2(Ln.Facts(f, L.Link.close(l, c), True{{}}, rev, row, Sa.ended(u, j, Ro.Talk.got(u))), Tc.Turn(l, L.Link.close(l, c), [c], Nil{{}})):
  +m = {{L.Link.close(l, c) : L.Link}}
  +fl = {{R.keeps.fine(f, l, True{{}}, row, k) : St.Fine(l, {MID}, Nil{{}}, 0n, 0n)}}
  +old = {{Fr.fine.spots(l, {MID}, Nil{{}}, 0n, 0n, fl) : St.Spots(l, {MID}, Nil{{}})}}
  +g = {{closed.nil(l, {MID}, c, Nil{{}}, node, {W_}, j, under, root, runs, ans, parts, away, 0n, hx, hw, or.r2(Bool.not(I.s.named(l, {W_}, c)), I.s.runs(l, {W_}), I.x.over({XX}, {W_}), over.is({W_}, Nil{{}}, I.Due{{None{{}}, Some{{row}}}})), fl) : Fr.Then(l, m, {MID}, Nil{{}}, 0n, 0n, [c], Nil{{}})}}
  +fm = {{Fr.then.fine(l, m, {MID}, Nil{{}}, 0n, 0n, [c], Nil{{}}, g) : St.Fine(m, {MID}, Nil{{}}, 0n, 0n)}}
  +t = {{Fr.then.turn(l, m, {MID}, Nil{{}}, 0n, 0n, [c], Nil{{}}, g) : Tc.Turn(l, m, [c], Nil{{}})}}
  +hm = {{Fr.fine.spots(m, {MID}, Nil{{}}, 0n, 0n, fm) : St.Spots(m, {MID}, Nil{{}})}}
  +hc = {{tick(f, l, row, {RV}, hx, old) : {{Se.tick(l, {W_}, j) == Some{{c}} : {MU}}}}}
  Tuple{{Tuple{{R.keeps.turn(f, l, m, True{{}}, row, True{{}}, row, [c], Nil{{}}, k, fm, t, Ts.others.shut({D}, l, m, {G}, {XX}, {XX}, {W_}, j, c, old, hm, hc, t)),
    Tuple{{Rt.ended({D}, l, m, {W_}, u, j, Ro.Talk.got(u), once.got(u, talks.once(l, {D}, {W_}, u, ht)), ht, Ev.in(~Row, ~shut.know, ~shut.goal, ~shut.each, Row{{f, l, m, u, row, j, c}}, Tuple{{old, Tuple{{hm, Tuple{{ht, Tuple{{hc, t}}}}}}}})),
      (%Equal.sym(Ro.Wait, W.wait(Sa.ended(u, j, Ro.Talk.got(u))), W.wait(u), ended.wait(u, j, Ro.Talk.got(u))) : So(Ro.Wait.is_over(_, W.open(Sa.ended(u, j, Ro.Talk.got(u)))));
        %Equal.sym(Ro.Table(Ro.Open), W.open(Sa.ended(u, j, Ro.Talk.got(u))), Ro.Table.del(~Ro.Open, W.open(u), j), ended.open(u, j, Ro.Talk.got(u))) : So(Ro.Wait.is_over(W.wait(u), _)); hr)}}}}, t}}

# When the answer ends the wait
# -----------------------------

def ends.is(s: L.Side, +c: U32, h: So(L.Side.ends(s, c))) -> So(L.Wait.is_any(L.Side.wait(s)) || L.Dict.has(~Unit, L.Side.awaits(s), c)):
  match s:
''' + ''.join(f"    case L.Side{{_, _, _, _, _, L.Wait.{x}, _, _, _, _, _, _, _, _}}:\n      {y}\n" for x,y in (('none{}','h'),('user{}','h'),('named{_, _}','h'),('any{}','{==}'))) + f'''
def or.map(a: Bool, -b: Bool, -c: Bool, h: So(a || b), g: So(b) -> So(c)) -> So(a || c):
  match a:
    case True{{}}:
      {{==}}
    case False{{}}:
      g(h)

def have.is(-m: {OP}, -o: Ro.Open, h: {{m == Some{{o}} : {OP}}}) -> So(Maybe.is_some(&2, Ro.Open, m)):
  %Equal.sym({OP}, m, Some{{o}}, h) : So(Maybe.is_some(&2, Ro.Open, _))
  {{==}}

def del.have(+os: Ro.Table(Ro.Open), +j: U32) -> So(Bool.not(Ro.Opens.have(Ro.Table.del(~Ro.Open, os, j), j))):
  %Equal.sym({OP}, Ro.Table.get(~Ro.Open, Ro.Table.del(~Ro.Open, os, j), j), Tb.pick(Ro.Open, U32.is_eq(j, j), None{{}}, Ro.Table.get(~Ro.Open, os, j)), Tb.table.del(~Ro.Open, os, j, j)) : So(Bool.not(Maybe.is_some(&2, Ro.Open, _)))
  %Equal.sym(Bool, U32.is_eq(j, j), True{{}}, At.eq.refl(j)) : So(Bool.not(Maybe.is_some(&2, Ro.Open, Tb.pick(Ro.Open, _, None{{}}, Ro.Table.get(~Ro.Open, os, j)))))
  {{==}}

def tick.j(+f: R.Fix, +l: L.Link, {RC}, +hx: {HX()}) -> So(U32.is_eq(Wt.tick.of(l, c), j)):
  %Equal.sym({MC}, I.call(l, c), Some{{{XC}}}, hx) : So(U32.is_eq(Maybe.default(&2, U32, I.by(L.Call, U32, _, x => Some{{L.Call.t(x)}}), 0), j))
  At.eq.refl(j)

# LAW: after the answer the wait is over
def ready(over: Bool, +f: R.Fix, +l: L.Link, +row: I.Row, +u: Ro.Talk, {RC}, +o: Pa.Offer, +rev: List<&2, L.Put>, +hx: {HX()}, +ho: {{Ro.Item.offer(I.item({D}, node)) == Some{{o}} : {OF}}}, +old: St.Spots(l, R.mid(f, over, row), Nil{{}}), +ht: Ta.Talks(l, {D}, {W_}, u), hr: Ln.Ready(f, l, u, over, rev), he: So(over || L.Side.ends(L.Link.side(l, {W_}), c))) ->
  So(Ro.Wait.is_over(W.wait(u), Ro.Table.del(~Ro.Open, W.open(u), j))):
  match over hr:
    case True{{}} h:
      Wt.over.fewer(W.wait(u), W.open(u), Ro.Table.del(~Ro.Open, W.open(u), j), Wt.fewer.del(W.open(u), j), h)
    case False{{}} Tuple{{_, Tuple{{_, h}}}}:
      Wt.over.named(W.wait(u), Ro.Table.del(~Ro.Open, W.open(u), j), j, Wt.named.of(L.Side.wait(L.Link.side(l, {W_})), W.wait(u), W.open(u), l, j, c, h, tick.j(f, l, {RV}, hx),
          have.is(Ro.Table.get(~Ro.Open, W.open(u), j), Ro.Open{{under, o}}, Equal.trans({OP}, Ro.Table.get(~Ro.Open, W.open(u), j), I.role.open({D}, l, {W_}, j), Some{{Ro.Open{{under, o}}}}, open.at(l, {D}, {W_}, u, ht, j), open.is(f, l, row, {RV}, o, hx, spots.over(False{{}}, f, l, row, old), ho))),
          or.map(L.Wait.is_any(L.Side.wait(L.Link.side(l, {W_}))), I.s.awaits(l, {W_}, c), I.s.named(l, {W_}, c), ends.is(L.Link.side(l, {W_}), c, he), z => Tt.so.get(I.s.awaits(l, {W_}, c), I.s.named(l, {W_}, c), z, Ge.awaits(l, {D}, {G}, I.X{{Nil{{}}, Nil{{}}, Nil{{}}, Nil{{}}, Nil{{}}, Nil{{}}, None{{}}, I.Due{{None{{}}, Some{{row}}}}}}, old, {W_}, c, 0, 0)))), del.have(W.open(u), j))
'''
t=t.replace('import ./rows.bend as R\n','import ./rows.bend as R\nimport ./line.bend as Ln\n').replace('import ./rest.bend as Re\nimport ./rest_steps.bend as Rs\n','')
open(B0+'row_shut.bend','w').write(t)
