# mkcancel.py: writes row_cancel.bend: a role hears that nobody needs a call
from talkhead import *
exec(open('mkshut.py').read().split("t=f'''")[0])
LN='L.Line{l, rev, room, True{}}'
OKT=f"Ln.Ok(f, {LN}, row)"
XS='L.Call{node, w1, j, under, root, is_open, L.Runs.stop{'+W_+'}, ans, parts, away}'
RS="+c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks()"
RSV='c, node, w1, j, under, root, is_open, ans, parts, away'
HS=f'{{I.call(l, c) == Some{{{XS}}} : {MC}}}'
CT_='List.append(&2, U32, Fr.undone(Tr.Tree.keys(~Unit, parts)), Nil{})'
GONE='L.Link.tidy(L.Link.over(l, c), c)'
RV2='Con{L.Put.stop{c}, rev}'
BASE=f"+f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +row: I.Row"
BV='f, l, rev, room, row'
FCL='z => L.Link.tidy(L.Link.over(z, c), c)'
NX=f'z => Next({LN}, z, c, {W_})'
FF=f"Ln.Facts(f, {GONE}, True{{}}, {RV2}, row, Sa.stopped(u, c))"
TT=f"Tc.Turn(l, {GONE}, {CT_}, [c])"
t=f'''# A role hears that nobody needs a call
# =====================================
#
# Written by mkcancel.py. The role gives the call up, and with it all that it offered for it.

{imp}import ../../../../Shared/proofs/numop.bend as Q
import ./keys.bend as Ks
import ./hears.bend as He
import ./tables.bend as Tb
import ./over.bend as Ov
import ./ended.bend as En
import ./sees.bend as Se
import ./needs.bend as Nd
import ./talk_says.bend as Sa
import ./talk_rows.bend as Rt
import ./talk_over.bend as To
import ./row_shut.bend as Rh
import ./row_answer.bend as Ra

def So(b: Bool) -> Data:
  {{b == True{{}} : Bool}}

# the call c is not to be given up by w
def Kept(-l: L.Link, -c: U32, -w: L.Who) -> Data:
  {{Bool.not(I.c.stop(l, c, w)) == True{{}} : Bool}}

def Next(+x: L.Line, +z: L.Line, -c: U32, +w: L.Who) -> Data:
  K.P2(Kept(L.Line.link(z), c, w), Ra.Grows(x, z, w))

# It needs no answer
# ------------------

def nothing(m: {MU}) -> {{I.there(U32, m, (+r) => I.has(Nil{{}}, r)) == False{{}} : Bool}}:
  match m:
    case Some{{_}}:
      {{==}}
    case None{{}}:
      {{==}}

def freed.no(+l: L.Link, +c: U32, +x: L.Call, +hx: {{I.call(l, c) == Some{{x}} : {MC}}}, -y: I.X, -e: Unit) -> {{I.of(l, c, z => I.there(U32, L.Call.root(z), (+r) => I.has(Nil{{}}, r))) == False{{}} : Bool}}:
  Equal.trans(Bool, I.of(l, c, z => I.there(U32, L.Call.root(z), (+r) => I.has(Nil{{}}, r))), I.there(U32, L.Call.root(x), (+r) => I.has(Nil{{}}, r)), False{{}}, At.of.at(l, c, x, z => I.there(U32, L.Call.root(z), (+r) => I.has(Nil{{}}, r)), hx), nothing(L.Call.root(x)))

def not.both(a: Bool, -b: Bool, -c: Bool, h: So(Tt.so(a, b || (False{{}} || c))), hb: {{b == False{{}} : Bool}}, hc: {{c == False{{}} : Bool}}) -> {{a == False{{}} : Bool}}:
  match a:
    case False{{}}:
      {{==}}
    case True{{}}:
      K.ff({{True{{}} == False{{}} : Bool}}, (%hb : So(_ || (False{{}} || False{{}})); %hc : So(b || (False{{}} || _)); h))

def quiet(+f: R.Fix, +l: L.Link, +row: I.Row, {RS}, +hx: {HS}, +old: St.Spots(l, {MID}, Nil{{}})) -> Nd.No(l, c):
  Nd.wants.is(I.call(l, c), not.both(I.c.open(l, c) && I.c.silent(l, c), I.c.goes(l, c), I.x.freed(l, {XX}, c), Ge.goes(l, {D}, {G}, {XX}, old, L.Who.one{{}}, c, 0, 0),
    Fr.at.is(l, c, {XS}, y => I.Runs.goes(L.Call.runs(y)), False{{}}, hx, {{==}}), freed.no(l, c, {XS}, hx, {XX}, Unit{{}})))

# What it offered for the call
# ----------------------------

type Pt is Data:
  Pt{{f: R.Fix, l: L.Link, row: I.Row, c: U32, x: L.Call}}

def part.know(q: Pt) -> Data:
  match q:
    case Pt{{+f, +l, +row, +c, +x}}:
      K.P2(St.Spots(l, {MID}, Nil{{}}), K.P2({{I.call(l, c) == Some{{x}} : {MC}}}, Ks.Fit(Unit, L.Call.parts(x))))

def part.goal(q: Pt, +k: U32) -> Data:
  match q:
    case Pt{{_, +l, _, +c, +x}}:
      {{I.has(List.append(&2, U32, Fr.undone(Tr.Tree.keys(~Unit, L.Call.parts(x))), Nil{{}}), k) == Se.is_part(Tc.opn(l, k), c) : Bool}}

def both.eq(a: Bool, b: Bool, h: So(Tt.so(a, b)), g: So(Tt.so(b, a))) -> {{a == b : Bool}}:
  match a b:
    case True{{}} True{{}}:
      {{==}}
    case False{{}} False{{}}:
      {{==}}
    case True{{}} False{{}}:
      K.ff({{True{{}} == False{{}} : Bool}}, h)
    case False{{}} True{{}}:
      K.ff({{False{{}} == True{{}} : Bool}}, g)

def part.see(m: {MC}, -c: U32) -> {{Se.is_part(I.by(L.Call, Tc.Opn, m, Tc.Call.opn), c) == I.there(L.Call, m, x => L.Call.is_open(x)) && I.there(L.Call, m, x => I.is_at(L.Call.under(x), c)) : Bool}}:
  match m:
    case None{{}}:
      {{==}}
    case Some{{L.Call{{_, _, _, _, _, True{{}}, _, _, _, _}}}}:
      {{==}}
    case Some{{L.Call{{_, _, _, _, _, False{{}}, _, _, _, _}}}}:
      {{==}}

def or.no(a: Bool) -> {{a || False{{}} == a : Bool}}:
  match a:
    case True{{}}:
      {{==}}
    case False{{}}:
      {{==}}

def part.each(+q: Pt, +h: part.know(q), +k: U32) -> part.goal(q, k):
  match q h:
    case Pt{{+f, +l, +row, +c, +x}} Tuple{{+old, Tuple{{+hx, +hf}}}}:
      +ks = {{Tr.Tree.keys(~Unit, L.Call.parts(x)) : L.Us()}}
      +e1 = {{Equal.trans(Bool, I.has(List.append(&2, U32, Fr.undone(ks), Nil{{}}), k), I.has(Fr.undone(ks), k) || False{{}}, I.has(ks, k), At.in.append(Fr.undone(ks), Nil{{}}, k), Equal.trans(Bool, I.has(Fr.undone(ks), k) || False{{}}, I.has(Fr.undone(ks), k), I.has(ks, k), or.no(I.has(Fr.undone(ks), k)), Fr.undone.has(ks, k))) : {{I.has(List.append(&2, U32, Fr.undone(ks), Nil{{}}), k) == I.has(ks, k) : Bool}}}}
      +e2 = {{Equal.trans(Bool, I.has(ks, k), L.Dict.has(~Unit, L.Call.parts(x), k), I.c.part(l, c, k), Ks.keys(~Unit, L.Call.parts(x), k, hf), Equal.sym(Bool, I.c.part(l, c, k), L.Dict.has(~Unit, L.Call.parts(x), k), At.of.at(l, c, x, y => L.Dict.has(~Unit, L.Call.parts(y), k), hx))) : {{I.has(ks, k) == I.c.part(l, c, k) : Bool}}}}
      Equal.trans(Bool, I.has(List.append(&2, U32, Fr.undone(ks), Nil{{}}), k), I.c.part(l, c, k), Se.is_part(Tc.opn(l, k), c), Equal.trans(Bool, I.has(List.append(&2, U32, Fr.undone(ks), Nil{{}}), k), I.has(ks, k), I.c.part(l, c, k), e1, e2),
        Equal.trans(Bool, I.c.part(l, c, k), I.c.open(l, k) && I.c.under(l, k, c), Se.is_part(Tc.opn(l, k), c), both.eq(I.c.part(l, c, k), I.c.open(l, k) && I.c.under(l, k, c), Ge.parts(l, {D}, {G}, {XX}, old, L.Who.one{{}}, c, k, 0), Dc.direct.lists(l, {D}, {G}, k, Nil{{}}, Nil{{}}, Nil{{}}, Nil{{}}, Nil{{}}, Nil{{}}, Some{{{W_}}}, I.Due{{None{{}}, Some{{row}}}}, old, L.Who.one{{}}, 0, c, 0)),
          Equal.sym(Bool, Se.is_part(Tc.opn(l, k), c), I.c.open(l, k) && I.c.under(l, k, c), part.see(I.call(l, k), c))))

# Whether the wait stays over
# ---------------------------

def stopped.wait(u: Ro.Talk, -c: U32) -> {{W.wait(Sa.stopped(u, c)) == W.wait(u) : Ro.Wait}}:
  match u:
    case {T8(**{x:'_' for x in F8})}:
      {{==}}

def stopped.open(u: Ro.Talk, -c: U32) -> {{W.open(Sa.stopped(u, c)) == Ro.Opens.without(W.open(u), c) : Ro.Table(Ro.Open)}}:
  match u:
    case {T8(**{x:'_' for x in F8})}:
      {{==}}

type Pn is Data:
  Pn{{f: R.Fix, l: L.Link, m: L.Link, row: I.Row, c: U32, node: U32, root: {MU}, cut: L.Us()}}

def talk.know(q: Pn) -> Data:
  match q:
    case Pn{{+f, +l, +m, +row, +c, +node, +root, +cut}}:
      K.P2(St.Spots(l, {MID}, Nil{{}}), K.P2(St.Spots(m, {MID}, Nil{{}}), K.P2(Se.Parts(l, cut, c), K.P2({{Tc.has(l, c) == Some{{Tc.Has{{node, {W_}, root}}}} : Maybe<&2, Tc.Has>}}, Tc.Turn(l, m, cut, [c])))))

def talk.goal(q: Pn, +k: U32) -> Data:
  match q:
    case Pn{{+f, +l, +m, _, +c, _, _, _}}:
      {{{T4('m')} == Rt.stopped4({T4('l')}, c, U32.is_eq(c, k)) : Ta.Four}}

def talk.each(+q: Pn, +h: talk.know(q), +k: U32) -> talk.goal(q, k):
  match q h:
    case Pn{{+f, +l, +m, +row, +c, +node, +root, +cut}} Tuple{{+hl, Tuple{{+hm, Tuple{{+hp, Tuple{{+hc, +t}}}}}}}}:
      OWNOVER

# LAW: after the call c is over
def gone(+f: R.Fix, +l: L.Link, +row: I.Row, +u: Ro.Talk, {RS}, +rev: List<&2, L.Put>, +hx: {HS}, +k: {KE}, +ht: Ta.Talks(l, {D}, {W_}, u), +hr: So(Ro.Wait.is_over(W.wait(u), W.open(u)))) -> K.P2({FF}, {TT}):
  +m = {{{GONE} : L.Link}}
  +fl = {{R.keeps.fine(f, l, True{{}}, row, k) : St.Fine(l, {MID}, Nil{{}}, 0n, 0n)}}
  +old = {{Fr.fine.spots(l, {MID}, Nil{{}}, 0n, 0n, fl) : St.Spots(l, {MID}, Nil{{}})}}
  +n = {{Nd.over(l, c, c, quiet(f, l, row, {RSV}, hx, old)) : Nd.No(L.Link.over(l, c), c)}}
  +g = {{(%Nd.answer(L.Link.over(l, c), c, n) : Fr.Then(l, L.Link.tidy(_, c), {MID}, Nil{{}}, 0n, 0n, {CT_}, [c]);
    En.ended.stop(l, {MID}, c, Nil{{}}, node, w1, j, under, root, is_open, {W_}, ans, parts, away, L.Answer.local{{}}, 0n, hx, or.mid(I.s.runs(l, {W_}), I.x.over({XX}, {W_}), Bool.not(L.Us.are(I.Wait.names(L.Side.wait(L.Link.side(l, {W_}))))), Rh.over.is({W_}, Nil{{}}, I.Due{{None{{}}, Some{{row}}}})), Unit{{}}, fl)) : Fr.Then(l, m, {MID}, Nil{{}}, 0n, 0n, {CT_}, [c])}}
  +fm = {{Fr.then.fine(l, m, {MID}, Nil{{}}, 0n, 0n, {CT_}, [c], g) : St.Fine(m, {MID}, Nil{{}}, 0n, 0n)}}
  +t = {{Fr.then.turn(l, m, {MID}, Nil{{}}, 0n, 0n, {CT_}, [c], g) : {TT}}}
  +hm = {{Fr.fine.spots(m, {MID}, Nil{{}}, 0n, 0n, fm) : St.Spots(m, {MID}, Nil{{}})}}
  +hc = {{Tc.ask.at(Tc.Has, l, c, {XS}, Tc.Call.has, hx) : {{Tc.has(l, c) == Some{{Tc.Has{{node, {W_}, root}}}} : Maybe<&2, Tc.Has>}}}}
  +hp = {{Ev.in(~Pt, ~part.know, ~part.goal, ~part.each, Pt{{f, l, row, c, {XS}}}, Tuple{{old, Tuple{{hx, Ov.fit.parts(parts, away, Rs.fits.of(l, Re.Held{{R.Fix.h(f), Nil{{}}}}, 0n, 0n, c, {XS}, hx, Fr.fine.rest(l, {MID}, Nil{{}}, 0n, 0n, fl)))}}}}) : Se.Parts(l, {CT_}, c)}}
  Tuple{{Tuple{{R.keeps.turn(f, l, m, True{{}}, row, True{{}}, row, {CT_}, [c], k, fm, t, To.others.over({D}, l, m, {G}, {XX}, {XX}, {CT_}, c, node, {W_}, root, Tuple{{old, Tuple{{hm, Tuple{{hp, Tuple{{hc, t}}}}}}}})),
    Tuple{{Rt.stopped({D}, l, m, {W_}, u, c, ht, Ev.in(~Pn, ~talk.know, ~talk.goal, ~talk.each, Pn{{f, l, m, row, c, node, root, {CT_}}}, Tuple{{old, Tuple{{hm, Tuple{{hp, Tuple{{hc, t}}}}}}}})),
      (%Equal.sym(Ro.Wait, W.wait(Sa.stopped(u, c)), W.wait(u), stopped.wait(u, c)) : So(Ro.Wait.is_over(_, W.open(Sa.stopped(u, c))));
        %Equal.sym(Ro.Table(Ro.Open), W.open(Sa.stopped(u, c)), Ro.Opens.without(W.open(u), c), stopped.open(u, c)) : So(Ro.Wait.is_over(W.wait(u), _));
        Wt.over.fewer(W.wait(u), W.open(u), Ro.Opens.without(W.open(u), c), Wt.fewer.without(W.open(u), c, Rh.once.open(u, Rh.talks.once(l, {D}, {W_}, u, ht))), hr))}}}}, t}}

# Only a helper runs calls
# ------------------------

# whether w is main
def Mains(+f: R.Fix) -> Data:
  {{R.Fix.main(f) == L.Link.main(R.Fix.l0(f)) && L.Who.is_same({W_}, L.Who.one{{}}) : Bool}}

def Calm.main(c: Tc.Calm) -> Bool:
  match c:
    case Tc.Calm{{main, _, _, _, _, _, _, _, _, _, _}}:
      main

def aside.main(l: L.Link, w: L.Who) -> {{Calm.main(R.aside(Tc.calm(l), w)) == L.Link.main(l) : Bool}}:
  match l w:
'''+''.join(f"    case L.Link{{{', '.join(['_']*14)}}} L.Who.{w}{{}}:\n      {{==}}\n" for w in ('one','two','out'))+f'''
def main.keeps(+f: R.Fix, +l: L.Link, +over: Bool, +row: I.Row, k: R.Keeps(f, l, over, row)) -> {{L.Link.main(l) == L.Link.main(R.Fix.l0(f)) : Bool}}:
  match k:
    case Tuple{{_, Tuple{{_, Tuple{{_, Tuple{{Tuple{{e, _}}, _}}}}}}}}:
      %aside.main(l, {W_}) : {{_ == L.Link.main(R.Fix.l0(f)) : Bool}}
      %aside.main(R.Fix.l0(f), {W_}) : {{Calm.main(R.aside(Tc.calm(l), {W_})) == _ : Bool}}
      Equal.cong(Tc.Calm, Bool, z => Calm.main(z), R.aside(Tc.calm(l), {W_}), R.aside(Tc.calm(R.Fix.l0(f)), {W_}), e)

def runs.main(a: Bool, b: Bool, +c: Bool, h: So(Tt.so(a, Bool.not(c))), g: {{b == True{{}} : Bool}} -> So(c)) -> {{a && b == False{{}} : Bool}}:
  match a b:
    case False{{}} _:
      {{==}}
    case True{{}} False{{}}:
      {{==}}
    case True{{}} True{{}}:
      K.ff({{True{{}} == False{{}} : Bool}}, Wt.not.out(c, h, g({{==}})))

# p: whether w runs the call
def helper(+f: R.Fix, +l: L.Link, +over: Bool, +row: I.Row, +c: U32, +hm: Mains(f), +k: R.Keeps(f, l, over, row), h: So(I.c.new(l, c, {W_}) || (I.c.at(l, c, {W_}) || I.c.stop(l, c, {W_})))) -> {{R.Fix.main(f) == False{{}} : Bool}}:
  Equal.trans(Bool, R.Fix.main(f), L.Link.main(R.Fix.l0(f)) && L.Who.is_same({W_}, L.Who.one{{}}), False{{}}, hm, (%main.keeps(f, l, over, row, k) : {{_ && L.Who.is_same({W_}, L.Who.one{{}}) == False{{}} : Bool}};
    runs.main(L.Link.main(l), L.Who.is_same({W_}, L.Who.one{{}}), I.c.new(l, c, L.Who.one{{}}) || (I.c.at(l, c, L.Who.one{{}}) || I.c.stop(l, c, L.Who.one{{}})), Ge.main(l, {D}, {G}, I.X{{Nil{{}}, Nil{{}}, Nil{{}}, Nil{{}}, Nil{{}}, Nil{{}}, R.turn(over, {W_}), I.Due{{None{{}}, Some{{row}}}}}}, Fr.fine.spots(l, R.mid(f, over, row), Nil{{}}, 0n, 0n, R.keeps.fine(f, l, over, row, k)), L.Who.one{{}}, c, 0, 0),
      e => (%Se.who.is({W_}, L.Who.one{{}}, e) : So(I.c.new(l, c, _) || (I.c.at(l, c, _) || I.c.stop(l, c, _))); h))))

def or.third(a: Bool, b: Bool, -c: Bool, h: So(c)) -> So(a || (b || c)):
  match a b:
    case True{{}} _:
      {{==}}
    case False{{}} True{{}}:
      {{==}}
    case False{{}} False{{}}:
      h

# The command
# -----------

def work.is(+f: R.Fix, +l: L.Link, {RS}, +o: Pa.Offer, +hx: {HS}, +ho: {{Ro.Item.offer(I.item({D}, node)) == Some{{o}} : {OF}}}) -> {{I.role.work({D}, l, {W_}, c) == Some{{o}} : {OF}}}:
  %Equal.sym({MC}, I.call(l, c), Some{{{XS}}}, hx) : {{I.by(L.Call, Pa.Offer, _, (+x) => Bool.pick({OF}, I.is_with(L.Call.runs(x), {W_}), I.offer({D}, x), None{{}})) == Some{{o}} : {OF}}}
  %Equal.sym(Bool, L.Who.is_same({W_}, {W_}), True{{}}, At.who.refl({W_})) : {{Bool.pick({OF}, _, Ro.Item.offer(I.item({D}, node)), None{{}}) == Some{{o}} : {OF}}}
  ho

def kept.has(m: {MC}, +w: L.Who, h: {{I.by(L.Call, Tc.Has, m, Tc.Call.has) == None{{}} : Maybe<&2, Tc.Has>}}) -> So(Bool.not(I.there(L.Call, m, x => STOPS))):
  match m:
    case None{{}}:
      {{==}}
    case Some{{L.Call{{_, _, _, _, _, _, L.Runs.none{{}}, _, _, _}}}}:
      {{==}}
    case Some{{L.Call{{_, _, _, _, _, _, L.Runs.new{{_}}, _, _, _}}}}:
      {{==}}
    case Some{{L.Call{{_, _, _, _, _, _, L.Runs.at{{_}}, _, _, _}}}}:
      {{==}}
    case Some{{L.Call{{+n, _, _, _, +r, _, L.Runs.stop{{+v}}, _, _, _}}}}:
      K.none.some(Tc.Has, So(Bool.not(L.Who.is_same(v, w))), Tc.Has{{n, v, r}}, Equal.sym(Maybe<&2, Tc.Has>, Some{{Tc.Has{{n, v, r}}}}, None{{}}, h))

def kept.done(+l: L.Link, +m: L.Link, +cut: L.Us(), +c: U32, +w: L.Who, t: Tc.Turn(l, m, cut, [c])) -> Kept(m, c, w):
  kept.has(I.call(m, c), w, Equal.trans(Maybe<&2, Tc.Has>, Tc.has(m, c), Tb.pick(Tc.Has, I.has([c], c), None{{}}, Tc.has(l, c)), None{{}}, Se.turn.has(l, m, cut, [c], Ov.turn.every(l, m, cut, [c], t), c),
    (%Equal.sym(Bool, U32.is_eq(c, c), True{{}}, At.eq.refl(c)) : {{Tb.pick(Tc.Has, _ || False{{}}, None{{}}, Tc.has(l, c)) == None{{}} : Maybe<&2, Tc.Has>}}; {{==}})))

def stop.some({BASE}, {RS}, +hm: Mains(f), +o: Pa.Offer, +room2: Nat, +hx: {HS}, +ho: {{Ro.Item.offer(I.item({D}, node)) == Some{{o}} : {OF}}}, x: {OKT}) -> Ra.Did({NX}, f, Some{{L.Line{{{GONE}, {RV2}, room2, True{{}}}}}}, {LN}, row):
  match x:
    case Tuple{{+u, Tuple{{+cs, Tuple{{e, Tuple{{hold, Tuple{{tok, +fa}}}}}}}}}}:
      +ht = {{Ra.talks.of(f, l, True{{}}, rev, row, u, fa) : Ta.Talks(l, {D}, {W_}, u)}}
      +r = {{gone(f, l, row, u, {RSV}, rev, hx, Ra.keeps.of(f, l, True{{}}, rev, row, u, fa), ht, Ra.ready.of(f, l, True{{}}, rev, row, u, fa)) : K.P2({FF}, {TT})}}
      +t = {{Ra.snd({FF}, {TT}, r) : {TT}}}
      Tuple{{Tuple{{Sa.stopped(u, c), Tuple{{List.append(&2, Ro.Claim, cs, Nil{{}}), Tuple{{Ra.ok.put(f, l, rev, u, cs, L.Put.stop{{c}}, Sa.stopped(u, c), Nil{{}}, e, HEARD), Tuple{{He.hold.append(R.Fix.r(f), cs, Nil{{}}, hold, Unit{{}}), Tuple{{Tk.turn(R.Fix.r(f), l, {GONE}, {D}, {CT_}, [c], t, tok), Ra.fst({FF}, {TT}, r)}}}}}}}}}},
        Tuple{{kept.done(l, {GONE}, {CT_}, c, {W_}, t), Ra.grows.over({LN}, L.Line{{{GONE}, {RV2}, room2, True{{}}}}, {W_}, {{==}})}}}}

def stop.if(b: Bool, {BASE}, {RS}, +hm: Mains(f), +o: Pa.Offer, +hx: {HS}, +ho: {{Ro.Item.offer(I.item({D}, node)) == Some{{o}} : {OF}}}, +e: {{L.Line.is_empty({LN}) || Nat.is_le(16n, room) == b : Bool}}, x: {OKT}) -> Ra.Did({NX}, f, L.Line.short.if(b, {LN}, False{{}}, {FCL}, L.Put.stop{{c}}), {LN}, row):
  match b:
    case True{{}}:
      stop.some({BV}, {RSV}, hm, o, Nat.sub(room, 16n), hx, ho, x)
    case False{{}}:
      Tuple{{x, Ra.or.false(L.Line.is_empty({LN}), Nat.is_le(16n, room), e)}}

def skip({BASE}, +c: U32, h: Kept(l, c, {W_}), x: {OKT}) -> Ra.Did({NX}, f, Some{{{LN}}}, {LN}, row):
  Tuple{{x, Tuple{{h, Ra.grows.same({LN}, {W_})}}}}

def cancel.from(b: Bool, {BASE}, {RS}, +hm: Mains(f), +v: L.Who, +e: {{L.Who.is_same(v, {W_}) == b : Bool}}, +hx: {HS.replace(W_,'v')}, x: {OKT}) -> Ra.Did({NX}, f, L.Line.cancel(b, {LN}, c), {LN}, row):
  match b:
    case False{{}}:
      skip({BV}, c, (%Equal.sym(Bool, I.c.stop(l, c, {W_}), False{{}}, Fr.at.is(l, c, {XS.replace(W_,'v')}, y => L.Runs.is_stop(L.Call.runs(y), {W_}), False{{}}, hx, e)) : So(Bool.not(_)); {{==}}), x)
    case True{{}}:
      +hy = {{(%Se.who.is(v, {W_}, e) : {{I.call(l, c) == Some{{{XS.replace(W_,'_')}}} : {MC}}}; hx) : {HS}}}
      Ra.with.spots(f, l, rev, room, True{{}}, row, x, Ra.Did({NX}, f, L.Line.cancel(True{{}}, {LN}, c), {LN}, row), +old => y =>
        stop.if(L.Line.is_empty({LN}) || Nat.is_le(16n, room), {BV}, {RSV}, hm, Ra.offered(Ro.Item.offer(I.item({D}, node))), hy, Ra.offer.of(Ro.Item.offer(I.item({D}, node)), f, l, c, {XS}, hy, True{{}}, row, old, {{==}}), {{==}}, y))

# LAW: one call that nobody needs, or none
def cancel(m: {MC}, {BASE}, +c: U32, +hm: Mains(f), +hx: {{I.call(l, c) == m : {MC}}}, x: {OKT}) -> Ra.Did({NX}, f, L.Line.one.of(L.What.cancel{{}}, {W_}, {LN}, c, St.read(m)), {LN}, row):
  match m:
    case None{{}}:
      skip({BV}, c, (%Equal.sym({MC}, I.call(l, c), None{{}}, hx) : So(Bool.not(I.there(L.Call, _, y => STOPS2))); {{==}}), x)
''' + ''.join(f'''    case Some{{L.Call{{+node, +w1, +j, +under, +root, +is_open, L.Runs.{r}, +ans, +parts, +away}}}}:
      skip({BV}, c, (%Equal.sym({MC}, I.call(l, c), Some{{L.Call{{node, w1, j, under, root, is_open, L.Runs.{r.replace('+','')}, ans, parts, away}}}}, hx) : So(Bool.not(I.there(L.Call, _, y => STOPS2))); {{==}}), x)
''' for r in ('none{}','new{+v}','at{+v}')) + f'''    case Some{{L.Call{{+node, +w1, +j, +under, +root, +is_open, L.Runs.stop{{+v}}, +ans, +parts, +away}}}}:
      cancel.from(L.Who.is_same(v, {W_}), {BV}, {RSV}, hm, v, {{==}}, hx, x)
'''
t=t.replace('STOPS2','L.Runs.is_stop(L.Call.runs(y), '+W_+')').replace('STOPS','L.Runs.is_stop(L.Call.runs(x), w)')
t=t.replace('HEARD',f'(%Equal.sym(Bool, R.Fix.main(f), False{{}}, helper(f, l, True{{}}, row, c, hm, Ra.keeps.of(f, l, True{{}}, rev, row, u, fa), or.third(I.c.new(l, c, {W_}), I.c.at(l, c, {W_}), I.c.stop(l, c, {W_}), Fr.at.is(l, c, {XS}, y => L.Runs.is_stop(L.Call.runs(y), {W_}), True{{}}, hx, At.who.refl({W_}))))) : {{Ro.Say.hear(Ro.Say.cancel{{c}}, _, R.Fix.ns(f), u) == Some{{Ro.Heard{{Sa.stopped(u, c), Nil{{}}}}}} : {HE}}}; Sa.cancel(u, c, o, Equal.trans({OF}, Ro.Table.get(~Pa.Offer, W.work(u), c), I.role.work({D}, l, {W_}, c), Some{{o}}, Rh.work.at(l, {D}, {W_}, u, ht, c), work.is(f, l, {RSV}, o, hx, ho))))')
t=t.replace('OWNOVER',f'%or.no(U32.is_eq(c, k)) : {{{T4("m")} == Rt.stopped4({T4("l")}, c, _) : Ta.Four}}\n      To.own.over({D}, l, m, {G}, {XX}, {XX}, cut, c, node, {W_}, root, k, hl, hm, hp, t)')
t=t.replace("# What it offered for the call\n","""def or.mid(a: Bool, b: Bool, -c: Bool, h: So(b)) -> So(a || (b || c)):
  match a b:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      K.ff(So(c), h)

# What it offered for the call
""",1)
t=t.replace('import ./rows.bend as R\n','import ./rows.bend as R\nimport ./line.bend as Ln\nimport ./direct.bend as Dc\n')
open(B0+'row_cancel.bend','w').write(t)
