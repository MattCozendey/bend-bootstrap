# mksubmit.py: writes row_submit.bend: a role hears of a new call
from talkhead import *
exec(open('mkshut.py').read().split("t=f'''")[0])
LN='L.Line{l, rev, room, over}'
OKT=f"Ln.Ok(f, {LN}, row)"
MM='R.mid(f, over, row)'
KO='R.Keeps(f, l, over, row)'
XO='I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, R.turn(over, '+W_+'), I.Due{None{}, Some{row}}}'
XN=lambda r,o='is_open':'L.Call{node, w1, j, under, root, '+o+', L.Runs.'+r+', ans, parts, away}'
XS=XN('new{'+W_+'}'); YS=XN('at{'+W_+'}'); ZS=XN('none{}')
RS="+c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks()"
RSV='c, node, w1, j, under, root, is_open, ans, parts, away'
RB='c, node, w1, j, under, root, is_open, '+W_+', ans, parts, away'
HS=lambda l='l':f'{{I.call({l}, c) == Some{{{XS}}} : {MC}}}'
BASE=f"+f: R.Fix, +l: L.Link, +rev: List<&2, L.Put>, +room: Nat, +over: Bool, +row: I.Row"
BV='f, l, rev, room, over, row'
PT=lambda l:f'L.Link.put({l}, c, {YS})'
MD='Ec.with(l, '+W_+', v)'
GG='Cg.made(ss, R.Fix.ns(f), R.Fix.b(f), Ro.Talk.got(u))'
RSS='List.reverse(&2, Ro.Slice<L.Body>, ss)'
SIDE='L.Link.side(l, '+W_+')'
NX=f'z => Next({LN}, z, c, {W_})'
THO=f'{{Tc.opn(m, c) == Tc.opn(l, c) : Maybe<&2, Tc.Opn>}}'
OFF=f'{{Ro.Item.offer(I.item({D}, node)) == Some{{o}} : {OF}}}'
FN='l => L.Link.away(L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{'+W_+'})), '+W_+', root, c)'
PC='cell => ss => L.Put.call{L.Root.ticket(root, l), c, cell, ss}'
NN=f'z => Some{{L.Line.with_link(z, L.Link.no(L.Link.free(l, c), c))}}'
LONG=lambda m,e:f'L.Line.long({m}, {e}, {LN}, True{{}}, {W_}, node, {FN}, {PC}, {NN})'
PV=f'L.Put.call{{L.Root.ticket(root, l), c, L.View.cell(v, node), {RSS}}}'
t=f'''# A role hears of a new call
# ==========================
#
# Written by mksubmit.py. The call goes to the role with its block. When the block is too long for a whole row, the call goes back to the one who offered it.

{imp}import ../../../../Shared/proofs/numop.bend as Q
import ../../nest.bend as Ne
import ./keys.bend as Ks
import ./hears.bend as He
import ./tables.bend as Tb
import ./cut_go.bend as Cg
import ./evict.bend as Ec
import ./over.bend as Ov
import ./ended.bend as En
import ./ends.bend as Es
import ./sees.bend as Se
import ./begins.bend as Bg
import ./to_bare.bend as Bb
import ./still.bend as Sl
import ./talk_says.bend as Sa
import ./talk_rows.bend as Rt
import ./talk_begin.bend as Be
import ./row_shut.bend as Rh
import ./row_cut.bend as Rc
import ./row_answer.bend as Ra
import ./row_cancel.bend as Rn2

def So(b: Bool) -> Data:
  {{b == True{{}} : Bool}}

# the call c is not new for w
def Known(-l: L.Link, -c: U32, -w: L.Who) -> Data:
  {{Bool.not(I.c.new(l, c, w)) == True{{}} : Bool}}

def Next(+x: L.Line, +z: L.Line, -c: U32, +w: L.Who) -> Data:
  K.P2(Known(L.Line.link(z), c, w), Ra.Grows(x, z, w))

# The call begins
# ---------------

def older.put.know(q: Rt2) -> Data:
  match q:
    case Rt2{{+l, +c, +x, +y}}:
      K.P2({{I.call(l, c) == Some{{x}} : {MC}}}, {{Tc.Call.opn(y) == Tc.Call.opn(x) : Maybe<&2, Tc.Opn>}})

def older.put.goal(q: Rt2, +k: U32) -> Data:
  match q:
    case Rt2{{+l, +c, +x, +y}}:
      Tc.Few(Tc.Opn, Tc.opn(L.Link.put(l, c, y), k), Tc.opn(l, k))

def older.put.each(+q: Rt2, +h: older.put.know(q), +k: U32) -> older.put.goal(q, k):
  match q h:
    case Rt2{{+l, +c, +x, +y}} Tuple{{+a, +b}}:
      Tc.few.eq(Tc.Opn, Tc.opn(L.Link.put(l, c, y), k), Tc.opn(l, k), Tc.ask.keep(Tc.Opn, l, c, x, y, k, Tc.Call.opn, a, b))

def put.aside(l: L.Link, w: L.Who, -c: U32, -y: L.Call) -> {{R.aside(Tc.calm(L.Link.put(l, c, y)), w) == R.aside(Tc.calm(l), w) : Tc.Calm}}:
  match l w:
''' + ''.join(f"    case L.Link{{{', '.join(['_']*14)}}} L.Who.{w}{{}}:\n      {{==}}\n" for w in ('one','two','out')) + f'''
def put.quiet(+l: L.Link, +w: L.Who, +c: U32, +x: L.Call, +y: L.Call, +h: {{I.call(l, c) == Some{{x}} : {MC}}}, +e: {{Tc.Call.opn(y) == Tc.Call.opn(x) : Maybe<&2, Tc.Opn>}}) -> R.Quiet(l, L.Link.put(l, c, y), w):
  Tuple{{put.aside(l, w, c, y), Ev.in(~Rt2, ~older.put.know, ~older.put.goal, ~older.put.each, Rt2{{l, c, x, y}}, Tuple{{h, e}})}}

def opn.is(o: Bool, -node: U32, -w1: L.Who, -j: U32, -under: {MU}, -root: {MU}, -r: L.Runs, -r2: L.Runs, -ans: L.Answer, -parts: L.Marks(), -away: L.Marks()) -> {{Tc.Call.opn(L.Call{{node, w1, j, under, root, o, r2, ans, parts, away}}) == Tc.Call.opn(L.Call{{node, w1, j, under, root, o, r, ans, parts, away}}) : Maybe<&2, Tc.Opn>}}:
  match o:
    case True{{}}:
      {{==}}
    case False{{}}:
      {{==}}

def not.is(b: Bool, h: So(Bool.not(b))) -> {{b == False{{}} : Bool}}:
  match b:
    case True{{}}:
      K.ff({{True{{}} == False{{}} : Bool}}, h)
    case False{{}}:
      {{==}}

type Row is Data:
  Row{{f: R.Fix, l: L.Link, u: Ro.Talk, o: Pa.Offer, {RS.replace('+','')}}}

def begin.know(q: Row) -> Data:
  match q:
    case Row{{+f, +l, +u, +o, {', '.join('+'+x for x in RSV.split(', '))}}}:
      K.P2(Ta.Talks(l, {D}, {W_}, u), K.P2({HS()}, {OFF}))

def begin.goal(q: Row, +k: U32) -> Data:
  match q:
    case Row{{+f, +l, +u, +o, {', '.join('+'+x for x in RSV.split(', '))}}}:
      {{{T4(PT('l'))} == Rt.begun4({T4('l')}, Ro.Table.get(~Bo.Item, Ro.Talk.got(u), k), U32.is_eq(c, k), o) : Ta.Four}}

def begin.each(+q: Row, +h: begin.know(q), +k: U32) -> begin.goal(q, k):
  match q h:
    case Row{{+f, +l, +u, +o, {', '.join('+'+x for x in RSV.split(', '))}}} Tuple{{+ht, Tuple{{+hx, +ho}}}}:
      %Equal.sym({IT}, Ro.Table.get(~Bo.Item, Ro.Talk.got(u), k), I.role.got({D}, l, {W_}, k), Rh.got.at(l, {D}, {W_}, u, ht, k)) : {{{T4(PT('l'))} == Rt.begun4({T4('l')}, _, U32.is_eq(c, k), o) : Ta.Four}}
      Be.own.begin({D}, l, {W_}, {RSV}, o, k, hx, ho)

def begun.wait(u: Ro.Talk, -c: U32, -g: Ro.Blocks(), -o: Pa.Offer) -> {{W.wait(Sa.begun(u, c, g, o)) == Ro.Wait.none{{}} : Ro.Wait}}:
  match u:
    case {T8(**{x:'_' for x in F8})}:
      {{==}}

# LAW: after the begin of the call c
def begin(+f: R.Fix, +l: L.Link, +row: I.Row, +u: Ro.Talk, {RS}, +o: Pa.Offer, +rev: List<&2, L.Put>, +hx: {HS()}, +hw: {NW}, +ho: {OFF}, +k: {KE}, +ht: Ta.Talks(l, {D}, {W_}, u)) -> Ln.Facts(f, {PT('l')}, True{{}}, rev, row, Sa.begun(u, c, Ro.Talk.got(u), o)):
  +m = {{{PT('l')} : L.Link}}
  +fl = {{R.keeps.fine(f, l, True{{}}, row, k) : St.Fine(l, {MID}, Nil{{}}, 0n, 0n)}}
  +old = {{Fr.fine.spots(l, {MID}, Nil{{}}, 0n, 0n, fl) : St.Spots(l, {MID}, Nil{{}})}}
  +r = {{Fr.fine.rest(l, {MID}, Nil{{}}, 0n, 0n, fl) : Rs.Rest(l, Re.Held{{R.Fix.h(f), Nil{{}}}}, 0n, 0n)}}
  +fm = {{Tuple{{Bg.begins(l, {D}, {G}, {RB}, Nil{{}}, Nil{{}}, Nil{{}}, Nil{{}}, Nil{{}}, Nil{{}}, Some{{{W_}}}, I.Due{{None{{}}, Some{{row}}}}, hx, old, hw),
    Rs.rest.put(l, Re.Held{{R.Fix.h(f), Nil{{}}}}, c, {XS}, {YS}, 0n, 0n, 0n, 0n, hx, {{==}}, Rs.fits.of(l, Re.Held{{R.Fix.h(f), Nil{{}}}}, 0n, 0n, c, {XS}, hx, r), St.step.same(W.count(~Unit, parts), I.one_if(is_open && Maybe.is_some(&2, U32, under)), 0n, 0n), r)}} : St.Fine(m, {MID}, Nil{{}}, 0n, 0n)}}
  Tuple{{R.keeps.of(f, l, m, True{{}}, row, True{{}}, row, k, fm, Be.others.begin({D}, l, {W_}, {RSV}, hx, not.is(L.Who.is_same({W_}, L.Who.out{{}}), hw)), R.fewer.bones(l, m, Equal.cong(L.Dict(L.Shape), L.Dict(L.Shape), z => Tc.bones(z), L.Link.shapes(m), L.Link.shapes(l), At.put.shapes(l, c, {YS}))),
      put.quiet(l, {W_}, c, {XS}, {YS}, hx, opn.is(is_open, node, w1, j, under, root, L.Runs.new{{{W_}}}, L.Runs.at{{{W_}}}, ans, parts, away)), (%Equal.sym(L.Side, L.Link.side(m, {W_}), {SIDE}, At.put.side(l, c, {YS}, {W_})) : {{L.Side.is_idle(_) == True{{}} : Bool}}; R.keeps.awake(f, l, True{{}}, row, k))),
    Tuple{{Rt.begun({D}, l, m, {W_}, u, c, Ro.Talk.got(u), o, Rh.once.got(u, Rh.talks.once(l, {D}, {W_}, u, ht)), ht, Ev.in(~Row, ~begin.know, ~begin.goal, ~begin.each, Row{{f, l, u, o, {RSV}}}, Tuple{{ht, Tuple{{hx, ho}}}})),
      (%Equal.sym(Ro.Wait, W.wait(Sa.begun(u, c, Ro.Talk.got(u), o)), Ro.Wait.none{{}}, begun.wait(u, c, Ro.Talk.got(u), o)) : So(Ro.Wait.is_over(_, W.open(Sa.begun(u, c, Ro.Talk.got(u), o)))); {{==}})}}}}

# The claim on the call
# ---------------------

def take.know(q: Rt2) -> Data:
  match q:
    case Rt2{{+l, +c, +x, +y}}:
      K.P2({{I.call(l, c) == Some{{x}} : {MC}}}, K.P2({{Tc.Call.new(y) == None{{}} : Maybe<&2, Tc.Has>}}, {{Tc.Call.val(y) == None{{}} : Maybe<&2, Tc.Val>}}))

def take.goal(q: Rt2, +k: U32) -> Data:
  match q:
    case Rt2{{+l, +c, +x, +y}}:
      Tk.Ok.at(I.has(Nil{{}}, k), I.has([c], k), l, L.Link.put(l, c, y), k)

def take.if(b: Bool, +l: L.Link, +c: U32, +x: L.Call, +y: L.Call, +k: U32, +e: {{U32.is_eq(c, k) == b : Bool}}, hn: {{Tc.Call.new(y) == None{{}} : Maybe<&2, Tc.Has>}}, hv: {{Tc.Call.val(y) == None{{}} : Maybe<&2, Tc.Val>}},
  n: {{Tc.new(L.Link.put(l, c, y), k) == Tb.pick(Tc.Has, b, Tc.Call.new(y), Tc.new(l, k)) : Maybe<&2, Tc.Has>}}, v: {{Tc.val(L.Link.put(l, c, y), k) == Tb.pick(Tc.Val, b, Tc.Call.val(y), Tc.val(l, k)) : Maybe<&2, Tc.Val>}}) -> Tk.Ok.at(False{{}}, b || False{{}}, l, L.Link.put(l, c, y), k):
  match b:
    case True{{}}:
      Tuple{{Equal.trans(Maybe<&2, Tc.Has>, Tc.new(L.Link.put(l, c, y), k), Tc.Call.new(y), None{{}}, n, hn), Equal.trans(Maybe<&2, Tc.Val>, Tc.val(L.Link.put(l, c, y), k), Tc.Call.val(y), None{{}}, v, hv)}}
    case False{{}}:
      Tuple{{Tc.few.eq(Tc.Has, Tc.new(L.Link.put(l, c, y), k), Tc.new(l, k), n), Tc.few.eq(Tc.Val, Tc.val(L.Link.put(l, c, y), k), Tc.val(l, k), v)}}

def take.each(+q: Rt2, +h: take.know(q), +k: U32) -> take.goal(q, k):
  match q h:
    case Rt2{{+l, +c, +x, +y}} Tuple{{+a, Tuple{{+b, +d}}}}:
      take.if(U32.is_eq(c, k), l, c, x, y, k, {{==}}, b, d, Tc.ask.put(Tc.Has, l, c, y, k, Tc.Call.new), Tc.ask.put(Tc.Val, l, c, y, k, Tc.Call.val))

def val.no(a: L.Answer, -node: U32, -w1: L.Who, -j: U32, -under: {MU}, -root: {MU}, o: Bool, -r: L.Runs, -parts: L.Marks(), -away: L.Marks(), h: {{L.Answer.is_none(a) == True{{}} : Bool}}) -> {{Tc.Call.val(L.Call{{node, w1, j, under, root, o, r, a, parts, away}}) == None{{}} : Maybe<&2, Tc.Val>}}:
  match a o:
    case L.Answer.none{{}} True{{}}:
      {{==}}
    case L.Answer.none{{}} False{{}}:
      {{==}}
    case L.Answer.local{{}} True{{}}:
      {{==}}
    case L.Answer.local{{}} False{{}}:
      {{==}}
    case L.Answer.value{{+n}} False{{}}:
      {{==}}
    case L.Answer.value{{+n}} True{{}}:
      K.ff({{Tc.Call.val(L.Call{{node, w1, j, under, root, True{{}}, r, L.Answer.value{{n}}, parts, away}}) == None{{}} : Maybe<&2, Tc.Val>}}, h)

def claim(+r: Ro.Run, +l: L.Link, +d: I.Items(), {RS}, +w: L.Who, +o: Pa.Offer, +hx: {HS().replace(W_,'w')}, +hs: {{L.Answer.is_none(ans) == True{{}} : Bool}}, k: Tk.Tokens(r, l, d)) -> Tk.Tok(r, l, d, c) & Tk.Tokens(r, {PT('l').replace(W_,'w')}, d):
  Tk.take(r, l, {PT('l').replace(W_,'w')}, d, c, Ev.in(~Rt2, ~take.know, ~take.goal, ~take.each, Rt2{{l, c, {XS.replace(W_,'w')}, {YS.replace(W_,'w')}}}, Tuple{{hx, Tuple{{{{==}}, val.no(ans, node, w1, j, under, root, is_open, L.Runs.at{{w}}, parts, away, hs)}}}}),
    (%Equal.sym(Maybe<&2, Tc.Has>, Tc.new(l, c), Some{{Tc.Has{{node, w, root}}}}, Tc.ask.at(Tc.Has, l, c, {XS.replace(W_,'w')}, Tc.Call.new, hx)) : So(Maybe.is_some(&2, Tc.Has, _) || Maybe.is_some(&2, Tc.Val, Tc.val(l, c))); {{==}}), k)

def real.of(+r: Ro.Run, -l: L.Link, +d: I.Items(), +c: U32, +node: U32, +w: L.Who, +root: {MU}, +o: Pa.Offer, hn: {{Tc.new(l, c) == Some{{Tc.Has{{node, w, root}}}} : Maybe<&2, Tc.Has>}}, ho: {{Ro.Item.offer(I.item(d, node)) == Some{{o}} : {OF}}}, t: Tk.Tok(r, l, d, c)) -> Ro.Claims.hold(r, [Ro.Claim.real{{o}}]):
  match t:
    case Tuple{{g, _}}:
      Tuple{{(%ho : Tk.Real(r, _); %hn : Tk.New(r, d, _); g), Unit{{}}}}

# The command
# -----------

def with.begun(u: Ro.Talk, -g: Ro.Blocks(), -c: U32, -o: Pa.Offer) -> {{Sa.begun(Sa.with(u, g), c, Ro.Talk.got(Sa.with(u, g)), o) == Sa.begun(u, c, g, o) : Ro.Talk}}:
  match u:
    case {T8(**{x:'_' for x in F8})}:
      {{==}}

def submit.heard(+f: R.Fix, +u: Ro.Talk, +g: Ro.Blocks(), +ss: Bl.Slices(), +cell: U32, +c: U32, +n: U32, +o: Pa.Offer, +hm: {{R.Fix.main(f) == False{{}} : Bool}}, +hr: {{Ro.Slices.read(Ne.Slices.of(~T.Bytes(), ~Nil{{}}, ss, Ln.heap(f)), R.Fix.ns(f), Some{{Ro.Talk.got(u)}}) == Some{{g}} : Maybe<&2, Ro.Blocks()>}}, +hc: {{Ro.Table.get(~Bo.Item, g, cell) == I.item({D}, n) : {IT}}}, +hn: {{Ro.Table.get(~Pa.Offer, W.work(u), c) == None{{}} : {OF}}}, +ho: {{Ro.Item.offer(I.item({D}, n)) == Some{{o}} : {OF}}}) ->
  {{Ro.Say.hear(He.with(Ro.Say.submit{{c, Ro.Handle{{cell, ss}}}}, Ln.heap(f)), R.Fix.main(f), R.Fix.ns(f), u) == Some{{Ro.Heard{{Sa.begun(u, c, g, o), [Ro.Claim.real{{o}}]}}}} : {HE}}}:
  %Equal.sym(Bool, R.Fix.main(f), False{{}}, hm) : {{Ro.Say.hear(He.with(Ro.Say.submit{{c, Ro.Handle{{cell, ss}}}}, Ln.heap(f)), _, R.Fix.ns(f), u) == Some{{Ro.Heard{{Sa.begun(u, c, g, o), [Ro.Claim.real{{o}}]}}}} : {HE}}}
  %Equal.sym(Maybe<&2, Ro.Blocks()>, Ro.Slices.read(Ne.Slices.of(~T.Bytes(), ~Nil{{}}, ss, Ln.heap(f)), R.Fix.ns(f), Some{{Ro.Talk.got(u)}}), Some{{g}}, hr) : {{Ro.Talk.submit(u, c, Maybe.map(&2, Ro.Blocks(), Ro.Landed, now => Ro.Landed.of(now, cell), _)) == Some{{Ro.Heard{{Sa.begun(u, c, g, o), [Ro.Claim.real{{o}}]}}}} : {HE}}}
  Sa.submit(u, c, g, Ro.Table.get(~Bo.Item, g, cell), o, hn, (%Equal.sym({IT}, Ro.Table.get(~Bo.Item, g, cell), I.item({D}, n), hc) : {{Ro.Item.offer(_) == Some{{o}} : {OF}}}; ho))

def work.none(+f: R.Fix, +l: L.Link, {RS}, +hx: {HS()}) -> {{I.role.work({D}, l, {W_}, c) == None{{}} : {OF}}}:
  %Equal.sym({MC}, I.call(l, c), Some{{{XS}}}, hx) : {{I.by(L.Call, Pa.Offer, _, (+x) => Bool.pick({OF}, I.is_with(L.Call.runs(x), {W_}), I.offer({D}, x), None{{}})) == None{{}} : {OF}}}
  {{==}}

def none.is(+f: R.Fix, +l: L.Link, +over: Bool, +row: I.Row, {RS}, +hx: {HS()}, +old: St.Spots(l, {MM}, Nil{{}})) -> So(is_open && L.Answer.is_none(ans)):
  goes.on(I.c.goes(l, c), I.c.open(l, c), is_open, I.c.silent(l, c), L.Answer.is_none(ans), Fr.at.is(l, c, {XS}, y => I.Runs.goes(L.Call.runs(y)), True{{}}, hx, {{==}}), At.of.at(l, c, {XS}, y => L.Call.is_open(y), hx), At.of.at(l, c, {XS}, y => L.Answer.is_none(L.Call.answer(y)), hx), Ge.silent(l, {D}, {G}, {XO}, old, L.Who.one{{}}, c, 0, 0))

# the link that the row makes of it
def role.away(l: L.Link, w: L.Who, -root: {MU}, -c: U32, h: So(Bool.not(L.Who.is_same(w, L.Who.out{{}})))) -> {{L.Link.away(l, w, root, c) == l : L.Link}}:
  match w:
    case L.Who.one{{}}:
      {{==}}
    case L.Who.two{{}}:
      {{==}}
    case L.Who.out{{}}:
      K.ff({{L.Link.away(l, L.Who.out{{}}, root, c) == l : L.Link}}, h)

def edited(+l: L.Link, +f: R.Fix, {RS}, hx: {HS()}) -> {{L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{{{W_}}})) == {PT('l')} : L.Link}}:
  %Equal.sym({MC}, I.call(l, c), Some{{{XS}}}, hx) : {{L.Link.edit.if(Maybe.is_some(&2, L.Call, _), l, c, L.Call.with_runs(Maybe.default(&2, L.Call, _, L.Call.none()), L.Runs.at{{{W_}}})) == {PT('l')} : L.Link}}
  {{==}}

def sent.is(+l: L.Link, +f: R.Fix, {RS}, +hw: {NW}, +hx: {HS()}) -> {{L.Link.away(L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{{{W_}}})), {W_}, root, c) == {PT('l')} : L.Link}}:
  Equal.trans(L.Link, L.Link.away(L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{{{W_}}})), {W_}, root, c), L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{{{W_}}})), {PT('l')}, role.away(L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{{{W_}}})), {W_}, root, c, hw), edited(l, f, {RSV}, hx))

def or.yes(b: Bool) -> {{b || True{{}} == True{{}} : Bool}}:
  match b:
    case True{{}}:
      {{==}}
    case False{{}}:
      {{==}}

def known.put(+l: L.Link, +c: U32, +y: L.Call, +w: L.Who, h: {{L.Runs.is_new(L.Call.runs(y), w) == False{{}} : Bool}}) -> Known(L.Link.put(l, c, y), c, w):
  %Equal.sym(Bool, I.c.new(L.Link.put(l, c, y), c, w), Tt.pick(U32.is_eq(c, c), L.Runs.is_new(L.Call.runs(y), w), I.c.new(l, c, w)), At.of.put(l, c, y, c, x => L.Runs.is_new(L.Call.runs(x), w))) : So(Bool.not(_))
  %Equal.sym(Bool, U32.is_eq(c, c), True{{}}, At.eq.refl(c)) : So(Bool.not(Tt.pick(_, L.Runs.is_new(L.Call.runs(y), w), I.c.new(l, c, w))))
  %Equal.sym(Bool, L.Runs.is_new(L.Call.runs(y), w), False{{}}, h) : So(Bool.not(_))
  {{==}}

def sent({BASE}, -room2: Nat, {RS}, +o: Pa.Offer, +v: L.View, +ss: Bl.Slices(), +u: Ro.Talk, +cs: Ln.Claims(), +g: Ro.Blocks(), +hx: {HS()}, +hw: {NW}, +hn: {{R.Fix.main(f) == False{{}} : Bool}}, +ho: {OFF}, +hs: {{L.Answer.is_none(ans) == True{{}} : Bool}},
  hc: Rc.Cutted(f, l, v, ss, over, row, u, node, g), +e: {{Ln.heard(f, rev) == Some{{Ro.Heard{{u, cs}}}} : {HE}}}, hold: Ro.Claims.hold(R.Fix.r(f), cs), tok: Tk.Tokens(R.Fix.r(f), l, {D}), +fa: Ln.Facts(f, l, over, rev, row, u)) ->
  Ra.Did({NX}, f, Some{{L.Line{{L.Link.away(L.Link.edit({MD}, c, z => L.Call.with_runs(z, L.Runs.at{{{W_}}})), {W_}, root, c), Con{{{PV}, rev}}, room2, over || True{{}}}}}}, {LN}, row):
  match hc:
    case Tuple{{+k1, Tuple{{+h1, Tuple{{+hr, +hi}}}}}}:
      +l1 = {{{MD} : L.Link}}
      +u1 = {{Sa.with(u, g) : Ro.Talk}}
      +m = {{{PT(MD)} : L.Link}}
      +rv = {{Con{{{PV}, rev}} : List<&2, L.Put>}}
      +ec = {{At.set.calls(l, {W_}, L.Side.with_view({SIDE}, v)) : {{L.Link.calls(l1) == L.Link.calls(l) : L.Dict(L.Call)}}}}
      +hx1 = {{St.call.to(l, l1, c, Some{{{XS}}}, ec, hx) : {HS('l1')}}}
      +ht = {{Ra.talks.of(f, l, over, rev, row, u, fa) : Ta.Talks(l, {D}, {W_}, u)}}
      +fm = {{(%with.begun(u, g, c, o) : Ln.Facts(f, m, True{{}}, rv, row, _); begin(f, l1, row, u1, {RSV}, o, rv, hx1, hw, ho, Rh.keeps.over(f, l1, over, row, k1), h1)) : Ln.Facts(f, m, True{{}}, rv, row, Sa.begun(u, c, g, o))}}
      +hh = {{submit.heard(f, u, g, {RSS}, L.View.cell(v, node), c, node, o, hn, hr, hi, Equal.trans({OF}, Ro.Table.get(~Pa.Offer, W.work(u), c), I.role.work({D}, l, {W_}, c), None{{}}, Rh.work.at(l, {D}, {W_}, u, ht, c), work.none(f, l, {RSV}, hx)), ho) :
        {{Ro.Say.hear(He.with(L.Put.say({PV}), Ln.heap(f)), R.Fix.main(f), R.Fix.ns(f), u) == Some{{Ro.Heard{{Sa.begun(u, c, g, o), [Ro.Claim.real{{o}}]}}}} : {HE}}}}}
      %Equal.sym(L.Link, L.Link.away(L.Link.edit({MD}, c, z => L.Call.with_runs(z, L.Runs.at{{{W_}}})), {W_}, root, c), m, sent.is(l1, f, {RSV}, hw, hx1)) : Ra.Did({NX}, f, Some{{L.Line{{_, Con{{{PV}, rev}}, room2, over || True{{}}}}}}, {LN}, row)
      %Equal.sym(Bool, over || True{{}}, True{{}}, or.yes(over)) : Ra.Did({NX}, f, Some{{L.Line{{{PT(MD)}, Con{{{PV}, rev}}, room2, _}}}}, {LN}, row)
      sent.end(f, l, m, rev, room, room2, over, row, c, u, cs, {PV}, Sa.begun(u, c, g, o), Ro.Claim.real{{o}}, Tk.Tok(R.Fix.r(f), l1, {D}, c), Ra.ok.put(f, l, rev, u, cs, {PV}, Sa.begun(u, c, g, o), [Ro.Claim.real{{o}}], e, hh), hold, fm, known.put(l1, c, {YS}, {W_}, {{==}}),
        r2 => real.of(R.Fix.r(f), l1, {D}, c, node, {W_}, root, o, Tc.ask.at(Tc.Has, l1, c, {XS}, Tc.Call.new, hx1), ho, r2), claim(R.Fix.r(f), l1, {D}, {RSV}, {W_}, o, hx1, hs, Ln.tokens.calls(R.Fix.r(f), l, l1, {D}, ec, tok)))

# The call goes back
# ------------------

type Pt is Data:
  Pt{{l: L.Link, c: U32}}

def bare.know(q: Pt) -> Data:
  match q:
    case Pt{{+l, +c}}:
      Ev.Every(j => {{I.c.part(l, c, j) == False{{}} : Bool}})

def back.link({RS}, +l: L.Link, +w: L.Who) -> L.Link:
  Fr.unrun(l, c, {ZS}, w, root)

def free.is(+l: L.Link, +f: R.Fix, {RS}, hx: {HS()}) -> {{L.Link.free(l, c) == back.link({RSV}, l, {W_}) : L.Link}}:
  %Equal.sym({MC}, I.call(l, c), Some{{{XS}}}, hx) : {{Fr.freed(_, l, c) == back.link({RSV}, l, {W_}) : L.Link}}
  {{==}}

type No is Data:
  No{{l: L.Link, c: U32, parts: L.Marks()}}

def no.know(q: No) -> Data:
  match q:
    case No{{+l, +c, +parts}}:
      K.P2({{Tr.Tree.keys(~Unit, parts) == Nil{{}} : L.Us()}}, K.P2(Ks.Fit(Unit, parts), Ev.Every(j => {{I.c.part(l, c, j) == L.Dict.has(~Unit, parts, j) : Bool}})))

def no.goal(q: No, +j: U32) -> Data:
  match q:
    case No{{+l, +c, _}}:
      {{Bool.not(I.c.part(l, c, j)) == True{{}} : Bool}}

def no.each(+q: No, +h: no.know(q), +j: U32) -> no.goal(q, j):
  match q h:
    case No{{+l, +c, +parts}} Tuple{{+a, Tuple{{+hf, +b}}}}:
      %Equal.sym(Bool, I.c.part(l, c, j), L.Dict.has(~Unit, parts, j), Ev.out(i => {{I.c.part(l, c, i) == L.Dict.has(~Unit, parts, i) : Bool}}, b, j)) : {{Bool.not(_) == True{{}} : Bool}}
      %Ks.keys(~Unit, parts, j, hf) : {{Bool.not(_) == True{{}} : Bool}}
      %Equal.sym(L.Us(), Tr.Tree.keys(~Unit, parts), Nil{{}}, a) : {{Bool.not(I.has(_, j)) == True{{}} : Bool}}
      {{==}}

type Pc is Data:
  Pc{{l: L.Link, c: U32, x: L.Call}}

def pc.know(q: Pc) -> Data:
  match q:
    case Pc{{+l, +c, +x}}:
      {{I.call(l, c) == Some{{x}} : {MC}}}

def pc.goal(q: Pc, +j: U32) -> Data:
  match q:
    case Pc{{+l, +c, +x}}:
      {{I.c.part(l, c, j) == L.Dict.has(~Unit, L.Call.parts(x), j) : Bool}}

def pc.each(+q: Pc, +h: pc.know(q), +j: U32) -> pc.goal(q, j):
  match q:
    case Pc{{+l, +c, +x}}:
      At.of.at(l, c, x, y => L.Dict.has(~Unit, L.Call.parts(y), j), h)

def open.idle(+a: Bool, b: Bool, +c: Bool, h: So(b)) -> So(Bool.not(a) || (b || c)):
  match b:
    case True{{}}:
      or.right(Bool.not(a))
    case False{{}}:
      K.ff(So(Bool.not(a) || c), h)

# LAW: nobody took the call, so its offer has an answer
def refused(+f: R.Fix, +l: L.Link, +over: Bool, +row: I.Row, {RS}, +hx: {HS()}, +hs: So(is_open && L.Answer.is_none(ans)), +fl: St.Fine(l, {MM}, Nil{{}}, 0n, 0n)) -> Fr.Then(l, L.Link.no(L.Link.free(l, c), c), {MM}, Nil{{}}, 0n, 0n, Nil{{}}, [c]):
  +q = {{{MM} : St.Mid}}
  +old = {{Fr.fine.spots(l, q, Nil{{}}, 0n, 0n, fl) : St.Spots(l, q, Nil{{}})}}
  +r = {{Fr.fine.rest(l, q, Nil{{}}, 0n, 0n, fl) : Rs.Rest(l, Re.Held{{R.Fix.h(f), Nil{{}}}}, 0n, 0n)}}
  +hf = {{Ov.fit.parts(parts, away, Rs.fits.of(l, Re.Held{{R.Fix.h(f), Nil{{}}}}, 0n, 0n, c, {XS}, hx, r)) : Ks.Fit(Unit, parts)}}
  +hp = {{Ev.in(~No, ~no.know, ~no.goal, ~no.each, No{{l, c, parts}}, Tuple{{Es.parts.nil(l, q, c, Nil{{}}, {XS}, old, hx, {{==}}, hf), Tuple{{hf, Ev.in(~Pc, ~pc.know, ~pc.goal, ~pc.each, Pc{{l, c, {XS}}}, hx)}}}}) : Ev.Every(j => {{Bool.not(I.c.part(l, c, j)) == True{{}} : Bool}})}}
  +n = {{back.link({RSV}, l, {W_}) : L.Link}}
  +g1 = {{Ov.leave.new(l, q, c, Nil{{}}, node, w1, j, under, root, is_open, {W_}, ans, parts, away, 0n, hx, Tuple{{Bb.to_bare(l, {D}, {G}, c, Nil{{}}, Nil{{}}, Nil{{}}, Nil{{}}, Nil{{}}, Nil{{}}, R.turn(over, {W_}), I.Due{{None{{}}, Some{{row}}}}, old, hp), r}}) : Fr.Then(l, n, Fr.with(Ov.barred(q, c), [c], Nil{{}}, Nil{{}}, Nil{{}}), Nil{{}}, 0n, 0n, Nil{{}}, [c])}}
  +t1 = {{Fr.then.turn(l, n, Fr.with(Ov.barred(q, c), [c], Nil{{}}, Nil{{}}, Nil{{}}), Nil{{}}, 0n, 0n, Nil{{}}, [c], g1) : Tc.Turn(l, n, Nil{{}}, [c])}}
  +fn = {{En.unbarred(n, q, c, Nil{{}}, 0n, Fr.then.fine(l, n, Fr.with(Ov.barred(q, c), [c], Nil{{}}, Nil{{}}, Nil{{}}), Nil{{}}, 0n, 0n, Nil{{}}, [c], g1)) : St.Fine(n, Fr.with(q, [c], Nil{{}}, Nil{{}}, Nil{{}}), Nil{{}}, 0n, 0n)}}
  +a = {{L.Link.answer(n, c, L.Answer.local{{}}) : L.Link}}
  +g2 = {{En.answer.any(I.call(n, c), L.Answer.local{{}}, n, q, c, Nil{{}}, 0n, {{==}}, Unit{{}}, Ov.idle.unrun(l, c, {ZS}, {W_}, root, {{==}}), fn) : K.P2(Fr.Thens(False{{}}, n, a, Fr.with(q, [c], Nil{{}}, Nil{{}}, Nil{{}}), Nil{{}}, 0n, 0n, Nil{{}}, [c]), DUE)}}
  +t2 = {{Fr.thens.turn(False{{}}, n, a, Fr.with(q, [c], Nil{{}}, Nil{{}}, Nil{{}}), Nil{{}}, 0n, 0n, Nil{{}}, [c], En.answer.fine(L.Answer.local{{}}, n, a, q, c, Nil{{}}, 0n, g2)) : Tc.Turn(n, a, Nil{{}}, [c])}}
  +t = {{En.turn.twice(False{{}}, l, a, Nil{{}}, c, Tc.turns.then(False{{}}, l, n, a, Nil{{}}, [c], Nil{{}}, [c], t1, t2)) : Tc.Turn(l, a, Nil{{}}, [c])}}
  %Equal.sym(L.Link, L.Link.free(l, c), n, free.is(l, f, {RSV}, hx)) : Fr.Then(l, L.Link.no(_, c), {MM}, Nil{{}}, 0n, 0n, Nil{{}}, [c])
  Tuple{{Fr.then.fine(a, a, {MM}, Nil{{}}, 0n, 0n, Nil{{}}, Nil{{}}, Fr.tidy.no(a, q, c, Nil{{}}, Nil{{}}, Nil{{}}, Nil{{}}, 0n, 0n, Fr.thens.fine(False{{}}, n, a, Fr.with(q, [c], Nil{{}}, Nil{{}}, Nil{{}}), Nil{{}}, 0n, 0n, Nil{{}}, [c], En.answer.fine(L.Answer.local{{}}, n, a, q, c, Nil{{}}, 0n, g2)),
    open.idle(I.c.has(a, c), I.c.open(a, c), Bool.not(I.c.idle(a, c)), stays.open(l, a, c, t, Fr.at.is(l, c, {XS}, y => L.Call.is_open(y), True{{}}, hx, Wt.and.l(is_open, L.Answer.is_none(ans), hs)))), En.answer.due(L.Answer.local{{}}, n, a, q, c, Nil{{}}, 0n, g2))), t}}

def nil.rev(rev: List<&2, L.Put>, -l: L.Link, -room: Nat, -over: Bool, e: {{L.Line.is_empty({LN}) == True{{}} : Bool}}) -> {{rev == Nil{{}} : List<&2, L.Put>}}:
  match rev:
    case Nil{{}}:
      {{==}}
    case Con{{+p, +r}}:
      K.ff({{Con{{p, r}} == Nil{{}} : List<&2, L.Put>}}, e)

def known.gone(+l: L.Link, +m: L.Link, +c: U32, +w: L.Who, t: Tc.Turn(l, m, Nil{{}}, [c])) -> Known(m, c, w):
  match t:
    case Tuple{{_, +a}}:
      new.gone(U32.is_eq(c, c), l, m, c, w, At.eq.refl(c), Ev.out(j => Tc.Turn.at(l, m, Nil{{}}, [c], j), a, c))

def ready.back(over: Bool, +f: R.Fix, +l: L.Link, +m: L.Link, +row: I.Row, +u: Ro.Talk, +rev: List<&2, L.Put>, +old: St.Spots(l, {MM}, Nil{{}}), +aw: R.Awake(l, {W_}), +t: Tc.Turn(l, m, Nil{{}}, Nil{{}}), h: Ln.Ready(f, l, u, over, rev)) -> Ln.Ready(f, m, u, over, rev):
  match over h:
    case True{{}} a:
      a
    case False{{}} Tuple{{a, Tuple{{b, d}}}}:
      Tuple{{a, Tuple{{b, Sl.waits(l, m, {D}, {G}, I.X{{Nil{{}}, Nil{{}}, Nil{{}}, Nil{{}}, Nil{{}}, Nil{{}}, None{{}}, I.Due{{None{{}}, Some{{row}}}}}}, {W_}, u, runs.no({SIDE}, aw), {{==}}, old, t, d)}}}}

def can.same(+l: L.Link, +m: L.Link, +w: L.Who, +over: Bool, -r1: List<&2, L.Put>, -r2: List<&2, L.Put>, -n1: Nat, -n2: Nat, e: {{L.Side.wait(L.Link.side(m, w)) == L.Side.wait(L.Link.side(l, w)) : L.Wait}}) -> So(Tt.so(over || L.Wait.is_any(L.Side.wait(L.Link.side(l, w))), over || L.Wait.is_any(L.Side.wait(L.Link.side(m, w))))):
  %Equal.sym(L.Wait, L.Side.wait(L.Link.side(m, w)), L.Side.wait(L.Link.side(l, w)), e) : So(Tt.so(over || L.Wait.is_any(L.Side.wait(L.Link.side(l, w))), over || L.Wait.is_any(_)))
  Ra.so.same(over || L.Wait.is_any(L.Side.wait(L.Link.side(l, w))))

def back({BASE}, {RS}, +hx: {HS()}, +hs: So(is_open && L.Answer.is_none(ans)), x: {OKT}) -> Ra.Did({NX}, f, Some{{L.Line{{L.Link.no(L.Link.free(l, c), c), rev, room, over}}}}, {LN}, row):
  match x:
    case Tuple{{+u, Tuple{{+cs, Tuple{{e, Tuple{{hold, Tuple{{tok, +fa}}}}}}}}}}:
      +m = {{L.Link.no(L.Link.free(l, c), c) : L.Link}}
      +k = {{Ra.keeps.of(f, l, over, rev, row, u, fa) : {KO}}}
      +fl = {{R.keeps.fine(f, l, over, row, k) : St.Fine(l, {MM}, Nil{{}}, 0n, 0n)}}
      +old = {{Fr.fine.spots(l, {MM}, Nil{{}}, 0n, 0n, fl) : St.Spots(l, {MM}, Nil{{}})}}
      +g = {{refused(f, l, over, row, {RSV}, hx, hs, fl) : Fr.Then(l, m, {MM}, Nil{{}}, 0n, 0n, Nil{{}}, [c])}}
      +t1 = {{Fr.then.turn(l, m, {MM}, Nil{{}}, 0n, 0n, Nil{{}}, [c], g) : Tc.Turn(l, m, Nil{{}}, [c])}}
      +fm = {{Fr.then.fine(l, m, {MM}, Nil{{}}, 0n, 0n, Nil{{}}, [c], g) : St.Fine(m, {MM}, Nil{{}}, 0n, 0n)}}
      +hm = {{Fr.fine.spots(m, {MM}, Nil{{}}, 0n, 0n, fm) : St.Spots(m, {MM}, Nil{{}})}}
      +t = {{Sl.nil(l, m, c, t1, Tc.ask.at(Tc.Has, l, c, {XS}, Tc.Call.has, hx)) : Tc.Turn(l, m, Nil{{}}, Nil{{}})}}
      Tuple{{Tuple{{u, Tuple{{cs, Tuple{{e, Tuple{{hold, Tuple{{Tk.turn(R.Fix.r(f), l, m, {D}, Nil{{}}, Nil{{}}, t, tok), Tuple{{R.keeps.turn(f, l, m, over, row, over, row, Nil{{}}, Nil{{}}, k, fm, t, Sl.others(l, m, {D}, {G}, {XO}, {XO}, {W_}, old, hm, t)),
          Tuple{{Sl.talks(l, m, {D}, {G}, {XO}, {XO}, {W_}, u, old, hm, t, Ra.talks.of(f, l, over, rev, row, u, fa)), ready.back(over, f, l, m, row, u, rev, old, R.keeps.awake(f, l, over, row, k), t, Ra.ready.of(f, l, over, rev, row, u, fa))}}}}}}}}}}}}}},
        Tuple{{known.gone(l, m, c, {W_}, t1), Tuple{{Ra.so.same(over), can.same(l, m, {W_}, over, rev, rev, room, room, Sl.wait.turn(l, m, Nil{{}}, Nil{{}}, {W_}, t))}}}}}}

# One call of the queue
# ---------------------

def skip({BASE}, +c: U32, h: Known(l, c, {W_}), x: {OKT}) -> Ra.Did({NX}, f, Some{{{LN}}}, {LN}, row):
  Tuple{{x, Tuple{{h, Ra.grows.same({LN}, {W_})}}}}

def none.fits(b: Bool, {BASE}, {RS}, +e: {{L.Line.is_empty({LN}) == b : Bool}}, +hx: {HS()}, +hs: So(is_open && L.Answer.is_none(ans)), x: {OKT}) -> Ra.Did({NX}, f, {LONG('None{}','b')}, {LN}, row):
  match b:
    case True{{}}:
      back({BV}, {RSV}, hx, hs, x)
    case False{{}}:
      Tuple{{x, e}}

def cut.done(m: Maybe<&2, L.Cut>, {BASE}, {RS}, +o: Pa.Offer, +hx: {HS()}, +hw: {NW}, +hn: {{R.Fix.main(f) == False{{}} : Bool}}, +ho: {OFF}, +hs: So(is_open && L.Answer.is_none(ans)), +hl: So(I.l.node(l, node)), +hm: {{L.Link.cut(l, {W_}, node, room) == m : Maybe<&2, L.Cut>}}, x: {OKT}) -> Ra.Did({NX}, f, {LONG('m',f'L.Line.is_empty({LN})')}, {LN}, row):
  match m:
    case Some{{L.Cut{{+v, +ss, +room2}}}}:
      match x:
        case Tuple{{+u, Tuple{{+cs, Tuple{{+e, Tuple{{hold, Tuple{{tok, +fa}}}}}}}}}}:
          +k = {{Ra.keeps.of(f, l, over, rev, row, u, fa) : {KO}}}
          +ht = {{Ra.talks.of(f, l, over, rev, row, u, fa) : Ta.Talks(l, {D}, {W_}, u)}}
          sent(f, l, rev, room, over, row, Nat.sub(room2, 16n), {RSV}, o, v, ss, u, cs, {GG}, hx, hw, hn, ho, Wt.and.r(is_open, L.Answer.is_none(ans), hs), Rc.cutted(f, l, v, ss, room2, over, row, u, node, k, ht, (%hm : Cg.Done(_, l, {W_}, {MM}, Nil{{}}, 0n, 0n, R.Fix.ns(f), R.Fix.b(f), Ro.Talk.got(u), node); Rc.cut(f, l, over, row, u, node, room, k, ht, hl))), e, hold, tok, fa)
    case None{{}}:
      none.fits(L.Line.is_empty({LN}), {BV}, {RSV}, {{==}}, hx, hs, x)

def node.of(+f: R.Fix, +l: L.Link, +over: Bool, +row: I.Row, {RS}, +hx: {HS()}, +old: St.Spots(l, {MM}, Nil{{}})) -> So(I.l.node(l, node)):
  Tt.so.get(I.c.node(l, c, node), I.l.node(l, node), Fr.at.is(l, c, {XS}, y => U32.is_eq(L.Call.node(y), node), True{{}}, hx, At.eq.refl(node)), Ge.call_node(l, {D}, {G}, {XO}, old, L.Who.one{{}}, c, node, 0))

def with.keeps({BASE}, x: {OKT}, -A: Type, k: @+a: {KO} -> {OKT} -> A) -> A:
  match x:
    case Tuple{{+u, Tuple{{+cs, Tuple{{e, Tuple{{hold, Tuple{{tok, +fa}}}}}}}}}}:
      k(Ra.keeps.of(f, l, over, rev, row, u, fa))(Tuple{{u, Tuple{{cs, Tuple{{e, Tuple{{hold, Tuple{{tok, fa}}}}}}}}}})

def submit.from(b: Bool, {BASE}, {RS}, +hm: Rn2.Mains(f), +v: L.Who, +e: {{L.Who.is_same(v, {W_}) == b : Bool}}, +hx: {HS().replace(W_,'v')}, +hw: {NW}, x: {OKT}) -> Ra.Did({NX}, f, L.Line.submit(b, {LN}, {W_}, c, {XS.replace(W_,'v')}), {LN}, row):
  match b:
    case False{{}}:
      skip({BV}, c, (%Equal.sym(Bool, I.c.new(l, c, {W_}), False{{}}, Fr.at.is(l, c, {XS.replace(W_,'v')}, y => L.Runs.is_new(L.Call.runs(y), {W_}), False{{}}, hx, e)) : So(Bool.not(_)); {{==}}), x)
    case True{{}}:
      +hy = {{(%Se.who.is(v, {W_}, e) : {{I.call(l, c) == Some{{{XS.replace(W_,'_')}}} : {MC}}}; hx) : {HS()}}}
      with.keeps({BV}, x, Ra.Did({NX}, f, L.Line.submit(True{{}}, {LN}, {W_}, c, {XS.replace(W_,'v')}), {LN}, row), +k => y => due({BV}, {RSV}, hm, hy, hw, k, y))

def due({BASE}, {RS}, +hm: Rn2.Mains(f), +hx: {HS()}, +hw: {NW}, +k: {KO}, x: {OKT}) -> Ra.Did({NX}, f, {LONG(f'L.Link.cut(l, {W_}, node, room)',f'L.Line.is_empty({LN})')}, {LN}, row):
  +old = {{Fr.fine.spots(l, {MM}, Nil{{}}, 0n, 0n, R.keeps.fine(f, l, over, row, k)) : St.Spots(l, {MM}, Nil{{}})}}
  cut.done(L.Link.cut(l, {W_}, node, room), {BV}, {RSV}, Ra.offered(Ro.Item.offer(I.item({D}, node))), hx, hw, Rn2.helper(f, l, over, row, c, hm, k, or.first(I.c.new(l, c, {W_}), I.c.at(l, c, {W_}) || I.c.stop(l, c, {W_}), Fr.at.is(l, c, {XS}, y => L.Runs.is_new(L.Call.runs(y), {W_}), True{{}}, hx, At.who.refl({W_})))),
    Ra.offer.of(Ro.Item.offer(I.item({D}, node)), f, l, c, {XS}, hx, over, row, old, {{==}}), none.is(f, l, over, row, {RSV}, hx, old), node.of(f, l, over, row, {RSV}, hx, old), {{==}}, x)

# LAW: one new call, or none
def submit(m: {MC}, {BASE}, +c: U32, +hm: Rn2.Mains(f), +hx: {{I.call(l, c) == m : {MC}}}, +hw: {NW}, x: {OKT}) -> Ra.Did({NX}, f, L.Line.one.of(L.What.submit{{}}, {W_}, {LN}, c, St.read(m)), {LN}, row):
  match m:
    case None{{}}:
      skip({BV}, c, (%Equal.sym({MC}, I.call(l, c), None{{}}, hx) : So(Bool.not(I.there(L.Call, _, y => L.Runs.is_new(L.Call.runs(y), {W_})))); {{==}}), x)
''' + ''.join(f'''    case Some{{L.Call{{+node, +w1, +j, +under, +root, +is_open, L.Runs.{r}, +ans, +parts, +away}}}}:
      skip({BV}, c, (%Equal.sym({MC}, I.call(l, c), Some{{{XN(r.replace('+',''))}}}, hx) : So(Bool.not(I.there(L.Call, _, y => L.Runs.is_new(L.Call.runs(y), {W_})))); {{==}}), x)
''' for r in ('none{}','stop{+v}','at{+v}')) + f'''    case Some{{L.Call{{+node, +w1, +j, +under, +root, +is_open, L.Runs.new{{+v}}, +ans, +parts, +away}}}}:
      submit.from(L.Who.is_same(v, {W_}), {BV}, {RSV}, hm, v, {{==}}, hx, hw, x)
'''
small=f'''type Rt2 is Data:
  Rt2{{l: L.Link, c: U32, x: L.Call, y: L.Call}}

def or.right(b: Bool) -> So(b || True{{}}):
  match b:
    case True{{}}:
      {{==}}
    case False{{}}:
      {{==}}

def or.first(a: Bool, -b: Bool, h: So(a)) -> So(a || b):
  match a:
    case True{{}}:
      {{==}}
    case False{{}}:
      K.ff(So(b), h)

def goes.on(g: Bool, -a: Bool, o: Bool, -b: Bool, s: Bool, hg: So(g), ha: {{a == o : Bool}}, hb: {{b == s : Bool}}, h: So(Tt.so(g, (a && b) || False{{}}))) -> So(o && s):
  match g:
    case True{{}}:
      goes.two(o, s, (%ha : So((_ && s) || False{{}}); %hb : So((a && _) || False{{}}); h))
    case False{{}}:
      K.ff(So(o && s), hg)

def goes.two(o: Bool, s: Bool, h: So((o && s) || False{{}})) -> So(o && s):
  match o s:
    case True{{}} True{{}}:
      {{==}}
    case True{{}} False{{}}:
      h
    case False{{}} _:
      h

def runs.no(s: L.Side, h: {{L.Side.is_idle(s) == True{{}} : Bool}}) -> So(Bool.not(L.Side.runs(s))):
  match s h:
    case L.Side{{{', '.join(['_']*12)}, False{{}}, False{{}}}} _:
      {{==}}
    case L.Side{{{', '.join(['_']*12)}, False{{}}, True{{}}}} _:
      {{==}}
    case L.Side{{{', '.join(['_']*12)}, True{{}}, False{{}}}} e:
      e
    case L.Side{{{', '.join(['_']*12)}, True{{}}, True{{}}}} e:
      e

def stays.open(+l: L.Link, +m: L.Link, +c: U32, t: Tc.Turn(l, m, Nil{{}}, [c]), h: So(I.c.open(l, c))) -> So(I.c.open(m, c)):
  Equal.trans(Bool, I.c.open(m, c), Maybe.is_some(&2, Tc.Opn, Tc.opn(m, c)), True{{}}, Equal.sym(Bool, Maybe.is_some(&2, Tc.Opn, Tc.opn(m, c)), I.c.open(m, c), Sl.seen.open(I.call(m, c))),
    Equal.trans(Bool, Maybe.is_some(&2, Tc.Opn, Tc.opn(m, c)), Maybe.is_some(&2, Tc.Opn, Tc.opn(l, c)), True{{}}, Equal.cong(Maybe<&2, Tc.Opn>, Bool, z => Maybe.is_some(&2, Tc.Opn, z), Tc.opn(m, c), Tc.opn(l, c), Se.turn.opn(l, m, Nil{{}}, [c], Ov.turn.every(l, m, Nil{{}}, [c], t), c)),
      Equal.trans(Bool, Maybe.is_some(&2, Tc.Opn, Tc.opn(l, c)), I.c.open(l, c), True{{}}, Sl.seen.open(I.call(l, c)), h)))

def new.know(m: {MC}, +w: L.Who, h: {{I.by(L.Call, Tc.Has, m, Tc.Call.new) == None{{}} : Maybe<&2, Tc.Has>}}) -> So(Bool.not(I.there(L.Call, m, x => L.Runs.is_new(L.Call.runs(x), w)))):
  match m:
    case None{{}}:
      {{==}}
    case Some{{L.Call{{_, _, _, _, _, _, L.Runs.none{{}}, _, _, _}}}}:
      {{==}}
    case Some{{L.Call{{_, _, _, _, _, _, L.Runs.stop{{_}}, _, _, _}}}}:
      {{==}}
    case Some{{L.Call{{_, _, _, _, _, _, L.Runs.at{{_}}, _, _, _}}}}:
      {{==}}
    case Some{{L.Call{{+n, _, _, _, +r, _, L.Runs.new{{+v}}, _, _, _}}}}:
      K.none.some(Tc.Has, So(Bool.not(L.Who.is_same(v, w))), Tc.Has{{n, v, r}}, Equal.sym(Maybe<&2, Tc.Has>, Some{{Tc.Has{{n, v, r}}}}, None{{}}, h))

def gone.get(b: Bool, -l: L.Link, -m: L.Link, +c: U32, e: {{b == True{{}} : Bool}}, h: Tc.Gone(Tc.Has, b || False{{}}, Tc.new(m, c), Tc.new(l, c))) -> {{Tc.new(m, c) == None{{}} : Maybe<&2, Tc.Has>}}:
  match b:
    case True{{}}:
      h
    case False{{}}:
      K.ff({{Tc.new(m, c) == None{{}} : Maybe<&2, Tc.Has>}}, e)

def new.gone(+b: Bool, +l: L.Link, +m: L.Link, +c: U32, +w: L.Who, e: {{U32.is_eq(c, c) == True{{}} : Bool}}, h: Tc.Turn.at(l, m, Nil{{}}, [c], c)) -> Known(m, c, w):
  match h:
    case Tuple{{_, Tuple{{_, Tuple{{n, _}}}}}}:
      new.know(I.call(m, c), w, gone.get(U32.is_eq(c, c), l, m, c, e, n))

'''
small=small.replace("def goes.on(","@@A",1); a,b=small.split("def goes.two(",1); b1,b2=b.split('\n\n',1); small=a.replace("@@A","def goes.two("+b1+"\n\ndef goes.on(")+b2
end=open('mkanswer.py').read()
t=t.replace("# The call begins\n# ---------------\n",small+"# The call begins\n# ---------------\n",1)
sentend=f'''def sent.end(+f: R.Fix, +l: L.Link, +m: L.Link, +rev: List<&2, L.Put>, +room: Nat, +room2: Nat, +over: Bool, +row: I.Row, +c: U32, +u: Ro.Talk, +cs: Ln.Claims(), +p: L.Put, +v: Ro.Talk, +cl: Ro.Claim, -A: Type, +e: {{Ln.heard(f, Con{{p, rev}}) == Some{{Ro.Heard{{v, List.append(&2, Ro.Claim, cs, [cl])}}}} : {HE}}}, hold: Ro.Claims.hold(R.Fix.r(f), cs), +fm: Ln.Facts(f, m, True{{}}, Con{{p, rev}}, row, v), +td: Known(m, c, {W_}), give: A -> Ro.Claims.hold(R.Fix.r(f), [cl]), h: A & Tk.Tokens(R.Fix.r(f), m, {D})) ->
  Ra.Did({NX}, f, Some{{L.Line{{m, Con{{p, rev}}, room2, True{{}}}}}}, {LN}, row):
  match h:
    case Tuple{{a, tok}}:
      Tuple{{Tuple{{v, Tuple{{List.append(&2, Ro.Claim, cs, [cl]), Tuple{{e, Tuple{{He.hold.append(R.Fix.r(f), cs, [cl], hold, give(a)), Tuple{{tok, fm}}}}}}}}}}, Tuple{{td, Ra.grows.over({LN}, L.Line{{m, Con{{p, rev}}, room2, True{{}}}}, {W_}, {{==}})}}}}

'''
i=t.index('def sent(+f'); t=t[:i]+sentend+t[i:]; t=t.replace('row: I.Row, -room2: Nat, +c: U32','row: I.Row, +room2: Nat, +c: U32')
# due stands before submit.from
i=t.index('def due(+f'); j=t.index('\n\n',i)+2; b=t[i:j]; t=t[:i]+t[j:]; i=t.index('def submit.from('); t=t[:i]+b+t[i:]
t=t.replace('DUE',"So(Bool.not(I.c.open(a, c) && (I.c.silent(a, c) && Bool.not(I.c.goes(a, c)))) || I.x.freed(a, I.X{Nil{}, [c], Nil{}, Nil{}, Nil{}, Nil{}, R.turn(over, "+W_+"), I.Due{None{}, Some{row}}}, c))")
t=t.replace('''type Pt is Data:
  Pt{l: L.Link, c: U32}

def bare.know(q: Pt) -> Data:
  match q:
    case Pt{+l, +c}:
      Ev.Every(j => {I.c.part(l, c, j) == False{} : Bool})

''','')
t=t.replace('import ./rows.bend as R\n','import ./rows.bend as R\nimport ./line.bend as Ln\n').replace('as Rn2','as Rd').replace('Rn2.','Rd.')
open(B0+'row_submit.bend','w').write(t)
