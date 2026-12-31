# mkrowgo.py: writes row_go.bend: a step of a role starts
from talkhead import *
exec(open('mkshut.py').read().split("t=f'''")[0])
SIDE='L.Link.side(l, '+W_+')'
U14=', '.join(['_']*14)
WS=('one','two','out')
MU_='Maybe<&2, Ro.Say<L.Body>>'
M0=lambda o:f'Re2.mid0(f, {o})'
AF=f'Ec.after(Ec.turned(l, {W_}), {W_})'; KS=f'Ec.given(Ec.turned(l, {W_}))'
CTG=lambda u,ks:f'Ro.Table.cut(~Bo.Item, {ks}, Ro.Talk.got({u}))'
HF=['main','cap','slots','names','calls','one','two','out','places','ask','asked']
t=f'''# A step of a role starts
# =======================
#
# Written by mkrowgo.py. The side gives up the cells that nobody needs, and the role gets its row. When no command ends its wait, it gets nothing, and all that it knows stays.

{imp}import ../../nest.bend as Ne
import ./tables.bend as Tb
import ./hears.bend as He
import ./sees.bend as Se
import ./look.bend as Lo
import ./release_run.bend as Rn
import ./evict.bend as Ec
import ./to_run.bend as Tr0
import ./talk_says.bend as Sa
import ./talk_rows.bend as Rt
import ./row_start.bend as Rw
import ./row_shut.bend as Rh
import ./row_answer.bend as Ra
import ./row_cancel.bend as Ca
import ./row_submit.bend as Su
import ./row_end.bend as Re2

def So(b: Bool) -> Data:
  {{b == True{{}} : Bool}}

# The cells that w gives up
# -------------------------

def Veiled(-l: L.Link, -m: L.Link, -w: L.Who) -> Data:
  {{Ec.veil(Rn.hush(m), w) == Ec.veil(Rn.hush(l), w) : Rn.Hush}}

def Hush.calls(h: Rn.Hush) -> L.Dict(L.Call):
  match h:
    case Rn.Hush{{{', '.join('x' if x=='calls' else '_' for x in HF)}}}:
      x

def Hush.side(h: Rn.Hush, w: L.Who) -> L.Side:
  match h w:
''' + ''.join(f"    case Rn.Hush{{{', '.join('x' if x==w else '_' for x in HF)}}} L.Who.{w}{{}}:\n      x\n" for w in WS) + f'''
def veil.calls(l: L.Link, w: L.Who) -> {{Hush.calls(Ec.veil(Rn.hush(l), w)) == L.Link.calls(l) : L.Dict(L.Call)}}:
  match l w:
''' + ''.join(f"    case L.Link{{{U14}}} L.Who.{w}{{}}:\n      {{==}}\n" for w in WS) + f'''
def calls.eq(+l: L.Link, +m: L.Link, +w: L.Who, e: Veiled(l, m, w)) -> {{L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}}:
  %veil.calls(m, w) : {{_ == L.Link.calls(l) : L.Dict(L.Call)}}
  %veil.calls(l, w) : {{Hush.calls(Ec.veil(Rn.hush(m), w)) == _ : L.Dict(L.Call)}}
  Equal.cong(Rn.Hush, L.Dict(L.Call), z => Hush.calls(z), Ec.veil(Rn.hush(m), w), Ec.veil(Rn.hush(l), w), e)

# what stays of w itself
def own(s: L.Side) -> L.Side:
  L.Side.with_view(Lo.bare(s), Ec.blank())

def veil.own(l: L.Link, w: L.Who) -> {{Hush.side(Ec.veil(Rn.hush(l), w), w) == own(L.Link.side(l, w)) : L.Side}}:
  match l w:
''' + ''.join(f"    case L.Link{{{U14}}} L.Who.{w}{{}}:\n      {{==}}\n" for w in WS) + f'''
def own.eq(+l: L.Link, +m: L.Link, +w: L.Who, e: Veiled(l, m, w)) -> {{own(L.Link.side(m, w)) == own(L.Link.side(l, w)) : L.Side}}:
  %veil.own(m, w) : {{_ == own(L.Link.side(l, w)) : L.Side}}
  %veil.own(l, w) : {{Hush.side(Ec.veil(Rn.hush(m), w), w) == _ : L.Side}}
  Equal.cong(Rn.Hush, L.Side, z => Hush.side(z, w), Ec.veil(Rn.hush(m), w), Ec.veil(Rn.hush(l), w), e)

def veil.other(b: Bool, l: L.Link, w: L.Who, v: L.Who, e: {{L.Who.is_same(w, v) == b : Bool}}) -> W.Unless(b, {{Hush.side(Ec.veil(Rn.hush(l), w), v) == Lo.bare(L.Link.side(l, v)) : L.Side}}):
  match b l w v:
    case True{{}} _ _ _:
      Unit{{}}
''' + ''.join(f"    case False{{}} L.Link{{{U14}}} L.Who.{w}{{}} L.Who.{v}{{}}:\n      {'{==}' if w!=v else 'K.ft({Hush.side(Ec.veil(Rn.hush(LL), L.Who.%s{}), L.Who.%s{}) == Lo.bare(L.Link.side(LL, L.Who.%s{})) : L.Side}, e)'%(w,v,v)}\n" for w in WS for v in WS) + f'''
def look.if(b: Bool, +l: L.Link, +m: L.Link, +w: L.Who, +v: L.Who, +e: Veiled(l, m, w), a: W.Unless(b, {{Hush.side(Ec.veil(Rn.hush(l), w), v) == Lo.bare(L.Link.side(l, v)) : L.Side}}), c: W.Unless(b, {{Hush.side(Ec.veil(Rn.hush(m), w), v) == Lo.bare(L.Link.side(m, v)) : L.Side}})) -> W.Unless(b, {{Ts.seen(L.Link.side(m, v)) == Ts.seen(L.Link.side(l, v)) : Ts.Seen}}):
  match b:
    case True{{}}:
      Unit{{}}
    case False{{}}:
      %Ts.seen.bare(L.Link.side(m, v)) : {{_ == Ts.seen(L.Link.side(l, v)) : Ts.Seen}}
      %Ts.seen.bare(L.Link.side(l, v)) : {{Ts.seen(Lo.bare(L.Link.side(m, v))) == _ : Ts.Seen}}
      Equal.cong(L.Side, Ts.Seen, z => Ts.seen(z), Lo.bare(L.Link.side(m, v)), Lo.bare(L.Link.side(l, v)), Equal.trans(L.Side, Lo.bare(L.Link.side(m, v)), Hush.side(Ec.veil(Rn.hush(m), w), v), Lo.bare(L.Link.side(l, v)), Equal.sym(L.Side, Hush.side(Ec.veil(Rn.hush(m), w), v), Lo.bare(L.Link.side(m, v)), c),
        Equal.trans(L.Side, Hush.side(Ec.veil(Rn.hush(m), w), v), Hush.side(Ec.veil(Rn.hush(l), w), v), Lo.bare(L.Link.side(l, v)), Equal.cong(Rn.Hush, L.Side, z => Hush.side(z, v), Ec.veil(Rn.hush(m), w), Ec.veil(Rn.hush(l), w), e), a)))

def others.veil(+d: I.Items(), +l: L.Link, +m: L.Link, +w: L.Who, +e: Veiled(l, m, w)) -> Ta.Others(d, l, m, w):
  Ts.others.same(d, l, m, w, calls.eq(l, m, w, e), W.Three{{{', '.join(f"look.if(L.Who.is_same(w, L.Who.{v}{{}}), l, m, w, L.Who.{v}{{}}, e, veil.other(L.Who.is_same(w, L.Who.{v}{{}}), l, w, L.Who.{v}{{}}, {{==}}), veil.other(L.Who.is_same(w, L.Who.{v}{{}}), m, w, L.Who.{v}{{}}, {{==}}))" for v in WS)}}})

# what the others see, read from it
def of.veil(h: Rn.Hush, w: L.Who) -> Tc.Calm:
  match h w:
''' + ''.join(f"    case Rn.Hush{{{', '.join('_' if x in ('names','calls',w) else x for x in HF)}}} L.Who.{w}{{}}:\n      Tc.Calm{{main, cap, slots, Tr.Tree.none{{}}, {', '.join('R.nothing()' if x==w else f'Rw.of.side({x})' for x in WS)}, places, ask, asked, Nil{{}}}}\n" for w in WS) + f'''
def veil.aside(l: L.Link, w: L.Who) -> {{of.veil(Ec.veil(Rn.hush(l), w), w) == Rw.of.hush(Rn.hush(l), w) : Tc.Calm}}:
  match l w:
''' + ''.join(f"    case L.Link{{{U14}}} L.Who.{w}{{}}:\n      {{==}}\n" for w in WS) + f'''
def quiet.veil(+l: L.Link, +m: L.Link, +w: L.Who, +e: Veiled(l, m, w)) -> R.Quiet(l, m, w):
  Tuple{{(%Rw.hush.aside(m, w) : {{_ == R.aside(Tc.calm(l), w) : Tc.Calm}}; %Rw.hush.aside(l, w) : {{Rw.of.hush(Rn.hush(m), w) == _ : Tc.Calm}};
      %veil.aside(m, w) : {{_ == Rw.of.hush(Rn.hush(l), w) : Tc.Calm}}; %veil.aside(l, w) : {{of.veil(Ec.veil(Rn.hush(m), w), w) == _ : Tc.Calm}};
      Equal.cong(Rn.Hush, Tc.Calm, z => of.veil(z, w), Ec.veil(Rn.hush(m), w), Ec.veil(Rn.hush(l), w), e)), R.older.calls(l, m, calls.eq(l, m, w, e))}}

def own.idle(s: L.Side) -> {{L.Side.is_idle(own(s)) == L.Side.is_idle(s) : Bool}}:
  match s:
''' + ''.join(f"    case L.Side{{{', '.join(['_']*12)}, {a}}}:\n      {{==}}\n" for a in ('False{}, False{}','False{}, True{}','True{}, _')) + f'''
def own.user(s: L.Side) -> {{L.Side.user(own(s)) == L.Side.user(s) : {MU_}}}:
  match s:
    case L.Side{{{U14}}}:
      {{==}}

def own.keys(s: L.Side) -> {{L.Side.keys(own(s)) == L.Side.keys(s) : L.Dict(U32)}}:
  match s:
    case L.Side{{{U14}}}:
      {{==}}

def own.open(s: L.Side) -> {{L.Side.open(own(s)) == L.Side.open(s) : L.Dict(U32)}}:
  match s:
    case L.Side{{{U14}}}:
      {{==}}

'''
for q,ty in (('idle','Bool'),('user',MU_),('keys','L.Dict(U32)'),('open','L.Dict(U32)')):
    fn='L.Side.is_idle' if q=='idle' else 'L.Side.'+q
    t+=f'''def {q}.eq(+l: L.Link, +m: L.Link, +w: L.Who, e: Veiled(l, m, w)) -> {{{fn}(L.Link.side(m, w)) == {fn}(L.Link.side(l, w)) : {ty}}}:
  %own.{q}(L.Link.side(m, w)) : {{_ == {fn}(L.Link.side(l, w)) : {ty}}}
  %own.{q}(L.Link.side(l, w)) : {{{fn}(own(L.Link.side(m, w))) == _ : {ty}}}
  Equal.cong(L.Side, {ty}, z => {fn}(z), own(L.Link.side(m, w)), own(L.Link.side(l, w)), own.eq(l, m, w, e))

'''
GV='Ec.Gave(l, m, w, ks)'
ROW4=lambda l:f'Ta.role4(d, {l}, w, k)'
t+=f'''type Gv is Data:
  Gv{{l: L.Link, m: L.Link, d: I.Items(), w: L.Who, u: Ro.Talk, ks: L.Us()}}

def gave.know(q: Gv) -> Data:
  match q:
    case Gv{{l, m, d, w, u, +ks}}:
      K.P2(Veiled(l, m, w), K.P2(Ev.Every(c => {{Tr.Tree.get(~U32, Ec.cells(m, w), c) == Tb.pick(U32, I.has(ks, c), None{{}}, Tr.Tree.get(~U32, Ec.cells(l, w), c)) : {MU}}}), Ta.Talks(l, d, w, u)))

def gave.goal(q: Gv, +k: U32) -> Data:
  match q:
    case Gv{{+l, +m, +d, +w, +u, +ks}}:
      {{{ROW4('m')} == Rt.with4({ROW4('l')}, Ro.Table.get(~Bo.Item, {CTG('u','ks')}, k)) : Ta.Four}}

def gone.item(b: Bool, a: {MU}, -d: I.Items()) -> {{I.by(U32, Bo.Item, Tb.pick(U32, b, None{{}}, a), n => I.item(d, n)) == Tb.pick(Bo.Item, b, None{{}}, I.by(U32, Bo.Item, a, n => I.item(d, n))) : {IT}}}:
  match b:
    case True{{}}:
      {{==}}
    case False{{}}:
      {{==}}

def gave.got(+l: L.Link, +m: L.Link, +d: I.Items(), +w: L.Who, +u: Ro.Talk, +ks: L.Us(), +k: U32, +c: {{Tr.Tree.get(~U32, Ec.cells(m, w), k) == Tb.pick(U32, I.has(ks, k), None{{}}, Tr.Tree.get(~U32, Ec.cells(l, w), k)) : {MU}}}, +ht: Ta.Talks(l, d, w, u)) -> {{I.role.got(d, m, w, k) == Ro.Table.get(~Bo.Item, {CTG('u','ks')}, k) : {IT}}}:
  %Equal.sym({IT}, Ro.Table.get(~Bo.Item, {CTG('u','ks')}, k), Tb.pick(Bo.Item, I.has(ks, k), None{{}}, Ro.Table.get(~Bo.Item, Ro.Talk.got(u), k)), Op.table.cut(~Bo.Item, ks, Ro.Talk.got(u), k)) : {{I.role.got(d, m, w, k) == _ : {IT}}}
  %Equal.sym({IT}, Ro.Table.get(~Bo.Item, Ro.Talk.got(u), k), I.role.got(d, l, w, k), Rh.got.at(l, d, w, u, ht, k)) : {{I.role.got(d, m, w, k) == Tb.pick(Bo.Item, I.has(ks, k), None{{}}, _) : {IT}}}
  %Equal.sym({MU}, Tr.Tree.get(~U32, Ec.cells(m, w), k), Tb.pick(U32, I.has(ks, k), None{{}}, Tr.Tree.get(~U32, Ec.cells(l, w), k)), c) : {{I.by(U32, Bo.Item, _, n => I.item(d, n)) == Tb.pick(Bo.Item, I.has(ks, k), None{{}}, I.role.got(d, l, w, k)) : {IT}}}
  gone.item(I.has(ks, k), Tr.Tree.get(~U32, Ec.cells(l, w), k), d)

def gave.each(+q: Gv, +h: gave.know(q), +k: U32) -> gave.goal(q, k):
  match q h:
    case Gv{{+l, +m, +d, +w, +u, +ks}} Tuple{{+e, Tuple{{+c, +ht}}}}:
      +ec = {{calls.eq(l, m, w, e) : {{L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}}}}
      Ta.four.eq(I.role.got(d, m, w, k), Ro.Table.get(~Bo.Item, {CTG('u','ks')}, k), I.role.sent(d, m, w, k), I.role.sent(d, l, w, k), I.role.open(d, m, w, k), I.role.open(d, l, w, k), I.role.work(d, m, w, k), I.role.work(d, l, w, k),
        gave.got(l, m, d, w, u, ks, k, Ev.out(j => {{Tr.Tree.get(~U32, Ec.cells(m, w), j) == Tb.pick(U32, I.has(ks, j), None{{}}, Tr.Tree.get(~U32, Ec.cells(l, w), j)) : {MU}}}, c, k), ht),
        Equal.cong(L.Dict(U32), {IT}, z => I.by(U32, Bo.Item, Tr.Tree.get(~U32, z, k), n => I.item(d, n)), L.Side.keys(L.Link.side(m, w)), L.Side.keys(L.Link.side(l, w)), keys.eq(l, m, w, e)),
        (%Equal.sym(L.Dict(U32), L.Side.open(L.Link.side(m, w)), L.Side.open(L.Link.side(l, w)), open.eq(l, m, w, e)) : {{I.by(U32, Ro.Open, Tr.Tree.get(~U32, _, k), c0 => I.by(L.Call, Ro.Open, I.call(m, c0), (+x) => I.opened(L.Call.under(x), I.offer(d, x)))) == I.role.open(d, l, w, k) : {OP}}};
          %Equal.sym(L.Dict(L.Call), L.Link.calls(m), L.Link.calls(l), ec) : {{I.by(U32, Ro.Open, Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, w)), k), c0 => I.by(L.Call, Ro.Open, Tr.Tree.get(~L.Call, _, c0), (+x) => I.opened(L.Call.under(x), I.offer(d, x)))) == I.role.open(d, l, w, k) : {OP}}}; {{==}}),
        Equal.cong(L.Dict(L.Call), {OF}, z => I.by(L.Call, Pa.Offer, Tr.Tree.get(~L.Call, z, k), (+x) => Bool.pick({OF}, I.is_with(L.Call.runs(x), w), I.offer(d, x), None{{}})), L.Link.calls(m), L.Link.calls(l), ec))

# LAW: the talk without these cells
def talks.gave(+l: L.Link, +m: L.Link, +d: I.Items(), +w: L.Who, +u: Ro.Talk, +ks: L.Us(), +g: Ec.Gave(l, m, w, ks), +ht: Ta.Talks(l, d, w, u)) -> Ta.Talks(m, d, w, Sa.with(u, {CTG('u','ks')})):
  match g:
    case Tuple{{+e, Tuple{{+c, _}}}}:
      Rt.having(d, l, m, w, u, {CTG('u','ks')}, Op.once.cut(~Bo.Item, ks, Ro.Talk.got(u), Rh.once.got(u, Rh.talks.once(l, d, w, u, ht))), ht, Ev.in(~Gv, ~gave.know, ~gave.goal, ~gave.each, Gv{{l, m, d, w, u, ks}}, Tuple{{e, Tuple{{c, ht}}}}))

def with.got(u: Ro.Talk) -> {{Sa.with(u, Ro.Talk.got(u)) == u : Ro.Talk}}:
  match u:
    case {T8(**{x:'_' for x in F8})}:
      {{==}}

def evict.hear(u: Ro.Talk, +ks: L.Us(), -main: Bool, -ns: Bo.Names) -> {{Ro.Say.hear(Ro.Say.evict{{ks}}, main, ns, u) == Some{{Ro.Heard{{Sa.with(u, {CTG('u','ks')}), Nil{{}}}}}} : {HE}}}:
  match u:
    case {T8(**{x:'_' for x in F8})}:
      {{==}}

# the command, when there are cells
def evict.heard(ks: L.Us(), +f: R.Fix, +rev: List<&2, L.Put>, +u: Ro.Talk, +cs: Ln.Claims(), +e: {{Ln.heard(f, rev) == Some{{Ro.Heard{{u, cs}}}} : {HE}}}) -> {{Ln.heard(f, L.Puts.evict(ks, rev)) == Some{{Ro.Heard{{Sa.with(u, {CTG('u','ks')}), evicted(ks, cs)}}}} : {HE}}}:
  match ks:
    case Nil{{}}:
      %Equal.sym(Ro.Talk, Sa.with(u, Ro.Talk.got(u)), u, with.got(u)) : {{Ln.heard(f, rev) == Some{{Ro.Heard{{_, cs}}}} : {HE}}}
      e
    case Con{{+k, +r}}:
      Ra.ok.put(f, R.Fix.l0(f), rev, u, cs, L.Put.evict{{Con{{k, r}}}}, Sa.with(u, {CTG('u','Con{k, r}')}), Nil{{}}, e, evict.hear(u, Con{{k, r}}, R.Fix.main(f), R.Fix.ns(f)))

def evicted(ks: L.Us(), cs: Ln.Claims()) -> Ln.Claims():
  match ks:
    case Nil{{}}:
      cs
    case Con{{_, _}}:
      List.append(&2, Ro.Claim, cs, Nil{{}})

def evict.holds(ks: L.Us(), +r: Ro.Run, +cs: Ln.Claims(), h: Ro.Claims.hold(r, cs)) -> Ro.Claims.hold(r, evicted(ks, cs)):
  match ks:
    case Nil{{}}:
      h
    case Con{{_, _}}:
      He.hold.append(r, cs, Nil{{}}, h, Unit{{}})

# LAW: the cells of w that nobody needs are gone
def evict(+f: R.Fix, x: L.Line, x1: Re2.Ok0(f, x), +ho: {{L.Line.is_over(x) == True{{}} : Bool}}) -> Re2.Ok0(f, L.Line.evict(x, {W_})):
  match x x1:
    case L.Line{{+l, +rev, +room, +over}} Tuple{{+u, Tuple{{+cs, Tuple{{+e, Tuple{{hold, Tuple{{tok, Tuple{{+k, Tuple{{+ht, Tuple{{+hr, Tuple{{+aw, +us}}}}}}}}}}}}}}}}}}:
      +ks = {{{KS} : L.Us()}}
      +m = {{{AF} : L.Link}}
      +g = {{Ec.evict(l, {W_}, {M0('over')}, Nil{{}}, 0n, 0n, Re2.holds.fine(f, l, over, k)) : K.P2(St.Fine(m, {M0('over')}, Nil{{}}, 0n, 0n), Ec.Gave(l, m, {W_}, ks))}}
      %Equal.sym(L.Line, L.Evicted.line(Ec.turned(l, {W_}), {W_}, rev, room, over), L.Line{{m, L.Puts.evict(ks, rev), room, over}}, Ec.line.is(Ec.turned(l, {W_}), {W_}, rev, room, over)) : Re2.Ok0(f, _)
      evict.at(f, l, m, rev, room, over, ks, u, cs, e, k, ht, hr, aw, us, ho, g, hold, tok)

def ready.with(over: Bool, +f: R.Fix, +l: L.Link, +m: L.Link, +u: Ro.Talk, +g: Ro.Blocks(), +rev: List<&2, L.Put>, -r2: List<&2, L.Put>, ho: {{over == True{{}} : Bool}}, h: Ln.Ready(f, l, u, over, rev)) -> Ln.Ready(f, m, Sa.with(u, g), over, r2):
  match over:
    case True{{}}:
      %Equal.sym(Ro.Wait, W.wait(Sa.with(u, g)), W.wait(u), Ra.with.wait(u, g)) : So(Ro.Wait.is_over(_, W.open(Sa.with(u, g))))
      %Equal.sym(Ro.Table(Ro.Open), W.open(Sa.with(u, g)), W.open(u), Ra.with.open(u, g)) : So(Ro.Wait.is_over(W.wait(u), _))
      h
    case False{{}}:
      K.ff(Ln.Ready(f, m, Sa.with(u, g), False{{}}, r2), ho)

'''
ea=f'''def evict.at(+f: R.Fix, +l: L.Link, +m: L.Link, +rev: List<&2, L.Put>, +room: Nat, +over: Bool, +ks: L.Us(), +u: Ro.Talk, +cs: Ln.Claims(), +e: {{Ln.heard(f, rev) == Some{{Ro.Heard{{u, cs}}}} : {HE}}}, +k: Re2.Holds(f, l, over), +ht: Ta.Talks(l, {D}, {W_}, u), +hr: Ln.Ready(f, l, u, over, rev), +aw: R.Awake(l, {W_}), +us: {{L.Side.user({SIDE}) == None{{}} : {MU_}}}, +ho: {{over == True{{}} : Bool}},
  g: K.P2(St.Fine(m, {M0('over')}, Nil{{}}, 0n, 0n), Ec.Gave(l, m, {W_}, ks)), hold: Ro.Claims.hold(R.Fix.r(f), cs), tok: Tk.Tokens(R.Fix.r(f), l, {D})) -> Re2.Ok0(f, L.Line{{m, L.Puts.evict(ks, rev), room, over}}):
  match g:
    case Tuple{{+fm, Tuple{{+v, Tuple{{+c, +fw}}}}}}:
      Tuple{{Sa.with(u, {CTG('u','ks')}), Tuple{{evicted(ks, cs), Tuple{{evict.heard(ks, f, rev, u, cs, e), Tuple{{evict.holds(ks, R.Fix.r(f), cs, hold), Tuple{{Ln.tokens.calls(R.Fix.r(f), l, m, {D}, calls.eq(l, m, {W_}, v), tok),
        Tuple{{Re2.holds.of(f, l, m, over, k, over, fm, others.veil({D}, l, m, {W_}, v), fw, quiet.veil(l, m, {W_}, v)), Tuple{{talks.gave(l, m, {D}, {W_}, u, ks, Tuple{{v, Tuple{{c, fw}}}}, ht), Tuple{{ready.with(over, f, l, m, u, {CTG('u','ks')}, rev, L.Puts.evict(ks, rev), ho, hr),
          Tuple{{(%Equal.sym(Bool, L.Side.is_idle(L.Link.side(m, {W_})), L.Side.is_idle({SIDE}), idle.eq(l, m, {W_}, v)) : {{_ == True{{}} : Bool}}; aw), (%Equal.sym({MU_}, L.Side.user(L.Link.side(m, {W_})), L.Side.user({SIDE}), user.eq(l, m, {W_}, v)) : {{_ == None{{}} : {MU_}}}; us)}}}}}}}}}}}}}}}}}}

'''
i=t.index('# LAW: the cells of w that nobody needs are gone'); j=t.index('def ready.with('); blk=t[j:]; t=t[:j]; t=t[:i]+blk+ea+t[i:]
i=t.index('def evicted(ks'); j=t.index('\n\n',i)+2; b=t[i:j]; t=t[:i]+t[j:]; k=t.index('# the command, when there are cells'); t=t[:k]+b+t[k:]
t=t.replace('LL',f"L.Link{{{U14}}}") if False else t
SR=f'L.Side.with_runs({SIDE}, True{{}})'
t+=f'''# The step runs
# -------------

def readied(u: Ro.Talk) -> Ro.Talk:
  match u:
    case {P8()}:
      Ro.Talk{{got, sent, lent, Ro.Wait.none{{}}, open, work, rest, asked}}

def ready.is(u: Ro.Talk, h: So(Ro.Wait.is_over(W.wait(u), W.open(u)))) -> {{Ro.Talk.ready(u) == Some{{Ro.Heard{{readied(u), Nil{{}}}}}} : {HE}}}:
  match u:
    case {P8()}:
      %Equal.sym(Bool, Ro.Wait.is_over(wait, open), True{{}}, h) : {{Bool.pick({HE}, _, Some{{Ro.Heard{{Ro.Talk{{got, sent, lent, Ro.Wait.none{{}}, open, work, rest, asked}}, Nil{{}}}}}}, None{{}}) == Some{{Ro.Heard{{Ro.Talk{{got, sent, lent, Ro.Wait.none{{}}, open, work, rest, asked}}, Nil{{}}}}}} : {HE}}}
      {{==}}

def readied.tab(u: Ro.Talk, -k: U32) -> {{Ta.talk4(readied(u), k) == Ta.talk4(u, k) : Ta.Four}}:
  match u:
    case {T8(**{x:'_' for x in F8})}:
      {{==}}

def readied.once(u: Ro.Talk, h: W.Once(u)) -> W.Once(readied(u)):
  match u:
    case {T8(**{x:'_' for x in F8})}:
      h

def readied.wait(u: Ro.Talk) -> {{W.wait(readied(u)) == Ro.Wait.none{{}} : Ro.Wait}}:
  match u:
    case {T8(**{x:'_' for x in F8})}:
      {{==}}

type Rd is Data:
  Rd{{u: Ro.Talk}}

def rd.know(q: Rd) -> Data:
  Unit

def rd.goal(q: Rd, +k: U32) -> Data:
  match q:
    case Rd{{+u}}:
      {{Ta.talk4(readied(u), k) == Ta.talk4(u, k) : Ta.Four}}

def rd.each(+q: Rd, +h: rd.know(q), +k: U32) -> rd.goal(q, k):
  match q:
    case Rd{{+u}}:
      readied.tab(u, k)

def Rows() -> Data:
  Maybe<&2, List<&2, Ro.Say<L.Body>>>

# l: the link when w starts or not
def Runs(-l: L.Link, -w: L.Who, +b: Bool) -> Data:
  K.P2({{L.Side.runs(L.Link.side(l, w)) == b : Bool}}, K.P2({{L.Side.is_dead(L.Link.side(l, w)) == False{{}} : Bool}}, {{L.Side.user(L.Link.side(l, w)) == None{{}} : {MU_}}}))

# LAW of a start. No row: all that w knows stays. A row: w hears it, and may count on what it says
def Launched(+f: R.Fix, y: L.Launch) -> Type:
  match y:
    case L.Launch{{+l, None{{}}}}:
      Tk.Tokens(R.Fix.r(f), l, {D}) & K.P2(Re2.Holds(f, l, False{{}}), K.P2(Ta.Talks(l, {D}, {W_}, R.Fix.t(f)), K.P2(Ln.Waits(l, {W_}, R.Fix.t(f)), Runs(l, {W_}, False{{}}))))
    case L.Launch{{+l, Some{{+ss}}}}:
      Sigma<Ro.Talk, v => Sigma<Ln.Claims(), cs => {{Ro.Says.hear(Ne.Says.of(~T.Bytes(), ~Nil{{}}, ss, Ln.heap(f)), R.Fix.main(f), R.Fix.ns(f), R.Fix.t(f)) == Some{{Ro.Heard{{v, cs}}}} : {HE}}} & Ro.Claims.hold(R.Fix.r(f), cs) & Tk.Tokens(R.Fix.r(f), l, {D}) &
        K.P2(Re2.Holds(f, l, False{{}}), K.P2(Ta.Talks(l, {D}, {W_}, v), K.P2({{W.wait(v) == Ro.Wait.none{{}} : Ro.Wait}}, Runs(l, {W_}, True{{}}))))>>

def runs.of(s: L.Side) -> {{L.Side.runs(L.Side.with_runs(s, True{{}})) == True{{}} : Bool}}:
  match s:
    case L.Side{{{U14}}}:
      {{==}}

def runs.dead(s: L.Side) -> {{L.Side.is_dead(L.Side.with_runs(s, True{{}})) == L.Side.is_dead(s) : Bool}}:
  match s:
    case L.Side{{{U14}}}:
      {{==}}

def runs.user(s: L.Side) -> {{L.Side.user(L.Side.with_runs(s, True{{}})) == L.Side.user(s) : {MU_}}}:
  match s:
    case L.Side{{{U14}}}:
      {{==}}

def not.is(b: Bool, h: So(Bool.not(b))) -> {{b == False{{}} : Bool}}:
  match b:
    case True{{}}:
      K.ff({{True{{}} == False{{}} : Bool}}, h)
    case False{{}}:
      {{==}}

def run(+f: R.Fix, x: L.Line, x1: Re2.Ok0(f, x), +ho: {{L.Line.is_over(x) == True{{}} : Bool}}) -> Launched(f, L.Line.start.if(True{{}}, x, {W_})):
  match x x1:
    case L.Line{{+l, +rev, _, True{{}}}} Tuple{{+u, Tuple{{+cs, Tuple{{+e, Tuple{{hold, Tuple{{tok, Tuple{{+k, Tuple{{+ht, Tuple{{+hr, Tuple{{+aw, +us}}}}}}}}}}}}}}}}}}:
      +s = {{{SR} : L.Side}}
      +m = {{L.Link.set(l, {W_}, s) : L.Link}}
      +fl = {{Re2.holds.fine(f, l, True{{}}, k) : St.Fine(l, {M0('True{}')}, Nil{{}}, 0n, 0n)}}
      +hd = {{Rc0.dead.no({SIDE}, aw) : So(Bool.not(L.Side.is_dead({SIDE})))}}
      +es = {{Rw.side.set(l, {W_}, s) : {{L.Link.side(m, {W_}) == s : L.Side}}}}
      Tuple{{readied(u), Tuple{{List.append(&2, Ro.Claim, cs, Nil{{}}), Tuple{{He.ready(L.Puts.says(rev, Nil{{}}), R.Fix.main(f), R.Fix.ns(f), Ln.heap(f), R.Fix.t(f), u, cs, readied(u), e, ready.is(u, hr)), Tuple{{He.hold.append(R.Fix.r(f), cs, Nil{{}}, hold, Unit{{}}), Tuple{{Ln.tokens.calls(R.Fix.r(f), l, m, {D}, At.set.calls(l, {W_}, s), tok),
        Tuple{{Re2.holds.of(f, l, m, True{{}}, k, False{{}}, Tuple{{Tr0.to_run(l, {D}, {G}, {W_}, Nil{{}}, Nil{{}}, Nil{{}}, Nil{{}}, Nil{{}}, Nil{{}}, I.Due{{None{{}}, None{{}}}}, Fr.fine.spots(l, {M0('True{}')}, Nil{{}}, 0n, 0n, fl), hd), Re2.rest.side(l, {W_}, s, Re.Held{{R.Fix.h(f), Nil{{}}}}, 0n, 0n, Re2.runs.kept({SIDE}), z => Re2.runs.fits({SIDE}, z), Fr.fine.rest(l, {M0('True{}')}, Nil{{}}, 0n, 0n, fl))}},
            Ts.others.set({D}, l, {W_}, s), Re2.shapes.set(l, {W_}, s), R.quiet.set(l, {W_}, s)),
          Tuple{{Ln.talks.same(l, m, {D}, {W_}, readied(u), u, ht, Ev.in(~Rd, ~rd.know, ~rd.goal, ~rd.each, Rd{{u}}, Unit{{}}), z => readied.once(u, z), At.set.calls(l, {W_}, s), Equal.trans(Ts.Seen, Ts.seen(L.Link.side(m, {W_})), Ts.seen(s), Ts.seen({SIDE}), Equal.cong(L.Side, Ts.Seen, z => Ts.seen(z), L.Link.side(m, {W_}), s, es), Re2.runs.seen({SIDE}))),
            Tuple{{readied.wait(u), Tuple{{(%Equal.sym(L.Side, L.Link.side(m, {W_}), s, es) : {{L.Side.runs(_) == True{{}} : Bool}}; runs.of({SIDE})), Tuple{{(%Equal.sym(L.Side, L.Link.side(m, {W_}), s, es) : {{L.Side.is_dead(_) == False{{}} : Bool}}; %Equal.sym(Bool, L.Side.is_dead(s), L.Side.is_dead({SIDE}), runs.dead({SIDE})) : {{_ == False{{}} : Bool}}; not.is(L.Side.is_dead({SIDE}), hd)),
              (%Equal.sym(L.Side, L.Link.side(m, {W_}), s, es) : {{L.Side.user(_) == None{{}} : {MU_}}}; %Equal.sym({MU_}, L.Side.user(s), L.Side.user({SIDE}), runs.user({SIDE})) : {{_ == None{{}} : {MU_}}}; us)}}}}}}}}}}}}}}}}}}}}
    case L.Line{{+l, +rev, _, False{{}}}} _:
      K.ff(Launched(f, L.Launch{{L.Link.set(l, {W_}, L.Side.with_runs(L.Link.side(l, {W_}), True{{}})), Some{{L.Puts.says(rev, Nil{{}})}}}}), ho)

def wait(+f: R.Fix, x: L.Line, x1: Re2.Ok0(f, x), +ho: {{L.Line.is_over(x) == False{{}} : Bool}}) -> Launched(f, L.Line.start.if(False{{}}, x, {W_})):
  match x x1:
    case L.Line{{+l, +rev, _, True{{}}}} _:
      K.ft(Launched(f, L.Launch{{l, None{{}}}}), ho)
    case L.Line{{+l, +rev, _, False{{}}}} Tuple{{+u, Tuple{{_, Tuple{{_, Tuple{{_, Tuple{{tok, Tuple{{+k, Tuple{{+ht, Tuple{{Tuple{{_, Tuple{{+eu, +hq}}}}, Tuple{{+aw, +us}}}}}}}}}}}}}}}}}}:
      Tuple{{tok, Tuple{{k, Tuple{{(%eu : Ta.Talks(l, {D}, {W_}, _); ht), Tuple{{(%eu : Ln.Waits(l, {W_}, _); hq), Tuple{{not.is(L.Side.runs({SIDE}), Su.runs.no({SIDE}, aw)), Tuple{{not.is(L.Side.is_dead({SIDE}), Rc0.dead.no({SIDE}, aw)), us}}}}}}}}}}}}

def over.evict(x: L.Line, -w: L.Who) -> {{L.Line.is_over(L.Line.evict(x, w)) == L.Line.is_over(x) : Bool}}:
  match x:
    case L.Line{{+l, _, _, +o}}:
      over.line(L.Evicted.all(L.Side.drops(L.Link.side(l, w)), w, L.Evicted{{L.Link.set(l, w, L.Side.with_drops(L.Link.side(l, w), Nil{{}})), L.Side.view(L.Link.side(l, w)), Nil{{}}, L.Link.cap(l), Nil{{}}}}), o)

def start(+x: L.Line, +f: R.Fix, b: Bool, +e: {{L.Line.is_over(x) == b : Bool}}, x1: Re2.Ok0(f, x)) -> Launched(f, L.Line.start.if(b, L.Line.last(b, x, {W_}), {W_})):
  match b:
    case True{{}}:
      run(f, L.Line.evict(x, {W_}), evict(f, x, x1, e), Equal.trans(Bool, L.Line.is_over(L.Line.evict(x, {W_})), L.Line.is_over(x), True{{}}, over.evict(x, {W_}), e))
    case False{{}}:
      wait(f, x, x1, e)

# LAW: a role that can start hears a right row, or nothing changes for it
def launch(+f: R.Fix, +l: L.Link, +e0: {{R.Fix.l0(f) == l : L.Link}}, +fl: St.Fine(l, Rw.base(f), Nil{{}}, 0n, 0n), hb: Bl.Blocks(l, R.mean(f)), ha: R.Awake(l, {W_}), ht: Ta.Talks(l, {D}, {W_}, R.Fix.t(f)), hq: Ln.Waits(l, {W_}, R.Fix.t(f)), +hu: Ln.Speaks(f, L.Side.user({SIDE})), +hw: {NW}, +hm: Ca.Mains(f), tk: Tk.Tokens(R.Fix.r(f), l, {D})) -> Launched(f, L.Link.launch.if(True{{}}, l, {W_})):
  +x = {{L.Link.line({W_}, L.Line{{l, Nil{{}}, L.Link.cap(l), L.Wait.is_none(L.Side.wait({SIDE}))}}) : L.Line}}
  start(x, f, L.Line.is_over(x), {{==}}, Re2.line(f, l, L.Link.cap(l), e0, fl, hb, ha, ht, hq, hu, hw, hm, tk))
'''
t=t.replace("def over.evict(",'''def over.line(x: L.Evicted, -o: Bool, -w: L.Who, -rev: List<&2, L.Put>, -room: Nat) -> {L.Line.is_over(L.Evicted.line(x, w, rev, room, o)) == o : Bool}:
  match x:
    case L.Evicted{_, _, _, _, _}:
      {==}

def over.evict(''',1).replace("over.evict(x: L.Line, -w: L.Who)","over.evict(x: L.Line, +w: L.Who)").replace("case L.Line{+l, _, _, +o}:\n      over.line(","case L.Line{+l, rev, room, +o}:\n      over.line(").replace("L.Link.cap(l), Nil{}}), o)","L.Link.cap(l), Nil{}}), o, w, rev, room)")
# the impossible cases of veil.other
for w in WS:
    g=[f+'0' for f in ('m','c','s','n','sh','ca','a1','a2','a3','pl','as','ad','lo','go')]
    old=f"    case False{{}} L.Link{{{U14}}} L.Who.{w}{{}} L.Who.{w}{{}}:\n      "
    i=t.index(old); j=t.index('\n',i+len(old)); lk='L.Link{'+', '.join(g)+'}'
    t=t[:i]+f"    case False{{}} L.Link{{{', '.join('+'+x for x in g)}}} L.Who.{w}{{}} L.Who.{w}{{}}:\n      K.ft({{Hush.side(Ec.veil(Rn.hush({lk}), L.Who.{w}{{}}), L.Who.{w}{{}}) == Lo.bare(L.Link.side({lk}, L.Who.{w}{{}})) : L.Side}}, e)"+t[j:]
t=t.replace('import ./rows.bend as R\n','import ./rows.bend as R\nimport ./line.bend as Ln\n').replace('import ./row_cancel.bend as Ca\n','import ./row_cut.bend as Rc0\nimport ./row_cancel.bend as Ca\n')
open(B0+'row_go.bend','w').write(t)
