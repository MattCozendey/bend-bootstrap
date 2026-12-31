# The outside is done with a call
# ===============================
#
# LAW local, LAW value: the talk loses the offer, and Link.ended takes the call from the outside.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/target.bend as T
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./opens.bend as Op
import ./supply.bend as Su
import ./atoms.bend as At
import ./tables.bend as Tb
import ./traces.bend as Tc
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./stops.bend as St
import ./release_run.bend as Rn
import ./blocks.bend as Bl
import ./tokens.bend as Tk
import ./talks.bend as Ta
import ./talk_steps.bend as Ts
import ./talk_says.bend as Sa
import ./rows.bend as R
import ./row_start.bend as Rw
import ./row_cut.bend as Rc
import ./line.bend as Ln
import ./arrive.bend as Ar
import ./block_link.bend as Bk
import ./wide.bend as Wi
import ./born.bend as Bn
import ./aside.bend as As
import ./room.bend as Rm
import ./rekey.bend as Rk
import ./says_law.bend as Sl
import ./step.bend as Sp
import ../../../../Shared/proofs/tree.bend as Tp
import ./lag.bend as La
import ./lag_key.bend as Lk
import ./unkey.bend as Uk
import ./says_block.bend as Sb
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/taut.bend as Tt
import ../../partner.bend as Pa
import ./keys.bend as Ks
import ./gets.bend as Ge
import ./direct.bend as Dc
import ./sees.bend as Se
import ./sees_value.bend as Sv
import ./talk_value.bend as Tv
import ./talk_over.bend as To
import ./talk_rows.bend as Rt
import ./free.bend as Fr
import ./close.bend as Cs
import ./over.bend as Ov
import ./ends.bend as Es
import ./ended.bend as Ed
import ./evict.bend as Ec
import ./says_evict.bend as Sv0
import ./call_over.bend as Co
import ./rest_use.bend as Us
import ./call_token.bend as Ct
import ./opens.bend as Os

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# The outside waits for nothing by its name
# -----------------------------------------

type Aq is Data:
  Aq{l: L.Link, d: I.Items(), g: I.Ranks()}

def alone.know(q: Aq) -> Data:
  match q:
    case Aq{l, d, g}:
      Wi.Spots(l, d, g, Sp.none())

def alone.goal(q: Aq, +k: U32) -> Data:
  match q:
    case Aq{l, _, _}:
      {I.has(I.Wait.names(L.Side.wait(L.Link.side(l, L.Who.out{}))), k) == False{} : Bool}

def alone.each(+q: Aq, +h: alone.know(q), +k: U32) -> alone.goal(q, k):
  match q:
    case Aq{+l, +d, +g}:
      To.no.is(I.has(I.Wait.names(L.Side.wait(L.Link.side(l, L.Who.out{}))), k), Ge.alone(l, d, g, Sp.none(), h, L.Who.one{}, k, 0, 0))

def or.last(a: Bool, -b: Bool, h: So(b)) -> So(a || b):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def quiet(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +s: Wi.Spots(l, d, g, Sp.none())) -> Co.Quiet(l, L.Who.out{}):
  +ns = {I.Wait.names(L.Side.wait(L.Link.side(l, L.Who.out{}))) : L.Us()}
  %Equal.sym(L.Us(), ns, Nil{}, Cs.nil.of(ns, Ev.in(~Aq, ~alone.know, ~alone.goal, ~alone.each, Aq{l, d, g}, s))) : So(I.s.runs(l, L.Who.out{}) || Bool.not(L.Us.are(_)))
  or.last(I.s.runs(l, L.Who.out{}), Bool.not(L.Us.are(Nil{})), {==})

# The offer
# ---------

def Open.t(o: Ro.Open) -> Pa.Offer:
  match o:
    case Ro.Open{_, t}:
      t

def opened.is(p: Maybe<&2, U32>, m: Maybe<&2, Pa.Offer>, -x: Ro.Open, h: {I.opened(p, m) == Some{x} : Maybe<&2, Ro.Open>}) -> {m == Some{Open.t(x)} : Maybe<&2, Pa.Offer>}:
  match m:
    case Some{+o}:
      %K.some.inj(Ro.Open, Ro.Open{p, o}, x, h) : {Some{o} == Some{Open.t(_)} : Maybe<&2, Pa.Offer>}
      {==}
    case None{}:
      K.none.some(Ro.Open, {None{} == Some{Open.t(x)} : Maybe<&2, Pa.Offer>}, x, h)

# its node, its root, and what it says
def Had(-l: L.Link, -d: I.Items(), -c: U32, -o: Pa.Offer) -> Type:
  Sigma<U32, n => Sigma<Maybe<&2, U32>, r => K.P2({Tc.has(l, c) == Some{Tc.Has{n, L.Who.out{}, r}} : Maybe<&2, Tc.Has>}, {Ro.Item.offer(I.item(d, n)) == Some{o} : Maybe<&2, Pa.Offer>})>>

def had.at(m: Maybe<&2, Tc.Has>, +l: L.Link, +d: I.Items(), -c: U32, -x: Ro.Open, e: {Tc.has(l, c) == m : Maybe<&2, Tc.Has>}, h: {I.by(Tc.Has, Ro.Open, m, z => Se.see.out(d, l, z)) == Some{x} : Maybe<&2, Ro.Open>}) -> Had(l, d, c, Open.t(x)):
  match m:
    case Some{Tc.Has{+n, L.Who.out{}, +r}}:
      Tuple{n, Tuple{r, Tuple{e, opened.is(Se.see.ticket(l, r), Ro.Item.offer(I.item(d, n)), x, h)}}}
    case Some{Tc.Has{_, L.Who.one{}, _}}:
      K.none.some(Ro.Open, Had(l, d, c, Open.t(x)), x, h)
    case Some{Tc.Has{_, L.Who.two{}, _}}:
      K.none.some(Ro.Open, Had(l, d, c, Open.t(x)), x, h)
    case None{}:
      K.none.some(Ro.Open, Had(l, d, c, Open.t(x)), x, h)

def open.is(+l: L.Link, +d: I.Items(), +t: Ro.Talk, +c: U32, h: Sl.Talks(l, d, t)) -> {Ro.Table.get(~Ro.Open, W.open(t), c) == I.out.open(d, l, c) : Maybe<&2, Ro.Open>}:
  match h:
    case Tuple{+a, _}:
      Equal.cong(Ta.Four, Maybe<&2, Ro.Open>, z => Ta.Four.open(z), Ta.talk4(t, c), Ta.out4(d, l, c), Ev.out(j => {Ta.talk4(t, j) == Ta.out4(d, l, j) : Ta.Four}, a, c))

def had(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +s: Wi.Spots(l, d, g, Sp.none()), +t: Ro.Talk, +c: U32, -x: Ro.Open, ht: Sl.Talks(l, d, t), h: {Ro.Table.get(~Ro.Open, W.open(t), c) == Some{x} : Maybe<&2, Ro.Open>}) -> Had(l, d, c, Open.t(x)):
  had.at(Tc.has(l, c), l, d, c, x, {==}, Equal.trans(Maybe<&2, Ro.Open>, I.by(Tc.Has, Ro.Open, Tc.has(l, c), z => Se.see.out(d, l, z)), I.out.open(d, l, c), Some{x}, Equal.sym(Maybe<&2, Ro.Open>, I.out.open(d, l, c), I.by(Tc.Has, Ro.Open, Tc.has(l, c), z => Se.see.out(d, l, z)), Se.out.open(l, d, g, Sp.none(), s, c)),
    (%open.is(l, d, t, c, ht) : {_ == Some{x} : Maybe<&2, Ro.Open>}; h)))

# What the outside sees
# ---------------------

def so.yes(a: Bool) -> So(Tt.so(a, True{})):
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def under.part(m: Maybe<&2, L.Call>, +c: U32) -> So(Tt.so(I.there(L.Call, m, x => I.is_at(L.Call.under(x), c)), I.there(L.Call, m, x => Maybe.is_some(&2, U32, L.Call.under(x))))):
  match m:
    case Some{L.Call{_, _, _, Some{+k}, _, _, _, _, _, _}}:
      so.yes(U32.is_eq(k, c))
    case Some{L.Call{_, _, _, None{}, _, _, _, _, _, _}}:
      {==}
    case None{}:
      {==}

# a call of the outside is no part of c
def not.cut(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +cut: L.Us(), +c: U32, +k: U32, +i: U32, +s: Wi.Spots(l, d, g, Sp.none()), +hp: Se.Parts(l, cut, c), +hi: {Se.tick(l, L.Who.out{}, k) == Some{i} : Maybe<&2, U32>}) -> {I.has(cut, i) == False{} : Bool}:
  +v = {L.Who.out{} : L.Who}
  Equal.trans(Bool, I.has(cut, i), Se.is_part(Tc.opn(l, i), c), False{}, Ev.out(j => {I.has(cut, j) == Se.is_part(Tc.opn(l, j), c) : Bool}, hp, i),
    To.no.is(Se.is_part(Tc.opn(l, i), c), Tt.by(9n, [Tt.F.so{Tt.F.v{0n}, Tt.F.and{Tt.F.v{1n}, Tt.F.v{2n}}}, Tt.F.so{Tt.F.v{3n}, Tt.F.and{Tt.F.v{1n}, Tt.F.and{Tt.F.v{4n}, Tt.F.v{5n}}}}, Tt.F.v{3n}, Tt.F.so{Tt.F.v{4n}, Tt.F.and{Tt.F.v{6n}, Tt.F.and{Tt.F.not{Tt.F.v{7n}}, Tt.F.v{8n}}}}, Tt.F.so{Tt.F.v{2n}, Tt.F.v{7n}}], Tt.F.not{Tt.F.v{0n}},
      [Se.is_part(Tc.opn(l, i), c), I.c.open(l, i), I.c.under(l, i, c), I.s.open(l, v, k, i), I.c.from(l, i, v), I.c.ticket(l, i, k), Bool.not(L.Link.main(l)), I.c.is_part(l, i), Bool.not(I.c.is_rooted(l, i))],
      Tuple{To.part.under(I.call(l, i), c), Tuple{Ge.names(l, d, g, Sp.none(), s, v, i, k, 0), Tuple{Ec.is.at(Se.tick(l, v, k), i, hi), Tuple{Ge.top(l, d, g, Sp.none(), s, v, i, k, 0), Tuple{under.part(I.call(l, i), c), Unit{}}}}}}, Unit{}, {==})))

def cut.none(a: Maybe<&2, U32>, -A: Data, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +cut: L.Us(), +c: U32, +k: U32, +s: Wi.Spots(l, d, g, Sp.none()), +hp: Se.Parts(l, cut, c), +ea: {Se.tick(l, L.Who.out{}, k) == a : Maybe<&2, U32>}, -f: Tc.Opn -> Maybe<&2, A>) -> {Se.cut.at(A, a, l, cut, f) == Se.by.tick(A, a, l, f) : Maybe<&2, A>}:
  match a:
    case None{}:
      {==}
    case Some{+i}:
      %Equal.sym(Bool, I.has(cut, i), False{}, not.cut(l, d, g, cut, c, k, i, s, hp, ea)) : {Tb.pick(A, _, None{}, Se.of.call(A, l, i, f)) == Se.of.call(A, l, i, f) : Maybe<&2, A>}
      {==}

def end4(q: Ta.Four, b: Bool) -> Ta.Four:
  match q:
    case Ta.Four{g, s, o, w}:
      Ta.Four{g, s, Tb.pick(Ro.Open, b, None{}, o), w}

type Oe is Data:
  Oe{l: L.Link, m: L.Link, d: I.Items(), g: I.Ranks(), cut: L.Us(), c: U32, t: Ro.Talk}

def out.know(q: Oe) -> Data:
  match q:
    case Oe{+l, +m, +d, +g, +cut, +c, +t}:
      K.P2(Wi.Spots(l, d, g, Sp.none()), K.P2(Wi.Spots(m, d, g, Sp.none()), K.P2(Se.Parts(l, cut, c), K.P2(Tv.Turned(l, m, cut, [c]), Ev.Every(k => {Ta.talk4(t, k) == Ta.out4(d, l, k) : Ta.Four})))))

def out.goal(q: Oe, +k: U32) -> Data:
  match q:
    case Oe{_, m, d, _, _, +c, +t}:
      {Ta.talk4(Sa.ended(t, c, Ro.Talk.got(t)), k) == Ta.out4(d, m, k) : Ta.Four}

def out4(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +cut: L.Us(), +c: U32, +k: U32, +s: Wi.Spots(l, d, g, Sp.none()), +z: Wi.Spots(m, d, g, Sp.none()), +hp: Se.Parts(l, cut, c), +t: Tv.Turned(l, m, cut, [c])) -> {Ta.out4(d, m, k) == end4(Ta.out4(d, l, k), U32.is_eq(c, k)) : Ta.Four}:
  +v = {L.Who.out{} : L.Who}
  +e = {Tv.side.turn(l, m, cut, [c], v, t) : {Tc.calm.side(L.Link.side(m, v)) == Tc.calm.side(L.Link.side(l, v)) : Tc.CalmSide}}
  +u = {Tv.turned(l, m, cut, [c], t) : Sv.Turns(l, m, cut, [c])}
  Ta.four.eq(I.out.got(d, m, k), I.out.got(d, l, k), I.out.sent(d, m, k), I.out.sent(d, l, k), I.out.open(d, m, k), Tb.pick(Ro.Open, U32.is_eq(c, k), None{}, I.out.open(d, l, k)), I.out.work(d, m, k), I.out.work(d, l, k), Ta.sent.calm(d, l, m, v, k, e), Ta.got.calm(d, l, m, v, k, e),
    (%Co.or.no(U32.is_eq(c, k)) : {I.out.open(d, m, k) == Tb.pick(Ro.Open, _, None{}, I.out.open(d, l, k)) : Maybe<&2, Ro.Open>}; Sv.out.open.turn(l, m, d, g, Sp.none(), Sp.none(), s, z, cut, [c], u, k)),
    Equal.trans(Maybe<&2, Pa.Offer>, I.out.work(d, m, k), Se.cut.at(Pa.Offer, Se.tick(l, v, k), l, cut, y => Se.see.offer(d, y)), I.out.work(d, l, k), Sv.out.work.turn(l, m, d, g, Sp.none(), Sp.none(), s, z, cut, [c], u, k),
      Equal.trans(Maybe<&2, Pa.Offer>, Se.cut.at(Pa.Offer, Se.tick(l, v, k), l, cut, y => Se.see.offer(d, y)), Se.by.tick(Pa.Offer, Se.tick(l, v, k), l, y => Se.see.offer(d, y)), I.out.work(d, l, k), cut.none(Se.tick(l, v, k), Pa.Offer, l, d, g, cut, c, k, s, hp, {==}, y => Se.see.offer(d, y)),
        Equal.sym(Maybe<&2, Pa.Offer>, I.out.work(d, l, k), Se.by.tick(Pa.Offer, Se.tick(l, v, k), l, y => Se.see.offer(d, y)), Se.out.work(l, d, g, Sp.none(), s, k)))))

def end4.is(t: Ro.Talk, +c: U32, +k: U32) -> {Ta.talk4(Sa.ended(t, c, Ro.Talk.got(t)), k) == end4(Ta.talk4(t, k), U32.is_eq(c, k)) : Ta.Four}:
  %Equal.sym(Ta.Four, Ta.talk4(Sa.ended(t, c, Ro.Talk.got(t)), k), Rt.ended4(Ta.talk4(t, k), Ro.Table.get(~Bo.Item, Ro.Talk.got(t), k), U32.is_eq(c, k)), Rt.ended.tab(t, c, Ro.Talk.got(t), k)) : {_ == end4(Ta.talk4(t, k), U32.is_eq(c, k)) : Ta.Four}
  {==}

def out.each(+q: Oe, +h: out.know(q), +k: U32) -> out.goal(q, k):
  match q h:
    case Oe{+l, +m, +d, +g, +cut, +c, +t} Tuple{+s, Tuple{+z, Tuple{+hp, Tuple{+tt, +ht}}}}:
      %Equal.sym(Ta.Four, Ta.out4(d, m, k), end4(Ta.out4(d, l, k), U32.is_eq(c, k)), out4(l, m, d, g, cut, c, k, s, z, hp, tt)) : {Ta.talk4(Sa.ended(t, c, Ro.Talk.got(t)), k) == _ : Ta.Four}
      %Ev.out(j => {Ta.talk4(t, j) == Ta.out4(d, l, j) : Ta.Four}, ht, k) : {Ta.talk4(Sa.ended(t, c, Ro.Talk.got(t)), k) == end4(_, U32.is_eq(c, k)) : Ta.Four}
      end4.is(t, c, k)

def talks(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +cut: L.Us(), +c: U32, +t: Ro.Talk, +s: Wi.Spots(l, d, g, Sp.none()), +z: Wi.Spots(m, d, g, Sp.none()), +hp: Se.Parts(l, cut, c), +tt: Tv.Turned(l, m, cut, [c]), h: Sl.Talks(l, d, t)) -> Sl.Talks(m, d, Sa.ended(t, c, Ro.Talk.got(t))):
  match h:
    case Tuple{+a, +o}:
      Tuple{Ev.in(~Oe, ~out.know, ~out.goal, ~out.each, Oe{l, m, d, g, cut, c, t}, Tuple{s, Tuple{z, Tuple{hp, Tuple{tt, a}}}}), Rt.ended.once(t, c, Ro.Talk.got(t), Sb.once.got(t, o), o)}

# The step
# --------

def like(t: Ro.Talk, -c: U32, -g: Ro.Blocks()) -> As.Like(t, Sa.ended(t, c, g)):
  match t:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      Tuple{{==}, Tuple{{==}, {==}}}

def beside.of(-d: I.Items(), +l: L.Link, +m: L.Link, o: Ta.Others(d, l, m, L.Who.out{}), n: As.Near(l, m), e: Ev.Every(k => Sl.Older.at(l, m, k))) -> Sl.Beside(d, l, d, m):
  match o:
    case W.Three{a, b, _}:
      Tuple{As.roles(l, m, n), Tuple{a, Tuple{b, e}}}

# all but the tokens
def Rest(+y: R.Fix, +a: Ro.Talk, +u: Ro.Talk, +m: L.Link) -> Data:
  K.P2(K.P2(Sl.Stands(Sp.moved(y, u, m, R.Fix.names(y), R.Fix.b(y), R.Fix.d(y), R.Fix.h(y), R.Fix.a(y))), Sl.Words(Sp.moved(y, u, m, R.Fix.names(y), R.Fix.b(y), R.Fix.d(y), R.Fix.h(y), R.Fix.a(y)), a)), Sl.Beside(R.Fix.d(y), R.Fix.l0(y), R.Fix.d(y), m))

def rest(+r: Ro.Run, +main: Bool, +t: Ro.Talk, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +a: Ro.Talk, +c: U32, +ans: L.Answer, +n: U32, +s: Maybe<&2, U32>,
  +hc: {Tc.has(l, c) == Some{Tc.Has{n, L.Who.out{}, s}} : Maybe<&2, Tc.Has>}, ga: Ed.Good(ans, d, l), +st: Sl.Stands(As.at(r, main, t, l, d, g, h, o, ns, names, b)), wd: Sl.Words(As.at(r, main, t, l, d, g, h, o, ns, names, b), a)) ->
  K.P2(Rest(As.at(r, main, t, l, d, g, h, o, ns, names, b), a, Sa.ended(t, c, Ro.Talk.got(t)), L.Link.ended(l, c, ans)), Tv.Turned(l, L.Link.ended(l, c, ans), Co.cut.of(I.call(l, c)), [c])):
  match st:
    case Tuple{+f, Tuple{+hb, Tuple{+hp, Tuple{+ht, +ha}}}}:
      +m = {L.Link.ended(l, c, ans) : L.Link}
      +cut = {Co.cut.of(I.call(l, c)) : L.Us()}
      +q = {Sv0.q0(d, g, h) : St.Mid}
      +x = {Co.over.at(I.call(l, c), l, d, g, h, c, ans, n, L.Who.out{}, s, {==}, hc, quiet(l, d, g, Sp.spots(l, d, g, h, f)), ga, f) : Co.Over(l, d, g, h, c, ans, I.call(l, c))}
      +fm = {Fr.thens.fine(Ed.valued(ans), l, m, q, Nil{}, 0n, 0n, cut, [c], x) : Sp.Stood(m, d, g, h)}
      +tt = {Co.turned.of(ans, l, m, cut, c, Fr.thens.turn(Ed.valued(ans), l, m, q, Nil{}, 0n, 0n, cut, [c], x)) : Tv.Turned(l, m, cut, [c])}
      +sl = {Sp.spots(l, d, g, h, f) : Wi.Spots(l, d, g, Sp.none())}
      +sm = {Sp.spots(m, d, g, h, fm) : Wi.Spots(m, d, g, Sp.none())}
      +pt = {Co.parts.of(I.call(l, c), l, d, g, h, c, {==}, Tc.Has{n, L.Who.out{}, s}, hc, f) : Se.Parts(l, cut, c)}
      +ec = {Co.calm.of(l, m, cut, [c], tt) : {Tc.calm(m) == Tc.calm(l) : Tc.Calm}}
      Tuple{Tuple{Tuple{Tuple{fm, Tuple{Rk.blocks(l, m, Bl.Mean{d, b, o, ns}, Co.bones(l, m, ec), hb), Tuple{hp, Tuple{talks(l, m, d, g, cut, c, t, sl, sm, pt, tt, ht), Co.awake(l, m, L.Who.out{}, Tv.side.turn(l, m, cut, [c], L.Who.out{}, tt), ha)}}}},
            As.words(r, main, t, l, d, g, h, o, ns, names, b, a, Sa.ended(t, c, Ro.Talk.got(t)), m, d, h, o, names, b, As.calm(l, m, ec), like(t, c, Ro.Talk.got(t)), As.word.self(L.Side.user(L.Link.side(l, L.Who.one{})), b), wd)},
          beside.of(d, l, m, Tv.others.over(d, l, m, g, Sp.none(), Sp.none(), cut, c, n, L.Who.out{}, s, Tuple{sl, Tuple{sm, Tuple{pt, Tuple{hc, tt}}}}), As.calm(l, m, ec), As.older.few(l, m, Co.older(l, m, cut, [c], tt)))}, tt}

def rest.to(+y: R.Fix, +a: Ro.Talk, +u: Ro.Talk, +m: L.Link, tk: Tk.Tokens(R.Fix.r(y), m, R.Fix.d(y)), z: Rest(y, a, u, m)) -> Sp.To(y, a, u, m, R.Fix.names(y), R.Fix.b(y)):
  match z:
    case Tuple{x, w}:
      Tuple{R.Fix.d(y), Tuple{R.Fix.h(y), Tuple{R.Fix.a(y), Tuple{Tuple{tk, x}, w}}}}

def stands.had(+r: Ro.Run, +main: Bool, +t: Ro.Talk, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +c: U32, -x: Ro.Open, e: {Ro.Table.get(~Ro.Open, W.open(t), c) == Some{x} : Maybe<&2, Ro.Open>}, st: Sl.Stands(As.at(r, main, t, l, d, g, h, o, ns, names, b))) ->
  (Had(l, d, c, Open.t(x)) & Sp.Stood(l, d, g, h)):
  match st:
    case Tuple{+f, Tuple{_, Tuple{_, Tuple{ht, _}}}}:
      Tuple{had(l, d, g, Sp.spots(l, d, g, h, f), t, c, x, ht, e), f}

def local.at(+r: Ro.Run, +main: Bool, +t: Ro.Talk, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +a: Ro.Talk, +c: U32, -x: Ro.Open, k: (Had(l, d, c, Open.t(x)) & Sp.Stood(l, d, g, h)), y: Sp.Here(As.at(r, main, t, l, d, g, h, o, ns, names, b), a)) ->
  Sp.To(As.at(r, main, t, l, d, g, h, o, ns, names, b), a, Sa.ended(t, c, Ro.Talk.got(t)), L.Link.ended(l, c, L.Answer.local{}), names, b):
  match k y:
    case Tuple{Tuple{+n, Tuple{+s, Tuple{+hc, _}}}, +f} Tuple{tk, Tuple{+st, wd}}:
      +y0 = {As.at(r, main, t, l, d, g, h, o, ns, names, b) : R.Fix}
      +m = {L.Link.ended(l, c, L.Answer.local{}) : L.Link}
      +cut = {Co.cut.of(I.call(l, c)) : L.Us()}
      +x0 = {Co.over.at(I.call(l, c), l, d, g, h, c, L.Answer.local{}, n, L.Who.out{}, s, {==}, hc, quiet(l, d, g, Sp.spots(l, d, g, h, f)), Unit{}, f) : Co.Over(l, d, g, h, c, L.Answer.local{}, I.call(l, c))}
      rest.to(y0, a, Sa.ended(t, c, Ro.Talk.got(t)), m, Tk.turn(r, l, m, d, cut, [c], Fr.then.turn(l, m, Sv0.q0(d, g, h), Nil{}, 0n, 0n, cut, [c], x0), tk),
        K.p2.fst(Rest(y0, a, Sa.ended(t, c, Ro.Talk.got(t)), m), Tv.Turned(l, m, cut, [c]), rest(r, main, t, l, d, g, h, o, ns, names, b, a, c, L.Answer.local{}, n, s, hc, Unit{}, st, wd)))

# LAW: the outside does not run the call
def local(+r: Ro.Run, +main: Bool, +t: Ro.Talk, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +a: Ro.Talk, +c: U32, -x: Ro.Open, e: {Ro.Table.get(~Ro.Open, W.open(t), c) == Some{x} : Maybe<&2, Ro.Open>}, y: Sp.Here(As.at(r, main, t, l, d, g, h, o, ns, names, b), a)) ->
  Sp.To(As.at(r, main, t, l, d, g, h, o, ns, names, b), a, Sa.ended(t, c, Ro.Talk.got(t)), L.Link.ended(l, c, L.Answer.local{}), names, b):
  match y:
    case Tuple{tk, Tuple{+st, wd}}:
      local.at(r, main, t, l, d, g, h, o, ns, names, b, a, c, x, stands.had(r, main, t, l, d, g, h, o, ns, names, b, c, x, e, st), Tuple{tk, Tuple{st, wd}})

def value.at(+r: Ro.Run, +main: Bool, +t: Ro.Talk, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +a: Ro.Talk, +c: U32, +x: Ro.Open, +n1: U32, +v: Fl.Val, +ga: K.P2(So(I.d.value(d, n1)), So(I.l.node(l, n1))), +ev: {Ro.Item.value(I.item(d, n1)) == Some{v} : Maybe<&2, Fl.Val>},
  gv: Ro.Claim.holds(r, Ro.Claim.gives{Open.t(x), v}), k: (Had(l, d, c, Open.t(x)) & Sp.Stood(l, d, g, h)), y: Sp.Here(As.at(r, main, t, l, d, g, h, o, ns, names, b), a)) ->
  Sp.To(As.at(r, main, t, l, d, g, h, o, ns, names, b), a, Sa.ended(t, c, Ro.Talk.got(t)), L.Link.ended(l, c, L.Answer.value{n1}), names, b):
  match k y:
    case Tuple{Tuple{+n, Tuple{+s, Tuple{+hc, +ho}}}, +f} Tuple{tk, Tuple{+st, wd}}:
      +y0 = {As.at(r, main, t, l, d, g, h, o, ns, names, b) : R.Fix}
      +m = {L.Link.ended(l, c, L.Answer.value{n1}) : L.Link}
      +cut = {Co.cut.of(I.call(l, c)) : L.Us()}
      +z = {rest(r, main, t, l, d, g, h, o, ns, names, b, a, c, L.Answer.value{n1}, n, s, hc, ga, st, wd) : K.P2(Rest(y0, a, Sa.ended(t, c, Ro.Talk.got(t)), m), Tv.Turned(l, m, cut, [c]))}
      rest.to(y0, a, Sa.ended(t, c, Ro.Talk.got(t)), m, Ct.tokens(r, l, d, g, h, c, n, L.Who.out{}, s, n1, hc, quiet(l, d, g, Sp.spots(l, d, g, h, f)), f, K.p2.snd(Rest(y0, a, Sa.ended(t, c, Ro.Talk.got(t)), m), Tv.Turned(l, m, cut, [c]), z),
          (%Equal.sym(Maybe<&2, Pa.Offer>, Ro.Item.offer(I.item(d, n)), Some{Open.t(x)}, ho) : Tk.Gives(r, _, Ro.Item.value(I.item(d, n1))); %Equal.sym(Maybe<&2, Fl.Val>, Ro.Item.value(I.item(d, n1)), Some{v}, ev) : Tk.Gives(r, Some{Open.t(x)}, _); gv), tk),
        K.p2.fst(Rest(y0, a, Sa.ended(t, c, Ro.Talk.got(t)), m), Tv.Turned(l, m, cut, [c]), z))

# LAW: the outside has a value for the call: that of the node n1
def value(+r: Ro.Run, +main: Bool, +t: Ro.Talk, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: I.Ranks(), +o: I.Ranks(), +ns: Bo.Names, +names: L.Supply, +b: L.Dict(T.Bytes()), +a: Ro.Talk, +c: U32, +x: Ro.Open, +n1: U32, +v: Fl.Val, +ga: K.P2(So(I.d.value(d, n1)), So(I.l.node(l, n1))), +ev: {Ro.Item.value(I.item(d, n1)) == Some{v} : Maybe<&2, Fl.Val>},
  gv: Ro.Claim.holds(r, Ro.Claim.gives{Open.t(x), v}), e: {Ro.Table.get(~Ro.Open, W.open(t), c) == Some{x} : Maybe<&2, Ro.Open>}, y: Sp.Here(As.at(r, main, t, l, d, g, h, o, ns, names, b), a)) ->
  Sp.To(As.at(r, main, t, l, d, g, h, o, ns, names, b), a, Sa.ended(t, c, Ro.Talk.got(t)), L.Link.ended(l, c, L.Answer.value{n1}), names, b):
  match y:
    case Tuple{tk, Tuple{+st, wd}}:
      value.at(r, main, t, l, d, g, h, o, ns, names, b, a, c, x, n1, v, ga, ev, gv, stands.had(r, main, t, l, d, g, h, o, ns, names, b, c, x, e, st), Tuple{tk, Tuple{st, wd}})
