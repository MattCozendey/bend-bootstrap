# The keys of a role change
# =========================
#
# A block comes, or a key is given up. Then only the keys of w differ, and there can be more items and more bodies. Here is what w and the others see of it.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/target.bend as T
import ../../body.bend as Bo
import ../../partner.bend as Pa
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./atoms.bend as At
import ./opens.bend as Op
import ./traces.bend as Tc
import ./notes.bend as Nn
import ./talks.bend as Ta
import ./talk_steps.bend as Ts
import ./wide.bend as Wi
import ./rows.bend as R
import ./told_law.bend as Tl
import ./told_state.bend as S
import ./told_word.bend as Wo

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# The others
# ----------

type Wq is Data:
  Wq{l: L.Link, d: I.Items(), e: I.Items(), g: I.Ranks(), x: I.X, v: L.Who}

def wide.know(q: Wq) -> Data:
  match q:
    case Wq{l, d, e, g, x, _}:
      K.P2(Wi.Spots(l, d, g, x), Wi.Wide(l, d, e))

def wide.goal(q: Wq, +k: U32) -> Data:
  match q:
    case Wq{+l, d, e, _, _, v}:
      Tl.Same.at(d, l, e, l, v, k)

def wide.each(+q: Wq, +h: wide.know(q), +k: U32) -> wide.goal(q, k):
  match q h:
    case Wq{+l, +d, +e, +g, +x, L.Who.one{}} Tuple{+s, +w}:
      Wi.role4(d, e, l, g, x, s, w, L.Who.one{}, k)
    case Wq{+l, +d, +e, +g, +x, L.Who.two{}} Tuple{+s, +w}:
      Wi.role4(d, e, l, g, x, s, w, L.Who.two{}, k)
    case Wq{+l, +d, +e, +g, +x, L.Who.out{}} Tuple{+s, +w}:
      Wi.out4(d, e, l, g, x, s, w, k)

def wide.others(+w: L.Who, +l: L.Link, +d: I.Items(), +e: I.Items(), +g: I.Ranks(), +x: I.X, +h: wide.know(Wq{l, d, e, g, x, L.Who.one{}})) -> S.Others(w, d, l, e, l):
  W.Three{S.unless(L.Who.is_same(w, L.Who.one{}), Ev.Every(k => Tl.Same.at(d, l, e, l, L.Who.one{}, k)), Ev.in(~Wq, ~wide.know, ~wide.goal, ~wide.each, Wq{l, d, e, g, x, L.Who.one{}}, h)),
    S.unless(L.Who.is_same(w, L.Who.two{}), Ev.Every(k => Tl.Same.at(d, l, e, l, L.Who.two{}, k)), Ev.in(~Wq, ~wide.know, ~wide.goal, ~wide.each, Wq{l, d, e, g, x, L.Who.two{}}, h)),
    S.unless(L.Who.is_same(w, L.Who.out{}), Ev.Every(k => Tl.Same.at(d, l, e, l, L.Who.out{}, k)), Ev.in(~Wq, ~wide.know, ~wide.goal, ~wide.each, Wq{l, d, e, g, x, L.Who.out{}}, h))}

def beside(+y: R.Fix, +e: I.Items(), +m: L.Link, +c: L.Dict(T.Bytes()), +ec: {L.Link.calls(m) == L.Link.calls(R.Fix.l0(y)) : L.Dict(L.Call)}, es: Ts.Looks(R.Fix.l0(y), m, R.Fix.w(y)), +kp: S.Keep(R.Fix.l0(y), m, R.Fix.w(y)), +wd: Wi.Wide(R.Fix.l0(y), R.Fix.d(y), e), +n: S.Now(y), +fw: S.Fewer(R.Fix.b(y), c)) ->
  Tl.Beside.of(R.Fix.w(y), R.Fix.d(y), R.Fix.l0(y), R.Fix.b(y), e, m, c):
  +l = {R.Fix.l0(y) : L.Link}
  +w = {R.Fix.w(y) : L.Who}
  +d = {R.Fix.d(y) : I.Items()}
  Tuple{S.keep.aside(l, m, w, kp), Tuple{S.others.then(w, d, l, e, l, e, m, wide.others(w, l, d, e, R.Fix.g(y), Wo.X0(y), Tuple{Wo.now.spots(y, n), wd}), Ts.others.same(e, l, m, w, ec, es)), Tuple{S.older.few(l, m, w, R.older.calls(l, m, ec)), fw}}}

# What w sees
# -----------

def rekey(s: Ts.Seen, ks: L.Dict(U32)) -> Ts.Seen:
  match s:
    case Ts.Seen{v, _, o}:
      Ts.Seen{v, ks, o}

def put4(q: Ta.Four, x: Maybe<&2, Bo.Item>) -> Ta.Four:
  match q:
    case Ta.Four{g, _, o, k}:
      Ta.Four{g, x, o, k}

def role.is(-d: I.Items(), l: L.Link, w: L.Who, -k: U32) -> {Ta.role4(d, l, w, k) == Ts.role.of(d, L.Link.calls(l), Ts.seen(L.Link.side(l, w)), w, k) : Ta.Four}:
  match l w:
    case L.Link{_, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _} L.Who.out{}:
      {==}

def rekey.of(-d: I.Items(), -cs: L.Dict(L.Call), s: Ts.Seen, -ks: L.Dict(U32), -w: L.Who, -k: U32) -> {Ts.role.of(d, cs, rekey(s, ks), w, k) == put4(Ts.role.of(d, cs, s, w, k), I.by(U32, Bo.Item, Tr.Tree.get(~U32, ks, k), n => I.item(d, n))) : Ta.Four}:
  match s:
    case Ts.Seen{_, _, _}:
      {==}

def under.tab(t: Ro.Talk, -b: Ro.Blocks(), -lent: List<&2, Ro.Spot>, -k: U32) -> {Ta.talk4(Nn.under(t, Ro.Sent{b, lent}), k) == put4(Ta.talk4(t, k), Ro.Table.get(~Bo.Item, b, k)) : Ta.Four}:
  match t:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

def under.once(t: Ro.Talk, -b: Ro.Blocks(), -lent: List<&2, Ro.Spot>, o: Op.Once(~Bo.Item, b), h: W.Once(t)) -> W.Once(Nn.under(t, Ro.Sent{b, lent})):
  match t h:
    case Ro.Talk{_, _, _, _, _, _, _, _} Tuple{a, Tuple{_, c}}:
      Tuple{a, Tuple{o, c}}

def under.kin(t: Ro.Talk, -b: Ro.Blocks(), -lent: List<&2, Ro.Spot>) -> S.Kin(t, Nn.under(t, Ro.Sent{b, lent})):
  match t:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

type Tq is Data:
  Tq{l: L.Link, m: L.Link, d: I.Items(), e: I.Items(), g: I.Ranks(), x: I.X, w: L.Who, t: Ro.Talk, b: Ro.Blocks(), lent: List<&2, Ro.Spot>, ks: L.Dict(U32)}

def talk.know(q: Tq) -> Data:
  match q:
    case Tq{l, m, d, e, g, x, +w, t, b, _, +ks}:
      K.P2(K.P2(Wi.Spots(l, d, g, x), Wi.Wide(l, d, e)), K.P2({L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}, K.P2({Ts.seen(L.Link.side(m, w)) == rekey(Ts.seen(L.Link.side(l, w)), ks) : Ts.Seen},
        K.P2(Ev.Every(k => {Ro.Table.get(~Bo.Item, b, k) == I.by(U32, Bo.Item, Tr.Tree.get(~U32, ks, k), n => I.item(e, n)) : Maybe<&2, Bo.Item>}), Ev.Every(k => {Ta.talk4(t, k) == Ta.role4(d, l, w, k) : Ta.Four})))))

def talk.goal(q: Tq, +k: U32) -> Data:
  match q:
    case Tq{_, m, _, e, _, _, w, t, b, lent, _}:
      {Ta.talk4(Nn.under(t, Ro.Sent{b, lent}), k) == Ta.role4(e, m, w, k) : Ta.Four}

def talk.at(+l: L.Link, +m: L.Link, +d: I.Items(), +e: I.Items(), +g: I.Ranks(), +x: I.X, +w: L.Who, +t: Ro.Talk, +b: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +ks: L.Dict(U32), +k: U32, +s: Wi.Spots(l, d, g, x), +wd: Wi.Wide(l, d, e), +ec: {L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}, +es: {Ts.seen(L.Link.side(m, w)) == rekey(Ts.seen(L.Link.side(l, w)), ks) : Ts.Seen},
  +hb: {Ro.Table.get(~Bo.Item, b, k) == I.by(U32, Bo.Item, Tr.Tree.get(~U32, ks, k), n => I.item(e, n)) : Maybe<&2, Bo.Item>}, +ht: {Ta.talk4(t, k) == Ta.role4(d, l, w, k) : Ta.Four}) -> {Ta.talk4(Nn.under(t, Ro.Sent{b, lent}), k) == Ta.role4(e, m, w, k) : Ta.Four}:
  +z = {I.by(U32, Bo.Item, Tr.Tree.get(~U32, ks, k), n => I.item(e, n)) : Maybe<&2, Bo.Item>}
  +cs = {L.Link.calls(l) : L.Dict(L.Call)}
  +a = {Equal.trans(Ta.Four, Ta.talk4(Nn.under(t, Ro.Sent{b, lent}), k), put4(Ta.talk4(t, k), Ro.Table.get(~Bo.Item, b, k)), put4(Ta.talk4(t, k), z), under.tab(t, b, lent, k), Equal.cong(Maybe<&2, Bo.Item>, Ta.Four, i => put4(Ta.talk4(t, k), i), Ro.Table.get(~Bo.Item, b, k), z, hb)) : {Ta.talk4(Nn.under(t, Ro.Sent{b, lent}), k) == put4(Ta.talk4(t, k), z) : Ta.Four}}
  +c = {Equal.trans(Ta.Four, Ta.talk4(t, k), Ta.role4(d, l, w, k), Ts.role.of(e, cs, Ts.seen(L.Link.side(l, w)), w, k), ht, Equal.trans(Ta.Four, Ta.role4(d, l, w, k), Ta.role4(e, l, w, k), Ts.role.of(e, cs, Ts.seen(L.Link.side(l, w)), w, k), Equal.sym(Ta.Four, Ta.role4(e, l, w, k), Ta.role4(d, l, w, k), Wi.role4(d, e, l, g, x, s, wd, w, k)), role.is(e, l, w, k))) :
    {Ta.talk4(t, k) == Ts.role.of(e, cs, Ts.seen(L.Link.side(l, w)), w, k) : Ta.Four}}
  %Equal.sym(Ta.Four, Ta.role4(e, m, w, k), Ts.role.of(e, L.Link.calls(m), Ts.seen(L.Link.side(m, w)), w, k), role.is(e, m, w, k)) : {Ta.talk4(Nn.under(t, Ro.Sent{b, lent}), k) == _ : Ta.Four}
  %Equal.sym(L.Dict(L.Call), L.Link.calls(m), cs, ec) : {Ta.talk4(Nn.under(t, Ro.Sent{b, lent}), k) == Ts.role.of(e, _, Ts.seen(L.Link.side(m, w)), w, k) : Ta.Four}
  %Equal.sym(Ts.Seen, Ts.seen(L.Link.side(m, w)), rekey(Ts.seen(L.Link.side(l, w)), ks), es) : {Ta.talk4(Nn.under(t, Ro.Sent{b, lent}), k) == Ts.role.of(e, cs, _, w, k) : Ta.Four}
  %Equal.sym(Ta.Four, Ts.role.of(e, cs, rekey(Ts.seen(L.Link.side(l, w)), ks), w, k), put4(Ts.role.of(e, cs, Ts.seen(L.Link.side(l, w)), w, k), z), rekey.of(e, cs, Ts.seen(L.Link.side(l, w)), ks, w, k)) : {Ta.talk4(Nn.under(t, Ro.Sent{b, lent}), k) == _ : Ta.Four}
  Equal.trans(Ta.Four, Ta.talk4(Nn.under(t, Ro.Sent{b, lent}), k), put4(Ta.talk4(t, k), z), put4(Ts.role.of(e, cs, Ts.seen(L.Link.side(l, w)), w, k), z), a, Equal.cong(Ta.Four, Ta.Four, i => put4(i, z), Ta.talk4(t, k), Ts.role.of(e, cs, Ts.seen(L.Link.side(l, w)), w, k), c))

def talk.each(+q: Tq, +h: talk.know(q), +k: U32) -> talk.goal(q, k):
  match q h:
    case Tq{+l, +m, +d, +e, +g, +x, +w, +t, +b, +lent, +ks} Tuple{Tuple{+s, +wd}, Tuple{+ec, Tuple{+es, Tuple{+hb, +ht}}}}:
      talk.at(l, m, d, e, g, x, w, t, b, lent, ks, k, s, wd, ec, es, Ev.out(j => {Ro.Table.get(~Bo.Item, b, j) == I.by(U32, Bo.Item, Tr.Tree.get(~U32, ks, j), n => I.item(e, n)) : Maybe<&2, Bo.Item>}, hb, k), Ev.out(j => {Ta.talk4(t, j) == Ta.role4(d, l, w, j) : Ta.Four}, ht, k))

def talks.of(+y: R.Fix, +e: I.Items(), +m: L.Link, +ks: L.Dict(U32), +b: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +s: Wi.Spots(R.Fix.l0(y), R.Fix.d(y), R.Fix.g(y), Wo.X0(y)), +wd: Wi.Wide(R.Fix.l0(y), R.Fix.d(y), e), +ec: {L.Link.calls(m) == L.Link.calls(R.Fix.l0(y)) : L.Dict(L.Call)}, +es: {Ts.seen(L.Link.side(m, R.Fix.w(y))) == rekey(Ts.seen(L.Link.side(R.Fix.l0(y), R.Fix.w(y))), ks) : Ts.Seen},
  +hb: Ev.Every(k => {Ro.Table.get(~Bo.Item, b, k) == I.by(U32, Bo.Item, Tr.Tree.get(~U32, ks, k), n => I.item(e, n)) : Maybe<&2, Bo.Item>}), o: Op.Once(~Bo.Item, b), h: Ta.Talks(R.Fix.l0(y), R.Fix.d(y), R.Fix.w(y), R.Fix.t(y))) -> Ta.Talks(m, e, R.Fix.w(y), Nn.under(R.Fix.t(y), Ro.Sent{b, lent})):
  match h:
    case Tuple{+a, once}:
      Tuple{Ev.in(~Tq, ~talk.know, ~talk.goal, ~talk.each, Tq{R.Fix.l0(y), m, R.Fix.d(y), e, R.Fix.g(y), Wo.X0(y), R.Fix.w(y), R.Fix.t(y), b, lent, ks}, Tuple{Tuple{s, wd}, Tuple{ec, Tuple{es, Tuple{hb, a}}}}), under.once(R.Fix.t(y), b, lent, o, once)}

# LAW: the talk of w with the blocks b
def talks(+y: R.Fix, +e: I.Items(), +m: L.Link, +ks: L.Dict(U32), +b: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +n: S.Now(y), +wd: Wi.Wide(R.Fix.l0(y), R.Fix.d(y), e), +ec: {L.Link.calls(m) == L.Link.calls(R.Fix.l0(y)) : L.Dict(L.Call)}, +es: {Ts.seen(L.Link.side(m, R.Fix.w(y))) == rekey(Ts.seen(L.Link.side(R.Fix.l0(y), R.Fix.w(y))), ks) : Ts.Seen},
  +hb: Ev.Every(k => {Ro.Table.get(~Bo.Item, b, k) == I.by(U32, Bo.Item, Tr.Tree.get(~U32, ks, k), n => I.item(e, n)) : Maybe<&2, Bo.Item>}), o: Op.Once(~Bo.Item, b)) -> Ta.Talks(m, e, R.Fix.w(y), Nn.under(R.Fix.t(y), Ro.Sent{b, lent})):
  talks.of(y, e, m, ks, b, lent, Wo.now.spots(y, n), wd, ec, es, hb, o, Wo.now.talks(y, n))
