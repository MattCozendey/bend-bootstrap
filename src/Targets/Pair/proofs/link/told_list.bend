# The notes of a message
# ======================

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../shared/target.bend as T
import ../../body.bend as Bo
import ../../partner.bend as Pa
import ../../role.bend as Ro
import ../../link.bend as L
import ../../nest.bend as Ne
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./supply.bend as Su
import ./sees.bend as Se
import ./traces.bend as Tc
import ./blocks.bend as Bl
import ./notes.bend as Nn
import ./tokens.bend as Tk
import ./talks.bend as Ta
import ./talk_says.bend as Sa
import ./rows.bend as R
import ./row_cancel.bend as Rc
import ./grows.bend as Gr
import ./ended.bend as En
import ./stops.bend as St
import ./marks_call.bend as Mc
import ./due_told.bend as Dt
import ./told_law.bend as Tl
import ./told_state.bend as S
import ./told_word.bend as Wo
import ./told_kids.bend as Kd
import ./told_end.bend as Ed
import ./told_heap.bend as Hp
import ./told_fork.bend as Fo
import ./told_talk.bend as Fk
import ./told_run.bend as Ru

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# What stays while a role speaks
# ------------------------------

# what the state before the message says of all states in it
def Still(+f: R.Fix) -> Data:
  K.P2(Rc.Mains(f), K.P2(So(Bool.not(L.Who.is_same(R.Fix.w(f), L.Who.out{}))), K.P2(So(Bool.not(I.s.dead(R.Fix.l0(f), L.Who.out{}))), {W.wait(R.Fix.t(f)) == Ro.Wait.none{} : Ro.Wait})))

def Aside.main(a: Tl.Aside) -> Bool:
  match a:
    case Tl.Aside{m, _, _, _, _, _, _, _}:
      m

def Aside.out(a: Tl.Aside) -> Tc.CalmSide:
  match a:
    case Tl.Aside{_, _, _, _, _, o, _, _}:
      o

def main.is(l: L.Link, -w: L.Who) -> {Aside.main(Tl.aside(l, w)) == L.Link.main(l) : Bool}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def out.pick(s: L.Side) -> {Fo.Dead(R.less(Tc.calm.side(s))) == L.Side.is_dead(s) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def out.is(l: L.Link, w: L.Who, h: So(Bool.not(L.Who.is_same(w, L.Who.out{})))) -> {Fo.Dead(Aside.out(Tl.aside(l, w))) == I.s.dead(l, L.Who.out{}) : Bool}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, o, _, _, _, _, _} L.Who.one{}:
      out.pick(o)
    case L.Link{_, _, _, _, _, _, _, _, o, _, _, _, _, _} L.Who.two{}:
      out.pick(o)
    case L.Link{m, c, s, n, p, q, a, b, o, r, e, i, j, k} L.Who.out{}:
      K.ff({Fo.Dead(R.nothing()) == L.Side.is_dead(o) : Bool}, h)

def since.aside(+f: R.Fix, +y: R.Fix, h: S.Since(f, y)) -> {Tl.aside(R.Fix.l0(y), R.Fix.w(f)) == Tl.aside(R.Fix.l0(f), R.Fix.w(f)) : Tl.Aside}:
  match h:
    case Tuple{Tuple{a, _}, _}:
      a

def since.kin(+f: R.Fix, +y: R.Fix, h: S.Since(f, y)) -> S.Kin(R.Fix.t(f), R.Fix.t(y)):
  match h:
    case Tuple{_, Tuple{_, a}}:
      a

def since.own(+f: R.Fix, +y: R.Fix, h: S.Since(f, y)) -> {S.own(R.Fix.l0(y), R.Fix.w(f)) == S.own(R.Fix.l0(f), R.Fix.w(f)) : S.Own}:
  match h:
    case Tuple{_, Tuple{a, _}}:
      a

def main.stays(+f: R.Fix, +l: L.Link, e: {Tl.aside(l, R.Fix.w(f)) == Tl.aside(R.Fix.l0(f), R.Fix.w(f)) : Tl.Aside}) -> {L.Link.main(l) == L.Link.main(R.Fix.l0(f)) : Bool}:
  %main.is(l, R.Fix.w(f)) : {_ == L.Link.main(R.Fix.l0(f)) : Bool}
  %main.is(R.Fix.l0(f), R.Fix.w(f)) : {Aside.main(Tl.aside(l, R.Fix.w(f))) == _ : Bool}
  Equal.cong(Tl.Aside, Bool, z => Aside.main(z), Tl.aside(l, R.Fix.w(f)), Tl.aside(R.Fix.l0(f), R.Fix.w(f)), e)

def out.stays(+f: R.Fix, +l: L.Link, +hw: So(Bool.not(L.Who.is_same(R.Fix.w(f), L.Who.out{}))), e: {Tl.aside(l, R.Fix.w(f)) == Tl.aside(R.Fix.l0(f), R.Fix.w(f)) : Tl.Aside}) -> {I.s.dead(l, L.Who.out{}) == I.s.dead(R.Fix.l0(f), L.Who.out{}) : Bool}:
  %out.is(l, R.Fix.w(f), hw) : {_ == I.s.dead(R.Fix.l0(f), L.Who.out{}) : Bool}
  %out.is(R.Fix.l0(f), R.Fix.w(f), hw) : {Fo.Dead(Aside.out(Tl.aside(l, R.Fix.w(f)))) == _ : Bool}
  Equal.cong(Tl.Aside, Bool, z => Fo.Dead(Aside.out(z)), Tl.aside(l, R.Fix.w(f)), Tl.aside(R.Fix.l0(f), R.Fix.w(f)), e)

# LAW: they stay
def still(+f: R.Fix, +x: Ru.Cur, +hs: Still(f), +b: S.Since(f, Ru.at(f, x))) -> Still(Ru.at(f, x)):
  match x hs:
    case Ru.Cur{+t, +l, +d, +g, +h, +a, +names, +bs} Tuple{hm, Tuple{+hw, Tuple{hd, hq}}}:
      +y = {Ru.at(f, Ru.Cur{t, l, d, g, h, a, names, bs}) : R.Fix}
      +e = {since.aside(f, y, b) : {Tl.aside(l, R.Fix.w(f)) == Tl.aside(R.Fix.l0(f), R.Fix.w(f)) : Tl.Aside}}
      Tuple{(%Equal.sym(Bool, L.Link.main(l), L.Link.main(R.Fix.l0(f)), main.stays(f, l, e)) : {R.Fix.main(f) == _ && L.Who.is_same(R.Fix.w(f), L.Who.one{}) : Bool}; hm), Tuple{hw,
        Tuple{(%Equal.sym(Bool, I.s.dead(l, L.Who.out{}), I.s.dead(R.Fix.l0(f), L.Who.out{}), out.stays(f, l, hw, e)) : So(Bool.not(_)); hd), Equal.trans(Ro.Wait, W.wait(t), W.wait(R.Fix.t(f)), Ro.Wait.none{}, S.kin.wait(R.Fix.t(f), t, since.kin(f, y, b)), hq)}}}

# The rules of each note
# ----------------------

def fork.rule(u: Ro.Talk, +r: Ro.Run, -main: Bool, -under: Maybe<&2, U32>, -k: U32, -at: U32, -next: Nn.Talks(), h: Ro.Told.fork(r, main, under, k, at, u, next)) ->
  {Ro.Parent.is_ok(main, under, W.work(u)) == True{} : Bool} & {Ro.Table.get(~Ro.Open, W.open(u), k) == None{} : Maybe<&2, Ro.Open>} & Sigma<Pa.Offer, o => {Ro.Item.offer(Ro.Table.get(~Bo.Item, W.sent(u), at)) == Some{o} : Maybe<&2, Pa.Offer>} & Ro.Offer.is_real(r, o) & next(Fk.forked(u, k, Ro.Open{under, o}))>:
  match u:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      h

def ready.rule(u: Ro.Talk, +r: Ro.Run, -k: U32, -at: U32, -next: Nn.Talks(), h: Ro.Told.ready(r, k, at, u, next)) ->
  Sigma<Pa.Offer, o => Sigma<Fl.Val, v => {Ro.Table.get(~Pa.Offer, W.work(u), k) == Some{o} : Maybe<&2, Pa.Offer>} & {Ro.Item.value(Ro.Table.get(~Bo.Item, W.sent(u), at)) == Some{v} : Maybe<&2, Fl.Val>} & Ro.Offer.gives(r, o, v) & next(Sa.stopped(u, k))>>:
  match u:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      h

def none.rule(u: Ro.Talk, -k: U32, -next: Nn.Talks(), h: Ro.Told.none(k, u, next)) -> {Maybe.is_some(&2, Pa.Offer, Ro.Table.get(~Pa.Offer, W.work(u), k)) == True{} : Bool} & next(Sa.stopped(u, k)):
  match u:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      h

def drop.rule(u: Ro.Talk, -k: U32, -next: Nn.Talks(), h: Ro.Told.drop(k, u, next)) -> {Maybe.is_some(&2, Ro.Open, Ro.Table.get(~Ro.Open, W.open(u), k)) == True{} : Bool} & next(Wo.dropped(u, k)):
  match u:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      h

def lent.forked(t: Ro.Talk, -k: U32, -o: Ro.Open) -> {Ro.Talk.lent(Fk.forked(t, k, o)) == Ro.Talk.lent(t) : List<&2, Ro.Spot>}:
  match t:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

def lent.stopped(t: Ro.Talk, -k: U32) -> {Ro.Talk.lent(Sa.stopped(t, k)) == Ro.Talk.lent(t) : List<&2, Ro.Spot>}:
  match t:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

def lent.dropped(t: Ro.Talk, -k: U32) -> {Ro.Talk.lent(Wo.dropped(t, k)) == Ro.Talk.lent(t) : List<&2, Ro.Spot>}:
  match t:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      {==}

# One note
# --------

# z: the state after it. m: the link
def Went(+f: R.Fix, +x: Ru.Cur, +m: L.Link, +e: Maybe<&2, L.Body>, next: Nn.Talks()) -> Type:
  Sigma<Ru.Cur, z => K.P2({Ru.Cur.l(z) == m : L.Link}, K.P2({Ru.heap(z) == Ru.heap(x) : Ru.Heap()}, {Ro.Talk.lent(Ru.Cur.t(z)) == Ro.Talk.lent(Ru.Cur.t(x)) : List<&2, Ro.Spot>})) & next(Ru.Cur.t(z)) & Ru.Good(f, Ru.at(f, z), e)>

def went.fork(+f: R.Fix, x: Ru.Cur, +m: L.Link, +e: Maybe<&2, L.Body>, -next: Nn.Talks(), +v: Ro.Talk, el: {Ro.Talk.lent(v) == Ro.Talk.lent(Ru.Cur.t(x)) : List<&2, Ro.Spot>}, hn: next(v), +si: S.Since(f, Ru.at(f, x)), +hp: Hp.Heaps(Ru.at(f, x), e), h: Fo.Forked(Ru.at(f, x), m, v)) -> Went(f, x, m, e, next):
  match x el si hp h:
    case Ru.Cur{+t, +l, +d, +g0, +h0, +a0, +names, +b} e1 +s1 +p1 Tuple{+g1, Tuple{tk, Tuple{n, s}}}:
      +y = {Ru.at(f, Ru.Cur{t, l, d, g0, h0, a0, names, b}) : R.Fix}
      Tuple{Ru.Cur{v, m, d, g1, h0, a0, names, b}, Tuple{Tuple{{==}, Tuple{{==}, e1}}, Tuple{hn, Tuple{tk, Tuple{n, Tuple{S.since.then(f, y, Fo.with(y, m, v, g1), {==}, s1, s), p1}}}}}}

def went.done(+f: R.Fix, x: Ru.Cur, +m: L.Link, +e: Maybe<&2, L.Body>, -next: Nn.Talks(), +v: Ro.Talk, el: {Ro.Talk.lent(v) == Ro.Talk.lent(Ru.Cur.t(x)) : List<&2, Ro.Spot>}, hn: next(v), +si: S.Since(f, Ru.at(f, x)), +hp: Hp.Heaps(Ru.at(f, x), e), h: Tk.Tokens(R.Fix.r(f), m, R.Fix.d(Ru.at(f, x))) & Wo.Done(Ru.at(f, x), m, v)) -> Went(f, x, m, e, next):
  match x el si hp h:
    case Ru.Cur{+t, +l, +d, +g0, +h0, +a0, +names, +b} e1 +s1 +p1 Tuple{tk, Tuple{n, s}}:
      +y = {Ru.at(f, Ru.Cur{t, l, d, g0, h0, a0, names, b}) : R.Fix}
      Tuple{Ru.Cur{v, m, d, g0, h0, a0, names, b}, Tuple{Tuple{{==}, Tuple{{==}, e1}}, Tuple{hn, Tuple{tk, Tuple{n, Tuple{S.since.then(f, y, Wo.with(y, m, v), {==}, s1, s), p1}}}}}}

def Fork.rule(+f: R.Fix, +t: Ro.Talk, +under: Maybe<&2, U32>, +k: U32, +at: U32, next: Nn.Talks()) -> Type:
  {Ro.Parent.is_ok(R.Fix.main(f), under, W.work(t)) == True{} : Bool} & {Ro.Table.get(~Ro.Open, W.open(t), k) == None{} : Maybe<&2, Ro.Open>} & Sigma<Pa.Offer, o => {Ro.Item.offer(Ro.Table.get(~Bo.Item, W.sent(t), at)) == Some{o} : Maybe<&2, Pa.Offer>} & Ro.Offer.is_real(R.Fix.r(f), o) & next(Fk.forked(t, k, Ro.Open{under, o}))>

def go.fork(+f: R.Fix, x: Ru.Cur, +e: Maybe<&2, L.Body>, +under: Maybe<&2, U32>, +k: U32, +at: U32, -next: Nn.Talks(), hs: Still(Ru.at(f, x)), +no: Su.Fa(L.Link.is_full(Ru.Cur.l(x))), g: Ru.Good(f, Ru.at(f, x), e), h: Fork.rule(f, Ru.Cur.t(x), under, k, at, next)) ->
  Went(f, x, L.Link.fork(Ru.Cur.l(x), R.Fix.w(f), under, k, at), e, next):
  match x hs g h:
    case Ru.Cur{+t, +l, +d, +g0, +h0, +a0, +names, +b} Tuple{+hm, Tuple{+hw, Tuple{+hd, _}}} Tuple{tk, Tuple{+n, Tuple{+si, +hp}}} Tuple{+h1, Tuple{+h2, Tuple{+o, Tuple{+h3, Tuple{h4, hn}}}}}:
      +x1 = {Ru.Cur{t, l, d, g0, h0, a0, names, b} : Ru.Cur}
      went.fork(f, x1, L.Link.fork(l, R.Fix.w(f), under, k, at), e, next, Fk.forked(t, k, Ro.Open{under, o}), lent.forked(t, k, Ro.Open{under, o}), hn, si, hp, Fo.fork(Ru.at(f, x1), under, k, at, o, hw, hm, hd, no, n, tk, h1, h2, h3, h4))

def Ready.rule(+f: R.Fix, +t: Ro.Talk, +k: U32, +at: U32, next: Nn.Talks()) -> Type:
  Sigma<Pa.Offer, o => Sigma<Fl.Val, v => {Ro.Table.get(~Pa.Offer, W.work(t), k) == Some{o} : Maybe<&2, Pa.Offer>} & {Ro.Item.value(Ro.Table.get(~Bo.Item, W.sent(t), at)) == Some{v} : Maybe<&2, Fl.Val>} & Ro.Offer.gives(R.Fix.r(f), o, v) & next(Sa.stopped(t, k))>>

def gives(r: Ro.Run, +o: Pa.Offer, +v: Fl.Val, h: Ro.Offer.gives(r, o, v)) -> Ro.Claim.holds(r, Ro.Claim.gives{o, v}):
  match r:
    case Ro.Run{_, _, _, _}:
      h

def good(+l: L.Link, +d: I.Items(), +n: U32, -v: Fl.Val, h: Kd.Kid(l, d, n, v)) -> En.Good(L.Answer.value{n}, d, l):
  match h:
    case Tuple{_, +a}:
      Tuple{K.and.r(I.l.node(l, n), I.d.value(d, n), a), K.and.l(I.l.node(l, n), I.d.value(d, n), a)}

def value(+l: L.Link, +d: I.Items(), +n: U32, -v: Fl.Val, h: Kd.Kid(l, d, n, v)) -> {Ro.Item.value(I.item(d, n)) == Some{v} : Maybe<&2, Fl.Val>}:
  match h:
    case Tuple{a, _}:
      a

def go.ready(+f: R.Fix, x: Ru.Cur, +e: Maybe<&2, L.Body>, +k: U32, +at: U32, -next: Nn.Talks(), g: Ru.Good(f, Ru.at(f, x), e), h: Ready.rule(f, Ru.Cur.t(x), k, at, next)) ->
  Went(f, x, L.Link.ended(Ru.Cur.l(x), k, L.Answer.value{L.Link.node(Ru.Cur.l(x), R.Fix.w(f), at)}), e, next):
  match x g h:
    case Ru.Cur{+t, +l, +d, +g0, +h0, +a0, +names, +b} Tuple{tk, Tuple{+n, Tuple{+si, +hp}}} Tuple{+o, Tuple{+v, Tuple{+h1, Tuple{+h2, Tuple{h3, hn}}}}}:
      +x1 = {Ru.Cur{t, l, d, g0, h0, a0, names, b} : Ru.Cur}
      +y = {Ru.at(f, x1) : R.Fix}
      +w = {R.Fix.w(f) : L.Who}
      +i = {L.Link.node(l, w, at) : U32}
      +kd = {Kd.kid(l, w, d, g0, Wo.X0(y), Wo.now.spots(y, n), t, Wo.now.talks(y, n), at, v, h2) : Kd.Kid(l, d, i, v)}
      went.done(f, x1, L.Link.ended(l, k, L.Answer.value{i}), e, next, Sa.stopped(t, k), lent.stopped(t, k), hn, si, hp, Ed.ended(y, k, L.Answer.value{i}, o, h1, n, good(l, d, i, v, kd), (%Equal.sym(Maybe<&2, Fl.Val>, Ro.Item.value(I.item(d, i)), Some{v}, value(l, d, i, v, kd)) : Tk.Gives(R.Fix.r(f), Some{o}, _); gives(R.Fix.r(f), o, v, h3)), tk))

def go.none(m: Maybe<&2, Pa.Offer>, +f: R.Fix, +x: Ru.Cur, +e: Maybe<&2, L.Body>, +k: U32, -next: Nn.Talks(), hm: {Ro.Table.get(~Pa.Offer, W.work(Ru.Cur.t(x)), k) == m : Maybe<&2, Pa.Offer>}, hs: So(Maybe.is_some(&2, Pa.Offer, m)), g: Ru.Good(f, Ru.at(f, x), e), hn: next(Sa.stopped(Ru.Cur.t(x), k))) ->
  Went(f, x, L.Link.ended(Ru.Cur.l(x), k, L.Answer.local{}), e, next):
  match m x g:
    case Some{+o} Ru.Cur{+t, +l, +d, +g0, +h0, +a0, +names, +b} Tuple{tk, Tuple{+n, Tuple{+si, +hp}}}:
      +x1 = {Ru.Cur{t, l, d, g0, h0, a0, names, b} : Ru.Cur}
      went.done(f, x1, L.Link.ended(l, k, L.Answer.local{}), e, next, Sa.stopped(t, k), lent.stopped(t, k), hn, si, hp, Ed.ended(Ru.at(f, x1), k, L.Answer.local{}, o, hm, n, Unit{}, Unit{}, tk))
    case None{} +x1 _:
      K.ff(Went(f, x1, L.Link.ended(Ru.Cur.l(x1), k, L.Answer.local{}), e, next), hs)

def go.drop(+f: R.Fix, x: Ru.Cur, +e: Maybe<&2, L.Body>, +k: U32, -next: Nn.Talks(), hs: Still(Ru.at(f, x)), g: Ru.Good(f, Ru.at(f, x), e), hj: So(Maybe.is_some(&2, Ro.Open, Ro.Table.get(~Ro.Open, W.open(Ru.Cur.t(x)), k))), hn: next(Wo.dropped(Ru.Cur.t(x), k))) ->
  Went(f, x, L.Link.drop(Ru.Cur.l(x), L.Link.by_ticket(Ru.Cur.l(x), R.Fix.w(f), k)), e, next):
  match x hs g:
    case Ru.Cur{+t, +l, +d, +g0, +h0, +a0, +names, +b} Tuple{_, Tuple{+hw, Tuple{_, +hq}}} Tuple{tk, Tuple{+n, Tuple{+si, +hp}}}:
      +x1 = {Ru.Cur{t, l, d, g0, h0, a0, names, b} : Ru.Cur}
      went.done(f, x1, L.Link.drop(l, L.Link.by_ticket(l, R.Fix.w(f), k)), e, next, Wo.dropped(t, k), lent.dropped(t, k), hn, si, hp, Wo.drop(Ru.at(f, x1), k, hw, hq, n, tk, hj))

def go.none.rule(+f: R.Fix, +x: Ru.Cur, +e: Maybe<&2, L.Body>, +k: U32, -next: Nn.Talks(), g: Ru.Good(f, Ru.at(f, x), e), h: {Maybe.is_some(&2, Pa.Offer, Ro.Table.get(~Pa.Offer, W.work(Ru.Cur.t(x)), k)) == True{} : Bool} & next(Sa.stopped(Ru.Cur.t(x), k))) -> Went(f, x, L.Link.ended(Ru.Cur.l(x), k, L.Answer.local{}), e, next):
  match h:
    case Tuple{+a, hn}:
      go.none(Ro.Table.get(~Pa.Offer, W.work(Ru.Cur.t(x)), k), f, x, e, k, next, {==}, a, g, hn)

def go.drop.rule(+f: R.Fix, +x: Ru.Cur, +e: Maybe<&2, L.Body>, +k: U32, -next: Nn.Talks(), hs: Still(Ru.at(f, x)), g: Ru.Good(f, Ru.at(f, x), e), h: {Maybe.is_some(&2, Ro.Open, Ro.Table.get(~Ro.Open, W.open(Ru.Cur.t(x)), k)) == True{} : Bool} & next(Wo.dropped(Ru.Cur.t(x), k))) -> Went(f, x, L.Link.drop(Ru.Cur.l(x), L.Link.by_ticket(Ru.Cur.l(x), R.Fix.w(f), k)), e, next):
  match h:
    case Tuple{+a, hn}:
      go.drop(f, x, e, k, next, hs, g, a, hn)

# LAW: any note
def note(n: Ro.Note, +f: R.Fix, +x: Ru.Cur, +e: Maybe<&2, L.Body>, -next: Nn.Talks(), hs: Still(Ru.at(f, x)), +no: Su.Fa(L.Link.is_full(Ru.Cur.l(x))), g: Ru.Good(f, Ru.at(f, x), e), h: Ro.Note.is_right(n, R.Fix.r(f), R.Fix.main(f), Ru.Cur.t(x), next)) -> Went(f, x, L.Link.note(n, R.Fix.w(f), Ru.Cur.l(x)), e, next):
  match n:
    case Ro.Note.fork{+under, +k, +at}:
      go.fork(f, x, e, under, k, at, next, hs, no, g, fork.rule(Ru.Cur.t(x), R.Fix.r(f), R.Fix.main(f), under, k, at, next, h))
    case Ro.Note.ready{+k, +at}:
      go.ready(f, x, e, k, at, next, g, ready.rule(Ru.Cur.t(x), R.Fix.r(f), k, at, next, h))
    case Ro.Note.none{+k}:
      go.none.rule(f, x, e, k, next, g, none.rule(Ru.Cur.t(x), k, next, h))
    case Ro.Note.drop{+k}:
      go.drop.rule(f, x, e, k, next, hs, g, drop.rule(Ru.Cur.t(x), k, next, h))

# All of them
# -----------

def since.good(+f: R.Fix, -y: R.Fix, -e: Maybe<&2, L.Body>, g: Ru.Good(f, y, e)) -> S.Since(f, y) & Ru.Good(f, y, e):
  match g:
    case Tuple{tk, Tuple{n, Tuple{+si, hp}}}:
      Tuple{si, Tuple{tk, Tuple{n, Tuple{si, hp}}}}

def went.more(+f: R.Fix, +x: Ru.Cur, +z: Ru.Cur, +m: L.Link, +e: Maybe<&2, L.Body>, -next: Nn.Talks(), +a: {Ru.heap(z) == Ru.heap(x) : Ru.Heap()}, +el: {Ro.Talk.lent(Ru.Cur.t(z)) == Ro.Talk.lent(Ru.Cur.t(x)) : List<&2, Ro.Spot>}, h: Went(f, z, m, e, next)) -> Went(f, x, m, e, next):
  match h:
    case Tuple{+z2, Tuple{Tuple{b, Tuple{c, d}}, r}}:
      Tuple{z2, Tuple{Tuple{b, Tuple{Equal.trans(Ru.Heap(), Ru.heap(z2), Ru.heap(z), Ru.heap(x), c, a), Equal.trans(List<&2, Ro.Spot>, Ro.Talk.lent(Ru.Cur.t(z2)), Ro.Talk.lent(Ru.Cur.t(z)), Ro.Talk.lent(Ru.Cur.t(x)), d, el)}}, r}}

def notes.first(+n: Ro.Note, +rest: Nn.Notes(), +f: R.Fix, +x: Ru.Cur, +e: Maybe<&2, L.Body>, -next: Nn.Talks(), +hs: Still(f), +no: Su.Fa(L.Link.is_full(L.Link.notes(Con{n, rest}, R.Fix.w(f), Ru.Cur.l(x)))), g: S.Since(f, Ru.at(f, x)) & Ru.Good(f, Ru.at(f, x), e), h: Ro.Notes.are_right(Con{n, rest}, R.Fix.r(f), R.Fix.main(f), Ru.Cur.t(x), next)) ->
  Went(f, x, L.Link.note(n, R.Fix.w(f), Ru.Cur.l(x)), e, u => Ro.Notes.are_right(rest, R.Fix.r(f), R.Fix.main(f), u, next)):
  match g:
    case Tuple{+si, g1}:
      note(n, f, x, e, u => Ro.Notes.are_right(rest, R.Fix.r(f), R.Fix.main(f), u, next), still(f, x, hs, si), Gr.not_full(Ru.Cur.l(x), L.Link.notes(Con{n, rest}, R.Fix.w(f), Ru.Cur.l(x)), Gr.notes(Con{n, rest}, R.Fix.w(f), Ru.Cur.l(x)), no), g1, h)

# The next number of a call is free at each note
# ----------------------------------------------

def calls.free(-l: L.Link, -q: St.Mid, h: St.Fine(l, q, Nil{}, 0n, 0n)) -> Su.Free(~L.Call, L.Link.names(l), L.Link.calls(l)):
  match h:
    case Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{x, _}}}}, _}}:
      x

def now.free(+y: R.Fix, h: S.Now(y)) -> Mc.Free(R.Fix.l0(y)):
  match h:
    case Tuple{fl, _}:
      Su.next(~L.Call, L.Link.names(R.Fix.l0(y)), L.Link.calls(R.Fix.l0(y)), calls.free(R.Fix.l0(y), S.mid(y), fl))

def cur.free(+f: R.Fix, x: Ru.Cur, h: Mc.Free(R.Fix.l0(Ru.at(f, x)))) -> Mc.Free(Ru.Cur.l(x)):
  match x h:
    case Ru.Cur{_, _, _, _, _, _, _, _} h1:
      h1

def good.free(+f: R.Fix, +x: Ru.Cur, +e: Maybe<&2, L.Body>, g: Ru.Good(f, Ru.at(f, x), e)) -> Mc.Free(Ru.Cur.l(x)) & Ru.Good(f, Ru.at(f, x), e):
  match g:
    case Tuple{tk, Tuple{+n, r}}:
      Tuple{cur.free(f, x, now.free(Ru.at(f, x), n)), Tuple{tk, Tuple{n, r}}}

# after ns, and the numbers on the way
def All(+f: R.Fix, +x: Ru.Cur, +ns: Nn.Notes(), +e: Maybe<&2, L.Body>, next: Nn.Talks()) -> Type:
  Went(f, x, L.Link.notes(ns, R.Fix.w(f), Ru.Cur.l(x)), e, next) & Dt.Frees(ns, R.Fix.w(f), Ru.Cur.l(x))

def all.then(+f: R.Fix, +x: Ru.Cur, +z: Ru.Cur, +rest: Nn.Notes(), +m: L.Link, +e: Maybe<&2, L.Body>, -next: Nn.Talks(), +a: {Ru.Cur.l(z) == m : L.Link}, +b: {Ru.heap(z) == Ru.heap(x) : Ru.Heap()}, +el: {Ro.Talk.lent(Ru.Cur.t(z)) == Ro.Talk.lent(Ru.Cur.t(x)) : List<&2, Ro.Spot>}, h: All(f, z, rest, e, next)) ->
  Went(f, x, L.Link.notes(rest, R.Fix.w(f), m), e, next) & Dt.Frees(rest, R.Fix.w(f), m):
  match h:
    case Tuple{h1, fr}:
      Tuple{went.more(f, x, z, L.Link.notes(rest, R.Fix.w(f), m), e, next, b, el, (%a : Went(f, z, L.Link.notes(rest, R.Fix.w(f), _), e, next); h1)), (%a : Dt.Frees(rest, R.Fix.w(f), _); fr)}

def notes.next(+f: R.Fix, +x: Ru.Cur, +rest: Nn.Notes(), +m: L.Link, +e: Maybe<&2, L.Body>, -next: Nn.Talks(), +hs: Still(f), +no: Su.Fa(L.Link.is_full(L.Link.notes(rest, R.Fix.w(f), m))),
  h: Went(f, x, m, e, u => Ro.Notes.are_right(rest, R.Fix.r(f), R.Fix.main(f), u, next)), ih: @+z: Ru.Cur -> Su.Fa(L.Link.is_full(L.Link.notes(rest, R.Fix.w(f), Ru.Cur.l(z)))) -> Ru.Good(f, Ru.at(f, z), e) -> Ro.Notes.are_right(rest, R.Fix.r(f), R.Fix.main(f), Ru.Cur.t(z), next) -> All(f, z, rest, e, next)) ->
  Went(f, x, L.Link.notes(rest, R.Fix.w(f), m), e, next) & Dt.Frees(rest, R.Fix.w(f), m):
  match h:
    case Tuple{+z, Tuple{Tuple{+a, Tuple{+b, +el}}, Tuple{hn, g}}}:
      all.then(f, x, z, rest, m, e, next, a, b, el, ih(z)((%Equal.sym(L.Link, Ru.Cur.l(z), m, a) : Su.Fa(L.Link.is_full(L.Link.notes(rest, R.Fix.w(f), _))); no))(g)(hn))

def with.free(-A: Type, +n: Ro.Note, +rest: Nn.Notes(), +w: L.Who, +l: L.Link, +fr: Mc.Free(l), h: A & Dt.Frees(rest, w, L.Link.note(n, w, l))) -> A & Dt.Frees(Con{n, rest}, w, l):
  match h:
    case Tuple{a, b}:
      Tuple{a, Tuple{fr, b}}

def notes.of(-ns: Nn.Notes(), +f: R.Fix, +x: Ru.Cur, +e: Maybe<&2, L.Body>, -next: Nn.Talks(), -G: Type, g: Mc.Free(Ru.Cur.l(x)) & Ru.Good(f, Ru.at(f, x), e), k: Mc.Free(Ru.Cur.l(x)) -> Ru.Good(f, Ru.at(f, x), e) -> G) -> G:
  match g:
    case Tuple{a, b}:
      k(a)(b)

# LAW: the link takes all notes of a message in, and has a free number for each of them
def notes(ns: Nn.Notes(), +f: R.Fix, +x: Ru.Cur, +e: Maybe<&2, L.Body>, -next: Nn.Talks(), +hs: Still(f), +no: Su.Fa(L.Link.is_full(L.Link.notes(ns, R.Fix.w(f), Ru.Cur.l(x)))), g: Ru.Good(f, Ru.at(f, x), e), h: Ro.Notes.are_right(ns, R.Fix.r(f), R.Fix.main(f), Ru.Cur.t(x), next)) -> All(f, x, ns, e, next):
  match ns:
    case Nil{}:
      Tuple{Tuple{x, Tuple{Tuple{{==}, Tuple{{==}, {==}}}, Tuple{h, g}}}, Unit{}}
    case Con{+n, +rest}:
      notes.of(Con{n, rest}, f, x, e, next, All(f, x, Con{n, rest}, e, next), good.free(f, x, e, g), +fr => g1 =>
        with.free(Went(f, x, L.Link.notes(Con{n, rest}, R.Fix.w(f), Ru.Cur.l(x)), e, next), n, rest, R.Fix.w(f), Ru.Cur.l(x), fr, notes.next(f, x, rest, L.Link.note(n, R.Fix.w(f), Ru.Cur.l(x)), e, next, hs, no, notes.first(n, rest, f, x, e, next, hs, no, since.good(f, Ru.at(f, x), e, g1), h),
          (+z) => no2 => g2 => h2 => notes(rest, f, z, e, next, hs, no2, g2, h2))))

def all.went(-f: R.Fix, -x: Ru.Cur, -ns: Nn.Notes(), -e: Maybe<&2, L.Body>, -next: Nn.Talks(), h: All(f, x, ns, e, next)) -> Went(f, x, L.Link.notes(ns, R.Fix.w(f), Ru.Cur.l(x)), e, next):
  match h:
    case Tuple{a, _}:
      a

def all.frees(-f: R.Fix, -x: Ru.Cur, -ns: Nn.Notes(), -e: Maybe<&2, L.Body>, -next: Nn.Talks(), h: All(f, x, ns, e, next)) -> Dt.Frees(ns, R.Fix.w(f), Ru.Cur.l(x)):
  match h:
    case Tuple{_, a}:
      a
