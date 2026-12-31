# The notes of a message
# ======================
#
# One note after the other: an offer, a call that ends with a value or without, and an offer that is dropped.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../body.bend as Bo
import ../../partner.bend as Pa
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./ended.bend as En
import ./tokens.bend as Tk
import ./talk_steps.bend as Ts
import ./talk_says.bend as Sa
import ./rows.bend as R
import ./row_cancel.bend as Rd
import ./notes.bend as Nn
import ./supply.bend as Su9
import ./told_state.bend as S9
import ./told_word.bend as Wo9
import ./told_fork.bend as Fk9
import ./told_talk.bend as Tf9
import ./told_end.bend as Te9
import ./told_kids.bend as Kd9
import ./told_law.bend as Tl9
import ./grows.bend as Gr9
def So(b: Bool) -> Data:
  {b == True{} : Bool}

# the link m, the talk v and the order g, with all else as in y
def Noted(+y: R.Fix, +m: L.Link, -next: Nn.Talks()) -> Type:
  Sigma<Ro.Talk, v => Sigma<I.Ranks(), g => next(v) & Tk.Tokens(R.Fix.r(y), m, R.Fix.d(y)) & K.P2(S9.Now(Fk9.with(y, m, v, g)), S9.Since(y, Fk9.with(y, m, v, g)))>>

# What the law says of a note
# ---------------------------

def fork.rule(+r: Ro.Run, -main: Bool, +p: Maybe<&2, U32>, +k: U32, -at: U32, u: Ro.Talk, -next: Nn.Talks(), h: Ro.Told.fork(r, main, p, k, at, u, next)) ->
  {Ro.Parent.is_ok(main, p, W.work(u)) == True{} : Bool} & {Ro.Table.get(~Ro.Open, W.open(u), k) == None{} : Maybe<&2, Ro.Open>} & Sigma<Pa.Offer, o => {Ro.Item.offer(Ro.Table.get(~Bo.Item, W.sent(u), at)) == Some{o} : Maybe<&2, Pa.Offer>} & Ro.Offer.is_real(r, o) & next(Tf9.forked(u, k, Ro.Open{p, o}))>:
  match u:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      h

def ready.rule(+r: Ro.Run, +k: U32, -at: U32, u: Ro.Talk, -next: Nn.Talks(), h: Ro.Told.ready(r, k, at, u, next)) ->
  Sigma<Pa.Offer, o => Sigma<Fl.Val, v => {Ro.Table.get(~Pa.Offer, W.work(u), k) == Some{o} : Maybe<&2, Pa.Offer>} & {Ro.Item.value(Ro.Table.get(~Bo.Item, W.sent(u), at)) == Some{v} : Maybe<&2, Fl.Val>} & Ro.Offer.gives(r, o, v) & next(Sa.stopped(u, k))>>:
  match u:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      h

def none.rule(+k: U32, u: Ro.Talk, -next: Nn.Talks(), h: Ro.Told.none(k, u, next)) -> {Maybe.is_some(&2, Pa.Offer, Ro.Table.get(~Pa.Offer, W.work(u), k)) == True{} : Bool} & next(Sa.stopped(u, k)):
  match u:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      h

def drop.rule(+k: U32, u: Ro.Talk, -next: Nn.Talks(), h: Ro.Told.drop(k, u, next)) -> {Maybe.is_some(&2, Ro.Open, Ro.Table.get(~Ro.Open, W.open(u), k)) == True{} : Bool} & next(Wo9.dropped(u, k)):
  match u:
    case Ro.Talk{_, _, _, _, _, _, _, _}:
      h

def some.is(m: Maybe<&2, Pa.Offer>, h: So(Maybe.is_some(&2, Pa.Offer, m))) -> {m == Some{Maybe.default(&2, Pa.Offer, m, Pa.Offer{Nt.Fn.rt{0n}, Fl.Val.nil{}, Nil{}})} : Maybe<&2, Pa.Offer>}:
  match m:
    case Some{o}:
      {==}
    case None{}:
      K.ff({None{} == Some{Pa.Offer{Nt.Fn.rt{0n}, Fl.Val.nil{}, Nil{}}} : Maybe<&2, Pa.Offer>}, h)

# One note
# --------

def forked(+y: R.Fix, +m: L.Link, +v: Ro.Talk, -next: Nn.Talks(), hn: next(v), h: Fk9.Forked(y, m, v)) -> Noted(y, m, next):
  match h:
    case Tuple{+g, Tuple{tk, x}}:
      Tuple{v, Tuple{g, Tuple{hn, Tuple{tk, x}}}}

def ended(+y: R.Fix, +m: L.Link, +v: Ro.Talk, -next: Nn.Talks(), hn: next(v), h: Tk.Tokens(R.Fix.r(y), m, R.Fix.d(y)) & Wo9.Done(y, m, v)) -> Noted(y, m, next):
  match h:
    case Tuple{tk, x}:
      Tuple{v, Tuple{R.Fix.g(y), Tuple{hn, Tuple{tk, x}}}}

def good.of(a: Bool, -b: Bool, -l: L.Link, -d: I.Items(), -n: U32, h: So(a && b)) -> K.P2(So(b), So(a)):
  match a:
    case True{}:
      Tuple{h, {==}}
    case False{}:
      K.ff(K.P2(So(b), So(False{})), h)

def kid.good(+l: L.Link, +d: I.Items(), +n: U32, -v: Fl.Val, h: Kd9.Kid(l, d, n, v)) -> En.Good(L.Answer.value{n}, d, l):
  good.of(I.l.node(l, n), I.d.value(d, n), l, d, n, Kd9.kid.there(l, d, n, v, h))

def claim.of(r: Ro.Run, -o: Pa.Offer, -v: Fl.Val, h: Ro.Offer.gives(r, o, v)) -> Ro.Claim.holds(r, Ro.Claim.gives{o, v}):
  match r:
    case Ro.Run{_, _, _, _}:
      h

def kid.pay(+r: Ro.Run, -l: L.Link, +d: I.Items(), +n: U32, +v: Fl.Val, +o: Pa.Offer, h: Kd9.Kid(l, d, n, v), hg: Ro.Offer.gives(r, o, v)) -> Te9.Pay(r, d, o, L.Answer.value{n}):
  match h:
    case Tuple{e, _}:
      %Equal.sym(Maybe<&2, Fl.Val>, Ro.Item.value(I.item(d, n)), Some{v}, e) : Tk.Gives(r, Some{o}, _)
      claim.of(r, o, v, hg)

def fork.one(+y: R.Fix, +p: Maybe<&2, U32>, +t: U32, +at: U32, -next: Nn.Talks(), +hw: So(Bool.not(L.Who.is_same(R.Fix.w(y), L.Who.out{}))), +hm: Rd.Mains(y), +hd: So(Bool.not(I.s.dead(R.Fix.l0(y), L.Who.out{}))), +no: Su9.Fa(L.Link.is_full(R.Fix.l0(y))), +nw: S9.Now(y), tk: Tk.Tokens(R.Fix.r(y), R.Fix.l0(y), R.Fix.d(y)), h: {Ro.Parent.is_ok(R.Fix.main(y), p, W.work(R.Fix.t(y))) == True{} : Bool} & {Ro.Table.get(~Ro.Open, W.open(R.Fix.t(y)), t) == None{} : Maybe<&2, Ro.Open>} & Sigma<Pa.Offer, o => {Ro.Item.offer(Ro.Table.get(~Bo.Item, W.sent(R.Fix.t(y)), at)) == Some{o} : Maybe<&2, Pa.Offer>} & Ro.Offer.is_real(R.Fix.r(y), o) & next(Tf9.forked(R.Fix.t(y), t, Ro.Open{p, o}))>) -> Noted(y, L.Link.fork(R.Fix.l0(y), R.Fix.w(y), p, t, at), next):
  match h:
    case Tuple{+a, Tuple{+b, Tuple{+o, Tuple{+e, Tuple{hr, hn}}}}}:
      forked(y, L.Link.fork(R.Fix.l0(y), R.Fix.w(y), p, t, at), Tf9.forked(R.Fix.t(y), t, Ro.Open{p, o}), next, hn, Fk9.fork(y, p, t, at, o, hw, hm, hd, no, nw, tk, a, b, e, hr))

def ready.at(+y: R.Fix, +c: U32, +at: U32, -next: Nn.Talks(), +nw: S9.Now(y), tk: Tk.Tokens(R.Fix.r(y), R.Fix.l0(y), R.Fix.d(y)), +o: Pa.Offer, +v: Fl.Val, +a: {Ro.Table.get(~Pa.Offer, W.work(R.Fix.t(y)), c) == Some{o} : Maybe<&2, Pa.Offer>}, hg: Ro.Offer.gives(R.Fix.r(y), o, v), hn: next(Sa.stopped(R.Fix.t(y), c)), +k: Kd9.Kid(R.Fix.l0(y), R.Fix.d(y), L.Link.node(R.Fix.l0(y), R.Fix.w(y), at), v)) -> Noted(y, L.Link.ended(R.Fix.l0(y), c, L.Answer.value{L.Link.node(R.Fix.l0(y), R.Fix.w(y), at)}), next):
  ended(y, L.Link.ended(R.Fix.l0(y), c, L.Answer.value{L.Link.node(R.Fix.l0(y), R.Fix.w(y), at)}), Sa.stopped(R.Fix.t(y), c), next, hn, Te9.ended(y, c, L.Answer.value{L.Link.node(R.Fix.l0(y), R.Fix.w(y), at)}, o, a, nw, kid.good(R.Fix.l0(y), R.Fix.d(y), L.Link.node(R.Fix.l0(y), R.Fix.w(y), at), v, k), kid.pay(R.Fix.r(y), R.Fix.l0(y), R.Fix.d(y), L.Link.node(R.Fix.l0(y), R.Fix.w(y), at), v, o, k, hg), tk))

def ready.one(+y: R.Fix, +c: U32, +at: U32, -next: Nn.Talks(), +nw: S9.Now(y), tk: Tk.Tokens(R.Fix.r(y), R.Fix.l0(y), R.Fix.d(y)), h: Sigma<Pa.Offer, o => Sigma<Fl.Val, v => {Ro.Table.get(~Pa.Offer, W.work(R.Fix.t(y)), c) == Some{o} : Maybe<&2, Pa.Offer>} & {Ro.Item.value(Ro.Table.get(~Bo.Item, W.sent(R.Fix.t(y)), at)) == Some{v} : Maybe<&2, Fl.Val>} & Ro.Offer.gives(R.Fix.r(y), o, v) & next(Sa.stopped(R.Fix.t(y), c))>>) -> Noted(y, L.Link.ended(R.Fix.l0(y), c, L.Answer.value{L.Link.node(R.Fix.l0(y), R.Fix.w(y), at)}), next):
  match h:
    case Tuple{+o, Tuple{+v, Tuple{+a, Tuple{+e, Tuple{hg, hn}}}}}:
      ready.at(y, c, at, next, nw, tk, o, v, a, hg, hn, Kd9.kid(R.Fix.l0(y), R.Fix.w(y), R.Fix.d(y), R.Fix.g(y), I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Some{R.Fix.w(y)}, I.Due{None{}, Some{S9.row(R.Fix.w(y))}}}, Wo9.now.spots(y, nw), R.Fix.t(y), Wo9.now.talks(y, nw), at, v, e))

def none.one(+y: R.Fix, +c: U32, -next: Nn.Talks(), +nw: S9.Now(y), tk: Tk.Tokens(R.Fix.r(y), R.Fix.l0(y), R.Fix.d(y)), h: {Maybe.is_some(&2, Pa.Offer, Ro.Table.get(~Pa.Offer, W.work(R.Fix.t(y)), c)) == True{} : Bool} & next(Sa.stopped(R.Fix.t(y), c))) -> Noted(y, L.Link.ended(R.Fix.l0(y), c, L.Answer.local{}), next):
  match h:
    case Tuple{+a, hn}:
      ended(y, L.Link.ended(R.Fix.l0(y), c, L.Answer.local{}), Sa.stopped(R.Fix.t(y), c), next, hn, Te9.ended(y, c, L.Answer.local{}, Maybe.default(&2, Pa.Offer, Ro.Table.get(~Pa.Offer, W.work(R.Fix.t(y)), c), Pa.Offer{Nt.Fn.rt{0n}, Fl.Val.nil{}, Nil{}}), some.is(Ro.Table.get(~Pa.Offer, W.work(R.Fix.t(y)), c), a), nw, Unit{}, Unit{}, tk))

def drop.one(+y: R.Fix, +t: U32, -next: Nn.Talks(), +hw: So(Bool.not(L.Who.is_same(R.Fix.w(y), L.Who.out{}))), +hq: {W.wait(R.Fix.t(y)) == Ro.Wait.none{} : Ro.Wait}, +nw: S9.Now(y), tk: Tk.Tokens(R.Fix.r(y), R.Fix.l0(y), R.Fix.d(y)), h: {Maybe.is_some(&2, Ro.Open, Ro.Table.get(~Ro.Open, W.open(R.Fix.t(y)), t)) == True{} : Bool} & next(Wo9.dropped(R.Fix.t(y), t))) -> Noted(y, L.Link.drop(R.Fix.l0(y), L.Link.by_ticket(R.Fix.l0(y), R.Fix.w(y), t)), next):
  match h:
    case Tuple{+a, hn}:
      ended(y, L.Link.drop(R.Fix.l0(y), L.Link.by_ticket(R.Fix.l0(y), R.Fix.w(y), t)), Wo9.dropped(R.Fix.t(y), t), next, hn, Wo9.drop(y, t, hw, hq, nw, tk, a))

def note(n: Ro.Note, +y: R.Fix, -next: Nn.Talks(), +hw: So(Bool.not(L.Who.is_same(R.Fix.w(y), L.Who.out{}))), +hm: Rd.Mains(y), +hd: So(Bool.not(I.s.dead(R.Fix.l0(y), L.Who.out{}))), +hq: {W.wait(R.Fix.t(y)) == Ro.Wait.none{} : Ro.Wait}, +no: Su9.Fa(L.Link.is_full(R.Fix.l0(y))), +nw: S9.Now(y), tk: Tk.Tokens(R.Fix.r(y), R.Fix.l0(y), R.Fix.d(y)), h: Ro.Note.is_right(n, R.Fix.r(y), R.Fix.main(y), R.Fix.t(y), next)) -> Noted(y, L.Link.note(n, R.Fix.w(y), R.Fix.l0(y)), next):
  match n:
    case Ro.Note.fork{+p, +t, +at}:
      fork.one(y, p, t, at, next, hw, hm, hd, no, nw, tk, fork.rule(R.Fix.r(y), R.Fix.main(y), p, t, at, R.Fix.t(y), next, h))
    case Ro.Note.ready{+c, +at}:
      ready.one(y, c, at, next, nw, tk, ready.rule(R.Fix.r(y), c, at, R.Fix.t(y), next, h))
    case Ro.Note.none{+c}:
      none.one(y, c, next, nw, tk, none.rule(c, R.Fix.t(y), next, h))
    case Ro.Note.drop{+t}:
      drop.one(y, t, next, hw, hq, nw, tk, drop.rule(t, R.Fix.t(y), next, h))

# What stays
# ----------

def aside.main(a: Tl9.Aside) -> Bool:
  match a:
    case Tl9.Aside{x, _, _, _, _, _, _, _}:
      x

def aside.dead(a: Tl9.Aside) -> Bool:
  match a:
    case Tl9.Aside{_, _, _, _, _, x, _, _}:
      Fk9.Dead(x)

def main.is(l: L.Link, -w: L.Who) -> {aside.main(Tl9.aside(l, w)) == L.Link.main(l) : Bool}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def dead.is(l: L.Link, w: L.Who, hw: So(Bool.not(L.Who.is_same(w, L.Who.out{})))) -> {aside.dead(Tl9.aside(l, w)) == I.s.dead(l, L.Who.out{}) : Bool}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, x}, _, _, _, _, _} L.Who.out{}:
      K.ff({False{} == x : Bool}, hw)

def since.aside(+f: R.Fix, +y: R.Fix, s: S9.Since(f, y)) -> {Tl9.aside(R.Fix.l0(y), R.Fix.w(f)) == Tl9.aside(R.Fix.l0(f), R.Fix.w(f)) : Tl9.Aside}:
  match s:
    case Tuple{Tuple{a, _}, _}:
      a

def since.kin(+f: R.Fix, +y: R.Fix, s: S9.Since(f, y)) -> S9.Kin(R.Fix.t(f), R.Fix.t(y)):
  match s:
    case Tuple{_, Tuple{_, a}}:
      a

# LAW: w is main or not, as before
def mains(+y: R.Fix, +m: L.Link, +v: Ro.Talk, +g: I.Ranks(), +s: S9.Since(y, Fk9.with(y, m, v, g)), hm: Rd.Mains(y)) -> Rd.Mains(Fk9.with(y, m, v, g)):
  %Equal.trans(Bool, L.Link.main(R.Fix.l0(y)), aside.main(Tl9.aside(m, R.Fix.w(y))), L.Link.main(m), Equal.trans(Bool, L.Link.main(R.Fix.l0(y)), aside.main(Tl9.aside(R.Fix.l0(y), R.Fix.w(y))), aside.main(Tl9.aside(m, R.Fix.w(y))), Equal.sym(Bool, aside.main(Tl9.aside(R.Fix.l0(y), R.Fix.w(y))), L.Link.main(R.Fix.l0(y)), main.is(R.Fix.l0(y), R.Fix.w(y))), Equal.sym(Bool, aside.main(Tl9.aside(m, R.Fix.w(y))), aside.main(Tl9.aside(R.Fix.l0(y), R.Fix.w(y))), Equal.cong(Tl9.Aside, Bool, z => aside.main(z), Tl9.aside(m, R.Fix.w(y)), Tl9.aside(R.Fix.l0(y), R.Fix.w(y)), since.aside(y, Fk9.with(y, m, v, g), s)))), main.is(m, R.Fix.w(y))) : {R.Fix.main(y) == _ && L.Who.is_same(R.Fix.w(y), L.Who.one{}) : Bool}
  hm

# LAW: the outside still lives
def lives(+y: R.Fix, +m: L.Link, +v: Ro.Talk, +g: I.Ranks(), +s: S9.Since(y, Fk9.with(y, m, v, g)), +hw: So(Bool.not(L.Who.is_same(R.Fix.w(y), L.Who.out{}))), hd: So(Bool.not(I.s.dead(R.Fix.l0(y), L.Who.out{})))) -> So(Bool.not(I.s.dead(m, L.Who.out{}))):
  %dead.is(m, R.Fix.w(y), hw) : So(Bool.not(_))
  %Equal.sym(Tl9.Aside, Tl9.aside(m, R.Fix.w(y)), Tl9.aside(R.Fix.l0(y), R.Fix.w(y)), since.aside(y, Fk9.with(y, m, v, g), s)) : So(Bool.not(aside.dead(_)))
  %Equal.sym(Bool, aside.dead(Tl9.aside(R.Fix.l0(y), R.Fix.w(y))), I.s.dead(R.Fix.l0(y), L.Who.out{}), dead.is(R.Fix.l0(y), R.Fix.w(y), hw)) : So(Bool.not(_))
  hd

# LAW: the talk of w still waits for nothing
def rests(+y: R.Fix, +m: L.Link, +v: Ro.Talk, +g: I.Ranks(), +s: S9.Since(y, Fk9.with(y, m, v, g)), hq: {W.wait(R.Fix.t(y)) == Ro.Wait.none{} : Ro.Wait}) -> {W.wait(v) == Ro.Wait.none{} : Ro.Wait}:
  Equal.trans(Ro.Wait, W.wait(v), W.wait(R.Fix.t(y)), Ro.Wait.none{}, S9.kin.wait(R.Fix.t(y), v, since.kin(y, Fk9.with(y, m, v, g), s)), hq)

# LAW: no number was given twice, as there is one left at the end
def free(+ns: List<&2, Ro.Note>, +l: L.Link, +w: L.Who, +no: Su9.Fa(L.Link.is_full(L.Link.notes(ns, w, l)))) -> Su9.Fa(L.Link.is_full(l)):
  Su9.since.not(L.Link.names(l), L.Link.names(L.Link.notes(ns, w, l)), Gr9.notes(ns, w, l), no)

# All of them
# -----------

def same(+y: R.Fix) -> S9.Since(y, Fk9.with(y, R.Fix.l0(y), R.Fix.t(y), R.Fix.g(y))):
  Tuple{S9.beside.calls(R.Fix.w(y), R.Fix.d(y), R.Fix.l0(y), R.Fix.b(y), R.Fix.l0(y), {==}, Ts.others.hush(R.Fix.d(y), R.Fix.l0(y), R.Fix.l0(y), R.Fix.w(y), {==}), R.older.calls(R.Fix.l0(y), R.Fix.l0(y), {==})), Tuple{{==}, {==}}}

def then(+y: R.Fix, +m: L.Link, +v: Ro.Talk, +g: I.Ranks(), +z: L.Link, -next: Nn.Talks(), +s: S9.Since(y, Fk9.with(y, m, v, g)), h: Noted(Fk9.with(y, m, v, g), z, next)) -> Noted(y, z, next):
  match h:
    case Tuple{+v2, Tuple{+g2, Tuple{hn, Tuple{tk, Tuple{nw, s2}}}}}:
      Tuple{v2, Tuple{g2, Tuple{hn, Tuple{tk, Tuple{nw, S9.since.then(y, Fk9.with(y, m, v, g), Fk9.with(y, z, v2, g2), {==}, s, s2)}}}}}

def more(+y: R.Fix, +m: L.Link, +rest: List<&2, Ro.Note>, -next: Nn.Talks(), +hw: So(Bool.not(L.Who.is_same(R.Fix.w(y), L.Who.out{}))), +hm: Rd.Mains(y), +hd: So(Bool.not(I.s.dead(R.Fix.l0(y), L.Who.out{}))), +hq: {W.wait(R.Fix.t(y)) == Ro.Wait.none{} : Ro.Wait}, +no: Su9.Fa(L.Link.is_full(L.Link.notes(rest, R.Fix.w(y), m))),
  h: Noted(y, m, u => Ro.Notes.are_right(rest, R.Fix.r(y), R.Fix.main(y), u, next)), ih: @+x: R.Fix -> So(Bool.not(L.Who.is_same(R.Fix.w(x), L.Who.out{}))) -> Rd.Mains(x) -> So(Bool.not(I.s.dead(R.Fix.l0(x), L.Who.out{}))) -> {W.wait(R.Fix.t(x)) == Ro.Wait.none{} : Ro.Wait} -> Su9.Fa(L.Link.is_full(L.Link.notes(rest, R.Fix.w(x), R.Fix.l0(x)))) -> S9.Now(x) -> Tk.Tokens(R.Fix.r(x), R.Fix.l0(x), R.Fix.d(x)) -> Ro.Notes.are_right(rest, R.Fix.r(x), R.Fix.main(x), R.Fix.t(x), next) -> Noted(x, L.Link.notes(rest, R.Fix.w(x), R.Fix.l0(x)), next)) -> Noted(y, L.Link.notes(rest, R.Fix.w(y), m), next):
  match h:
    case Tuple{+v, Tuple{+g, Tuple{hn, Tuple{tk, Tuple{+nw, +s}}}}}:
      then(y, m, v, g, L.Link.notes(rest, R.Fix.w(y), m), next, s, ih(Fk9.with(y, m, v, g))(hw)(mains(y, m, v, g, s, hm))(lives(y, m, v, g, s, hw, hd))(rests(y, m, v, g, s, hq))(no)(nw)(tk)(hn))

# LAW: all notes of a role
def notes(ns: List<&2, Ro.Note>, +y: R.Fix, -next: Nn.Talks(), +hw: So(Bool.not(L.Who.is_same(R.Fix.w(y), L.Who.out{}))), +hm: Rd.Mains(y), +hd: So(Bool.not(I.s.dead(R.Fix.l0(y), L.Who.out{}))), +hq: {W.wait(R.Fix.t(y)) == Ro.Wait.none{} : Ro.Wait}, +no: Su9.Fa(L.Link.is_full(L.Link.notes(ns, R.Fix.w(y), R.Fix.l0(y)))), +nw: S9.Now(y), tk: Tk.Tokens(R.Fix.r(y), R.Fix.l0(y), R.Fix.d(y)), h: Ro.Notes.are_right(ns, R.Fix.r(y), R.Fix.main(y), R.Fix.t(y), next)) -> Noted(y, L.Link.notes(ns, R.Fix.w(y), R.Fix.l0(y)), next):
  match ns:
    case Nil{}:
      Tuple{R.Fix.t(y), Tuple{R.Fix.g(y), Tuple{h, Tuple{tk, Tuple{nw, same(y)}}}}}
    case Con{+n, +rest}:
      more(y, L.Link.note(n, R.Fix.w(y), R.Fix.l0(y)), rest, next, hw, hm, hd, hq, no, note(n, y, u => Ro.Notes.are_right(rest, R.Fix.r(y), R.Fix.main(y), u, next), hw, hm, hd, hq, Su9.since.not(L.Link.names(R.Fix.l0(y)), L.Link.names(L.Link.note(n, R.Fix.w(y), R.Fix.l0(y))), Gr9.note(n, R.Fix.w(y), R.Fix.l0(y)), free(rest, L.Link.note(n, R.Fix.w(y), R.Fix.l0(y)), R.Fix.w(y), no)), nw, tk, h),
        +x => +a => +b => +c => +e => +f => +g => t => k => notes(rest, x, next, a, b, c, e, f, g, t, k))
