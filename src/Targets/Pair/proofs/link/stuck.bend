# When the pair waits
# ===================
#
# The pair waits when a role is stuck and nobody else can go on. Then it has an offer at the outside, so there is something to wait for.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./atoms.bend as At
import ./traces.bend as Tc
import ./sees.bend as Se
import ./talks.bend as Ta
import ./waits.bend as Wt
import ./row_shut.bend as Rh
import ./row_cut.bend as Rc
import ./row_submit.bend as Su
import ./outside.bend as Ot
import ./message_make.bend as Me
import ./near.bend as Nr
import ./out_waits.bend as Oq

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# what is known of a role that lives
def Rl(+l: L.Link, -d: I.Items(), +w: L.Who, -u: Ro.Talk) -> Data:
  W.Unless(I.s.dead(l, w), K.P2(Ta.Talks(l, d, w, u), {I.is.waiting(I.s.runs(l, w), L.Side.wait(L.Link.side(l, w)), W.wait(u), W.open(u), l) == True{} : Bool}))

# One open offer
# --------------

def key(os: Ro.Table(Ro.Open)) -> U32:
  match os:
    case Nil{}:
      0
    case Con{Ro.Row{k, _}, _}:
      k

def key.has(os: Ro.Table(Ro.Open), h: So(L.Us.are(Ro.Opens.names(os)))) -> So(Maybe.is_some(&2, Ro.Open, Ro.Table.get(~Ro.Open, os, key(os)))):
  match os:
    case Nil{}:
      h
    case Con{Ro.Row{+k, +x}, +r}:
      %Equal.sym(Bool, U32.is_eq(k, k), True{}, At.eq.refl(k)) : So(Maybe.is_some(&2, Ro.Open, Bool.pick(Maybe<&2, Ro.Open>, _, Some{x}, Ro.Table.get(~Ro.Open, r, k))))
      {==}

def two.first(a: Bool, b: Bool, c: Bool, h: So(a && (b && c))) -> So(a && b):
  match a b c:
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} False{} _:
      h
    case False{} _ _:
      h

def Way(m: Maybe<&2, U32>, +l: L.Link, +w: L.Who) -> Data:
  match m:
    case None{}:
      Empty
    case Some{+c}:
      So(I.c.open(l, c) && I.c.from(l, c, w))

def no.way(h: So(False{})) -> Empty:
  K.ff(Empty, h)

def way(m: Maybe<&2, U32>, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +w: L.Who, +k: U32, +old: W.Spots(y => I.Local(l, d, g, I.X.none(), y)), +e: {Se.tick(l, w, k) == m : Maybe<&2, U32>}, h: So(Maybe.is_some(&2, Ro.Open, I.role.open(d, l, w, k)))) -> Way(m, l, w):
  match m:
    case None{}:
      no.way((%e : So(Maybe.is_some(&2, Ro.Open, I.by(U32, Ro.Open, _, c => I.by(L.Call, Ro.Open, I.call(l, c), (+x) => I.opened(L.Call.under(x), I.offer(d, x)))))); h))
    case Some{+c}:
      two.first(I.c.open(l, c), I.c.from(l, c, w), I.c.ticket(l, c, k), Equal.trans(Bool, I.c.open(l, c) && (I.c.from(l, c, w) && I.c.ticket(l, c, k)), Se.is_of(Tc.opn(l, c), w, k), True{}, Se.of.opn(l, c, w, k), Se.names(l, d, g, I.X.none(), old, w, k, c, e)))

# The role is stuck
# -----------------

def On(x: L.Wait, +v: Ro.Talk) -> Data:
  match x:
    case L.Wait.named{+cs, _}:
      K.P2(So(Ro.Opens.have_all(cs, W.open(v))), So(Ro.List.has_one(Ro.Opens.names(W.open(v)))))
    case L.Wait.any{}:
      So(Ro.List.has_one(Ro.Opens.names(W.open(v))))
    case _:
      Unit

type Nm is Data:
  Nm{l: L.Link, d: I.Items(), g: I.Ranks(), w: L.Who, cs: L.Us(), wake: L.Us(), v: Ro.Talk}

def named.know(q: Nm) -> Data:
  match q:
    case Nm{+l, +d, +g, +w, +cs, +wake, +v}:
      K.P2(W.Spots(y => I.Local(l, d, g, I.X.none(), y)), K.P2({L.Side.wait(L.Link.side(l, w)) == L.Wait.named{cs, wake} : L.Wait}, K.P2(So(Bool.not(I.s.runs(l, w))), K.P2(So(Bool.not(L.Side.hears(L.Link.side(l, w)))), K.P2(Nr.Far(l, w, L.Side.wait(L.Link.side(l, w))), K.P2(Me.Talks(l, d, v), So(Bool.not(L.News.is_some(L.Side.news(L.Link.side(l, L.Who.out{})))))))))))

def named.goal(q: Nm, +j: U32) -> Data:
  match q:
    case Nm{_, _, _, _, +cs, _, +v}:
      So(Tt.so(I.has(cs, j), Ro.Opens.have(W.open(v), j)))

def named.each(+q: Nm, +hs: named.know(q), +j: U32) -> named.goal(q, j):
  match q hs:
    case Nm{+l, +d, +g, +w, +cs, +wake, +v} Tuple{+old, Tuple{+hx, Tuple{+hr, Tuple{+hh, Tuple{+hf, Tuple{+ht, +hn}}}}}}:
      Ot.if.so(I.has(cs, j), Ro.Opens.have(W.open(v), j), a => Oq.goes.out(l, d, g, j, v, ht, old, hn, Oq.by.name(l, d, g, w, cs, wake, j, old, hx, hr, hh, Ev.out(i => So(Tt.so(I.c.open(l, i) && (I.c.from(l, i, w) && (I.c.silent(l, i) && I.c.near(l, i))), Bool.not(I.has(I.Wait.names(L.Side.wait(L.Link.side(l, w))), i) || L.Wait.is_any(L.Side.wait(L.Link.side(l, w)))))), hf, j), a)))

def first.of(cs: L.Us(), +os: Ro.Table(Ro.Open), h: So(L.Us.are(cs)), f: So(Ro.Opens.have_all(cs, os))) -> So(Ro.List.has_one(Ro.Opens.names(os))):
  match cs:
    case Nil{}:
      K.ff(So(Ro.List.has_one(Ro.Opens.names(os))), h)
    case Con{+c, +r}:
      Oq.some.name(os, c, Wt.and.l(Ro.Opens.have(os, c), Ro.Opens.have_all(r, os), f))

def with.all(cs: L.Us(), +os: Ro.Table(Ro.Open), h: So(L.Us.are(cs)), +f: So(Ro.Opens.have_all(cs, os))) -> K.P2(So(Ro.Opens.have_all(cs, os)), So(Ro.List.has_one(Ro.Opens.names(os)))):
  Tuple{f, first.of(cs, os, h, f)}

def names.are(y: Ro.Wait, +cs: L.Us(), -wk: L.Us(), -os: Ro.Table(Ro.Open), +l: L.Link, h: So(I.is.waiting(False{}, L.Wait.named{cs, wk}, y, os, l))) -> So(L.Us.are(cs)):
  match y:
    case Ro.Wait.any{+ts}:
      Wt.and.l(L.Us.are(cs), I.Us.are_one(I.tickets(cs, l, Nil{}), ts), h)
    case Ro.Wait.none{}:
      K.ff(So(L.Us.are(cs)), h)
    case Ro.Wait.begin{}:
      K.ff(So(L.Us.are(cs)), h)
    case Ro.Wait.response{}:
      K.ff(So(L.Us.are(cs)), h)

def one.are(a: L.Us(), b: L.Us(), h: So(L.Us.are(b) && I.Us.are_one(a, b))) -> So(L.Us.are(a)):
  match a b:
    case Con{_, _} _:
      {==}
    case Nil{} Nil{}:
      h
    case Nil{} Con{_, _}:
      h

def any.are(y: Ro.Wait, +os: Ro.Table(Ro.Open), +l: L.Link, h: So(I.is.waiting(False{}, L.Wait.any{}, y, os, l))) -> So(L.Us.are(Ro.Opens.names(os))):
  match y:
    case Ro.Wait.any{+ts}:
      one.are(Ro.Opens.names(os), ts, h)
    case Ro.Wait.none{}:
      K.ff(So(L.Us.are(Ro.Opens.names(os))), h)
    case Ro.Wait.begin{}:
      K.ff(So(L.Us.are(Ro.Opens.names(os))), h)
    case Ro.Wait.response{}:
      K.ff(So(L.Us.are(Ro.Opens.names(os))), h)

def any.one(m: Maybe<&2, U32>, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +w: L.Who, +v: Ro.Talk, +old: W.Spots(y => I.Local(l, d, g, I.X.none(), y)), +hx: {L.Side.wait(L.Link.side(l, w)) == L.Wait.any{} : L.Wait}, +hh: So(Bool.not(L.Side.hears(L.Link.side(l, w)))), +hf: Nr.Far(l, w, L.Side.wait(L.Link.side(l, w))), +ht: Me.Talks(l, d, v), +hn: So(Bool.not(L.News.is_some(L.Side.news(L.Link.side(l, L.Who.out{}))))), h: Way(m, l, w)) -> So(Ro.List.has_one(Ro.Opens.names(W.open(v)))):
  match m:
    case None{}:
      Empty.absurd(So(Ro.List.has_one(Ro.Opens.names(W.open(v)))), h)
    case Some{+c}:
      Oq.some.name(W.open(v), c, Oq.goes.out(l, d, g, c, v, ht, old, hn, Oq.by.any(l, d, g, w, c, old, hx, hh, Ev.out(i => So(Tt.so(I.c.open(l, i) && (I.c.from(l, i, w) && (I.c.silent(l, i) && I.c.near(l, i))), Bool.not(I.has(I.Wait.names(L.Side.wait(L.Link.side(l, w))), i) || L.Wait.is_any(L.Side.wait(L.Link.side(l, w)))))), hf, c), h)))

def stuck.at(x: L.Wait, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +w: L.Who, +u: Ro.Talk, +v: Ro.Talk, +old: W.Spots(y => I.Local(l, d, g, I.X.none(), y)), +hx: {L.Side.wait(L.Link.side(l, w)) == x : L.Wait}, +hr: So(Bool.not(I.s.runs(l, w))), +hh: So(Bool.not(L.Side.hears(L.Link.side(l, w)))), +hf: Nr.Far(l, w, L.Side.wait(L.Link.side(l, w))), +ht: Me.Talks(l, d, v), +hn: So(Bool.not(L.News.is_some(L.Side.news(L.Link.side(l, L.Who.out{}))))), +hu: Ta.Talks(l, d, w, u), hw: So(I.is.waiting(False{}, x, W.wait(u), W.open(u), l))) -> On(x, v):
  match x:
    case L.Wait.none{}:
      Unit{}
    case L.Wait.user{}:
      Unit{}
    case L.Wait.named{+cs, +wake}:
      with.all(cs, W.open(v), names.are(W.wait(u), cs, wake, W.open(u), l, hw), Oq.all.open(cs, W.open(v), Ev.in(~Nm, ~named.know, ~named.goal, ~named.each, Nm{l, d, g, w, cs, wake, v}, Tuple{old, Tuple{hx, Tuple{hr, Tuple{hh, Tuple{hf, Tuple{ht, hn}}}}}})))
    case L.Wait.any{}:
      +k = {key(W.open(u)) : U32}
      any.one(Se.tick(l, w, k), l, d, g, w, v, old, hx, hh, hf, ht, hn, way(Se.tick(l, w, k), l, d, g, w, k, old, {==}, (%Rh.open.at(l, d, w, u, hu, k) : So(Maybe.is_some(&2, Ro.Open, _)); key.has(W.open(u), any.are(W.wait(u), W.open(u), l, hw)))))

def lives(b: Bool, r: Bool, -G: Data, -H: Bool -> Data, hb: So(Bool.not(b)), hr: So(Bool.not(r)), h: W.Unless(b, K.P2(G, H(r)))) -> K.P2(G, H(False{})):
  match b r:
    case False{} False{}:
      h
    case True{} _:
      K.ff(K.P2(G, H(False{})), hb)
    case False{} True{}:
      K.ff(K.P2(G, H(False{})), hr)

def stuck.of(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +w: L.Who, +u: Ro.Talk, +v: Ro.Talk, +old: W.Spots(y => I.Local(l, d, g, I.X.none(), y)), +hr: So(Bool.not(I.s.runs(l, w))), +hh: So(Bool.not(L.Side.hears(L.Link.side(l, w)))), +hf: Nr.Far(l, w, L.Side.wait(L.Link.side(l, w))), +ht: Me.Talks(l, d, v), +hn: So(Bool.not(L.News.is_some(L.Side.news(L.Link.side(l, L.Who.out{}))))), h: K.P2(Ta.Talks(l, d, w, u), So(I.is.waiting(False{}, L.Side.wait(L.Link.side(l, w)), W.wait(u), W.open(u), l)))) -> On(L.Side.wait(L.Link.side(l, w)), v):
  match h:
    case Tuple{+hu, +hw}:
      stuck.at(L.Side.wait(L.Link.side(l, w)), l, d, g, w, u, v, old, {==}, hr, hh, hf, ht, hn, hu, hw)

# LAW: a stuck role waits for what the pair offers
def stuck(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +w: L.Who, +u: Ro.Talk, +v: Ro.Talk, +old: W.Spots(y => I.Local(l, d, g, I.X.none(), y)), +hs: So(Nr.Stuck(l, w)), +hf: Nr.Far(l, w, L.Side.wait(L.Link.side(l, w))), +ht: Me.Talks(l, d, v), +hn: So(Bool.not(L.News.is_some(L.Side.news(L.Link.side(l, L.Who.out{}))))), +hu: Rl(l, d, w, u)) -> On(L.Side.wait(L.Link.side(l, w)), v):
  +a = {Wt.and.l(L.Side.is_idle(L.Link.side(l, w)), Bool.not(L.Side.hears(L.Link.side(l, w))), hs) : So(L.Side.is_idle(L.Link.side(l, w)))}
  +hr = {Su.runs.no(L.Link.side(l, w), a) : So(Bool.not(I.s.runs(l, w)))}
  stuck.of(l, d, g, w, u, v, old, hr, Wt.and.r(L.Side.is_idle(L.Link.side(l, w)), Bool.not(L.Side.hears(L.Link.side(l, w))), hs), hf, ht, hn,
    lives(I.s.dead(l, w), I.s.runs(l, w), Ta.Talks(l, d, w, u), r => So(I.is.waiting(r, L.Side.wait(L.Link.side(l, w)), W.wait(u), W.open(u), l)), Rc.dead.no(L.Link.side(l, w), a), hr, hu))
