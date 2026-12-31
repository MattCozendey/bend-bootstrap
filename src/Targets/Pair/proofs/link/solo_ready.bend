# When main rests, all that the message needs is there
# ====================================================
#
# From what whole.bend says of the link and of the talk of main: the premise Ready of solo_goes.bend. a: the talk of main.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/taut.bend as Tt
import ../../body.bend as Bo
import ../../partner.bend as Pa
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./every.bend as Ev
import ./keys.bend as Ks
import ./gets.bend as Ge
import ./whole.bend as W
import ./marks.bend as Ma
import ./looks.bend as Lk
import ./goes.bend as G
import ./goes_end.bend as En
import ./goes_main.bend as Gm
import ./solo.bend as So0
import ./solo_goes.bend as Sg
import ./solo_waits.bend as Sw
import ./solo_owns.bend as Sn

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# LAW: main is stuck, as Start.law of goes.bend says when main does not run after its start
def Ready.law(+l: L.Link, +d: I.Items(), +g: I.Ranks(), -a: Ro.Talk) -> Type:
  W.Spots(y => I.Local(l, d, g, I.X.none(), y)) -> So(L.Link.main(l)) -> Ev.Every(c => W.Fits.call(I.call(l, c))) -> W.Fits.side(L.Link.side(l, L.Who.two{})) ->
    W.Role(l, d, L.Who.one{}, a) -> W.Waiting(l, L.Who.one{}, a) -> So0.Homes(L.Link.calls(l)) -> Ma.Marks(L.Who.one{}, l) -> Lk.Looks(L.Who.one{}, l) -> G.Asks(l) -> G.Stuck(l) -> Sg.Ready(l)

# What main waits for
# -------------------

# a call that main waits for, for a wait x
type Named<-x: L.Wait, -l: L.Link> is Data:
  Named{c: U32, h: Sw.Says(x, l, c)}

def same(a: Bool, b: Bool, h: So(a)) -> So(a || b):
  match a:
    case True{}:
      {==}
    case False{}:
      K.ff(So(False{} || b), h)

def right(a: Bool, b: Bool, h: So(b)) -> So(a || b):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def head(+cs: L.Us(), -b: Bool, +t: L.Us(), -l: L.Link, h: So(L.Us.are(cs) && b)) -> Named<L.Wait.named{cs, t}, l>:
  match cs:
    case Nil{}:
      K.ff(Named<L.Wait.named{Nil{}, t}, l>, h)
    case Con{+j, +r}:
      Named{j, same(U32.is_eq(j, j), I.has(r, j), Q.eq.same(j))}

def is.at(c: U32) -> So(I.is_at(Some{c}, c)):
  Q.eq.same(c)

def offered(m: Maybe<&2, U32>, -d: I.Items(), -l: L.Link, h: So(Maybe.is_some(&2, Ro.Open, I.by(U32, Ro.Open, m, c => I.by(L.Call, Ro.Open, I.call(l, c), (+x) => I.opened(L.Call.under(x), I.offer(d, x))))))) -> Sigma<U32, c => {m == Some{c} : Maybe<&2, U32>}>:
  match m:
    case None{}:
      K.ff(Sigma<U32, c => {None{} == Some{c} : Maybe<&2, U32>}>, h)
    case Some{c}:
      Tuple{c, {==}}

def open.and(a: Bool, b: Bool, c: Bool, h: So(a && (b && c))) -> So(a && b):
  match a b c:
    case True{} True{} _:
      {==}
    case True{} False{} _:
      h
    case False{} True{} _:
      h
    case False{} False{} _:
      h

def first.row(+k: U32, +o: Ro.Open, +r: Ro.Table(Ro.Open)) -> So(Maybe.is_some(&2, Ro.Open, Ro.Table.get(~Ro.Open, Con{Ro.Row{k, o}, r}, k))):
  %Equal.sym(Bool, U32.is_eq(k, k), True{}, Q.eq.same(k)) : So(Maybe.is_some(&2, Ro.Open, Bool.pick(Maybe<&2, Ro.Open>, _, Some{o}, Ro.Table.get(~Ro.Open, r, k))))
  {==}

def so.out(a: Bool, -b: Bool, h: So(Tt.so(a, b)), g: So(a)) -> So(b):
  match a:
    case True{}:
      h
    case False{}:
      K.ff(So(b), g)

def ticket(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: W.Spots(y => I.Local(l, d, g, I.X.none(), y)), +k: U32, m: Sigma<U32, c => {Tr.Tree.get(~U32, L.Side.open(G.one(l)), k) == Some{c} : Maybe<&2, U32>}>) -> Named<L.Wait.any{}, l>:
  match m:
    case Tuple{+c, e}:
      Named{c, open.and(I.c.open(l, c), I.c.from(l, c, L.Who.one{}), I.c.ticket(l, c, k),
        so.out(I.s.open(l, L.Who.one{}, k, c), I.c.open(l, c) && (I.c.from(l, c, L.Who.one{}) && I.c.ticket(l, c, k)), Ge.names(l, d, g, I.X.none(), h, L.Who.one{}, c, k, 0),
          (%Equal.sym(Maybe<&2, U32>, Tr.Tree.get(~U32, L.Side.open(G.one(l)), k), Some{c}, e) : So(I.is_at(_, c)); is.at(c))))}

# the open offers in the talk are in the link
def Opens(-l: L.Link, -d: I.Items(), -os: Ro.Table(Ro.Open)) -> Data:
  Ev.Every(k => {Ro.Table.get(~Ro.Open, os, k) == I.role.open(d, l, L.Who.one{}, k) : Maybe<&2, Ro.Open>})

def any(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: W.Spots(y => I.Local(l, d, g, I.X.none(), y)), +os: Ro.Table(Ro.Open), ts: List<&2, U32>, +o: Opens(l, d, os), e: So(L.Us.are(ts) && I.Us.are_one(Ro.Opens.names(os), ts))) -> Named<L.Wait.any{}, l>:
  match os ts:
    case _ Nil{}:
      K.ff(Named<L.Wait.any{}, l>, e)
    case Nil{} Con{_, _}:
      K.ff(Named<L.Wait.any{}, l>, e)
    case Con{Ro.Row{+k, +x}, +r} Con{_, _}:
      ticket(l, d, g, h, k, offered(Tr.Tree.get(~U32, L.Side.open(G.one(l)), k), d, l,
        (%Ev.out(j => {Ro.Table.get(~Ro.Open, Con{Ro.Row{k, x}, r}, j) == I.role.open(d, l, L.Who.one{}, j) : Maybe<&2, Ro.Open>}, o, k) : So(Maybe.is_some(&2, Ro.Open, _)); first.row(k, x, r))))

def says(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: W.Spots(y => I.Local(l, d, g, I.X.none(), y)), +os: Ro.Table(Ro.Open), +o: Opens(l, d, os), x: L.Wait, y: Ro.Wait, n: So(Bool.not(L.Wait.is_none(x))),
  q: So(Tt.so(I.is_user(x), Maybe.is_some(&2, L.Body, L.Link.ask(l)))), e: So(I.is.waiting(False{}, x, y, os, l))) -> Named<x, l>:
  match x y:
    case L.Wait.none{} _:
      K.ff(Named<L.Wait.none{}, l>, n)
    case L.Wait.user{} _:
      Named{0, q}
    case L.Wait.any{} Ro.Wait.any{ts}:
      any(l, d, g, h, os, ts, o, e)
    case L.Wait.any{} Ro.Wait.none{}:
      K.ff(Named<L.Wait.any{}, l>, e)
    case L.Wait.any{} Ro.Wait.begin{}:
      K.ff(Named<L.Wait.any{}, l>, e)
    case L.Wait.any{} Ro.Wait.response{}:
      K.ff(Named<L.Wait.any{}, l>, e)
    case L.Wait.named{+cs, +t} Ro.Wait.any{+ts}:
      head(cs, I.Us.are_one(I.tickets(cs, l, Nil{}), ts), t, l, e)
    case L.Wait.named{+cs, +t} Ro.Wait.none{}:
      K.ff(Named<L.Wait.named{cs, t}, l>, e)
    case L.Wait.named{+cs, +t} Ro.Wait.begin{}:
      K.ff(Named<L.Wait.named{cs, t}, l>, e)
    case L.Wait.named{+cs, +t} Ro.Wait.response{}:
      K.ff(Named<L.Wait.named{cs, t}, l>, e)

# The talk of main
# ----------------

def idle.lives(s: L.Side, h: So(L.Side.is_idle(s))) -> {L.Side.is_dead(s) == False{} : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, False{}}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, True{}}:
      K.ff({True{} == False{} : Bool}, h)
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, True{}, False{}}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, True{}, True{}}:
      K.ff({True{} == False{} : Bool}, h)

type Talk is Data:
  Talk{l: L.Link, d: I.Items(), a: Ro.Talk}

def talk.know(q: Talk) -> Data:
  match q:
    case Talk{+l, +d, +a}:
      Ev.Every(k => W.Role.at(l, d, L.Who.one{}, a, k))

def talk.goal(q: Talk, +k: U32) -> Data:
  match q:
    case Talk{+l, +d, +a}:
      {Ro.Table.get(~Ro.Open, W.open(a), k) == I.role.open(d, l, L.Who.one{}, k) : Maybe<&2, Ro.Open>}

def talk.open(-l: L.Link, -d: I.Items(), -a: Ro.Talk, -k: U32, h: W.Role.at(l, d, L.Who.one{}, a, k)) -> {Ro.Table.get(~Ro.Open, W.open(a), k) == I.role.open(d, l, L.Who.one{}, k) : Maybe<&2, Ro.Open>}:
  match h:
    case Tuple{_, Tuple{_, Tuple{x, _}}}:
      x

def talk.each(+q: Talk, +hs: talk.know(q), +k: U32) -> talk.goal(q, k):
  match q hs:
    case Talk{+l, +d, +a} +hs:
      talk.open(l, d, a, k, Ev.out(j => W.Role.at(l, d, L.Who.one{}, a, j), hs, k))

def opens(+l: L.Link, +d: I.Items(), +a: Ro.Talk, h: K.P2(Ev.Every(k => W.Role.at(l, d, L.Who.one{}, a, k)), W.Once(a))) -> Opens(l, d, W.open(a)):
  match h:
    case Tuple{+x, _}:
      Ev.in(~Talk, ~talk.know, ~talk.goal, ~talk.each, Talk{l, d, a}, x)

# Mine
# ----

type Ghost is Data:
  Ghost{l: L.Link, d: I.Items(), g: I.Ranks()}

def know(q: Ghost) -> Data:
  match q:
    case Ghost{+l, +d, +g}:
      K.P2(W.Spots(y => I.Local(l, d, g, I.X.none(), y)), So(L.Link.main(l)))

def first.goal(q: Ghost, +c: U32) -> Data:
  match q:
    case Ghost{+l, _, _}:
      So(Tt.so(I.s.first(l, L.Who.one{}, c), I.s.awaits(l, L.Who.one{}, c)))

def first.of(a: Bool, -b: Bool, -r: Bool, h: So(Tt.so(a || r, b))) -> So(Tt.so(a, b)):
  match a:
    case True{}:
      h
    case False{}:
      {==}

def first.each(+q: Ghost, +hs: know(q), +c: U32) -> first.goal(q, c):
  match q hs:
    case Ghost{+l, +d, +g} Tuple{+h, _}:
      first.of(I.s.first(l, L.Who.one{}, c), I.s.awaits(l, L.Who.one{}, c), I.x.row_f(I.X.none(), L.Who.one{}, c), Ge.firsts(l, d, g, I.X.none(), h, L.Who.one{}, c, 0, 0))

def new.goal(q: Ghost, +c: U32) -> Data:
  match q:
    case Ghost{+l, _, _}:
      So(Bool.not(I.c.new(l, c, L.Who.one{})))

def new.of(a: Bool, -b: Bool, h: So(Bool.not(a || b))) -> So(Bool.not(a)):
  match a:
    case True{}:
      h
    case False{}:
      {==}

def new.each(+q: Ghost, +hs: know(q), +c: U32) -> new.goal(q, c):
  match q hs:
    case Ghost{+l, +d, +g} Tuple{+h, +m}:
      new.of(I.c.new(l, c, L.Who.one{}), I.c.at(l, c, L.Who.one{}) || I.c.stop(l, c, L.Who.one{}),
        so.out(L.Link.main(l), Bool.not(I.c.new(l, c, L.Who.one{}) || (I.c.at(l, c, L.Who.one{}) || I.c.stop(l, c, L.Who.one{}))), Ge.main(l, d, g, I.X.none(), h, L.Who.one{}, c, 0, 0), m))

# LAW: the premise Mine of Start.law and Wake.law
def mine(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: W.Spots(y => I.Local(l, d, g, I.X.none(), y)), +m: So(L.Link.main(l))) -> G.Mine(l):
  Tuple{m, Tuple{Ev.in(~Ghost, ~know, ~first.goal, ~first.each, Ghost{l, d, g}, Tuple{h, m}), Ev.in(~Ghost, ~know, ~new.goal, ~new.each, Ghost{l, d, g}, Tuple{h, m})}}

# The proof
# ---------

def near.fit(-l: L.Link, h: Ma.Marks(L.Who.one{}, l)) -> Ks.Fit(Unit, L.Side.near(G.one(l))):
  match h:
    case Tuple{_, b}:
      b

def both(a: Bool, b: Bool, h: So(a), g: So(b)) -> So(a && b):
  match a:
    case True{}:
      g
    case False{}:
      K.ff(So(False{} && b), h)

def unless(b: Bool, -P: Data, e: {b == False{} : Bool}, h: W.Unless(b, P)) -> P:
  match b:
    case False{}:
      h
    case True{}:
      K.ft(P, e)

def named(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: W.Spots(y => I.Local(l, d, g, I.X.none(), y)), +m: So(L.Link.main(l)), +o: So0.Homes(L.Link.calls(l)), +f: Ks.Fit(Unit, L.Side.near(G.one(l))),
  +w: So(En.waiting(G.one(l))), n: Named<L.Side.wait(G.one(l)), l>) -> Sg.Waits(l):
  match n:
    case Named{+c, s}:
      Sw.waits(l, d, g, c)(h)(m)(o)(f)(w)(s)

def ready.of(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +a: Ro.Talk, +h: W.Spots(y => I.Local(l, d, g, I.X.none(), y)), +m: So(L.Link.main(l)), +fc: Ev.Every(c => W.Fits.call(I.call(l, c))), +fs: W.Fits.side(L.Link.side(l, L.Who.two{})),
  +r: W.Role(l, d, L.Who.one{}, a), +t: W.Waiting(l, L.Who.one{}, a), +o: So0.Homes(L.Link.calls(l)), +ma: Ma.Marks(L.Who.one{}, l), +lk: Lk.Looks(L.Who.one{}, l), q: G.Asks(l), s: G.Stuck(l)) -> Sg.Ready(l):
  match q s:
    case Tuple{+q1, _} Tuple{+i, Tuple{+n, +z}}:
      +e = {idle.lives(G.one(l), i) : {L.Side.is_dead(G.one(l)) == False{} : Bool}}
      Tuple{named(l, d, g, h, m, o, near.fit(l, ma), both(L.Side.is_idle(G.one(l)), Bool.not(L.Side.hears(G.one(l))), i, n),
          says(l, d, g, h, W.open(a), opens(l, d, a, unless(I.s.dead(l, L.Who.one{}), K.P2(Ev.Every(k => W.Role.at(l, d, L.Who.one{}, a, k)), W.Once(a)), e, r)), L.Side.wait(G.one(l)), W.wait(a), z, q1,
            (%En.idle.rests(G.one(l), i) : So(I.is.waiting(_, L.Side.wait(G.one(l)), W.wait(a), W.open(a), l)); unless(I.s.dead(l, L.Who.one{}), So(I.is.waiting(I.s.runs(l, L.Who.one{}), L.Side.wait(G.one(l)), W.wait(a), W.open(a), l)), e, t)))),
        Tuple{Tuple{mine(l, d, g, h, m), Tuple{i, Sn.owns(l, d, g)(h)(m)(fc)(fs)}}, Tuple{ma, lk}}}

# LAW
def ready(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +a: Ro.Talk) -> Ready.law(l, d, g, a):
  h => m => fc => fs => r => t => o => ma => lk => q => s => ready.of(l, d, g, a, h, m, fc, fs, r, t, o, ma, lk, q, s)

# The start of main
# -----------------

def not_ready(s: L.Side, -h: Bool, r: So(L.Side.runs(s))) -> {(L.Side.is_idle(s) && h) == False{} : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, True{}, _}:
      {==}
    case L.Side{+a1, +a2, +a3, +a4, +a5, +a6, +a7, +a8, +a9, +b1, +b2, +b3, False{}, +b4}:
      K.ff({(L.Side.is_idle(L.Side{a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, False{}, b4}) && h) == False{} : Bool}, r)

# main that runs goes on
def goes_on(+l: L.Link, +r: So(L.Side.runs(G.one(l)))) -> So(L.Side.runs(G.one(G.Launch.link(L.Link.launch(l, L.Who.one{}))))):
  %Equal.sym(Bool, L.Link.is_ready(l, L.Who.one{}), False{}, not_ready(G.one(l), (L.Side.hears(G.one(l)) || (L.Wait.is_none(L.Side.wait(G.one(l))) && ((L.Link.main(l) && L.Who.is_same(L.Who.one{}, L.Who.one{})) || Nat.is_lt(0n, L.Side.count(G.one(l)))))), r)) : So(L.Side.runs(G.one(G.Launch.link(L.Link.launch.if(_, l, L.Who.one{})))))
  r

# LAW: the last premise of Told.law: after its start main runs, or all is there. l: the link before the start, m: the one after it
def Started.law(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), -a: Ro.Talk) -> Type:
  {m == G.Launch.link(L.Link.launch(l, L.Who.one{})) : L.Link} -> G.Alt<So(L.Side.runs(G.one(l))), K.P2(G.Mine(l), So(L.Side.is_idle(G.one(l))))> ->
  W.Spots(y => I.Local(m, d, g, I.X.none(), y)) -> So(L.Link.main(m)) -> Ev.Every(c => W.Fits.call(I.call(m, c))) -> W.Fits.side(L.Link.side(m, L.Who.two{})) ->
    W.Role(m, d, L.Who.one{}, a) -> W.Waiting(m, L.Who.one{}, a) -> So0.Homes(L.Link.calls(m)) -> Ma.Marks(L.Who.one{}, m) -> Lk.Looks(L.Who.one{}, m) -> G.Asks(m) ->
      G.Alt<So(L.Side.runs(G.one(m))), Sg.Ready(m)>

def start(+l: L.Link, h: G.Alt<So(L.Side.runs(G.one(l))), K.P2(G.Mine(l), So(L.Side.is_idle(G.one(l))))>) ->
  G.Alt<So(L.Side.runs(G.one(G.Launch.link(L.Link.launch(l, L.Who.one{}))))), G.Stuck(G.Launch.link(L.Link.launch(l, L.Who.one{})))>:
  match h:
    case G.Alt.l{r}:
      G.Alt.l{goes_on(l, r)}
    case G.Alt.r{Tuple{m, i}}:
      Gm.start(l)(m)(i)

def stuck(+m: L.Link, x: G.Alt<So(L.Side.runs(G.one(m))), G.Stuck(m)>, f: G.Stuck(m) -> Sg.Ready(m)) -> G.Alt<So(L.Side.runs(G.one(m))), Sg.Ready(m)>:
  match x:
    case G.Alt.l{r}:
      G.Alt.l{r}
    case G.Alt.r{s}:
      G.Alt.r{f(s)}

# LAW
def started(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +a: Ro.Talk) -> Started.law(l, m, d, g, a):
  e => x => h => k => fc => fs => r => t => o => ma => lk => q => stuck(m, (%Equal.sym(L.Link, m, G.Launch.link(L.Link.launch(l, L.Who.one{})), e) : G.Alt<So(L.Side.runs(G.one(_))), G.Stuck(_)>; start(l, x)),
    s => ready(m, d, g, a)(h)(k)(fc)(fs)(r)(t)(o)(ma)(lk)(q)(s))
