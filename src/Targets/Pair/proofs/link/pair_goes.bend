# After the pair started its roles main runs, or all that its message needs is there
# ==================================================================================
#
# The last premise of Told.law of solo_goes.bend, for a pair that is main and that only the user watches. y: the link before the start of role one, z: the link after it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../role.bend as Ro
import ../../partner.bend as Pa
import ../../body.bend as Bo
import ../../link.bend as L
import ./inv.bend as I
import ./every.bend as Ev
import ./whole.bend as W
import ./talks.bend as Ta
import ./marks.bend as Ma
import ./looks.bend as Lk
import ./rows.bend as R
import ./goes.bend as G
import ./goes_main.bend as Gm
import ./solo.bend as So0
import ./solo_goes.bend as Sg
import ./solo_ready.bend as Sr
import ./says_law.bend as Sl
import ./line.bend as Ln
import ./pair_state.bend as Ps
import ./pair_parts.bend as Pp
import ./pair_last.bend as Pt
import ./pair_falls.bend as Pf

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# What the state says, as values that can be used again
# -----------------------------------------------------

def owed(ask: Maybe<&2, L.Body>, +f: R.Fix, +a: Ro.Talk, h: Ps.Owes(f, a, ask)) -> Pt.Owed(f, a, ask) & Ps.Owes(f, a, ask):
  match ask h:
    case None{} +h1:
      Tuple{h1, h1}
    case Some{L.Body{_, _}} h1:
      Tuple{Unit{}, h1}

def mids.with(-f: R.Fix, -a: Ro.Talk, -b: Ro.Talk, h: Ps.Holds(f, a, b), x: K.P2({W.wait(R.Fix.t(f)) == Ro.Wait.none{} : Ro.Wait}, K.P2({I.asked(R.Fix.l0(f)) == Nil{} : L.Us()}, Ln.Speaks(Sl.first(f, a), L.Side.user(L.Link.side(R.Fix.l0(f), L.Who.one{}))))), o: Pt.Owed(f, a, L.Link.ask(R.Fix.l0(f))) & Ps.Owes(f, a, L.Link.ask(R.Fix.l0(f)))) -> Pt.Mids(f, a, b) & Ps.Mid(f, a, b):
  match h x o:
    case Tuple{tok, +s} Tuple{+w, Tuple{+n, +u}} Tuple{o1, o2}:
      Tuple{Tuple{s, Tuple{w, Tuple{n, Tuple{u, o1}}}}, Tuple{Tuple{tok, s}, Tuple{Tuple{w, Tuple{n, u}}, o2}}}

# LAW
def mids(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, h: Ps.Mid(f, a, b)) -> Pt.Mids(f, a, b) & Ps.Mid(f, a, b):
  match h:
    case Tuple{x, Tuple{y, o}}:
      mids.with(f, a, b, x, y, owed(L.Link.ask(R.Fix.l0(f)), f, a, o))

# The talk of main
# ----------------

type Tq is Data:
  Tq{l: L.Link, d: I.Items(), u: Ro.Talk}

def tq.know(q: Tq) -> Data:
  match q:
    case Tq{l, d, u}:
      Ev.Every(k => {Ta.talk4(u, k) == Ta.role4(d, l, L.Who.one{}, k) : Ta.Four})

def tq.goal(q: Tq, +k: U32) -> Data:
  match q:
    case Tq{l, d, u}:
      W.Role.at(l, d, L.Who.one{}, u, k)

def Four.got(x: Ta.Four) -> Maybe<&2, Bo.Item>:
  match x:
    case Ta.Four{a, _, _, _}:
      a

def Four.sent(x: Ta.Four) -> Maybe<&2, Bo.Item>:
  match x:
    case Ta.Four{_, a, _, _}:
      a

def Four.open(x: Ta.Four) -> Maybe<&2, Ro.Open>:
  match x:
    case Ta.Four{_, _, a, _}:
      a

def Four.work(x: Ta.Four) -> Maybe<&2, Pa.Offer>:
  match x:
    case Ta.Four{_, _, _, a}:
      a

def role.at(+l: L.Link, +d: I.Items(), +u: Ro.Talk, +k: U32, +e: {Ta.talk4(u, k) == Ta.role4(d, l, L.Who.one{}, k) : Ta.Four}) -> W.Role.at(l, d, L.Who.one{}, u, k):
  +x = {Ta.talk4(u, k) : Ta.Four}
  +y = {Ta.role4(d, l, L.Who.one{}, k) : Ta.Four}
  Tuple{Equal.cong(Ta.Four, Maybe<&2, Bo.Item>, z => Four.got(z), x, y, e), Tuple{Equal.cong(Ta.Four, Maybe<&2, Bo.Item>, z => Four.sent(z), x, y, e), Tuple{Equal.cong(Ta.Four, Maybe<&2, Ro.Open>, z => Four.open(z), x, y, e), Equal.cong(Ta.Four, Maybe<&2, Pa.Offer>, z => Four.work(z), x, y, e)}}}

def tq.each(+q: Tq, +h: tq.know(q), +k: U32) -> tq.goal(q, k):
  match q h:
    case Tq{+l, +d, +u} +h1:
      role.at(l, d, u, k, Ev.out(j => {Ta.talk4(u, j) == Ta.role4(d, l, L.Who.one{}, j) : Ta.Four}, h1, k))

def seat.if(b: Bool, +l: L.Link, +d: I.Items(), +u: Ro.Talk, -Q: Data, h: W.Unless(b, K.P2(Ta.Talks(l, d, L.Who.one{}, u), Q))) -> K.P2(W.Unless(b, K.P2(Ev.Every(k => W.Role.at(l, d, L.Who.one{}, u, k)), W.Once(u))), W.Unless(b, Q)):
  match b h:
    case True{} _:
      Tuple{Unit{}, Unit{}}
    case False{} Tuple{Tuple{+t, o}, w}:
      Tuple{Tuple{Ev.in(~Tq, ~tq.know, ~tq.goal, ~tq.each, Tq{l, d, u}, t), o}, w}

def seat(+l: L.Link, +d: I.Items(), +u: Ro.Talk, h: Ps.Seat(l, d, L.Who.one{}, u)) -> K.P2(W.Role(l, d, L.Who.one{}, u), W.Waiting(l, L.Who.one{}, u)):
  seat.if(I.s.dead(l, L.Who.one{}), l, d, u, {I.is.waiting(I.s.runs(l, L.Who.one{}), L.Side.wait(L.Link.side(l, L.Who.one{})), W.wait(u), W.open(u), l) == True{} : Bool}, h)

def seat.of(z: R.Fix, +a: Ro.Talk, -b: Ro.Talk, h: Pt.Mids(z, a, b)) -> K.P2(W.Role(R.Fix.l0(z), R.Fix.d(z), L.Who.one{}, a), W.Waiting(R.Fix.l0(z), L.Who.one{}, a)):
  match z h:
    case R.Fix{_, _, _, +l, _, +d, _, _, _, _, _, _} Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{s, _}}}}, _}:
      seat(l, d, a, s)

# Before the start
# ----------------

# main runs, or it waits and nobody but its own calls can wake it
def Rests(+l: L.Link) -> Data:
  G.Alt<So(L.Side.runs(G.one(l))), K.P2(G.Mine(l), So(L.Side.is_idle(G.one(l))))>

def rests.if(b: Bool, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +k: Pf.Knows(l, d, g), +e: {I.s.runs(l, L.Who.one{}) == b : Bool}) -> Rests(l):
  match b:
    case True{}:
      G.Alt.l{e}
    case False{}:
      G.Alt.r{Tuple{Pf.mine(l, d, g, k), Pf.idle(l, d, g, k, e)}}

# LAW
def rests(+y: R.Fix, +a: Ro.Talk, +b: Ro.Talk, +m: {R.Fix.main(y) == True{} : Bool}, +k: Pt.Mids(y, a, b)) -> Rests(R.Fix.l0(y)):
  rests.if(I.s.runs(R.Fix.l0(y), L.Who.one{}), R.Fix.l0(y), R.Fix.d(y), R.Fix.g(y), Pf.known(y, a, b, m, k), {==})

# After the start
# ---------------

def After(+z: L.Link) -> Data:
  G.Alt<So(L.Side.runs(G.one(z))), Sg.Ready(z)>

def ready(+z: L.Link, +d: I.Items(), +g: I.Ranks(), +a: Ro.Talk, k: Pf.Knows(z, d, g), t: K.P2(W.Role(z, d, L.Who.one{}, a), W.Waiting(z, L.Who.one{}, a)), o: So0.Homes(L.Link.calls(z)), s: Pf.Sight(z), q: G.Asks(z), u: G.Stuck(z)) -> Sg.Ready(z):
  match k t s:
    case Tuple{+h, Tuple{+m, Tuple{_, Tuple{+fc, +fs}}}} Tuple{+r, +w} Tuple{+ma, +lk}:
      Sr.ready(z, d, g, a)(h)(m)(fc)(fs)(r)(w)(o)(ma)(lk)(q)(u)

def after.if(c: Bool, +z: R.Fix, +a: Ro.Talk, +b: Ro.Talk, +m: {R.Fix.main(z) == True{} : Bool}, +k: Pt.Mids(z, a, b), x: G.Alt<So(L.Side.runs(G.one(R.Fix.l0(z)))), G.Stuck(R.Fix.l0(z))>, o: So0.Homes(L.Link.calls(R.Fix.l0(z))), s: Pf.Sight(R.Fix.l0(z)), +e: {I.s.runs(R.Fix.l0(z), L.Who.one{}) == c : Bool}) -> After(R.Fix.l0(z)):
  match c x:
    case True{} _:
      G.Alt.l{e}
    case False{} G.Alt.l{r}:
      G.Alt.l{r}
    case False{} G.Alt.r{+u}:
      +l = {R.Fix.l0(z) : L.Link}
      +d = {R.Fix.d(z) : I.Items()}
      +g = {R.Fix.g(z) : I.Ranks()}
      +n = {Pf.known(z, a, b, m, k) : Pf.Knows(l, d, g)}
      G.Alt.r{ready(l, d, g, a, n, seat.of(z, a, b, k), o, s, Pf.asks(z, a, b, k, e, Pf.hears.of(l, u), Pf.no.word(l, d, g, n)), u)}

# LAW
def after(+y: L.Link, +z: R.Fix, +a: Ro.Talk, +b: Ro.Talk, +m: {R.Fix.main(z) == True{} : Bool}, r: Rests(y), +k: Pt.Mids(z, a, b), o: So0.Homes(L.Link.calls(R.Fix.l0(z))), s: Pf.Sight(R.Fix.l0(z)), +e: {Pp.Launch.link(L.Link.launch(y, L.Who.one{})) == R.Fix.l0(z) : L.Link}) -> After(R.Fix.l0(z)):
  +j = {Equal.trans(L.Link, G.Launch.link(L.Link.launch(y, L.Who.one{})), Pp.Launch.link(L.Link.launch(y, L.Who.one{})), R.Fix.l0(z), Pf.launched(L.Link.launch(y, L.Who.one{})), e) : {G.Launch.link(L.Link.launch(y, L.Who.one{})) == R.Fix.l0(z) : L.Link}}
  after.if(I.s.runs(R.Fix.l0(z), L.Who.one{}), z, a, b, m, k, (%j : G.Alt<So(L.Side.runs(G.one(_))), G.Stuck(_)>; Sr.start(y, r)), o, s, {==})
