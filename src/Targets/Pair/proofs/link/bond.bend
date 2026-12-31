# What holds while somebody speaks
# ================================
#
# The side w speaks, one thing after the other. Its talk is u. The bond holds after each thing that it said: the link is right, and each talk belongs to it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/target.bend as T
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./rest.bend as Re
import ./stops.bend as St
import ./blocks.bend as Bl
import ./tokens.bend as Tk
import ./talks.bend as Ta
import ./rows.bend as R
import ./entries.bend as Et
import ./message_make.bend as Me
import ./wake.bend as Wa
import ./rest_word.bend as Lt
import ./stuck.bend as Sk
import ./roles.bend as Rk
import ./left.bend as Gs
import ./relabel.bend as Rb
import ./relabel_tabs.bend as Rv
def So(b: Bool) -> Data:
  {b == True{} : Bool}

# r: the run, ns: the names of the program, w: the side that speaks, a, b, t: the talks of the roles and of the outside (that of w is not used), left: what no word changes
type P is Data:
  P{r: Ro.Run, ns: Bo.Names, w: L.Who, a: Ro.Talk, b: Ro.Talk, t: Ro.Talk, left: Gs.Left}

# what grows. d: the item of each node, g: the order of the calls, h: the size of each body, b: the bodies, o: the order of the nodes
type Z is Data:
  Z{d: I.Items(), g: I.Ranks(), h: I.Ranks(), b: L.Dict(T.Bytes()), o: I.Ranks()}

# The talks
# ---------

def Tabs(-l: L.Link, -d: I.Items(), -w: L.Who, -u: Ro.Talk) -> Data:
  K.P2(Ev.Every(k => {Ta.talk4(u, k) == Ta.side4(d, l, w, k) : Ta.Four}), W.Once(u))

def Own(-l: L.Link, -d: I.Items(), w: L.Who, -u: Ro.Talk) -> Data:
  match w:
    case L.Who.one{}:
      Ta.Talks(l, d, L.Who.one{}, u)
    case L.Who.two{}:
      Ta.Talks(l, d, L.Who.two{}, u)
    case L.Who.out{}:
      Me.Talks(l, d, u)

def own.of(-l: L.Link, -d: I.Items(), w: L.Who, -u: Ro.Talk, h: Tabs(l, d, w, u)) -> Own(l, d, w, u):
  match w:
    case L.Who.one{}:
      h
    case L.Who.two{}:
      h
    case L.Who.out{}:
      h

def own.to(-l: L.Link, -d: I.Items(), w: L.Who, -u: Ro.Talk, h: Own(l, d, w, u)) -> Tabs(l, d, w, u):
  match w:
    case L.Who.one{}:
      h
    case L.Who.two{}:
      h
    case L.Who.out{}:
      h

# another side: a role that lives waits as its talk says. The outside never ends
def Seat(+l: L.Link, -d: I.Items(), v: L.Who, -u: Ro.Talk) -> Data:
  match v:
    case L.Who.one{}:
      Sk.Rl(l, d, L.Who.one{}, u)
    case L.Who.two{}:
      Sk.Rl(l, d, L.Who.two{}, u)
    case L.Who.out{}:
      K.P2(Me.Talks(l, d, u), R.Awake(l, L.Who.out{}))

def talk(p: P, v: L.Who) -> Ro.Talk:
  match p v:
    case P{_, _, _, a, _, _, _} L.Who.one{}:
      a
    case P{_, _, _, _, b, _, _} L.Who.two{}:
      b
    case P{_, _, _, _, _, t, _} L.Who.out{}:
      t

def P.w(p: P) -> L.Who:
  match p:
    case P{_, _, w, _, _, _, _}:
      w

def P.r(p: P) -> Ro.Run:
  match p:
    case P{r, _, _, _, _, _, _}:
      r

def P.ns(p: P) -> Bo.Names:
  match p:
    case P{_, ns, _, _, _, _, _}:
      ns

def P.left(p: P) -> Gs.Left:
  match p:
    case P{_, _, _, _, _, _, x}:
      x

def Z.d(z: Z) -> I.Items():
  match z:
    case Z{d, _, _, _, _}:
      d

def Z.g(z: Z) -> I.Ranks():
  match z:
    case Z{_, g, _, _, _}:
      g

def Z.h(z: Z) -> I.Ranks():
  match z:
    case Z{_, _, h, _, _}:
      h

def Z.b(z: Z) -> L.Dict(T.Bytes()):
  match z:
    case Z{_, _, _, b, _}:
      b

def Z.o(z: Z) -> I.Ranks():
  match z:
    case Z{_, _, _, _, o}:
      o

def Seats(+l: L.Link, -d: I.Items(), +w: L.Who, -p: P) -> Data:
  W.Sides(v => W.Unless(L.Who.is_same(w, v), Seat(l, d, v, talk(p, v))))

# The bond
# --------

def Fine(+l: L.Link, +z: Z) -> Data:
  St.Fine(l, Wa.plain(Z.d(z), Z.g(z), Re.Held{Z.h(z), Nil{}}), Nil{}, 0n, 0n)

def mean(+p: P, +z: Z) -> Bl.Mean:
  Bl.Mean{Z.d(z), Z.b(z), Z.o(z), P.ns(p)}

def Bond(+p: P, +l: L.Link, +z: Z, -u: Ro.Talk) -> Data:
  K.P2(Fine(l, z), K.P2(Bl.Blocks(l, mean(p, z)), K.P2(Et.Weighs(Z.h(z), Z.b(z)), K.P2(Own(l, Z.d(z), P.w(p), u), K.P2(R.Awake(l, P.w(p)), K.P2(Seats(l, Z.d(z), P.w(p), p), {Gs.left(l) == P.left(p) : Gs.Left}))))))

# and what one may count on
def Bonds(+p: P, +l: L.Link, +z: Z, -u: Ro.Talk) -> Type:
  Bond(p, l, z, u) & Tk.Tokens(P.r(p), l, Z.d(z))

# After a step of w
# -----------------

def idle.of(s: L.Side) -> {L.Side.is_idle(s) == (Bool.not(L.Side.runs(s)) && Bool.not(L.Side.is_dead(s))) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, False{}}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, True{}}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, True{}, False{}}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, True{}, True{}}:
      {==}

# the same flags
def awake.eq(+l: L.Link, +m: L.Link, +v: L.Who, er: {I.s.runs(m, v) == I.s.runs(l, v) : Bool}, ed: {I.s.dead(m, v) == I.s.dead(l, v) : Bool}, h: R.Awake(l, v)) -> R.Awake(m, v):
  %Equal.sym(Bool, L.Side.is_idle(L.Link.side(m, v)), Bool.not(I.s.runs(m, v)) && Bool.not(I.s.dead(m, v)), idle.of(L.Link.side(m, v))) : So(_)
  %Equal.sym(Bool, I.s.runs(m, v), I.s.runs(l, v), er) : So(Bool.not(_) && Bool.not(I.s.dead(m, v)))
  %Equal.sym(Bool, I.s.dead(m, v), I.s.dead(l, v), ed) : So(Bool.not(I.s.runs(l, v)) && Bool.not(_))
  %idle.of(L.Link.side(l, v)) : So(_)
  h

def out.pair(+l: L.Link, +m: L.Link, +d: I.Items(), +w: L.Who, +u: Ro.Talk, +e: {L.Who.is_same(w, L.Who.out{}) == False{} : Bool}, +q: R.Quiet(l, m, w), +o: Ta.Others(d, l, m, w), h: K.P2(Me.Talks(l, d, u), R.Awake(l, L.Who.out{}))) -> K.P2(Me.Talks(m, d, u), R.Awake(m, L.Who.out{})):
  match h:
    case Tuple{+a, b}:
      Tuple{Rk.out(l, m, d, w, u, e, o, a), awake.eq(l, m, L.Who.out{}, Rk.runs.eq(l, m, w, L.Who.out{}, e, q), Rk.dead.eq(l, m, w, L.Who.out{}, e, q), b)}

def seat.at(v: L.Who, +l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +w: L.Who, +u: Ro.Talk, +e: {L.Who.is_same(w, v) == False{} : Bool}, +q: R.Quiet(l, m, w), +o: Ta.Others(d, l, m, w), +old: W.Spots(y => I.Local(m, d, g, I.X.none(), y)), h: Seat(l, d, v, u)) -> Seat(m, d, v, u):
  match v:
    case L.Who.one{}:
      Rk.role(l, m, d, g, w, L.Who.one{}, u, Unit{}, e, q, o, old, h)
    case L.Who.two{}:
      Rk.role(l, m, d, g, w, L.Who.two{}, u, Unit{}, e, q, o, old, h)
    case L.Who.out{}:
      out.pair(l, m, d, w, u, e, q, o, h)

def seat.if(b: Bool, +l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +w: L.Who, +v: L.Who, +u: Ro.Talk, +e: {L.Who.is_same(w, v) == b : Bool}, +q: R.Quiet(l, m, w), +o: Ta.Others(d, l, m, w), +old: W.Spots(y => I.Local(m, d, g, I.X.none(), y)), h: W.Unless(b, Seat(l, d, v, u))) -> W.Unless(b, Seat(m, d, v, u)):
  match b:
    case True{}:
      Unit{}
    case False{}:
      seat.at(v, l, m, d, g, w, u, e, q, o, old, h)

def seats(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +w: L.Who, +p: P, +q: R.Quiet(l, m, w), +o: Ta.Others(d, l, m, w), +old: W.Spots(y => I.Local(m, d, g, I.X.none(), y)), h: Seats(l, d, w, p)) -> Seats(m, d, w, p):
  match h:
    case W.Three{a, b, c}:
      W.Three{seat.if(L.Who.is_same(w, L.Who.one{}), l, m, d, g, w, L.Who.one{}, talk(p, L.Who.one{}), {==}, q, o, old, a),
        seat.if(L.Who.is_same(w, L.Who.two{}), l, m, d, g, w, L.Who.two{}, talk(p, L.Who.two{}), {==}, q, o, old, b),
        seat.if(L.Who.is_same(w, L.Who.out{}), l, m, d, g, w, L.Who.out{}, talk(p, L.Who.out{}), {==}, q, o, old, c)}

# With more in the tables
# -----------------------

type Re9 is Data:
  Re9{l: L.Link, d: I.Items(), d2: I.Items(), g: I.Ranks(), x: I.X, w: L.Who, u: Ro.Talk}

def re.know(q: Re9) -> Data:
  match q:
    case Re9{+l, +d, +d2, +g, +x, w, u}:
      K.P2(W.Spots(y => I.Local(l, d, g, x, y)), K.P2(Rb.Items(l, d, d2), Ev.Every(k => {Ta.talk4(u, k) == Ta.side4(d, l, w, k) : Ta.Four})))

def re.goal(q: Re9, +k: U32) -> Data:
  match q:
    case Re9{l, _, d2, _, _, w, u}:
      {Ta.talk4(u, k) == Ta.side4(d2, l, w, k) : Ta.Four}

def re.each(+q: Re9, +h: re.know(q), +k: U32) -> re.goal(q, k):
  match q h:
    case Re9{+l, +d, +d2, +g, +x, +w, +u} Tuple{+old, Tuple{+kd, +a}}:
      Equal.trans(Ta.Four, Ta.talk4(u, k), Ta.side4(d, l, w, k), Ta.side4(d2, l, w, k), Ev.out(i => {Ta.talk4(u, i) == Ta.side4(d, l, w, i) : Ta.Four}, a, k), Equal.sym(Ta.Four, Ta.side4(d2, l, w, k), Ta.side4(d, l, w, k), Rv.side(l, d, g, x, old, d2, kd, w, k)))

def re.tabs(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +old: W.Spots(y => I.Local(l, d, g, x, y)), +d2: I.Items(), +kd: Rb.Items(l, d, d2), +w: L.Who, +u: Ro.Talk, h: Tabs(l, d, w, u)) -> Tabs(l, d2, w, u):
  match h:
    case Tuple{+a, o}:
      Tuple{Ev.in(~Re9, ~re.know, ~re.goal, ~re.each, Re9{l, d, d2, g, x, w, u}, Tuple{old, Tuple{kd, a}}), o}

def re.own(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +old: W.Spots(y => I.Local(l, d, g, x, y)), +d2: I.Items(), +kd: Rb.Items(l, d, d2), +w: L.Who, +u: Ro.Talk, h: Own(l, d, w, u)) -> Own(l, d2, w, u):
  own.of(l, d2, w, u, re.tabs(l, d, g, x, old, d2, kd, w, u, own.to(l, d, w, u, h)))

def re.pair(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +old: W.Spots(y => I.Local(l, d, g, x, y)), +d2: I.Items(), +kd: Rb.Items(l, d, d2), +v: L.Who, +u: Ro.Talk, f: Ta.Talks(l, d, v, u) -> Ta.Talks(l, d2, v, u), h: K.P2(Ta.Talks(l, d, v, u), So(I.is.waiting(I.s.runs(l, v), L.Side.wait(L.Link.side(l, v)), W.wait(u), W.open(u), l)))) -> K.P2(Ta.Talks(l, d2, v, u), So(I.is.waiting(I.s.runs(l, v), L.Side.wait(L.Link.side(l, v)), W.wait(u), W.open(u), l))):
  match h:
    case Tuple{a, b}:
      Tuple{f(a), b}

def re.out(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +old: W.Spots(y => I.Local(l, d, g, x, y)), +d2: I.Items(), +kd: Rb.Items(l, d, d2), +u: Ro.Talk, h: K.P2(Me.Talks(l, d, u), R.Awake(l, L.Who.out{}))) -> K.P2(Me.Talks(l, d2, u), R.Awake(l, L.Who.out{})):
  match h:
    case Tuple{a, b}:
      Tuple{re.own(l, d, g, x, old, d2, kd, L.Who.out{}, u, a), b}

def re.seat(v: L.Who, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +old: W.Spots(y => I.Local(l, d, g, x, y)), +d2: I.Items(), +kd: Rb.Items(l, d, d2), +u: Ro.Talk, h: Seat(l, d, v, u)) -> Seat(l, d2, v, u):
  match v:
    case L.Who.one{}:
      Lt.unless.map(I.s.dead(l, L.Who.one{}), K.P2(Ta.Talks(l, d, L.Who.one{}, u), So(I.is.waiting(I.s.runs(l, L.Who.one{}), L.Side.wait(L.Link.side(l, L.Who.one{})), W.wait(u), W.open(u), l))), K.P2(Ta.Talks(l, d2, L.Who.one{}, u), So(I.is.waiting(I.s.runs(l, L.Who.one{}), L.Side.wait(L.Link.side(l, L.Who.one{})), W.wait(u), W.open(u), l))), z => re.pair(l, d, g, x, old, d2, kd, L.Who.one{}, u, y => re.own(l, d, g, x, old, d2, kd, L.Who.one{}, u, y), z), h)
    case L.Who.two{}:
      Lt.unless.map(I.s.dead(l, L.Who.two{}), K.P2(Ta.Talks(l, d, L.Who.two{}, u), So(I.is.waiting(I.s.runs(l, L.Who.two{}), L.Side.wait(L.Link.side(l, L.Who.two{})), W.wait(u), W.open(u), l))), K.P2(Ta.Talks(l, d2, L.Who.two{}, u), So(I.is.waiting(I.s.runs(l, L.Who.two{}), L.Side.wait(L.Link.side(l, L.Who.two{})), W.wait(u), W.open(u), l))), z => re.pair(l, d, g, x, old, d2, kd, L.Who.two{}, u, y => re.own(l, d, g, x, old, d2, kd, L.Who.two{}, u, y), z), h)
    case L.Who.out{}:
      re.out(l, d, g, x, old, d2, kd, u, h)

def re.if(b: Bool, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +old: W.Spots(y => I.Local(l, d, g, x, y)), +d2: I.Items(), +kd: Rb.Items(l, d, d2), +v: L.Who, +u: Ro.Talk, h: W.Unless(b, Seat(l, d, v, u))) -> W.Unless(b, Seat(l, d2, v, u)):
  match b:
    case True{}:
      Unit{}
    case False{}:
      re.seat(v, l, d, g, x, old, d2, kd, u, h)

def re.seats(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +old: W.Spots(y => I.Local(l, d, g, x, y)), +d2: I.Items(), +kd: Rb.Items(l, d, d2), +w: L.Who, +p: P, h: Seats(l, d, w, p)) -> Seats(l, d2, w, p):
  match h:
    case W.Three{a, b, c}:
      W.Three{re.if(L.Who.is_same(w, L.Who.one{}), l, d, g, x, old, d2, kd, L.Who.one{}, talk(p, L.Who.one{}), a), re.if(L.Who.is_same(w, L.Who.two{}), l, d, g, x, old, d2, kd, L.Who.two{}, talk(p, L.Who.two{}), b),
        re.if(L.Who.is_same(w, L.Who.out{}), l, d, g, x, old, d2, kd, L.Who.out{}, talk(p, L.Who.out{}), c)}

def re.fine(+l: L.Link, +d: I.Items(), +d2: I.Items(), +g: I.Ranks(), +g2: I.Ranks(), +h: I.Ranks(), +kd: Rb.Items(l, d, d2), +kg: Rb.Ranks(l, g, g2), f: St.Fine(l, Wa.plain(d, g, Re.Held{h, Nil{}}), Nil{}, 0n, 0n)) -> St.Fine(l, Wa.plain(d2, g2, Re.Held{h, Nil{}}), Nil{}, 0n, 0n):
  match f:
    case Tuple{+s, r}:
      Tuple{Rb.spots(l, d, d2, g, g2, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, s, kd, kg), r}
