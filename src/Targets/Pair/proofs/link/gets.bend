# One clause of the invariant, out of all of them
# ===============================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../link.bend as L
import ./every.bend as Ev
import ./inv.bend as I
import ./whole.bend as W

def side(-P: L.Who -> Data, h: W.Sides(P), v: L.Who) -> P(v):
  match h v:
    case W.Three{x, _, _} L.Who.one{}:
      x
    case W.Three{_, x, _} L.Who.two{}:
      x
    case W.Three{_, _, x} L.Who.out{}:
      x

def all(-P: I.Spots -> Data, h: W.Spots(P)) -> W.Sides(v => Ev.Every(c => Ev.Every(k => Ev.Every(r => P(I.Spots{v, c, k, r}))))):
  match h:
    case W.Holds{x}:
      x

def spot(-P: I.Spots -> Data, h: W.Spots(P), v: L.Who, +c: U32, +k: U32, +r: U32) -> P(I.Spots{v, c, k, r}):
  Ev.out(z => P(I.Spots{v, c, k, z}), Ev.out(y => Ev.Every(z => P(I.Spots{v, c, y, z})), Ev.out(x => Ev.Every(y => Ev.Every(z => P(I.Spots{v, x, y, z}))),
    side(w => Ev.Every(x => Ev.Every(y => Ev.Every(z => P(I.Spots{w, x, y, z})))), all(P, h), v), c), k), r)

# From a proof for each side and each number
# ------------------------------------------

type In<-C: Data> is Data:
  In{c: C, v: L.Who, x: U32, y: U32}

def In.c(-C: Data, q: In<C>) -> C:
  match q:
    case In{c, _, _, _}:
      c

def In.at(-C: Data, q: In<C>, r: U32) -> I.Spots:
  match q:
    case In{_, v, x, y}:
      I.Spots{v, x, y, r}

def In.k(-C: Data, q: In<C>, k: U32) -> In<C>:
  match q:
    case In{c, v, x, _}:
      In{c, v, x, k}

def In.x(-C: Data, q: In<C>, x: U32) -> In<C>:
  match q:
    case In{c, v, _, y}:
      In{c, v, x, y}

def in.r(~C: Data, ~H: C -> Data, ~P: C -> I.Spots -> Data, ~f: @+c: C -> @+h: H(c) -> @+y: I.Spots -> P(c)(y), +q: In<C>, +h: H(In.c(C, q)), +r: U32) -> P(In.c(C, q))(In.at(C, q, r)):
  f(In.c(C, q))(h)(In.at(C, q, r))

def in.k(~C: Data, ~H: C -> Data, ~P: C -> I.Spots -> Data, ~f: @+c: C -> @+h: H(c) -> @+y: I.Spots -> P(c)(y), +q: In<C>, +h: H(In.c(C, q)), +k: U32) ->
  Ev.Every(r => P(In.c(C, q))(In.at(C, In.k(C, q, k), r))):
  match q:
    case In{+c, +v, +x, _}:
      Ev.in(~In<C>, ~q => H(In.c(C, q)), ~q => r => P(In.c(C, q))(In.at(C, q, r)), ~in.r(~C, ~H, ~P, ~f), In{c, v, x, k}, h)

def in.x(~C: Data, ~H: C -> Data, ~P: C -> I.Spots -> Data, ~f: @+c: C -> @+h: H(c) -> @+y: I.Spots -> P(c)(y), +q: In<C>, +h: H(In.c(C, q)), +x: U32) ->
  Ev.Every(k => Ev.Every(r => P(In.c(C, q))(In.at(C, In.k(C, In.x(C, q, x), k), r)))):
  match q:
    case In{+c, +v, _, +y}:
      Ev.in(~In<C>, ~q => H(In.c(C, q)), ~q => k => Ev.Every(r => P(In.c(C, q))(In.at(C, In.k(C, q, k), r))), ~in.k(~C, ~H, ~P, ~f), In{c, v, x, y}, h)

def in.v(~C: Data, ~H: C -> Data, ~P: C -> I.Spots -> Data, ~f: @+c: C -> @+h: H(c) -> @+y: I.Spots -> P(c)(y), +c: C, +h: H(c), +v: L.Who) ->
  Ev.Every(x => Ev.Every(k => Ev.Every(r => P(c)(I.Spots{v, x, k, r})))):
  Ev.in(~In<C>, ~q => H(In.c(C, q)), ~q => x => Ev.Every(k => Ev.Every(r => P(In.c(C, q))(In.at(C, In.k(C, In.x(C, q, x), k), r)))), ~in.x(~C, ~H, ~P, ~f), In{c, v, 0, 0}, h)

def in(~C: Data, ~H: C -> Data, ~P: C -> I.Spots -> Data, ~f: @+c: C -> @+h: H(c) -> @+y: I.Spots -> P(c)(y), +c: C, +h: H(c)) -> W.Spots(P(c)):
  W.Holds{W.Three{in.v(~C, ~H, ~P, ~f, c, h, L.Who.one{}), in.v(~C, ~H, ~P, ~f, c, h, L.Who.two{}), in.v(~C, ~H, ~P, ~f, c, h, L.Who.out{})}}

# A use with real arguments
def real.at(+l: U32, +h: Unit, +y: I.Spots) -> {l == l : U32}:
  {==}

def real(+l: U32) -> W.Spots(y => {l == l : U32}):
  in(~U32, ~c => Unit, ~c => y => {c == c : U32}, ~real.at, l, Unit{})

# The clauses
# -----------

def lives.of(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -v: L.Who, -c: U32, -k: U32, -r: U32, h: I.Local(l, d, g, x, I.Spots{v, c, k, r})) -> {I.is.lives(l, d, g, x, v, c, k, r) == True{} : Bool}:
  match h:
    case Tuple{y, _}:
      y

def lives(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: W.Spots(y => I.Local(l, d, g, x, y)), +v: L.Who, +c: U32, +k: U32, +r: U32) -> {I.is.lives(l, d, g, x, v, c, k, r) == True{} : Bool}:
  lives.of(l, d, g, x, v, c, k, r, spot(y => I.Local(l, d, g, x, y), h, v, c, k, r))

def own.of(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -v: L.Who, -c: U32, -k: U32, -r: U32, h: I.Local(l, d, g, x, I.Spots{v, c, k, r})) -> {I.is.own(l, d, g, x, v, c, k, r) == True{} : Bool}:
  match h:
    case Tuple{_, Tuple{y, _}}:
      y

def own(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: W.Spots(y => I.Local(l, d, g, x, y)), +v: L.Who, +c: U32, +k: U32, +r: U32) -> {I.is.own(l, d, g, x, v, c, k, r) == True{} : Bool}:
  own.of(l, d, g, x, v, c, k, r, spot(y => I.Local(l, d, g, x, y), h, v, c, k, r))

def top.of(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -v: L.Who, -c: U32, -k: U32, -r: U32, h: I.Local(l, d, g, x, I.Spots{v, c, k, r})) -> {I.is.top(l, d, g, x, v, c, k, r) == True{} : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{y, _}}}:
      y

def top(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: W.Spots(y => I.Local(l, d, g, x, y)), +v: L.Who, +c: U32, +k: U32, +r: U32) -> {I.is.top(l, d, g, x, v, c, k, r) == True{} : Bool}:
  top.of(l, d, g, x, v, c, k, r, spot(y => I.Local(l, d, g, x, y), h, v, c, k, r))

def rooted.of(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -v: L.Who, -c: U32, -k: U32, -r: U32, h: I.Local(l, d, g, x, I.Spots{v, c, k, r})) -> {I.is.rooted(l, d, g, x, v, c, k, r) == True{} : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{y, _}}}}:
      y

def rooted(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: W.Spots(y => I.Local(l, d, g, x, y)), +v: L.Who, +c: U32, +k: U32, +r: U32) -> {I.is.rooted(l, d, g, x, v, c, k, r) == True{} : Bool}:
  rooted.of(l, d, g, x, v, c, k, r, spot(y => I.Local(l, d, g, x, y), h, v, c, k, r))

def parent.of(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -v: L.Who, -c: U32, -k: U32, -r: U32, h: I.Local(l, d, g, x, I.Spots{v, c, k, r})) -> {I.is.parent(l, d, g, x, v, c, k, r) == True{} : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{y, _}}}}}:
      y

def parent(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: W.Spots(y => I.Local(l, d, g, x, y)), +v: L.Who, +c: U32, +k: U32, +r: U32) -> {I.is.parent(l, d, g, x, v, c, k, r) == True{} : Bool}:
  parent.of(l, d, g, x, v, c, k, r, spot(y => I.Local(l, d, g, x, y), h, v, c, k, r))

def main.of(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -v: L.Who, -c: U32, -k: U32, -r: U32, h: I.Local(l, d, g, x, I.Spots{v, c, k, r})) -> {I.is.main(l, d, g, x, v, c, k, r) == True{} : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{y, _}}}}}}:
      y

def main(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: W.Spots(y => I.Local(l, d, g, x, y)), +v: L.Who, +c: U32, +k: U32, +r: U32) -> {I.is.main(l, d, g, x, v, c, k, r) == True{} : Bool}:
  main.of(l, d, g, x, v, c, k, r, spot(y => I.Local(l, d, g, x, y), h, v, c, k, r))

def ticket.of(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -v: L.Who, -c: U32, -k: U32, -r: U32, h: I.Local(l, d, g, x, I.Spots{v, c, k, r})) -> {I.is.ticket(l, d, g, x, v, c, k, r) == True{} : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{y, _}}}}}}}:
      y

def ticket(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: W.Spots(y => I.Local(l, d, g, x, y)), +v: L.Who, +c: U32, +k: U32, +r: U32) -> {I.is.ticket(l, d, g, x, v, c, k, r) == True{} : Bool}:
  ticket.of(l, d, g, x, v, c, k, r, spot(y => I.Local(l, d, g, x, y), h, v, c, k, r))

def names.of(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -v: L.Who, -c: U32, -k: U32, -r: U32, h: I.Local(l, d, g, x, I.Spots{v, c, k, r})) -> {I.is.names(l, d, g, x, v, c, k, r) == True{} : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{y, _}}}}}}}}:
      y

def names(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: W.Spots(y => I.Local(l, d, g, x, y)), +v: L.Who, +c: U32, +k: U32, +r: U32) -> {I.is.names(l, d, g, x, v, c, k, r) == True{} : Bool}:
  names.of(l, d, g, x, v, c, k, r, spot(y => I.Local(l, d, g, x, y), h, v, c, k, r))

def work.of(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -v: L.Who, -c: U32, -k: U32, -r: U32, h: I.Local(l, d, g, x, I.Spots{v, c, k, r})) -> {I.is.work(l, d, g, x, v, c, k, r) == True{} : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{y, _}}}}}}}}}:
      y

def work(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: W.Spots(y => I.Local(l, d, g, x, y)), +v: L.Who, +c: U32, +k: U32, +r: U32) -> {I.is.work(l, d, g, x, v, c, k, r) == True{} : Bool}:
  work.of(l, d, g, x, v, c, k, r, spot(y => I.Local(l, d, g, x, y), h, v, c, k, r))

def under.of(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -v: L.Who, -c: U32, -k: U32, -r: U32, h: I.Local(l, d, g, x, I.Spots{v, c, k, r})) -> {I.is.under(l, d, g, x, v, c, k, r) == True{} : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{y, _}}}}}}}}}}:
      y

def under(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: W.Spots(y => I.Local(l, d, g, x, y)), +v: L.Who, +c: U32, +k: U32, +r: U32) -> {I.is.under(l, d, g, x, v, c, k, r) == True{} : Bool}:
  under.of(l, d, g, x, v, c, k, r, spot(y => I.Local(l, d, g, x, y), h, v, c, k, r))

def listed.of(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -v: L.Who, -c: U32, -k: U32, -r: U32, h: I.Local(l, d, g, x, I.Spots{v, c, k, r})) -> {I.is.listed(l, d, g, x, v, c, k, r) == True{} : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{y, _}}}}}}}}}}}:
      y

def listed(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: W.Spots(y => I.Local(l, d, g, x, y)), +v: L.Who, +c: U32, +k: U32, +r: U32) -> {I.is.listed(l, d, g, x, v, c, k, r) == True{} : Bool}:
  listed.of(l, d, g, x, v, c, k, r, spot(y => I.Local(l, d, g, x, y), h, v, c, k, r))

def from_root.of(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -v: L.Who, -c: U32, -k: U32, -r: U32, h: I.Local(l, d, g, x, I.Spots{v, c, k, r})) -> {I.is.from_root(l, d, g, x, v, c, k, r) == True{} : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{y, _}}}}}}}}}}}}:
      y

def from_root(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: W.Spots(y => I.Local(l, d, g, x, y)), +v: L.Who, +c: U32, +k: U32, +r: U32) -> {I.is.from_root(l, d, g, x, v, c, k, r) == True{} : Bool}:
  from_root.of(l, d, g, x, v, c, k, r, spot(y => I.Local(l, d, g, x, y), h, v, c, k, r))

def rank.of(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -v: L.Who, -c: U32, -k: U32, -r: U32, h: I.Local(l, d, g, x, I.Spots{v, c, k, r})) -> {I.is.rank(l, d, g, x, v, c, k, r) == True{} : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{y, _}}}}}}}}}}}}}:
      y

def rank(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: W.Spots(y => I.Local(l, d, g, x, y)), +v: L.Who, +c: U32, +k: U32, +r: U32) -> {I.is.rank(l, d, g, x, v, c, k, r) == True{} : Bool}:
  rank.of(l, d, g, x, v, c, k, r, spot(y => I.Local(l, d, g, x, y), h, v, c, k, r))

def parts.of(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -v: L.Who, -c: U32, -k: U32, -r: U32, h: I.Local(l, d, g, x, I.Spots{v, c, k, r})) -> {I.is.parts(l, d, g, x, v, c, k, r) == True{} : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{y, _}}}}}}}}}}}}}}:
      y

def parts(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: W.Spots(y => I.Local(l, d, g, x, y)), +v: L.Who, +c: U32, +k: U32, +r: U32) -> {I.is.parts(l, d, g, x, v, c, k, r) == True{} : Bool}:
  parts.of(l, d, g, x, v, c, k, r, spot(y => I.Local(l, d, g, x, y), h, v, c, k, r))

def away.of(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -v: L.Who, -c: U32, -k: U32, -r: U32, h: I.Local(l, d, g, x, I.Spots{v, c, k, r})) -> {I.is.away(l, d, g, x, v, c, k, r) == True{} : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{y, _}}}}}}}}}}}}}}}:
      y

def away(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: W.Spots(y => I.Local(l, d, g, x, y)), +v: L.Who, +c: U32, +k: U32, +r: U32) -> {I.is.away(l, d, g, x, v, c, k, r) == True{} : Bool}:
  away.of(l, d, g, x, v, c, k, r, spot(y => I.Local(l, d, g, x, y), h, v, c, k, r))

def root.of(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -v: L.Who, -c: U32, -k: U32, -r: U32, h: I.Local(l, d, g, x, I.Spots{v, c, k, r})) -> {I.is.root(l, d, g, x, v, c, k, r) == True{} : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{y, _}}}}}}}}}}}}}}}}:
      y

def root(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: W.Spots(y => I.Local(l, d, g, x, y)), +v: L.Who, +c: U32, +k: U32, +r: U32) -> {I.is.root(l, d, g, x, v, c, k, r) == True{} : Bool}:
  root.of(l, d, g, x, v, c, k, r, spot(y => I.Local(l, d, g, x, y), h, v, c, k, r))

def submit.of(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -v: L.Who, -c: U32, -k: U32, -r: U32, h: I.Local(l, d, g, x, I.Spots{v, c, k, r})) -> {I.is.submit(l, d, g, x, v, c, k, r) == True{} : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{y, _}}}}}}}}}}}}}}}}}:
      y

def submit(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: W.Spots(y => I.Local(l, d, g, x, y)), +v: L.Who, +c: U32, +k: U32, +r: U32) -> {I.is.submit(l, d, g, x, v, c, k, r) == True{} : Bool}:
  submit.of(l, d, g, x, v, c, k, r, spot(y => I.Local(l, d, g, x, y), h, v, c, k, r))

def cancel.of(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -v: L.Who, -c: U32, -k: U32, -r: U32, h: I.Local(l, d, g, x, I.Spots{v, c, k, r})) -> {I.is.cancel(l, d, g, x, v, c, k, r) == True{} : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{y, _}}}}}}}}}}}}}}}}}}:
      y

def cancel(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: W.Spots(y => I.Local(l, d, g, x, y)), +v: L.Who, +c: U32, +k: U32, +r: U32) -> {I.is.cancel(l, d, g, x, v, c, k, r) == True{} : Bool}:
  cancel.of(l, d, g, x, v, c, k, r, spot(y => I.Local(l, d, g, x, y), h, v, c, k, r))

def heard.of(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -v: L.Who, -c: U32, -k: U32, -r: U32, h: I.Local(l, d, g, x, I.Spots{v, c, k, r})) -> {I.is.heard(l, d, g, x, v, c, k, r) == True{} : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{y, _}}}}}}}}}}}}}}}}}}}:
      y

def heard(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: W.Spots(y => I.Local(l, d, g, x, y)), +v: L.Who, +c: U32, +k: U32, +r: U32) -> {I.is.heard(l, d, g, x, v, c, k, r) == True{} : Bool}:
  heard.of(l, d, g, x, v, c, k, r, spot(y => I.Local(l, d, g, x, y), h, v, c, k, r))

def first.of(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -v: L.Who, -c: U32, -k: U32, -r: U32, h: I.Local(l, d, g, x, I.Spots{v, c, k, r})) -> {I.is.first(l, d, g, x, v, c, k, r) == True{} : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{y, _}}}}}}}}}}}}}}}}}}}}:
      y

def first(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: W.Spots(y => I.Local(l, d, g, x, y)), +v: L.Who, +c: U32, +k: U32, +r: U32) -> {I.is.first(l, d, g, x, v, c, k, r) == True{} : Bool}:
  first.of(l, d, g, x, v, c, k, r, spot(y => I.Local(l, d, g, x, y), h, v, c, k, r))

def firsts.of(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -v: L.Who, -c: U32, -k: U32, -r: U32, h: I.Local(l, d, g, x, I.Spots{v, c, k, r})) -> {I.is.firsts(l, d, g, x, v, c, k, r) == True{} : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{y, _}}}}}}}}}}}}}}}}}}}}}:
      y

def firsts(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: W.Spots(y => I.Local(l, d, g, x, y)), +v: L.Who, +c: U32, +k: U32, +r: U32) -> {I.is.firsts(l, d, g, x, v, c, k, r) == True{} : Bool}:
  firsts.of(l, d, g, x, v, c, k, r, spot(y => I.Local(l, d, g, x, y), h, v, c, k, r))

def near.of(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -v: L.Who, -c: U32, -k: U32, -r: U32, h: I.Local(l, d, g, x, I.Spots{v, c, k, r})) -> {I.is.near(l, d, g, x, v, c, k, r) == True{} : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{y, _}}}}}}}}}}}}}}}}}}}}}}:
      y

def near(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: W.Spots(y => I.Local(l, d, g, x, y)), +v: L.Who, +c: U32, +k: U32, +r: U32) -> {I.is.near(l, d, g, x, v, c, k, r) == True{} : Bool}:
  near.of(l, d, g, x, v, c, k, r, spot(y => I.Local(l, d, g, x, y), h, v, c, k, r))

def goes.of(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -v: L.Who, -c: U32, -k: U32, -r: U32, h: I.Local(l, d, g, x, I.Spots{v, c, k, r})) -> {I.is.goes(l, d, g, x, v, c, k, r) == True{} : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{y, _}}}}}}}}}}}}}}}}}}}}}}}:
      y

def goes(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: W.Spots(y => I.Local(l, d, g, x, y)), +v: L.Who, +c: U32, +k: U32, +r: U32) -> {I.is.goes(l, d, g, x, v, c, k, r) == True{} : Bool}:
  goes.of(l, d, g, x, v, c, k, r, spot(y => I.Local(l, d, g, x, y), h, v, c, k, r))

def stopped.of(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -v: L.Who, -c: U32, -k: U32, -r: U32, h: I.Local(l, d, g, x, I.Spots{v, c, k, r})) -> {I.is.stopped(l, d, g, x, v, c, k, r) == True{} : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{y, _}}}}}}}}}}}}}}}}}}}}}}}}:
      y

def stopped(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: W.Spots(y => I.Local(l, d, g, x, y)), +v: L.Who, +c: U32, +k: U32, +r: U32) -> {I.is.stopped(l, d, g, x, v, c, k, r) == True{} : Bool}:
  stopped.of(l, d, g, x, v, c, k, r, spot(y => I.Local(l, d, g, x, y), h, v, c, k, r))

def silent.of(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -v: L.Who, -c: U32, -k: U32, -r: U32, h: I.Local(l, d, g, x, I.Spots{v, c, k, r})) -> {I.is.silent(l, d, g, x, v, c, k, r) == True{} : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{y, _}}}}}}}}}}}}}}}}}}}}}}}}}:
      y

def silent(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: W.Spots(y => I.Local(l, d, g, x, y)), +v: L.Who, +c: U32, +k: U32, +r: U32) -> {I.is.silent(l, d, g, x, v, c, k, r) == True{} : Bool}:
  silent.of(l, d, g, x, v, c, k, r, spot(y => I.Local(l, d, g, x, y), h, v, c, k, r))

def named.of(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -v: L.Who, -c: U32, -k: U32, -r: U32, h: I.Local(l, d, g, x, I.Spots{v, c, k, r})) -> {I.is.named(l, d, g, x, v, c, k, r) == True{} : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{y, _}}}}}}}}}}}}}}}}}}}}}}}}}}:
      y

def named(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: W.Spots(y => I.Local(l, d, g, x, y)), +v: L.Who, +c: U32, +k: U32, +r: U32) -> {I.is.named(l, d, g, x, v, c, k, r) == True{} : Bool}:
  named.of(l, d, g, x, v, c, k, r, spot(y => I.Local(l, d, g, x, y), h, v, c, k, r))

def awaits.of(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -v: L.Who, -c: U32, -k: U32, -r: U32, h: I.Local(l, d, g, x, I.Spots{v, c, k, r})) -> {I.is.awaits(l, d, g, x, v, c, k, r) == True{} : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{y, _}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      y

def awaits(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: W.Spots(y => I.Local(l, d, g, x, y)), +v: L.Who, +c: U32, +k: U32, +r: U32) -> {I.is.awaits(l, d, g, x, v, c, k, r) == True{} : Bool}:
  awaits.of(l, d, g, x, v, c, k, r, spot(y => I.Local(l, d, g, x, y), h, v, c, k, r))

def dead.of(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -v: L.Who, -c: U32, -k: U32, -r: U32, h: I.Local(l, d, g, x, I.Spots{v, c, k, r})) -> {I.is.dead(l, d, g, x, v, c, k, r) == True{} : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{y, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      y

def dead(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: W.Spots(y => I.Local(l, d, g, x, y)), +v: L.Who, +c: U32, +k: U32, +r: U32) -> {I.is.dead(l, d, g, x, v, c, k, r) == True{} : Bool}:
  dead.of(l, d, g, x, v, c, k, r, spot(y => I.Local(l, d, g, x, y), h, v, c, k, r))

def word.of(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -v: L.Who, -c: U32, -k: U32, -r: U32, h: I.Local(l, d, g, x, I.Spots{v, c, k, r})) -> {I.is.word(l, d, g, x, v, c, k, r) == True{} : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{y, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      y

def word(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: W.Spots(y => I.Local(l, d, g, x, y)), +v: L.Who, +c: U32, +k: U32, +r: U32) -> {I.is.word(l, d, g, x, v, c, k, r) == True{} : Bool}:
  word.of(l, d, g, x, v, c, k, r, spot(y => I.Local(l, d, g, x, y), h, v, c, k, r))

def key_node.of(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -v: L.Who, -c: U32, -k: U32, -r: U32, h: I.Local(l, d, g, x, I.Spots{v, c, k, r})) -> {I.is.key_node(l, d, g, x, v, c, k, r) == True{} : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{y, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      y

def key_node(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: W.Spots(y => I.Local(l, d, g, x, y)), +v: L.Who, +c: U32, +k: U32, +r: U32) -> {I.is.key_node(l, d, g, x, v, c, k, r) == True{} : Bool}:
  key_node.of(l, d, g, x, v, c, k, r, spot(y => I.Local(l, d, g, x, y), h, v, c, k, r))

def cell_node.of(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -v: L.Who, -c: U32, -k: U32, -r: U32, h: I.Local(l, d, g, x, I.Spots{v, c, k, r})) -> {I.is.cell_node(l, d, g, x, v, c, k, r) == True{} : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{y, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      y

def cell_node(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: W.Spots(y => I.Local(l, d, g, x, y)), +v: L.Who, +c: U32, +k: U32, +r: U32) -> {I.is.cell_node(l, d, g, x, v, c, k, r) == True{} : Bool}:
  cell_node.of(l, d, g, x, v, c, k, r, spot(y => I.Local(l, d, g, x, y), h, v, c, k, r))

def node_cell.of(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -v: L.Who, -c: U32, -k: U32, -r: U32, h: I.Local(l, d, g, x, I.Spots{v, c, k, r})) -> {I.is.node_cell(l, d, g, x, v, c, k, r) == True{} : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{y, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      y

def node_cell(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: W.Spots(y => I.Local(l, d, g, x, y)), +v: L.Who, +c: U32, +k: U32, +r: U32) -> {I.is.node_cell(l, d, g, x, v, c, k, r) == True{} : Bool}:
  node_cell.of(l, d, g, x, v, c, k, r, spot(y => I.Local(l, d, g, x, y), h, v, c, k, r))

def call_node.of(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -v: L.Who, -c: U32, -k: U32, -r: U32, h: I.Local(l, d, g, x, I.Spots{v, c, k, r})) -> {I.is.call_node(l, d, g, x, v, c, k, r) == True{} : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{y, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      y

def call_node(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: W.Spots(y => I.Local(l, d, g, x, y)), +v: L.Who, +c: U32, +k: U32, +r: U32) -> {I.is.call_node(l, d, g, x, v, c, k, r) == True{} : Bool}:
  call_node.of(l, d, g, x, v, c, k, r, spot(y => I.Local(l, d, g, x, y), h, v, c, k, r))

def answer_node.of(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -v: L.Who, -c: U32, -k: U32, -r: U32, h: I.Local(l, d, g, x, I.Spots{v, c, k, r})) -> {I.is.answer_node(l, d, g, x, v, c, k, r) == True{} : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{y, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      y

def answer_node(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: W.Spots(y => I.Local(l, d, g, x, y)), +v: L.Who, +c: U32, +k: U32, +r: U32) -> {I.is.answer_node(l, d, g, x, v, c, k, r) == True{} : Bool}:
  answer_node.of(l, d, g, x, v, c, k, r, spot(y => I.Local(l, d, g, x, y), h, v, c, k, r))

def offer.of(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -v: L.Who, -c: U32, -k: U32, -r: U32, h: I.Local(l, d, g, x, I.Spots{v, c, k, r})) -> {I.is.offer(l, d, g, x, v, c, k, r) == True{} : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{y, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      y

def offer(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: W.Spots(y => I.Local(l, d, g, x, y)), +v: L.Who, +c: U32, +k: U32, +r: U32) -> {I.is.offer(l, d, g, x, v, c, k, r) == True{} : Bool}:
  offer.of(l, d, g, x, v, c, k, r, spot(y => I.Local(l, d, g, x, y), h, v, c, k, r))

def value.of(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -v: L.Who, -c: U32, -k: U32, -r: U32, h: I.Local(l, d, g, x, I.Spots{v, c, k, r})) -> {I.is.value(l, d, g, x, v, c, k, r) == True{} : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{y, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      y

def value(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: W.Spots(y => I.Local(l, d, g, x, y)), +v: L.Who, +c: U32, +k: U32, +r: U32) -> {I.is.value(l, d, g, x, v, c, k, r) == True{} : Bool}:
  value.of(l, d, g, x, v, c, k, r, spot(y => I.Local(l, d, g, x, y), h, v, c, k, r))

def item.of(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -v: L.Who, -c: U32, -k: U32, -r: U32, h: I.Local(l, d, g, x, I.Spots{v, c, k, r})) -> {I.is.item(l, d, g, x, v, c, k, r) == True{} : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{y, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      y

def item(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: W.Spots(y => I.Local(l, d, g, x, y)), +v: L.Who, +c: U32, +k: U32, +r: U32) -> {I.is.item(l, d, g, x, v, c, k, r) == True{} : Bool}:
  item.of(l, d, g, x, v, c, k, r, spot(y => I.Local(l, d, g, x, y), h, v, c, k, r))

def kids.of(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -v: L.Who, -c: U32, -k: U32, -r: U32, h: I.Local(l, d, g, x, I.Spots{v, c, k, r})) -> {I.is.kids(l, d, g, x, v, c, k, r) == True{} : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{y, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      y

def kids(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: W.Spots(y => I.Local(l, d, g, x, y)), +v: L.Who, +c: U32, +k: U32, +r: U32) -> {I.is.kids(l, d, g, x, v, c, k, r) == True{} : Bool}:
  kids.of(l, d, g, x, v, c, k, r, spot(y => I.Local(l, d, g, x, y), h, v, c, k, r))

def ends.of(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -v: L.Who, -c: U32, -k: U32, -r: U32, h: I.Local(l, d, g, x, I.Spots{v, c, k, r})) -> {I.is.ends(l, d, g, x, v, c, k, r) == True{} : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{y, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      y

def ends(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: W.Spots(y => I.Local(l, d, g, x, y)), +v: L.Who, +c: U32, +k: U32, +r: U32) -> {I.is.ends(l, d, g, x, v, c, k, r) == True{} : Bool}:
  ends.of(l, d, g, x, v, c, k, r, spot(y => I.Local(l, d, g, x, y), h, v, c, k, r))

def offs.of(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -v: L.Who, -c: U32, -k: U32, -r: U32, h: I.Local(l, d, g, x, I.Spots{v, c, k, r})) -> {I.is.offs(l, d, g, x, v, c, k, r) == True{} : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{y, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      y

def offs(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: W.Spots(y => I.Local(l, d, g, x, y)), +v: L.Who, +c: U32, +k: U32, +r: U32) -> {I.is.offs(l, d, g, x, v, c, k, r) == True{} : Bool}:
  offs.of(l, d, g, x, v, c, k, r, spot(y => I.Local(l, d, g, x, y), h, v, c, k, r))

def outs.of(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -v: L.Who, -c: U32, -k: U32, -r: U32, h: I.Local(l, d, g, x, I.Spots{v, c, k, r})) -> {I.is.outs(l, d, g, x, v, c, k, r) == True{} : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{y, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      y

def outs(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: W.Spots(y => I.Local(l, d, g, x, y)), +v: L.Who, +c: U32, +k: U32, +r: U32) -> {I.is.outs(l, d, g, x, v, c, k, r) == True{} : Bool}:
  outs.of(l, d, g, x, v, c, k, r, spot(y => I.Local(l, d, g, x, y), h, v, c, k, r))

def outed.of(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -v: L.Who, -c: U32, -k: U32, -r: U32, h: I.Local(l, d, g, x, I.Spots{v, c, k, r})) -> {I.is.outed(l, d, g, x, v, c, k, r) == True{} : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{y, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      y

def outed(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: W.Spots(y => I.Local(l, d, g, x, y)), +v: L.Who, +c: U32, +k: U32, +r: U32) -> {I.is.outed(l, d, g, x, v, c, k, r) == True{} : Bool}:
  outed.of(l, d, g, x, v, c, k, r, spot(y => I.Local(l, d, g, x, y), h, v, c, k, r))

def alone.of(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -v: L.Who, -c: U32, -k: U32, -r: U32, h: I.Local(l, d, g, x, I.Spots{v, c, k, r})) -> {I.is.alone(l, d, g, x, v, c, k, r) == True{} : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{y, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      y

def alone(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: W.Spots(y => I.Local(l, d, g, x, y)), +v: L.Who, +c: U32, +k: U32, +r: U32) -> {I.is.alone(l, d, g, x, v, c, k, r) == True{} : Bool}:
  alone.of(l, d, g, x, v, c, k, r, spot(y => I.Local(l, d, g, x, y), h, v, c, k, r))

def bares.of(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, -v: L.Who, -c: U32, -k: U32, -r: U32, h: I.Local(l, d, g, x, I.Spots{v, c, k, r})) -> {I.is.bares(l, d, g, x, v, c, k, r) == True{} : Bool}:
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{y, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      y

def bares(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X, h: W.Spots(y => I.Local(l, d, g, x, y)), +v: L.Who, +c: U32, +k: U32, +r: U32) -> {I.is.bares(l, d, g, x, v, c, k, r) == True{} : Bool}:
  bares.of(l, d, g, x, v, c, k, r, spot(y => I.Local(l, d, g, x, y), h, v, c, k, r))
