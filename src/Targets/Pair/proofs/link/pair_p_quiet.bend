# What no talk sees: a look, a wake, a cell that is given up, and the nodes that go
# =================================================================================
#
# From Mid to Mid (pair_state.bend), for the parts Act, Wake, Give and Clean of pair_parts.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./every.bend as Ev
import ./rest.bend as Re
import ./to_look.bend as Tl
import ./row_end.bend as Ed0
import ./free.bend as Fr
import ./wake.bend as Wa
import ./rows.bend as R
import ./row_start.bend as Rw
import ./stops.bend as St
import ./evict.bend as Ec
import ./near.bend as Nr
import ./goes.bend as G
import ./pair_state.bend as Ps
import ./pair_parts.bend as Pp
import ./pair_keep.bend as Kp
import ./pair_quiet.bend as Pq

def stood(+f: R.Fix, -a: Ro.Talk, -b: Ro.Talk, h: Ps.Mid(f, a, b)) -> Kp.Stood(f, R.Fix.l0(f)) & Ps.Mid(f, a, b):
  match h:
    case Tuple{Tuple{t, Tuple{Tuple{+x, y}, z}}, w}:
      Tuple{x, Tuple{Tuple{t, Tuple{Tuple{x, y}, z}}, w}}

def wake.of(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, +c: U32, h: Kp.Stood(f, R.Fix.l0(f)) & Ps.Mid(f, a, b)) -> Ps.Mid(Kp.to(f, L.Link.wake(R.Fix.l0(f), c)), a, b):
  match h:
    case Tuple{+x, y}:
      Pq.wakes(f, a, b, c, x, y)

# LAW
def wake(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, +c: U32, h: Ps.Mid(f, a, b)) -> Ps.Mid(Kp.to(f, L.Link.wake(R.Fix.l0(f), c)), a, b):
  wake.of(f, a, b, c, stood(f, a, b, h))

def clean.of(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, h: Kp.Stood(f, R.Fix.l0(f)) & Ps.Mid(f, a, b)) -> Ps.Mid(Kp.to(f, L.Link.clean(R.Fix.l0(f))), a, b):
  match h:
    case Tuple{+x, y}:
      Pq.clean(f, a, b, x, y)

# LAW
def clean(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, h: Ps.Mid(f, a, b)) -> Ps.Mid(Kp.to(f, L.Link.clean(R.Fix.l0(f))), a, b):
  clean.of(f, a, b, stood(f, a, b, h))

def give.of(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, +w: L.Who, +k: U32, h: Kp.Stood(f, R.Fix.l0(f)) & Ps.Mid(f, a, b)) -> Ps.Mid(Kp.to(f, L.Link.give_up(R.Fix.l0(f), w, k)), a, b):
  match h:
    case Tuple{+x, y}:
      Pq.kept(f, a, b, L.Link.give_up(R.Fix.l0(f), w, k), Ec.give.up(R.Fix.l0(f), w, k, Rw.base(f), Nil{}, 0n, 0n, x), y)

# LAW
def give(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, +w: L.Who, +k: U32, h: Ps.Mid(f, a, b)) -> Ps.Mid(Kp.to(f, L.Link.give_up(R.Fix.l0(f), w, k)), a, b):
  give.of(f, a, b, w, k, stood(f, a, b, h))

# The next act
# ------------

# what near.bend says of the link, for the outside too. It has no word of the waits then
def Seen(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: Re.Held, x: L.Woken) -> Data:
  K.P2(Nr.Looks(l, G.Woken.link(x)), St.Fine(G.Woken.link(x), Wa.plain(d, g, h), Nil{}, 0n, 0n))

def near.at(x: L.Wait, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: Re.Held, +w: L.Who, +fl: St.Fine(l, Wa.plain(d, g, h), Nil{}, 0n, 0n), +hx: {L.Side.wait(L.Link.side(l, w)) == x : L.Wait}) -> Seen(l, d, g, h, L.Wait.near(x, l, w)):
  match x:
    case L.Wait.none{}:
      Tuple{{==}, fl}
    case L.Wait.user{}:
      Tuple{{==}, fl}
    case L.Wait.any{}:
      Tuple{{==}, fl}
    case L.Wait.named{+cs, +wake}:
      +more = {L.Calls.near(wake, l, w) : L.Us()}
      +s = {L.Link.side(l, w) : L.Side}
      Tuple{Nr.blur.set(l, w, L.Side.with_wait(s, L.Wait.named{cs, more}), Nr.blur.look(s, cs, wake, more, hx)),
        Tuple{Tl.to_look(l, d, g, w, cs, wake, more, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}, Fr.fine.spots(l, Wa.plain(d, g, h), Nil{}, 0n, 0n, fl), hx, Ev.in(~Nr.Lk, ~Nr.look.know, ~Nr.look.goal, ~Nr.look.each, Nr.Lk{l, w, cs, wake}, hx)),
          Ed0.rest.side(l, w, L.Side.with_wait(s, L.Wait.named{cs, more}), h, 0n, 0n, Nr.kept.wait(s, L.Wait.named{cs, more}), z => Nr.fits.wait(s, L.Wait.named{cs, more}, z), Fr.fine.rest(l, Wa.plain(d, g, h), Nil{}, 0n, 0n, fl))}}

def near.if(b: Bool, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: Re.Held, +w: L.Who, +fl: St.Fine(l, Wa.plain(d, g, h), Nil{}, 0n, 0n)) -> Seen(l, d, g, h, L.Woken.if(b, l, w)):
  match b:
    case False{}:
      Tuple{{==}, fl}
    case True{}:
      near.at(L.Side.wait(L.Link.side(l, w)), l, d, g, h, w, fl, {==})

def near.then(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, +m: L.Link, y: Ps.Mid(f, a, b), t: K.P2(Nr.Looks(R.Fix.l0(f), m), St.Fine(m, Rw.base(f), Nil{}, 0n, 0n))) -> Ps.Mid(Kp.to(f, m), a, b):
  match t:
    case Tuple{+e, +fm}:
      Pq.looks.mid(f, a, b, m, fm, e, y)

def near.of(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, +w: L.Who, h: Kp.Stood(f, R.Fix.l0(f)) & Ps.Mid(f, a, b)) -> Ps.Mid(Kp.to(f, G.Woken.link(L.Link.near(R.Fix.l0(f), w))), a, b):
  match h:
    case Tuple{+x, y}:
      near.then(f, a, b, G.Woken.link(L.Link.near(R.Fix.l0(f), w)), y, near.if(Nr.Stuck(R.Fix.l0(f), w), R.Fix.l0(f), R.Fix.d(f), R.Fix.g(f), Re.Held{R.Fix.h(f), Nil{}}, w, x))

# LAW: a look of the role w
def near(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, +w: L.Who, h: Ps.Mid(f, a, b)) -> Ps.Mid(Kp.to(f, G.Woken.link(L.Link.near(R.Fix.l0(f), w))), a, b):
  near.of(f, a, b, w, stood(f, a, b, h))

def woken(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, x: L.Woken, -other: L.Link -> L.Acting, h: Ps.Mid(Kp.to(f, G.Woken.link(x)), a, b), go: @+m: L.Link -> Ps.Mid(Kp.to(f, m), a, b) -> Ps.Mid(Kp.to(f, Pp.act.link(other(m))), a, b)) -> Ps.Mid(Kp.to(f, Pp.act.link(L.Woken.act(x, other))), a, b):
  match x:
    case L.Woken{+m, Some{_}}:
      h
    case L.Woken{+m, None{}}:
      go(m)(h)

def runs(t: Bool, +f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, +w: L.Who, -other: L.Link -> L.Acting, h: Ps.Mid(f, a, b), go: @+m: L.Link -> Ps.Mid(Kp.to(f, m), a, b) -> Ps.Mid(Kp.to(f, Pp.act.link(other(m))), a, b)) -> Ps.Mid(Kp.to(f, Pp.act.link(L.Runs.act(t, R.Fix.l0(f), w, other))), a, b):
  match t:
    case True{}:
      Pq.self(f, a, b, h)
    case False{}:
      woken(f, a, b, L.Link.near(R.Fix.l0(f), w), other, near(f, a, b, w, h), go)

# LAW
def act(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, +w: L.Who, h: Ps.Mid(f, a, b)) -> Ps.Mid(Kp.to(f, Pp.act.link(L.Link.act(R.Fix.l0(f), w))), a, b):
  runs(L.Side.runs(L.Link.side(R.Fix.l0(f), w)), f, a, b, w, m => L.Link.act_of(m, L.Who.other(w), k => L.Acting{k, L.Act.idle{}}), h,
    +m => x => runs(L.Side.runs(L.Link.side(m, L.Who.other(w))), Kp.to(f, m), a, b, L.Who.other(w), k => L.Acting{k, L.Act.idle{}}, x, +k => y => y))
