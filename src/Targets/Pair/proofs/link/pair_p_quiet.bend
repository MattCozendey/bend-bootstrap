# What no talk sees: a look, a wake, a cell that is given up, and the nodes that go
# =================================================================================
#
# From Mid to Mid (pair_state.bend), for the parts Act, Wake, Give and Clean of pair_parts.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../role.bend as Ro
import ../../link.bend as L
import ./rest.bend as Re
import ./rows.bend as R
import ./row_start.bend as Rw
import ./stops.bend as St
import ./evict.bend as Ec
import ./near.bend as Nr
import ./roles.bend as Rk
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

def near.then(z: Bool, +f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, +w: L.Who, x: L.Woken, y: Ps.Mid(f, a, b), t: Nr.Then(R.Fix.l0(f), R.Fix.d(f), R.Fix.g(f), Re.Held{R.Fix.h(f), Nil{}}, w, z, x)) -> Ps.Mid(Kp.to(f, G.Woken.link(x)), a, b):
  match z x t:
    case True{} L.Woken{+m, _} Tuple{+e, Tuple{+fm, _}}:
      Pq.looks.mid(f, a, b, m, fm, e, y)
    case False{} L.Woken{+m, _} +e:
      %Equal.sym(L.Link, m, R.Fix.l0(f), e) : Ps.Mid(Kp.to(f, _), a, b)
      Pq.self(f, a, b, y)

def not_out(w: L.Who, r: Rk.is.role(w)) -> {Bool.not(L.Who.is_same(w, L.Who.out{})) == True{} : Bool}:
  match w:
    case L.Who.one{}:
      {==}
    case L.Who.two{}:
      {==}
    case L.Who.out{}:
      Empty.absurd({False{} == True{} : Bool}, r)

def near.of(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, +w: L.Who, +r: Rk.is.role(w), h: Kp.Stood(f, R.Fix.l0(f)) & Ps.Mid(f, a, b)) -> Ps.Mid(Kp.to(f, G.Woken.link(L.Link.near(R.Fix.l0(f), w))), a, b):
  match h:
    case Tuple{+x, y}:
      near.then(Nr.Stuck(R.Fix.l0(f), w), f, a, b, w, L.Link.near(R.Fix.l0(f), w), y, Nr.near(R.Fix.l0(f), R.Fix.d(f), R.Fix.g(f), Re.Held{R.Fix.h(f), Nil{}}, w, not_out(w, r), x))

# LAW: a look of the role w
def near(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, +w: L.Who, +r: Rk.is.role(w), h: Ps.Mid(f, a, b)) -> Ps.Mid(Kp.to(f, G.Woken.link(L.Link.near(R.Fix.l0(f), w))), a, b):
  near.of(f, a, b, w, r, stood(f, a, b, h))

def woken(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, x: L.Woken, -other: L.Link -> L.Acting, h: Ps.Mid(Kp.to(f, G.Woken.link(x)), a, b), go: @+m: L.Link -> Ps.Mid(Kp.to(f, m), a, b) -> Ps.Mid(Kp.to(f, Pp.act.link(other(m))), a, b)) -> Ps.Mid(Kp.to(f, Pp.act.link(L.Woken.act(x, other))), a, b):
  match x:
    case L.Woken{+m, Some{_}}:
      h
    case L.Woken{+m, None{}}:
      go(m)(h)

def runs(t: Bool, +f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, +w: L.Who, +r: Rk.is.role(w), -other: L.Link -> L.Acting, h: Ps.Mid(f, a, b), go: @+m: L.Link -> Ps.Mid(Kp.to(f, m), a, b) -> Ps.Mid(Kp.to(f, Pp.act.link(other(m))), a, b)) -> Ps.Mid(Kp.to(f, Pp.act.link(L.Runs.act(t, R.Fix.l0(f), w, other))), a, b):
  match t:
    case True{}:
      Pq.self(f, a, b, h)
    case False{}:
      woken(f, a, b, L.Link.near(R.Fix.l0(f), w), other, near(f, a, b, w, r, h), go)

def other.role(w: L.Who) -> Rk.is.role(L.Who.other(w)):
  match w:
    case L.Who.one{}:
      Unit{}
    case L.Who.two{}:
      Unit{}
    case L.Who.out{}:
      Unit{}

# LAW: Act of pair_parts.bend asks for a role
def act(+f: R.Fix, +a: Ro.Talk, +b: Ro.Talk, +w: L.Who, +r: Rk.is.role(w), h: Ps.Mid(f, a, b)) -> Ps.Mid(Kp.to(f, Pp.act.link(L.Link.act(R.Fix.l0(f), w))), a, b):
  runs(L.Side.runs(L.Link.side(R.Fix.l0(f), w)), f, a, b, w, r, m => L.Link.act_of(m, L.Who.other(w), k => L.Acting{k, L.Act.idle{}}), h,
    +m => x => runs(L.Side.runs(L.Link.side(m, L.Who.other(w))), Kp.to(f, m), a, b, L.Who.other(w), other.role(w), k => L.Acting{k, L.Act.idle{}}, x, +k => y => y))
