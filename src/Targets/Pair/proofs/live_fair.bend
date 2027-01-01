# What the host protects from a role of a pair is fair
# ====================================================
#
# The pair hands on what its own host protects, but only when all of it lies in what the role lent. Else it hands on nothing.

import Base
import ../../../Shared/tree.bend as Tr
import ../../../Shared/proofs/kit.bend as K
import ../../shared/reach.bend as R
import ../Model/host.bend as H
import ../role.bend as Ro
import ../nest.bend as Ne

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def Le(a: Nat, b: Nat) -> Data:
  So(Nat.is_le(a, b))

def or.l(a: Bool, -b: Bool, h: So(a)) -> So(a || b):
  match a:
    case True{}:
      {==}
    case False{}:
      K.ff(So(b), h)

def or.r(a: Bool, -b: Bool, h: So(b)) -> So(a || b):
  match a:
    case True{}:
      {==}
    case False{}:
      h

# x: the region starts after the range. y: it ends before it
def side(x: Bool, y: Bool, +a: Nat, +n: Nat, +b: Nat, +m: Nat, +c: Nat, +k: Nat, +h1: Le(b, c), +h2: Le(Nat.add(c, k), Nat.add(b, m)), ex: {Nat.is_le(Nat.add(a, n), b) == x : Bool}, ey: {Nat.is_le(Nat.add(b, m), a) == y : Bool}, h: So(x || y)) -> So(Nat.is_le(Nat.add(a, n), c) || Nat.is_le(Nat.add(c, k), a)):
  match x y:
    case True{} _:
      or.l(Nat.is_le(Nat.add(a, n), c), Nat.is_le(Nat.add(c, k), a), K.le.trans(Nat.add(a, n), b, c, ex, h1))
    case False{} True{}:
      or.r(Nat.is_le(Nat.add(a, n), c), Nat.is_le(Nat.add(c, k), a), K.le.trans(Nat.add(c, k), Nat.add(b, m), a, h2, ey))
    case False{} False{}:
      K.ff(So(Nat.is_le(Nat.add(a, n), c) || Nat.is_le(Nat.add(c, k), a)), h)

def in.spot(+a: Nat, +n: Nat, +b: Nat, +m: Nat, +c: Nat, +k: Nat, +h: So(Nat.is_le(b, c) && Nat.is_le(Nat.add(c, k), Nat.add(b, m))), ap: So(Nat.is_le(Nat.add(a, n), b) || Nat.is_le(Nat.add(b, m), a))) -> So(Nat.is_le(Nat.add(a, n), c) || Nat.is_le(Nat.add(c, k), a)):
  side(Nat.is_le(Nat.add(a, n), b), Nat.is_le(Nat.add(b, m), a), a, n, b, m, c, k, K.and.l(Nat.is_le(b, c), Nat.is_le(Nat.add(c, k), Nat.add(b, m)), h), K.and.r(Nat.is_le(b, c), Nat.is_le(Nat.add(c, k), Nat.add(b, m)), h), {==}, {==}, ap)

# z: the region c, k lies in the first spot
def have.if(z: Bool, +a: Nat, +n: Nat, +b: Nat, +m: Nat, +c: Nat, +k: Nat, -rest: Bool, ez: {Nat.is_le(b, c) && Nat.is_le(Nat.add(c, k), Nat.add(b, m)) == z : Bool}, +ap: So(Nat.is_le(Nat.add(a, n), b) || Nat.is_le(Nat.add(b, m), a)), h: So(z || rest), ih: So(rest) -> So(Nat.is_le(Nat.add(a, n), c) || Nat.is_le(Nat.add(c, k), a))) -> So(Nat.is_le(Nat.add(a, n), c) || Nat.is_le(Nat.add(c, k), a)):
  match z:
    case True{}:
      in.spot(a, n, b, m, c, k, ez, ap)
    case False{}:
      ih(h)

def have(xs: List<&2, Ro.Spot>, +a: Nat, +n: Nat, +c: Nat, +k: Nat, +ap: So(Ro.Lent.apart(xs, a, n)), h: So(Ne.Lent.have(xs, c, k))) -> So(Nat.is_le(Nat.add(a, n), c) || Nat.is_le(Nat.add(c, k), a)):
  match xs:
    case Nil{}:
      K.ff(So(Nat.is_le(Nat.add(a, n), c) || Nat.is_le(Nat.add(c, k), a)), h)
    case Con{Ro.Spot{+b, +m}, +rest}:
      +one = {Nat.is_le(Nat.add(a, n), b) || Nat.is_le(Nat.add(b, m), a) : Bool}
      have.if(Nat.is_le(b, c) && Nat.is_le(Nat.add(c, k), Nat.add(b, m)), a, n, b, m, c, k, Ne.Lent.have(rest, c, k), {==}, K.and.l(one, Ro.Lent.apart(rest, a, n), ap), h, g => have(rest, a, n, c, k, K.and.r(one, Ro.Lent.apart(rest, a, n), ap), g))

def last.or(p: Bool, q: Bool, -r: Bool, +x: Bool, +y: Bool, h: So((p || q) || r), f: So(r) -> So(x || y)) -> So(((p || q) || x) || y):
  match p q:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      f(h)

def backing(b: Maybe<&2, H.Backing>, +slot: Nat, +xs: List<&2, Ro.Spot>, +a: Nat, +n: Nat, +ap: So(Ro.Lent.apart(xs, a, n)), h: So(Ne.Backing.is_lent(b, slot, xs))) -> So(H.Backing.safe(b, slot, a, Nat.add(a, n))):
  match b:
    case None{}:
      {==}
    case Some{H.Backing{None{}, _, _, _}}:
      {==}
    case Some{H.Backing{Some{+owner}, _, +c, +k}}:
      last.or(Bool.not(Nat.is_eq(slot, owner)), Nat.is_eq(k, 0n), Ne.Lent.have(xs, c, k), Nat.is_le(Nat.add(a, n), c), Nat.is_le(Nat.add(c, k), a), h, g => have(xs, a, n, c, k, ap, g))

def both(a: Bool, -b: Bool, h: So(a), g: So(b)) -> So(a && b):
  match a:
    case True{}:
      g
    case False{}:
      h

def all(+p: Bool, +q: Bool, +r: Bool, +x: Bool, +y: Bool, -z: Bool, +h: So((p && q) && r), f: So(p) -> So(x), g: So(q) -> So(y), e: So(r) -> So(z)) -> So((x && y) && z):
  both(x && y, z, both(x, y, f(K.and.l(p, q, K.and.l(p && q, r, h))), g(K.and.r(p, q, K.and.l(p && q, r, h)))), e(K.and.r(p && q, r, h)))

def regions(t: H.Regions(), +slot: Nat, +xs: List<&2, Ro.Spot>, +a: Nat, +n: Nat, +ap: So(Ro.Lent.apart(xs, a, n)), +h: So(Ne.Regions.are_lent(t, slot, xs))) -> So(H.Regions.safe(t, slot, a, Nat.add(a, n))):
  match t:
    case Tr.Tree.none{}:
      {==}
    case Tr.Tree.node{+b, +x, +y}:
      all(Ne.Backing.is_lent(b, slot, xs), Ne.Regions.are_lent(x, slot, xs), Ne.Regions.are_lent(y, slot, xs), H.Backing.safe(b, slot, a, Nat.add(a, n)), H.Regions.safe(x, slot, a, Nat.add(a, n)), H.Regions.safe(y, slot, a, Nat.add(a, n)), h,
        g => backing(b, slot, xs, a, n, ap, g), g => regions(x, slot, xs, a, n, ap, g), g => regions(y, slot, xs, a, n, ap, g))

def pins(ps: List<&2, H.Pin>, +slot: Nat, +xs: List<&2, Ro.Spot>, +a: Nat, +n: Nat, +ap: So(Ro.Lent.apart(xs, a, n)), +h: So(Ne.Pins.are_lent(ps, slot, xs))) -> So(H.Pins.safe(ps, slot, a, Nat.add(a, n))):
  match ps:
    case Nil{}:
      {==}
    case Con{H.Pin{+owner, +c, +k, _}, +rest}:
      +b = {Some{H.Backing{Some{owner}, 0n, c, k}} : Maybe<&2, H.Backing>}
      both(H.Backing.safe(b, slot, a, Nat.add(a, n)), H.Pins.safe(rest, slot, a, Nat.add(a, n)), backing(b, slot, xs, a, n, ap, K.and.l(Ne.Backing.is_lent(b, slot, xs), Ne.Pins.are_lent(rest, slot, xs), h)), pins(rest, slot, xs, a, n, ap, K.and.r(Ne.Backing.is_lent(b, slot, xs), Ne.Pins.are_lent(rest, slot, xs), h)))

def port(p: Maybe<&2, H.Port>, +slot: Nat, +xs: List<&2, Ro.Spot>, +a: Nat, +n: Nat, +ap: So(Ro.Lent.apart(xs, a, n)), +h: So(Ne.Port.is_lent(p, slot, xs))) -> So(H.Port.safe(p, slot, a, Nat.add(a, n))):
  match p:
    case None{}:
      {==}
    case Some{H.Port.idle{_}}:
      {==}
    case Some{H.Port.running{+ps}}:
      pins(ps, slot, xs, a, n, ap, h)

def ports(t: H.Ports(), +slot: Nat, +xs: List<&2, Ro.Spot>, +a: Nat, +n: Nat, +ap: So(Ro.Lent.apart(xs, a, n)), +h: So(Ne.Ports.are_lent(t, slot, xs))) -> So(H.Ports.safe(t, slot, a, Nat.add(a, n))):
  match t:
    case Tr.Tree.none{}:
      {==}
    case Tr.Tree.node{+p, +x, +y}:
      all(Ne.Port.is_lent(p, slot, xs), Ne.Ports.are_lent(x, slot, xs), Ne.Ports.are_lent(y, slot, xs), H.Port.safe(p, slot, a, Nat.add(a, n)), H.Ports.safe(x, slot, a, Nat.add(a, n)), H.Ports.safe(y, slot, a, Nat.add(a, n)), h,
        g => port(p, slot, xs, a, n, ap, g), g => ports(x, slot, xs, a, n, ap, g), g => ports(y, slot, xs, a, n, ap, g))

def of.if(z: Bool, +slot: Nat, +t: H.Regions(), +ps: H.Ports(), +xs: List<&2, Ro.Spot>, +a: Nat, +n: Nat, +ap: So(Ro.Lent.apart(xs, a, n)), +ez: {Ne.Regions.are_lent(t, slot, xs) && Ne.Ports.are_lent(ps, slot, xs) == z : Bool}) -> So(H.Live.safe(Bool.pick(H.Live, z, H.Live{slot, t, ps}, Ne.Live.none()), a, n)):
  match z:
    case True{}:
      or.r(Nat.is_eq(n, 0n), H.Regions.safe(t, slot, a, Nat.add(a, n)) && H.Ports.safe(ps, slot, a, Nat.add(a, n)), both(H.Regions.safe(t, slot, a, Nat.add(a, n)), H.Ports.safe(ps, slot, a, Nat.add(a, n)),
        regions(t, slot, xs, a, n, ap, K.and.l(Ne.Regions.are_lent(t, slot, xs), Ne.Ports.are_lent(ps, slot, xs), ez)), ports(ps, slot, xs, a, n, ap, K.and.r(Ne.Regions.are_lent(t, slot, xs), Ne.Ports.are_lent(ps, slot, xs), ez))))
    case False{}:
      or.r(Nat.is_eq(n, 0n), True{}, {==})

def of(live: H.Live, +xs: List<&2, Ro.Spot>, +a: Nat, +n: Nat, +ap: So(Ro.Lent.apart(xs, a, n))) -> So(H.Live.safe(Ne.Live.of(live, xs), a, n)):
  match live:
    case H.Live{+slot, +t, +ps}:
      of.if(Ne.Regions.are_lent(t, slot, xs) && Ne.Ports.are_lent(ps, slot, xs), slot, t, ps, xs, a, n, ap, {==})

# LAW: a role of the pair can count on it: the host protects only what this role lent
def live(+live: H.Live, +xs: List<&2, Ro.Spot>) -> Ro.Live.is_fair(Ne.Live.of(live, xs), xs):
  +a => +n => ap => of(live, xs, a, n, ap)

# LAW: a role that takes nothing in place gets a copy
def mapped(takes: R.Reach, +mapped: Bool) -> Ro.Mapped.is_fair(takes, Ne.Mapped.of(takes, mapped)):
  match takes:
    case R.Reach.never{}:
      {==}
    case R.Reach.between{}:
      Unit{}
    case R.Reach.always{}:
      Unit{}
