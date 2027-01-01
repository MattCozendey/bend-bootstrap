# goes_map.bend for a simple machine whose answers are in its slot
# ================================================================
#
# LEMMA goes.slot: goes.map, where a step also chooses the slot of Y (paged.bend).
# LEMMA goes.short: a machine that gives up in its first step is right, also when its fuel is too short for that and the role is not due.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../Pair/Model/host.bend as H
import ../../../Pair/body.bend as B
import ../../../Pair/role.bend as Ro
import ../../reach.bend as R
import ../../target.bend as T
import ./goes_map.bend as G

def Slot(k: Nat) -> H.Live:
  H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}

def slot.fair(+k: Nat, +lent: List<&2, Ro.Spot>) -> Ro.Live.is_fair(Slot(k), lent):
  +a => +n => h => G.none.safe(n)

# what a step owes: a slot and a fuel of Y, whose step it stands for
def Step(-X: Data, -Y: Data, rel: X -> Y -> Data, +due: Bool, +fy: Nat, +long: Nat, +most: Nat, +size: Nat, -my: Nat -> Nat -> Maybe<&2, H.Pulse<Y>>, -mx: Maybe<&2, H.Pulse<X>>) -> Type:
  Sigma<Nat, k => Sigma<Nat, g => Ro.Due.is_met(Ro.Due{due, fy, long, most}, g, size) & G.Pulse.same(X, Y, rel, due, my(k)(g), mx)>>

def slot.map(~X: Data, ~Y: Data, ~rel: Bool -> Bool -> Nat -> Nat -> Nat -> X -> Y -> Data, ~read_x: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_y: Y -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~reads: @+due: Bool -> @+fx: Nat -> @+fy: Nat -> @+long: Nat -> @+x: X -> @+y: Y -> @+w: rel(True{})(due)(fx)(fy)(long)(x)(y) -> @+a: Nat -> @+n: Nat -> @+bs: T.Bytes() -> {read_y(y)(a)(n) == Some{bs} : Maybe<&2, T.Bytes()>} -> {read_x(x)(a)(n) == Some{bs} : Maybe<&2, T.Bytes()>},
  +due: Bool, +fx: Nat, +fy: Nat, +long: Nat, +most: Nat, +mx: Maybe<&2, H.Pulse<X>>, my: Nat -> Nat -> Maybe<&2, H.Pulse<Y>>, +size: Nat, +r: Ro.Run, +main: Bool, +ns: B.Names, +t: Ro.Talk, -p: Y -> Ro.Talk -> Type, -q: X -> Ro.Talk -> Type,
  k: @+a: X -> @+b: Y -> @+w: rel(True{})(due)(fx)(fy)(long)(a)(b) -> @+v: Ro.Talk -> p(b)(v) -> q(a)(v),
  z: Step(X, Y, a => b => rel(True{})(due)(fx)(fy)(long)(a)(b), due, fy, long, most, size, my, mx), h: @+k: Nat -> @+g: Nat -> Ro.Due.is_met(Ro.Due{due, fy, long, most}, g, size) -> Ro.Pulse.is_right(~Y, ~read_y, my(k)(g), r, main, Ro.Due{due, fy, long, most}, ns, t, p)) ->
  Ro.Pulse.is_right(~X, ~read_x, mx, r, main, Ro.Due{due, fx, long, most}, ns, t, q):
  (+j, z1) = z
  G.step.map(~X, ~Y, ~rel, ~read_x, ~read_y, ~reads, due, fx, fy, long, most, mx, my(j), g => Ro.Due.is_met(Ro.Due{due, fy, long, most}, g, size), r, main, ns, t, p, q, k, z1, h(j))

# LEMMA
def goes.slot(~X: Data, ~Y: Data, ~rel: Bool -> Bool -> Nat -> Nat -> Nat -> X -> Y -> Data, ~read_x: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_y: Y -> Nat -> Nat -> Maybe<&2, T.Bytes()>,
  ~drive_x: H.Live -> Bool -> Nat -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~drive_y: H.Live -> Bool -> Nat -> Y -> T.Bytes() -> Maybe<&2, H.Pulse<Y>>,
  ~reads: @+due: Bool -> @+fx: Nat -> @+fy: Nat -> @+long: Nat -> @+x: X -> @+y: Y -> @+w: rel(True{})(due)(fx)(fy)(long)(x)(y) -> @+a: Nat -> @+n: Nat -> @+bs: T.Bytes() -> {read_y(y)(a)(n) == Some{bs} : Maybe<&2, T.Bytes()>} -> {read_x(x)(a)(n) == Some{bs} : Maybe<&2, T.Bytes()>},
  ~steps: @+on: Bool -> @+due: Bool -> @+fx: Nat -> @+fy: Nat -> @+long: Nat -> @+x: X -> @+y: Y -> @+w: rel(on)(due)(fx)(fy)(long)(x)(y) -> @+live: H.Live -> @+mapped: Bool -> Ro.Live.is_fair(live, Nil{}) -> {mapped == False{} : Bool} -> @+f: Nat -> @+bs: T.Bytes() -> @+most: Nat ->
    Ro.Due.is_met(Ro.Due{due, fx, long, most}, f, Ro.size(bs)) -> Step(X, Y, a => b => rel(True{})(due)(fx)(fy)(long)(a)(b), due, fy, long, most, Ro.size(bs), k => g => drive_y(Slot(k))(False{})(g)(y)(bs), drive_x(live)(mapped)(f)(x)(bs)),
  n: Nat, +r: Ro.Run, +main: Bool, +on: Bool, +due: Bool, +fx: Nat, +fy: Nat, +long: Nat, +most: Nat, +ns: B.Names, +x: X, +y: Y, +w: rel(on)(due)(fx)(fy)(long)(x)(y), +t: Ro.Talk,
  h: Ro.Role.goes(~Y, ~read_y, ~drive_y, ~R.Reach.never{}, ~R.Reach.never{}, n, r, main, Ro.Due{due, fy, long, most}, ns, y, t)) -> Ro.Role.goes(~X, ~read_x, ~drive_x, ~R.Reach.never{}, ~R.Reach.never{}, n, r, main, Ro.Due{due, fx, long, most}, ns, x, t):
  match n:
    case 0n: h
    case 1n+(+m):
      +f => +live => +mapped => +ss => +u => +cs => +heard => claims => met => fair => far =>
        slot.map(~X, ~Y, ~rel, ~read_x, ~read_y, ~reads, due, fx, fy, long, most, drive_x(live)(mapped)(f)(x)(Ro.Says.bytes(ss)), k => g => drive_y(Slot(k))(False{})(g)(y)(Ro.Says.bytes(ss)), Ro.size(Ro.Says.bytes(ss)), r, main, ns, u,
          b => v => Ro.Role.goes(~Y, ~read_y, ~drive_y, ~R.Reach.never{}, ~R.Reach.never{}, m, r, main, Ro.Due{due, fy, long, most}, ns, b, v), a => v => Ro.Role.goes(~X, ~read_x, ~drive_x, ~R.Reach.never{}, ~R.Reach.never{}, m, r, main, Ro.Due{due, fx, long, most}, ns, a, v),
          +a => +b => +w1 => +v => j => goes.slot(~X, ~Y, ~rel, ~read_x, ~read_y, ~drive_x, ~drive_y, ~reads, ~steps, m, r, main, True{}, due, fx, fy, long, most, ns, a, b, w1, v, j),
          steps(on)(due)(fx)(fy)(long)(x)(y)(w)(live)(mapped)(fair)(far)(f)(Ro.Says.bytes(ss))(most)(met),
          +k => +g => met2 => h(g)(Slot(k))(False{})(ss)(u)(cs)(heard)(claims)(met2)(slot.fair(k, Nil{}))({==}))

# A machine that gives up
# -----------------------

def Pulse.quits(-X: Data, due: Bool, m: Maybe<&2, H.Pulse<X>>) -> Data:
  match m:
    case Some{H.Pulse.end{_, +o}}: G.Quits(due, o)
    case Some{H.Pulse.reply{_, _}}: Empty
    case None{}: Empty

def pulse.short(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, m: Maybe<&2, H.Pulse<X>>, +r: Ro.Run, +main: Bool, +due: Bool, +fx: Nat, +long: Nat, +most: Nat, +ns: B.Names, +t: Ro.Talk, -q: X -> Ro.Talk -> Type, h: Pulse.quits(X, due, m)) ->
  Ro.Pulse.is_right(~X, ~read, m, r, main, Ro.Due{due, fx, long, most}, ns, t, q):
  match m:
    case None{}: h
    case Some{H.Pulse.reply{+a, +bs}}: Empty.absurd(Ro.Pulse.is_right(~X, ~read, Some{H.Pulse.reply{a, bs}}, r, main, Ro.Due{due, fx, long, most}, ns, t, q), h)
    case Some{H.Pulse.end{_, +o}}: G.end.quits(o, r, main, due, t, h)

# LEMMA
def goes.short(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> Nat -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, +m: Nat, +r: Ro.Run, +main: Bool, +due: Bool, +fx: Nat, +long: Nat, +most: Nat, +ns: B.Names, +x: X, +t: Ro.Talk,
  q: @+live: H.Live -> @+mapped: Bool -> Ro.Live.is_fair(live, Nil{}) -> {mapped == False{} : Bool} -> @+f: Nat -> @+bs: T.Bytes() -> Ro.Due.is_met(Ro.Due{due, fx, long, most}, f, Ro.size(bs)) -> Pulse.quits(X, due, drive(live)(mapped)(f)(x)(bs))) ->
  Ro.Role.goes(~X, ~read, ~drive, ~R.Reach.never{}, ~R.Reach.never{}, 1n+m, r, main, Ro.Due{due, fx, long, most}, ns, x, t):
  +f => +live => +mapped => +ss => +u => +cs => heard => claims => met => fair => far =>
    pulse.short(~X, ~read, drive(live)(mapped)(f)(x)(Ro.Says.bytes(ss)), r, main, due, fx, long, most, ns, u, y => v => Ro.Role.goes(~X, ~read, ~drive, ~R.Reach.never{}, ~R.Reach.never{}, m, r, main, Ro.Due{due, fx, long, most}, ns, y, v),
      q(live)(mapped)(fair)(far)(f)(Ro.Says.bytes(ss))(met))
