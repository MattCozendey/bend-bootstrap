import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../reach.bend as R
import ../../target.bend as T
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../Pair/Model/host.bend as H
import ../../../Pair/role.bend as Ro
import ../../../Pair/body.bend as B
import ../../outcome.bend as Oc
import ./state.bend as S
import ./goes_map.bend as G

def Rel(on: Bool, due: Bool, fx: Nat, fy: Nat, long: Nat, x: S.Cell, y: S.Cell) -> Data:
  Gc.And({fx == fy : Nat}, {x == y : S.Cell})

def read.of(+x: S.Cell, +y: S.Cell, e: {x == y : S.Cell}, +a: Nat, +n: Nat, +bs: T.Bytes(), h: {S.Cell.read(y, a, n) == Some{bs} : Maybe<&2, T.Bytes()>}) -> {S.Cell.read(x, a, n) == Some{bs} : Maybe<&2, T.Bytes()>}:
  %Equal.sym(S.Cell, x, y, e) : {S.Cell.read(_, a, n) == Some{bs} : Maybe<&2, T.Bytes()>}
  h

def reads(+due: Bool, +fx: Nat, +fy: Nat, +long: Nat, +x: S.Cell, +y: S.Cell, +w: Rel(True{}, due, fx, fy, long, x, y), +a: Nat, +n: Nat, +bs: T.Bytes(), h: {S.Cell.read(y, a, n) == Some{bs} : Maybe<&2, T.Bytes()>}) -> {S.Cell.read(x, a, n) == Some{bs} : Maybe<&2, T.Bytes()>}:
  read.of(x, y, K.p2.snd({fx == fy : Nat}, {x == y : S.Cell}, w), a, n, bs, h)

def end(+due: Bool, m: Maybe<&2, H.Pulse<S.Cell>>, +fx: Nat, +fy: Nat, +long: Nat, +e: {fx == fy : Nat}) -> G.Pulse.same(S.Cell, S.Cell, a => b => Rel(True{}, due, fx, fy, long, a, b), due, m, m):
  match m:
    case None{}: Unit{}
    case Some{H.Pulse.end{_, _}}: Inr{Inl{{==}}}
    case Some{H.Pulse.reply{_, _}}: ({==}, (e, {==}))

def drive.any(-l: H.Live, -m: Bool, -f: Nat, x: S.Cell, -bs: T.Bytes()) -> {S.Cell.drive(l, m, f, x, bs) == S.Cell.drive(G.Live.none(), False{}, f, x, bs) : Maybe<&2, H.Pulse<S.Cell>>}:
  match x:
    case S.Cell{_, _}: {==}

def step.of(+due: Bool, +fx: Nat, +fy: Nat, +long: Nat, +x: S.Cell, +y: S.Cell, w: Rel(True{}, due, fx, fy, long, x, y), +live: H.Live, +mapped: Bool, +f: Nat, +bs: T.Bytes(), +most: Nat, met: Ro.Due.is_met(Ro.Due{due, fx, long, most}, f, Ro.size(bs))) ->
  Sigma<Nat, g => Ro.Due.is_met(Ro.Due{due, fy, long, most}, g, Ro.size(bs)) & G.Pulse.same(S.Cell, S.Cell, a => b => Rel(True{}, due, fx, fy, long, a, b), due, S.Cell.drive(G.Live.none(), False{}, g, y, bs), S.Cell.drive(live, mapped, f, x, bs))>:
  (+e, +ex) = w
  (f, ((%e : Ro.Due.is_met(Ro.Due{due, _, long, most}, f, Ro.size(bs)); met : Ro.Due.is_met(Ro.Due{due, fy, long, most}, f, Ro.size(bs))),
    (%ex : G.Pulse.same(S.Cell, S.Cell, a => b => Rel(True{}, due, fx, fy, long, a, b), due, S.Cell.drive(G.Live.none(), False{}, f, _, bs), S.Cell.drive(live, mapped, f, x, bs));
     (%drive.any(live, mapped, f, x, bs) : G.Pulse.same(S.Cell, S.Cell, a => b => Rel(True{}, due, fx, fy, long, a, b), due, _, S.Cell.drive(live, mapped, f, x, bs));
      end(due, S.Cell.drive(live, mapped, f, x, bs), fx, fy, long, e)
      : G.Pulse.same(S.Cell, S.Cell, a => b => Rel(True{}, due, fx, fy, long, a, b), due, S.Cell.drive(G.Live.none(), False{}, f, x, bs), S.Cell.drive(live, mapped, f, x, bs))) : G.Pulse.same(S.Cell, S.Cell, a => b => Rel(True{}, due, fx, fy, long, a, b), due, S.Cell.drive(G.Live.none(), False{}, f, y, bs), S.Cell.drive(live, mapped, f, x, bs)))))

def steps(+on: Bool, +due: Bool, +fx: Nat, +fy: Nat, +long: Nat, +x: S.Cell, +y: S.Cell, +w: Rel(on, due, fx, fy, long, x, y), +live: H.Live, +mapped: Bool, fair: Ro.Live.is_fair(live, Nil{}), far: {mapped == False{} : Bool}, +f: Nat, +bs: T.Bytes(), +most: Nat,
  met: Ro.Due.is_met(Ro.Due{due, fx, long, most}, f, Ro.size(bs))) ->
  Sigma<Nat, g => Ro.Due.is_met(Ro.Due{due, fy, long, most}, g, Ro.size(bs)) & G.Pulse.same(S.Cell, S.Cell, a => b => Rel(True{}, due, fx, fy, long, a, b), due, S.Cell.drive(G.Live.none(), False{}, g, y, bs), S.Cell.drive(live, mapped, f, x, bs))>:
  step.of(due, fx, fy, long, x, y, w, live, mapped, f, bs, most, met)

def eq.of(-f: Nat, -x: S.Cell) -> Gc.And({f == f : Nat}, {x == x : S.Cell}):
  ({==}, {==})

def try(+n: Nat, +r: Ro.Run, +main: Bool, +due: Bool, +f: Nat, +long: Nat, +most: Nat, +ns: B.Names, +x: S.Cell, +t: Ro.Talk,
  h: Ro.Role.goes(~S.Cell, ~S.Cell.read, ~S.Cell.drive, ~R.Reach.never{}, ~R.Reach.never{}, n, r, main, Ro.Due{due, f, long, most}, ns, x, t)) -> Ro.Role.goes(~S.Cell, ~S.Cell.read, ~S.Cell.drive, ~R.Reach.never{}, ~R.Reach.never{}, n, r, main, Ro.Due{due, f, long, most}, ns, x, t):
  G.goes.map(~S.Cell, ~S.Cell, ~Rel, ~S.Cell.read, ~S.Cell.read, ~S.Cell.drive, ~S.Cell.drive, ~reads, ~steps, n, r, main, True{}, due, f, f, long, most, ns, x, x, eq.of(f, x), t, h)

def try2(+m: Nat, +r: Ro.Run, +main: Bool, +due: Ro.Due, +ns: B.Names, +x: S.Cell, +t: Ro.Talk, q: G.Ends(S.Cell, l => p => f => y => bs => S.Cell.drive(l, p, f, y, bs), x)) -> Ro.Role.goes(~S.Cell, ~S.Cell.read, ~S.Cell.drive, ~R.Reach.never{}, ~R.Reach.never{}, 1n+m, r, main, due, ns, x, t):
  G.goes.quits(~S.Cell, ~S.Cell.read, ~S.Cell.drive, m, r, main, due, ns, x, t, q)
