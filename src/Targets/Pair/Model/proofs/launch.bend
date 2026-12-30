# What a launch gets in a run
# ===========================

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/tree_nat.bend as Tn
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/target.bend as T
import ../../../shared/reach.bend as R
import ../../../shared/outcome.bend as Oc
import ../host.bend as H
import ./host.bend as S
import ./facts.bend as F
import ./moves.bend as M
import ./results.bend as Re
import ./fine.bend as Fi
import ./collect.bend as Co
import ./views.bend as V
import ./input.bend as I

def range.private(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Fine: E -> Data, ~holds: F.Table.keeps(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~back: F.Table.back(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~private: F.Private.stays(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), +e: E, +e1: E, +fine: Fine(e), +c: S.Ex(H.Change, d => {change(e)(d) == Some{e1} : Maybe<&2, E>}), +a: Nat, +n: Nat, +new: S.Named(registry(e1), None{}, a, n)) -> {local(e1)(a)(n) == local(e)(a)(n) : M.MB()}:
  V.change.local(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~private, e, e1, fine, c, a, n, V.change.back(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~back, e, e1, fine, c, None{}, a, n, new), new)

# the keep of a launch changes no byte of a range that it leaves in the table
def range.same(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Fine: E -> Data, ~holds: F.Table.keeps(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~back: F.Table.back(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~private: F.Private.stays(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), s: Maybe<&2, H.Backing>, +e: E, +e1: E, fine: Fine(e), +c: S.Ex(H.Change, d => {change(e)(d) == Some{e1} : Maybe<&2, E>}), +xs: S.Actors(X), +r: H.Range, at: {H.Range.lookup(r, registry(e1)) == s : Maybe<&2, H.Backing>}) ->
  {F.Range.reads(~E, ~X, ~read, ~local, e1, xs, s) == F.Range.reads(~E, ~X, ~read, ~local, e, xs, s) : M.MB()}:
  match s:
    case None{}:
      {==}
    case Some{H.Backing{Some{_}, _, _, _}}:
      {==}
    case Some{H.Backing{None{}, +v, +a, +n}}:
      range.private(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~holds, ~back, ~private, e, e1, fine, c, a, n, (r, (v, at)))

def input.same(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Fine: E -> Data, ~holds: F.Table.keeps(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~back: F.Table.back(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~private: F.Private.stays(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), i: H.Input, +e: E, +e1: E, +fine: Fine(e), +c: S.Ex(H.Change, d => {change(e)(d) == Some{e1} : Maybe<&2, E>}), +xs: S.Actors(X)) -> {F.Input.reads(~E, ~X, ~read, ~local, e1, xs, registry(e1), i) == F.Input.reads(~E, ~X, ~read, ~local, e, xs, registry(e1), i) : M.MB()}:
  match i:
    case H.Input.end{}:
      {==}
    case H.Input.byte{+b, +tail}:
      Equal.cong(M.MB(), M.MB(), z => F.Input.join(Some{[b]}, z), F.Input.reads(~E, ~X, ~read, ~local, e1, xs, registry(e1), tail), F.Input.reads(~E, ~X, ~read, ~local, e, xs, registry(e1), tail), input.same(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~holds, ~back, ~private, tail, e, e1, fine, c, xs))
    case H.Input.bind{+r, +tail}:
      K.cong2(M.MB(), M.MB(), M.MB(), y => z => F.Input.join(y, z), F.Range.reads(~E, ~X, ~read, ~local, e1, xs, H.Range.lookup(r, registry(e1))), F.Range.reads(~E, ~X, ~read, ~local, e, xs, H.Range.lookup(r, registry(e1))),
        F.Input.reads(~E, ~X, ~read, ~local, e1, xs, registry(e1), tail), F.Input.reads(~E, ~X, ~read, ~local, e, xs, registry(e1), tail), range.same(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~holds, ~back, ~private, H.Range.lookup(r, registry(e1)), e, e1, fine, c, xs, r, {==}), input.same(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~holds, ~back, ~private, tail, e, e1, fine, c, xs))
    case H.Input.copy{+r, +tail}:
      K.cong2(M.MB(), M.MB(), M.MB(), y => z => F.Input.join(y, z), F.Range.reads(~E, ~X, ~read, ~local, e1, xs, H.Range.lookup(r, registry(e1))), F.Range.reads(~E, ~X, ~read, ~local, e, xs, H.Range.lookup(r, registry(e1))),
        F.Input.reads(~E, ~X, ~read, ~local, e1, xs, registry(e1), tail), F.Input.reads(~E, ~X, ~read, ~local, e, xs, registry(e1), tail), range.same(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~holds, ~back, ~private, H.Range.lookup(r, registry(e1)), e, e1, fine, c, xs, r, {==}), input.same(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~holds, ~back, ~private, tail, e, e1, fine, c, xs))

def first.moved(+a: M.MB(), +b: M.MB(), +bs: T.Bytes(), -P: Data, e: {b == a : M.MB()}, h: K.P2({b == Some{bs} : M.MB()}, P)) -> K.P2({a == Some{bs} : M.MB()}, P):
  match h:
    case (eq, p):
      (Equal.trans(M.MB(), a, b, Some{bs}, Equal.sym(M.MB(), b, a, e), eq), p)

# LEMMA 1c for a request: the slice gets the bytes that the ranges of its input have in the host before the launch, in their order, and each range that is bound has a view
def given.reads(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Fine: E -> Data, ~holds: F.Table.keeps(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~back: F.Table.back(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~private: F.Private.stays(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), h: H.Host<E, X>, +k: Nat, +keep: List<&2, H.Range>, +i: H.Input, +e1: E, +w: Bool, +x: X, +bs: T.Bytes(), +pins: List<&2, H.Pin>, fine: Fine(S.Host.env(E, X, h)), g: Co.Given(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, k, keep, i, e1, w, x, bs, pins)) ->
  K.P2({F.Input.reads(~E, ~X, ~read, ~local, S.Host.env(E, X, h), S.Host.actors(E, X, h), registry(e1), i) == Some{bs} : M.MB()}, F.Pins.are(pins, F.Input.binds(registry(e1), i))):
  match h:
    case H.Host{+e, +ps, +xs}:
      (+kept, ((+qs, im), _)) = g
      first.moved(F.Input.reads(~E, ~X, ~read, ~local, e, xs, registry(e1), i), F.Input.reads(~E, ~X, ~read, ~local, e1, xs, registry(e1), i), bs, F.Pins.are(pins, F.Input.binds(registry(e1), i)), input.same(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~holds, ~back, ~private, i, e, e1, fine, (H.Change{keep, Nil{}}, kept), xs), I.launch.reads(~E, ~X, ~route, ~read, ~local, e1, xs, i, k, ps, registry(e1), w, bs, qs, pins, im))

def Gets(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +h: H.Host<E, X>, +g: H.Host<E, X>, +k: Nat, +keep: List<&2, H.Range>, +i: H.Input) -> Data:
  S.Ex(E, e1 => S.Ex(Bool, w => S.Ex(X, x => S.Ex(T.Bytes(), bs => S.Ex(List<&2, H.Pin>, pins => K.P2(Co.Given(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, k, keep, i, e1, w, x, bs, pins), K.P2(
    K.P2({F.Input.reads(~E, ~X, ~read, ~local, S.Host.env(E, X, h), S.Host.actors(E, X, h), registry(e1), i) == Some{bs} : M.MB()}, F.Pins.are(pins, F.Input.binds(registry(e1), i))),
    S.Ex(H.Pulse<X>, p => K.P2({drive(e1)(k)(H.Live{k, registry(e1), S.Host.ports(E, X, h)})(w)(x)(bs) == Some{p} : Maybe<&2, H.Pulse<X>>}, Re.Waits(~X, E, g, k, x, p, pins))))))))))

def launched.gets(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Fine: E -> Data, ~holds: F.Table.keeps(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~back: F.Table.back(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~private: F.Private.stays(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), +h: H.Host<E, X>, +g: H.Host<E, X>, +k: Nat, +keep: List<&2, H.Range>, +i: H.Input, fine: Fine(S.Host.env(E, X, h)), l: Co.Launched(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, g, k, keep, i)) -> Gets(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, g, k, keep, i):
  (+e1, (+w, (+x, (+bs, (+pins, (+gv, (+p, (ran, (_, wt))))))))) = l
  (e1, (w, (x, (bs, (pins, (gv, (given.reads(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~holds, ~back, ~private, h, k, keep, i, e1, w, x, bs, pins, fine, gv), (p, (ran, wt)))))))))

# LEMMA 1c in a run: this holds for each launch whose answer is not wrong
def launch.gets(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Fine: E -> Data, ~holds: F.Table.keeps(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~back: F.Table.back(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~private: F.Private.stays(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), +e0: E, +fine: Fine(e0), +qs0: Co.RQ(), +k: Nat, +keep: List<&2, H.Range>, +drops: List<&2, H.Range>, +i: H.Input, ok: {S.Answer.is_wrong(S.Response.answer(H.Host<E, X>, H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), H.Request.step{k, H.Change{keep, drops}, i}))) == False{} : Bool}) ->
  Gets(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), Con{H.Request.step{k, H.Change{keep, drops}, i}, qs0}), k, keep, i):
  launched.gets(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~holds, ~back, ~private, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), Con{H.Request.step{k, H.Change{keep, drops}, i}, qs0}), k, keep, i,
    Fi.host.fine(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~holds, e0, qs0, fine), Co.step.launched(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), k, keep, drops, i, ok))
