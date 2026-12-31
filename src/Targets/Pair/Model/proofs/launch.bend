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

# BY NAME
# -------

def join.none(w: M.MB()) -> {F.Input.join(w, None{}) == None{} : M.MB()}:
  match w:
    case None{}:
      {==}
    case Some{_}:
      {==}

# two inputs with the same bytes at the front and at the back are the same
def join.named(~E: Data, ~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, +e: E, +xs: S.Actors(X), s: Maybe<&2, H.Backing>, +u: Maybe<&2, H.Backing>, y: M.MB(), +z: M.MB(), +bs: T.Bytes(),
  at: @+b: H.Backing -> {s == Some{b} : Maybe<&2, H.Backing>} -> {u == Some{b} : Maybe<&2, H.Backing>}, rest: @+ys: T.Bytes() -> {y == Some{ys} : M.MB()} -> {z == Some{ys} : M.MB()},
  h: {F.Input.join(F.Range.reads(~E, ~X, ~read, ~local, e, xs, s), y) == Some{bs} : M.MB()}) -> {F.Input.join(F.Range.reads(~E, ~X, ~read, ~local, e, xs, u), z) == Some{bs} : M.MB()}:
  match s y:
    case Some{+b} Some{+ys}:
      %Equal.sym(Maybe<&2, H.Backing>, u, Some{b}, at(b)({==})) : {F.Input.join(F.Range.reads(~E, ~X, ~read, ~local, e, xs, _), z) == Some{bs} : M.MB()}
      %Equal.sym(M.MB(), z, Some{ys}, rest(ys)({==})) : {F.Input.join(F.Range.reads(~E, ~X, ~read, ~local, e, xs, Some{b}), _) == Some{bs} : M.MB()}
      h
    case Some{+b} None{}:
      K.none.some(T.Bytes(), {F.Input.join(F.Range.reads(~E, ~X, ~read, ~local, e, xs, u), z) == Some{bs} : M.MB()}, bs, Equal.trans(M.MB(), None{}, F.Input.join(F.Range.reads(~E, ~X, ~read, ~local, e, xs, Some{b}), None{}), Some{bs},
        Equal.sym(M.MB(), F.Input.join(F.Range.reads(~E, ~X, ~read, ~local, e, xs, Some{b}), None{}), None{}, join.none(F.Range.reads(~E, ~X, ~read, ~local, e, xs, Some{b}))), h))
    case None{} Some{_}:
      K.none.some(T.Bytes(), {F.Input.join(F.Range.reads(~E, ~X, ~read, ~local, e, xs, u), z) == Some{bs} : M.MB()}, bs, h)
    case None{} None{}:
      K.none.some(T.Bytes(), {F.Input.join(F.Range.reads(~E, ~X, ~read, ~local, e, xs, u), z) == Some{bs} : M.MB()}, bs, h)

def byte.named(+b: Word(8n), y: M.MB(), +z: M.MB(), +bs: T.Bytes(), rest: @+ys: T.Bytes() -> {y == Some{ys} : M.MB()} -> {z == Some{ys} : M.MB()}, h: {F.Input.join(Some{[b]}, y) == Some{bs} : M.MB()}) -> {F.Input.join(Some{[b]}, z) == Some{bs} : M.MB()}:
  match y:
    case Some{+ys}:
      %Equal.sym(M.MB(), z, Some{ys}, rest(ys)({==})) : {F.Input.join(Some{[b]}, _) == Some{bs} : M.MB()}
      h
    case None{}:
      K.none.some(T.Bytes(), {F.Input.join(Some{[b]}, z) == Some{bs} : M.MB()}, bs, h)

# an input that can be read by the names of t reads the same by the names of u
def input.named(~E: Data, ~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~N: H.Regions() -> H.Regions() -> Data, ~named: @+t: H.Regions() -> @+u: H.Regions() -> N(t)(u) -> F.Names(t, u), i: H.Input, +e: E, +xs: S.Actors(X), +t: H.Regions(), +u: H.Regions(), +n: N(t)(u), +bs: T.Bytes(),
  h: {F.Input.reads(~E, ~X, ~read, ~local, e, xs, t, i) == Some{bs} : M.MB()}) -> {F.Input.reads(~E, ~X, ~read, ~local, e, xs, u, i) == Some{bs} : M.MB()}:
  match i:
    case H.Input.end{}:
      h
    case H.Input.byte{+b, +tail}:
      byte.named(b, F.Input.reads(~E, ~X, ~read, ~local, e, xs, t, tail), F.Input.reads(~E, ~X, ~read, ~local, e, xs, u, tail), bs, +ys => eq => input.named(~E, ~X, ~read, ~local, ~N, ~named, tail, e, xs, t, u, n, ys, eq), h)
    case H.Input.bind{+r, +tail}:
      join.named(~E, ~X, ~read, ~local, e, xs, H.Range.lookup(r, t), H.Range.lookup(r, u), F.Input.reads(~E, ~X, ~read, ~local, e, xs, t, tail), F.Input.reads(~E, ~X, ~read, ~local, e, xs, u, tail), bs,
        named(t)(u)(n)(r), +ys => eq => input.named(~E, ~X, ~read, ~local, ~N, ~named, tail, e, xs, t, u, n, ys, eq), h)
    case H.Input.copy{+r, +tail}:
      join.named(~E, ~X, ~read, ~local, e, xs, H.Range.lookup(r, t), H.Range.lookup(r, u), F.Input.reads(~E, ~X, ~read, ~local, e, xs, t, tail), F.Input.reads(~E, ~X, ~read, ~local, e, xs, u, tail), bs,
        named(t)(u)(n)(r), +ys => eq => input.named(~E, ~X, ~read, ~local, ~N, ~named, tail, e, xs, t, u, n, ys, eq), h)

def pin.named(s: Maybe<&2, H.Backing>, +u: Maybe<&2, H.Backing>, pins: List<&2, H.Pin>, +as: List<&2, Maybe<&2, H.Backing>>, +bs: List<&2, Maybe<&2, H.Backing>>, at: @+b: H.Backing -> {s == Some{b} : Maybe<&2, H.Backing>} -> {u == Some{b} : Maybe<&2, H.Backing>},
  rest: @+ps: List<&2, H.Pin> -> F.Pins.are(ps, as) -> F.Pins.are(ps, bs), h: F.Pins.are(pins, Con{s, as})) -> F.Pins.are(pins, Con{u, bs}):
  match pins:
    case Nil{}:
      h
    case Con{H.Pin{+o, +a, +n, _}, +more}:
      ((+v, eq), tail) = h
      ((v, at(H.Backing{Some{o}, v, a, n})(eq)), rest(more)(tail))

def pins.named(~N: H.Regions() -> H.Regions() -> Data, ~named: @+t: H.Regions() -> @+u: H.Regions() -> N(t)(u) -> F.Names(t, u), i: H.Input, +pins: List<&2, H.Pin>, +t: H.Regions(), +u: H.Regions(), +n: N(t)(u), h: F.Pins.are(pins, F.Input.binds(t, i))) -> F.Pins.are(pins, F.Input.binds(u, i)):
  match i:
    case H.Input.end{}:
      h
    case H.Input.byte{_, tail}:
      pins.named(~N, ~named, tail, pins, t, u, n, h)
    case H.Input.copy{_, tail}:
      pins.named(~N, ~named, tail, pins, t, u, n, h)
    case H.Input.bind{+r, +tail}:
      pin.named(H.Range.lookup(r, t), H.Range.lookup(r, u), pins, F.Input.binds(t, tail), F.Input.binds(u, tail), named(t)(u)(n)(r), +ps => p => pins.named(~N, ~named, tail, ps, t, u, n, p), h)

# a change leads from the state of the table u to the one of the table t
def Step(~E: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~Fine: E -> Data, +t: H.Regions(), +u: H.Regions()) -> Data:
  S.Ex(E, e => S.Ex(E, g => K.P2(Fine(e), K.P2(S.Ex(H.Change, d => {change(e)(d) == Some{g} : Maybe<&2, E>}), K.P2({registry(g) == t : H.Regions()}, {registry(e) == u : H.Regions()})))))

def step.named(~E: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~Fine: E -> Data, ~names: F.Change.names(E, registry, change, Fine), +t: H.Regions(), +u: H.Regions(), s: Step(~E, ~registry, ~change, ~Fine, t, u)) -> F.Names(t, u):
  (+e, (+g, (fine, (+c, (tg, ue))))) = s
  %tg : F.Names(_, u)
  %ue : F.Names(registry(g), _)
  names(e)(g)(fine)(c)

def reads.named(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Fine: E -> Data, ~holds: F.Table.keeps(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~back: F.Table.back(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~private: F.Private.stays(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~names: F.Change.names(E, registry, change, Fine), +e: E, +xs: S.Actors(X), +i: H.Input, +e1: E, +bs: T.Bytes(), +pins: List<&2, H.Pin>, +n: Step(~E, ~registry, ~change, ~Fine, registry(e1), registry(e)),
  h: K.P2({F.Input.reads(~E, ~X, ~read, ~local, e, xs, registry(e1), i) == Some{bs} : M.MB()}, F.Pins.are(pins, F.Input.binds(registry(e1), i)))) ->
  K.P2({F.Input.reads(~E, ~X, ~read, ~local, e, xs, registry(e), i) == Some{bs} : M.MB()}, F.Pins.are(pins, F.Input.binds(registry(e), i))):
  match h:
    case (eq, p):
      (input.named(~E, ~X, ~read, ~local, ~(t => u => Step(~E, ~registry, ~change, ~Fine, t, u)), ~(+t => +u => s => step.named(~E, ~registry, ~change, ~Fine, ~names, t, u, s)), i, e, xs, registry(e1), registry(e), n, bs, eq),
        pins.named(~(t => u => Step(~E, ~registry, ~change, ~Fine, t, u)), ~(+t => +u => s => step.named(~E, ~registry, ~change, ~Fine, ~names, t, u, s)), i, pins, registry(e1), registry(e), n, p))

# the same with the names of the host before the launch
def given.named(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Fine: E -> Data, ~holds: F.Table.keeps(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~back: F.Table.back(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~private: F.Private.stays(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~names: F.Change.names(E, registry, change, Fine), +h: H.Host<E, X>, +k: Nat, +keep: List<&2, H.Range>, +i: H.Input, +e1: E, +w: Bool, +x: X, +bs: T.Bytes(), +pins: List<&2, H.Pin>, +fine: Fine(S.Host.env(E, X, h)), +g: Co.Given(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, k, keep, i, e1, w, x, bs, pins)) ->
  K.P2({F.Input.reads(~E, ~X, ~read, ~local, S.Host.env(E, X, h), S.Host.actors(E, X, h), registry(S.Host.env(E, X, h)), i) == Some{bs} : M.MB()}, F.Pins.are(pins, F.Input.binds(registry(S.Host.env(E, X, h)), i))):
  match h:
    case H.Host{+e, +ps, +xs}:
      (+kept, _) = g
      reads.named(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~holds, ~back, ~private, ~names, e, xs, i, e1, bs, pins, (e, (e1, (fine, ((H.Change{keep, Nil{}}, kept), ({==}, {==}))))), given.reads(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~holds, ~back, ~private, H.Host{e, ps, xs}, k, keep, i, e1, w, x, bs, pins, fine, g))

def Gets(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +h: H.Host<E, X>, +g: H.Host<E, X>, +k: Nat, +keep: List<&2, H.Range>, +i: H.Input) -> Data:
  S.Ex(E, e1 => S.Ex(Bool, w => S.Ex(X, x => S.Ex(T.Bytes(), bs => S.Ex(List<&2, H.Pin>, pins => K.P2(Co.Given(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, k, keep, i, e1, w, x, bs, pins), K.P2(
    K.P2({F.Input.reads(~E, ~X, ~read, ~local, S.Host.env(E, X, h), S.Host.actors(E, X, h), registry(S.Host.env(E, X, h)), i) == Some{bs} : M.MB()}, F.Pins.are(pins, F.Input.binds(registry(S.Host.env(E, X, h)), i))),
    S.Ex(H.Pulse<X>, p => K.P2({drive(e1)(k)(H.Live{k, registry(e1), S.Host.ports(E, X, h)})(w)(x)(bs) == Some{p} : Maybe<&2, H.Pulse<X>>}, Re.Waits(~X, E, g, k, x, p, pins))))))))))

def launched.gets(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Fine: E -> Data, ~holds: F.Table.keeps(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~back: F.Table.back(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~private: F.Private.stays(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~names: F.Change.names(E, registry, change, Fine), +h: H.Host<E, X>, +g: H.Host<E, X>, +k: Nat, +keep: List<&2, H.Range>, +i: H.Input, +fine: Fine(S.Host.env(E, X, h)), l: Co.Launched(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, g, k, keep, i)) -> Gets(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, g, k, keep, i):
  (+e1, (+w, (+x, (+bs, (+pins, (+gv, (+p, (ran, (_, wt))))))))) = l
  (e1, (w, (x, (bs, (pins, (gv, (given.named(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~holds, ~back, ~private, ~names, h, k, keep, i, e1, w, x, bs, pins, fine, gv), (p, (ran, wt)))))))))

# LEMMA 1c in a run: this holds for each launch whose answer is not wrong
def launch.gets(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Fine: E -> Data, ~holds: F.Table.keeps(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~back: F.Table.back(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~private: F.Private.stays(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~names: F.Change.names(E, registry, change, Fine), +e0: E, +fine: Fine(e0), +qs0: Co.RQ(), +k: Nat, +keep: List<&2, H.Range>, +drops: List<&2, H.Range>, +i: H.Input, ok: {S.Answer.is_wrong(S.Response.answer(H.Host<E, X>, H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), H.Request.step{k, H.Change{keep, drops}, i}))) == False{} : Bool}) ->
  Gets(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), Con{H.Request.step{k, H.Change{keep, drops}, i}, qs0}), k, keep, i):
  launched.gets(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~holds, ~back, ~private, ~names, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), Con{H.Request.step{k, H.Change{keep, drops}, i}, qs0}), k, keep, i,
    Fi.host.fine(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~holds, e0, qs0, fine), Co.step.launched(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), k, keep, drops, i, ok))


# 1a AND 1c TOGETHER
# ------------------

def reads.at(~E: Data, ~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, h: H.Host<E, X>, b: H.Backing) -> {F.Range.reads(~E, ~X, ~read, ~local, S.Host.env(E, X, h), S.Host.actors(E, X, h), Some{b}) == F.Host.at(~E, ~X, ~read, ~local, h, b) : M.MB()}:
  match h b:
    case H.Host{_, _, _} H.Backing{_, _, _, _}:
      {==}

# a name that finds b reads the bytes at b
def name.reads(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +h: H.Host<E, X>, +r: H.Range, +b: H.Backing, e: {H.Range.lookup(r, registry(S.Host.env(E, X, h))) == Some{b} : Maybe<&2, H.Backing>}) ->
  {F.Range.reads(~E, ~X, ~read, ~local, S.Host.env(E, X, h), S.Host.actors(E, X, h), H.Range.lookup(r, registry(S.Host.env(E, X, h)))) == F.Host.at(~E, ~X, ~read, ~local, h, b) : M.MB()}:
  %Equal.sym(Maybe<&2, H.Backing>, H.Range.lookup(r, registry(S.Host.env(E, X, h))), Some{b}, e) : {F.Range.reads(~E, ~X, ~read, ~local, S.Host.env(E, X, h), S.Host.actors(E, X, h), _) == F.Host.at(~E, ~X, ~read, ~local, h, b) : M.MB()}
  reads.at(~E, ~X, ~read, ~local, h, b)

def range.since(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Sized: X -> Data, ~Fine: E -> Data, ~from: F.Start.sized(E, X, start, Sized, Fine), ~grows: F.Drive.sized(E, X, drive, Sized), ~stays: F.Drive.keeps(E, X, read, drive, Sized), ~holds: F.Table.keeps(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~back: F.Table.back(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~private: F.Private.stays(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), +e0: E, clean: F.Table.clean(registry(e0)), +fine: Fine(e0), +qs0: Co.RQ(), +qs: Co.RQ(), +r: H.Range, k: F.Range.kept(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), qs, r)) ->
  {F.Range.reads(~E, ~X, ~read, ~local, S.Host.env(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), qs)), S.Host.actors(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), qs)), H.Range.lookup(r, registry(S.Host.env(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), qs)))))
    == F.Range.reads(~E, ~X, ~read, ~local, S.Host.env(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0)), S.Host.actors(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0)), H.Range.lookup(r, registry(S.Host.env(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0))))) : M.MB()}:
  (+b, (+bs, (+f, (+got, ns)))) = k
  Equal.trans(M.MB(), F.Range.reads(~E, ~X, ~read, ~local, S.Host.env(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), qs)), S.Host.actors(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), qs)), H.Range.lookup(r, registry(S.Host.env(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), qs))))), F.Host.at(~E, ~X, ~read, ~local, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), qs), b), F.Range.reads(~E, ~X, ~read, ~local, S.Host.env(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0)), S.Host.actors(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0)), H.Range.lookup(r, registry(S.Host.env(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0))))),
    name.reads(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), qs), r, b, V.finds.end(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), qs, r, b, f)),
    Equal.trans(M.MB(), F.Host.at(~E, ~X, ~read, ~local, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), qs), b), F.Host.at(~E, ~X, ~read, ~local, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), b), F.Range.reads(~E, ~X, ~read, ~local, S.Host.env(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0)), S.Host.actors(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0)), H.Range.lookup(r, registry(S.Host.env(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0))))),
      Equal.trans(M.MB(), F.Host.at(~E, ~X, ~read, ~local, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), qs), b), Some{bs}, F.Host.at(~E, ~X, ~read, ~local, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), b),
      V.region.keeps(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Sized, ~Fine, ~from, ~grows, ~stays, ~holds, ~back, ~private, e0, clean, fine, qs0, qs, r, b, bs, f, got, ns), Equal.sym(M.MB(), F.Host.at(~E, ~X, ~read, ~local, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), b), Some{bs}, got)),
      Equal.sym(M.MB(), F.Range.reads(~E, ~X, ~read, ~local, S.Host.env(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0)), S.Host.actors(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0)), H.Range.lookup(r, registry(S.Host.env(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0))))), F.Host.at(~E, ~X, ~read, ~local, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), b),
      name.reads(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), r, b, V.finds.start(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), qs, r, b, f)))))

# the bytes of an input in the host h, each range by its name there
def Host.input(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +h: H.Host<E, X>, i: H.Input) -> M.MB():
  F.Input.reads(~E, ~X, ~read, ~local, S.Host.env(E, X, h), S.Host.actors(E, X, h), registry(S.Host.env(E, X, h)), i)

# LEMMA 1a and 1c: an input has the bytes that it had at an earlier state, when each of its ranges stayed in the table since then and its owner was not stopped. By launch.gets a launch gets them
def input.since(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Sized: X -> Data, ~Fine: E -> Data, ~from: F.Start.sized(E, X, start, Sized, Fine), ~grows: F.Drive.sized(E, X, drive, Sized), ~stays: F.Drive.keeps(E, X, read, drive, Sized), ~holds: F.Table.keeps(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~back: F.Table.back(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~private: F.Private.stays(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), ~First: E -> Data, ~clean: F.First.clean(E, registry, First), +e0: E, +first: First(e0), +fine: Fine(e0), +qs0: Co.RQ(), +qs: Co.RQ(), i: H.Input, k: F.Input.kept(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), qs, i)) ->
  {Host.input(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), qs), i) == Host.input(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), i) : M.MB()}:
  match i:
    case H.Input.end{}:
      {==}
    case H.Input.byte{+b, +tail}:
      Equal.cong(M.MB(), M.MB(), z => F.Input.join(Some{[b]}, z), Host.input(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), qs), tail), Host.input(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), tail),
        input.since(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Sized, ~Fine, ~from, ~grows, ~stays, ~holds, ~back, ~private, ~First, ~clean, e0, first, fine, qs0, qs, tail, k))
    case H.Input.bind{+r, +tail}:
      (kr, kt) = k
      K.cong2(M.MB(), M.MB(), M.MB(), y => z => F.Input.join(y, z), F.Range.reads(~E, ~X, ~read, ~local, S.Host.env(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), qs)), S.Host.actors(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), qs)), H.Range.lookup(r, registry(S.Host.env(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), qs))))),
        F.Range.reads(~E, ~X, ~read, ~local, S.Host.env(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0)), S.Host.actors(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0)), H.Range.lookup(r, registry(S.Host.env(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0))))),
        Host.input(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), qs), tail), Host.input(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), tail),
        range.since(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Sized, ~Fine, ~from, ~grows, ~stays, ~holds, ~back, ~private, e0, clean(e0)(first), fine, qs0, qs, r, kr), input.since(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Sized, ~Fine, ~from, ~grows, ~stays, ~holds, ~back, ~private, ~First, ~clean, e0, first, fine, qs0, qs, tail, kt))
    case H.Input.copy{+r, +tail}:
      (kr, kt) = k
      K.cong2(M.MB(), M.MB(), M.MB(), y => z => F.Input.join(y, z), F.Range.reads(~E, ~X, ~read, ~local, S.Host.env(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), qs)), S.Host.actors(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), qs)), H.Range.lookup(r, registry(S.Host.env(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), qs))))),
        F.Range.reads(~E, ~X, ~read, ~local, S.Host.env(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0)), S.Host.actors(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0)), H.Range.lookup(r, registry(S.Host.env(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0))))),
        Host.input(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), qs), tail), Host.input(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs0), tail),
        range.since(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Sized, ~Fine, ~from, ~grows, ~stays, ~holds, ~back, ~private, e0, clean(e0)(first), fine, qs0, qs, r, kr), input.since(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Sized, ~Fine, ~from, ~grows, ~stays, ~holds, ~back, ~private, ~First, ~clean, e0, first, fine, qs0, qs, tail, kt))
