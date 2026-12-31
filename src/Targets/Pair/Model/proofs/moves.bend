# Each request is one move of the host
# ====================================

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/tree_nat.bend as Tn
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/target.bend as T
import ../../../shared/reach.bend as R
import ../../../shared/outcome.bend as Oc
import ../host.bend as H
import ./host.bend as S

def MB() -> Data:
  Maybe<&2, T.Bytes()>

def MI() -> Data:
  Maybe<&2, H.InputImage>

# The input of a launch
# ---------------------

def Taken(+t: H.Regions(), +k: Nat, +ps: H.Ports(), m: MI()) -> Data:
  match m:
    case Some{H.InputImage{_, _, +qs, +pins}}:
      S.Bound(t, k, ps, pins, qs)
    case None{}:
      Unit

def add.image(+t: H.Regions(), +k: Nat, +ps: H.Ports(), -bs: T.Bytes(), m: MI(), h: Taken(t, k, ps, m)) -> Taken(t, k, ps, H.InputImage.add(bs, m)):
  match m:
    case Some{H.InputImage{_, _, _, _}}:
      h
    case None{}:
      h

def bind.image(+t: H.Regions(), +k: Nat, +ps: H.Ports(), r: MB(), +m: MI(), h: Taken(t, k, ps, m)) ->
  Taken(t, k, ps, Maybe.bind(&2, T.Bytes(), H.InputImage, r, bs => H.InputImage.add(bs, m))):
  match r:
    case Some{+bs}:
      add.image(t, k, ps, bs, m, h)
    case None{}:
      Unit{}

def between.image(+t: H.Regions(), +k: Nat, +ps: H.Ports(), +o: Nat, +a: Nat, +n: Nat, +ms: H.Ports(), +pins: List<&2, H.Pin>, +c: Nat, -rest: T.Bytes(), r: MB(),
  h: S.Bound(t, k, ps, pins, ms), nm: S.Named(t, Some{o}, a, n), ne: {Nat.is_eq(k, o) == False{} : Bool}, e: {S.port(ms, o) == Some{H.Port.idle{c}} : S.MP()}) ->
  Taken(t, k, ps, Maybe.map(&2, T.Bytes(), H.InputImage, bs => H.InputImage{True{}, List.append(&2, Word(8n), bs, rest),
    Tn.Tree.nat.add(~H.Port, ms, o, H.Port.idle{1n+c}), Con{H.Pin{o, a, n, True{}}, pins}}, r)):
  match r:
    case Some{_}:
      (ms, (c, (h, (nm, (ne, (e, {==}))))))
    case None{}:
      Unit{}

def always.image(+t: H.Regions(), +k: Nat, +ps: H.Ports(), +o: Nat, +a: Nat, +n: Nat, +ms: H.Ports(), +pins: List<&2, H.Pin>, -rest: T.Bytes(), r: MB(),
  h: S.Bound(t, k, ps, pins, ms), nm: S.Named(t, Some{o}, a, n), ne: {Nat.is_eq(k, o) == False{} : Bool}) ->
  Taken(t, k, ps, Maybe.map(&2, T.Bytes(), H.InputImage, bs => H.InputImage{True{}, List.append(&2, Word(8n), bs, rest), ms, Con{H.Pin{o, a, n, False{}}, pins}}, r)):
  match r:
    case Some{_}:
      (h, (nm, ne))
    case None{}:
      Unit{}

def never.image(+t: H.Regions(), +k: Nat, +ps: H.Ports(), +ms: H.Ports(), +pins: List<&2, H.Pin>, -mapped: Bool, -rest: T.Bytes(), r: MB(), h: S.Bound(t, k, ps, pins, ms)) ->
  Taken(t, k, ps, Maybe.map(&2, T.Bytes(), H.InputImage, bs => H.InputImage{mapped, List.append(&2, Word(8n), bs, rest), ms, pins}, r)):
  match r:
    case Some{_}:
      h
    case None{}:
      Unit{}

def use.image(m: Maybe<&2, R.Reach>, mode: Bool, p: S.MP(), +t: H.Regions(), +k: Nat, +ps: H.Ports(), +o: Nat, +a: Nat, +n: Nat, +ms: H.Ports(), +pins: List<&2, H.Pin>, -mapped: Bool, -rest: T.Bytes(),
  read: Maybe<&2, Nat> -> Nat -> Nat -> MB(), h: S.Bound(t, k, ps, pins, ms), nm: S.Named(t, Some{o}, a, n), ne: {Nat.is_eq(k, o) == False{} : Bool}, e: {S.port(ms, o) == p : S.MP()}) ->
  Taken(t, k, ps, H.InputImage.use(a, n, o, m, mode, ms, pins, mapped, rest, p, read)):
  match m mode p:
    case None{} _ _:
      Unit{}
    case Some{R.Reach.between{}} True{} Some{H.Port.idle{+c}}:
      between.image(t, k, ps, o, a, n, ms, pins, c, rest, read(Some{o})(a)(n), h, nm, ne, e)
    case Some{R.Reach.between{}} True{} Some{H.Port.running{_}}:
      Unit{}
    case Some{R.Reach.between{}} True{} None{}:
      Unit{}
    case Some{R.Reach.between{}} False{} _:
      Unit{}
    case Some{R.Reach.always{}} True{} Some{_}:
      always.image(t, k, ps, o, a, n, ms, pins, rest, read(Some{o})(a)(n), h, nm, ne)
    case Some{R.Reach.always{}} True{} None{}:
      Unit{}
    case Some{R.Reach.always{}} False{} _:
      Unit{}
    case Some{R.Reach.never{}} False{} Some{H.Port.idle{_}}:
      never.image(t, k, ps, ms, pins, mapped, rest, read(Some{o})(a)(n), h)
    case Some{R.Reach.never{}} False{} Some{H.Port.running{_}}:
      Unit{}
    case Some{R.Reach.never{}} False{} None{}:
      Unit{}
    case Some{R.Reach.never{}} True{} _:
      Unit{}

def own.image(b: Bool, m: Maybe<&2, R.Reach>, +mode: Bool, +t: H.Regions(), +k: Nat, +ps: H.Ports(), +o: Nat, +a: Nat, +n: Nat, +ms: H.Ports(), +pins: List<&2, H.Pin>, -mapped: Bool, -rest: T.Bytes(),
  read: Maybe<&2, Nat> -> Nat -> Nat -> MB(), h: S.Bound(t, k, ps, pins, ms), nm: S.Named(t, Some{o}, a, n), ne: {Nat.is_eq(k, o) == b : Bool}) ->
  Taken(t, k, ps, H.InputImage.use(a, n, o, Bool.pick(Maybe<&2, R.Reach>, b, None{}, m), mode, ms, pins, mapped, rest, S.port(ms, o), read)):
  match b:
    case True{}:
      Unit{}
    case False{}:
      use.image(m, mode, S.port(ms, o), t, k, ps, o, a, n, ms, pins, mapped, rest, read, h, nm, ne, {==})

def part.image(+r: H.Range, s: Maybe<&2, H.Backing>, mode: Bool, m: MI(), +t: H.Regions(), +k: Nat, +ps: H.Ports(),
  read: Maybe<&2, Nat> -> Nat -> Nat -> MB(), route: Nat -> Nat -> Maybe<&2, R.Reach>, h: Taken(t, k, ps, m), e: {H.Range.lookup(r, t) == s : Maybe<&2, H.Backing>}) ->
  Taken(t, k, ps, H.InputImage.part(k, s, mode, m, read, route)):
  match s mode m:
    case None{} _ _:
      Unit{}
    case Some{H.Backing{None{}, _, +a, +n}} True{} _:
      Unit{}
    case Some{H.Backing{None{}, _, +a, +n}} False{} +m0:
      bind.image(t, k, ps, read(None{})(a)(n), m0, h)
    case Some{H.Backing{Some{+o}, +v, +a, +n}} _ None{}:
      Unit{}
    case Some{H.Backing{Some{+o}, +v, +a, +n}} +w Some{H.InputImage{+mapped, +rest, +ms, +pins}}:
      own.image(Nat.is_eq(k, o), route(o)(k), w, t, k, ps, o, a, n, ms, pins, mapped, rest, read, h, (r, (v, e)), {==})

def input.image(~E: Data, ~X: Data, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> MB(), ~local: E -> Nat -> Nat -> MB(),
  +e: E, +xs: S.Actors(X), i: H.Input, +k: Nat, +ps: H.Ports(), +t: H.Regions()) -> Taken(t, k, ps, H.InputImage.of(~E, ~X, ~route, ~read, ~local, e, xs, i, k, ps, t)):
  match i:
    case H.Input.end{}:
      {==}
    case H.Input.byte{+b, +tail}:
      add.image(t, k, ps, [b], H.InputImage.of(~E, ~X, ~route, ~read, ~local, e, xs, tail, k, ps, t), input.image(~E, ~X, ~route, ~read, ~local, e, xs, tail, k, ps, t))
    case H.Input.bind{+r, +tail}:
      part.image(r, H.Range.lookup(r, t), True{}, H.InputImage.of(~E, ~X, ~route, ~read, ~local, e, xs, tail, k, ps, t), t, k, ps,
        owner => a => n => H.Host.read(~X, xs, read, local(e), owner, a, n), route(e), input.image(~E, ~X, ~route, ~read, ~local, e, xs, tail, k, ps, t), {==})
    case H.Input.copy{+r, +tail}:
      part.image(r, H.Range.lookup(r, t), False{}, H.InputImage.of(~E, ~X, ~route, ~read, ~local, e, xs, tail, k, ps, t), t, k, ps,
        owner => a => n => H.Host.read(~X, xs, read, local(e), owner, a, n), route(e), input.image(~E, ~X, ~route, ~read, ~local, e, xs, tail, k, ps, t), {==})

# Each view of the input was read, so its owner has a machine
# ----------------------------------------------------------

def Shown(~X: Data, +xs: S.Actors(X), m: MI()) -> Data:
  match m:
    case Some{H.InputImage{_, _, _, +pins}}:
      S.Viewed(~X, xs, pins)
    case None{}:
      Unit

def Got(~X: Data, +xs: S.Actors(X), +o: Nat, r: MB()) -> Data:
  match r:
    case Some{_}:
      S.Ex(H.Actor<X>, y => {S.actor(~X, xs, o) == Some{y} : Maybe<&2, H.Actor<X>>})
    case None{}:
      Unit

def got.some(~X: Data, +xs: S.Actors(X), +o: Nat, r: MB(), +y: H.Actor<X>, e: {S.actor(~X, xs, o) == Some{y} : Maybe<&2, H.Actor<X>>}) -> Got(~X, xs, o, r):
  match r:
    case Some{_}:
      (y, e)
    case None{}:
      Unit{}

def got.read(~X: Data, ~read: X -> Nat -> Nat -> MB(), m: Maybe<&2, H.Actor<X>>, +xs: S.Actors(X), +o: Nat, +a: Nat, +n: Nat, e: {S.actor(~X, xs, o) == m : Maybe<&2, H.Actor<X>>}) ->
  Got(~X, xs, o, Maybe.bind(&2, H.Actor<X>, T.Bytes(), m, y => H.Actor.read(~X, y, read, a, n))):
  match m:
    case Some{+y}:
      got.some(~X, xs, o, H.Actor.read(~X, y, read, a, n), y, e)
    case None{}:
      Unit{}

def add.shown(~X: Data, +xs: S.Actors(X), -bs: T.Bytes(), m: MI(), h: Shown(~X, xs, m)) -> Shown(~X, xs, H.InputImage.add(bs, m)):
  match m:
    case Some{H.InputImage{_, _, _, _}}:
      h
    case None{}:
      h

def bind.shown(~X: Data, +xs: S.Actors(X), r: MB(), +m: MI(), h: Shown(~X, xs, m)) -> Shown(~X, xs, Maybe.bind(&2, T.Bytes(), H.InputImage, r, bs => H.InputImage.add(bs, m))):
  match r:
    case Some{+bs}:
      add.shown(~X, xs, bs, m, h)
    case None{}:
      Unit{}

def view.shown(~X: Data, +xs: S.Actors(X), +o: Nat, -a: Nat, -n: Nat, -w: Bool, -ms: H.Ports(), +pins: List<&2, H.Pin>, -rest: T.Bytes(), r: MB(), g: Got(~X, xs, o, r), h: S.Viewed(~X, xs, pins)) ->
  Shown(~X, xs, Maybe.map(&2, T.Bytes(), H.InputImage, bs => H.InputImage{True{}, List.append(&2, Word(8n), bs, rest), ms, Con{H.Pin{o, a, n, w}, pins}}, r)):
  match r:
    case Some{_}:
      (g, h)
    case None{}:
      Unit{}

def never.shown(~X: Data, +xs: S.Actors(X), -ms: H.Ports(), +pins: List<&2, H.Pin>, -mapped: Bool, -rest: T.Bytes(), r: MB(), h: S.Viewed(~X, xs, pins)) ->
  Shown(~X, xs, Maybe.map(&2, T.Bytes(), H.InputImage, bs => H.InputImage{mapped, List.append(&2, Word(8n), bs, rest), ms, pins}, r)):
  match r:
    case Some{_}:
      h
    case None{}:
      Unit{}

def use.shown(~X: Data, m: Maybe<&2, R.Reach>, mode: Bool, p: S.MP(), +xs: S.Actors(X), +o: Nat, +a: Nat, +n: Nat, -ms: H.Ports(), +pins: List<&2, H.Pin>, -mapped: Bool, -rest: T.Bytes(),
  +look: MB(), -read: Maybe<&2, Nat> -> Nat -> Nat -> MB(), e: {look == read(Some{o})(a)(n) : MB()}, g: Got(~X, xs, o, look), h: S.Viewed(~X, xs, pins)) -> Shown(~X, xs, H.InputImage.use(a, n, o, m, mode, ms, pins, mapped, rest, p, read)):
  match m mode p:
    case None{} _ _:
      Unit{}
    case Some{R.Reach.between{}} True{} Some{H.Port.idle{+c}}:
      %e : Shown(~X, xs, Maybe.map(&2, T.Bytes(), H.InputImage, bs => H.InputImage{True{}, List.append(&2, Word(8n), bs, rest), Tn.Tree.nat.add(~H.Port, ms, o, H.Port.idle{1n+c}), Con{H.Pin{o, a, n, True{}}, pins}}, _))
      view.shown(~X, xs, o, a, n, True{}, Tn.Tree.nat.add(~H.Port, ms, o, H.Port.idle{1n+c}), pins, rest, look, g, h)
    case Some{R.Reach.between{}} True{} Some{H.Port.running{_}}:
      Unit{}
    case Some{R.Reach.between{}} True{} None{}:
      Unit{}
    case Some{R.Reach.between{}} False{} _:
      Unit{}
    case Some{R.Reach.always{}} True{} Some{_}:
      %e : Shown(~X, xs, Maybe.map(&2, T.Bytes(), H.InputImage, bs => H.InputImage{True{}, List.append(&2, Word(8n), bs, rest), ms, Con{H.Pin{o, a, n, False{}}, pins}}, _))
      view.shown(~X, xs, o, a, n, False{}, ms, pins, rest, look, g, h)
    case Some{R.Reach.always{}} True{} None{}:
      Unit{}
    case Some{R.Reach.always{}} False{} _:
      Unit{}
    case Some{R.Reach.never{}} False{} Some{H.Port.idle{_}}:
      %e : Shown(~X, xs, Maybe.map(&2, T.Bytes(), H.InputImage, bs => H.InputImage{mapped, List.append(&2, Word(8n), bs, rest), ms, pins}, _))
      never.shown(~X, xs, ms, pins, mapped, rest, look, h)
    case Some{R.Reach.never{}} False{} Some{H.Port.running{_}}:
      Unit{}
    case Some{R.Reach.never{}} False{} None{}:
      Unit{}
    case Some{R.Reach.never{}} True{} _:
      Unit{}

def part.shown(~E: Data, ~X: Data, ~read: X -> Nat -> Nat -> MB(), ~local: E -> Nat -> Nat -> MB(), s: Maybe<&2, H.Backing>, mode: Bool, m: MI(), +e: E, +xs: S.Actors(X), +k: Nat, route: Nat -> Nat -> Maybe<&2, R.Reach>, h: Shown(~X, xs, m)) ->
  Shown(~X, xs, H.InputImage.part(k, s, mode, m, owner => a => n => H.Host.read(~X, xs, read, local(e), owner, a, n), route)):
  match s mode m:
    case None{} _ _:
      Unit{}
    case Some{H.Backing{None{}, _, _, _}} True{} _:
      Unit{}
    case Some{H.Backing{None{}, _, +a, +n}} False{} +m0:
      bind.shown(~X, xs, local(e)(a)(n), m0, h)
    case Some{H.Backing{Some{_}, _, _, _}} _ None{}:
      Unit{}
    case Some{H.Backing{Some{+o}, _, +a, +n}} +w Some{H.InputImage{+mapped, +rest, +ms, +pins}}:
      use.shown(~X, Bool.pick(Maybe<&2, R.Reach>, Nat.is_eq(k, o), None{}, route(o)(k)), w, S.port(ms, o), xs, o, a, n, ms, pins, mapped, rest, H.Host.read(~X, xs, read, local(e), Some{o}, a, n), owner => a => n => H.Host.read(~X, xs, read, local(e), owner, a, n), {==},
        got.read(~X, ~read, S.actor(~X, xs, o), xs, o, a, n, {==}), h)

def input.shown(~E: Data, ~X: Data, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> MB(), ~local: E -> Nat -> Nat -> MB(),
  +e: E, +xs: S.Actors(X), i: H.Input, +k: Nat, +ps: H.Ports(), +t: H.Regions()) -> Shown(~X, xs, H.InputImage.of(~E, ~X, ~route, ~read, ~local, e, xs, i, k, ps, t)):
  match i:
    case H.Input.end{}:
      Unit{}
    case H.Input.byte{+b, +tail}:
      add.shown(~X, xs, [b], H.InputImage.of(~E, ~X, ~route, ~read, ~local, e, xs, tail, k, ps, t), input.shown(~E, ~X, ~route, ~read, ~local, e, xs, tail, k, ps, t))
    case H.Input.bind{+r, +tail}:
      part.shown(~E, ~X, ~read, ~local, H.Range.lookup(r, t), True{}, H.InputImage.of(~E, ~X, ~route, ~read, ~local, e, xs, tail, k, ps, t), e, xs, k, route(e), input.shown(~E, ~X, ~route, ~read, ~local, e, xs, tail, k, ps, t))
    case H.Input.copy{+r, +tail}:
      part.shown(~E, ~X, ~read, ~local, H.Range.lookup(r, t), False{}, H.InputImage.of(~E, ~X, ~route, ~read, ~local, e, xs, tail, k, ps, t), e, xs, k, route(e), input.shown(~E, ~X, ~route, ~read, ~local, e, xs, tail, k, ps, t))

# The end of the views of a slice
# -------------------------------

def Freeing(pins: List<&2, H.Pin>, +ps: H.Ports(), m: Maybe<&2, H.Ports()>) -> Data:
  match m:
    case Some{+qs}:
      S.Freed(pins, ps, qs)
    case None{}:
      Unit

def freeing.more(m: Maybe<&2, H.Ports()>, -rest: List<&2, H.Pin>, +ps: H.Ports(), +o: Nat, -a: Nat, -n: Nat, +c: Nat, e: {S.port(ps, o) == Some{H.Port.idle{1n+c}} : S.MP()},
  h: Freeing(rest, Tn.Tree.nat.add(~H.Port, ps, o, H.Port.idle{c}), m)) -> Freeing(Con{H.Pin{o, a, n, True{}}, rest}, ps, m):
  match m:
    case Some{_}:
      (c, (e, h))
    case None{}:
      Unit{}

def freeing.at(p: S.MP(), +rest: List<&2, H.Pin>, +ps: H.Ports(), +o: Nat, -a: Nat, -n: Nat, e: {S.port(ps, o) == p : S.MP()},
  go: @+c: Nat -> Freeing(rest, Tn.Tree.nat.add(~H.Port, ps, o, H.Port.idle{c}), H.Ports.release(rest, Tn.Tree.nat.add(~H.Port, ps, o, H.Port.idle{c})))) ->
  Freeing(Con{H.Pin{o, a, n, True{}}, rest}, ps, Maybe.bind(&2, H.Port, H.Ports(), p, x => Maybe.bind(&2, H.Port, H.Ports(), H.Port.release(x), idle => H.Ports.release(rest, Tn.Tree.nat.add(~H.Port, ps, o, idle))))):
  match p:
    case None{}:
      Unit{}
    case Some{H.Port.running{_}}:
      Unit{}
    case Some{H.Port.idle{0n}}:
      Unit{}
    case Some{H.Port.idle{1n+(+c)}}:
      freeing.more(H.Ports.release(rest, Tn.Tree.nat.add(~H.Port, ps, o, H.Port.idle{c})), rest, ps, o, a, n, c, e, go(c))

def freeing.skip(m: Maybe<&2, H.Ports()>, -rest: List<&2, H.Pin>, +ps: H.Ports(), -o: Nat, -a: Nat, -n: Nat, h: Freeing(rest, ps, m)) -> Freeing(Con{H.Pin{o, a, n, False{}}, rest}, ps, m):
  match m:
    case Some{_}:
      h
    case None{}:
      Unit{}

def freeing(pins: List<&2, H.Pin>, +ps: H.Ports()) -> Freeing(pins, ps, H.Ports.release(pins, ps)):
  match pins:
    case Nil{}:
      {==}
    case Con{H.Pin{+o, +a, +n, False{}}, +rest}:
      freeing.skip(H.Ports.release(rest, ps), rest, ps, o, a, n, freeing(rest, ps))
    case Con{H.Pin{+o, +a, +n, True{}}, +rest}:
      freeing.at(S.port(ps, o), rest, ps, o, a, n, {==}, +c => freeing(rest, Tn.Tree.nat.add(~H.Port, ps, o, H.Port.idle{c})))

# The moves
# ---------

def reply.other(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, r: H.Response<E>, +e: E, +ps: H.Ports(), +xs: S.Actors(X), +q: H.Request, by: {external(e)(q) == r : H.Response<E>}, nl: {S.Request.is_step(q) == False{} : Bool}) ->
  S.Move<E, X, registry, change, route, read, local, start, drive, publish, ask, external, as => i => S.actor(~X, as, i), as => i => b => Tn.Tree.nat.add(~H.Actor<X>, as, i, b), as => ps => S.Viewed(~X, as, ps), as => i => b => p => l => S.Actors.settle(~X, as, i, b, p, l), as => i => S.Actors.end(~X, as, i), e, ps, xs, q, H.Host.reply(~E, ~X, ps, xs, r)>:
  match r:
    case H.Response{+g, +a}:
      S.Move.env{nl, g, a, (S.Moved.other{q, a, by}, {==}), {==}}

def reply.ask(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, r: H.Response<E>, +e: E, +ps: H.Ports(), +xs: S.Actors(X), -q: H.Request, +bs: T.Bytes(), by: {ask(e)(bs) == r : H.Response<E>}, nl: {S.Request.is_step(q) == False{} : Bool}) ->
  S.Move<E, X, registry, change, route, read, local, start, drive, publish, ask, external, as => i => S.actor(~X, as, i), as => i => b => Tn.Tree.nat.add(~H.Actor<X>, as, i, b), as => ps => S.Viewed(~X, as, ps), as => i => b => p => l => S.Actors.settle(~X, as, i, b, p, l), as => i => S.Actors.end(~X, as, i), e, ps, xs, q, H.Host.reply(~E, ~X, ps, xs, r)>:
  match r:
    case H.Response{+g, +a}:
      S.Move.env{nl, g, a, (S.Moved.ask{bs, a, by}, {==}), {==}}

def asked(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, m: MB(), +e: E, +ps: H.Ports(), +xs: S.Actors(X), -q: H.Request, nl: {S.Request.is_step(q) == False{} : Bool}) ->
  S.Move<E, X, registry, change, route, read, local, start, drive, publish, ask, external, as => i => S.actor(~X, as, i), as => i => b => Tn.Tree.nat.add(~H.Actor<X>, as, i, b), as => ps => S.Viewed(~X, as, ps), as => i => b => p => l => S.Actors.settle(~X, as, i, b, p, l), as => i => S.Actors.end(~X, as, i), e, ps, xs, q, Maybe.default(&2, H.Response<H.Host<E, X>>, Maybe.map(&2, T.Bytes(), H.Response<H.Host<E, X>>,
    bs => H.Host.reply(~E, ~X, ps, xs, ask(e)(bs)), m), H.Host.bad(~E, ~X, H.Host{e, ps, xs}))>:
  match m:
    case Some{+bs}:
      reply.ask(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ask(e)(bs), e, ps, xs, q, bs, {==}, nl)
    case None{}:
      S.Move.none{H.Answer.unsupported{}, {==}, {==}}

def expose(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, s: Maybe<&2, H.Backing>, +e: E, +ps: H.Ports(), +xs: S.Actors(X), -q: H.Request, look: Maybe<&2, Nat> -> Nat -> Nat -> MB(), nl: {S.Request.is_step(q) == False{} : Bool}) ->
  S.Move<E, X, registry, change, route, read, local, start, drive, publish, ask, external, as => i => S.actor(~X, as, i), as => i => b => Tn.Tree.nat.add(~H.Actor<X>, as, i, b), as => ps => S.Viewed(~X, as, ps), as => i => b => p => l => S.Actors.settle(~X, as, i, b, p, l), as => i => S.Actors.end(~X, as, i), e, ps, xs, q, H.Host.expose(~E, ~X, H.Host{e, ps, xs}, ps, xs, s, look, ask(e))>:
  match s:
    case None{}:
      S.Move.none{H.Answer.unsupported{}, {==}, {==}}
    case Some{H.Backing{+o, _, +a, +n}}:
      asked(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, H.Host.public(o, ps, look, a, n), e, ps, xs, q, nl)

def changed(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, m: Maybe<&2, E>, +e: E, +ps: H.Ports(), +xs: S.Actors(X), -q: H.Request, +c: H.Change, by: {change(e)(c) == m : Maybe<&2, E>}, nl: {S.Request.is_step(q) == False{} : Bool}) ->
  S.Move<E, X, registry, change, route, read, local, start, drive, publish, ask, external, as => i => S.actor(~X, as, i), as => i => b => Tn.Tree.nat.add(~H.Actor<X>, as, i, b), as => ps => S.Viewed(~X, as, ps), as => i => b => p => l => S.Actors.settle(~X, as, i, b, p, l), as => i => S.Actors.end(~X, as, i), e, ps, xs, q, Maybe.default(&2, H.Response<H.Host<E, X>>, Maybe.map(&2, E, H.Response<H.Host<E, X>>,
    env => H.Response{H.Host{env, ps, xs}, H.Answer.ok{}}, m), H.Host.bad(~E, ~X, H.Host{e, ps, xs}))>:
  match m:
    case Some{+g}:
      S.Move.env{nl, g, H.Answer.ok{}, (S.Moved.change{c, by}, {==}), {==}}
    case None{}:
      S.Move.none{H.Answer.unsupported{}, {==}, {==}}

def started(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, p: S.MP(), m: Maybe<&2, X>, +e: E, +ps: H.Ports(), +xs: S.Actors(X), -q: H.Request, +k: Nat, got: {start(e)(k) == m : Maybe<&2, X>}, no: {S.port(ps, k) == p : S.MP()}, nl: {S.Request.is_step(q) == False{} : Bool}) ->
  S.Move<E, X, registry, change, route, read, local, start, drive, publish, ask, external, as => i => S.actor(~X, as, i), as => i => b => Tn.Tree.nat.add(~H.Actor<X>, as, i, b), as => ps => S.Viewed(~X, as, ps), as => i => b => p => l => S.Actors.settle(~X, as, i, b, p, l), as => i => S.Actors.end(~X, as, i), e, ps, xs, q, H.Host.start(~E, ~X, H.Host{e, ps, xs}, e, xs, k,
    Bool.pick(Maybe<&2, H.Ports()>, Maybe.is_some(&2, H.Port, p), None{}, Some{Tn.Tree.nat.add(~H.Port, ps, k, H.Port.idle{0n})}), m)>:
  match p m:
    case Some{_} Some{_}:
      S.Move.none{H.Answer.unsupported{}, {==}, {==}}
    case Some{_} None{}:
      S.Move.none{H.Answer.unsupported{}, {==}, {==}}
    case None{} Some{+x}:
      S.Move.open{nl, k, x, got, no, {==}}
    case None{} None{}:
      S.Move.lost{nl, k, no, {==}}

def stopped.if(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, b: Bool, +e: E, +ps: H.Ports(), +xs: S.Actors(X), -q: H.Request, +k: Nat, at: {S.port(ps, k) == Some{H.Port.idle{0n}} : S.MP()}, free: {H.Ports.has(ps, k) == b : Bool}, qe: {q == H.Request.stop{k} : H.Request}, nl: {S.Request.is_step(q) == False{} : Bool}) ->
  S.Move<E, X, registry, change, route, read, local, start, drive, publish, ask, external, as => i => S.actor(~X, as, i), as => i => b => Tn.Tree.nat.add(~H.Actor<X>, as, i, b), as => ps => S.Viewed(~X, as, ps), as => i => b => p => l => S.Actors.settle(~X, as, i, b, p, l), as => i => S.Actors.end(~X, as, i), e, ps, xs, q, Bool.pick(H.Response<H.Host<E, X>>, b, H.Host.bad(~E, ~X, H.Host{e, ps, xs}), H.Response{H.Host{e, ps, S.Actors.end(~X, xs, k)}, H.Answer.ok{}})>:
  match b:
    case True{}:
      S.Move.none{H.Answer.unsupported{}, {==}, {==}}
    case False{}:
      S.Move.stop{nl, k, qe, at, free, {==}}

def stopped(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, p: S.MP(), +e: E, +ps: H.Ports(), +xs: S.Actors(X), -q: H.Request, +k: Nat, at: {S.port(ps, k) == p : S.MP()}, qe: {q == H.Request.stop{k} : H.Request}, nl: {S.Request.is_step(q) == False{} : Bool}) ->
  S.Move<E, X, registry, change, route, read, local, start, drive, publish, ask, external, as => i => S.actor(~X, as, i), as => i => b => Tn.Tree.nat.add(~H.Actor<X>, as, i, b), as => ps => S.Viewed(~X, as, ps), as => i => b => p => l => S.Actors.settle(~X, as, i, b, p, l), as => i => S.Actors.end(~X, as, i), e, ps, xs, q, H.Host.stop(~E, ~X, H.Host{e, ps, xs}, ps, xs, k, p, e)>:
  match p:
    case Some{H.Port.idle{0n}}:
      stopped.if(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, H.Ports.has(ps, k), e, ps, xs, q, k, at, {==}, qe, nl)
    case Some{H.Port.idle{1n+_}}:
      S.Move.none{H.Answer.unsupported{}, {==}, {==}}
    case Some{H.Port.running{_}}:
      S.Move.none{H.Answer.unsupported{}, {==}, {==}}
    case None{}:
      S.Move.none{H.Answer.unsupported{}, {==}, {==}}

def landed(~E: Data, ~X: Data, r: H.Response<E>, -qs: H.Ports(), -xs: S.Actors(X), -k: Nat, -x: X, -y: X, -b: T.Bytes()) ->
  {H.Host.landed(~E, ~X, qs, xs, k, x, y, r) == S.Host.settled(~E, ~X, qs, xs, k, x, H.Pulse.reply{y, b}, r) : H.Response<H.Host<E, X>>}:
  match r:
    case H.Response{_, H.Answer.ok{}}:
      {==}
    case H.Response{_, H.Answer.links{_}}:
      {==}
    case H.Response{_, H.Answer.bit{_}}:
      {==}
    case H.Response{_, H.Answer.output{_, _}}:
      {==}
    case H.Response{_, H.Answer.region{_}}:
      {==}
    case H.Response{_, H.Answer.halt{_}}:
      {==}
    case H.Response{_, H.Answer.yield{}}:
      {==}
    case H.Response{_, H.Answer.out_of_memory{}}:
      {==}
    case H.Response{_, H.Answer.out_of_stack{}}:
      {==}
    case H.Response{_, H.Answer.refused{}}:
      {==}
    case H.Response{_, H.Answer.no_result{}}:
      {==}
    case H.Response{_, H.Answer.unsupported{}}:
      {==}
    case H.Response{_, H.Answer.trap{}}:
      {==}
    case H.Response{_, H.Answer.not_done{}}:
      {==}
    case H.Response{_, H.Answer.lost{}}:
      {==}

def replied(~E: Data, ~X: Data, r: H.Response<E>, -qs: H.Ports(), -xs: S.Actors(X), -k: Nat, -x: X, -y: X, -o: Oc.Outcome) ->
  {H.Host.reply(~E, ~X, qs, Tn.Tree.nat.add(~H.Actor<X>, xs, k, H.Actor.ended{x}), r) == S.Host.settled(~E, ~X, qs, xs, k, x, H.Pulse.end{y, o}, r) : H.Response<H.Host<E, X>>}:
  match r:
    case H.Response{_, _}:
      {==}

def published(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, r: H.Response<E>, +e: E, +ps: H.Ports(), +xs: S.Actors(X), +k: Nat, +x: X, +p: H.Pulse<X>, +pins: List<&2, H.Pin>, +qs: H.Ports(),
  cur: {S.actor(~X, xs, k) == Some{H.Actor{x, Some{p}}} : Maybe<&2, H.Actor<X>>}, runs: {S.port(ps, k) == Some{H.Port.running{pins}} : S.MP()},
  freed: S.Freed(pins, Tn.Tree.nat.add(~H.Port, ps, k, H.Port.idle{0n}), qs), by: {publish(e)(k)(qs)(p) == r : H.Response<E>}) ->
  S.Move<E, X, registry, change, route, read, local, start, drive, publish, ask, external, as => i => S.actor(~X, as, i), as => i => b => Tn.Tree.nat.add(~H.Actor<X>, as, i, b), as => ps => S.Viewed(~X, as, ps), as => i => b => p => l => S.Actors.settle(~X, as, i, b, p, l), as => i => S.Actors.end(~X, as, i), e, ps, xs, H.Request.collect{k}, S.Host.settled(~E, ~X, qs, xs, k, x, p, r)>:
  match r:
    case H.Response{+g, +a}:
      S.Move.collect{{==}, k, {==}, x, p, pins, qs, g, a, cur, runs, freed, by, {==}}

def collected.none(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, c: Maybe<&2, H.Actor<X>>, +e: E, +ps: H.Ports(), +xs: S.Actors(X), -q: H.Request, +k: Nat) ->
  S.Move<E, X, registry, change, route, read, local, start, drive, publish, ask, external, as => i => S.actor(~X, as, i), as => i => b => Tn.Tree.nat.add(~H.Actor<X>, as, i, b), as => ps => S.Viewed(~X, as, ps), as => i => b => p => l => S.Actors.settle(~X, as, i, b, p, l), as => i => S.Actors.end(~X, as, i), e, ps, xs, q, H.Host.collect(~E, ~X, H.Host{e, ps, xs}, xs, k, c, None{}, publish(e)(k))>:
  match c:
    case None{}:
      S.Move.none{H.Answer.unsupported{}, {==}, {==}}
    case Some{H.Actor.ended{_}}:
      S.Move.none{H.Answer.unsupported{}, {==}, {==}}
    case Some{H.Actor{_, None{}}}:
      S.Move.none{H.Answer.unsupported{}, {==}, {==}}
    case Some{H.Actor{_, Some{H.Pulse.reply{_, _}}}}:
      S.Move.none{H.Answer.unsupported{}, {==}, {==}}
    case Some{H.Actor{_, Some{H.Pulse.end{_, _}}}}:
      S.Move.none{H.Answer.unsupported{}, {==}, {==}}

def collected(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, m: Maybe<&2, H.Ports()>, c: Maybe<&2, H.Actor<X>>, +e: E, +ps: H.Ports(), +xs: S.Actors(X), +k: Nat, +pins: List<&2, H.Pin>,
  cur: {S.actor(~X, xs, k) == c : Maybe<&2, H.Actor<X>>}, runs: {S.port(ps, k) == Some{H.Port.running{pins}} : S.MP()}, f: Freeing(pins, Tn.Tree.nat.add(~H.Port, ps, k, H.Port.idle{0n}), m)) ->
  S.Move<E, X, registry, change, route, read, local, start, drive, publish, ask, external, as => i => S.actor(~X, as, i), as => i => b => Tn.Tree.nat.add(~H.Actor<X>, as, i, b), as => ps => S.Viewed(~X, as, ps), as => i => b => p => l => S.Actors.settle(~X, as, i, b, p, l), as => i => S.Actors.end(~X, as, i), e, ps, xs, H.Request.collect{k}, H.Host.collect(~E, ~X, H.Host{e, ps, xs}, xs, k, c, m, publish(e)(k))>:
  match m c:
    case None{} +c0:
      collected.none(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, c0, e, ps, xs, H.Request.collect{k}, k)
    case Some{+qs} None{}:
      S.Move.none{H.Answer.unsupported{}, {==}, {==}}
    case Some{+qs} Some{H.Actor.ended{_}}:
      S.Move.none{H.Answer.unsupported{}, {==}, {==}}
    case Some{+qs} Some{H.Actor{_, None{}}}:
      S.Move.none{H.Answer.unsupported{}, {==}, {==}}
    case Some{+qs} Some{H.Actor{+x, Some{H.Pulse.reply{+y, +b}}}}:
      %Equal.sym(H.Response<H.Host<E, X>>, H.Host.landed(~E, ~X, qs, xs, k, x, y, publish(e)(k)(qs)(H.Pulse.reply{y, b})), S.Host.settled(~E, ~X, qs, xs, k, x, H.Pulse.reply{y, b}, publish(e)(k)(qs)(H.Pulse.reply{y, b})), landed(~E, ~X, publish(e)(k)(qs)(H.Pulse.reply{y, b}), qs, xs, k, x, y, b)) : S.Move<E, X, registry, change, route, read, local, start, drive, publish, ask, external, as => i => S.actor(~X, as, i), as => i => b => Tn.Tree.nat.add(~H.Actor<X>, as, i, b), as => ps => S.Viewed(~X, as, ps), as => i => b => p => l => S.Actors.settle(~X, as, i, b, p, l), as => i => S.Actors.end(~X, as, i), e, ps, xs, H.Request.collect{k}, _>
      published(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, publish(e)(k)(qs)(H.Pulse.reply{y, b}), e, ps, xs, k, x, H.Pulse.reply{y, b}, pins, qs, cur, runs, f, {==})
    case Some{+qs} Some{H.Actor{+x, Some{H.Pulse.end{+y, +o}}}}:
      %Equal.sym(H.Response<H.Host<E, X>>, H.Host.reply(~E, ~X, qs, Tn.Tree.nat.add(~H.Actor<X>, xs, k, H.Actor.ended{x}), publish(e)(k)(qs)(H.Pulse.end{y, o})), S.Host.settled(~E, ~X, qs, xs, k, x, H.Pulse.end{y, o}, publish(e)(k)(qs)(H.Pulse.end{y, o})), replied(~E, ~X, publish(e)(k)(qs)(H.Pulse.end{y, o}), qs, xs, k, x, y, o)) : S.Move<E, X, registry, change, route, read, local, start, drive, publish, ask, external, as => i => S.actor(~X, as, i), as => i => b => Tn.Tree.nat.add(~H.Actor<X>, as, i, b), as => ps => S.Viewed(~X, as, ps), as => i => b => p => l => S.Actors.settle(~X, as, i, b, p, l), as => i => S.Actors.end(~X, as, i), e, ps, xs, H.Request.collect{k}, _>
      published(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, publish(e)(k)(qs)(H.Pulse.end{y, o}), e, ps, xs, k, x, H.Pulse.end{y, o}, pins, qs, cur, runs, f, {==})

def ended(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, p: S.MP(), +e: E, +ps: H.Ports(), +xs: S.Actors(X), +k: Nat, runs: {S.port(ps, k) == p : S.MP()}) ->
  S.Move<E, X, registry, change, route, read, local, start, drive, publish, ask, external, as => i => S.actor(~X, as, i), as => i => b => Tn.Tree.nat.add(~H.Actor<X>, as, i, b), as => ps => S.Viewed(~X, as, ps), as => i => b => p => l => S.Actors.settle(~X, as, i, b, p, l), as => i => S.Actors.end(~X, as, i), e, ps, xs, H.Request.collect{k}, H.Host.collect(~E, ~X, H.Host{e, ps, xs}, xs, k, S.actor(~X, xs, k),
    Maybe.bind(&2, H.Port, H.Ports(), p, x => Maybe.bind(&2, List<&2, H.Pin>, H.Ports(), H.Port.pins(x),
      pins => H.Ports.release(pins, Tn.Tree.nat.add(~H.Port, ps, k, H.Port.idle{0n})))), publish(e)(k))>:
  match p:
    case None{}:
      collected.none(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.actor(~X, xs, k), e, ps, xs, H.Request.collect{k}, k)
    case Some{H.Port.idle{_}}:
      collected.none(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.actor(~X, xs, k), e, ps, xs, H.Request.collect{k}, k)
    case Some{H.Port.running{+pins}}:
      +zs = Tn.Tree.nat.add(~H.Port, ps, k, H.Port.idle{0n})
      collected(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, H.Ports.release(pins, zs), S.actor(~X, xs, k), e, ps, xs, k, pins, {==}, runs, freeing(pins, zs))

# each end of a slice is recorded, but for a forbidden step
def recorded(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, y: Maybe<&2, H.Pulse<X>>, m: Maybe<&2, E>, +e: E, +ps: H.Ports(), +xs: S.Actors(X), +k: Nat, +c: H.Change, +i: H.Input, +e1: E, +d: H.Change, +x: X, +mapped: Bool, +bs: T.Bytes(), +pins: List<&2, H.Pin>, +qs: H.Ports(),
  m1: S.Ex(H.Change, d => {change(e)(d) == Some{e1} : Maybe<&2, E>}), by: {change(e1)(d) == m : Maybe<&2, E>}, idle: {S.port(ps, k) == Some{H.Port.idle{0n}} : S.MP()},
  cur: {S.actor(~X, xs, k) == Some{H.Actor{x, None{}}} : Maybe<&2, H.Actor<X>>}, bound: S.Bound(registry(e1), k, ps, pins, qs), seen: S.Viewed(~X, xs, pins),
  ran: {y == drive(e1)(k)(H.Live{k, registry(e1), ps})(mapped)(x)(bs) : Maybe<&2, H.Pulse<X>>}) ->
  S.Move<E, X, registry, change, route, read, local, start, drive, publish, ask, external, as => i => S.actor(~X, as, i), as => i => b => Tn.Tree.nat.add(~H.Actor<X>, as, i, b), as => ps => S.Viewed(~X, as, ps), as => i => b => p => l => S.Actors.settle(~X, as, i, b, p, l), as => i => S.Actors.end(~X, as, i), e, ps, xs, H.Request.step{k, c, i}, H.Host.record(~E, ~X, H.Host{e, ps, xs}, xs, k, x, Maybe.map(&2, H.Pulse<X>, H.Launch<X>, r => H.Launch{Tn.Tree.nat.add(~H.Port, qs, k, H.Port.running{pins}), r}, y), m)>:
  match y m:
    case Some{+p} Some{+e2}:
      S.Move.launch{k, c, i, {==}, e1, e2, x, p, mapped, bs, pins, qs, m1, (d, by), idle, cur, bound, seen, ran, {==}}
    case Some{_} None{}:
      S.Move.none{H.Answer.unsupported{}, {==}, {==}}
    case None{} _:
      S.Move.none{H.Answer.unsupported{}, {==}, {==}}

def launched(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, p: S.MP(), im: MI(), +e: E, +ps: H.Ports(), +xs: S.Actors(X), +k: Nat, +c: H.Change, +i: H.Input, +e1: E, +d: H.Change, +x: X,
  m1: S.Ex(H.Change, d => {change(e)(d) == Some{e1} : Maybe<&2, E>}), idle: {S.port(ps, k) == p : S.MP()},
  cur: {S.actor(~X, xs, k) == Some{H.Actor{x, None{}}} : Maybe<&2, H.Actor<X>>}, bound: Taken(registry(e1), k, ps, im), seen: Shown(~X, xs, im)) ->
  S.Move<E, X, registry, change, route, read, local, start, drive, publish, ask, external, as => i => S.actor(~X, as, i), as => i => b => Tn.Tree.nat.add(~H.Actor<X>, as, i, b), as => ps => S.Viewed(~X, as, ps), as => i => b => p => l => S.Actors.settle(~X, as, i, b, p, l), as => i => S.Actors.end(~X, as, i), e, ps, xs, H.Request.step{k, c, i}, H.Host.record(~E, ~X, H.Host{e, ps, xs}, xs, k, x,
    H.Port.launch(~X, k, p, im, mapped => drive(e1)(k)(H.Live{k, registry(e1), ps})(mapped)(x)), change(e1)(d))>:
  match p im:
    case None{} _:
      S.Move.none{H.Answer.unsupported{}, {==}, {==}}
    case Some{H.Port.running{_}} _:
      S.Move.none{H.Answer.unsupported{}, {==}, {==}}
    case Some{H.Port.idle{1n+_}} _:
      S.Move.none{H.Answer.unsupported{}, {==}, {==}}
    case Some{H.Port.idle{0n}} None{}:
      S.Move.none{H.Answer.unsupported{}, {==}, {==}}
    case Some{H.Port.idle{0n}} Some{H.InputImage{+mapped, +bs, +qs, +pins}}:
      recorded(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, drive(e1)(k)(H.Live{k, registry(e1), ps})(mapped)(x)(bs), change(e1)(d), e, ps, xs, k, c, i, e1, d, x, mapped, bs, pins, qs, m1, {==}, idle, cur, bound, seen, {==})

def launch(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, a: Maybe<&2, H.Actor<X>>, m: Maybe<&2, E>, +e: E, +ps: H.Ports(), +xs: S.Actors(X), +k: Nat, +keep: List<&2, H.Range>, +drops: List<&2, H.Range>, +i: H.Input,
  cur: {S.actor(~X, xs, k) == a : Maybe<&2, H.Actor<X>>}, by: {change(e)(H.Change{keep, Nil{}}) == m : Maybe<&2, E>}) ->
  S.Move<E, X, registry, change, route, read, local, start, drive, publish, ask, external, as => i => S.actor(~X, as, i), as => i => b => Tn.Tree.nat.add(~H.Actor<X>, as, i, b), as => ps => S.Viewed(~X, as, ps), as => i => b => p => l => S.Actors.settle(~X, as, i, b, p, l), as => i => S.Actors.end(~X, as, i), e, ps, xs, H.Request.step{k, H.Change{keep, drops}, i}, H.Host.launch(~E, ~X, ~route, ~read, ~local, H.Host{e, ps, xs}, ps, xs, k, a, m, i, drops, registry, change, drive)>:
  match a m:
    case None{} _:
      S.Move.none{H.Answer.unsupported{}, {==}, {==}}
    case Some{H.Actor.ended{_}} _:
      S.Move.none{H.Answer.unsupported{}, {==}, {==}}
    case Some{H.Actor{_, Some{_}}} _:
      S.Move.none{H.Answer.unsupported{}, {==}, {==}}
    case Some{H.Actor{_, None{}}} None{}:
      S.Move.none{H.Answer.unsupported{}, {==}, {==}}
    case Some{H.Actor{+x, None{}}} Some{+e1}:
      launched(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.port(ps, k), H.InputImage.of(~E, ~X, ~route, ~read, ~local, e1, xs, i, k, ps, registry(e1)), e, ps, xs, k, H.Change{keep, drops}, i, e1, H.Change{Nil{}, drops}, x,
        (H.Change{keep, Nil{}}, by), {==}, cur, input.image(~E, ~X, ~route, ~read, ~local, e1, xs, i, k, ps, registry(e1)),
        input.shown(~E, ~X, ~route, ~read, ~local, e1, xs, i, k, ps, registry(e1)))

def moves(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +e: E, +ps: H.Ports(), +xs: S.Actors(X), q: H.Request) -> S.Move<E, X, registry, change, route, read, local, start, drive, publish, ask, external, as => i => S.actor(~X, as, i), as => i => b => Tn.Tree.nat.add(~H.Actor<X>, as, i, b), as => ps => S.Viewed(~X, as, ps), as => i => b => p => l => S.Actors.settle(~X, as, i, b, p, l), as => i => S.Actors.end(~X, as, i), e, ps, xs, q, H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, H.Host{e, ps, xs}, q)>:
  match q:
    case H.Request.initial{}:
      reply.other(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, external(e)(H.Request.initial{}), e, ps, xs, H.Request.initial{}, {==}, {==})
    case H.Request.links{+l}:
      reply.other(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, external(e)(H.Request.links{l}), e, ps, xs, H.Request.links{l}, {==}, {==})
    case H.Request.decision{+l, +w}:
      reply.other(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, external(e)(H.Request.decision{l, w}), e, ps, xs, H.Request.decision{l, w}, {==}, {==})
    case H.Request.start{+k}:
      started(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.port(ps, k), start(e)(k), e, ps, xs, H.Request.start{k}, k, {==}, {==}, {==})
    case H.Request.step{+k, H.Change{+keep, +drops}, +i}:
      launch(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.actor(~X, xs, k), change(e)(H.Change{keep, Nil{}}), e, ps, xs, k, keep, drops, i, {==}, {==})
    case H.Request.collect{+k}:
      ended(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.port(ps, k), e, ps, xs, k, {==})
    case H.Request.change{+c}:
      changed(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, change(e)(c), e, ps, xs, H.Request.change{c}, c, {==}, {==})
    case H.Request.stop{+k}:
      stopped(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.port(ps, k), e, ps, xs, H.Request.stop{k}, k, {==}, {==}, {==})
    case H.Request.ask{+r}:
      expose(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, H.Range.lookup(r, registry(e)), e, ps, xs, H.Request.ask{r}, owner => a => n => H.Host.read(~X, xs, read, local(e), owner, a, n), {==})
    case H.Request.restore{+k}:
      reply.other(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, external(e)(H.Request.restore{k}), e, ps, xs, H.Request.restore{k}, {==}, {==})
