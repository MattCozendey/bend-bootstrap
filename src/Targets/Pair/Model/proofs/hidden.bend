# A result that waits cannot be seen
# ==================================

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/tree_nat.bend as Tn
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/tree_nat.bend as Np
import ../../../shared/target.bend as T
import ../../../shared/reach.bend as R
import ../../../shared/outcome.bend as Oc
import ../host.bend as H
import ./host.bend as S
import ./facts.bend as F
import ./moves.bend as M
import ./ports.bend as Po
import ./results.bend as Re

def Reader() -> Type:
  Maybe<&2, Nat> -> Nat -> Nat -> M.MB()

# ys is zs with the result p in the slot k
def With(~X: Data, +zs: S.Actors(X), +k: Nat, +x: X, +p: H.Pulse<X>) -> S.Actors(X):
  Tn.Tree.nat.add(~H.Actor<X>, zs, k, H.Actor{x, Some{p}})

# the slot k with nothing that waits
def Bare(~X: Data, +xs: S.Actors(X), +k: Nat, +x: X) -> S.Actors(X):
  Tn.Tree.nat.add(~H.Actor<X>, xs, k, H.Actor{x, None{}})

def with.bare(~X: Data, +xs: S.Actors(X), +k: Nat, +x: X, +p: H.Pulse<X>) -> {With(~X, xs, k, x, p) == With(~X, Bare(~X, xs, k, x), k, x, p) : S.Actors(X)}:
  Equal.sym(S.Actors(X), With(~X, Bare(~X, xs, k, x), k, x, p), With(~X, xs, k, x, p), Np.nat.again(~Re.MA(X), ~None{}, xs, k, Some{H.Actor{x, None{}}}, Some{H.Actor{x, Some{p}}}))

# a change of another slot
def with.set(~X: Data, +xs: S.Actors(X), +k: Nat, +x: X, +p: H.Pulse<X>, +j: Nat, +y: Re.MA(X), ne: {Nat.is_eq(k, j) == False{} : Bool}) ->
  {Tn.Tree.nat.set(~Re.MA(X), ~None{}, With(~X, xs, k, x, p), j, y) == With(~X, Tn.Tree.nat.set(~Re.MA(X), ~None{}, Bare(~X, xs, k, x), j, y), k, x, p) : S.Actors(X)}:
  %Equal.sym(S.Actors(X), With(~X, xs, k, x, p), With(~X, Bare(~X, xs, k, x), k, x, p), with.bare(~X, xs, k, x, p)) :
    {Tn.Tree.nat.set(~Re.MA(X), ~None{}, _, j, y) == With(~X, Tn.Tree.nat.set(~Re.MA(X), ~None{}, Bare(~X, xs, k, x), j, y), k, x, p) : S.Actors(X)}
  Np.nat.swap(~Re.MA(X), ~None{}, Bare(~X, xs, k, x), k, j, Some{H.Actor{x, Some{p}}}, y, ne)

def with.get(~X: Data, +xs: S.Actors(X), +k: Nat, +x: X, +p: H.Pulse<X>, +j: Nat, +ne: {Nat.is_eq(k, j) == False{} : Bool}) -> {S.actor(~X, With(~X, xs, k, x, p), j) == S.actor(~X, Bare(~X, xs, k, x), j) : Re.MA(X)}:
  Equal.trans(Re.MA(X), S.actor(~X, With(~X, xs, k, x, p), j), S.actor(~X, xs, j), S.actor(~X, Bare(~X, xs, k, x), j), Np.get.other(~H.Actor<X>, xs, k, j, H.Actor{x, Some{p}}, ne),
    Equal.sym(Re.MA(X), S.actor(~X, Bare(~X, xs, k, x), j), S.actor(~X, xs, j), Np.get.other(~H.Actor<X>, xs, k, j, H.Actor{x, None{}}, ne)))

# The bytes that a reader sees
# ----------------------------

def bytes(~X: Data, a: Re.MA(X), look: X -> Nat -> Nat -> M.MB(), b: Nat, n: Nat) -> M.MB():
  Maybe.bind(&2, H.Actor<X>, T.Bytes(), a, act => H.Actor.read(~X, act, look, b, n))

def read.at(~X: Data, ~read: X -> Nat -> Nat -> M.MB(), c: Bool, +xs: S.Actors(X), +k: Nat, +x: X, +p: H.Pulse<X>, +j: Nat, +b: Nat, +n: Nat, +ec: {Nat.is_eq(k, j) == c : Bool}) ->
  {bytes(~X, S.actor(~X, With(~X, xs, k, x, p), j), read, b, n) == bytes(~X, S.actor(~X, Bare(~X, xs, k, x), j), read, b, n) : M.MB()}:
  match c:
    case True{}:
      %K.eq.nat(k, j, ec) : {bytes(~X, S.actor(~X, With(~X, xs, k, x, p), _), read, b, n) == bytes(~X, S.actor(~X, Bare(~X, xs, k, x), _), read, b, n) : M.MB()}
      %Equal.sym(Re.MA(X), S.actor(~X, With(~X, xs, k, x, p), k), Some{H.Actor{x, Some{p}}}, Np.get.same(~H.Actor<X>, xs, k, H.Actor{x, Some{p}})) :
        {bytes(~X, _, read, b, n) == bytes(~X, S.actor(~X, Bare(~X, xs, k, x), k), read, b, n) : M.MB()}
      %Equal.sym(Re.MA(X), S.actor(~X, Bare(~X, xs, k, x), k), Some{H.Actor{x, None{}}}, Np.get.same(~H.Actor<X>, xs, k, H.Actor{x, None{}})) :
        {bytes(~X, Some{H.Actor{x, Some{p}}}, read, b, n) == bytes(~X, _, read, b, n) : M.MB()}
      {==}
    case False{}:
      %with.get(~X, xs, k, x, p, j, ec) : {bytes(~X, S.actor(~X, With(~X, xs, k, x, p), j), read, b, n) == bytes(~X, _, read, b, n) : M.MB()}
      {==}

def read.same(~E: Data, ~X: Data, ~read: X -> Nat -> Nat -> M.MB(), ~local: E -> Nat -> Nat -> M.MB(), +e: E, +xs: S.Actors(X), +k: Nat, +x: X, +p: H.Pulse<X>, o: Maybe<&2, Nat>, +b: Nat, +n: Nat) ->
  {H.Host.read(~X, With(~X, xs, k, x, p), read, local(e), o, b, n) == H.Host.read(~X, Bare(~X, xs, k, x), read, local(e), o, b, n) : M.MB()}:
  match o:
    case None{}:
      {==}
    case Some{+j}:
      read.at(~X, ~read, Nat.is_eq(k, j), xs, k, x, p, j, b, n, {==})

# The same input for a launch
# ---------------------------

def use.same(m: Maybe<&2, R.Reach>, mode: Bool, q: S.MP(), +a: Nat, +n: Nat, +o: Nat, +ms: H.Ports(), +pins: List<&2, H.Pin>, +w: Bool, +rest: T.Bytes(), la: Reader(), lb: Reader(),
  same: {la(Some{o})(a)(n) == lb(Some{o})(a)(n) : M.MB()}) -> {H.InputImage.use(a, n, o, m, mode, ms, pins, w, rest, q, la) == H.InputImage.use(a, n, o, m, mode, ms, pins, w, rest, q, lb) : M.MI()}:
  match m mode q:
    case None{} _ _:
      {==}
    case Some{R.Reach.between{}} True{} Some{H.Port.idle{+c}}:
      %same : {H.InputImage.use(a, n, o, Some{R.Reach.between{}}, True{}, ms, pins, w, rest, Some{H.Port.idle{c}}, la) == Maybe.map(&2, T.Bytes(), H.InputImage, bs => H.InputImage{True{}, List.append(&2, Word(8n), bs, rest),
        Tn.Tree.nat.add(~H.Port, ms, o, H.Port.idle{1n+c}), Con{H.Pin{o, a, n, True{}}, pins}}, _) : M.MI()}
      {==}
    case Some{R.Reach.between{}} True{} Some{H.Port.running{_}}:
      {==}
    case Some{R.Reach.between{}} True{} None{}:
      {==}
    case Some{R.Reach.between{}} False{} _:
      {==}
    case Some{R.Reach.always{}} True{} Some{+v}:
      %same : {H.InputImage.use(a, n, o, Some{R.Reach.always{}}, True{}, ms, pins, w, rest, Some{v}, la) == Maybe.map(&2, T.Bytes(), H.InputImage, bs => H.InputImage{True{}, List.append(&2, Word(8n), bs, rest),
        ms, Con{H.Pin{o, a, n, False{}}, pins}}, _) : M.MI()}
      {==}
    case Some{R.Reach.always{}} True{} None{}:
      {==}
    case Some{R.Reach.always{}} False{} _:
      {==}
    case Some{R.Reach.never{}} False{} Some{H.Port.idle{+c}}:
      %same : {H.InputImage.use(a, n, o, Some{R.Reach.never{}}, False{}, ms, pins, w, rest, Some{H.Port.idle{c}}, la) == Maybe.map(&2, T.Bytes(), H.InputImage, bs => H.InputImage{w, List.append(&2, Word(8n), bs, rest), ms, pins}, _) : M.MI()}
      {==}
    case Some{R.Reach.never{}} False{} Some{H.Port.running{_}}:
      {==}
    case Some{R.Reach.never{}} False{} None{}:
      {==}
    case Some{R.Reach.never{}} True{} _:
      {==}

def part.same(s: Maybe<&2, H.Backing>, mode: Bool, m: M.MI(), +j: Nat, la: Reader(), lb: Reader(), route: Nat -> Nat -> Maybe<&2, R.Reach>, same: @+o: Maybe<&2, Nat> -> @+a: Nat -> @+n: Nat -> {la(o)(a)(n) == lb(o)(a)(n) : M.MB()}) ->
  {H.InputImage.part(j, s, mode, m, la, route) == H.InputImage.part(j, s, mode, m, lb, route) : M.MI()}:
  match s mode m:
    case None{} _ _:
      {==}
    case Some{H.Backing{None{}, _, +a, +n}} True{} _:
      {==}
    case Some{H.Backing{None{}, +v, +a, +n}} False{} +m0:
      %same(None{}, a, n) : {H.InputImage.part(j, Some{H.Backing{None{}, v, a, n}}, False{}, m0, la, route) == Maybe.bind(&2, T.Bytes(), H.InputImage, _, bs => H.InputImage.add(bs, m0)) : M.MI()}
      {==}
    case Some{H.Backing{Some{+o}, _, +a, +n}} _ None{}:
      {==}
    case Some{H.Backing{Some{+o}, _, +a, +n}} +w Some{H.InputImage{+mapped, +rest, +ms, +pins}}:
      use.same(Bool.pick(Maybe<&2, R.Reach>, Nat.is_eq(j, o), None{}, route(o)(j)), w, S.port(ms, o), a, n, o, ms, pins, mapped, rest, la, lb, same(Some{o}, a, n))

def input.same(~E: Data, ~X: Data, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> M.MB(), ~local: E -> Nat -> Nat -> M.MB(),
  +e: E, +xs: S.Actors(X), +k: Nat, +x: X, +p: H.Pulse<X>, i: H.Input, +j: Nat, +ps: H.Ports(), +t: H.Regions()) ->
  {H.InputImage.of(~E, ~X, ~route, ~read, ~local, e, With(~X, xs, k, x, p), i, j, ps, t) == H.InputImage.of(~E, ~X, ~route, ~read, ~local, e, Bare(~X, xs, k, x), i, j, ps, t) : M.MI()}:
  match i:
    case H.Input.end{}:
      {==}
    case H.Input.byte{+b, +tail}:
      Equal.cong(M.MI(), M.MI(), m => H.InputImage.add([b], m), H.InputImage.of(~E, ~X, ~route, ~read, ~local, e, With(~X, xs, k, x, p), tail, j, ps, t), H.InputImage.of(~E, ~X, ~route, ~read, ~local, e, Bare(~X, xs, k, x), tail, j, ps, t),
        input.same(~E, ~X, ~route, ~read, ~local, e, xs, k, x, p, tail, j, ps, t))
    case H.Input.bind{+r, +tail}:
      %input.same(~E, ~X, ~route, ~read, ~local, e, xs, k, x, p, tail, j, ps, t) :
        {H.InputImage.part(j, H.Range.lookup(r, t), True{}, H.InputImage.of(~E, ~X, ~route, ~read, ~local, e, With(~X, xs, k, x, p), tail, j, ps, t), owner => a => n => H.Host.read(~X, With(~X, xs, k, x, p), read, local(e), owner, a, n), route(e)) == H.InputImage.part(j, H.Range.lookup(r, t), True{}, _, owner => a => n => H.Host.read(~X, Bare(~X, xs, k, x), read, local(e), owner, a, n), route(e)) : M.MI()}
      part.same(H.Range.lookup(r, t), True{}, H.InputImage.of(~E, ~X, ~route, ~read, ~local, e, With(~X, xs, k, x, p), tail, j, ps, t), j, owner => a => n => H.Host.read(~X, With(~X, xs, k, x, p), read, local(e), owner, a, n), owner => a => n => H.Host.read(~X, Bare(~X, xs, k, x), read, local(e), owner, a, n), route(e), +o => +a => +n => read.same(~E, ~X, ~read, ~local, e, xs, k, x, p, o, a, n))
    case H.Input.copy{+r, +tail}:
      %input.same(~E, ~X, ~route, ~read, ~local, e, xs, k, x, p, tail, j, ps, t) :
        {H.InputImage.part(j, H.Range.lookup(r, t), False{}, H.InputImage.of(~E, ~X, ~route, ~read, ~local, e, With(~X, xs, k, x, p), tail, j, ps, t), owner => a => n => H.Host.read(~X, With(~X, xs, k, x, p), read, local(e), owner, a, n), route(e)) == H.InputImage.part(j, H.Range.lookup(r, t), False{}, _, owner => a => n => H.Host.read(~X, Bare(~X, xs, k, x), read, local(e), owner, a, n), route(e)) : M.MI()}
      part.same(H.Range.lookup(r, t), False{}, H.InputImage.of(~E, ~X, ~route, ~read, ~local, e, With(~X, xs, k, x, p), tail, j, ps, t), j, owner => a => n => H.Host.read(~X, With(~X, xs, k, x, p), read, local(e), owner, a, n), owner => a => n => H.Host.read(~X, Bare(~X, xs, k, x), read, local(e), owner, a, n), route(e), +o => +a => +n => read.same(~E, ~X, ~read, ~local, e, xs, k, x, p, o, a, n))

# Each request
# ------------

def RE(-E: Data, -X: Data) -> Data:
  H.Response<H.Host<E, X>>

def HA(~X: Data, -E: Data, e: E, ps: H.Ports(), +xs: S.Actors(X), +k: Nat, +x: X, +p: H.Pulse<X>) -> H.Host<E, X>:
  H.Host{e, ps, With(~X, xs, k, x, p)}

def HB(~X: Data, -E: Data, e: E, ps: H.Ports(), +xs: S.Actors(X), +k: Nat, +x: X) -> H.Host<E, X>:
  H.Host{e, ps, Bare(~X, xs, k, x)}

# a table with the result p in the slot k, and the same one without it
def put.same(~E: Data, ~X: Data, +g: E, +ps: H.Ports(), -ya: S.Actors(X), +yb: S.Actors(X), +k: Nat, +x: X, +p: H.Pulse<X>, +a: H.Answer, e: {ya == With(~X, yb, k, x, p) : S.Actors(X)}) ->
  {H.Response{H.Host{g, ps, ya}, a} == F.Response.waits(~E, ~X, H.Response{H.Host{g, ps, yb}, a}, k, x, p) : RE(E, X)}:
  %Equal.sym(S.Actors(X), ya, With(~X, yb, k, x, p), e) : {H.Response{H.Host{g, ps, _}, a} == H.Response{H.Host{g, ps, With(~X, yb, k, x, p)}, a} : RE(E, X)}
  {==}

def host.same(~E: Data, ~X: Data, +e: E, +ps: H.Ports(), +xs: S.Actors(X), +k: Nat, +x: X, +p: H.Pulse<X>, +a: H.Answer) ->
  {H.Response{HA(~X, E, e, ps, xs, k, x, p), a} == F.Response.waits(~E, ~X, H.Response{HB(~X, E, e, ps, xs, k, x), a}, k, x, p) : RE(E, X)}:
  put.same(~E, ~X, e, ps, With(~X, xs, k, x, p), Bare(~X, xs, k, x), k, x, p, a, with.bare(~X, xs, k, x, p))

def reply.same(~E: Data, ~X: Data, r: H.Response<E>, +ps: H.Ports(), -ya: S.Actors(X), +yb: S.Actors(X), +k: Nat, +x: X, +p: H.Pulse<X>, e: {ya == With(~X, yb, k, x, p) : S.Actors(X)}) ->
  {H.Host.reply(~E, ~X, ps, ya, r) == F.Response.waits(~E, ~X, H.Host.reply(~E, ~X, ps, yb, r), k, x, p) : RE(E, X)}:
  match r:
    case H.Response{+g, +a}:
      put.same(~E, ~X, g, ps, ya, yb, k, x, p, a, e)

def port.same(q: S.MP(), -la: Reader(), -lb: Reader(), +j: Nat, +a: Nat, +n: Nat, same: {la(Some{j})(a)(n) == lb(Some{j})(a)(n) : M.MB()}) ->
  {H.Port.public(q, _ => la(Some{j})(a)(n)) == H.Port.public(q, _ => lb(Some{j})(a)(n)) : M.MB()}:
  match q:
    case Some{H.Port.idle{_}}:
      same
    case Some{H.Port.running{_}}:
      {==}
    case None{}:
      {==}

def public.same(o: Maybe<&2, Nat>, +ps: H.Ports(), -la: Reader(), -lb: Reader(), +a: Nat, +n: Nat, same: @+o: Maybe<&2, Nat> -> @+a: Nat -> @+n: Nat -> {la(o)(a)(n) == lb(o)(a)(n) : M.MB()}) ->
  {H.Host.public(o, ps, la, a, n) == H.Host.public(o, ps, lb, a, n) : M.MB()}:
  match o:
    case None{}:
      same(None{}, a, n)
    case Some{+j}:
      port.same(S.port(ps, j), la, lb, j, a, n, same(Some{j}, a, n))

def asked.same(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, m: M.MB(), +e: E, +ps: H.Ports(), +xs: S.Actors(X), +k: Nat, +x: X, +p: H.Pulse<X>) ->
  {Maybe.default(&2, RE(E, X), Maybe.map(&2, T.Bytes(), RE(E, X), bs => H.Host.reply(~E, ~X, ps, With(~X, xs, k, x, p), ask(e)(bs)), m), H.Host.bad(~E, ~X, HA(~X, E, e, ps, xs, k, x, p))) ==
    F.Response.waits(~E, ~X, Maybe.default(&2, RE(E, X), Maybe.map(&2, T.Bytes(), RE(E, X), bs => H.Host.reply(~E, ~X, ps, Bare(~X, xs, k, x), ask(e)(bs)), m), H.Host.bad(~E, ~X, HB(~X, E, e, ps, xs, k, x))), k, x, p) : RE(E, X)}:
  match m:
    case Some{+bs}:
      reply.same(~E, ~X, ask(e)(bs), ps, With(~X, xs, k, x, p), Bare(~X, xs, k, x), k, x, p, with.bare(~X, xs, k, x, p))
    case None{}:
      host.same(~E, ~X, e, ps, xs, k, x, p, H.Answer.unsupported{})

def expose.same(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, s: Maybe<&2, H.Backing>, +e: E, +ps: H.Ports(), +xs: S.Actors(X), +k: Nat, +x: X, +p: H.Pulse<X>, la: Reader(), lb: Reader(),
  same: @+o: Maybe<&2, Nat> -> @+a: Nat -> @+n: Nat -> {la(o)(a)(n) == lb(o)(a)(n) : M.MB()}) ->
  {H.Host.expose(~E, ~X, HA(~X, E, e, ps, xs, k, x, p), ps, With(~X, xs, k, x, p), s, la, ask(e)) == F.Response.waits(~E, ~X, H.Host.expose(~E, ~X, HB(~X, E, e, ps, xs, k, x), ps, Bare(~X, xs, k, x), s, lb, ask(e)), k, x, p) : RE(E, X)}:
  match s:
    case None{}:
      host.same(~E, ~X, e, ps, xs, k, x, p, H.Answer.unsupported{})
    case Some{H.Backing{+o, +v, +a, +n}}:
      %public.same(o, ps, la, lb, a, n, same) : {H.Host.expose(~E, ~X, HA(~X, E, e, ps, xs, k, x, p), ps, With(~X, xs, k, x, p), Some{H.Backing{o, v, a, n}}, la, ask(e)) ==
        F.Response.waits(~E, ~X, Maybe.default(&2, RE(E, X), Maybe.map(&2, T.Bytes(), RE(E, X), bs => H.Host.reply(~E, ~X, ps, Bare(~X, xs, k, x), ask(e)(bs)), _), H.Host.bad(~E, ~X, HB(~X, E, e, ps, xs, k, x))), k, x, p) : RE(E, X)}
      asked.same(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, H.Host.public(o, ps, la, a, n), e, ps, xs, k, x, p)

def change.same(~E: Data, ~X: Data, m: Maybe<&2, E>, +e: E, +ps: H.Ports(), +xs: S.Actors(X), +k: Nat, +x: X, +p: H.Pulse<X>) ->
  {Maybe.default(&2, RE(E, X), Maybe.map(&2, E, RE(E, X), g => H.Response{H.Host{g, ps, With(~X, xs, k, x, p)}, H.Answer.ok{}}, m), H.Host.bad(~E, ~X, HA(~X, E, e, ps, xs, k, x, p))) ==
    F.Response.waits(~E, ~X, Maybe.default(&2, RE(E, X), Maybe.map(&2, E, RE(E, X), g => H.Response{H.Host{g, ps, Bare(~X, xs, k, x)}, H.Answer.ok{}}, m), H.Host.bad(~E, ~X, HB(~X, E, e, ps, xs, k, x))), k, x, p) : RE(E, X)}:
  match m:
    case Some{+g}:
      host.same(~E, ~X, g, ps, xs, k, x, p, H.Answer.ok{})
    case None{}:
      host.same(~E, ~X, e, ps, xs, k, x, p, H.Answer.unsupported{})

def start.same(~E: Data, ~X: Data, q: S.MP(), m: Maybe<&2, X>, +e: E, +ps: H.Ports(), +xs: S.Actors(X), +k: Nat, +x: X, +p: H.Pulse<X>, +j: Nat, +pins: List<&2, H.Pin>, eq: {S.port(ps, j) == q : S.MP()}, runs: {S.port(ps, k) == Some{H.Port.running{pins}} : S.MP()}) ->
  {H.Host.start(~E, ~X, HA(~X, E, e, ps, xs, k, x, p), e, With(~X, xs, k, x, p), j, Bool.pick(Maybe<&2, H.Ports()>, Maybe.is_some(&2, H.Port, q), None{}, Some{Tn.Tree.nat.add(~H.Port, ps, j, H.Port.idle{0n})}), m) ==
    F.Response.waits(~E, ~X, H.Host.start(~E, ~X, HB(~X, E, e, ps, xs, k, x), e, Bare(~X, xs, k, x), j, Bool.pick(Maybe<&2, H.Ports()>, Maybe.is_some(&2, H.Port, q), None{}, Some{Tn.Tree.nat.add(~H.Port, ps, j, H.Port.idle{0n})}), m), k, x, p) : RE(E, X)}:
  match q m:
    case Some{_} Some{_}:
      host.same(~E, ~X, e, ps, xs, k, x, p, H.Answer.unsupported{})
    case Some{_} None{}:
      host.same(~E, ~X, e, ps, xs, k, x, p, H.Answer.unsupported{})
    case None{} Some{+y}:
      put.same(~E, ~X, e, Tn.Tree.nat.add(~H.Port, ps, j, H.Port.idle{0n}), Tn.Tree.nat.add(~H.Actor<X>, With(~X, xs, k, x, p), j, H.Actor{y, None{}}), Tn.Tree.nat.add(~H.Actor<X>, Bare(~X, xs, k, x), j, H.Actor{y, None{}}), k, x, p, H.Answer.ok{},
        with.set(~X, xs, k, x, p, j, Some{H.Actor{y, None{}}}, Po.ne.flip(j, k, Re.apart.none(ps, j, k, pins, runs, eq))))
    case None{} None{}:
      host.same(~E, ~X, e, Tn.Tree.nat.add(~H.Port, ps, j, H.Port.idle{0n}), xs, k, x, p, H.Answer.lost{})

def stop.pick(~E: Data, ~X: Data, b: Bool, +e: E, +ps: H.Ports(), +xs: S.Actors(X), +k: Nat, +x: X, +p: H.Pulse<X>, +j: Nat, ne: {Nat.is_eq(k, j) == False{} : Bool}) ->
  {Bool.pick(RE(E, X), b, H.Host.bad(~E, ~X, HA(~X, E, e, ps, xs, k, x, p)), H.Response{H.Host{e, ps, S.Actors.end(~X, With(~X, xs, k, x, p), j)}, H.Answer.ok{}}) ==
    F.Response.waits(~E, ~X, Bool.pick(RE(E, X), b, H.Host.bad(~E, ~X, HB(~X, E, e, ps, xs, k, x)), H.Response{H.Host{e, ps, S.Actors.end(~X, Bare(~X, xs, k, x), j)}, H.Answer.ok{}}), k, x, p) : RE(E, X)}:
  match b:
    case True{}:
      host.same(~E, ~X, e, ps, xs, k, x, p, H.Answer.unsupported{})
    case False{}:
      put.same(~E, ~X, e, ps, S.Actors.end(~X, With(~X, xs, k, x, p), j), S.Actors.end(~X, Bare(~X, xs, k, x), j), k, x, p, H.Answer.ok{}, with.set(~X, xs, k, x, p, j, None{}, ne))

def stop.same(~E: Data, ~X: Data, q: S.MP(), +e: E, +ps: H.Ports(), +xs: S.Actors(X), +k: Nat, +x: X, +p: H.Pulse<X>, +j: Nat, +pins: List<&2, H.Pin>, eq: {S.port(ps, j) == q : S.MP()}, runs: {S.port(ps, k) == Some{H.Port.running{pins}} : S.MP()}) ->
  {H.Host.stop(~E, ~X, HA(~X, E, e, ps, xs, k, x, p), ps, With(~X, xs, k, x, p), j, q, e) == F.Response.waits(~E, ~X, H.Host.stop(~E, ~X, HB(~X, E, e, ps, xs, k, x), ps, Bare(~X, xs, k, x), j, q, e), k, x, p) : RE(E, X)}:
  match q:
    case Some{H.Port.idle{0n}}:
      stop.pick(~E, ~X, H.Ports.has(ps, j), e, ps, xs, k, x, p, j, Po.ne.flip(j, k, Re.apart.idle(ps, j, k, pins, 0n, runs, eq)))
    case Some{H.Port.idle{1n+_}}:
      host.same(~E, ~X, e, ps, xs, k, x, p, H.Answer.unsupported{})
    case Some{H.Port.running{_}}:
      host.same(~E, ~X, e, ps, xs, k, x, p, H.Answer.unsupported{})
    case None{}:
      host.same(~E, ~X, e, ps, xs, k, x, p, H.Answer.unsupported{})

def landed.same(~E: Data, ~X: Data, r: H.Response<E>, +qs: H.Ports(), +xs: S.Actors(X), +k: Nat, +x: X, +p: H.Pulse<X>, +j: Nat, +w: X, +y: X, ne: {Nat.is_eq(k, j) == False{} : Bool}) ->
  {H.Host.landed(~E, ~X, qs, With(~X, xs, k, x, p), j, w, y, r) == F.Response.waits(~E, ~X, H.Host.landed(~E, ~X, qs, Bare(~X, xs, k, x), j, w, y, r), k, x, p) : RE(E, X)}:
  match r:
    case H.Response{+g, H.Answer.ok{}}:
      put.same(~E, ~X, g, qs, Tn.Tree.nat.add(~H.Actor<X>, With(~X, xs, k, x, p), j, H.Actor{y, None{}}), Tn.Tree.nat.add(~H.Actor<X>, Bare(~X, xs, k, x), j, H.Actor{y, None{}}), k, x, p, H.Answer.ok{}, with.set(~X, xs, k, x, p, j, Some{H.Actor{y, None{}}}, ne))
    case H.Response{+g, H.Answer.links{+v}}:
      put.same(~E, ~X, g, qs, Tn.Tree.nat.add(~H.Actor<X>, With(~X, xs, k, x, p), j, H.Actor{y, None{}}), Tn.Tree.nat.add(~H.Actor<X>, Bare(~X, xs, k, x), j, H.Actor{y, None{}}), k, x, p, H.Answer.links{v}, with.set(~X, xs, k, x, p, j, Some{H.Actor{y, None{}}}, ne))
    case H.Response{+g, H.Answer.bit{+v}}:
      put.same(~E, ~X, g, qs, Tn.Tree.nat.add(~H.Actor<X>, With(~X, xs, k, x, p), j, H.Actor{y, None{}}), Tn.Tree.nat.add(~H.Actor<X>, Bare(~X, xs, k, x), j, H.Actor{y, None{}}), k, x, p, H.Answer.bit{v}, with.set(~X, xs, k, x, p, j, Some{H.Actor{y, None{}}}, ne))
    case H.Response{+g, H.Answer.output{+v, +w}}:
      put.same(~E, ~X, g, qs, Tn.Tree.nat.add(~H.Actor<X>, With(~X, xs, k, x, p), j, H.Actor{y, None{}}), Tn.Tree.nat.add(~H.Actor<X>, Bare(~X, xs, k, x), j, H.Actor{y, None{}}), k, x, p, H.Answer.output{v, w}, with.set(~X, xs, k, x, p, j, Some{H.Actor{y, None{}}}, ne))
    case H.Response{+g, H.Answer.region{+v}}:
      put.same(~E, ~X, g, qs, Tn.Tree.nat.add(~H.Actor<X>, With(~X, xs, k, x, p), j, H.Actor{y, None{}}), Tn.Tree.nat.add(~H.Actor<X>, Bare(~X, xs, k, x), j, H.Actor{y, None{}}), k, x, p, H.Answer.region{v}, with.set(~X, xs, k, x, p, j, Some{H.Actor{y, None{}}}, ne))
    case H.Response{+g, H.Answer.halt{+v}}:
      put.same(~E, ~X, g, qs, Tn.Tree.nat.add(~H.Actor<X>, With(~X, xs, k, x, p), j, H.Actor{y, None{}}), Tn.Tree.nat.add(~H.Actor<X>, Bare(~X, xs, k, x), j, H.Actor{y, None{}}), k, x, p, H.Answer.halt{v}, with.set(~X, xs, k, x, p, j, Some{H.Actor{y, None{}}}, ne))
    case H.Response{+g, H.Answer.yield{}}:
      put.same(~E, ~X, g, qs, Tn.Tree.nat.add(~H.Actor<X>, With(~X, xs, k, x, p), j, H.Actor{y, None{}}), Tn.Tree.nat.add(~H.Actor<X>, Bare(~X, xs, k, x), j, H.Actor{y, None{}}), k, x, p, H.Answer.yield{}, with.set(~X, xs, k, x, p, j, Some{H.Actor{y, None{}}}, ne))
    case H.Response{+g, H.Answer.out_of_memory{}}:
      put.same(~E, ~X, g, qs, Tn.Tree.nat.add(~H.Actor<X>, With(~X, xs, k, x, p), j, H.Actor{y, None{}}), Tn.Tree.nat.add(~H.Actor<X>, Bare(~X, xs, k, x), j, H.Actor{y, None{}}), k, x, p, H.Answer.out_of_memory{}, with.set(~X, xs, k, x, p, j, Some{H.Actor{y, None{}}}, ne))
    case H.Response{+g, H.Answer.out_of_stack{}}:
      put.same(~E, ~X, g, qs, Tn.Tree.nat.add(~H.Actor<X>, With(~X, xs, k, x, p), j, H.Actor{y, None{}}), Tn.Tree.nat.add(~H.Actor<X>, Bare(~X, xs, k, x), j, H.Actor{y, None{}}), k, x, p, H.Answer.out_of_stack{}, with.set(~X, xs, k, x, p, j, Some{H.Actor{y, None{}}}, ne))
    case H.Response{+g, H.Answer.refused{}}:
      put.same(~E, ~X, g, qs, Tn.Tree.nat.add(~H.Actor<X>, With(~X, xs, k, x, p), j, H.Actor{y, None{}}), Tn.Tree.nat.add(~H.Actor<X>, Bare(~X, xs, k, x), j, H.Actor{y, None{}}), k, x, p, H.Answer.refused{}, with.set(~X, xs, k, x, p, j, Some{H.Actor{y, None{}}}, ne))
    case H.Response{+g, H.Answer.no_result{}}:
      put.same(~E, ~X, g, qs, Tn.Tree.nat.add(~H.Actor<X>, With(~X, xs, k, x, p), j, H.Actor{y, None{}}), Tn.Tree.nat.add(~H.Actor<X>, Bare(~X, xs, k, x), j, H.Actor{y, None{}}), k, x, p, H.Answer.no_result{}, with.set(~X, xs, k, x, p, j, Some{H.Actor{y, None{}}}, ne))
    case H.Response{+g, H.Answer.unsupported{}}:
      put.same(~E, ~X, g, qs, Tn.Tree.nat.add(~H.Actor<X>, With(~X, xs, k, x, p), j, H.Actor{y, None{}}), Tn.Tree.nat.add(~H.Actor<X>, Bare(~X, xs, k, x), j, H.Actor{y, None{}}), k, x, p, H.Answer.unsupported{}, with.set(~X, xs, k, x, p, j, Some{H.Actor{y, None{}}}, ne))
    case H.Response{+g, H.Answer.trap{}}:
      put.same(~E, ~X, g, qs, Tn.Tree.nat.add(~H.Actor<X>, With(~X, xs, k, x, p), j, H.Actor{y, None{}}), Tn.Tree.nat.add(~H.Actor<X>, Bare(~X, xs, k, x), j, H.Actor{y, None{}}), k, x, p, H.Answer.trap{}, with.set(~X, xs, k, x, p, j, Some{H.Actor{y, None{}}}, ne))
    case H.Response{+g, H.Answer.not_done{}}:
      put.same(~E, ~X, g, qs, Tn.Tree.nat.add(~H.Actor<X>, With(~X, xs, k, x, p), j, H.Actor{y, None{}}), Tn.Tree.nat.add(~H.Actor<X>, Bare(~X, xs, k, x), j, H.Actor{y, None{}}), k, x, p, H.Answer.not_done{}, with.set(~X, xs, k, x, p, j, Some{H.Actor{y, None{}}}, ne))
    case H.Response{+g, H.Answer.lost{}}:
      put.same(~E, ~X, g, qs, Tn.Tree.nat.add(~H.Actor<X>, With(~X, xs, k, x, p), j, H.Actor.ended{w}), Tn.Tree.nat.add(~H.Actor<X>, Bare(~X, xs, k, x), j, H.Actor.ended{w}), k, x, p, H.Answer.lost{}, with.set(~X, xs, k, x, p, j, Some{H.Actor.ended{w}}, ne))

def collect.same(~E: Data, ~X: Data, a: Re.MA(X), m: Maybe<&2, H.Ports()>, +e: E, +ps: H.Ports(), +xs: S.Actors(X), +k: Nat, +x: X, +p: H.Pulse<X>, +j: Nat, publish: H.Ports() -> H.Pulse<X> -> H.Response<E>, ne: {Nat.is_eq(k, j) == False{} : Bool}) ->
  {H.Host.collect(~E, ~X, HA(~X, E, e, ps, xs, k, x, p), With(~X, xs, k, x, p), j, a, m, publish) == F.Response.waits(~E, ~X, H.Host.collect(~E, ~X, HB(~X, E, e, ps, xs, k, x), Bare(~X, xs, k, x), j, a, m, publish), k, x, p) : RE(E, X)}:
  match a m:
    case Some{H.Actor{+w, Some{H.Pulse.reply{+y, +b}}}} Some{+qs}:
      landed.same(~E, ~X, publish(qs)(H.Pulse.reply{y, b}), qs, xs, k, x, p, j, w, y, ne)
    case Some{H.Actor{+w, Some{H.Pulse.end{+y, +o}}}} Some{+qs}:
      reply.same(~E, ~X, publish(qs)(H.Pulse.end{y, o}), qs, Tn.Tree.nat.add(~H.Actor<X>, With(~X, xs, k, x, p), j, H.Actor.ended{w}), Tn.Tree.nat.add(~H.Actor<X>, Bare(~X, xs, k, x), j, H.Actor.ended{w}), k, x, p,
        with.set(~X, xs, k, x, p, j, Some{H.Actor.ended{w}}, ne))
    case None{} _:
      host.same(~E, ~X, e, ps, xs, k, x, p, H.Answer.unsupported{})
    case Some{H.Actor.ended{_}} _:
      host.same(~E, ~X, e, ps, xs, k, x, p, H.Answer.unsupported{})
    case Some{H.Actor{_, None{}}} _:
      host.same(~E, ~X, e, ps, xs, k, x, p, H.Answer.unsupported{})
    case Some{H.Actor{_, Some{H.Pulse.reply{_, _}}}} None{}:
      host.same(~E, ~X, e, ps, xs, k, x, p, H.Answer.unsupported{})
    case Some{H.Actor{_, Some{H.Pulse.end{_, _}}}} None{}:
      host.same(~E, ~X, e, ps, xs, k, x, p, H.Answer.unsupported{})

def record.same(~E: Data, ~X: Data, m: Maybe<&2, H.Launch<X>>, after: Maybe<&2, E>, +e: E, +ps: H.Ports(), +xs: S.Actors(X), +k: Nat, +x: X, +p: H.Pulse<X>, +j: Nat, +w: X, ne: {Nat.is_eq(k, j) == False{} : Bool}) ->
  {H.Host.record(~E, ~X, HA(~X, E, e, ps, xs, k, x, p), With(~X, xs, k, x, p), j, w, m, after) == F.Response.waits(~E, ~X, H.Host.record(~E, ~X, HB(~X, E, e, ps, xs, k, x), Bare(~X, xs, k, x), j, w, m, after), k, x, p) : RE(E, X)}:
  match m after:
    case None{} _:
      host.same(~E, ~X, e, ps, xs, k, x, p, H.Answer.unsupported{})
    case Some{H.Launch{+qs, +r}} Some{+g}:
      put.same(~E, ~X, g, qs, Tn.Tree.nat.add(~H.Actor<X>, With(~X, xs, k, x, p), j, H.Actor{w, Some{r}}), Tn.Tree.nat.add(~H.Actor<X>, Bare(~X, xs, k, x), j, H.Actor{w, Some{r}}), k, x, p, H.Answer.ok{},
        with.set(~X, xs, k, x, p, j, Some{H.Actor{w, Some{r}}}, ne))
    case Some{H.Launch{_, _}} None{}:
      host.same(~E, ~X, e, ps, xs, k, x, p, H.Answer.unsupported{})

def launch.same(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, a: Re.MA(X), m: Maybe<&2, E>, +e: E, +ps: H.Ports(), +xs: S.Actors(X), +k: Nat, +x: X, +p: H.Pulse<X>, +j: Nat, +i: H.Input, +drops: List<&2, H.Range>, ne: {Nat.is_eq(k, j) == False{} : Bool}) ->
  {H.Host.launch(~E, ~X, ~route, ~read, ~local, HA(~X, E, e, ps, xs, k, x, p), ps, With(~X, xs, k, x, p), j, a, m, i, drops, registry, change, drive) ==
    F.Response.waits(~E, ~X, H.Host.launch(~E, ~X, ~route, ~read, ~local, HB(~X, E, e, ps, xs, k, x), ps, Bare(~X, xs, k, x), j, a, m, i, drops, registry, change, drive), k, x, p) : RE(E, X)}:
  match a m:
    case None{} _:
      host.same(~E, ~X, e, ps, xs, k, x, p, H.Answer.unsupported{})
    case Some{H.Actor.ended{_}} _:
      host.same(~E, ~X, e, ps, xs, k, x, p, H.Answer.unsupported{})
    case Some{H.Actor{_, Some{_}}} _:
      host.same(~E, ~X, e, ps, xs, k, x, p, H.Answer.unsupported{})
    case Some{H.Actor{_, None{}}} None{}:
      host.same(~E, ~X, e, ps, xs, k, x, p, H.Answer.unsupported{})
    case Some{H.Actor{+w, None{}}} Some{+g}:
      %Equal.sym(M.MI(), H.InputImage.of(~E, ~X, ~route, ~read, ~local, g, With(~X, xs, k, x, p), i, j, ps, registry(g)), H.InputImage.of(~E, ~X, ~route, ~read, ~local, g, Bare(~X, xs, k, x), i, j, ps, registry(g)),
        input.same(~E, ~X, ~route, ~read, ~local, g, xs, k, x, p, i, j, ps, registry(g))) :
        {H.Host.record(~E, ~X, HA(~X, E, e, ps, xs, k, x, p), With(~X, xs, k, x, p), j, w, H.Port.launch(~X, j, S.port(ps, j), _, v => drive(g)(j)(H.Live{j, registry(g), ps})(v)(w)), change(g)(H.Change{Nil{}, drops})) ==
          F.Response.waits(~E, ~X, H.Host.launch(~E, ~X, ~route, ~read, ~local, HB(~X, E, e, ps, xs, k, x), ps, Bare(~X, xs, k, x), j, Some{H.Actor{w, None{}}}, Some{g}, i, drops, registry, change, drive), k, x, p) : RE(E, X)}
      record.same(~E, ~X, H.Port.launch(~X, j, S.port(ps, j), H.InputImage.of(~E, ~X, ~route, ~read, ~local, g, Bare(~X, xs, k, x), i, j, ps, registry(g)), v => drive(g)(j)(H.Live{j, registry(g), ps})(v)(w)), change(g)(H.Change{Nil{}, drops}), e, ps, xs, k, x, p, j, w, ne)

# the answer r and the rest of its host are the same for each result that waits in k
def Hidden(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +h: H.Host<E, X>, +k: Nat, +x: X, +q: H.Request) -> Type:
  Sigma<RE(E, X), r => @+p: H.Pulse<X> -> {H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, F.Host.waits(~E, ~X, h, k, x, p), q) == F.Response.waits(~E, ~X, r, k, x, p) : RE(E, X)}>

# the slot k itself cannot be launched
def step.own(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +e: E, +ps: H.Ports(), +xs: S.Actors(X), +k: Nat, +x: X, +p: H.Pulse<X>, +j: Nat, +keep: List<&2, H.Range>, +drops: List<&2, H.Range>, +i: H.Input, q: {k == j : Nat}) ->
  {H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, HA(~X, E, e, ps, xs, k, x, p), H.Request.step{j, H.Change{keep, drops}, i}) == F.Response.waits(~E, ~X, H.Response{HB(~X, E, e, ps, xs, k, x), H.Answer.unsupported{}}, k, x, p) : RE(E, X)}:
  %q : {H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, HA(~X, E, e, ps, xs, k, x, p), H.Request.step{_, H.Change{keep, drops}, i}) == F.Response.waits(~E, ~X, H.Response{HB(~X, E, e, ps, xs, k, x), H.Answer.unsupported{}}, k, x, p) : RE(E, X)}
  %Equal.sym(Re.MA(X), S.actor(~X, With(~X, xs, k, x, p), k), Some{H.Actor{x, Some{p}}}, Np.get.same(~H.Actor<X>, xs, k, H.Actor{x, Some{p}})) :
    {H.Host.launch(~E, ~X, ~route, ~read, ~local, HA(~X, E, e, ps, xs, k, x, p), ps, With(~X, xs, k, x, p), k, _, change(e)(H.Change{keep, Nil{}}), i, drops, registry, change, drive) ==
      F.Response.waits(~E, ~X, H.Response{HB(~X, E, e, ps, xs, k, x), H.Answer.unsupported{}}, k, x, p) : RE(E, X)}
  host.same(~E, ~X, e, ps, xs, k, x, p, H.Answer.unsupported{})

def step.hidden(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, b: Bool, +e: E, +ps: H.Ports(), +xs: S.Actors(X), +k: Nat, +x: X, +j: Nat, +keep: List<&2, H.Range>, +drops: List<&2, H.Range>, +i: H.Input, +eb: {Nat.is_eq(k, j) == b : Bool}) ->
  Hidden(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, H.Host{e, ps, xs}, k, x, H.Request.step{j, H.Change{keep, drops}, i}):
  match b:
    case True{}:
      (H.Response{HB(~X, E, e, ps, xs, k, x), H.Answer.unsupported{}}, +p => step.own(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, e, ps, xs, k, x, p, j, keep, drops, i, K.eq.nat(k, j, eb)))
    case False{}:
      (H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, HB(~X, E, e, ps, xs, k, x), H.Request.step{j, H.Change{keep, drops}, i}), +p =>
        (%Equal.sym(Re.MA(X), S.actor(~X, With(~X, xs, k, x, p), j), S.actor(~X, Bare(~X, xs, k, x), j), with.get(~X, xs, k, x, p, j, eb)) :
          {H.Host.launch(~E, ~X, ~route, ~read, ~local, HA(~X, E, e, ps, xs, k, x, p), ps, With(~X, xs, k, x, p), j, _, change(e)(H.Change{keep, Nil{}}), i, drops, registry, change, drive) ==
            F.Response.waits(~E, ~X, H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, HB(~X, E, e, ps, xs, k, x), H.Request.step{j, H.Change{keep, drops}, i}), k, x, p) : RE(E, X)};
          launch.same(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.actor(~X, Bare(~X, xs, k, x), j), change(e)(H.Change{keep, Nil{}}), e, ps, xs, k, x, p, j, i, drops, eb)))

def collect.hidden(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +e: E, +ps: H.Ports(), +xs: S.Actors(X), +k: Nat, +x: X, +j: Nat, +ne: {Nat.is_eq(k, j) == False{} : Bool}) -> Hidden(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, H.Host{e, ps, xs}, k, x, H.Request.collect{j}):
  (H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, HB(~X, E, e, ps, xs, k, x), H.Request.collect{j}), +p =>
    (%Equal.sym(Re.MA(X), S.actor(~X, With(~X, xs, k, x, p), j), S.actor(~X, Bare(~X, xs, k, x), j), with.get(~X, xs, k, x, p, j, ne)) :
      {H.Host.collect(~E, ~X, HA(~X, E, e, ps, xs, k, x, p), With(~X, xs, k, x, p), j, _, H.Ports.stop(ps, j), publish(e)(j)) == F.Response.waits(~E, ~X, H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, HB(~X, E, e, ps, xs, k, x), H.Request.collect{j}), k, x, p) : RE(E, X)};
      collect.same(~E, ~X, S.actor(~X, Bare(~X, xs, k, x), j), H.Ports.stop(ps, j), e, ps, xs, k, x, p, j, publish(e)(j), ne)))

def other.hidden(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +e: E, +ps: H.Ports(), +xs: S.Actors(X), +k: Nat, +x: X, +q: H.Request, s: @+ys: S.Actors(X) -> {H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, H.Host{e, ps, ys}, q) == H.Host.reply(~E, ~X, ps, ys, external(e)(q)) : RE(E, X)}) -> Hidden(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, H.Host{e, ps, xs}, k, x, q):
  (H.Host.reply(~E, ~X, ps, Bare(~X, xs, k, x), external(e)(q)), +p =>
    Equal.trans(RE(E, X), H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, HA(~X, E, e, ps, xs, k, x, p), q), H.Host.reply(~E, ~X, ps, With(~X, xs, k, x, p), external(e)(q)), F.Response.waits(~E, ~X, H.Host.reply(~E, ~X, ps, Bare(~X, xs, k, x), external(e)(q)), k, x, p),
      s(With(~X, xs, k, x, p)), reply.same(~E, ~X, external(e)(q), ps, With(~X, xs, k, x, p), Bare(~X, xs, k, x), k, x, p, with.bare(~X, xs, k, x, p))))

def host.hidden(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, q: H.Request, +e: E, +ps: H.Ports(), +xs: S.Actors(X), +k: Nat, +x: X, +pins: List<&2, H.Pin>, +runs: {S.port(ps, k) == Some{H.Port.running{pins}} : S.MP()}, nc: {S.Request.is_collect(q, k) == False{} : Bool}) ->
  Hidden(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, H.Host{e, ps, xs}, k, x, q):
  match q:
    case H.Request.initial{}:
      other.hidden(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, e, ps, xs, k, x, H.Request.initial{}, +ys => {==})
    case H.Request.links{+l}:
      other.hidden(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, e, ps, xs, k, x, H.Request.links{l}, +ys => {==})
    case H.Request.decision{+l, +w}:
      other.hidden(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, e, ps, xs, k, x, H.Request.decision{l, w}, +ys => {==})
    case H.Request.restore{+j}:
      other.hidden(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, e, ps, xs, k, x, H.Request.restore{j}, +ys => {==})
    case H.Request.start{+j}:
      (H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, HB(~X, E, e, ps, xs, k, x), H.Request.start{j}), +p => start.same(~E, ~X, S.port(ps, j), start(e)(j), e, ps, xs, k, x, p, j, pins, {==}, runs))
    case H.Request.step{+j, H.Change{+keep, +drops}, +i}:
      step.hidden(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, Nat.is_eq(k, j), e, ps, xs, k, x, j, keep, drops, i, {==})
    case H.Request.collect{+j}:
      collect.hidden(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, e, ps, xs, k, x, j, Po.ne.flip(j, k, nc))
    case H.Request.change{+c}:
      (H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, HB(~X, E, e, ps, xs, k, x), H.Request.change{c}), +p => change.same(~E, ~X, change(e)(c), e, ps, xs, k, x, p))
    case H.Request.stop{+j}:
      (H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, HB(~X, E, e, ps, xs, k, x), H.Request.stop{j}), +p => stop.same(~E, ~X, S.port(ps, j), e, ps, xs, k, x, p, j, pins, {==}, runs))
    case H.Request.ask{+r}:
      (H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, HB(~X, E, e, ps, xs, k, x), H.Request.ask{r}), +p => expose.same(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, H.Range.lookup(r, registry(e)), e, ps, xs, k, x, p,
        owner => a => n => H.Host.read(~X, With(~X, xs, k, x, p), read, local(e), owner, a, n), owner => a => n => H.Host.read(~X, Bare(~X, xs, k, x), read, local(e), owner, a, n),
        +o => +a => +n => read.same(~E, ~X, ~read, ~local, e, xs, k, x, p, o, a, n)))

# LEMMA 3b: a request that is not the collect of k gives the same answer for each result that waits in the running slot k, and it does the same to the rest
def result.is_hidden(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, h: H.Host<E, X>, +k: Nat, +x: X, +q: H.Request, +pins: List<&2, H.Pin>, +runs: {S.port(S.Host.ports(E, X, h), k) == Some{H.Port.running{pins}} : S.MP()}, nc: {S.Request.is_collect(q, k) == False{} : Bool}) -> Hidden(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, k, x, q):
  match h:
    case H.Host{+e, +ps, +xs}:
      host.hidden(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, q, e, ps, xs, k, x, pins, runs, nc)
