# Each machine of a run is Sized
# ==============================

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
import ./fine.bend as Fi
import ./results.bend as Re

def sized.set(~X: Data, ~Sized: X -> Data, b: Bool, +xs: S.Actors(X), +j: Nat, +k: Nat, +y: Re.MA(X), eb: {Nat.is_eq(j, k) == b : Bool}, new: F.Actor.sized(~X, ~Sized, y), old: F.Actor.sized(~X, ~Sized, S.actor(~X, xs, k))) ->
  F.Actor.sized(~X, ~Sized, S.actor(~X, Tn.Tree.nat.set(~Re.MA(X), ~None{}, xs, j, y), k)):
  match b:
    case True{}:
      %K.eq.nat(j, k, eb) : F.Actor.sized(~X, ~Sized, S.actor(~X, Tn.Tree.nat.set(~Re.MA(X), ~None{}, xs, j, y), _))
      %Equal.sym(Re.MA(X), S.actor(~X, Tn.Tree.nat.set(~Re.MA(X), ~None{}, xs, j, y), j), y, Np.nat.same(~Re.MA(X), ~None{}, xs, j, y)) : F.Actor.sized(~X, ~Sized, _)
      new
    case False{}:
      %Equal.sym(Re.MA(X), S.actor(~X, Tn.Tree.nat.set(~Re.MA(X), ~None{}, xs, j, y), k), S.actor(~X, xs, k), Np.nat.other(~Re.MA(X), ~None{}, xs, j, k, y, eb)) : F.Actor.sized(~X, ~Sized, _)
      old

# the machine that a slot goes on from
def sized.idle(~X: Data, ~Sized: X -> Data, -a: Re.MA(X), +x: X, e: {a == Some{H.Actor{x, None{}}} : Re.MA(X)}, h: F.Actor.sized(~X, ~Sized, a)) -> Sized(x):
  (%e : F.Actor.sized(~X, ~Sized, _); h : F.Actor.sized(~X, ~Sized, Some{H.Actor{x, None{}}}))

def sized.launched(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Sized: X -> Data, ~keeps: F.Drive.sized(E, X, drive, Sized), p: H.Pulse<X>, +e: E, +k: Nat, +t: H.Regions(), +ps: H.Ports(), +w: Bool, +x: X, +i: T.Bytes(), ran: {Some{p} == drive(e)(k)(H.Live{k, t, ps})(w)(x)(i) : Maybe<&2, H.Pulse<X>>}, +h: Sized(x)) ->
  F.Actor.sized(~X, ~Sized, Some{H.Actor{x, Some{p}}}):
  match p:
    case H.Pulse.reply{+y, +q}:
      (h, keeps(e)(k)(t)(ps)(w)(x)(i)(y)(q)(h)(Equal.sym(Maybe<&2, H.Pulse<X>>, Some{H.Pulse.reply{y, q}}, drive(e)(k)(H.Live{k, t, ps})(w)(x)(i), ran)))
    case H.Pulse.end{_, _}:
      h

def sized.settle(~X: Data, ~Sized: X -> Data, p: H.Pulse<X>, lost: Bool, +xs: S.Actors(X), +j: Nat, +k: Nat, +x: X, new: F.Actor.sized(~X, ~Sized, Some{H.Actor{x, Some{p}}}), old: F.Actor.sized(~X, ~Sized, S.actor(~X, xs, k))) ->
  F.Actor.sized(~X, ~Sized, S.actor(~X, S.Actors.settle(~X, xs, j, x, p, lost), k)):
  match p lost:
    case H.Pulse.reply{+y, _} True{}:
      sized.set(~X, ~Sized, Nat.is_eq(j, k), xs, j, k, Some{H.Actor.ended{x}}, {==}, K.p2.fst(Sized(x), Sized(y), new), old)
    case H.Pulse.reply{+y, _} False{}:
      sized.set(~X, ~Sized, Nat.is_eq(j, k), xs, j, k, Some{H.Actor{y, None{}}}, {==}, K.p2.snd(Sized(x), Sized(y), new), old)
    case H.Pulse.end{_, _} _:
      sized.set(~X, ~Sized, Nat.is_eq(j, k), xs, j, k, Some{H.Actor.ended{x}}, {==}, new, old)

def AS(~X: Data, ~Sized: X -> Data, -E: Data, h: H.Host<E, X>, k: Nat) -> Data:
  F.Actor.sized(~X, ~Sized, S.actor(~X, S.Host.actors(E, X, h), k))

# all: each actor before the request
def move.sized(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Sized: X -> Data, ~Fine: E -> Data, ~from: F.Start.sized(E, X, start, Sized, Fine), ~keeps: F.Drive.sized(E, X, drive, Sized), +e: E, +ps: H.Ports(), +xs: S.Actors(X), +q: H.Request, -r: H.Response<H.Host<E, X>>, m: S.Move<E, X, registry, change, route, read, local, start, drive, publish, ask, external, as => i => S.actor(~X, as, i), as => i => b => Tn.Tree.nat.add(~H.Actor<X>, as, i, b), as => ps => S.Viewed(~X, as, ps), as => i => b => p => l => S.Actors.settle(~X, as, i, b, p, l), as => i => S.Actors.end(~X, as, i), e, ps, xs, q, r>, +k: Nat, fine: Fine(e),
  all: @+j: Nat -> F.Actor.sized(~X, ~Sized, S.actor(~X, xs, j)), old: F.Actor.sized(~X, ~Sized, S.actor(~X, xs, k))) -> AS(~X, ~Sized, E, S.Response.host(H.Host<E, X>, r), k):
  match m:
    case S.Move.none{+a, _, er}:
      %Equal.sym(H.Response<H.Host<E, X>>, r, H.Response{H.Host{e, ps, xs}, a}, er) : AS(~X, ~Sized, E, S.Response.host(H.Host<E, X>, _), k)
      old
    case S.Move.env{_, +g, +a, _, er}:
      %Equal.sym(H.Response<H.Host<E, X>>, r, H.Response{H.Host{g, ps, xs}, a}, er) : AS(~X, ~Sized, E, S.Response.host(H.Host<E, X>, _), k)
      old
    case S.Move.open{_, +j, +y, +got, _, er}:
      %Equal.sym(H.Response<H.Host<E, X>>, r, H.Response{H.Host{e, Tn.Tree.nat.add(~H.Port, ps, j, H.Port.idle{0n}), Tn.Tree.nat.add(~H.Actor<X>, xs, j, H.Actor{y, None{}})}, H.Answer.ok{}}, er) : AS(~X, ~Sized, E, S.Response.host(H.Host<E, X>, _), k)
      sized.set(~X, ~Sized, Nat.is_eq(j, k), xs, j, k, Some{H.Actor{y, None{}}}, {==}, from(e)(j)(y)(fine)(got), old)
    case S.Move.lost{_, +j, _, er}:
      %Equal.sym(H.Response<H.Host<E, X>>, r, H.Response{H.Host{e, Tn.Tree.nat.add(~H.Port, ps, j, H.Port.idle{0n}), xs}, H.Answer.lost{}}, er) : AS(~X, ~Sized, E, S.Response.host(H.Host<E, X>, _), k)
      old
    case S.Move.launch{+j, _, _, _, +e1, +e2, +y, +z, +w, +bs, +ys, +qs, _, _, _, cur, _, _, ran, er}:
      %Equal.sym(H.Response<H.Host<E, X>>, r, H.Response{H.Host{e2, Po.Run(qs, j, ys), Tn.Tree.nat.add(~H.Actor<X>, xs, j, H.Actor{y, Some{z}})}, H.Answer.ok{}}, er) : AS(~X, ~Sized, E, S.Response.host(H.Host<E, X>, _), k)
      sized.set(~X, ~Sized, Nat.is_eq(j, k), xs, j, k, Some{H.Actor{y, Some{z}}}, {==},
        sized.launched(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Sized, ~keeps, z, e1, j, registry(e1), ps, w, y, bs, ran, sized.idle(~X, ~Sized, S.actor(~X, xs, j), y, cur, all(j))), old)
    case S.Move.collect{_, +j, _, +y, +z, +ys, +qs, +g, +a, cur, _, _, _, er}:
      %Equal.sym(H.Response<H.Host<E, X>>, r, H.Response{H.Host{g, qs, S.Actors.settle(~X, xs, j, y, z, S.Answer.is_lost(a))}, a}, er) : AS(~X, ~Sized, E, S.Response.host(H.Host<E, X>, _), k)
      sized.settle(~X, ~Sized, z, S.Answer.is_lost(a), xs, j, k, y, (%cur : F.Actor.sized(~X, ~Sized, _); all(j)), old)
    case S.Move.stop{_, +j, _, _, _, er}:
      %Equal.sym(H.Response<H.Host<E, X>>, r, H.Response{H.Host{e, ps, S.Actors.end(~X, xs, j)}, H.Answer.ok{}}, er) : AS(~X, ~Sized, E, S.Response.host(H.Host<E, X>, _), k)
      sized.set(~X, ~Sized, Nat.is_eq(j, k), xs, j, k, None{}, {==}, Unit{}, old)

def step.sized(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Sized: X -> Data, ~Fine: E -> Data, ~from: F.Start.sized(E, X, start, Sized, Fine), ~keeps: F.Drive.sized(E, X, drive, Sized), h: H.Host<E, X>, +q: H.Request, +k: Nat, fine: Fine(S.Host.env(E, X, h)),
  all: @+j: Nat -> AS(~X, ~Sized, E, h, j), old: AS(~X, ~Sized, E, h, k)) -> AS(~X, ~Sized, E, S.Host.step(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q), k):
  match h:
    case H.Host{+e, +ps, +xs}:
      move.sized(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Sized, ~Fine, ~from, ~keeps, e, ps, xs, q, H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, H.Host{e, ps, xs}, q), M.moves(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, e, ps, xs, q), k, fine, all, old)

def none.sized(~X: Data, ~Sized: X -> Data, k: Nat) -> F.Actor.sized(~X, ~Sized, S.actor(~X, Tr.Tree.none{}, k)):
  match k:
    case 0n:
      Unit{}
    case 1n+_:
      Unit{}

# LEMMA: at the start and after each request, each machine of the host is Sized
def host.sized(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Sized: X -> Data, ~Fine: E -> Data, ~from: F.Start.sized(E, X, start, Sized, Fine), ~keeps: F.Drive.sized(E, X, drive, Sized), ~holds: F.Table.keeps(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), +e0: E, +fine: Fine(e0), qs: List<&2, H.Request>, +k: Nat) -> AS(~X, ~Sized, E, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs), k):
  match qs:
    case Nil{}:
      none.sized(~X, ~Sized, k)
    case Con{+q, +before}:
      step.sized(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Sized, ~Fine, ~from, ~keeps, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), before), q, k, Fi.host.fine(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~holds, e0, before, fine), +j => host.sized(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Sized, ~Fine, ~from, ~keeps, ~holds, e0, fine, before, j), host.sized(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Sized, ~Fine, ~from, ~keeps, ~holds, e0, fine, before, k))
