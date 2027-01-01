# What the session knows of its table holds in a run
# ==================================================

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/tree_nat.bend as Tn
import ../../../shared/target.bend as T
import ../../../shared/reach.bend as R
import ../../../shared/outcome.bend as Oc
import ../host.bend as H
import ./host.bend as S
import ./facts.bend as F
import ./moves.bend as M
import ./ports.bend as Po

def RR(-E: Data, -X: Data) -> Data:
  H.Response<H.Host<E, X>>

def RP(-E: Data, -X: Data, r: RR(E, X)) -> H.Ports():
  S.Host.ports(E, X, S.Response.host(H.Host<E, X>, r))

def RA(-E: Data, -X: Data, r: RR(E, X)) -> S.Actors(X):
  S.Host.actors(E, X, S.Response.host(H.Host<E, X>, r))

def RE(-E: Data, -X: Data, r: RR(E, X)) -> E:
  S.Host.env(E, X, S.Response.host(H.Host<E, X>, r))

def change.fine(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Fine: E -> Data, ~holds: F.Table.keeps(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), +e: E, +g: E, fine: Fine(e), c: S.Ex(H.Change, d => {change(e)(d) == Some{g} : Maybe<&2, E>})) -> Fine(g):
  (+d, by) = c
  holds(e)(g)(S.Moved.change{d, by})(fine)

def env.fine(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Fine: E -> Data, ~holds: F.Table.keeps(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), +e: E, +g: E, fine: Fine(e), mv: S.Ex(S.Moved<E, X, change, publish, ask, external, e, g>, m => {S.Moved.is_publish(E, X, registry, change, route, read, local, start, drive, publish, ask, external, e, g, m) == False{} : Bool})) -> Fine(g):
  (+m, _) = mv
  holds(e)(g)(m)(fine)

def move.fine(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Fine: E -> Data, ~holds: F.Table.keeps(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), +e: E, +ps: H.Ports(), +xs: S.Actors(X), +q: H.Request, -r: RR(E, X), m: S.Move<E, X, registry, change, route, read, local, start, drive, publish, ask, external, as => i => S.actor(~X, as, i), as => i => b => Tn.Tree.nat.add(~H.Actor<X>, as, i, b), as => ps => S.Viewed(~X, as, ps), as => i => b => p => l => S.Actors.settle(~X, as, i, b, p, l), as => i => S.Actors.end(~X, as, i), e, ps, xs, q, r>, fine: Fine(e)) ->
  Fine(RE(E, X, r)):
  match m:
    case S.Move.none{+an, _, er}:
      %Equal.sym(RR(E, X), r, H.Response{H.Host{e, ps, xs}, an}, er) : Fine(RE(E, X, _))
      fine
    case S.Move.env{_, +g, +an, +mv, er}:
      %Equal.sym(RR(E, X), r, H.Response{H.Host{g, ps, xs}, an}, er) : Fine(RE(E, X, _))
      env.fine(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~holds, e, g, fine, mv)
    case S.Move.open{_, +j, +y, +got, +no, er}:
      %Equal.sym(RR(E, X), r, H.Response{H.Host{e, Tn.Tree.nat.add(~H.Port, ps, j, H.Port.idle{0n}), Tn.Tree.nat.add(~H.Actor<X>, xs, j, H.Actor{y, None{}})}, H.Answer.ok{}}, er) : Fine(RE(E, X, _))
      fine
    case S.Move.lost{_, +j, +no, er}:
      %Equal.sym(RR(E, X), r, H.Response{H.Host{e, Tn.Tree.nat.add(~H.Port, ps, j, H.Port.idle{0n}), xs}, H.Answer.lost{}}, er) : Fine(RE(E, X, _))
      fine
    case S.Move.launch{+j, +c, +i, +qe, +e1, +e2, +x, +z, +w, +ib, +ys, +qs, +m1, +m2, +idle, +cur, +bound, +seen, +ran, er}:
      %Equal.sym(RR(E, X), r, H.Response{H.Host{e2, Po.Run(qs, j, ys), Tn.Tree.nat.add(~H.Actor<X>, xs, j, H.Actor{x, Some{z}})}, H.Answer.ok{}}, er) : Fine(RE(E, X, _))
      change.fine(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~holds, e1, e2, change.fine(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~holds, e, e1, fine, m1), m2)
    case S.Move.collect{_, +j, +qe, +x, +z, +ys, +qs, +g, +an, +cur, +runs, +freed, +by, er}:
      %Equal.sym(RR(E, X), r, H.Response{H.Host{g, qs, S.Actors.settle(~X, xs, j, x, z, S.Answer.is_lost(an))}, an}, er) : Fine(RE(E, X, _))
      holds(e)(g)(S.Moved.publish{j, qs, z, an, by})(fine)
    case S.Move.stop{_, +j, +qe, +idle, +free, er}:
      %Equal.sym(RR(E, X), r, H.Response{H.Host{e, ps, S.Actors.end(~X, xs, j)}, H.Answer.ok{}}, er) : Fine(RE(E, X, _))
      fine

def step.fine(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Fine: E -> Data, ~holds: F.Table.keeps(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), h: H.Host<E, X>, +q: H.Request, fine: Fine(S.Host.env(E, X, h))) ->
  Fine(RE(E, X, H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q))):
  match h:
    case H.Host{+e, +ps, +xs}:
      move.fine(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~holds, e, ps, xs, q, H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, H.Host{e, ps, xs}, q), M.moves(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, e, ps, xs, q), fine)

# LEMMA: what the session knows of its table holds at each state of a run
def host.fine(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, ~Fine: E -> Data, ~holds: F.Table.keeps(E, X, registry, change, route, read, local, start, drive, publish, ask, external, Fine), +e0: E, qs: List<&2, H.Request>, fine: Fine(e0)) -> Fine(S.Host.env(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs))):
  match qs:
    case Nil{}:
      fine
    case Con{+q, +before}:
      step.fine(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~holds, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), before), q, host.fine(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, ~Fine, ~holds, e0, before, fine))
