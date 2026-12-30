# A result waits until its collect, and no wrong end is left behind
# =================================================================

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/tree_nat.bend as Tn
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bools.bend as Bo
import ../../../../Shared/proofs/tree_nat.bend as Np
import ../../../shared/target.bend as T
import ../../../shared/reach.bend as R
import ../../../shared/outcome.bend as Oc
import ../host.bend as H
import ./host.bend as S
import ./facts.bend as F
import ./moves.bend as M
import ./ports.bend as Po

def MA(-X: Data) -> Data:
  Maybe<&2, H.Actor<X>>

# the slot k runs with the views pins, and its result p waits
def Waits(~X: Data, -E: Data, h: H.Host<E, X>, +k: Nat, +x: X, +p: H.Pulse<X>, +pins: List<&2, H.Pin>) -> Data:
  match h:
    case H.Host{_, ps, xs}:
      K.P2({S.actor(~X, xs, k) == Some{H.Actor{x, Some{p}}} : MA(X)}, {S.port(ps, k) == Some{H.Port.running{pins}} : S.MP()})

def runs.none(-G: Data, -p: S.MP(), -pins: List<&2, H.Pin>, a: {p == Some{H.Port.running{pins}} : S.MP()}, b: {p == None{} : S.MP()}) -> G:
  K.none.some(H.Port, G, H.Port.running{pins}, Equal.trans(S.MP(), None{}, p, Some{H.Port.running{pins}}, Equal.sym(S.MP(), p, None{}, b), a))

def runs.idle(-G: Data, -p: S.MP(), -pins: List<&2, H.Pin>, -c: Nat, a: {p == Some{H.Port.running{pins}} : S.MP()}, b: {p == Some{H.Port.idle{c}} : S.MP()}) -> G:
  K.ft(G, (%Equal.trans(S.MP(), Some{H.Port.running{pins}}, p, Some{H.Port.idle{c}}, Equal.sym(S.MP(), p, Some{H.Port.running{pins}}, a), b) : {True{} == H.Port.busy(_) : Bool}; {==}))

# Another slot
# ------------

def port.other(+ps: H.Ports(), +j: Nat, +k: Nat, +q: H.Port, -p: S.MP(), ne: {Nat.is_eq(j, k) == False{} : Bool}, h: {S.port(ps, k) == p : S.MP()}) -> {S.port(Tn.Tree.nat.add(~H.Port, ps, j, q), k) == p : S.MP()}:
  Equal.trans(S.MP(), S.port(Tn.Tree.nat.add(~H.Port, ps, j, q), k), S.port(ps, k), p, Np.get.other(~H.Port, ps, j, k, q, ne), h)

def actor.other(~X: Data, +xs: S.Actors(X), +j: Nat, +k: Nat, +y: MA(X), -a: MA(X), ne: {Nat.is_eq(j, k) == False{} : Bool}, h: {S.actor(~X, xs, k) == a : MA(X)}) ->
  {S.actor(~X, Tn.Tree.nat.set(~MA(X), ~None{}, xs, j, y), k) == a : MA(X)}:
  Equal.trans(MA(X), S.actor(~X, Tn.Tree.nat.set(~MA(X), ~None{}, xs, j, y), k), S.actor(~X, xs, k), a, Np.nat.other(~MA(X), ~None{}, xs, j, k, y, ne), h)

# two slots with different ports are two slots
def apart(b: Bool, +ps: H.Ports(), +j: Nat, +k: Nat, eb: {Nat.is_eq(j, k) == b : Bool}, no: {S.port(ps, k) == S.port(ps, j) : S.MP()} -> Empty) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, no((%K.eq.nat(j, k, eb) : {S.port(ps, _) == S.port(ps, j) : S.MP()}; {==})))
    case False{}:
      {==}

def apart.none(+ps: H.Ports(), +j: Nat, +k: Nat, -pins: List<&2, H.Pin>, r: {S.port(ps, k) == Some{H.Port.running{pins}} : S.MP()}, n: {S.port(ps, j) == None{} : S.MP()}) -> {Nat.is_eq(j, k) == False{} : Bool}:
  apart(Nat.is_eq(j, k), ps, j, k, {==}, e => runs.none(Empty, S.port(ps, k), pins, r, Equal.trans(S.MP(), S.port(ps, k), S.port(ps, j), None{}, e, n)))

def apart.idle(+ps: H.Ports(), +j: Nat, +k: Nat, -pins: List<&2, H.Pin>, -c: Nat, r: {S.port(ps, k) == Some{H.Port.running{pins}} : S.MP()}, n: {S.port(ps, j) == Some{H.Port.idle{c}} : S.MP()}) -> {Nat.is_eq(j, k) == False{} : Bool}:
  apart(Nat.is_eq(j, k), ps, j, k, {==}, e => runs.idle(Empty, S.port(ps, k), pins, c, r, Equal.trans(S.MP(), S.port(ps, k), S.port(ps, j), Some{H.Port.idle{c}}, e, n)))

# A port that runs stays as it is
# -------------------------------

def raised.runs(p: S.MP(), q: S.MP(), +n: Nat, +pins: List<&2, H.Pin>, h: Po.Raised(p, q, n), r: {p == Some{H.Port.running{pins}} : S.MP()}) -> {q == Some{H.Port.running{pins}} : S.MP()}:
  match p q:
    case Some{H.Port.running{+a}} Some{H.Port.running{+b}}:
      %K.p2.fst({a == b : List<&2, H.Pin>}, {n == 0n : Nat}, h) : {Some{H.Port.running{_}} == Some{H.Port.running{pins}} : S.MP()}
      r
    case Some{H.Port.running{+a}} Some{H.Port.idle{+d}}:
      Empty.absurd({Some{H.Port.idle{d}} == Some{H.Port.running{pins}} : S.MP()}, h)
    case Some{H.Port.running{+a}} None{}:
      Empty.absurd({None{} == Some{H.Port.running{pins}} : S.MP()}, h)
    case Some{H.Port.idle{+c}} +q0:
      runs.idle({q0 == Some{H.Port.running{pins}} : S.MP()}, Some{H.Port.idle{c}}, pins, c, r, {==})
    case None{} +q0:
      runs.none({q0 == Some{H.Port.running{pins}} : S.MP()}, None{}, pins, r, {==})

def bound.runs(+t: H.Regions(), +j: Nat, +ps: H.Ports(), +qs: H.Ports(), +ys: List<&2, H.Pin>, +k: Nat, +pins: List<&2, H.Pin>, b: S.Bound(t, j, ps, ys, qs), r: {S.port(ps, k) == Some{H.Port.running{pins}} : S.MP()}) -> {S.port(qs, k) == Some{H.Port.running{pins}} : S.MP()}:
  raised.runs(S.port(ps, k), S.port(qs, k), F.Pins.readers(ys, k), pins, Po.bound.port(ys, t, j, ps, qs, k, b), r)

def freed.runs(ys: List<&2, H.Pin>, +ps: H.Ports(), +qs: H.Ports(), +k: Nat, +pins: List<&2, H.Pin>, f: S.Freed(ys, ps, qs), +r: {S.port(ps, k) == Some{H.Port.running{pins}} : S.MP()}) -> {S.port(qs, k) == Some{H.Port.running{pins}} : S.MP()}:
  match ys:
    case Nil{}:
      %f : {S.port(_, k) == Some{H.Port.running{pins}} : S.MP()}
      r
    case Con{H.Pin{+j, +a, +n, False{}}, +rest}:
      freed.runs(rest, ps, qs, k, pins, f, r)
    case Con{H.Pin{+j, +a, +n, True{}}, +rest}:
      (+c, (+e, g)) = f
      freed.runs(rest, Tn.Tree.nat.add(~H.Port, ps, j, H.Port.idle{c}), qs, k, pins, g, port.other(ps, j, k, H.Port.idle{c}, Some{H.Port.running{pins}}, apart.idle(ps, j, k, pins, 1n+c, r, e), r))

# One request
# -----------

def not.this(+j: Nat, +k: Nat, -q: H.Request, qe: {q == H.Request.collect{j} : H.Request}, h: {S.Request.is_collect(q, k) == False{} : Bool}) -> {Nat.is_eq(j, k) == False{} : Bool}:
  %qe : {S.Request.is_collect(_, k) == False{} : Bool}
  h

def settle.other(~X: Data, p: H.Pulse<X>, +xs: S.Actors(X), +j: Nat, +k: Nat, +x: X, -a: MA(X), ne: {Nat.is_eq(j, k) == False{} : Bool}, h: {S.actor(~X, xs, k) == a : MA(X)}) -> {S.actor(~X, S.Actors.settle(~X, xs, j, x, p), k) == a : MA(X)}:
  match p:
    case H.Pulse.reply{+y, _}:
      actor.other(~X, xs, j, k, Some{H.Actor{y, None{}}}, a, ne, h)
    case H.Pulse.end{_, _}:
      actor.other(~X, xs, j, k, Some{H.Actor.ended{x}}, a, ne, h)

def move.waits(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> H.Pulse<X>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +e: E, +ps: H.Ports(), +xs: S.Actors(X), +q: H.Request, -r: H.Response<H.Host<E, X>>, m: S.Move<E, X, registry, change, route, read, local, start, drive, publish, ask, external, e, ps, xs, q, r>, +k: Nat, +x: X, +p: H.Pulse<X>, +pins: List<&2, H.Pin>,
  nc: {S.Request.is_collect(q, k) == False{} : Bool}, h: Waits(~X, E, H.Host{e, ps, xs}, k, x, p, pins)) -> Waits(~X, E, S.Response.host(H.Host<E, X>, r), k, x, p, pins):
  match m:
    case S.Move.none{+a, _, er}:
      %Equal.sym(H.Response<H.Host<E, X>>, r, H.Response{H.Host{e, ps, xs}, a}, er) : Waits(~X, E, S.Response.host(H.Host<E, X>, _), k, x, p, pins)
      h
    case S.Move.env{_, +g, +a, _, er}:
      %Equal.sym(H.Response<H.Host<E, X>>, r, H.Response{H.Host{g, ps, xs}, a}, er) : Waits(~X, E, S.Response.host(H.Host<E, X>, _), k, x, p, pins)
      h
    case S.Move.open{_, +j, +y, _, +no, er}:
      (wa, +wp) = h
      %Equal.sym(H.Response<H.Host<E, X>>, r, H.Response{H.Host{e, Tn.Tree.nat.add(~H.Port, ps, j, H.Port.idle{0n}), Tn.Tree.nat.add(~H.Actor<X>, xs, j, H.Actor{y, None{}})}, H.Answer.ok{}}, er) : Waits(~X, E, S.Response.host(H.Host<E, X>, _), k, x, p, pins)
      +ne = apart.none(ps, j, k, pins, wp, no)
      (actor.other(~X, xs, j, k, Some{H.Actor{y, None{}}}, Some{H.Actor{x, Some{p}}}, ne, wa), port.other(ps, j, k, H.Port.idle{0n}, Some{H.Port.running{pins}}, ne, wp))
    case S.Move.lost{_, +j, +no, er}:
      (wa, +wp) = h
      %Equal.sym(H.Response<H.Host<E, X>>, r, H.Response{H.Host{e, Tn.Tree.nat.add(~H.Port, ps, j, H.Port.idle{0n}), xs}, H.Answer.lost{}}, er) : Waits(~X, E, S.Response.host(H.Host<E, X>, _), k, x, p, pins)
      (wa, port.other(ps, j, k, H.Port.idle{0n}, Some{H.Port.running{pins}}, apart.none(ps, j, k, pins, wp, no), wp))
    case S.Move.launch{+j, _, _, _, +e1, +e2, +y, +z, _, _, +ys, +qs, _, _, +idle, _, +bound, _, _, _, er}:
      (wa, +wp) = h
      %Equal.sym(H.Response<H.Host<E, X>>, r, H.Response{H.Host{e2, Po.Run(qs, j, ys), Tn.Tree.nat.add(~H.Actor<X>, xs, j, H.Actor{y, Some{z}})}, H.Answer.ok{}}, er) : Waits(~X, E, S.Response.host(H.Host<E, X>, _), k, x, p, pins)
      +ne = apart.idle(ps, j, k, pins, 0n, wp, idle)
      (actor.other(~X, xs, j, k, Some{H.Actor{y, Some{z}}}, Some{H.Actor{x, Some{p}}}, ne, wa),
        port.other(qs, j, k, H.Port.running{ys}, Some{H.Port.running{pins}}, ne, bound.runs(registry(e1), j, ps, qs, ys, k, pins, bound, wp)))
    case S.Move.collect{_, +j, qe, +y, +z, +ys, +qs, +g, +a, _, _, freed, _, er}:
      (wa, +wp) = h
      %Equal.sym(H.Response<H.Host<E, X>>, r, H.Response{H.Host{g, qs, S.Actors.settle(~X, xs, j, y, z)}, a}, er) : Waits(~X, E, S.Response.host(H.Host<E, X>, _), k, x, p, pins)
      +ne = not.this(j, k, q, qe, nc)
      (settle.other(~X, z, xs, j, k, y, Some{H.Actor{x, Some{p}}}, ne, wa),
        freed.runs(ys, Tn.Tree.nat.add(~H.Port, ps, j, H.Port.idle{0n}), qs, k, pins, freed, port.other(ps, j, k, H.Port.idle{0n}, Some{H.Port.running{pins}}, ne, wp)))
    case S.Move.stop{_, +j, _, +idle, _, er}:
      (wa, +wp) = h
      %Equal.sym(H.Response<H.Host<E, X>>, r, H.Response{H.Host{e, ps, S.Actors.end(~X, xs, j)}, H.Answer.ok{}}, er) : Waits(~X, E, S.Response.host(H.Host<E, X>, _), k, x, p, pins)
      (actor.other(~X, xs, j, k, None{}, Some{H.Actor{x, Some{p}}}, apart.idle(ps, j, k, pins, 0n, wp, idle), wa), wp)

def step.waits(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> H.Pulse<X>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, h: H.Host<E, X>, +q: H.Request, +k: Nat, +x: X, +p: H.Pulse<X>, +pins: List<&2, H.Pin>, nc: {S.Request.is_collect(q, k) == False{} : Bool}, w: Waits(~X, E, h, k, x, p, pins)) ->
  Waits(~X, E, S.Host.step(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q), k, x, p, pins):
  match h:
    case H.Host{+e, +ps, +xs}:
      move.waits(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, e, ps, xs, q, H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, H.Host{e, ps, xs}, q), M.moves(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, e, ps, xs, q), k, x, p, pins, nc, w)

# LEMMA 3a: the result that waits in a slot is the one of its last launch, whatever comes before the collect
def result.waits(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> H.Pulse<X>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +h: H.Host<E, X>, qs: List<&2, H.Request>, +k: Nat, +x: X, +p: H.Pulse<X>, +pins: List<&2, H.Pin>, +nc: {F.collects(qs, k) == False{} : Bool}, w: Waits(~X, E, h, k, x, p, pins)) ->
  Waits(~X, E, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, qs), k, x, p, pins):
  match qs:
    case Nil{}:
      w
    case Con{+q, +before}:
      step.waits(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, before), q, k, x, p, pins, Bo.or.f.l(S.Request.is_collect(q, k), F.collects(before, k), nc),
        result.waits(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, before, k, x, p, pins, Bo.or.f.r(S.Request.is_collect(q, k), F.collects(before, k), nc), w))

# No wrong end waits
# ------------------

def fine.set(~X: Data, b: Bool, +xs: S.Actors(X), +j: Nat, +k: Nat, +y: MA(X), eb: {Nat.is_eq(j, k) == b : Bool}, new: F.Actor.fine(X, y), old: F.Actor.fine(X, S.actor(~X, xs, k))) ->
  F.Actor.fine(X, S.actor(~X, Tn.Tree.nat.set(~MA(X), ~None{}, xs, j, y), k)):
  match b:
    case True{}:
      %K.eq.nat(j, k, eb) : F.Actor.fine(X, S.actor(~X, Tn.Tree.nat.set(~MA(X), ~None{}, xs, j, y), _))
      %Equal.sym(MA(X), S.actor(~X, Tn.Tree.nat.set(~MA(X), ~None{}, xs, j, y), j), y, Np.nat.same(~MA(X), ~None{}, xs, j, y)) : F.Actor.fine(X, _)
      new
    case False{}:
      %Equal.sym(MA(X), S.actor(~X, Tn.Tree.nat.set(~MA(X), ~None{}, xs, j, y), k), S.actor(~X, xs, k), Np.nat.other(~MA(X), ~None{}, xs, j, k, y, eb)) : F.Actor.fine(X, _)
      old

def settle.fine(~X: Data, p: H.Pulse<X>, +xs: S.Actors(X), +j: Nat, +k: Nat, +x: X, old: F.Actor.fine(X, S.actor(~X, xs, k))) -> F.Actor.fine(X, S.actor(~X, S.Actors.settle(~X, xs, j, x, p), k)):
  match p:
    case H.Pulse.reply{+y, _}:
      fine.set(~X, Nat.is_eq(j, k), xs, j, k, Some{H.Actor{y, None{}}}, {==}, Unit{}, old)
    case H.Pulse.end{_, _}:
      fine.set(~X, Nat.is_eq(j, k), xs, j, k, Some{H.Actor.ended{x}}, {==}, Unit{}, old)

def FA(~X: Data, -E: Data, h: H.Host<E, X>, k: Nat) -> Data:
  F.Actor.fine(X, S.actor(~X, S.Host.actors(E, X, h), k))

def move.fine(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> H.Pulse<X>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +e: E, +ps: H.Ports(), +xs: S.Actors(X), +q: H.Request, -r: H.Response<H.Host<E, X>>, m: S.Move<E, X, registry, change, route, read, local, start, drive, publish, ask, external, e, ps, xs, q, r>, +k: Nat, h: F.Actor.fine(X, S.actor(~X, xs, k))) -> FA(~X, E, S.Response.host(H.Host<E, X>, r), k):
  match m:
    case S.Move.none{+a, _, er}:
      %Equal.sym(H.Response<H.Host<E, X>>, r, H.Response{H.Host{e, ps, xs}, a}, er) : FA(~X, E, S.Response.host(H.Host<E, X>, _), k)
      h
    case S.Move.env{_, +g, +a, _, er}:
      %Equal.sym(H.Response<H.Host<E, X>>, r, H.Response{H.Host{g, ps, xs}, a}, er) : FA(~X, E, S.Response.host(H.Host<E, X>, _), k)
      h
    case S.Move.open{_, +j, +y, _, _, er}:
      %Equal.sym(H.Response<H.Host<E, X>>, r, H.Response{H.Host{e, Tn.Tree.nat.add(~H.Port, ps, j, H.Port.idle{0n}), Tn.Tree.nat.add(~H.Actor<X>, xs, j, H.Actor{y, None{}})}, H.Answer.ok{}}, er) : FA(~X, E, S.Response.host(H.Host<E, X>, _), k)
      fine.set(~X, Nat.is_eq(j, k), xs, j, k, Some{H.Actor{y, None{}}}, {==}, Unit{}, h)
    case S.Move.lost{_, +j, _, er}:
      %Equal.sym(H.Response<H.Host<E, X>>, r, H.Response{H.Host{e, Tn.Tree.nat.add(~H.Port, ps, j, H.Port.idle{0n}), xs}, H.Answer.lost{}}, er) : FA(~X, E, S.Response.host(H.Host<E, X>, _), k)
      h
    case S.Move.launch{+j, _, _, _, +e1, +e2, +y, +z, _, _, +ys, +qs, _, _, _, _, _, _, _, fine, er}:
      %Equal.sym(H.Response<H.Host<E, X>>, r, H.Response{H.Host{e2, Po.Run(qs, j, ys), Tn.Tree.nat.add(~H.Actor<X>, xs, j, H.Actor{y, Some{z}})}, H.Answer.ok{}}, er) : FA(~X, E, S.Response.host(H.Host<E, X>, _), k)
      fine.set(~X, Nat.is_eq(j, k), xs, j, k, Some{H.Actor{y, Some{z}}}, {==}, fine, h)
    case S.Move.collect{_, +j, _, +y, +z, +ys, +qs, +g, +a, _, _, _, _, er}:
      %Equal.sym(H.Response<H.Host<E, X>>, r, H.Response{H.Host{g, qs, S.Actors.settle(~X, xs, j, y, z)}, a}, er) : FA(~X, E, S.Response.host(H.Host<E, X>, _), k)
      settle.fine(~X, z, xs, j, k, y, h)
    case S.Move.stop{_, +j, _, _, _, er}:
      %Equal.sym(H.Response<H.Host<E, X>>, r, H.Response{H.Host{e, ps, S.Actors.end(~X, xs, j)}, H.Answer.ok{}}, er) : FA(~X, E, S.Response.host(H.Host<E, X>, _), k)
      fine.set(~X, Nat.is_eq(j, k), xs, j, k, None{}, {==}, Unit{}, h)

def step.fine(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> H.Pulse<X>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, h: H.Host<E, X>, +q: H.Request, +k: Nat, f: FA(~X, E, h, k)) -> FA(~X, E, S.Host.step(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q), k):
  match h:
    case H.Host{+e, +ps, +xs}:
      move.fine(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, e, ps, xs, q, H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, H.Host{e, ps, xs}, q), M.moves(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, e, ps, xs, q), k, f)

def none.fine(~X: Data, k: Nat) -> F.Actor.fine(X, S.actor(~X, Tr.Tree.none{}, k)):
  match k:
    case 0n:
      Unit{}
    case 1n+_:
      Unit{}

# LEMMA 4c: no result that waits is a wrong end
def no.wrong_waits(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> H.Pulse<X>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +e0: E, qs: List<&2, H.Request>, +k: Nat) -> FA(~X, E, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs), k):
  match qs:
    case Nil{}:
      none.fine(~X, k)
    case Con{+q, +before}:
      step.fine(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), before), q, k, no.wrong_waits(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, e0, before, k))

# A wrong answer is the last one
# ------------------------------

def next.wrong(~H: Data, +h: H, a: H.Answer, more: H -> H.Answer -> H.Response<H>, w: {S.Answer.is_wrong(a) == True{} : Bool}) -> {H.Answer.next(~H, h, a, more) == H.Response{h, a} : H.Response<H>}:
  match a:
    case H.Answer.ok{}:
      K.ff({H.Answer.next(~H, h, H.Answer.ok{}, more) == H.Response{h, H.Answer.ok{}} : H.Response<H>}, w)
    case H.Answer.links{+v}:
      K.ff({H.Answer.next(~H, h, H.Answer.links{v}, more) == H.Response{h, H.Answer.links{v}} : H.Response<H>}, w)
    case H.Answer.bit{+v}:
      K.ff({H.Answer.next(~H, h, H.Answer.bit{v}, more) == H.Response{h, H.Answer.bit{v}} : H.Response<H>}, w)
    case H.Answer.output{+v, +u}:
      K.ff({H.Answer.next(~H, h, H.Answer.output{v, u}, more) == H.Response{h, H.Answer.output{v, u}} : H.Response<H>}, w)
    case H.Answer.region{+v}:
      K.ff({H.Answer.next(~H, h, H.Answer.region{v}, more) == H.Response{h, H.Answer.region{v}} : H.Response<H>}, w)
    case H.Answer.lost{}:
      K.ff({H.Answer.next(~H, h, H.Answer.lost{}, more) == H.Response{h, H.Answer.lost{}} : H.Response<H>}, w)
    case H.Answer.halt{+v}:
      K.ff({H.Answer.next(~H, h, H.Answer.halt{v}, more) == H.Response{h, H.Answer.halt{v}} : H.Response<H>}, w)
    case H.Answer.yield{}:
      K.ff({H.Answer.next(~H, h, H.Answer.yield{}, more) == H.Response{h, H.Answer.yield{}} : H.Response<H>}, w)
    case H.Answer.out_of_memory{}:
      K.ff({H.Answer.next(~H, h, H.Answer.out_of_memory{}, more) == H.Response{h, H.Answer.out_of_memory{}} : H.Response<H>}, w)
    case H.Answer.out_of_stack{}:
      K.ff({H.Answer.next(~H, h, H.Answer.out_of_stack{}, more) == H.Response{h, H.Answer.out_of_stack{}} : H.Response<H>}, w)
    case H.Answer.refused{}:
      K.ff({H.Answer.next(~H, h, H.Answer.refused{}, more) == H.Response{h, H.Answer.refused{}} : H.Response<H>}, w)
    case H.Answer.no_result{}:
      {==}
    case H.Answer.unsupported{}:
      {==}
    case H.Answer.trap{}:
      {==}
    case H.Answer.not_done{}:
      {==}

def response.wrong(~H: Data, r: H.Response<H>, more: H -> H.Answer -> H.Response<H>, w: {S.Answer.is_wrong(H.Answer.checked(S.Response.answer(H, r))) == True{} : Bool}) ->
  {H.Response.next(~H, r, more) == H.Response{S.Response.host(H, r), H.Answer.checked(S.Response.answer(H, r))} : H.Response<H>}:
  match r:
    case H.Response{+h, +a}:
      next.wrong(~H, h, H.Answer.checked(a), more, w)

# LEMMA 4a: a request with a wrong answer is the last one, whatever the coordinator does. The loop gives the host of this request back
def wrong.is_last(~C: Data, ~next: C -> H.Answer -> H.Action<C>, ~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> H.Pulse<X>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +n: Nat, +h: H.Host<E, X>, +c: C, +q: H.Request, w: {S.Answer.is_wrong(H.Answer.checked(S.Response.answer(H.Host<E, X>, H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q)))) == True{} : Bool}) ->
  {H.Loop(~C, ~next, ~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, 1n+n, h, H.Action.send{c, q}) == H.Response{S.Host.step(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q), H.Answer.checked(S.Response.answer(H.Host<E, X>, H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q)))} : H.Response<H.Host<E, X>>}:
  response.wrong(~H.Host<E, X>, H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q), host => reply => H.Loop(~C, ~next, ~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, n, host, next(c)(reply)), w)

# A slice with a wrong end
# ------------------------

def record.ends(~E: Data, ~X: Data, o: Oc.Outcome, +h: H.Host<E, X>, +xs: S.Actors(X), +k: Nat, +x: X, +qs: H.Ports(), +y: X, after: Maybe<&2, E>, w: {S.Outcome.is_wrong(o) == True{} : Bool}) ->
  {H.Host.record(~E, ~X, h, xs, k, x, Some{H.Launch{qs, H.Pulse.end{y, o}}}, after) == H.Response{h, F.Outcome.answer(o)} : H.Response<H.Host<E, X>>}:
  match o after:
    case Oc.Outcome.halt{+v, +u} +a:
      K.ff({H.Host.record(~E, ~X, h, xs, k, x, Some{H.Launch{qs, H.Pulse.end{y, Oc.Outcome.halt{v, u}}}}, a) == H.Response{h, H.Answer.unsupported{}} : H.Response<H.Host<E, X>>}, w)
    case Oc.Outcome.yield{+v} +a:
      K.ff({H.Host.record(~E, ~X, h, xs, k, x, Some{H.Launch{qs, H.Pulse.end{y, Oc.Outcome.yield{v}}}}, a) == H.Response{h, H.Answer.unsupported{}} : H.Response<H.Host<E, X>>}, w)
    case Oc.Outcome.out_of_memory{} +a:
      K.ff({H.Host.record(~E, ~X, h, xs, k, x, Some{H.Launch{qs, H.Pulse.end{y, Oc.Outcome.out_of_memory{}}}}, a) == H.Response{h, H.Answer.unsupported{}} : H.Response<H.Host<E, X>>}, w)
    case Oc.Outcome.out_of_stack{} +a:
      K.ff({H.Host.record(~E, ~X, h, xs, k, x, Some{H.Launch{qs, H.Pulse.end{y, Oc.Outcome.out_of_stack{}}}}, a) == H.Response{h, H.Answer.unsupported{}} : H.Response<H.Host<E, X>>}, w)
    case Oc.Outcome.refused{} +a:
      K.ff({H.Host.record(~E, ~X, h, xs, k, x, Some{H.Launch{qs, H.Pulse.end{y, Oc.Outcome.refused{}}}}, a) == H.Response{h, H.Answer.unsupported{}} : H.Response<H.Host<E, X>>}, w)
    case Oc.Outcome.no_result{} Some{_}:
      {==}
    case Oc.Outcome.no_result{} None{}:
      {==}
    case Oc.Outcome.unsupported{} Some{_}:
      {==}
    case Oc.Outcome.unsupported{} None{}:
      {==}
    case Oc.Outcome.trap{} Some{_}:
      {==}
    case Oc.Outcome.trap{} None{}:
      {==}
    case Oc.Outcome.not_done{} Some{_}:
      {==}
    case Oc.Outcome.not_done{} None{}:
      {==}

def record.wrong(~E: Data, ~X: Data, +o: Oc.Outcome, +h: H.Host<E, X>, +xs: S.Actors(X), +k: Nat, +x: X, +qs: H.Ports(), +y: X, +m: Maybe<&2, H.Launch<X>>, after: Maybe<&2, E>,
  e: {m == Some{H.Launch{qs, H.Pulse.end{y, o}}} : Maybe<&2, H.Launch<X>>}, w: {S.Outcome.is_wrong(o) == True{} : Bool}) ->
  {H.Host.record(~E, ~X, h, xs, k, x, m, after) == H.Response{h, F.Outcome.answer(o)} : H.Response<H.Host<E, X>>}:
  %Equal.sym(Maybe<&2, H.Launch<X>>, m, Some{H.Launch{qs, H.Pulse.end{y, o}}}, e) : {H.Host.record(~E, ~X, h, xs, k, x, _, after) == H.Response{h, F.Outcome.answer(o)} : H.Response<H.Host<E, X>>}
  record.ends(~E, ~X, o, h, xs, k, x, qs, y, after, w)

# LEMMA 4b: a slice with a wrong end gives this end as the answer of its launch, and records nothing
def wrong.slice_is_seen(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> H.Pulse<X>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +e: E, +ps: H.Ports(), +xs: S.Actors(X), +k: Nat, +keep: List<&2, H.Range>, +drops: List<&2, H.Range>, +i: H.Input, +e1: E, +x: X, +y: X, +o: Oc.Outcome, +qs: H.Ports(),
  cur: {S.actor(~X, xs, k) == Some{H.Actor{x, None{}}} : MA(X)}, kept: {change(e)(H.Change{keep, Nil{}}) == Some{e1} : Maybe<&2, E>},
  ran: {H.Port.launch(~X, k, S.port(ps, k), H.InputImage.of(~E, ~X, ~route, ~read, ~local, e1, xs, i, k, ps, registry(e1)), w => drive(e1)(k)(H.Live{k, registry(e1), ps})(w)(x)) == Some{H.Launch{qs, H.Pulse.end{y, o}}} : Maybe<&2, H.Launch<X>>},
  w: {S.Outcome.is_wrong(o) == True{} : Bool}) ->
  {H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, H.Host{e, ps, xs}, H.Request.step{k, H.Change{keep, drops}, i}) == H.Response{H.Host{e, ps, xs}, F.Outcome.answer(o)} : H.Response<H.Host<E, X>>}:
  %Equal.sym(MA(X), S.actor(~X, xs, k), Some{H.Actor{x, None{}}}, cur) :
    {H.Host.launch(~E, ~X, ~route, ~read, ~local, H.Host{e, ps, xs}, ps, xs, k, _, change(e)(H.Change{keep, Nil{}}), i, drops, registry, change, drive) == H.Response{H.Host{e, ps, xs}, F.Outcome.answer(o)} : H.Response<H.Host<E, X>>}
  %Equal.sym(Maybe<&2, E>, change(e)(H.Change{keep, Nil{}}), Some{e1}, kept) :
    {H.Host.launch(~E, ~X, ~route, ~read, ~local, H.Host{e, ps, xs}, ps, xs, k, Some{H.Actor{x, None{}}}, _, i, drops, registry, change, drive) == H.Response{H.Host{e, ps, xs}, F.Outcome.answer(o)} : H.Response<H.Host<E, X>>}
  record.wrong(~E, ~X, o, H.Host{e, ps, xs}, xs, k, x, qs, y,
    H.Port.launch(~X, k, S.port(ps, k), H.InputImage.of(~E, ~X, ~route, ~read, ~local, e1, xs, i, k, ps, registry(e1)), w => drive(e1)(k)(H.Live{k, registry(e1), ps})(w)(x)), change(e1)(H.Change{Nil{}, drops}), ran, w)

def next.answer(~H: Data, o: Oc.Outcome, +h: H, more: H -> H.Answer -> H.Response<H>) -> {H.Response.next(~H, H.Response{h, F.Outcome.answer(o)}, more) == H.Response{h, F.Outcome.answer(o)} : H.Response<H>}:
  match o:
    case Oc.Outcome.halt{_, _}:
      {==}
    case Oc.Outcome.yield{_}:
      {==}
    case Oc.Outcome.out_of_memory{}:
      {==}
    case Oc.Outcome.out_of_stack{}:
      {==}
    case Oc.Outcome.refused{}:
      {==}
    case Oc.Outcome.no_result{}:
      {==}
    case Oc.Outcome.unsupported{}:
      {==}
    case Oc.Outcome.trap{}:
      {==}
    case Oc.Outcome.not_done{}:
      {==}

# LEMMA 4d: a slice with a wrong end ends the loop at its launch, whatever the coordinator does. No request comes after it
def wrong.slice_is_last(~C: Data, ~next: C -> H.Answer -> H.Action<C>, ~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> H.Pulse<X>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +n: Nat, +c: C, +e: E, +ps: H.Ports(), +xs: S.Actors(X), +k: Nat, +keep: List<&2, H.Range>, +drops: List<&2, H.Range>, +i: H.Input, +e1: E, +x: X, +y: X, +o: Oc.Outcome, +qs: H.Ports(),
  cur: {S.actor(~X, xs, k) == Some{H.Actor{x, None{}}} : MA(X)}, kept: {change(e)(H.Change{keep, Nil{}}) == Some{e1} : Maybe<&2, E>},
  ran: {H.Port.launch(~X, k, S.port(ps, k), H.InputImage.of(~E, ~X, ~route, ~read, ~local, e1, xs, i, k, ps, registry(e1)), w => drive(e1)(k)(H.Live{k, registry(e1), ps})(w)(x)) == Some{H.Launch{qs, H.Pulse.end{y, o}}} : Maybe<&2, H.Launch<X>>},
  w: {S.Outcome.is_wrong(o) == True{} : Bool}) ->
  {H.Loop(~C, ~next, ~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, 1n+n, H.Host{e, ps, xs}, H.Action.send{c, H.Request.step{k, H.Change{keep, drops}, i}}) == H.Response{H.Host{e, ps, xs}, F.Outcome.answer(o)} : H.Response<H.Host<E, X>>}:
  %Equal.sym(H.Response<H.Host<E, X>>, H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, H.Host{e, ps, xs}, H.Request.step{k, H.Change{keep, drops}, i}), H.Response{H.Host{e, ps, xs}, F.Outcome.answer(o)}, wrong.slice_is_seen(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, e, ps, xs, k, keep, drops, i, e1, x, y, o, qs, cur, kept, ran, w)) :
    {H.Response.next(~H.Host<E, X>, _, host => reply => H.Loop(~C, ~next, ~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, n, host, next(c)(reply))) == H.Response{H.Host{e, ps, xs}, F.Outcome.answer(o)} : H.Response<H.Host<E, X>>}
  next.answer(~H.Host<E, X>, o, H.Host{e, ps, xs}, host => reply => H.Loop(~C, ~next, ~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, n, host, next(c)(reply)))
