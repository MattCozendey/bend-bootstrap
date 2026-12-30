# The answer of a collect comes from the last launch of its slot
# ==============================================================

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
import ./results.bend as Re
import ./hidden.bend as Hi

def RQ() -> Data:
  List<&2, H.Request>

def RE(-E: Data, -X: Data) -> Data:
  H.Response<H.Host<E, X>>

# More requests
# -------------

def after.app(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> H.Pulse<X>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +h: H.Host<E, X>, qs: RQ(), +ps: RQ()) -> {S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, List.append(&2, H.Request, qs, ps)) == S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, ps), qs) : H.Host<E, X>}:
  match qs:
    case Nil{}:
      {==}
    case Con{+q, +before}:
      Equal.cong(H.Host<E, X>, H.Host<E, X>, z => S.Host.step(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, z, q), S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, List.append(&2, H.Request, before, ps)), S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, ps), before), after.app(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, before, ps))

def waits.port(~X: Data, -E: Data, h: H.Host<E, X>, -k: Nat, -x: X, -p: H.Pulse<X>, -pins: List<&2, H.Pin>, w: Re.Waits(~X, E, h, k, x, p, pins)) -> {S.port(S.Host.ports(E, X, h), k) == Some{H.Port.running{pins}} : S.MP()}:
  match h:
    case H.Host{_, ps, xs}:
      K.p2.snd({S.actor(~X, xs, k) == Some{H.Actor{x, Some{p}}} : Re.MA(X)}, {S.port(ps, k) == Some{H.Port.running{pins}} : S.MP()}, w)

# LEMMA 3b for many requests: before the collect of k, the host is the same for each result that waits in k, but for this result
def HiddenRun(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> H.Pulse<X>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +h: H.Host<E, X>, +k: Nat, +x: X, +qs: RQ()) -> Type:
  Sigma<H.Host<E, X>, g => @+p: H.Pulse<X> -> {S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, F.Host.waits(~E, ~X, h, k, x, p), qs) == F.Host.waits(~E, ~X, g, k, x, p) : H.Host<E, X>}>

def waits.start(~E: Data, ~X: Data, h: H.Host<E, X>, +k: Nat, +x: X, +p: H.Pulse<X>, +pins: List<&2, H.Pin>, runs: {S.port(S.Host.ports(E, X, h), k) == Some{H.Port.running{pins}} : S.MP()}) -> Re.Waits(~X, E, F.Host.waits(~E, ~X, h, k, x, p), k, x, p, pins):
  match h:
    case H.Host{_, +ps, +xs}:
      (Np.get.same(~H.Actor<X>, xs, k, H.Actor{x, Some{p}}), runs)

def waits.ports(~E: Data, ~X: Data, h: H.Host<E, X>, -k: Nat, -x: X, -p: H.Pulse<X>) -> {S.Host.ports(E, X, F.Host.waits(~E, ~X, h, k, x, p)) == S.Host.ports(E, X, h) : H.Ports()}:
  match h:
    case H.Host{_, _, _}:
      {==}

def response.host(~E: Data, ~X: Data, r: H.Response<H.Host<E, X>>, -k: Nat, -x: X, -p: H.Pulse<X>) -> {S.Response.host(H.Host<E, X>, F.Response.waits(~E, ~X, r, k, x, p)) == F.Host.waits(~E, ~X, S.Response.host(H.Host<E, X>, r), k, x, p) : H.Host<E, X>}:
  match r:
    case H.Response{_, _}:
      {==}

def hidden.next(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> H.Pulse<X>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +h: H.Host<E, X>, +g: H.Host<E, X>, +k: Nat, +x: X, +q: H.Request, +before: RQ(),
  same: @+p: H.Pulse<X> -> {S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, F.Host.waits(~E, ~X, h, k, x, p), before) == F.Host.waits(~E, ~X, g, k, x, p) : H.Host<E, X>}, r: Hi.Hidden(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, g, k, x, q)) -> HiddenRun(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, k, x, Con{q, before}):
  (+a, f) = r
  (S.Response.host(H.Host<E, X>, a), +p =>
    (%Equal.sym(H.Host<E, X>, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, F.Host.waits(~E, ~X, h, k, x, p), before), F.Host.waits(~E, ~X, g, k, x, p), same(p)) : {S.Host.step(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, _, q) == F.Host.waits(~E, ~X, S.Response.host(H.Host<E, X>, a), k, x, p) : H.Host<E, X>};
     (%Equal.sym(RE(E, X), H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, F.Host.waits(~E, ~X, g, k, x, p), q), F.Response.waits(~E, ~X, a, k, x, p), f(p)) : {S.Response.host(H.Host<E, X>, _) == F.Host.waits(~E, ~X, S.Response.host(H.Host<E, X>, a), k, x, p) : H.Host<E, X>};
      response.host(~E, ~X, a, k, x, p))))

def run.port(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> H.Pulse<X>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +h: H.Host<E, X>, +g: H.Host<E, X>, +k: Nat, +x: X, +p: H.Pulse<X>, +before: RQ(), +pins: List<&2, H.Pin>, runs: {S.port(S.Host.ports(E, X, h), k) == Some{H.Port.running{pins}} : S.MP()}, +nc: {F.collects(before, k) == False{} : Bool},
  same: {S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, F.Host.waits(~E, ~X, h, k, x, p), before) == F.Host.waits(~E, ~X, g, k, x, p) : H.Host<E, X>}) -> {S.port(S.Host.ports(E, X, g), k) == Some{H.Port.running{pins}} : S.MP()}:
  %waits.ports(~E, ~X, g, k, x, p) : {S.port(_, k) == Some{H.Port.running{pins}} : S.MP()}
  %same : {S.port(S.Host.ports(E, X, _), k) == Some{H.Port.running{pins}} : S.MP()}
  waits.port(~X, E, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, F.Host.waits(~E, ~X, h, k, x, p), before), k, x, p, pins, Re.result.waits(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, F.Host.waits(~E, ~X, h, k, x, p), before, k, x, p, pins, nc, waits.start(~E, ~X, h, k, x, p, pins, runs)))

# the two parts of a run
def run.host(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> H.Pulse<X>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, -h: H.Host<E, X>, -k: Nat, -x: X, -qs: RQ(), u: HiddenRun(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, k, x, qs)) -> H.Host<E, X>:
  (g, _) = u
  g

def run.same(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> H.Pulse<X>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, -h: H.Host<E, X>, -k: Nat, -x: X, -qs: RQ(), u: HiddenRun(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, k, x, qs), +p: H.Pulse<X>) -> {S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, F.Host.waits(~E, ~X, h, k, x, p), qs) == F.Host.waits(~E, ~X, run.host(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, k, x, qs, u), k, x, p) : H.Host<E, X>}:
  match u:
    case (g, f):
      f(p)

# p0 is any result
def hidden.more(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> H.Pulse<X>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +h: H.Host<E, X>, +g: H.Host<E, X>, +k: Nat, +x: X, +q: H.Request, +before: RQ(), +p0: H.Pulse<X>, +pins: List<&2, H.Pin>, +runs: {S.port(S.Host.ports(E, X, h), k) == Some{H.Port.running{pins}} : S.MP()}, +nc: {F.collects(Con{q, before}, k) == False{} : Bool},
  f: @+p: H.Pulse<X> -> {S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, F.Host.waits(~E, ~X, h, k, x, p), before) == F.Host.waits(~E, ~X, g, k, x, p) : H.Host<E, X>}, f0: {S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, F.Host.waits(~E, ~X, h, k, x, p0), before) == F.Host.waits(~E, ~X, g, k, x, p0) : H.Host<E, X>}) -> HiddenRun(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, k, x, Con{q, before}):
  hidden.next(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, g, k, x, q, before, f, Hi.result.is_hidden(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, g, k, x, q, pins, run.port(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, g, k, x, p0, before, pins, runs, Bo.or.f.r(S.Request.is_collect(q, k), F.collects(before, k), nc), f0), Bo.or.f.l(S.Request.is_collect(q, k), F.collects(before, k), nc)))

def results.are_hidden(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> H.Pulse<X>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +h: H.Host<E, X>, +k: Nat, +x: X, qs: RQ(), +p0: H.Pulse<X>, +pins: List<&2, H.Pin>, +runs: {S.port(S.Host.ports(E, X, h), k) == Some{H.Port.running{pins}} : S.MP()}, +nc: {F.collects(qs, k) == False{} : Bool}) -> HiddenRun(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, k, x, qs):
  match qs:
    case Nil{}:
      (h, +p => {==})
    case Con{+q, +before}:
      hidden.more(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, run.host(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, k, x, before, results.are_hidden(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, k, x, before, p0, pins, runs, Bo.or.f.r(S.Request.is_collect(q, k), F.collects(before, k), nc))), k, x, q, before, p0, pins, runs, nc, +p => run.same(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, k, x, before, results.are_hidden(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, k, x, before, p0, pins, runs, Bo.or.f.r(S.Request.is_collect(q, k), F.collects(before, k), nc)), p), run.same(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, k, x, before, results.are_hidden(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, k, x, before, p0, pins, runs, Bo.or.f.r(S.Request.is_collect(q, k), F.collects(before, k), nc)), p0))

# The collect
# -----------

def Collected(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> H.Pulse<X>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +h: H.Host<E, X>, +k: Nat, +p: H.Pulse<X>, +x: X) -> Data:
  S.Ex(H.Ports(), ps => S.Ex(E, g => S.Ex(H.Answer, a => K.P2({publish(S.Host.env(E, X, h))(k)(ps)(p) == H.Response{g, a} : H.Response<E>},
    {H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, H.Request.collect{k}) == H.Response{H.Host{g, ps, S.Actors.settle(~X, S.Host.actors(E, X, h), k, x, p)}, a} : RE(E, X)}))))

def collect.reply(~E: Data, ~X: Data, r: H.Response<E>, +qs: H.Ports(), +ys: S.Actors(X), -z: RE(E, X), e: {z == H.Host.reply(~E, ~X, qs, ys, r) : RE(E, X)}) ->
  S.Ex(E, g => S.Ex(H.Answer, a => K.P2({r == H.Response{g, a} : H.Response<E>}, {z == H.Response{H.Host{g, qs, ys}, a} : RE(E, X)}))):
  match r:
    case H.Response{+g, +a}:
      (g, (a, ({==}, e)))

def collect.at(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> H.Pulse<X>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, p: H.Pulse<X>, +e: E, +ps: H.Ports(), +xs: S.Actors(X), +k: Nat, +x: X, +qs: H.Ports(), +a: Re.MA(X), +m: Maybe<&2, H.Ports()>, cur: {a == Some{H.Actor{x, Some{p}}} : Re.MA(X)}, st: {m == Some{qs} : Maybe<&2, H.Ports()>}) ->
  {H.Host.collect(~E, ~X, H.Host{e, ps, xs}, xs, k, a, m, publish(e)(k)) == H.Host.reply(~E, ~X, qs, S.Actors.settle(~X, xs, k, x, p), publish(e)(k)(qs)(p)) : RE(E, X)}:
  match p:
    case H.Pulse.reply{+y, +b}:
      %Equal.sym(Re.MA(X), a, Some{H.Actor{x, Some{H.Pulse.reply{y, b}}}}, cur) : {H.Host.collect(~E, ~X, H.Host{e, ps, xs}, xs, k, _, m, publish(e)(k)) == H.Host.reply(~E, ~X, qs, S.Actors.settle(~X, xs, k, x, H.Pulse.reply{y, b}), publish(e)(k)(qs)(H.Pulse.reply{y, b})) : RE(E, X)}
      %Equal.sym(Maybe<&2, H.Ports()>, m, Some{qs}, st) : {H.Host.collect(~E, ~X, H.Host{e, ps, xs}, xs, k, Some{H.Actor{x, Some{H.Pulse.reply{y, b}}}}, _, publish(e)(k)) == H.Host.reply(~E, ~X, qs, S.Actors.settle(~X, xs, k, x, H.Pulse.reply{y, b}), publish(e)(k)(qs)(H.Pulse.reply{y, b})) : RE(E, X)}
      {==}
    case H.Pulse.end{+y, +o}:
      %Equal.sym(Re.MA(X), a, Some{H.Actor{x, Some{H.Pulse.end{y, o}}}}, cur) : {H.Host.collect(~E, ~X, H.Host{e, ps, xs}, xs, k, _, m, publish(e)(k)) == H.Host.reply(~E, ~X, qs, S.Actors.settle(~X, xs, k, x, H.Pulse.end{y, o}), publish(e)(k)(qs)(H.Pulse.end{y, o})) : RE(E, X)}
      %Equal.sym(Maybe<&2, H.Ports()>, m, Some{qs}, st) : {H.Host.collect(~E, ~X, H.Host{e, ps, xs}, xs, k, Some{H.Actor{x, Some{H.Pulse.end{y, o}}}}, _, publish(e)(k)) == H.Host.reply(~E, ~X, qs, S.Actors.settle(~X, xs, k, x, H.Pulse.end{y, o}), publish(e)(k)(qs)(H.Pulse.end{y, o})) : RE(E, X)}
      {==}

def host.collected(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> H.Pulse<X>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, h: H.Host<E, X>, +k: Nat, +x: X, +p: H.Pulse<X>, +pins: List<&2, H.Pin>, st: Po.Stops(S.Host.ports(E, X, h), k), w: Re.Waits(~X, E, h, k, x, p, pins)) -> Collected(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, k, p, x):
  match h:
    case H.Host{+e, +ps, +xs}:
      (+qs, s) = st
      (qs, collect.reply(~E, ~X, publish(e)(k)(qs)(p), qs, S.Actors.settle(~X, xs, k, x, p), H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, H.Host{e, ps, xs}, H.Request.collect{k}),
        collect.at(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, p, e, ps, xs, k, x, qs, S.actor(~X, xs, k), H.Ports.stop(ps, k),
          K.p2.fst({S.actor(~X, xs, k) == Some{H.Actor{x, Some{p}}} : Re.MA(X)}, {S.port(ps, k) == Some{H.Port.running{pins}} : S.MP()}, w), s)))

# What a launch records
# ---------------------

# e, w and bs are the table, the mode and the input that the drive got
def Launched(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> H.Pulse<X>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +h: H.Host<E, X>, +g: H.Host<E, X>, +k: Nat) -> Data:
  S.Ex(E, e => S.Ex(Bool, w => S.Ex(X, x => S.Ex(T.Bytes(), bs => S.Ex(List<&2, H.Pin>, pins => K.P2({S.actor(~X, S.Host.actors(E, X, h), k) == Some{H.Actor{x, None{}}} : Re.MA(X)},
    Re.Waits(~X, E, g, k, x, drive(e)(k)(H.Live{k, registry(e), S.Host.ports(E, X, h)})(w)(x)(bs), pins)))))))

def step.no(-G: Data, -q: H.Request, s: {S.Request.is_step(q) == True{} : Bool}, n: {S.Request.is_step(q) == False{} : Bool}) -> G:
  K.ft(G, Equal.trans(Bool, True{}, S.Request.is_step(q), False{}, Equal.sym(Bool, S.Request.is_step(q), True{}, s), n))

def step.slot(q: H.Request, +d: Nat) -> Nat:
  match q:
    case H.Request.step{k, _, _}:
      k
    case _:
      d

def launched.at(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> H.Pulse<X>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +e: E, +ps: H.Ports(), +xs: S.Actors(X), -k: Nat, +j: Nat, -r: RE(E, X), +e1: E, +e2: E, +x: X, +p: H.Pulse<X>, +w: Bool, +bs: T.Bytes(), +pins: List<&2, H.Pin>, +qs: H.Ports(), jk: {j == k : Nat},
  cur: {S.actor(~X, xs, j) == Some{H.Actor{x, None{}}} : Re.MA(X)}, ran: {p == drive(e1)(j)(H.Live{j, registry(e1), ps})(w)(x)(bs) : H.Pulse<X>},
  er: {r == H.Response{H.Host{e2, Po.Run(qs, j, pins), Tn.Tree.nat.add(~H.Actor<X>, xs, j, H.Actor{x, Some{p}})}, H.Answer.ok{}} : RE(E, X)}) -> Launched(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, H.Host{e, ps, xs}, S.Response.host(H.Host<E, X>, r), k):
  %jk : Launched(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, H.Host{e, ps, xs}, S.Response.host(H.Host<E, X>, r), _)
  %Equal.sym(RE(E, X), r, H.Response{H.Host{e2, Po.Run(qs, j, pins), Tn.Tree.nat.add(~H.Actor<X>, xs, j, H.Actor{x, Some{p}})}, H.Answer.ok{}}, er) : Launched(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, H.Host{e, ps, xs}, S.Response.host(H.Host<E, X>, _), j)
  (e1, (w, (x, (bs, (pins, (cur,
    (%ran : Re.Waits(~X, E, H.Host{e2, Po.Run(qs, j, pins), Tn.Tree.nat.add(~H.Actor<X>, xs, j, H.Actor{x, Some{p}})}, j, x, _, pins); (Np.get.same(~H.Actor<X>, xs, j, H.Actor{x, Some{p}}), Np.get.same(~H.Port, qs, j, H.Port.running{pins})))))))))

def move.launched(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> H.Pulse<X>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +e: E, +ps: H.Ports(), +xs: S.Actors(X), +k: Nat, +c: H.Change, +i: H.Input, -r: RE(E, X), m: S.Move<E, X, registry, change, route, read, local, start, drive, publish, ask, external, e, ps, xs, H.Request.step{k, c, i}, r>, ok: {S.Answer.is_wrong(S.Response.answer(H.Host<E, X>, r)) == False{} : Bool}) ->
  Launched(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, H.Host{e, ps, xs}, S.Response.host(H.Host<E, X>, r), k):
  match m:
    case S.Move.none{+a, w, er}:
      K.ft(Launched(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, H.Host{e, ps, xs}, S.Response.host(H.Host<E, X>, r), k), Equal.trans(Bool, True{}, S.Answer.is_wrong(a), False{}, Equal.sym(Bool, S.Answer.is_wrong(a), True{}, w),
        (%er : {S.Answer.is_wrong(S.Response.answer(H.Host<E, X>, _)) == False{} : Bool}; ok)))
    case S.Move.env{n, _, _, _, _}:
      step.no(Launched(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, H.Host{e, ps, xs}, S.Response.host(H.Host<E, X>, r), k), H.Request.step{k, c, i}, {==}, n)
    case S.Move.open{n, _, _, _, _, _}:
      step.no(Launched(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, H.Host{e, ps, xs}, S.Response.host(H.Host<E, X>, r), k), H.Request.step{k, c, i}, {==}, n)
    case S.Move.lost{n, _, _, _}:
      step.no(Launched(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, H.Host{e, ps, xs}, S.Response.host(H.Host<E, X>, r), k), H.Request.step{k, c, i}, {==}, n)
    case S.Move.launch{+j, +c2, +i2, +qe, +e1, +e2, +x, +p, +w, +bs, +pins, +qs, _, _, _, +cur, _, _, +ran, _, +er}:
      launched.at(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, e, ps, xs, k, j, r, e1, e2, x, p, w, bs, pins, qs, Equal.sym(Nat, k, j, Equal.cong(H.Request, Nat, z => step.slot(z, 0n), H.Request.step{k, c, i}, H.Request.step{j, c2, i2}, qe)), cur, ran, er)
    case S.Move.collect{n, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      step.no(Launched(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, H.Host{e, ps, xs}, S.Response.host(H.Host<E, X>, r), k), H.Request.step{k, c, i}, {==}, n)
    case S.Move.stop{n, _, _, _, _, _}:
      step.no(Launched(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, H.Host{e, ps, xs}, S.Response.host(H.Host<E, X>, r), k), H.Request.step{k, c, i}, {==}, n)

def step.launched(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> H.Pulse<X>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, h: H.Host<E, X>, +k: Nat, +c: H.Change, +i: H.Input, ok: {S.Answer.is_wrong(S.Response.answer(H.Host<E, X>, H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, H.Request.step{k, c, i}))) == False{} : Bool}) -> Launched(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, S.Host.step(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, H.Request.step{k, c, i}), k):
  match h:
    case H.Host{+e, +ps, +xs}:
      move.launched(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, e, ps, xs, k, c, i, H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, H.Host{e, ps, xs}, H.Request.step{k, c, i}), M.moves(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, e, ps, xs, H.Request.step{k, c, i}), ok)

def stops.after(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> H.Pulse<X>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +e0: E, +ps: RQ(), +qs: RQ(), +k: Nat, +pins: List<&2, H.Pin>, runs: {S.port(S.Host.ports(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), ps), qs)), k) == Some{H.Port.running{pins}} : S.MP()}) ->
  Po.Stops(S.Host.ports(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), ps), qs)), k):
  +e = after.app(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), qs, ps)
  %e : Po.Stops(S.Host.ports(E, X, _), k)
  Po.stop.frees(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, e0, List.append(&2, H.Request, qs, ps), k, pins,
    (%Equal.sym(H.Host<E, X>, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), List.append(&2, H.Request, qs, ps)), S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), ps), qs), e) : {S.port(S.Host.ports(E, X, _), k) == Some{H.Port.running{pins}} : S.MP()}; runs))

# LEMMA 3c: the answer of a collect is the publication of what the drive gave at the last launch of this slot
def IsLaunch(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> H.Pulse<X>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +h: H.Host<E, X>, +z: H.Host<E, X>, +k: Nat) -> Data:
  S.Ex(E, e => S.Ex(Bool, w => S.Ex(X, x => S.Ex(T.Bytes(), bs => K.P2({S.actor(~X, S.Host.actors(E, X, h), k) == Some{H.Actor{x, None{}}} : Re.MA(X)},
    Collected(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, z, k, drive(e)(k)(H.Live{k, registry(e), S.Host.ports(E, X, h)})(w)(x)(bs), x))))))

def waits.collect(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> H.Pulse<X>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +e0: E, +ps: RQ(), +qs: RQ(), +k: Nat, +x: X, +p: H.Pulse<X>, +pins: List<&2, H.Pin>,
  +w: Re.Waits(~X, E, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), ps), qs), k, x, p, pins)) -> Collected(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), ps), qs), k, p, x):
  host.collected(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), ps), qs), k, x, p, pins,
    stops.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, e0, ps, qs, k, pins, waits.port(~X, E, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), ps), qs), k, x, p, pins, w)), w)

def launched.collect(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> H.Pulse<X>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +e0: E, +ps: RQ(), +q: H.Request, +qs: RQ(), +k: Nat, +nc: {F.collects(qs, k) == False{} : Bool},
  l: Launched(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), ps), S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), Con{q, ps}), k)) ->
  IsLaunch(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), ps), S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), Con{q, ps}), qs), k):
  (+e, (+w, (+x, (+bs, (+pins, (cur, wt)))))) = l
  (e, (w, (x, (bs, (cur, waits.collect(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, e0, Con{q, ps}, qs, k, x, drive(e)(k)(H.Live{k, registry(e), S.Host.ports(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), ps))})(w)(x)(bs), pins,
    Re.result.waits(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), Con{q, ps}), qs, k, x, drive(e)(k)(H.Live{k, registry(e), S.Host.ports(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), ps))})(w)(x)(bs), pins, nc, wt)))))))

def collect.is_launch(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> H.Pulse<X>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +e0: E, +ps: RQ(), +qs: RQ(), +k: Nat, +c: H.Change, +i: H.Input,
  ok: {S.Answer.is_wrong(S.Response.answer(H.Host<E, X>, H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), ps), H.Request.step{k, c, i}))) == False{} : Bool}, nc: {F.collects(qs, k) == False{} : Bool}) ->
  IsLaunch(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), ps), S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), Con{H.Request.step{k, c, i}, ps}), qs), k):
  launched.collect(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, e0, ps, H.Request.step{k, c, i}, qs, k, nc, step.launched(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.opened(E, X, e0), ps), k, c, i, ok))

# LEMMA: from a launch to its collect, the slot runs. This is what lemma 3b asks for
def Runs(-E: Data, -X: Data, h: H.Host<E, X>, k: Nat) -> Data:
  S.Ex(List<&2, H.Pin>, pins => {S.port(S.Host.ports(E, X, h), k) == Some{H.Port.running{pins}} : S.MP()})

def launched.runs(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> H.Pulse<X>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +h: H.Host<E, X>, +g: H.Host<E, X>, +k: Nat, +qs: RQ(), nc: {F.collects(qs, k) == False{} : Bool}, l: Launched(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, g, k)) -> Runs(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, g, qs), k):
  (+e, (+w, (+x, (+bs, (+pins, (_, wt)))))) = l
  (pins, waits.port(~X, E, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, g, qs), k, x, drive(e)(k)(H.Live{k, registry(e), S.Host.ports(E, X, h)})(w)(x)(bs), pins,
    Re.result.waits(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, g, qs, k, x, drive(e)(k)(H.Live{k, registry(e), S.Host.ports(E, X, h)})(w)(x)(bs), pins, nc, wt)))

def launch.runs(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> H.Pulse<X>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +h: H.Host<E, X>, +k: Nat, +c: H.Change, +i: H.Input, +qs: RQ(), ok: {S.Answer.is_wrong(S.Response.answer(H.Host<E, X>, H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, H.Request.step{k, c, i}))) == False{} : Bool}, nc: {F.collects(qs, k) == False{} : Bool}) ->
  Runs(E, X, S.Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, S.Host.step(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, H.Request.step{k, c, i}), qs), k):
  launched.runs(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, S.Host.step(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, H.Request.step{k, c, i}), k, qs, nc, step.launched(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, k, c, i, ok))
