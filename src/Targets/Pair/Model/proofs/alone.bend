# A slice that is never collected
# ===============================

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/tree_nat.bend as Tn
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bools.bend as Bo
import ../../../shared/target.bend as T
import ../../../shared/reach.bend as R
import ../../../shared/outcome.bend as Oc
import ../host.bend as H
import ./host.bend as S
import ./facts.bend as F
import ./moves.bend as M
import ./results.bend as Re
import ./hidden.bend as Hi
import ./collect.bend as Co

# does the loop go on after this answer, and does it then collect
def collects.at(~G: Data, g: G, a: H.Answer, more: G -> H.Answer -> Bool) -> Bool:
  match a:
    case H.Answer.unsupported{}:
      False{}
    case H.Answer.not_done{}:
      False{}
    case other:
      more(g)(other)

def collects.next(~G: Data, r: H.Response<G>, more: G -> H.Answer -> Bool) -> Bool:
  match r:
    case H.Response{g, a}:
      collects.at(~G, g, H.Answer.checked(a), more)

# the loop sends a collect of the slot k
def Loop.collects(~C: Data, ~next: C -> H.Answer -> H.Action<C>, ~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, n: Nat, +h: H.Host<E, X>, act: H.Action<C>, +k: Nat) -> Bool:
  match n act:
    case 0n _:
      False{}
    case 1n+_ H.Action.done{_}:
      False{}
    case 1n+m H.Action.send{c, +q}:
      Bool.or(S.Request.is_collect(q, k), collects.next(~H.Host<E, X>, H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q), host => reply => Loop.collects(~C, ~next, ~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, m, host, next(c)(reply), k)))

# two runs that differ in the result of k alone end with the same answer, and their hosts differ in this result alone
def Same(~C: Data, ~next: C -> H.Answer -> H.Action<C>, ~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +n: Nat, +h: H.Host<E, X>, +act: H.Action<C>, +k: Nat, +x: X, +p0: H.Pulse<X>, +p: H.Pulse<X>) -> Data:
  S.Ex(H.Host<E, X>, g1 => S.Ex(H.Answer, a1 => K.P2({H.Loop(~C, ~next, ~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, n, F.Host.waits(~E, ~X, h, k, x, p0), act) == H.Response{F.Host.waits(~E, ~X, g1, k, x, p0), a1} : H.Response<H.Host<E, X>>}, {H.Loop(~C, ~next, ~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, n, F.Host.waits(~E, ~X, h, k, x, p), act) == H.Response{F.Host.waits(~E, ~X, g1, k, x, p), a1} : H.Response<H.Host<E, X>>})))

# the two parts of a request that hides the result
def hidden.rest(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, -h: H.Host<E, X>, -k: Nat, -x: X, -q: H.Request, u: Hi.Hidden(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, k, x, q)) -> H.Response<H.Host<E, X>>:
  (r, _) = u
  r

def hidden.same(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, -h: H.Host<E, X>, -k: Nat, -x: X, -q: H.Request, u: Hi.Hidden(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, k, x, q), +p: H.Pulse<X>) -> {H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, F.Host.waits(~E, ~X, h, k, x, p), q) == F.Response.waits(~E, ~X, hidden.rest(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, k, x, q, u), k, x, p) : H.Response<H.Host<E, X>>}:
  match u:
    case (r, f):
      f(p)

def answer.same(~C: Data, ~next: C -> H.Answer -> H.Action<C>, ~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, b: H.Answer, +n: Nat, +g: H.Host<E, X>, +c: C, +k: Nat, +x: X, +p0: H.Pulse<X>, +p: H.Pulse<X>,
  nc: {collects.at(~H.Host<E, X>, F.Host.waits(~E, ~X, g, k, x, p0), b, host => reply => Loop.collects(~C, ~next, ~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, n, host, next(c)(reply), k)) == False{} : Bool},
  go: @+b: H.Answer -> {Loop.collects(~C, ~next, ~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, n, F.Host.waits(~E, ~X, g, k, x, p0), next(c)(b), k) == False{} : Bool} -> Same(~C, ~next, ~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, n, g, next(c)(b), k, x, p0, p)) ->
  S.Ex(H.Host<E, X>, g1 => S.Ex(H.Answer, a1 => K.P2({H.Answer.next(~H.Host<E, X>, F.Host.waits(~E, ~X, g, k, x, p0), b, host => reply => H.Loop(~C, ~next, ~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, n, host, next(c)(reply))) == H.Response{F.Host.waits(~E, ~X, g1, k, x, p0), a1} : H.Response<H.Host<E, X>>}, {H.Answer.next(~H.Host<E, X>, F.Host.waits(~E, ~X, g, k, x, p), b, host => reply => H.Loop(~C, ~next, ~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, n, host, next(c)(reply))) == H.Response{F.Host.waits(~E, ~X, g1, k, x, p), a1} : H.Response<H.Host<E, X>>}))):
  match b:
    case H.Answer.ok{}:
      go(H.Answer.ok{})(nc)
    case H.Answer.links{+v}:
      go(H.Answer.links{v})(nc)
    case H.Answer.bit{+v}:
      go(H.Answer.bit{v})(nc)
    case H.Answer.output{+v, +u}:
      go(H.Answer.output{v, u})(nc)
    case H.Answer.region{+v}:
      go(H.Answer.region{v})(nc)
    case H.Answer.lost{}:
      go(H.Answer.lost{})(nc)
    case H.Answer.halt{+v}:
      go(H.Answer.halt{v})(nc)
    case H.Answer.yield{}:
      go(H.Answer.yield{})(nc)
    case H.Answer.out_of_memory{}:
      go(H.Answer.out_of_memory{})(nc)
    case H.Answer.out_of_stack{}:
      go(H.Answer.out_of_stack{})(nc)
    case H.Answer.refused{}:
      go(H.Answer.refused{})(nc)
    case H.Answer.no_result{}:
      go(H.Answer.no_result{})(nc)
    case H.Answer.trap{}:
      go(H.Answer.trap{})(nc)
    case H.Answer.unsupported{}:
      (g, (H.Answer.unsupported{}, ({==}, {==})))
    case H.Answer.not_done{}:
      (g, (H.Answer.not_done{}, ({==}, {==})))

def port.after(~E: Data, ~X: Data, +g: H.Host<E, X>, +k: Nat, +x: X, +p0: H.Pulse<X>, +pins: List<&2, H.Pin>, w: Re.Waits(~X, E, F.Host.waits(~E, ~X, g, k, x, p0), k, x, p0, pins)) -> {S.port(S.Host.ports(E, X, g), k) == Some{H.Port.running{pins}} : S.MP()}:
  %Co.waits.ports(~E, ~X, g, k, x, p0) : {S.port(_, k) == Some{H.Port.running{pins}} : S.MP()}
  Co.waits.port(~X, E, F.Host.waits(~E, ~X, g, k, x, p0), k, x, p0, pins, w)

def response.same(~C: Data, ~next: C -> H.Answer -> H.Action<C>, ~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, r: H.Response<H.Host<E, X>>, +ra: H.Response<H.Host<E, X>>, +rb: H.Response<H.Host<E, X>>, +n: Nat, +c: C, +k: Nat, +x: X, +p0: H.Pulse<X>, +p: H.Pulse<X>, +pins: List<&2, H.Pin>,
  +ea: {ra == F.Response.waits(~E, ~X, r, k, x, p0) : H.Response<H.Host<E, X>>}, eb: {rb == F.Response.waits(~E, ~X, r, k, x, p) : H.Response<H.Host<E, X>>}, w: Re.Waits(~X, E, S.Response.host(H.Host<E, X>, ra), k, x, p0, pins),
  nc: {collects.next(~H.Host<E, X>, ra, host => reply => Loop.collects(~C, ~next, ~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, n, host, next(c)(reply), k)) == False{} : Bool},
  go: @+g: H.Host<E, X> -> @+b: H.Answer -> {S.port(S.Host.ports(E, X, g), k) == Some{H.Port.running{pins}} : S.MP()} -> {Loop.collects(~C, ~next, ~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, n, F.Host.waits(~E, ~X, g, k, x, p0), next(c)(b), k) == False{} : Bool} -> Same(~C, ~next, ~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, n, g, next(c)(b), k, x, p0, p)) ->
  S.Ex(H.Host<E, X>, g1 => S.Ex(H.Answer, a1 => K.P2({H.Response.next(~H.Host<E, X>, ra, host => reply => H.Loop(~C, ~next, ~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, n, host, next(c)(reply))) == H.Response{F.Host.waits(~E, ~X, g1, k, x, p0), a1} : H.Response<H.Host<E, X>>}, {H.Response.next(~H.Host<E, X>, rb, host => reply => H.Loop(~C, ~next, ~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, n, host, next(c)(reply))) == H.Response{F.Host.waits(~E, ~X, g1, k, x, p), a1} : H.Response<H.Host<E, X>>}))):
  match r:
    case H.Response{+g, +a}:
      %Equal.sym(H.Response<H.Host<E, X>>, ra, F.Response.waits(~E, ~X, H.Response{g, a}, k, x, p0), ea) : S.Ex(H.Host<E, X>, g1 => S.Ex(H.Answer, a1 => K.P2({H.Response.next(~H.Host<E, X>, _, host => reply => H.Loop(~C, ~next, ~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, n, host, next(c)(reply))) == H.Response{F.Host.waits(~E, ~X, g1, k, x, p0), a1} : H.Response<H.Host<E, X>>}, {H.Response.next(~H.Host<E, X>, rb, host => reply => H.Loop(~C, ~next, ~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, n, host, next(c)(reply))) == H.Response{F.Host.waits(~E, ~X, g1, k, x, p), a1} : H.Response<H.Host<E, X>>})))
      %Equal.sym(H.Response<H.Host<E, X>>, rb, F.Response.waits(~E, ~X, H.Response{g, a}, k, x, p), eb) : S.Ex(H.Host<E, X>, g1 => S.Ex(H.Answer, a1 => K.P2({H.Response.next(~H.Host<E, X>, F.Response.waits(~E, ~X, H.Response{g, a}, k, x, p0), host => reply => H.Loop(~C, ~next, ~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, n, host, next(c)(reply))) == H.Response{F.Host.waits(~E, ~X, g1, k, x, p0), a1} : H.Response<H.Host<E, X>>}, {H.Response.next(~H.Host<E, X>, _, host => reply => H.Loop(~C, ~next, ~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, n, host, next(c)(reply))) == H.Response{F.Host.waits(~E, ~X, g1, k, x, p), a1} : H.Response<H.Host<E, X>>})))
      answer.same(~C, ~next, ~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, H.Answer.checked(a), n, g, c, k, x, p0, p, (%ea : {collects.next(~H.Host<E, X>, _, host => reply => Loop.collects(~C, ~next, ~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, n, host, next(c)(reply), k)) == False{} : Bool}; nc),
        +b => no => go(g)(b)(port.after(~E, ~X, g, k, x, p0, pins, (%ea : Re.Waits(~X, E, S.Response.host(H.Host<E, X>, _), k, x, p0, pins); w)))(no))

# LEMMA: while the slot k runs and the loop never collects it, its result changes nothing: every other answer, the end of the loop and the rest of the host are the same for each result, be it a reply, a halt or a trap
def uncollected.is_unseen(~C: Data, ~next: C -> H.Answer -> H.Action<C>, ~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, n: Nat, +h: H.Host<E, X>, act: H.Action<C>, +k: Nat, +x: X, +p0: H.Pulse<X>, +p: H.Pulse<X>, +pins: List<&2, H.Pin>, +runs: {S.port(S.Host.ports(E, X, h), k) == Some{H.Port.running{pins}} : S.MP()},
  +nc: {Loop.collects(~C, ~next, ~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, n, F.Host.waits(~E, ~X, h, k, x, p0), act, k) == False{} : Bool}) -> Same(~C, ~next, ~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, n, h, act, k, x, p0, p):
  match n act:
    case 0n H.Action.done{+a}:
      (h, (H.Answer.checked(a), ({==}, {==})))
    case 0n H.Action.send{_, _}:
      (h, (H.Answer.not_done{}, ({==}, {==})))
    case 1n+_ H.Action.done{+a}:
      (h, (H.Answer.checked(a), ({==}, {==})))
    case 1n+(+m) H.Action.send{+c, +q}:
      +no = Bo.or.f.l(S.Request.is_collect(q, k), collects.next(~H.Host<E, X>, H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, F.Host.waits(~E, ~X, h, k, x, p0), q), host => reply => Loop.collects(~C, ~next, ~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, m, host, next(c)(reply), k)), nc)
      response.same(~C, ~next, ~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, hidden.rest(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, k, x, q, Hi.result.is_hidden(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, k, x, q, pins, runs, no)), H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, F.Host.waits(~E, ~X, h, k, x, p0), q), H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, F.Host.waits(~E, ~X, h, k, x, p), q), m, c, k, x, p0, p, pins,
        hidden.same(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, k, x, q, Hi.result.is_hidden(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, k, x, q, pins, runs, no), p0), hidden.same(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, k, x, q, Hi.result.is_hidden(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, k, x, q, pins, runs, no), p),
        Re.step.waits(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, F.Host.waits(~E, ~X, h, k, x, p0), q, k, x, p0, pins, no, Co.waits.start(~E, ~X, h, k, x, p0, pins, runs)),
        Bo.or.f.r(S.Request.is_collect(q, k), collects.next(~H.Host<E, X>, H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, F.Host.waits(~E, ~X, h, k, x, p0), q), host => reply => Loop.collects(~C, ~next, ~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, m, host, next(c)(reply), k)), nc),
        +g => +b => run => nc1 => uncollected.is_unseen(~C, ~next, ~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, m, g, next(c)(b), k, x, p0, p, pins, run, nc1))

# LEMMA: the same from a launch on. z is the host after the launch with any result in the place of the one that drive gave
def Unseen(~C: Data, ~next: C -> H.Answer -> H.Action<C>, ~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +n: Nat, +g: H.Host<E, X>, +act: H.Action<C>, +k: Nat, +p: H.Pulse<X>) -> Data:
  S.Ex(H.Host<E, X>, z => S.Ex(X, x => S.Ex(H.Pulse<X>, p0 => K.P2({g == F.Host.waits(~E, ~X, z, k, x, p0) : H.Host<E, X>}, Same(~C, ~next, ~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, n, z, act, k, x, p0, p)))))

def put.unseen(~C: Data, ~next: C -> H.Answer -> H.Action<C>, ~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +n: Nat, +g: H.Host<E, X>, +act: H.Action<C>, +k: Nat, +x: X, +p0: H.Pulse<X>, +p: H.Pulse<X>, put: Co.Put(~E, ~X, g, k, x, p0), nc: {Loop.collects(~C, ~next, ~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, n, g, act, k) == False{} : Bool}) -> Unseen(~C, ~next, ~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, n, g, act, k, p):
  (+z, (+pins, (+e, +runs))) = put
  (z, (x, (p0, (e, uncollected.is_unseen(~C, ~next, ~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, n, z, act, k, x, p0, p, pins, runs, (%e : {Loop.collects(~C, ~next, ~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, n, _, act, k) == False{} : Bool}; nc))))))

def launched.unseen(~C: Data, ~next: C -> H.Answer -> H.Action<C>, ~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +n: Nat, +h: H.Host<E, X>, +g: H.Host<E, X>, +act: H.Action<C>, +k: Nat, +keep: List<&2, H.Range>, +i: H.Input, +p: H.Pulse<X>, l: Co.Launched(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, g, k, keep, i), nc: {Loop.collects(~C, ~next, ~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, n, g, act, k) == False{} : Bool}) -> Unseen(~C, ~next, ~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, n, g, act, k, p):
  (+e, (+w, (+x, (+bs, (+pins, (_, (+p0, (_, (put, _))))))))) = l
  put.unseen(~C, ~next, ~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, n, g, act, k, x, p0, p, put, nc)

def launch.is_unseen(~C: Data, ~next: C -> H.Answer -> H.Action<C>, ~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, +n: Nat, +h: H.Host<E, X>, +act: H.Action<C>, +k: Nat, +keep: List<&2, H.Range>, +drops: List<&2, H.Range>, +i: H.Input, +p: H.Pulse<X>,
  ok: {S.Answer.is_wrong(S.Response.answer(H.Host<E, X>, H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, H.Request.step{k, H.Change{keep, drops}, i}))) == False{} : Bool}, nc: {Loop.collects(~C, ~next, ~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, n, S.Host.step(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, H.Request.step{k, H.Change{keep, drops}, i}), act, k) == False{} : Bool}) ->
  Unseen(~C, ~next, ~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, n, S.Host.step(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, H.Request.step{k, H.Change{keep, drops}, i}), act, k, p):
  launched.unseen(~C, ~next, ~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, n, h, S.Host.step(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, H.Request.step{k, H.Change{keep, drops}, i}), act, k, keep, i, p, Co.step.launched(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, k, keep, drops, i, ok), nc)
