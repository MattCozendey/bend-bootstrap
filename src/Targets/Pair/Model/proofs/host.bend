# The states of the host of a pair, and what one request does to them
# ==================================================================

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/tree_nat.bend as Tn
import ../../../../Shared/proofs/kit.bend as K
import ../../../shared/target.bend as T
import ../../../shared/reach.bend as R
import ../../../shared/outcome.bend as Oc
import ../host.bend as H

def Ex(-A: Data, -P: @-x: A -> Data) -> Data:
  Sigma<&2, &2, A, x => P(x)>

def Any(-A: Data, -B: Data) -> Data:
  Either<&2, &2, A, B>

def MP() -> Data:
  Maybe<&2, H.Port>

def Actors(-X: Data) -> Data:
  Tr.Tree<Maybe<&2, H.Actor<X>>>

def port(ps: H.Ports(), k: Nat) -> MP():
  Tn.Tree.nat.get(~H.Port, ps, k)

def actor(~X: Data, xs: Actors(X), k: Nat) -> Maybe<&2, H.Actor<X>>:
  Tn.Tree.nat.get(~H.Actor<X>, xs, k)

# The states
# ----------

def Response.host(-H: Data, r: H.Response<H>) -> H:
  match r:
    case H.Response{h, _}:
      h

def Response.answer(-H: Data, r: H.Response<H>) -> H.Answer:
  match r:
    case H.Response{_, a}:
      a

def Host.env(-E: Data, -X: Data, h: H.Host<E, X>) -> E:
  match h:
    case H.Host{e, _, _}:
      e

def Host.ports(-E: Data, -X: Data, h: H.Host<E, X>) -> H.Ports():
  match h:
    case H.Host{_, ps, _}:
      ps

def Host.actors(-E: Data, -X: Data, h: H.Host<E, X>) -> Actors(X):
  match h:
    case H.Host{_, _, xs}:
      xs

def Host.step(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> H.Pulse<X>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, h: H.Host<E, X>, q: H.Request) -> H.Host<E, X>:
  Response.host(H.Host<E, X>, H.Host.perform(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, q))

# the state after the requests qs, the last one first
def Host.after(~E: Data, ~X: Data, ~registry: E -> H.Regions(), ~change: E -> H.Change -> Maybe<&2, E>, ~route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~start: E -> Nat -> Maybe<&2, X>, ~drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> H.Pulse<X>, ~publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, ~ask: E -> T.Bytes() -> H.Response<E>, ~external: E -> H.Request -> H.Response<E>, h: H.Host<E, X>, qs: List<&2, H.Request>) -> H.Host<E, X>:
  match qs:
    case Nil{}:
      h
    case Con{q, before}:
      Host.step(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, Host.after(~E, ~X, ~registry, ~change, ~route, ~read, ~local, ~start, ~drive, ~publish, ~ask, ~external, h, before), q)

# a host with no slot in use
def Host.opened(-E: Data, -X: Data, e: E) -> H.Host<E, X>:
  H.Host{e, Tr.Tree.none{}, Tr.Tree.none{}}

def Answer.is_wrong(a: H.Answer) -> Bool:
  match a:
    case H.Answer.unsupported{}:
      True{}
    case H.Answer.trap{}:
      True{}
    case H.Answer.not_done{}:
      True{}
    case H.Answer.no_result{}:
      True{}
    case _:
      False{}

def Outcome.is_wrong(o: Oc.Outcome) -> Bool:
  match o:
    case Oc.Outcome.unsupported{}:
      True{}
    case Oc.Outcome.trap{}:
      True{}
    case Oc.Outcome.not_done{}:
      True{}
    case Oc.Outcome.no_result{}:
      True{}
    case _:
      False{}

def Pulse.is_wrong(-X: Data, p: H.Pulse<X>) -> Bool:
  match p:
    case H.Pulse.reply{_, _}:
      False{}
    case H.Pulse.end{_, o}:
      Outcome.is_wrong(o)

def Request.is_collect(q: H.Request, k: Nat) -> Bool:
  match q:
    case H.Request.collect{j}:
      Nat.is_eq(j, k)
    case _:
      False{}

def Request.is_stop(q: H.Request, k: Nat) -> Bool:
  match q:
    case H.Request.stop{j}:
      Nat.is_eq(j, k)
    case _:
      False{}

def Request.is_step(q: H.Request) -> Bool:
  match q:
    case H.Request.step{_, _, _}:
      True{}
    case _:
      False{}

# What a request does to the table of the ranges
# ----------------------------------------------

type Moved<-E: Data, -X: Data, -change: E -> H.Change -> Maybe<&2, E>, -publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>,
  -ask: E -> T.Bytes() -> H.Response<E>, -external: E -> H.Request -> H.Response<E>, -e: E, -g: E> is Data:
  Moved.change{c: H.Change, by: {change(e)(c) == Some{g} : Maybe<&2, E>}}
  Moved.ask{bs: T.Bytes(), a: H.Answer, by: {ask(e)(bs) == H.Response{g, a} : H.Response<E>}}
  Moved.other{q: H.Request, a: H.Answer, by: {external(e)(q) == H.Response{g, a} : H.Response<E>}}
  Moved.publish{k: Nat, ps: H.Ports(), p: H.Pulse<X>, a: H.Answer, by: {publish(e)(k)(ps)(p) == H.Response{g, a} : H.Response<E>}}

def Moved.is_publish(-E: Data, -X: Data, -registry: E -> H.Regions(), -change: E -> H.Change -> Maybe<&2, E>, -route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, -read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, -local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, -start: E -> Nat -> Maybe<&2, X>, -drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> H.Pulse<X>, -publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, -ask: E -> T.Bytes() -> H.Response<E>, -external: E -> H.Request -> H.Response<E>, -e: E, -g: E, m: Moved<E, X, change, publish, ask, external, e, g>) -> Bool:
  match m:
    case Moved.publish{_, _, _, _, _}:
      True{}
    case _:
      False{}

# the owner o has the bytes from a to a + n under a range of the table
def Named(t: H.Regions(), +o: Maybe<&2, Nat>, +a: Nat, +n: Nat) -> Data:
  Ex(H.Range, r => Ex(Nat, v => {H.Range.lookup(r, t) == Some{H.Backing{o, v, a, n}} : Maybe<&2, H.Backing>}))

# The views and the ports
# -----------------------

# the views pins, of the machine in slot k, turn the ports ps into qs
def Bound(+t: H.Regions(), +k: Nat, +ps: H.Ports(), pins: List<&2, H.Pin>, +qs: H.Ports()) -> Data:
  match pins:
    case Nil{}:
      {ps == qs : H.Ports()}
    case Con{H.Pin{+o, +a, +n, True{}}, rest}:
      Ex(H.Ports(), ms => Ex(Nat, c => K.P2(Bound(t, k, ps, rest, ms), K.P2(Named(t, Some{o}, a, n), K.P2({Nat.is_eq(k, o) == False{} : Bool},
        K.P2({port(ms, o) == Some{H.Port.idle{c}} : MP()}, {qs == Tn.Tree.nat.add(~H.Port, ms, o, H.Port.idle{1n+c}) : H.Ports()}))))))
    case Con{H.Pin{+o, +a, +n, False{}}, rest}:
      K.P2(Bound(t, k, ps, rest, qs), K.P2(Named(t, Some{o}, a, n), {Nat.is_eq(k, o) == False{} : Bool}))

# each owner of the views pins has a machine
def Viewed(~X: Data, +xs: Actors(X), pins: List<&2, H.Pin>) -> Data:
  match pins:
    case Nil{}:
      Unit
    case Con{H.Pin{+o, _, _, _}, rest}:
      K.P2(Ex(H.Actor<X>, y => {actor(~X, xs, o) == Some{y} : Maybe<&2, H.Actor<X>>}), Viewed(~X, xs, rest))

# the end of the views pins turns the ports ps into qs
def Freed(pins: List<&2, H.Pin>, +ps: H.Ports(), +qs: H.Ports()) -> Data:
  match pins:
    case Nil{}:
      {ps == qs : H.Ports()}
    case Con{H.Pin{_, _, _, False{}}, rest}:
      Freed(rest, ps, qs)
    case Con{H.Pin{+o, _, _, True{}}, rest}:
      Ex(Nat, c => K.P2({port(ps, o) == Some{H.Port.idle{1n+c}} : MP()}, Freed(rest, Tn.Tree.nat.add(~H.Port, ps, o, H.Port.idle{c}), qs)))

# What a request does to a host
# -----------------------------

def Actors.end(~X: Data, xs: Actors(X), k: Nat) -> Actors(X):
  Tn.Tree.nat.set(~Maybe<&2, H.Actor<X>>, ~None{}, xs, k, None{})

# the actor after its slice p from the state before
def Actors.settle(~X: Data, xs: Actors(X), k: Nat, before: X, p: H.Pulse<X>) -> Actors(X):
  match p:
    case H.Pulse.reply{x, _}:
      Tn.Tree.nat.add(~H.Actor<X>, xs, k, H.Actor{x, None{}})
    case H.Pulse.end{_, _}:
      Tn.Tree.nat.add(~H.Actor<X>, xs, k, H.Actor.ended{before})

type Move<-E: Data, -X: Data, -registry: E -> H.Regions(), -change: E -> H.Change -> Maybe<&2, E>, -route: E -> Nat -> Nat -> Maybe<&2, R.Reach>, -read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, -local: E -> Nat -> Nat -> Maybe<&2, T.Bytes()>, -start: E -> Nat -> Maybe<&2, X>, -drive: E -> Nat -> H.Live -> Bool -> X -> T.Bytes() -> H.Pulse<X>, -publish: E -> Nat -> H.Ports() -> H.Pulse<X> -> H.Response<E>, -ask: E -> T.Bytes() -> H.Response<E>, -external: E -> H.Request -> H.Response<E>, -e: E, -ps: H.Ports(), -xs: Actors(X), -q: H.Request, -r: H.Response<H.Host<E, X>>> is Data:
  # nothing, and a wrong answer
  Move.none{a: H.Answer, w: {Answer.is_wrong(a) == True{} : Bool}, er: {r == H.Response{H.Host{e, ps, xs}, a} : H.Response<H.Host<E, X>>}}
  Move.env{nl: {Request.is_step(q) == False{} : Bool}, g: E, a: H.Answer, m: Ex(Moved<E, X, change, publish, ask, external, e, g>, m => {Moved.is_publish(E, X, registry, change, route, read, local, start, drive, publish, ask, external, e, g, m) == False{} : Bool}), er: {r == H.Response{H.Host{g, ps, xs}, a} : H.Response<H.Host<E, X>>}}
  Move.open{nl: {Request.is_step(q) == False{} : Bool}, k: Nat, x: X, got: {start(e)(k) == Some{x} : Maybe<&2, X>}, no: {port(ps, k) == None{} : MP()},
    er: {r == H.Response{H.Host{e, Tn.Tree.nat.add(~H.Port, ps, k, H.Port.idle{0n}), Tn.Tree.nat.add(~H.Actor<X>, xs, k, H.Actor{x, None{}})}, H.Answer.ok{}} : H.Response<H.Host<E, X>>}}
  Move.lost{nl: {Request.is_step(q) == False{} : Bool}, k: Nat, no: {port(ps, k) == None{} : MP()},
    er: {r == H.Response{H.Host{e, Tn.Tree.nat.add(~H.Port, ps, k, H.Port.idle{0n}), xs}, H.Answer.lost{}} : H.Response<H.Host<E, X>>}}
  Move.launch{k: Nat, c: H.Change, i: H.Input, qe: {q == H.Request.step{k, c, i} : H.Request}, e1: E, e2: E, x: X, p: H.Pulse<X>, mapped: Bool, bs: T.Bytes(), pins: List<&2, H.Pin>, qs: H.Ports(),
    m1: Ex(H.Change, d => {change(e)(d) == Some{e1} : Maybe<&2, E>}), m2: Ex(H.Change, d => {change(e1)(d) == Some{e2} : Maybe<&2, E>}),
    idle: {port(ps, k) == Some{H.Port.idle{0n}} : MP()}, cur: {actor(~X, xs, k) == Some{H.Actor{x, None{}}} : Maybe<&2, H.Actor<X>>}, bound: Bound(registry(e1), k, ps, pins, qs), seen: Viewed(~X, xs, pins),
    ran: {p == drive(e1)(k)(H.Live{k, registry(e1), ps})(mapped)(x)(bs) : H.Pulse<X>}, fine: {Pulse.is_wrong(X, p) == False{} : Bool},
    er: {r == H.Response{H.Host{e2, Tn.Tree.nat.add(~H.Port, qs, k, H.Port.running{pins}), Tn.Tree.nat.add(~H.Actor<X>, xs, k, H.Actor{x, Some{p}})}, H.Answer.ok{}} : H.Response<H.Host<E, X>>}}
  Move.collect{nl: {Request.is_step(q) == False{} : Bool}, k: Nat, qe: {q == H.Request.collect{k} : H.Request}, x: X, p: H.Pulse<X>, pins: List<&2, H.Pin>, qs: H.Ports(), g: E, a: H.Answer,
    cur: {actor(~X, xs, k) == Some{H.Actor{x, Some{p}}} : Maybe<&2, H.Actor<X>>}, runs: {port(ps, k) == Some{H.Port.running{pins}} : MP()},
    freed: Freed(pins, Tn.Tree.nat.add(~H.Port, ps, k, H.Port.idle{0n}), qs), by: {publish(e)(k)(qs)(p) == H.Response{g, a} : H.Response<E>},
    er: {r == H.Response{H.Host{g, qs, Actors.settle(~X, xs, k, x, p)}, a} : H.Response<H.Host<E, X>>}}
  Move.stop{nl: {Request.is_step(q) == False{} : Bool}, k: Nat, qe: {q == H.Request.stop{k} : H.Request}, idle: {port(ps, k) == Some{H.Port.idle{0n}} : MP()}, free: {H.Ports.has(ps, k) == False{} : Bool}, er: {r == H.Response{H.Host{e, ps, Actors.end(~X, xs, k)}, H.Answer.ok{}} : H.Response<H.Host<E, X>>}}
