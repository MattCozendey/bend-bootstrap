# The pair with the module of its coordinator, and the pair with the steps that the module is made of
# ===================================================================================================

import Base
import ../../Wasm/Model/impl.bend as W
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../instances.bend as I
import ../steps.bend as St
import ./host.bend as H
import ./raw.bend as Raw
import ./follows.bend as F
import ./module.bend as Mo

def drive(l: H.Live, x: I.X, bs: T.Bytes()) -> Maybe<&2, H.Pulse<I.X>>:
  I.step(l, False{}, x, bs)

# the run with the module m
def run(g: Nat, m: Mo.Module, p: Raw.Raw.Plan<I.X>, vs: List<&2, Raw.Raw.Seen>) -> Oc.Outcome:
  Raw.Raw.session(~I.X, ~drive, ~I.read, ~I.restore, ~Mo.Module, ~Mo.Module.next, g, m, p, vs)

# the run with the steps, which end with o after n inputs
def run.stopped(g: Nat, n: Nat, o: Oc.Outcome, p: Raw.Raw.Plan<I.X>, vs: List<&2, Raw.Raw.Seen>) -> Oc.Outcome:
  Raw.Raw.session(~I.X, ~drive, ~I.read, ~I.restore, ~F.Cut<St.State>, ~(k => x => F.Cut.next(~St.State, ~St.step, k, x)), g, F.Cut{n, o, St.start()}, p, vs)

# the inputs of the steps in their run when nothing stops them, and what a module says to them
def heard(g: Nat, p: Raw.Raw.Plan<I.X>, vs: List<&2, Raw.Raw.Seen>) -> List<&2, T.Bytes()>:
  F.heard(~I.X, ~drive, ~I.read, ~I.restore, ~St.State, ~St.step, g, St.start(), p, vs)

def says(as: List<&2, T.Bytes()>, m: Mo.Module) -> List<&2, F.Said>:
  F.talk(~Mo.Module, ~Mo.Module.next, as, m)

# the same for the steps, from the state s
def steps.one(turn: H.Pulse<St.State>, more: St.State -> List<&2, F.Said>) -> List<&2, F.Said>:
  match turn:
    case H.Pulse.reply{s, q}: Con{F.Said.asks{q}, more(s)}
    case H.Pulse.end{_, o}: [F.Said.ends{o}]

def steps.from(as: List<&2, T.Bytes()>, s: St.State) -> List<&2, F.Said>:
  match as:
    case Nil{}: Nil{}
    case Con{a, rest}: steps.one(St.step(s, a), t => steps.from(rest, t))

def steps(as: List<&2, T.Bytes()>) -> List<&2, F.Said>:
  steps.from(as, St.start())

# how many inputs the module answers before it stops without a result, these inputs, and how it stops
def count(g: Nat, +m: Mo.Module, p: Raw.Raw.Plan<I.X>, vs: List<&2, Raw.Raw.Seen>) -> Nat:
  F.Cut.count(says(heard(g, p, vs), m))

def stop(g: Nat, +m: Mo.Module, p: Raw.Raw.Plan<I.X>, vs: List<&2, Raw.Raw.Seen>) -> Oc.Outcome:
  F.Cut.last(says(heard(g, p, vs), m))

def answered(+g: Nat, +m: Mo.Module, +p: Raw.Raw.Plan<I.X>, +vs: List<&2, Raw.Raw.Seen>) -> List<&2, T.Bytes()>:
  List.take(&2, T.Bytes(), heard(g, p, vs), count(g, m, p, vs))

# what a program says that ends so
def asks(qs: List<&2, T.Bytes()>, end: List<&2, F.Said>) -> List<&2, F.Said>:
  match qs:
    case Nil{}: end
    case Con{q, rest}: Con{F.Said.asks{q}, asks(rest, end)}

def words(o: Oc.Outcome) -> List<&2, F.Said>:
  match o:
    case Oc.Outcome.halt{qs, bs}: asks(qs, [F.Said.ends{Oc.Outcome.halt{Nil{}, bs}}])
    case Oc.Outcome.yield{qs}: asks(qs, Nil{})
    case _: Nil{}

def is_done(o: Oc.Outcome) -> Bool:
  match o:
    case Oc.Outcome.not_done{}: False{}
    case _: True{}

def is_trace(o: Oc.Outcome) -> Bool:
  match o:
    case Oc.Outcome.halt{_, _}: True{}
    case Oc.Outcome.yield{_}: True{}
    case _: False{}

# LAW, the pair that ships: any module, fuel and engine. The inputs that the module answers are i and rs, or none. When the steps say
# to them what the session of the module says, the run with the module is the run with the steps, which end where the module does
law shipped_is_stopped:
  for +g: Nat
  for +f: Nat
  for +w: T.Bytes()
  for +e: W.Wasm.Engine
  for +p: Raw.Raw.Plan<I.X>
  for +vs: List<&2, Raw.Raw.Seen>
  for +i: T.Bytes()
  for +rs: List<&2, T.Bytes()>
  for +hears: {answered(g, Mo.Module.new{f, w, e}, p, vs) == Con{i, rs} : List<&2, T.Bytes()>}
  for +same: {steps(Con{i, rs}) == words(W.Wasm.run_session(f, w, i, rs, e)) : List<&2, F.Said>}
  {run(g, Mo.Module.new{f, w, e}, p, vs) == run.stopped(g, count(g, Mo.Module.new{f, w, e}, p, vs), stop(g, Mo.Module.new{f, w, e}, p, vs), p, vs) : Oc.Outcome}

# LAW, and when it answers none
law shipped_is_silent:
  for +g: Nat
  for +m: Mo.Module
  for +p: Raw.Raw.Plan<I.X>
  for +vs: List<&2, Raw.Raw.Seen>
  for +hears: {answered(g, m, p, vs) == Nil{} : List<&2, T.Bytes()>}
  {run(g, m, p, vs) == run.stopped(g, count(g, m, p, vs), stop(g, m, p, vs), p, vs) : Oc.Outcome}

# LAW, the session of the module gives a trace for the inputs that it answers
law answers_are_a_trace:
  for +g: Nat
  for +f: Nat
  for +w: T.Bytes()
  for +e: W.Wasm.Engine
  for +p: Raw.Raw.Plan<I.X>
  for +vs: List<&2, Raw.Raw.Seen>
  for +i: T.Bytes()
  for +rs: List<&2, T.Bytes()>
  for +hears: {answered(g, Mo.Module.new{f, w, e}, p, vs) == Con{i, rs} : List<&2, T.Bytes()>}
  {is_trace(W.Wasm.run_session(f, w, i, rs, e)) == True{} : Bool}

# LAW, a module whose fuel is enough for all inputs of the steps does not stop the pair by its fuel
law enough_fuel_does_not_stop:
  for +g: Nat
  for +f: Nat
  for +w: T.Bytes()
  for +e: W.Wasm.Engine
  for +p: Raw.Raw.Plan<I.X>
  for +vs: List<&2, Raw.Raw.Seen>
  for +i: T.Bytes()
  for +rs: List<&2, T.Bytes()>
  for +hears: {heard(g, p, vs) == Con{i, rs} : List<&2, T.Bytes()>}
  for +done: {is_done(W.Wasm.run_session(f, w, i, rs, e)) == True{} : Bool}
  {is_done(stop(g, Mo.Module.new{f, w, e}, p, vs)) == True{} : Bool}

# LAW, a step gives a request, or a result of bytes and no requests with it
law a_step_asks_or_ends:
  for +s: St.State
  for +a: T.Bytes()
  Either<Sigma<St.State, t => Sigma<T.Bytes(), q => {St.step(s, a) == H.Pulse.reply{t, q} : H.Pulse<St.State>}>>,
    Sigma<St.State, t => Sigma<T.Bytes(), bs => {St.step(s, a) == H.Pulse.end{t, Oc.Outcome.halt{Nil{}, bs}} : H.Pulse<St.State>}>>>
