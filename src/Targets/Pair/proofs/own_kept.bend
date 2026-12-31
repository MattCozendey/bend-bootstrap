# Each run with low keeps the handle 0
# ====================================
#
# LEMMA session.holds: for each machine and each coordinator, from Low.start on, the host has the handle 0 after each number of rounds.
# LEMMA session.still: so there an empty part of the handle 0 changes nothing.

import Base
import ../../../Shared/tree.bend as Tr
import ../../../Shared/tree_nat.bend as Tn
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/tree_nat.bend as Tp
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../Model/host.bend as H
import ../Model/raw.bend as Raw
import ../control.bend as Ct
import ../low.bend as Lo
import ./own_held.bend as Hd
import ./own_keeps.bend as Ke

# the host after the operations of the request q
def msg(~X: Data, ~drive: H.Live -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~replay: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +p: Raw.Raw.Plan<X>, h: Raw.Raw.Host<X>, q: T.Bytes()) -> Maybe<&2, Raw.Raw.Host<X>>:
  Maybe.bind(&2, List<&2, Raw.Raw>, Raw.Raw.Host<X>, Maybe.bind(&2, List<&2, Nat>, List<&2, Raw.Raw>, Raw.Raw.read(q), ns => Raw.Raw.ops(ns)), os => Raw.Raw.all(~X, ~drive, ~read, ~replay, p, os, Some{h}))

def msg.holds(~X: Data, ~drive: H.Live -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~replay: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +p: Raw.Raw.Plan<X>, +h: Raw.Raw.Host<X>, +q: T.Bytes(), a: Ke.Asks(q), e: Hd.Held(X, h)) -> Hd.Holds(X, msg(~X, ~drive, ~read, ~replay, p, h, q)):
  match a:
    case Tuple{+os, Tuple{+er, +es}}:
      %Equal.sym(Maybe<&2, List<&2, Raw.Raw>>, Maybe.bind(&2, List<&2, Nat>, List<&2, Raw.Raw>, Raw.Raw.read(q), ns => Raw.Raw.ops(ns)), Some{os}, er) : Hd.Holds(X, Maybe.bind(&2, List<&2, Raw.Raw>, Raw.Raw.Host<X>, _, os => Raw.Raw.all(~X, ~drive, ~read, ~replay, p, os, Some{h})))
      Hd.all.holds(~X, ~drive, ~read, ~replay, p, os, Some{h}, es, e)

# as Raw.turn, but it gives a host
def went(-X: Data, m: Maybe<&2, Raw.Raw.Host<X>>, more: Raw.Raw.Host<X> -> T.Bytes() -> Maybe<&2, Raw.Raw.Host<X>>) -> Maybe<&2, Raw.Raw.Host<X>>:
  match m:
    case Some{Raw.Raw.Host{ss, m, top, i, qs, vs, out}}: more(Raw.Raw.Host{ss, m, top, i, qs, vs, Nil{}})(Raw.Raw.write(out))
    case None{}: None{}

# the host after n rounds from h, or at the end of the run when that comes before. None: a request had no meaning
def after(~X: Data, ~drive: H.Live -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~replay: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~S: Data, ~step: S -> T.Bytes() -> H.Pulse<S>, n: Nat, +p: Raw.Raw.Plan<X>, h: Raw.Raw.Host<X>, turn: H.Pulse<S>) -> Maybe<&2, Raw.Raw.Host<X>>:
  match n turn:
    case 0n _: Some{h}
    case 1n+_ H.Pulse.end{_, _}: Some{h}
    case 1n+k H.Pulse.reply{+s, q}: went(X, msg(~X, ~drive, ~read, ~replay, p, h, q), v => a => after(~X, ~drive, ~read, ~replay, ~S, ~step, k, p, v, step(s)(a)))

# the host at the start of a run on the input i (Raw.session)
def first(-X: Data, i: T.Bytes(), vs: List<&2, Raw.Raw.Seen>) -> Raw.Raw.Host<X>:
  Raw.Raw.Host{Tr.Tree.none{}, Tn.Tree.nat.add(~T.Bytes(), Tr.Tree.none{}, 0n, i), 1n, Nil{}, Nil{}, vs, Nil{}}

def first.held(-X: Data, +i: T.Bytes(), -vs: List<&2, Raw.Raw.Seen>) -> Hd.Held(X, first(X, i, vs)):
  %Equal.sym(Maybe<&2, T.Bytes()>, Tn.Tree.nat.get(~T.Bytes(), Tn.Tree.nat.add(~T.Bytes(), Tr.Tree.none{}, 0n, i), 0n), Some{i}, Tp.get.same(~T.Bytes(), Tr.Tree.none{}, 0n, i)) : {Maybe.is_some(&2, T.Bytes(), _) == True{} : Bool}
  {==}

def went.holds(-X: Data, m: Maybe<&2, Raw.Raw.Host<X>>, -more: Raw.Raw.Host<X> -> T.Bytes() -> Maybe<&2, Raw.Raw.Host<X>>, e: Hd.Holds(X, m), r: @+v: Raw.Raw.Host<X> -> @+a: T.Bytes() -> Hd.Held(X, v) -> Hd.Holds(X, more(v)(a))) -> Hd.Holds(X, went(X, m, more)):
  match m:
    case None{}: Unit{}
    case Some{Raw.Raw.Host{+ss, +m, +top, +i, +qs, +vs, +out}}: r(Raw.Raw.Host{ss, m, top, i, qs, vs, Nil{}})(Raw.Raw.write(out))(e)

def after.holds(~X: Data, ~drive: H.Live -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~replay: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, n: Nat, +p: Raw.Raw.Plan<X>, +h: Raw.Raw.Host<X>, turn: H.Pulse<Lo.Low<C>>, e: Hd.Held(X, h), +k: Ke.KeepP(C, turn)) -> Hd.Holds(X, after(~X, ~drive, ~read, ~replay, ~Lo.Low<C>, ~Lo.Low.step(~C, ~next), n, p, h, turn)):
  match n turn:
    case 0n H.Pulse.reply{_, _}: e
    case 0n H.Pulse.end{_, _}: e
    case 1n+_ H.Pulse.end{_, _}: e
    case 1n+(+n) H.Pulse.reply{+s, +q}:
      went.holds(X, msg(~X, ~drive, ~read, ~replay, p, h, q), v => a => after(~X, ~drive, ~read, ~replay, ~Lo.Low<C>, ~Lo.Low.step(~C, ~next), n, p, v, Lo.Low.step(~C, ~next, s, a)), msg.holds(~X, ~drive, ~read, ~replay, p, h, q, K.p2.snd(Ke.KeepS(C, s), Ke.Asks(q), k), e),
        +v => +a => e2 => after.holds(~X, ~drive, ~read, ~replay, ~C, ~next, n, p, v, Lo.Low.step(~C, ~next, s, a), e2, Ke.step.keeps(~C, ~next, s, a, K.p2.fst(Ke.KeepS(C, s), Ke.Asks(q), k))))

# the host of the run from Low.start, after n rounds
def session(~X: Data, ~drive: H.Live -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~replay: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, n: Nat, +p: Raw.Raw.Plan<X>, +i: T.Bytes(), vs: List<&2, Raw.Raw.Seen>, act: H.Action<C>, links: Ct.Links()) -> Maybe<&2, Raw.Raw.Host<X>>:
  after(~X, ~drive, ~read, ~replay, ~Lo.Low<C>, ~Lo.Low.step(~C, ~next), n, p, first(X, i, vs), Lo.Low.step(~C, ~next, Lo.Low.start(~C, act, links), Raw.Raw.write([Raw.Raw.size(i)])))

# LEMMA
def session.holds(~X: Data, ~drive: H.Live -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~replay: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +n: Nat, +p: Raw.Raw.Plan<X>, +i: T.Bytes(), +vs: List<&2, Raw.Raw.Seen>, +act: H.Action<C>, +links: Ct.Links()) -> Hd.Holds(X, session(~X, ~drive, ~read, ~replay, ~C, ~next, n, p, i, vs, act, links)):
  after.holds(~X, ~drive, ~read, ~replay, ~C, ~next, n, p, first(X, i, vs), Lo.Low.step(~C, ~next, Lo.Low.start(~C, act, links), Raw.Raw.write([Raw.Raw.size(i)])), first.held(X, i, vs),
    Ke.step.keeps(~C, ~next, Lo.Low.start(~C, act, links), Raw.Raw.write([Raw.Raw.size(i)]), Ke.start.keeps(~C, act, links)))

# LEMMA
def session.still(~X: Data, ~drive: H.Live -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~replay: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +n: Nat, +p: Raw.Raw.Plan<X>, +i: T.Bytes(), +vs: List<&2, Raw.Raw.Seen>, +act: H.Action<C>, +links: Ct.Links(), +h: Raw.Raw.Host<X>,
  e: {session(~X, ~drive, ~read, ~replay, ~C, ~next, n, p, i, vs, act, links) == Some{h} : Maybe<&2, Raw.Raw.Host<X>>}) -> {Raw.Raw.one(~X, ~drive, ~read, ~replay, p, h, Raw.Raw.part{0n, 0n, 0n}) == Some{h} : Maybe<&2, Raw.Raw.Host<X>>}:
  Hd.part.still(~X, ~drive, ~read, ~replay, p, h, (%e : Hd.Holds(X, _); session.holds(~X, ~drive, ~read, ~replay, ~C, ~next, n, p, i, vs, act, links)))

# A use with a small machine and a small coordinator, since a template that nothing uses is not checked
# ------------------------------------------------------------------------------------------------------

def small.next(c: Nat, a: H.Answer) -> H.Action<Nat>:
  match c:
    case 0n: H.Action.done{a}
    case 1n+k: H.Action.send{k, H.Request.initial{}}

def small.still(+n: Nat, +p: Raw.Raw.Plan<Unit>, +i: T.Bytes(), +vs: List<&2, Raw.Raw.Seen>, +act: H.Action<Nat>, +links: Ct.Links(), +h: Raw.Raw.Host<Unit>,
  e: {session(~Unit, ~Hd.small.drive, ~Hd.small.read, ~Hd.small.replay, ~Nat, ~small.next, n, p, i, vs, act, links) == Some{h} : Maybe<&2, Raw.Raw.Host<Unit>>}) ->
  {Raw.Raw.one(~Unit, ~Hd.small.drive, ~Hd.small.read, ~Hd.small.replay, p, h, Raw.Raw.part{0n, 0n, 0n}) == Some{h} : Maybe<&2, Raw.Raw.Host<Unit>>}:
  session.still(~Unit, ~Hd.small.drive, ~Hd.small.read, ~Hd.small.replay, ~Nat, ~small.next, n, p, i, vs, act, links, h, e)
