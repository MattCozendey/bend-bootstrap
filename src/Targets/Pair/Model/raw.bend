# raw: what the host of a pair does for its coordinator
# =====================================================
#
# The coordinator is a program of ours on a machine of its own. Each of its requests is a list of the operations below, which
# the host does in this order, and the next input is the list of what they answer. Its result says how the run ends (Raw.end).
# All of them are numbers, each one as Field.put writes it. Values never pass through here: a handle names bytes in the memory
# of the host, which do not change until free. Handle 0 is the input of the session, and each new one is one more than the last.
# A free of a freed handle or a use of it, a range that is not inside of its bytes, and a slot in the wrong state have no
# meaning: the run ends as unsupported.

import Base
import ../../../Shared/tree.bend as Tr
import ../../../Shared/tree_nat.bend as Tn
import ../../../Shared/shared.bend as Sd
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ./host.bend as H
import ./impl.bend as F

type Raw is Data:
  # a machine for the program of the slot, once for each slot. Answers 1, or 0 when there is none
  Raw.open{slot: Nat}
  # the next byte of the input of the next run, and the next bytes of it from a handle
  Raw.byte{b: Nat}
  Raw.part{h: Nat, at: Nat, size: Nat}
  # starts a step of the slot on a copy of that input, and goes on at once
  Raw.run{slot: Nat}
  # waits for the end of the step, which counts only then. Answers Raw.stop, or 9 when the machine is lost
  Raw.wait{slot: Nat}
  # a new handle of a copy of bytes in the memory of a slot whose last step ended with a request
  Raw.copy{slot: Nat, at: Nat, size: Nat}
  Raw.free{h: Nat}
  # frees the memory of the slot, or when a step still runs, at the end of that step
  Raw.close{slot: Nat}
  # sends a request to the user. Answers 1, the size of the response and a new handle of it, or 0 when there is none
  Raw.ask{h: Nat, at: Nat, size: Nat}
  # runs the ordinary program from its start to its end. A request that was sent already is not sent again. Answers Raw.stop
  Raw.replay{}
  # whether to offer the next call of the slot, and a mark of now
  Raw.offer{slot: Nat}
  # whether the step of the slot has ended. until first waits for that, at most as long as main ran since the mark
  Raw.ended{slot: Nat}
  Raw.until{slot: Nat, main: Nat, mark: Nat}

# what the machines decide, one for each wait (whether it is lost), offer, ended and until
type Raw.Seen is Data:
  Raw.Seen{yes: Bool, mark: Nat}

type Raw.Slot<-X: Data> is Data:
  Raw.Slot.idle{x: X}
  Raw.Slot.busy{p: H.Pulse<X>}
  Raw.Slot.over{}

type Raw.Plan<-X: Data> is Data:
  Raw.Plan{roles: Tr.Tree<Maybe<&2, X>>, ordinary: X, input: T.Bytes(), replies: List<&2, T.Bytes()>}

# top: the next handle. input: of the next run, so far. asked: the requests that were sent, the last one first. out: the
# answers so far
type Raw.Host<-X: Data> is Data:
  Raw.Host{slots: Tr.Tree<Maybe<&2, Raw.Slot<X>>>, held: Tr.Tree<Maybe<&2, T.Bytes()>>, top: Nat, input: T.Bytes(),
    asked: List<&2, T.Bytes()>, seen: List<&2, Raw.Seen>, out: List<&2, Nat>}

def Raw.size(bs: T.Bytes()) -> Nat:
  List.length(&2, Word(8n), bs)

def Raw.numbers(bs: T.Bytes()) -> List<&2, Nat>:
  match bs:
    case Nil{}: Nil{}
    case Con{b, rest}: Con{Word.to_nat(8n, b), Raw.numbers(rest)}

def Raw.say(~X: Data, h: Raw.Host<X>, ns: List<&2, Nat>) -> Maybe<&2, Raw.Host<X>>:
  match h:
    case Raw.Host{ss, m, top, i, qs, vs, out}: Some{Raw.Host{ss, m, top, i, qs, vs, List.append(&2, Nat, out, ns)}}

def Raw.hold(~X: Data, h: Raw.Host<X>, bs: T.Bytes(), ns: List<&2, Nat>) -> Maybe<&2, Raw.Host<X>>:
  match h:
    case Raw.Host{ss, m, +top, i, qs, vs, out}:
      Raw.say(~X, Raw.Host{ss, Tn.Tree.nat.add(~T.Bytes(), m, top, bs), 1n+top, i, qs, vs, out}, ns)

def Raw.set(~X: Data, h: Raw.Host<X>, k: Nat, s: Raw.Slot<X>) -> Raw.Host<X>:
  match h:
    case Raw.Host{ss, m, top, i, qs, vs, out}: Raw.Host{Tn.Tree.nat.add(~Raw.Slot<X>, ss, k, s), m, top, i, qs, vs, out}

def Raw.slot(~X: Data, h: Raw.Host<X>, k: Nat) -> Maybe<&2, Raw.Slot<X>>:
  match h:
    case Raw.Host{ss, _, _, _, _, _, _}: Tn.Tree.nat.get(~Raw.Slot<X>, ss, k)

def Raw.take(~X: Data, h: Raw.Host<X>, k: Nat, +a: Nat, +n: Nat) -> Maybe<&2, T.Bytes()>:
  match h:
    case Raw.Host{_, m, _, _, _, _, _}:
      Maybe.bind(&2, T.Bytes(), T.Bytes(), Tn.Tree.nat.get(~T.Bytes(), m, k), +bs => Bool.pick(Maybe<&2, T.Bytes()>,
        Nat.is_le(Nat.add(a, n), Raw.size(bs)), Some{List.take(&2, Word(8n), List.drop(&2, Word(8n), bs, a), n)}, None{}))

# a reply to one that decides. With nothing left to decide, no and 0
def Raw.see(~X: Data, h: Raw.Host<X>, more: Bool -> Nat -> Raw.Host<X> -> Maybe<&2, Raw.Host<X>>) -> Maybe<&2, Raw.Host<X>>:
  match h:
    case Raw.Host{ss, m, top, i, qs, Nil{}, out}: more(False{})(0n)(Raw.Host{ss, m, top, i, qs, Nil{}, out})
    case Raw.Host{ss, m, top, i, qs, Con{Raw.Seen{yes, mark}, vs}, out}: more(yes)(mark)(Raw.Host{ss, m, top, i, qs, vs, out})

def Raw.bit(b: Bool) -> Nat:
  Bool.pick(Nat, b, 1n, 0n)

# How a program stopped: 1 and the size of its result, which gets a new handle, or one of these
def Raw.stop(~X: Data, h: Raw.Host<X>, o: Oc.Outcome) -> Maybe<&2, Raw.Host<X>>:
  match o:
    case Oc.Outcome.halt{_, +bs}: Raw.hold(~X, h, bs, [1n, Raw.size(bs)])
    case Oc.Outcome.out_of_memory{}: Raw.say(~X, h, [2n])
    case Oc.Outcome.out_of_stack{}: Raw.say(~X, h, [3n])
    case Oc.Outcome.refused{}: Raw.say(~X, h, [4n])
    case Oc.Outcome.no_result{}: Raw.say(~X, h, [5n])
    case Oc.Outcome.trap{}: Raw.say(~X, h, [6n])
    case Oc.Outcome.not_done{}: Raw.say(~X, h, [7n])
    case Oc.Outcome.yield{_}: Raw.say(~X, h, [8n])
    case Oc.Outcome.unsupported{}: None{}

def Raw.opened(~X: Data, h: Raw.Host<X>, k: Nat, s: Maybe<&2, Raw.Slot<X>>, role: Maybe<&2, X>) -> Maybe<&2, Raw.Host<X>>:
  match s role:
    case None{} Some{x}: Raw.say(~X, Raw.set(~X, h, k, Raw.Slot.idle{x}), [1n])
    case None{} None{}: Raw.say(~X, h, [0n])
    case Some{_} _: None{}

def Raw.add(~X: Data, h: Raw.Host<X>, bs: Maybe<&2, T.Bytes()>) -> Maybe<&2, Raw.Host<X>>:
  match h bs:
    case Raw.Host{ss, m, top, i, qs, vs, out} Some{more}: Some{Raw.Host{ss, m, top, List.append(&2, Word(8n), i, more), qs, vs, out}}
    case _ None{}: None{}

def Raw.started(~X: Data, h: Raw.Host<X>, k: Nat, p: Maybe<&2, H.Pulse<X>>) -> Maybe<&2, Raw.Host<X>>:
  Maybe.map(&2, H.Pulse<X>, Raw.Host<X>, pulse => Raw.set(~X, h, k, Raw.Slot.busy{pulse}), p)

def Raw.running(~X: Data, h: Raw.Host<X>, k: Nat, s: Maybe<&2, Raw.Slot<X>>, drive: X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>) -> Maybe<&2, Raw.Host<X>>:
  match h s:
    case Raw.Host{ss, m, top, i, qs, vs, out} Some{Raw.Slot.idle{x}}: Raw.started(~X, Raw.Host{ss, m, top, Nil{}, qs, vs, out}, k, drive(x)(i))
    case _ _: None{}

# A request answers 0, the number of its bytes and the bytes
def Raw.waited(~X: Data, h: Raw.Host<X>, k: Nat, lost: Bool, p: H.Pulse<X>) -> Maybe<&2, Raw.Host<X>>:
  match lost p:
    case True{} _: Raw.say(~X, Raw.set(~X, h, k, Raw.Slot.over{}), [9n])
    case False{} H.Pulse.reply{x, +q}: Raw.say(~X, Raw.set(~X, h, k, Raw.Slot.idle{x}), Con{0n, Con{Raw.size(q), Raw.numbers(q)}})
    case False{} H.Pulse.end{_, o}: Raw.stop(~X, Raw.set(~X, h, k, Raw.Slot.over{}), o)

def Raw.waiting(~X: Data, h: Raw.Host<X>, k: Nat, s: Maybe<&2, Raw.Slot<X>>) -> Maybe<&2, Raw.Host<X>>:
  match s:
    case Some{Raw.Slot.busy{p}}: Raw.see(~X, h, lost => _ => g => Raw.waited(~X, g, k, lost, p))
    case _: None{}

def Raw.copied(~X: Data, h: Raw.Host<X>, s: Maybe<&2, Raw.Slot<X>>, read: X -> Maybe<&2, T.Bytes()>) -> Maybe<&2, Raw.Host<X>>:
  match s:
    case Some{Raw.Slot.idle{x}}: Maybe.bind(&2, T.Bytes(), Raw.Host<X>, read(x), bs => Raw.hold(~X, h, bs, Nil{}))
    case _: None{}

def Raw.freed(~X: Data, h: Raw.Host<X>, k: Nat, m: Maybe<&2, T.Bytes()>) -> Maybe<&2, Raw.Host<X>>:
  match h m:
    case Raw.Host{ss, bs, top, i, qs, vs, out} Some{_}:
      Some{Raw.Host{ss, Tn.Tree.nat.set(~Maybe<&2, T.Bytes()>, ~None{}, bs, k, None{}), top, i, qs, vs, out}}
    case _ None{}: None{}

def Raw.closed(~X: Data, h: Raw.Host<X>, k: Nat, s: Maybe<&2, Raw.Slot<X>>) -> Maybe<&2, Raw.Host<X>>:
  match s:
    case Some{_}: Some{Raw.set(~X, h, k, Raw.Slot.over{})}
    case None{}: None{}

def Raw.replied(~X: Data, h: Raw.Host<X>, r: Maybe<&2, T.Bytes()>) -> Maybe<&2, Raw.Host<X>>:
  match r:
    case Some{+bs}: Raw.hold(~X, h, bs, [1n, Raw.size(bs)])
    case None{}: Raw.say(~X, h, [0n])

# as many of rs as qs has are used up
def Raw.next(qs: List<&2, T.Bytes()>, rs: List<&2, T.Bytes()>) -> Maybe<&2, T.Bytes()>:
  match qs rs:
    case Nil{} Con{r, _}: Some{r}
    case Con{_, more} Con{_, rest}: Raw.next(more, rest)
    case _ Nil{}: None{}

def Raw.asked(~X: Data, h: Raw.Host<X>, q: Maybe<&2, T.Bytes()>, rs: List<&2, T.Bytes()>) -> Maybe<&2, Raw.Host<X>>:
  match h q:
    case Raw.Host{ss, m, top, i, +qs, vs, out} Some{bs}: Raw.replied(~X, Raw.Host{ss, m, top, i, Con{bs, qs}, vs, out}, Raw.next(qs, rs))
    case _ None{}: None{}

def Raw.requests(o: Oc.Outcome, qs: List<&2, T.Bytes()>) -> List<&2, T.Bytes()>:
  match o:
    case Oc.Outcome.halt{sent, _}: List.reverse(&2, T.Bytes(), sent)
    case Oc.Outcome.yield{sent}: List.reverse(&2, T.Bytes(), sent)
    case _: qs

def Raw.replayed(~X: Data, h: Raw.Host<X>, replay: List<&2, T.Bytes()> -> Oc.Outcome) -> Maybe<&2, Raw.Host<X>>:
  match h:
    case Raw.Host{ss, m, top, i, +qs, vs, out}:
      +o = replay(List.reverse(&2, T.Bytes(), qs))
      Raw.stop(~X, Raw.Host{ss, m, top, i, Raw.requests(o, qs), vs, out}, o)

# one operation. None is unsupported.
# A run protects nothing, since each value leaves a machine as a copy. An operation that lends memory must bring its guard with it
def Raw.one(~X: Data, ~drive: H.Live -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>,
  ~replay: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, p: Raw.Plan<X>, +h: Raw.Host<X>, op: Raw) -> Maybe<&2, Raw.Host<X>>:
  match p op:
    case Raw.Plan{roles, _, _, _} Raw.open{+k}: Raw.opened(~X, h, k, Raw.slot(~X, h, k), Tn.Tree.nat.get(~X, roles, k))
    case _ Raw.byte{+b}: Raw.add(~X, h, Bool.pick(Maybe<&2, T.Bytes()>, Nat.is_lt(b, 256n), Some{[Sd.Word.from_nat(8n, b)]}, None{}))
    case _ Raw.part{k, a, n}: Raw.add(~X, h, Raw.take(~X, h, k, a, n))
    case _ Raw.run{+k}: Raw.running(~X, h, k, Raw.slot(~X, h, k), drive(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}))
    case _ Raw.wait{+k}: Raw.waiting(~X, h, k, Raw.slot(~X, h, k))
    case _ Raw.copy{k, a, n}: Raw.copied(~X, h, Raw.slot(~X, h, k), x => read(x)(a)(n))
    case _ Raw.free{+k}: Raw.freed(~X, h, k, Raw.take(~X, h, k, 0n, 0n))
    case _ Raw.close{+k}: Raw.closed(~X, h, k, Raw.slot(~X, h, k))
    case Raw.Plan{_, _, _, rs} Raw.ask{k, a, n}: Raw.asked(~X, h, Raw.take(~X, h, k, a, n), rs)
    case Raw.Plan{_, x, i, rs} Raw.replay{}: Raw.replayed(~X, h, replay(x)(i)(rs))
    case _ Raw.offer{_}: Raw.see(~X, h, yes => mark => g => Raw.say(~X, g, [Raw.bit(yes), mark]))
    case _ Raw.ended{_}: Raw.see(~X, h, yes => _ => g => Raw.say(~X, g, [Raw.bit(yes)]))
    case _ Raw.until{_, _, _}: Raw.see(~X, h, yes => _ => g => Raw.say(~X, g, [Raw.bit(yes)]))

def Raw.write(ns: List<&2, Nat>) -> T.Bytes():
  match ns:
    case Nil{}: Nil{}
    case Con{n, rest}: F.Field.put(n, Raw.write(rest))

def Raw.field(f: F.Field, more: T.Bytes() -> Maybe<&2, List<&2, Nat>>) -> Maybe<&2, List<&2, Nat>>:
  match f:
    case F.Field{n, rest}: Maybe.map(&2, List<&2, Nat>, List<&2, Nat>, ns => Con{n, ns}, more(rest))

# left: at least as many bytes as bs has
def Raw.fields(left: T.Bytes(), bs: T.Bytes()) -> Maybe<&2, List<&2, Nat>>:
  match left bs:
    case _ Nil{}: Some{Nil{}}
    case Nil{} Con{_, _}: None{}
    case Con{_, rest} Con{x, xs}: Maybe.bind(&2, F.Field, List<&2, Nat>, F.Field.read(Con{x, xs}), f => Raw.field(f, more => Raw.fields(rest, more)))

def Raw.read(+bs: T.Bytes()) -> Maybe<&2, List<&2, Nat>>:
  Raw.fields(bs, bs)

def Raw.then(op: Raw, rest: Maybe<&2, List<&2, Raw>>) -> Maybe<&2, List<&2, Raw>>:
  Maybe.map(&2, List<&2, Raw>, List<&2, Raw>, ops => Con{op, ops}, rest)

# the operations of a request: the number of each one, and then its own numbers
def Raw.ops(ns: List<&2, Nat>) -> Maybe<&2, List<&2, Raw>>:
  match ns:
    case Nil{}: Some{Nil{}}
    case Con{0n, Con{k, r}}: Raw.then(Raw.open{k}, Raw.ops(r))
    case Con{1n, Con{b, r}}: Raw.then(Raw.byte{b}, Raw.ops(r))
    case Con{2n, Con{k, Con{a, Con{n, r}}}}: Raw.then(Raw.part{k, a, n}, Raw.ops(r))
    case Con{3n, Con{k, r}}: Raw.then(Raw.run{k}, Raw.ops(r))
    case Con{4n, Con{k, r}}: Raw.then(Raw.wait{k}, Raw.ops(r))
    case Con{5n, Con{k, Con{a, Con{n, r}}}}: Raw.then(Raw.copy{k, a, n}, Raw.ops(r))
    case Con{6n, Con{k, r}}: Raw.then(Raw.free{k}, Raw.ops(r))
    case Con{7n, Con{k, r}}: Raw.then(Raw.close{k}, Raw.ops(r))
    case Con{8n, Con{k, Con{a, Con{n, r}}}}: Raw.then(Raw.ask{k, a, n}, Raw.ops(r))
    case Con{9n, r}: Raw.then(Raw.replay{}, Raw.ops(r))
    case Con{10n, Con{k, r}}: Raw.then(Raw.offer{k}, Raw.ops(r))
    case Con{11n, Con{k, r}}: Raw.then(Raw.ended{k}, Raw.ops(r))
    case Con{12n, Con{k, Con{m, Con{t, r}}}}: Raw.then(Raw.until{k, m, t}, Raw.ops(r))
    case _: None{}

def Raw.all(~X: Data, ~drive: H.Live -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>,
  ~replay: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +p: Raw.Plan<X>,
  ops: List<&2, Raw>, h: Maybe<&2, Raw.Host<X>>) -> Maybe<&2, Raw.Host<X>>:
  match ops h:
    case Nil{} g: g
    case Con{_, _} None{}: None{}
    case Con{op, rest} Some{g}: Raw.all(~X, ~drive, ~read, ~replay, p, rest, Raw.one(~X, ~drive, ~read, ~replay, p, g, op))

def Raw.sent(~X: Data, h: Raw.Host<X>) -> List<&2, T.Bytes()>:
  match h:
    case Raw.Host{_, _, _, _, qs, _, _}: List.reverse(&2, T.Bytes(), qs)

# the end of the run: after 1 a handle, a place and a size, and else a number of Raw.stop
def Raw.end(~X: Data, +h: Raw.Host<X>, ns: Maybe<&2, List<&2, Nat>>) -> Oc.Outcome:
  match ns:
    case Some{Con{1n, Con{k, Con{a, Con{n, Nil{}}}}}}:
      Maybe.default(&2, Oc.Outcome, Maybe.map(&2, T.Bytes(), Oc.Outcome, bs => Oc.Outcome.halt{Raw.sent(~X, h), bs}, Raw.take(~X, h, k, a, n)), Oc.Outcome.unsupported{})
    case Some{Con{2n, Nil{}}}: Oc.Outcome.out_of_memory{}
    case Some{Con{3n, Nil{}}}: Oc.Outcome.out_of_stack{}
    case Some{Con{4n, Nil{}}}: Oc.Outcome.refused{}
    case Some{Con{5n, Nil{}}}: Oc.Outcome.no_result{}
    case Some{Con{6n, Nil{}}}: Oc.Outcome.trap{}
    case Some{Con{7n, Nil{}}}: Oc.Outcome.not_done{}
    case Some{Con{8n, Nil{}}}: Oc.Outcome.yield{Raw.sent(~X, h)}
    case _: Oc.Outcome.unsupported{}

def Raw.turn(~X: Data, h: Maybe<&2, Raw.Host<X>>, more: Raw.Host<X> -> T.Bytes() -> Oc.Outcome) -> Oc.Outcome:
  match h:
    case Some{Raw.Host{ss, m, top, i, qs, vs, out}}: more(Raw.Host{ss, m, top, i, qs, vs, Nil{}})(Raw.write(out))
    case None{}: Oc.Outcome.unsupported{}

# a coordinator that ends without a result: the ordinary program runs from its start and gives the end of the run. A request that
# was sent already is not sent again. When the last one has no response, the run ends there
def Raw.fall(~X: Data, h: Raw.Host<X>, p: Raw.Plan<X>, replay: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome) -> Oc.Outcome:
  match p:
    case Raw.Plan{_, x, i, +rs}:
      +qs = Raw.sent(~X, h)
      Bool.pick(Oc.Outcome, Nat.is_lt(List.length(&2, T.Bytes(), rs), List.length(&2, T.Bytes(), qs)), Oc.Outcome.yield{qs}, replay(x)(i)(rs)(qs))

# next: the machine of the coordinator. fuel: at least the number of its requests
def Raw.loop(~X: Data, ~drive: H.Live -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>,
  ~replay: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> T.Bytes() -> H.Pulse<C>,
  fuel: Nat, +p: Raw.Plan<X>, h: Raw.Host<X>, turn: H.Pulse<C>) -> Oc.Outcome:
  match fuel turn:
    case _ H.Pulse.end{_, Oc.Outcome.halt{_, bs}}: Raw.end(~X, h, Raw.read(bs))
    case _ H.Pulse.end{_, Oc.Outcome.not_done{}}: Oc.Outcome.not_done{}
    case _ H.Pulse.end{_, _}: Raw.fall(~X, h, p, replay)
    case 0n H.Pulse.reply{_, _}: Oc.Outcome.not_done{}
    case 1n+left H.Pulse.reply{+c, bs}:
      Raw.turn(~X, Maybe.bind(&2, List<&2, Raw>, Raw.Host<X>, Maybe.bind(&2, List<&2, Nat>, List<&2, Raw>, Raw.read(bs), ns => Raw.ops(ns)),
        ops => Raw.all(~X, ~drive, ~read, ~replay, p, ops, Some{h})),
        g => answers => Raw.loop(~X, ~drive, ~read, ~replay, ~C, ~next, left, p, g, next(c)(answers)))

# the coordinator starts with the size of the input
def Raw.session(~X: Data, ~drive: H.Live -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>,
  ~replay: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> T.Bytes() -> H.Pulse<C>,
  fuel: Nat, c: C, p: Raw.Plan<X>, seen: List<&2, Raw.Seen>) -> Oc.Outcome:
  match p:
    case Raw.Plan{roles, x, +i, rs}:
      Raw.loop(~X, ~drive, ~read, ~replay, ~C, ~next, fuel, Raw.Plan{roles, x, i, rs},
        Raw.Host{Tr.Tree.none{}, Tn.Tree.nat.add(~T.Bytes(), Tr.Tree.none{}, 0n, i), 1n, Nil{}, Nil{}, seen, Nil{}}, next(c)(Raw.write([Raw.size(i)])))
