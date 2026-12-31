# The host keeps the handle 0
# ===========================
#
# Only a free of the handle 0 takes it away. While the host has it, an empty part of it changes nothing.

import Base
import ../../../Shared/tree.bend as Tr
import ../../../Shared/tree_nat.bend as Tn
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/tree_nat.bend as Tp
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../Model/host.bend as H
import ../Model/raw.bend as Raw
import ../../../Shared/shared.bend as Sd

def has(+m: Tr.Tree<Maybe<&2, T.Bytes()>>) -> Bool:
  Maybe.is_some(&2, T.Bytes(), Tn.Tree.nat.get(~T.Bytes(), m, 0n))

# whether the host has the handle 0
def hosts(-X: Data, h: Raw.Raw.Host<X>) -> Bool:
  match h:
    case Raw.Raw.Host{_, +m, _, _, _, _, _}: has(m)

def Held(-X: Data, h: Raw.Raw.Host<X>) -> Data:
  {hosts(X, h) == True{} : Bool}

# the same of what an operation gives, when it has a meaning
def Holds(-X: Data, m: Maybe<&2, Raw.Raw.Host<X>>) -> Data:
  match m:
    case None{}: Unit
    case Some{h}: Held(X, h)

# Each operation but a free of 0
def Safe(o: Raw.Raw) -> Data:
  match o:
    case Raw.Raw.free{0n}: Empty
    case _: Unit

def Safes(os: List<&2, Raw.Raw>) -> Data:
  match os:
    case Nil{}: Unit
    case Con{o, rest}: K.P2(Safe(o), Safes(rest))

# The table of the handles
# ------------------------

def add.has(+m: Tr.Tree<Maybe<&2, T.Bytes()>>, k: Nat, +bs: T.Bytes(), h: {has(m) == True{} : Bool}) -> {has(Tn.Tree.nat.add(~T.Bytes(), m, k, bs)) == True{} : Bool}:
  match k:
    case 0n:
      %Equal.sym(Maybe<&2, T.Bytes()>, Tn.Tree.nat.get(~T.Bytes(), Tn.Tree.nat.add(~T.Bytes(), m, 0n, bs), 0n), Some{bs}, Tp.get.same(~T.Bytes(), m, 0n, bs)) : {Maybe.is_some(&2, T.Bytes(), _) == True{} : Bool}
      {==}
    case 1n+(+j):
      %Equal.sym(Maybe<&2, T.Bytes()>, Tn.Tree.nat.get(~T.Bytes(), Tn.Tree.nat.add(~T.Bytes(), m, 1n+j, bs), 0n), Tn.Tree.nat.get(~T.Bytes(), m, 0n), Tp.get.other(~T.Bytes(), m, 1n+j, 0n, bs, {==})) : {Maybe.is_some(&2, T.Bytes(), _) == True{} : Bool}
      h

def drop.has(+m: Tr.Tree<Maybe<&2, T.Bytes()>>, +j: Nat, h: {has(m) == True{} : Bool}) -> {has(Tn.Tree.nat.set(~Maybe<&2, T.Bytes()>, ~None{}, m, 1n+j, None{})) == True{} : Bool}:
  %Equal.sym(Maybe<&2, T.Bytes()>, Tn.Tree.nat.get(~T.Bytes(), Tn.Tree.nat.set(~Maybe<&2, T.Bytes()>, ~None{}, m, 1n+j, None{}), 0n), Tn.Tree.nat.get(~T.Bytes(), m, 0n), Tp.nat.other(~Maybe<&2, T.Bytes()>, ~None{}, m, 1n+j, 0n, None{}, {==})) : {Maybe.is_some(&2, T.Bytes(), _) == True{} : Bool}
  h

# What the operations are made of
# -------------------------------

def say.holds(~X: Data, h: Raw.Raw.Host<X>, -ns: List<&2, Nat>, e: Held(X, h)) -> Holds(X, Raw.Raw.say(~X, h, ns)):
  match h:
    case Raw.Raw.Host{_, _, _, _, _, _, _}: e

def hold.holds(~X: Data, h: Raw.Raw.Host<X>, +bs: T.Bytes(), -ns: List<&2, Nat>, e: Held(X, h)) -> Holds(X, Raw.Raw.hold(~X, h, bs, ns)):
  match h:
    case Raw.Raw.Host{_, +m, +top, _, _, _, _}: add.has(m, top, bs, e)

def set.held(~X: Data, h: Raw.Raw.Host<X>, -k: Nat, -s: Raw.Raw.Slot<X>, e: Held(X, h)) -> Held(X, Raw.Raw.set(~X, h, k, s)):
  match h:
    case Raw.Raw.Host{_, _, _, _, _, _, _}: e

def set.say(~X: Data, h: Raw.Raw.Host<X>, -k: Nat, -s: Raw.Raw.Slot<X>, -ns: List<&2, Nat>, e: Held(X, h)) -> Holds(X, Raw.Raw.say(~X, Raw.Raw.set(~X, h, k, s), ns)):
  match h:
    case Raw.Raw.Host{_, _, _, _, _, _, _}: e

def stop.holds(~X: Data, +h: Raw.Raw.Host<X>, o: Oc.Outcome, +e: Held(X, h)) -> Holds(X, Raw.Raw.stop(~X, h, o)):
  match o:
    case Oc.Outcome.halt{_, +bs}: hold.holds(~X, h, bs, [1n, Raw.Raw.size(bs)], e)
    case Oc.Outcome.out_of_memory{}: say.holds(~X, h, [2n], e)
    case Oc.Outcome.out_of_stack{}: say.holds(~X, h, [3n], e)
    case Oc.Outcome.refused{}: say.holds(~X, h, [4n], e)
    case Oc.Outcome.no_result{}: say.holds(~X, h, [5n], e)
    case Oc.Outcome.trap{}: say.holds(~X, h, [6n], e)
    case Oc.Outcome.not_done{}: say.holds(~X, h, [7n], e)
    case Oc.Outcome.yield{_}: say.holds(~X, h, [8n], e)
    case Oc.Outcome.unsupported{}: Unit{}

def see.holds(~X: Data, h: Raw.Raw.Host<X>, -more: Bool -> Nat -> Raw.Raw.Host<X> -> Maybe<&2, Raw.Raw.Host<X>>, e: Held(X, h),
  r: @+yes: Bool -> @+mark: Nat -> @+g: Raw.Raw.Host<X> -> Held(X, g) -> Holds(X, more(yes)(mark)(g))) -> Holds(X, Raw.Raw.see(~X, h, more)):
  match h:
    case Raw.Raw.Host{+ss, +m, +top, +i, +qs, Nil{}, +out}: r(False{})(0n)(Raw.Raw.Host{ss, m, top, i, qs, Nil{}, out})(e)
    case Raw.Raw.Host{+ss, +m, +top, +i, +qs, Con{Raw.Raw.Seen{+yes, +mark}, +vs}, +out}: r(yes)(mark)(Raw.Raw.Host{ss, m, top, i, qs, vs, out})(e)

def opened.holds(~X: Data, +h: Raw.Raw.Host<X>, -k: Nat, s: Maybe<&2, Raw.Raw.Slot<X>>, role: Maybe<&2, X>, e: Held(X, h)) -> Holds(X, Raw.Raw.opened(~X, h, k, s, role)):
  match s role:
    case None{} Some{+x}: set.say(~X, h, k, Raw.Raw.Slot.idle{x}, [1n], e)
    case None{} None{}: say.holds(~X, h, [0n], e)
    case Some{_} None{}: Unit{}
    case Some{_} Some{_}: Unit{}

def add.holds(~X: Data, h: Raw.Raw.Host<X>, bs: Maybe<&2, T.Bytes()>, e: Held(X, h)) -> Holds(X, Raw.Raw.add(~X, h, bs)):
  match h bs:
    case Raw.Raw.Host{_, _, _, _, _, _, _} Some{_}: e
    case Raw.Raw.Host{_, _, _, _, _, _, _} None{}: Unit{}

def started.holds(~X: Data, +h: Raw.Raw.Host<X>, -k: Nat, p: Maybe<&2, H.Pulse<X>>, e: Held(X, h)) -> Holds(X, Raw.Raw.started(~X, h, k, p)):
  match p:
    case None{}: Unit{}
    case Some{+pulse}: set.held(~X, h, k, Raw.Raw.Slot.busy{pulse}, e)

def running.holds(~X: Data, h: Raw.Raw.Host<X>, -k: Nat, s: Maybe<&2, Raw.Raw.Slot<X>>, drive: X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, e: Held(X, h)) -> Holds(X, Raw.Raw.running(~X, h, k, s, drive)):
  match h s:
    case Raw.Raw.Host{+ss, +m, +top, +i, +qs, +vs, +out} Some{Raw.Raw.Slot.idle{+x}}: started.holds(~X, Raw.Raw.Host{ss, m, top, Nil{}, qs, vs, out}, k, drive(x)(i), e)
    case Raw.Raw.Host{_, _, _, _, _, _, _} Some{Raw.Raw.Slot.busy{_}}: Unit{}
    case Raw.Raw.Host{_, _, _, _, _, _, _} Some{Raw.Raw.Slot.over{}}: Unit{}
    case Raw.Raw.Host{_, _, _, _, _, _, _} None{}: Unit{}

def waited.holds(~X: Data, +h: Raw.Raw.Host<X>, +k: Nat, lost: Bool, p: H.Pulse<X>, +e: Held(X, h)) -> Holds(X, Raw.Raw.waited(~X, h, k, lost, p)):
  match lost p:
    case True{} H.Pulse.reply{_, _}: set.say(~X, h, k, Raw.Raw.Slot.over{}, [9n], e)
    case True{} H.Pulse.end{_, _}: set.say(~X, h, k, Raw.Raw.Slot.over{}, [9n], e)
    case False{} H.Pulse.reply{+x, +q}: set.say(~X, h, k, Raw.Raw.Slot.idle{x}, Con{0n, Con{Raw.Raw.size(q), Raw.Raw.numbers(q)}}, e)
    case False{} H.Pulse.end{_, +o}: stop.holds(~X, Raw.Raw.set(~X, h, k, Raw.Raw.Slot.over{}), o, set.held(~X, h, k, Raw.Raw.Slot.over{}, e))

def waiting.holds(~X: Data, +h: Raw.Raw.Host<X>, +k: Nat, s: Maybe<&2, Raw.Raw.Slot<X>>, e: Held(X, h)) -> Holds(X, Raw.Raw.waiting(~X, h, k, s)):
  match s:
    case Some{Raw.Raw.Slot.busy{+p}}: see.holds(~X, h, lost => _ => g => Raw.Raw.waited(~X, g, k, lost, p), e, +lost => +_ => +g => +e2 => waited.holds(~X, g, k, lost, p, e2))
    case Some{Raw.Raw.Slot.idle{_}}: Unit{}
    case Some{Raw.Raw.Slot.over{}}: Unit{}
    case None{}: Unit{}

def copy.holds(~X: Data, +h: Raw.Raw.Host<X>, m: Maybe<&2, T.Bytes()>, e: Held(X, h)) -> Holds(X, Maybe.bind(&2, T.Bytes(), Raw.Raw.Host<X>, m, bs => Raw.Raw.hold(~X, h, bs, Nil{}))):
  match m:
    case None{}: Unit{}
    case Some{+bs}: hold.holds(~X, h, bs, Nil{}, e)

def copied.holds(~X: Data, +h: Raw.Raw.Host<X>, s: Maybe<&2, Raw.Raw.Slot<X>>, read: X -> Maybe<&2, T.Bytes()>, e: Held(X, h)) -> Holds(X, Raw.Raw.copied(~X, h, s, read)):
  match s:
    case Some{Raw.Raw.Slot.idle{+x}}: copy.holds(~X, h, read(x), e)
    case Some{Raw.Raw.Slot.busy{_}}: Unit{}
    case Some{Raw.Raw.Slot.over{}}: Unit{}
    case None{}: Unit{}

def freed.holds(~X: Data, h: Raw.Raw.Host<X>, +j: Nat, m: Maybe<&2, T.Bytes()>, e: Held(X, h)) -> Holds(X, Raw.Raw.freed(~X, h, 1n+j, m)):
  match h m:
    case Raw.Raw.Host{_, +bs, _, _, _, _, _} Some{_}: drop.has(bs, j, e)
    case Raw.Raw.Host{_, _, _, _, _, _, _} None{}: Unit{}

def closed.holds(~X: Data, +h: Raw.Raw.Host<X>, -k: Nat, s: Maybe<&2, Raw.Raw.Slot<X>>, e: Held(X, h)) -> Holds(X, Raw.Raw.closed(~X, h, k, s)):
  match s:
    case Some{_}: set.held(~X, h, k, Raw.Raw.Slot.over{}, e)
    case None{}: Unit{}

def replied.holds(~X: Data, +h: Raw.Raw.Host<X>, r: Maybe<&2, T.Bytes()>, e: Held(X, h)) -> Holds(X, Raw.Raw.replied(~X, h, r)):
  match r:
    case Some{+bs}: hold.holds(~X, h, bs, [1n, Raw.Raw.size(bs)], e)
    case None{}: say.holds(~X, h, [0n], e)

def asked.holds(~X: Data, h: Raw.Raw.Host<X>, q: Maybe<&2, T.Bytes()>, +rs: List<&2, T.Bytes()>, e: Held(X, h)) -> Holds(X, Raw.Raw.asked(~X, h, q, rs)):
  match h q:
    case Raw.Raw.Host{+ss, +m, +top, +i, +qs, +vs, +out} Some{+bs}: replied.holds(~X, Raw.Raw.Host{ss, m, top, i, Con{bs, qs}, vs, out}, Raw.Raw.next(qs, rs), e)
    case Raw.Raw.Host{_, _, _, _, _, _, _} None{}: Unit{}

def replayed.holds(~X: Data, h: Raw.Raw.Host<X>, replay: List<&2, T.Bytes()> -> Oc.Outcome, e: Held(X, h)) -> Holds(X, Raw.Raw.replayed(~X, h, replay)):
  match h:
    case Raw.Raw.Host{+ss, +m, +top, +i, +qs, +vs, +out}:
      +o = replay(List.reverse(&2, T.Bytes(), qs))
      stop.holds(~X, Raw.Raw.Host{ss, m, top, i, Raw.Raw.requests(o, qs), vs, out}, o, e)

# LEMMA: each operation but a free of 0, for each machine
def one.holds(~X: Data, ~drive: H.Live -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~replay: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, p: Raw.Raw.Plan<X>, +h: Raw.Raw.Host<X>, o: Raw.Raw, s: Safe(o), +e: Held(X, h)) -> Holds(X, Raw.Raw.one(~X, ~drive, ~read, ~replay, p, h, o)):
  match p o:
    case Raw.Raw.Plan{+roles, _, _, _} Raw.Raw.open{+k}: opened.holds(~X, h, k, Raw.Raw.slot(~X, h, k), Tn.Tree.nat.get(~X, roles, k), e)
    case Raw.Raw.Plan{_, _, _, _} Raw.Raw.byte{+b}: add.holds(~X, h, Bool.pick(Maybe<&2, T.Bytes()>, Nat.is_lt(b, 256n), Some{[Sd.Word.from_nat(8n, b)]}, None{}), e)
    case Raw.Raw.Plan{_, _, _, _} Raw.Raw.part{+k, +a, +n}: add.holds(~X, h, Raw.Raw.take(~X, h, k, a, n), e)
    case Raw.Raw.Plan{_, _, _, _} Raw.Raw.run{+k}: running.holds(~X, h, k, Raw.Raw.slot(~X, h, k), drive(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}), e)
    case Raw.Raw.Plan{_, _, _, _} Raw.Raw.wait{+k}: waiting.holds(~X, h, k, Raw.Raw.slot(~X, h, k), e)
    case Raw.Raw.Plan{_, _, _, _} Raw.Raw.copy{+k, +a, +n}: copied.holds(~X, h, Raw.Raw.slot(~X, h, k), x => read(x)(a)(n), e)
    case Raw.Raw.Plan{_, _, _, _} Raw.Raw.free{0n}: Empty.absurd(Holds(X, Raw.Raw.freed(~X, h, 0n, Raw.Raw.take(~X, h, 0n, 0n, 0n))), s)
    case Raw.Raw.Plan{_, _, _, _} Raw.Raw.free{1n+(+j)}: freed.holds(~X, h, j, Raw.Raw.take(~X, h, 1n+j, 0n, 0n), e)
    case Raw.Raw.Plan{_, _, _, _} Raw.Raw.close{+k}: closed.holds(~X, h, k, Raw.Raw.slot(~X, h, k), e)
    case Raw.Raw.Plan{_, _, _, +rs} Raw.Raw.ask{+k, +a, +n}: asked.holds(~X, h, Raw.Raw.take(~X, h, k, a, n), rs, e)
    case Raw.Raw.Plan{_, +x, +i, +rs} Raw.Raw.replay{}: replayed.holds(~X, h, replay(x)(i)(rs), e)
    case Raw.Raw.Plan{_, _, _, _} Raw.Raw.offer{_}: see.holds(~X, h, yes => mark => g => Raw.Raw.say(~X, g, [Raw.Raw.bit(yes), mark]), e, +yes => +mark => +g => +e2 => say.holds(~X, g, [Raw.Raw.bit(yes), mark], e2))
    case Raw.Raw.Plan{_, _, _, _} Raw.Raw.ended{_}: see.holds(~X, h, yes => _ => g => Raw.Raw.say(~X, g, [Raw.Raw.bit(yes)]), e, +yes => +mark => +g => +e2 => say.holds(~X, g, [Raw.Raw.bit(yes)], e2))
    case Raw.Raw.Plan{_, _, _, _} Raw.Raw.until{_, _, _}: see.holds(~X, h, yes => _ => g => Raw.Raw.say(~X, g, [Raw.Raw.bit(yes)]), e, +yes => +mark => +g => +e2 => say.holds(~X, g, [Raw.Raw.bit(yes)], e2))

# LEMMA: and a list of them
def all.holds(~X: Data, ~drive: H.Live -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~replay: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +p: Raw.Raw.Plan<X>, os: List<&2, Raw.Raw>, m: Maybe<&2, Raw.Raw.Host<X>>, +s: Safes(os), e: Holds(X, m)) -> Holds(X, Raw.Raw.all(~X, ~drive, ~read, ~replay, p, os, m)):
  match os m:
    case Nil{} None{}: Unit{}
    case Nil{} Some{+h}: e
    case Con{_, _} None{}: Unit{}
    case Con{+o, +rest} Some{+h}:
      all.holds(~X, ~drive, ~read, ~replay, p, rest, Raw.Raw.one(~X, ~drive, ~read, ~replay, p, h, o), K.p2.snd(Safe(o), Safes(rest), s), one.holds(~X, ~drive, ~read, ~replay, p, h, o, K.p2.fst(Safe(o), Safes(rest), s), e))

# An empty part of the handle 0
# -----------------------------

def none(+g: Maybe<&2, T.Bytes()>) -> Maybe<&2, T.Bytes()>:
  Maybe.bind(&2, T.Bytes(), T.Bytes(), g, +bs => Bool.pick(Maybe<&2, T.Bytes()>, Nat.is_le(0n, Raw.Raw.size(bs)), Some{List.take(&2, Word(8n), List.drop(&2, Word(8n), bs, 0n), 0n)}, None{}))

def none.is(g: Maybe<&2, T.Bytes()>, e: {Maybe.is_some(&2, T.Bytes(), g) == True{} : Bool}) -> {none(g) == Some{Nil{}} : Maybe<&2, T.Bytes()>}:
  match g:
    case None{}: K.ft({None{} == Some{Nil{}} : Maybe<&2, T.Bytes()>}, Equal.sym(Bool, False{}, True{}, e))
    case Some{+bs}:
      %Equal.sym(Bool, Nat.is_le(0n, Raw.Raw.size(bs)), True{}, K.le.of_zero(Raw.Raw.size(bs))) : {Bool.pick(Maybe<&2, T.Bytes()>, _, Some{List.take(&2, Word(8n), List.drop(&2, Word(8n), bs, 0n), 0n)}, None{}) == Some{Nil{}} : Maybe<&2, T.Bytes()>}
      %Equal.sym(T.Bytes(), List.take(&2, Word(8n), List.drop(&2, Word(8n), bs, 0n), 0n), Nil{}, K.take.zero(Word(8n), List.drop(&2, Word(8n), bs, 0n))) : {Some{_} == Some{Nil{}} : Maybe<&2, T.Bytes()>}
      {==}

# LEMMA: it changes nothing while the host has the handle
def part.still(~X: Data, ~drive: H.Live -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~replay: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, p: Raw.Raw.Plan<X>, h: Raw.Raw.Host<X>, e: Held(X, h)) -> {Raw.Raw.one(~X, ~drive, ~read, ~replay, p, h, Raw.Raw.part{0n, 0n, 0n}) == Some{h} : Maybe<&2, Raw.Raw.Host<X>>}:
  match p h:
    case Raw.Raw.Plan{_, _, _, _} Raw.Raw.Host{+ss, +m, +top, +i, +qs, +vs, +out}:
      %Equal.sym(Maybe<&2, T.Bytes()>, none(Tn.Tree.nat.get(~T.Bytes(), m, 0n)), Some{Nil{}}, none.is(Tn.Tree.nat.get(~T.Bytes(), m, 0n), e)) : {Raw.Raw.add(~X, Raw.Raw.Host{ss, m, top, i, qs, vs, out}, _) == Some{Raw.Raw.Host{ss, m, top, i, qs, vs, out}} : Maybe<&2, Raw.Raw.Host<X>>}
      %Equal.sym(T.Bytes(), K.app(Word(8n), i, Nil{}), i, K.app.nil(Word(8n), i)) : {Some{Raw.Raw.Host{ss, m, top, _, qs, vs, out}} == Some{Raw.Raw.Host{ss, m, top, i, qs, vs, out}} : Maybe<&2, Raw.Raw.Host<X>>}
      {==}

# LEMMA: without the handle it has no meaning, so it is harmless only in the runs that keep it
def part.gone(~X: Data, ~drive: H.Live -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~replay: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, p: Raw.Raw.Plan<X>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +top: Nat, +i: T.Bytes(), +qs: List<&2, T.Bytes()>, +vs: List<&2, Raw.Raw.Seen>, +out: List<&2, Nat>) ->
  {Raw.Raw.one(~X, ~drive, ~read, ~replay, p, Raw.Raw.Host{ss, Tr.Tree.none{}, top, i, qs, vs, out}, Raw.Raw.part{0n, 0n, 0n}) == None{} : Maybe<&2, Raw.Raw.Host<X>>}:
  match p:
    case Raw.Raw.Plan{_, _, _, _}: {==}

# A use with a small machine, since a template that nothing uses is not checked
# -----------------------------------------------------------------------------

def small.drive(l: H.Live, x: Unit, bs: T.Bytes()) -> Maybe<&2, H.Pulse<Unit>>:
  Some{H.Pulse.reply{x, bs}}

def small.read(x: Unit, a: Nat, n: Nat) -> Maybe<&2, T.Bytes()>:
  None{}

def small.replay(x: Unit, i: T.Bytes(), rs: List<&2, T.Bytes()>, qs: List<&2, T.Bytes()>) -> Oc.Outcome:
  Oc.Outcome.no_result{}

def small.all(+p: Raw.Raw.Plan<Unit>, +os: List<&2, Raw.Raw>, +m: Maybe<&2, Raw.Raw.Host<Unit>>, +s: Safes(os), e: Holds(Unit, m)) ->
  Holds(Unit, Raw.Raw.all(~Unit, ~small.drive, ~small.read, ~small.replay, p, os, m)):
  all.holds(~Unit, ~small.drive, ~small.read, ~small.replay, p, os, m, s, e)

def small.still(+p: Raw.Raw.Plan<Unit>, +h: Raw.Raw.Host<Unit>, e: Held(Unit, h)) ->
  {Raw.Raw.one(~Unit, ~small.drive, ~small.read, ~small.replay, p, h, Raw.Raw.part{0n, 0n, 0n}) == Some{h} : Maybe<&2, Raw.Raw.Host<Unit>>}:
  part.still(~Unit, ~small.drive, ~small.read, ~small.replay, p, h, e)

def small.gone(+p: Raw.Raw.Plan<Unit>) ->
  {Raw.Raw.one(~Unit, ~small.drive, ~small.read, ~small.replay, p, Raw.Raw.Host{Tr.Tree.none{}, Tr.Tree.none{}, 1n, Nil{}, Nil{}, Nil{}, Nil{}}, Raw.Raw.part{0n, 0n, 0n}) == None{} : Maybe<&2, Raw.Raw.Host<Unit>>}:
  part.gone(~Unit, ~small.drive, ~small.read, ~small.replay, p, Tr.Tree.none{}, 1n, Nil{}, Nil{}, Nil{}, Nil{})
