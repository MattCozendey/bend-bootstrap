# What an operation leaves of the sent requests
# =============================================
# Only two operations change what a session has sent: ask and replay.

import Base
import ../../../Shared/tree.bend as Tr
import ../../../Shared/tree_nat.bend as Tn
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/tree_nat.bend as Tp
import ../../../Shared/proofs/tree_nat_all.bend as Ta
import ../../../Shared/proofs/tree_nat_got.bend as Tg
import ../../../Shared/proofs/tree_nat_map.bend as Tm
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../../shared/reach.bend as R
import ../Model/host.bend as H
import ../Model/raw.bend as Raw
import ../Model/bind.bend as Bi
import ../Model/raw_loop.bend as Rl
import ../control.bend as Ct
import ../storage.bend as M
import ../low.bend as Lo
import ./low_ops.bend as Op
import ./low_core.bend as Co
import ../../../Shared/shared.bend as Sd
import ./low_waits.bend as Wa


def is_quiet(o: Raw.Raw) -> Bool:
  match o:
    case Raw.Raw.open{_}: True{}
    case Raw.Raw.byte{_}: True{}
    case Raw.Raw.part{_, _, _}: True{}
    case Raw.Raw.run{_}: True{}
    case Raw.Raw.wait{_}: True{}
    case Raw.Raw.copy{_, _, _}: True{}
    case Raw.Raw.free{_}: True{}
    case Raw.Raw.close{_}: True{}
    case Raw.Raw.ask{_, _, _}: False{}
    case Raw.Raw.replay{}: False{}
    case Raw.Raw.offer{_}: True{}
    case Raw.Raw.ended{_}: True{}
    case Raw.Raw.until{_, _, _}: True{}

def asked.of(-X: Data, h: Raw.Raw.Host<X>) -> List<&2, T.Bytes()>:
  match h:
    case Raw.Raw.Host{_, _, _, _, qs, _, _}: qs

# a host that has sent qs, if there is one
def Keeps(-X: Data, m: Maybe<&2, Raw.Raw.Host<X>>, +qs: List<&2, T.Bytes()>) -> Data:
  match m:
    case None{}: Unit
    case Some{h}: {asked.of(X, h) == qs : List<&2, T.Bytes()>}

def set.keeps(~X: Data, h: Raw.Raw.Host<X>, -k: Nat, -s: Raw.Raw.Slot<X>) -> {asked.of(X, Raw.Raw.set(~X, h, k, s)) == asked.of(X, h) : List<&2, T.Bytes()>}:
  match h:
    case Raw.Raw.Host{_, _, _, _, _, _, _}: {==}

def say.keeps(~X: Data, h: Raw.Raw.Host<X>, -ns: List<&2, Nat>, +qs: List<&2, T.Bytes()>, e: {asked.of(X, h) == qs : List<&2, T.Bytes()>}) -> Keeps(X, Raw.Raw.say(~X, h, ns), qs):
  match h:
    case Raw.Raw.Host{_, _, _, _, _, _, _}: e

def hold.keeps(~X: Data, h: Raw.Raw.Host<X>, -bs: T.Bytes(), -ns: List<&2, Nat>, +qs: List<&2, T.Bytes()>, e: {asked.of(X, h) == qs : List<&2, T.Bytes()>}) -> Keeps(X, Raw.Raw.hold(~X, h, bs, ns), qs):
  match h:
    case Raw.Raw.Host{_, _, _, _, _, _, _}: e

# the same after a slot of it has changed
def put.keeps(~X: Data, h: Raw.Raw.Host<X>, -k: Nat, -s: Raw.Raw.Slot<X>, +qs: List<&2, T.Bytes()>, e: {asked.of(X, h) == qs : List<&2, T.Bytes()>}) -> {asked.of(X, Raw.Raw.set(~X, h, k, s)) == qs : List<&2, T.Bytes()>}:
  match h:
    case Raw.Raw.Host{_, _, _, _, _, _, _}: e

def stop.keeps(~X: Data, +h: Raw.Raw.Host<X>, o: Oc.Outcome, +qs: List<&2, T.Bytes()>, e: {asked.of(X, h) == qs : List<&2, T.Bytes()>}) -> Keeps(X, Raw.Raw.stop(~X, h, o), qs):
  match o:
    case Oc.Outcome.halt{_, +bs}: hold.keeps(~X, h, bs, [1n, Raw.Raw.size(bs)], qs, e)
    case Oc.Outcome.out_of_memory{}: say.keeps(~X, h, [2n], qs, e)
    case Oc.Outcome.out_of_stack{}: say.keeps(~X, h, [3n], qs, e)
    case Oc.Outcome.refused{}: say.keeps(~X, h, [4n], qs, e)
    case Oc.Outcome.no_result{}: say.keeps(~X, h, [5n], qs, e)
    case Oc.Outcome.trap{}: say.keeps(~X, h, [6n], qs, e)
    case Oc.Outcome.not_done{}: say.keeps(~X, h, [7n], qs, e)
    case Oc.Outcome.yield{_}: say.keeps(~X, h, [8n], qs, e)
    case Oc.Outcome.unsupported{}: Unit{}

def opened.keeps(~X: Data, h: Raw.Raw.Host<X>, -k: Nat, s: Maybe<&2, Raw.Raw.Slot<X>>, y: Maybe<&2, X>, +qs: List<&2, T.Bytes()>, e: {asked.of(X, h) == qs : List<&2, T.Bytes()>}) -> Keeps(X, Raw.Raw.opened(~X, h, k, s, y), qs):
  match h s y:
    case Raw.Raw.Host{_, _, _, _, _, _, _} None{} Some{_}: e
    case Raw.Raw.Host{_, _, _, _, _, _, _} None{} None{}: e
    case Raw.Raw.Host{_, _, _, _, _, _, _} Some{_} None{}: Unit{}
    case Raw.Raw.Host{_, _, _, _, _, _, _} Some{_} Some{_}: Unit{}

def add.keeps(~X: Data, h: Raw.Raw.Host<X>, m: Maybe<&2, T.Bytes()>, +qs: List<&2, T.Bytes()>, e: {asked.of(X, h) == qs : List<&2, T.Bytes()>}) -> Keeps(X, Raw.Raw.add(~X, h, m), qs):
  match h m:
    case Raw.Raw.Host{_, _, _, _, _, _, _} Some{_}: e
    case Raw.Raw.Host{_, _, _, _, _, _, _} None{}: Unit{}

def started.keeps(~X: Data, h: Raw.Raw.Host<X>, -k: Nat, p: Maybe<&2, H.Pulse<X>>, +qs: List<&2, T.Bytes()>, e: {asked.of(X, h) == qs : List<&2, T.Bytes()>}) -> Keeps(X, Raw.Raw.started(~X, h, k, p), qs):
  match p:
    case None{}: Unit{}
    case Some{+pu}: put.keeps(~X, h, k, Raw.Raw.Slot.busy{pu}, qs, e)

def running.keeps(~X: Data, h: Raw.Raw.Host<X>, -k: Nat, s: Maybe<&2, Raw.Raw.Slot<X>>, drive: X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, +qs: List<&2, T.Bytes()>, e: {asked.of(X, h) == qs : List<&2, T.Bytes()>}) -> Keeps(X, Raw.Raw.running(~X, h, k, s, drive), qs):
  match h s:
    case Raw.Raw.Host{+ss, +hs, +top, +i, +as, +vs, +out} None{}: Unit{}
    case Raw.Raw.Host{+ss, +hs, +top, +i, +as, +vs, +out} Some{Raw.Raw.Slot.idle{+y}}: started.keeps(~X, Raw.Raw.Host{ss, hs, top, Nil{}, as, vs, out}, k, drive(y)(i), qs, e)
    case Raw.Raw.Host{+ss, +hs, +top, +i, +as, +vs, +out} Some{Raw.Raw.Slot.busy{_}}: Unit{}
    case Raw.Raw.Host{+ss, +hs, +top, +i, +as, +vs, +out} Some{Raw.Raw.Slot.over{}}: Unit{}

def waited.keeps(~X: Data, +h: Raw.Raw.Host<X>, +k: Nat, lost: Bool, p: H.Pulse<X>, +qs: List<&2, T.Bytes()>, e: {asked.of(X, h) == qs : List<&2, T.Bytes()>}) -> Keeps(X, Raw.Raw.waited(~X, h, k, lost, p), qs):
  match lost p:
    case True{} H.Pulse.reply{_, _}: say.keeps(~X, Raw.Raw.set(~X, h, k, Raw.Raw.Slot.over{}), [9n], qs, put.keeps(~X, h, k, Raw.Raw.Slot.over{}, qs, e))
    case True{} H.Pulse.end{_, _}: say.keeps(~X, Raw.Raw.set(~X, h, k, Raw.Raw.Slot.over{}), [9n], qs, put.keeps(~X, h, k, Raw.Raw.Slot.over{}, qs, e))
    case False{} H.Pulse.reply{+y, +q}: say.keeps(~X, Raw.Raw.set(~X, h, k, Raw.Raw.Slot.idle{y}), Con{0n, Con{Raw.Raw.size(q), Raw.Raw.numbers(q)}}, qs, put.keeps(~X, h, k, Raw.Raw.Slot.idle{y}, qs, e))
    case False{} H.Pulse.end{_, +o}: stop.keeps(~X, Raw.Raw.set(~X, h, k, Raw.Raw.Slot.over{}), o, qs, put.keeps(~X, h, k, Raw.Raw.Slot.over{}, qs, e))

def waiting.keeps(~X: Data, h: Raw.Raw.Host<X>, +k: Nat, s: Maybe<&2, Raw.Raw.Slot<X>>, +qs: List<&2, T.Bytes()>, e: {asked.of(X, h) == qs : List<&2, T.Bytes()>}) -> Keeps(X, Raw.Raw.waiting(~X, h, k, s), qs):
  match h s:
    case Raw.Raw.Host{_, _, _, _, _, _, _} None{}: Unit{}
    case Raw.Raw.Host{_, _, _, _, _, _, _} Some{Raw.Raw.Slot.idle{_}}: Unit{}
    case Raw.Raw.Host{_, _, _, _, _, _, _} Some{Raw.Raw.Slot.over{}}: Unit{}
    case Raw.Raw.Host{+ss, +hs, +top, +i, +as, Nil{}, +out} Some{Raw.Raw.Slot.busy{+p}}: waited.keeps(~X, Raw.Raw.Host{ss, hs, top, i, as, Nil{}, out}, k, False{}, p, qs, e)
    case Raw.Raw.Host{+ss, +hs, +top, +i, +as, Con{Raw.Raw.Seen{+lost, _}, +vs}, +out} Some{Raw.Raw.Slot.busy{+p}}: waited.keeps(~X, Raw.Raw.Host{ss, hs, top, i, as, vs, out}, k, lost, p, qs, e)

def held.keeps(~X: Data, h: Raw.Raw.Host<X>, m: Maybe<&2, T.Bytes()>, +qs: List<&2, T.Bytes()>, e: {asked.of(X, h) == qs : List<&2, T.Bytes()>}) -> Keeps(X, Maybe.bind(&2, T.Bytes(), Raw.Raw.Host<X>, m, bs => Raw.Raw.hold(~X, h, bs, Nil{})), qs):
  match m:
    case None{}: Unit{}
    case Some{+bs}: hold.keeps(~X, h, bs, Nil{}, qs, e)

def copied.keeps(~X: Data, h: Raw.Raw.Host<X>, s: Maybe<&2, Raw.Raw.Slot<X>>, read: X -> Maybe<&2, T.Bytes()>, +qs: List<&2, T.Bytes()>, e: {asked.of(X, h) == qs : List<&2, T.Bytes()>}) -> Keeps(X, Raw.Raw.copied(~X, h, s, read), qs):
  match s:
    case None{}: Unit{}
    case Some{Raw.Raw.Slot.idle{+y}}: held.keeps(~X, h, read(y), qs, e)
    case Some{Raw.Raw.Slot.busy{_}}: Unit{}
    case Some{Raw.Raw.Slot.over{}}: Unit{}

def freed.keeps(~X: Data, h: Raw.Raw.Host<X>, -k: Nat, m: Maybe<&2, T.Bytes()>, +qs: List<&2, T.Bytes()>, e: {asked.of(X, h) == qs : List<&2, T.Bytes()>}) -> Keeps(X, Raw.Raw.freed(~X, h, k, m), qs):
  match h m:
    case Raw.Raw.Host{_, _, _, _, _, _, _} Some{_}: e
    case Raw.Raw.Host{_, _, _, _, _, _, _} None{}: Unit{}

def closed.keeps(~X: Data, h: Raw.Raw.Host<X>, -k: Nat, s: Maybe<&2, Raw.Raw.Slot<X>>, +qs: List<&2, T.Bytes()>, e: {asked.of(X, h) == qs : List<&2, T.Bytes()>}) -> Keeps(X, Raw.Raw.closed(~X, h, k, s), qs):
  match s:
    case None{}: Unit{}
    case Some{_}: put.keeps(~X, h, k, Raw.Raw.Slot.over{}, qs, e)

# LAW: an operation keeps what the session has sent
def one.keeps(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, f: Co.Fix<X>, h: Raw.Raw.Host<X>, o: Raw.Raw, +qs: List<&2, T.Bytes()>, q: {is_quiet(o) == True{} : Bool}, e: {asked.of(X, h) == qs : List<&2, T.Bytes()>}) -> Keeps(X, Co.One(~X, ~read, ~drive, ~restore, f, h, o), qs):
  match f h o:
    case Co.Fix{+roles, +x, +i, +rs, +ls} +h Raw.Raw.open{+k}: opened.keeps(~X, h, k, Raw.Raw.slot(~X, h, k), Tn.Tree.nat.get(~X, roles, k), qs, e)
    case Co.Fix{+roles, +x, +i, +rs, +ls} +h Raw.Raw.byte{+b}: add.keeps(~X, h, Bool.pick(Maybe<&2, T.Bytes()>, Nat.is_lt(b, 256n), Some{[Sd.Word.from_nat(8n, b)]}, None{}), qs, e)
    case Co.Fix{+roles, +x, +i, +rs, +ls} +h Raw.Raw.part{+k, +a, +n}: add.keeps(~X, h, Raw.Raw.take(~X, h, k, a, n), qs, e)
    case Co.Fix{+roles, +x, +i, +rs, +ls} +h Raw.Raw.run{+k}: running.keeps(~X, h, k, Raw.Raw.slot(~X, h, k), y => bs => drive(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}})(False{})(y)(bs), qs, e)
    case Co.Fix{+roles, +x, +i, +rs, +ls} +h Raw.Raw.wait{+k}: waiting.keeps(~X, h, k, Raw.Raw.slot(~X, h, k), qs, e)
    case Co.Fix{+roles, +x, +i, +rs, +ls} +h Raw.Raw.copy{+k, +a, +n}: copied.keeps(~X, h, Raw.Raw.slot(~X, h, k), y => read(y)(a)(n), qs, e)
    case Co.Fix{+roles, +x, +i, +rs, +ls} +h Raw.Raw.free{+k}: freed.keeps(~X, h, k, Raw.Raw.take(~X, h, k, 0n, 0n), qs, e)
    case Co.Fix{+roles, +x, +i, +rs, +ls} +h Raw.Raw.close{+k}: closed.keeps(~X, h, k, Raw.Raw.slot(~X, h, k), qs, e)
    case Co.Fix{+roles, +x, +i, +rs, +ls} +h Raw.Raw.ask{+k, +a, +n}: K.ff(Keeps(X, Co.One(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, h, Raw.Raw.ask{k, a, n}), qs), q)
    case Co.Fix{+roles, +x, +i, +rs, +ls} +h Raw.Raw.replay{}: K.ff(Keeps(X, Co.One(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, h, Raw.Raw.replay{}), qs), q)
    case Co.Fix{+roles, +x, +i, +rs, +ls} Raw.Raw.Host{_, _, _, _, _, Nil{}, _} Raw.Raw.offer{_}: e
    case Co.Fix{+roles, +x, +i, +rs, +ls} Raw.Raw.Host{_, _, _, _, _, Nil{}, _} Raw.Raw.ended{_}: e
    case Co.Fix{+roles, +x, +i, +rs, +ls} Raw.Raw.Host{_, _, _, _, _, Nil{}, _} Raw.Raw.until{_, _, _}: e
    case Co.Fix{+roles, +x, +i, +rs, +ls} Raw.Raw.Host{_, _, _, _, _, Con{Raw.Raw.Seen{_, _}, _}, _} Raw.Raw.offer{_}: e
    case Co.Fix{+roles, +x, +i, +rs, +ls} Raw.Raw.Host{_, _, _, _, _, Con{Raw.Raw.Seen{_, _}, _}, _} Raw.Raw.ended{_}: e
    case Co.Fix{+roles, +x, +i, +rs, +ls} Raw.Raw.Host{_, _, _, _, _, Con{Raw.Raw.Seen{_, _}, _}, _} Raw.Raw.until{_, _, _}: e

# The operations that wait
# ------------------------

# they keep what the session has sent
def Calm(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>) -> Data:
  Co.Ex(Maybe<&2, Raw.Raw.Host<X>>, m => K.P2(Co.Waits(~X, ~read, ~drive, ~restore, f, g, ops, m), Keeps(X, m, asked.of(X, g))))

def calm.none(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>) -> Calm(~X, ~read, ~drive, ~restore, f, g, Nil{}):
  (Some{g}, (Wa.waits.none(~X, ~read, ~drive, ~restore, f, g), {==}))

def one.more(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, m: Maybe<&2, Raw.Raw.Host<X>>, +o: Raw.Raw, +qs: List<&2, T.Bytes()>, q: {is_quiet(o) == True{} : Bool}, h: Keeps(X, m, qs)) -> Keeps(X, Maybe.bind(&2, Raw.Raw.Host<X>, Raw.Raw.Host<X>, m, v => Co.One(~X, ~read, ~drive, ~restore, f, v, o)), qs):
  match m:
    case None{}: Unit{}
    case Some{+v}: one.keeps(~X, ~read, ~drive, ~restore, f, v, o, qs, q, h)

def calm.one(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +o: Raw.Raw, q: {is_quiet(o) == True{} : Bool}, h: Calm(~X, ~read, ~drive, ~restore, f, g, ops)) -> Calm(~X, ~read, ~drive, ~restore, f, g, K.rev(Nat, Op.code(o), ops)):
  match h:
    case Tuple{+m, Tuple{w, k}}:
      (Maybe.bind(&2, Raw.Raw.Host<X>, Raw.Raw.Host<X>, m, v => Co.One(~X, ~read, ~drive, ~restore, f, v, o)), (Wa.waits.one(~X, ~read, ~drive, ~restore, f, g, ops, m, o, w), one.more(~X, ~read, ~drive, ~restore, f, m, o, asked.of(X, g), q, k)))

# the operations ops make only one host
def waits.once(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +m: Maybe<&2, Raw.Raw.Host<X>>, +n: Maybe<&2, Raw.Raw.Host<X>>, h: Co.Waits(~X, ~read, ~drive, ~restore, f, g, ops, m), j: Co.Waits(~X, ~read, ~drive, ~restore, f, g, ops, n)) -> {m == n : Maybe<&2, Raw.Raw.Host<X>>}:
  match h j:
    case Tuple{+os, Tuple{+er, +ea}} Tuple{+ps, Tuple{+fr, +fa}}:
      +eo = K.some.inj(List<&2, Raw.Raw>, ps, os, Equal.trans(Maybe<&2, List<&2, Raw.Raw>>, Some{ps}, Raw.Raw.ops(Op.codes(ps)), Some{os},
        Equal.sym(Maybe<&2, List<&2, Raw.Raw>>, Raw.Raw.ops(Op.codes(ps)), Some{ps}, Op.codes.read(ps)),
        (%fr : {Raw.Raw.ops(_) == Some{os} : Maybe<&2, List<&2, Raw.Raw>>}; %Equal.sym(List<&2, Nat>, K.rev(Nat, ops, Nil{}), Op.codes(os), er) : {Raw.Raw.ops(_) == Some{os} : Maybe<&2, List<&2, Raw.Raw>>}; Op.codes.read(os))))
      %ea : {_ == n : Maybe<&2, Raw.Raw.Host<X>>}
      %eo : {Co.All(~X, ~read, ~drive, ~restore, f, _, Some{g}) == n : Maybe<&2, Raw.Raw.Host<X>>}
      fa

# LAW: what the operations that wait make of the host has sent the same
def calm.keeps(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +m: Maybe<&2, Raw.Raw.Host<X>>, h: Calm(~X, ~read, ~drive, ~restore, f, g, ops), w: Co.Waits(~X, ~read, ~drive, ~restore, f, g, ops, m)) -> Keeps(X, m, asked.of(X, g)):
  match h:
    case Tuple{+n, Tuple{v, k}}:
      %waits.once(~X, ~read, ~drive, ~restore, f, g, ops, n, m, v, w) : Keeps(X, _, asked.of(X, g))
      k
