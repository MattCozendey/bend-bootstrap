# The drive of shipped.bend is the one of raw_loop.bend for the machines of the pair
# ==================================================================================

import Base
import ../../../Shared/tree.bend as Tr
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../Model/host.bend as H
import ../Model/raw.bend as Raw
import ../Model/shipped.bend as Sh
import ../instances.bend as I

def running.same(h: Raw.Raw.Host<I.X>, +k: Nat, s: Maybe<&2, Raw.Raw.Slot<I.X>>) ->
  {Raw.Raw.running(~I.X, h, k, s, Sh.drive(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}})) == Raw.Raw.running(~I.X, h, k, s, y => bs => I.step(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}}, False{}, y, bs)) : Maybe<&2, Raw.Raw.Host<I.X>>}:
  match h s:
    case Raw.Raw.Host{_, _, _, _, _, _, _} Some{Raw.Raw.Slot.idle{_}}: {==}
    case Raw.Raw.Host{_, _, _, _, _, _, _} Some{Raw.Raw.Slot.busy{_}}: {==}
    case Raw.Raw.Host{_, _, _, _, _, _, _} Some{Raw.Raw.Slot.over{}}: {==}
    case Raw.Raw.Host{_, _, _, _, _, _, _} None{}: {==}

def one.same(p: Raw.Raw.Plan<I.X>, +h: Raw.Raw.Host<I.X>, o: Raw.Raw) -> {Raw.Raw.one(~I.X, ~Sh.drive, ~I.read, ~I.restore, p, h, o) == Raw.Raw.one(~I.X, ~(l => y => bs => I.step(l, False{}, y, bs)), ~I.read, ~I.restore, p, h, o) : Maybe<&2, Raw.Raw.Host<I.X>>}:
  match p o:
    case Raw.Raw.Plan{_, _, _, _} Raw.Raw.open{_}: {==}
    case Raw.Raw.Plan{_, _, _, _} Raw.Raw.byte{_}: {==}
    case Raw.Raw.Plan{_, _, _, _} Raw.Raw.part{_, _, _}: {==}
    case Raw.Raw.Plan{_, _, _, _} Raw.Raw.run{+k}: running.same(h, k, Raw.Raw.slot(~I.X, h, k))
    case Raw.Raw.Plan{_, _, _, _} Raw.Raw.wait{_}: {==}
    case Raw.Raw.Plan{_, _, _, _} Raw.Raw.copy{_, _, _}: {==}
    case Raw.Raw.Plan{_, _, _, _} Raw.Raw.free{_}: {==}
    case Raw.Raw.Plan{_, _, _, _} Raw.Raw.close{_}: {==}
    case Raw.Raw.Plan{_, _, _, _} Raw.Raw.ask{_, _, _}: {==}
    case Raw.Raw.Plan{_, _, _, _} Raw.Raw.replay{}: {==}
    case Raw.Raw.Plan{_, _, _, _} Raw.Raw.offer{_}: {==}
    case Raw.Raw.Plan{_, _, _, _} Raw.Raw.ended{_}: {==}
    case Raw.Raw.Plan{_, _, _, _} Raw.Raw.until{_, _, _}: {==}

def all.same(+p: Raw.Raw.Plan<I.X>, os: List<&2, Raw.Raw>, m: Maybe<&2, Raw.Raw.Host<I.X>>) -> {Raw.Raw.all(~I.X, ~Sh.drive, ~I.read, ~I.restore, p, os, m) == Raw.Raw.all(~I.X, ~(l => y => bs => I.step(l, False{}, y, bs)), ~I.read, ~I.restore, p, os, m) : Maybe<&2, Raw.Raw.Host<I.X>>}:
  match os m:
    case Nil{} None{}: {==}
    case Nil{} Some{_}: {==}
    case Con{_, _} None{}: {==}
    case Con{+o, +rest} Some{+h}:
      Equal.trans(Maybe<&2, Raw.Raw.Host<I.X>>, Raw.Raw.all(~I.X, ~Sh.drive, ~I.read, ~I.restore, p, rest, Raw.Raw.one(~I.X, ~Sh.drive, ~I.read, ~I.restore, p, h, o)), Raw.Raw.all(~I.X, ~(l => y => bs => I.step(l, False{}, y, bs)), ~I.read, ~I.restore, p, rest, Raw.Raw.one(~I.X, ~Sh.drive, ~I.read, ~I.restore, p, h, o)), Raw.Raw.all(~I.X, ~(l => y => bs => I.step(l, False{}, y, bs)), ~I.read, ~I.restore, p, rest, Raw.Raw.one(~I.X, ~(l => y => bs => I.step(l, False{}, y, bs)), ~I.read, ~I.restore, p, h, o)),
        all.same(p, rest, Raw.Raw.one(~I.X, ~Sh.drive, ~I.read, ~I.restore, p, h, o)), Equal.cong(Maybe<&2, Raw.Raw.Host<I.X>>, Maybe<&2, Raw.Raw.Host<I.X>>, z => Raw.Raw.all(~I.X, ~(l => y => bs => I.step(l, False{}, y, bs)), ~I.read, ~I.restore, p, rest, z), Raw.Raw.one(~I.X, ~Sh.drive, ~I.read, ~I.restore, p, h, o), Raw.Raw.one(~I.X, ~(l => y => bs => I.step(l, False{}, y, bs)), ~I.read, ~I.restore, p, h, o), one.same(p, h, o)))

def msg.same(+p: Raw.Raw.Plan<I.X>, +h: Raw.Raw.Host<I.X>, q: Maybe<&2, List<&2, Raw.Raw>>) ->
  {Maybe.bind(&2, List<&2, Raw.Raw>, Raw.Raw.Host<I.X>, q, os => Raw.Raw.all(~I.X, ~Sh.drive, ~I.read, ~I.restore, p, os, Some{h})) == Maybe.bind(&2, List<&2, Raw.Raw>, Raw.Raw.Host<I.X>, q, os => Raw.Raw.all(~I.X, ~(l => y => bs => I.step(l, False{}, y, bs)), ~I.read, ~I.restore, p, os, Some{h})) : Maybe<&2, Raw.Raw.Host<I.X>>}:
  match q:
    case None{}: {==}
    case Some{+os}: all.same(p, os, Some{h})

def turn.same(m: Maybe<&2, Raw.Raw.Host<I.X>>, -a: Raw.Raw.Host<I.X> -> T.Bytes() -> Oc.Outcome, -b: Raw.Raw.Host<I.X> -> T.Bytes() -> Oc.Outcome, e: @+v: Raw.Raw.Host<I.X> -> @+s: T.Bytes() -> {a(v)(s) == b(v)(s) : Oc.Outcome}) ->
  {Raw.Raw.turn(~I.X, m, a) == Raw.Raw.turn(~I.X, m, b) : Oc.Outcome}:
  match m:
    case None{}: {==}
    case Some{Raw.Raw.Host{+ss, +m, +top, +i, +qs, +vs, +out}}: e(Raw.Raw.Host{ss, m, top, i, qs, vs, Nil{}})(Raw.Raw.write(out))

# LEMMA
def loop.same(~S: Data, ~next: S -> T.Bytes() -> H.Pulse<S>, g: Nat, +p: Raw.Raw.Plan<I.X>, +h: Raw.Raw.Host<I.X>, t: H.Pulse<S>) ->
  {Raw.Raw.loop(~I.X, ~Sh.drive, ~I.read, ~I.restore, ~S, ~next, g, p, h, t) == Raw.Raw.loop(~I.X, ~(l => y => bs => I.step(l, False{}, y, bs)), ~I.read, ~I.restore, ~S, ~next, g, p, h, t) : Oc.Outcome}:
  match g t:
    case 0n H.Pulse.end{_, Oc.Outcome.halt{_, _}}: {==}
    case 0n H.Pulse.end{_, Oc.Outcome.yield{_}}: {==}
    case 0n H.Pulse.end{_, Oc.Outcome.out_of_memory{}}: {==}
    case 0n H.Pulse.end{_, Oc.Outcome.out_of_stack{}}: {==}
    case 0n H.Pulse.end{_, Oc.Outcome.refused{}}: {==}
    case 0n H.Pulse.end{_, Oc.Outcome.no_result{}}: {==}
    case 0n H.Pulse.end{_, Oc.Outcome.unsupported{}}: {==}
    case 0n H.Pulse.end{_, Oc.Outcome.trap{}}: {==}
    case 0n H.Pulse.end{_, Oc.Outcome.not_done{}}: {==}
    case 1n+_ H.Pulse.end{_, Oc.Outcome.halt{_, _}}: {==}
    case 1n+_ H.Pulse.end{_, Oc.Outcome.yield{_}}: {==}
    case 1n+_ H.Pulse.end{_, Oc.Outcome.out_of_memory{}}: {==}
    case 1n+_ H.Pulse.end{_, Oc.Outcome.out_of_stack{}}: {==}
    case 1n+_ H.Pulse.end{_, Oc.Outcome.refused{}}: {==}
    case 1n+_ H.Pulse.end{_, Oc.Outcome.no_result{}}: {==}
    case 1n+_ H.Pulse.end{_, Oc.Outcome.unsupported{}}: {==}
    case 1n+_ H.Pulse.end{_, Oc.Outcome.trap{}}: {==}
    case 1n+_ H.Pulse.end{_, Oc.Outcome.not_done{}}: {==}
    case 0n H.Pulse.reply{_, _}: {==}
    case 1n+(+k) H.Pulse.reply{+s, +q}:
      +os = Maybe.bind(&2, List<&2, Nat>, List<&2, Raw.Raw>, Raw.Raw.read(q), ns => Raw.Raw.ops(ns))
      Equal.trans(Oc.Outcome, Raw.Raw.turn(~I.X, Maybe.bind(&2, List<&2, Raw.Raw>, Raw.Raw.Host<I.X>, os, os => Raw.Raw.all(~I.X, ~Sh.drive, ~I.read, ~I.restore, p, os, Some{h})), v => x => Raw.Raw.loop(~I.X, ~Sh.drive, ~I.read, ~I.restore, ~S, ~next, k, p, v, next(s)(x))),
        Raw.Raw.turn(~I.X, Maybe.bind(&2, List<&2, Raw.Raw>, Raw.Raw.Host<I.X>, os, os => Raw.Raw.all(~I.X, ~(l => y => bs => I.step(l, False{}, y, bs)), ~I.read, ~I.restore, p, os, Some{h})), v => x => Raw.Raw.loop(~I.X, ~Sh.drive, ~I.read, ~I.restore, ~S, ~next, k, p, v, next(s)(x))),
        Raw.Raw.turn(~I.X, Maybe.bind(&2, List<&2, Raw.Raw>, Raw.Raw.Host<I.X>, os, os => Raw.Raw.all(~I.X, ~(l => y => bs => I.step(l, False{}, y, bs)), ~I.read, ~I.restore, p, os, Some{h})), v => x => Raw.Raw.loop(~I.X, ~(l => y => bs => I.step(l, False{}, y, bs)), ~I.read, ~I.restore, ~S, ~next, k, p, v, next(s)(x))),
        Equal.cong(Maybe<&2, Raw.Raw.Host<I.X>>, Oc.Outcome, z => Raw.Raw.turn(~I.X, z, v => x => Raw.Raw.loop(~I.X, ~Sh.drive, ~I.read, ~I.restore, ~S, ~next, k, p, v, next(s)(x))), Maybe.bind(&2, List<&2, Raw.Raw>, Raw.Raw.Host<I.X>, os, os => Raw.Raw.all(~I.X, ~Sh.drive, ~I.read, ~I.restore, p, os, Some{h})), Maybe.bind(&2, List<&2, Raw.Raw>, Raw.Raw.Host<I.X>, os, os => Raw.Raw.all(~I.X, ~(l => y => bs => I.step(l, False{}, y, bs)), ~I.read, ~I.restore, p, os, Some{h})), msg.same(p, h, os)),
        turn.same(Maybe.bind(&2, List<&2, Raw.Raw>, Raw.Raw.Host<I.X>, os, os => Raw.Raw.all(~I.X, ~(l => y => bs => I.step(l, False{}, y, bs)), ~I.read, ~I.restore, p, os, Some{h})), v => x => Raw.Raw.loop(~I.X, ~Sh.drive, ~I.read, ~I.restore, ~S, ~next, k, p, v, next(s)(x)), v => x => Raw.Raw.loop(~I.X, ~(l => y => bs => I.step(l, False{}, y, bs)), ~I.read, ~I.restore, ~S, ~next, k, p, v, next(s)(x)),
          +v => +x => loop.same(~S, ~next, k, p, v, next(s)(x))))

def small.next(s: Unit, a: T.Bytes()) -> H.Pulse<Unit>:
  H.Pulse.reply{s, a}

def small.same(+g: Nat, +p: Raw.Raw.Plan<I.X>, +h: Raw.Raw.Host<I.X>, +t: H.Pulse<Unit>) ->
  {Raw.Raw.loop(~I.X, ~Sh.drive, ~I.read, ~I.restore, ~Unit, ~small.next, g, p, h, t) == Raw.Raw.loop(~I.X, ~(l => y => bs => I.step(l, False{}, y, bs)), ~I.read, ~I.restore, ~Unit, ~small.next, g, p, h, t) : Oc.Outcome}:
  loop.same(~Unit, ~small.next, g, p, h, t)
