# The host at the message where low stops
# =======================================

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
import ../Model/follows.bend as F
import ../Model/raw_fall.bend as Rf
import ./low_waits.bend as Wa
import ./low_dead.bend as De
import ./low_quiet.bend as Qu
import ./low_turn.bend as Tu


# the host after the message bs
def Msg(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, g: Raw.Raw.Host<X>, bs: T.Bytes()) -> Maybe<&2, Raw.Raw.Host<X>>:
  Maybe.bind(&2, List<&2, Raw.Raw>, Raw.Raw.Host<X>, Maybe.bind(&2, List<&2, Nat>, List<&2, Raw.Raw>, Raw.Raw.read(bs), ns => Raw.Raw.ops(ns)), os => Co.All(~X, ~read, ~drive, ~restore, f, os, Some{g}))

def msg.is(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +m: Maybe<&2, Raw.Raw.Host<X>>, h: Co.Waits(~X, ~read, ~drive, ~restore, f, g, ops, m)) -> {Msg(~X, ~read, ~drive, ~restore, f, g, Lo.Numbers.write(ops, Nil{})) == m : Maybe<&2, Raw.Raw.Host<X>>}:
  match h:
    case Tuple{+os, Tuple{+er, +ea}}:
      %ea : {Msg(~X, ~read, ~drive, ~restore, f, g, Lo.Numbers.write(ops, Nil{})) == _ : Maybe<&2, Raw.Raw.Host<X>>}
      Equal.cong(Maybe<&2, List<&2, Raw.Raw>>, Maybe<&2, Raw.Raw.Host<X>>, z => Maybe.bind(&2, List<&2, Raw.Raw>, Raw.Raw.Host<X>, z, os => Co.All(~X, ~read, ~drive, ~restore, f, os, Some{g})),
        Maybe.bind(&2, List<&2, Nat>, List<&2, Raw.Raw>, Raw.Raw.read(Lo.Numbers.write(ops, Nil{})), ns => Raw.Raw.ops(ns)), Some{os}, Op.message.ops(ops, os, er))

def turned(-X: Data, m: Maybe<&2, Raw.Raw.Host<X>>, more: Raw.Raw.Host<X> -> T.Bytes() -> Maybe<&2, Raw.Raw.Host<X>>) -> Maybe<&2, Raw.Raw.Host<X>>:
  match m:
    case None{}: None{}
    case Some{Raw.Raw.Host{ss, hs, top, i, qs, vs, out}}: more(Raw.Raw.Host{ss, hs, top, i, qs, vs, Nil{}})(Raw.Raw.write(out))

# the host after 1 + n messages, if low sends so many and each has a meaning
def stops(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, n: Nat, +f: Co.Fix<X>, g: Raw.Raw.Host<X>, p: H.Pulse<Lo.Low<C>>) -> Maybe<&2, Raw.Raw.Host<X>>:
  match n p:
    case 0n H.Pulse.end{_, _}: None{}
    case 1n+_ H.Pulse.end{_, _}: None{}
    case 0n H.Pulse.reply{_, bs}: turned(X, Msg(~X, ~read, ~drive, ~restore, f, g, bs), v => _ => Some{v})
    case 1n+n H.Pulse.reply{+s, bs}: turned(X, Msg(~X, ~read, ~drive, ~restore, f, g, bs), v => answers => stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, v, Lo.Low.step(~C, ~next, s, answers)))

# what comes of the input after the message
def next.stop(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, n: Nat, +f: Co.Fix<X>, v: Raw.Raw.Host<X>, +s: Lo.Low<C>, answers: T.Bytes()) -> Maybe<&2, Raw.Raw.Host<X>>:
  match n:
    case 0n: Some{v}
    case 1n+n: stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, v, Lo.Low.step(~C, ~next, s, answers))

def reply.stops(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, n: Nat, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +s: Lo.Low<C>, +bs: T.Bytes()) -> {turned(X, Msg(~X, ~read, ~drive, ~restore, f, g, bs), v => answers => next.stop(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, v, s, answers)) == stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, H.Pulse.reply{s, bs}) : Maybe<&2, Raw.Raw.Host<X>>}:
  match n:
    case 0n: {==}
    case 1n+_: {==}

# the run of low that stops with o before its input n + 1
def cut(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, G: Nat, +f: Co.Fix<X>, g: Raw.Raw.Host<X>, n: Nat, o: Oc.Outcome, p: H.Pulse<Lo.Low<C>>) -> Oc.Outcome:
  Raw.Raw.loop(~X, ~(l => y => bs => drive(l)(False{})(y)(bs)), ~read, ~restore, ~F.Cut<Lo.Low<C>>, ~(k => a => F.Cut.next(~Lo.Low<C>, ~Lo.Low.step(~C, ~next), k, a)), G, Co.plan.of(X, f), g, F.Cut.after(~Lo.Low<C>, n, o, p))

def falls(~X: Data, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, f: Co.Fix<X>, qs: List<&2, T.Bytes()>) -> Oc.Outcome:
  match f:
    case Co.Fix{_, x, i, rs, _}: Rf.fall(~X, ~restore, x, i, rs, qs)

type Cutting<-H: Data, -A: Data, -B: @-v: H -> Data> is Data:
  Cutting.same{e: A}
  Cutting.fell{v: H, e: B(v)}

# same: as the run that does not stop. fell: at the host v
def Cuts(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +f: Co.Fix<X>, +a: Oc.Outcome, +b: Oc.Outcome, +m: Maybe<&2, Raw.Raw.Host<X>>) -> Data:
  Cutting<Raw.Raw.Host<X>, {a == b : Oc.Outcome}, v => K.P2({m == Some{v} : Maybe<&2, Raw.Raw.Host<X>>}, {a == falls(~X, ~restore, f, Raw.Raw.sent(~X, v)) : Oc.Outcome})>

def limit.falls(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, G: Nat, f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +k: F.Cut<Lo.Low<C>>, o: Oc.Outcome, l: {Rf.is_limit(o) == True{} : Bool}) ->
  {Raw.Raw.loop(~X, ~(l => y => bs => drive(l)(False{})(y)(bs)), ~read, ~restore, ~F.Cut<Lo.Low<C>>, ~(k => a => F.Cut.next(~Lo.Low<C>, ~Lo.Low.step(~C, ~next), k, a)), G, Co.plan.of(X, f), g, H.Pulse.end{k, o}) == falls(~X, ~restore, f, Raw.Raw.sent(~X, g)) : Oc.Outcome}:
  match G f o:
    case 0n Co.Fix{+roles, +x, +i, +rs, +ls} Oc.Outcome.halt{+a, +b}: K.ff({Raw.Raw.loop(~X, ~(l => y => bs => drive(l)(False{})(y)(bs)), ~read, ~restore, ~F.Cut<Lo.Low<C>>, ~(k => a => F.Cut.next(~Lo.Low<C>, ~Lo.Low.step(~C, ~next), k, a)), 0n, Co.plan.of(X, Co.Fix{roles, x, i, rs, ls}), g, H.Pulse.end{k, Oc.Outcome.halt{a, b}}) == falls(~X, ~restore, Co.Fix{roles, x, i, rs, ls}, Raw.Raw.sent(~X, g)) : Oc.Outcome}, l)
    case 0n Co.Fix{+roles, +x, +i, +rs, +ls} Oc.Outcome.yield{+a}: K.ff({Raw.Raw.loop(~X, ~(l => y => bs => drive(l)(False{})(y)(bs)), ~read, ~restore, ~F.Cut<Lo.Low<C>>, ~(k => a => F.Cut.next(~Lo.Low<C>, ~Lo.Low.step(~C, ~next), k, a)), 0n, Co.plan.of(X, Co.Fix{roles, x, i, rs, ls}), g, H.Pulse.end{k, Oc.Outcome.yield{a}}) == falls(~X, ~restore, Co.Fix{roles, x, i, rs, ls}, Raw.Raw.sent(~X, g)) : Oc.Outcome}, l)
    case 0n Co.Fix{+roles, +x, +i, +rs, +ls} Oc.Outcome.out_of_memory{}: {==}
    case 0n Co.Fix{+roles, +x, +i, +rs, +ls} Oc.Outcome.out_of_stack{}: {==}
    case 0n Co.Fix{+roles, +x, +i, +rs, +ls} Oc.Outcome.refused{}: {==}
    case 0n Co.Fix{+roles, +x, +i, +rs, +ls} Oc.Outcome.no_result{}: K.ff({Raw.Raw.loop(~X, ~(l => y => bs => drive(l)(False{})(y)(bs)), ~read, ~restore, ~F.Cut<Lo.Low<C>>, ~(k => a => F.Cut.next(~Lo.Low<C>, ~Lo.Low.step(~C, ~next), k, a)), 0n, Co.plan.of(X, Co.Fix{roles, x, i, rs, ls}), g, H.Pulse.end{k, Oc.Outcome.no_result{}}) == falls(~X, ~restore, Co.Fix{roles, x, i, rs, ls}, Raw.Raw.sent(~X, g)) : Oc.Outcome}, l)
    case 0n Co.Fix{+roles, +x, +i, +rs, +ls} Oc.Outcome.trap{}: K.ff({Raw.Raw.loop(~X, ~(l => y => bs => drive(l)(False{})(y)(bs)), ~read, ~restore, ~F.Cut<Lo.Low<C>>, ~(k => a => F.Cut.next(~Lo.Low<C>, ~Lo.Low.step(~C, ~next), k, a)), 0n, Co.plan.of(X, Co.Fix{roles, x, i, rs, ls}), g, H.Pulse.end{k, Oc.Outcome.trap{}}) == falls(~X, ~restore, Co.Fix{roles, x, i, rs, ls}, Raw.Raw.sent(~X, g)) : Oc.Outcome}, l)
    case 0n Co.Fix{+roles, +x, +i, +rs, +ls} Oc.Outcome.not_done{}: K.ff({Raw.Raw.loop(~X, ~(l => y => bs => drive(l)(False{})(y)(bs)), ~read, ~restore, ~F.Cut<Lo.Low<C>>, ~(k => a => F.Cut.next(~Lo.Low<C>, ~Lo.Low.step(~C, ~next), k, a)), 0n, Co.plan.of(X, Co.Fix{roles, x, i, rs, ls}), g, H.Pulse.end{k, Oc.Outcome.not_done{}}) == falls(~X, ~restore, Co.Fix{roles, x, i, rs, ls}, Raw.Raw.sent(~X, g)) : Oc.Outcome}, l)
    case 0n Co.Fix{+roles, +x, +i, +rs, +ls} Oc.Outcome.unsupported{}: K.ff({Raw.Raw.loop(~X, ~(l => y => bs => drive(l)(False{})(y)(bs)), ~read, ~restore, ~F.Cut<Lo.Low<C>>, ~(k => a => F.Cut.next(~Lo.Low<C>, ~Lo.Low.step(~C, ~next), k, a)), 0n, Co.plan.of(X, Co.Fix{roles, x, i, rs, ls}), g, H.Pulse.end{k, Oc.Outcome.unsupported{}}) == falls(~X, ~restore, Co.Fix{roles, x, i, rs, ls}, Raw.Raw.sent(~X, g)) : Oc.Outcome}, l)
    case 1n+(+G) Co.Fix{+roles, +x, +i, +rs, +ls} Oc.Outcome.halt{+a, +b}: K.ff({Raw.Raw.loop(~X, ~(l => y => bs => drive(l)(False{})(y)(bs)), ~read, ~restore, ~F.Cut<Lo.Low<C>>, ~(k => a => F.Cut.next(~Lo.Low<C>, ~Lo.Low.step(~C, ~next), k, a)), 1n+G, Co.plan.of(X, Co.Fix{roles, x, i, rs, ls}), g, H.Pulse.end{k, Oc.Outcome.halt{a, b}}) == falls(~X, ~restore, Co.Fix{roles, x, i, rs, ls}, Raw.Raw.sent(~X, g)) : Oc.Outcome}, l)
    case 1n+(+G) Co.Fix{+roles, +x, +i, +rs, +ls} Oc.Outcome.yield{+a}: K.ff({Raw.Raw.loop(~X, ~(l => y => bs => drive(l)(False{})(y)(bs)), ~read, ~restore, ~F.Cut<Lo.Low<C>>, ~(k => a => F.Cut.next(~Lo.Low<C>, ~Lo.Low.step(~C, ~next), k, a)), 1n+G, Co.plan.of(X, Co.Fix{roles, x, i, rs, ls}), g, H.Pulse.end{k, Oc.Outcome.yield{a}}) == falls(~X, ~restore, Co.Fix{roles, x, i, rs, ls}, Raw.Raw.sent(~X, g)) : Oc.Outcome}, l)
    case 1n+_ Co.Fix{+roles, +x, +i, +rs, +ls} Oc.Outcome.out_of_memory{}: {==}
    case 1n+_ Co.Fix{+roles, +x, +i, +rs, +ls} Oc.Outcome.out_of_stack{}: {==}
    case 1n+_ Co.Fix{+roles, +x, +i, +rs, +ls} Oc.Outcome.refused{}: {==}
    case 1n+(+G) Co.Fix{+roles, +x, +i, +rs, +ls} Oc.Outcome.no_result{}: K.ff({Raw.Raw.loop(~X, ~(l => y => bs => drive(l)(False{})(y)(bs)), ~read, ~restore, ~F.Cut<Lo.Low<C>>, ~(k => a => F.Cut.next(~Lo.Low<C>, ~Lo.Low.step(~C, ~next), k, a)), 1n+G, Co.plan.of(X, Co.Fix{roles, x, i, rs, ls}), g, H.Pulse.end{k, Oc.Outcome.no_result{}}) == falls(~X, ~restore, Co.Fix{roles, x, i, rs, ls}, Raw.Raw.sent(~X, g)) : Oc.Outcome}, l)
    case 1n+(+G) Co.Fix{+roles, +x, +i, +rs, +ls} Oc.Outcome.trap{}: K.ff({Raw.Raw.loop(~X, ~(l => y => bs => drive(l)(False{})(y)(bs)), ~read, ~restore, ~F.Cut<Lo.Low<C>>, ~(k => a => F.Cut.next(~Lo.Low<C>, ~Lo.Low.step(~C, ~next), k, a)), 1n+G, Co.plan.of(X, Co.Fix{roles, x, i, rs, ls}), g, H.Pulse.end{k, Oc.Outcome.trap{}}) == falls(~X, ~restore, Co.Fix{roles, x, i, rs, ls}, Raw.Raw.sent(~X, g)) : Oc.Outcome}, l)
    case 1n+(+G) Co.Fix{+roles, +x, +i, +rs, +ls} Oc.Outcome.not_done{}: K.ff({Raw.Raw.loop(~X, ~(l => y => bs => drive(l)(False{})(y)(bs)), ~read, ~restore, ~F.Cut<Lo.Low<C>>, ~(k => a => F.Cut.next(~Lo.Low<C>, ~Lo.Low.step(~C, ~next), k, a)), 1n+G, Co.plan.of(X, Co.Fix{roles, x, i, rs, ls}), g, H.Pulse.end{k, Oc.Outcome.not_done{}}) == falls(~X, ~restore, Co.Fix{roles, x, i, rs, ls}, Raw.Raw.sent(~X, g)) : Oc.Outcome}, l)
    case 1n+(+G) Co.Fix{+roles, +x, +i, +rs, +ls} Oc.Outcome.unsupported{}: K.ff({Raw.Raw.loop(~X, ~(l => y => bs => drive(l)(False{})(y)(bs)), ~read, ~restore, ~F.Cut<Lo.Low<C>>, ~(k => a => F.Cut.next(~Lo.Low<C>, ~Lo.Low.step(~C, ~next), k, a)), 1n+G, Co.plan.of(X, Co.Fix{roles, x, i, rs, ls}), g, H.Pulse.end{k, Oc.Outcome.unsupported{}}) == falls(~X, ~restore, Co.Fix{roles, x, i, rs, ls}, Raw.Raw.sent(~X, g)) : Oc.Outcome}, l)

def end.same(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, G: Nat, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +n: Nat, +o: Oc.Outcome, +s: Lo.Low<C>, z: Oc.Outcome) -> {cut(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, n, o, H.Pulse.end{s, z}) == Tu.rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, H.Pulse.end{s, z}) : Oc.Outcome}:
  match G z:
    case 0n Oc.Outcome.halt{_, _}: {==}
    case 0n Oc.Outcome.yield{_}: {==}
    case 0n Oc.Outcome.out_of_memory{}: {==}
    case 0n Oc.Outcome.out_of_stack{}: {==}
    case 0n Oc.Outcome.refused{}: {==}
    case 0n Oc.Outcome.no_result{}: {==}
    case 0n Oc.Outcome.trap{}: {==}
    case 0n Oc.Outcome.not_done{}: {==}
    case 0n Oc.Outcome.unsupported{}: {==}
    case 1n+_ Oc.Outcome.halt{_, _}: {==}
    case 1n+_ Oc.Outcome.yield{_}: {==}
    case 1n+_ Oc.Outcome.out_of_memory{}: {==}
    case 1n+_ Oc.Outcome.out_of_stack{}: {==}
    case 1n+_ Oc.Outcome.refused{}: {==}
    case 1n+_ Oc.Outcome.no_result{}: {==}
    case 1n+_ Oc.Outcome.trap{}: {==}
    case 1n+_ Oc.Outcome.not_done{}: {==}
    case 1n+_ Oc.Outcome.unsupported{}: {==}

def cut.turn(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +G: Nat, +f: Co.Fix<X>, m: Maybe<&2, Raw.Raw.Host<X>>, n: Nat, +o: Oc.Outcome, +s: Lo.Low<C>, +l: {Rf.is_limit(o) == True{} : Bool},
  ih: @+g: Raw.Raw.Host<X> -> @+n: Nat -> @+p: H.Pulse<Lo.Low<C>> -> Cuts(~X, ~read, ~drive, ~restore, ~C, ~next, f, cut(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, n, o, p), Tu.rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, p), stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, p))) ->
  Cuts(~X, ~read, ~drive, ~restore, ~C, ~next, f, Raw.Raw.turn(~X, m, v => answers => Raw.Raw.loop(~X, ~(l => y => bs => drive(l)(False{})(y)(bs)), ~read, ~restore, ~F.Cut<Lo.Low<C>>, ~(k => a => F.Cut.next(~Lo.Low<C>, ~Lo.Low.step(~C, ~next), k, a)), G, Co.plan.of(X, f), v, F.Cut.next(~Lo.Low<C>, ~Lo.Low.step(~C, ~next), F.Cut{n, o, s}, answers))),
    Raw.Raw.turn(~X, m, v => answers => Tu.rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, v, Lo.Low.step(~C, ~next, s, answers))),
    turned(X, m, v => answers => next.stop(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, v, s, answers))):
  match m n:
    case None{} 0n: Cutting.same{{==}}
    case None{} 1n+_: Cutting.same{{==}}
    case Some{Raw.Raw.Host{+ss, +hs, +top, +i, +qs, +vs, +out}} 0n:
      Cutting.fell{Raw.Raw.Host{ss, hs, top, i, qs, vs, Nil{}}, ({==}, limit.falls(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, Raw.Raw.Host{ss, hs, top, i, qs, vs, Nil{}}, F.Cut{0n, o, s}, o, l))}
    case Some{Raw.Raw.Host{+ss, +hs, +top, +i, +qs, +vs, +out}} 1n+(+n): ih(Raw.Raw.Host{ss, hs, top, i, qs, vs, Nil{}})(n)(Lo.Low.step(~C, ~next, s, Raw.Raw.write(out)))

# LAW: a run that stops is the run that goes on, or it falls at the host of that message
def cut.is(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, G: Nat, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +n: Nat, +o: Oc.Outcome, p: H.Pulse<Lo.Low<C>>, +l: {Rf.is_limit(o) == True{} : Bool}) -> Cuts(~X, ~read, ~drive, ~restore, ~C, ~next, f, cut(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, n, o, p), Tu.rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, p), stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, p)):
  match G p:
    case 0n H.Pulse.end{+s, +z}: Cutting.same{end.same(~X, ~read, ~drive, ~restore, ~C, ~next, 0n, f, g, n, o, s, z)}
    case 1n+(+G) H.Pulse.end{+s, +z}: Cutting.same{end.same(~X, ~read, ~drive, ~restore, ~C, ~next, 1n+G, f, g, n, o, s, z)}
    case 0n H.Pulse.reply{_, _}: Cutting.same{{==}}
    case 1n+(+G) H.Pulse.reply{+s, +bs}:
      %reply.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, s, bs) : Cuts(~X, ~read, ~drive, ~restore, ~C, ~next, f, cut(~X, ~read, ~drive, ~restore, ~C, ~next, 1n+G, f, g, n, o, H.Pulse.reply{s, bs}), Tu.rawly(~X, ~read, ~drive, ~restore, ~C, ~next, 1n+G, f, g, H.Pulse.reply{s, bs}), _)
      cut.turn(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, Msg(~X, ~read, ~drive, ~restore, f, g, bs), n, o, s, l, +g => +n => +p => cut.is(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, n, o, p, l))
