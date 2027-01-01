# The turn of low after a request
# ===============================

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
import ./low_waits.bend as Wa
import ./low_dead.bend as De


# the raw host with fuel G
def rawly(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, G: Nat, +f: Co.Fix<X>, g: Raw.Raw.Host<X>, p: H.Pulse<Lo.Low<C>>) -> Oc.Outcome:
  Raw.Raw.loop(~X, ~(l => y => bs => drive(l)(False{})(y)(bs)), ~read, ~restore, ~Lo.Low<C>, ~Lo.Low.step(~C, ~next), G, Co.plan.of(X, f), g, p)

# low, which may still do n requests without a message, with what the last one came to
def ran(~C: Data, ~next: C -> H.Answer -> H.Action<C>, +n: Nat, d: Lo.Did, c: C) -> H.Pulse<Lo.Low<C>>:
  Lo.Low.did(~C, d, c, e => u => a => Lo.Low.go(~C, ~next, n, u, next(e)(a)))

def end.is(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, G: Nat, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +s: Lo.Low<C>, +bs: T.Bytes()) -> {rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, H.Pulse.end{s, Oc.Outcome.halt{Nil{}, bs}}) == Raw.Raw.end(~X, g, Raw.Raw.read(bs)) : Oc.Outcome}:
  match G:
    case 0n: {==}
    case 1n+_: {==}

def bad.is(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +G: Nat, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>) -> {rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, Lo.Low.wrong(~C)) == Oc.Outcome.unsupported{} : Oc.Outcome}:
  end.is(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, Lo.Low.over{}, Nil{})

def ends.is(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +G: Nat, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +ns: List<&2, Nat>) -> {rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, Lo.Low.ends(~C, ns)) == Raw.Raw.end(~X, g, Some{ns}) : Oc.Outcome}:
  Equal.trans(Oc.Outcome, rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, Lo.Low.ends(~C, ns)), Raw.Raw.end(~X, g, Raw.Raw.read(Raw.Raw.write(ns))), Raw.Raw.end(~X, g, Some{ns}),
    end.is(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, Lo.Low.over{}, Raw.Raw.write(ns)), Equal.cong(Maybe<&2, List<&2, Nat>>, Oc.Outcome, z => Raw.Raw.end(~X, g, z), Raw.Raw.read(Raw.Raw.write(ns)), Some{ns}, Op.numbers.read(ns)))

# The answers
# -----------

type Way<-A: Data, -B: Data, -C: Data> is Data:
  Way.wrong{e: A}
  Way.stop{e: B}
  Way.plain{e: C}

def Ways(+a: H.Answer) -> Data:
  Way<{a == H.Answer.unsupported{} : H.Answer}, {a == H.Answer.not_done{} : H.Answer}, {De.plain(a) == True{} : Bool}>

def way.is(a: H.Answer) -> Ways(a):
  match a:
    case H.Answer.unsupported{}: Way.wrong{{==}}
    case H.Answer.not_done{}: Way.stop{{==}}
    case H.Answer.ok{}: Way.plain{{==}}
    case H.Answer.links{_}: Way.plain{{==}}
    case H.Answer.bit{_}: Way.plain{{==}}
    case H.Answer.output{_, _}: Way.plain{{==}}
    case H.Answer.region{_}: Way.plain{{==}}
    case H.Answer.lost{}: Way.plain{{==}}
    case H.Answer.halt{_}: Way.plain{{==}}
    case H.Answer.yield{}: Way.plain{{==}}
    case H.Answer.out_of_memory{}: Way.plain{{==}}
    case H.Answer.out_of_stack{}: Way.plain{{==}}
    case H.Answer.refused{}: Way.plain{{==}}
    case H.Answer.no_result{}: Way.plain{{==}}
    case H.Answer.trap{}: Way.plain{{==}}

# a plain answer goes to the coordinator, in low and in the loop
def heard.plain(~C: Data, a: H.Answer, -t: Lo.Tabs, -more: Lo.Tabs -> H.Answer -> H.Pulse<Lo.Low<C>>, e: {De.plain(a) == True{} : Bool}) -> {Lo.Low.heard(~C, t, a, more) == more(t)(a) : H.Pulse<Lo.Low<C>>}:
  match a:
    case H.Answer.unsupported{}: K.ff({Lo.Low.heard(~C, t, H.Answer.unsupported{}, more) == more(t)(H.Answer.unsupported{}) : H.Pulse<Lo.Low<C>>}, e)
    case H.Answer.not_done{}: K.ff({Lo.Low.heard(~C, t, H.Answer.not_done{}, more) == more(t)(H.Answer.not_done{}) : H.Pulse<Lo.Low<C>>}, e)
    case H.Answer.ok{}: {==}
    case H.Answer.links{_}: {==}
    case H.Answer.bit{_}: {==}
    case H.Answer.output{_, _}: {==}
    case H.Answer.region{_}: {==}
    case H.Answer.lost{}: {==}
    case H.Answer.halt{_}: {==}
    case H.Answer.yield{}: {==}
    case H.Answer.out_of_memory{}: {==}
    case H.Answer.out_of_stack{}: {==}
    case H.Answer.refused{}: {==}
    case H.Answer.no_result{}: {==}
    case H.Answer.trap{}: {==}

def next.plain(~H0: Data, a: H.Answer, -h: H0, -more: H0 -> H.Answer -> H.Response<H0>, e: {De.plain(a) == True{} : Bool}) -> {H.Answer.next(~H0, h, a, more) == more(h)(a) : H.Response<H0>}:
  match a:
    case H.Answer.unsupported{}: K.ff({H.Answer.next(~H0, h, H.Answer.unsupported{}, more) == more(h)(H.Answer.unsupported{}) : H.Response<H0>}, e)
    case H.Answer.not_done{}: K.ff({H.Answer.next(~H0, h, H.Answer.not_done{}, more) == more(h)(H.Answer.not_done{}) : H.Response<H0>}, e)
    case H.Answer.ok{}: {==}
    case H.Answer.links{_}: {==}
    case H.Answer.bit{_}: {==}
    case H.Answer.output{_, _}: {==}
    case H.Answer.region{_}: {==}
    case H.Answer.lost{}: {==}
    case H.Answer.halt{_}: {==}
    case H.Answer.yield{}: {==}
    case H.Answer.out_of_memory{}: {==}
    case H.Answer.out_of_stack{}: {==}
    case H.Answer.refused{}: {==}
    case H.Answer.no_result{}: {==}
    case H.Answer.trap{}: {==}

# After an operation without a meaning
# ------------------------------------

type Halt<-A: Data, -B: Data> is Data:
  Halt.wrong{e: A}
  Halt.late{e: B}

# late: the raw host has no fuel for the message
def Halts(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +G: Nat, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +p: H.Pulse<Lo.Low<C>>) -> Data:
  Halt<{rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, p) == Oc.Outcome.unsupported{} : Oc.Outcome}, K.P2({G == 0n : Nat}, {rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, p) == Oc.Outcome.not_done{} : Oc.Outcome})>


def flush.dead(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, G: Nat, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +s: Lo.Low<C>, +ops: List<&2, Nat>, w: Co.Waits(~X, ~read, ~drive, ~restore, f, g, ops, None{})) -> Halts(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, H.Pulse.reply{s, Lo.Numbers.write(ops, Nil{})}):
  match G:
    case 0n: Halt.late{({==}, {==})}
    case 1n+(+n): Halt.wrong{Wa.waits.round(~X, ~read, ~drive, ~restore, ~Lo.Low<C>, ~Lo.Low.step(~C, ~next), n, f, g, s, ops, None{}, w)}

def acts.dead(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +G: Nat, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, t: Lo.Tabs, +act: H.Action<C>, w: De.Lost(~X, ~read, ~drive, ~restore, f, g, t)) -> Halts(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, Lo.Low.sends(~C, t, u => Lo.Low.acts{u, act})):
  match t:
    case Lo.Tabs{+table, +held, +slots, +marks, +top, +size, +links, +rt, +ops}: flush.dead(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, Lo.Low.acts{Lo.Tabs{table, held, slots, marks, top, size, links, rt, Nil{}}, act}, ops, w)

def waits.dead(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +G: Nat, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, t: Lo.Tabs, +q: Lo.Wait, +c: C, w: De.Lost(~X, ~read, ~drive, ~restore, f, g, t)) -> Halts(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, Lo.Low.sends(~C, t, u => Lo.Low.waits{u, q, c})):
  match t:
    case Lo.Tabs{+table, +held, +slots, +marks, +top, +size, +links, +rt, +ops}: flush.dead(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, Lo.Low.waits{Lo.Tabs{table, held, slots, marks, top, size, links, rt, Nil{}}, q, c}, ops, w)

def done.dead(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +G: Nat, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, t: Lo.Tabs, +a: H.Answer, w: De.Lost(~X, ~read, ~drive, ~restore, f, g, t)) -> Halts(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, Lo.Low.done(~C, t, a)):
  match t:
    case Lo.Tabs{+table, +held, +slots, +marks, +top, +size, +links, +rt, Nil{}}:
      K.none.some(Raw.Raw.Host<X>, Halts(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, Lo.Low.done(~C, Lo.Tabs{table, held, slots, marks, top, size, links, rt, Nil{}}, a)), g, Equal.sym(Maybe<&2, Raw.Raw.Host<X>>, Some{g}, None{}, Wa.waits.empty(~X, ~read, ~drive, ~restore, f, g, None{}, w)))
    case Lo.Tabs{+table, +held, +slots, +marks, +top, +size, +links, +rt, Con{+o, +rest}}: flush.dead(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, Lo.Low.acts{Lo.Tabs{table, held, slots, marks, top, size, links, rt, Nil{}}, H.Action.done{a}}, Con{o, rest}, w)

def did.dead(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +G: Nat, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +n: Nat, +c: C, +d: Lo.Did, h: De.Dies(~X, ~read, ~drive, ~restore, f, g, d),
  ih: @+t: Lo.Tabs -> @+act: H.Action<C> -> De.Lost(~X, ~read, ~drive, ~restore, f, g, t) -> Halts(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, Lo.Low.go(~C, ~next, n, t, act))) -> Halts(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, ran(~C, ~next, n, d, c)):
  match h:
    case De.Dead.bad{e}:
      %Equal.sym(Lo.Did, d, Lo.Did.bad{}, e) : Halts(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, ran(~C, ~next, n, _, c))
      Halt.wrong{bad.is(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g)}
    case De.Dead.say{+t, +a, Co.Three{e, pl, w}}:
      %Equal.sym(Lo.Did, d, Lo.Did.say{t, a}, e) : Halts(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, ran(~C, ~next, n, _, c))
      %Equal.sym(H.Pulse<Lo.Low<C>>, Lo.Low.heard(~C, t, a, u => b => Lo.Low.go(~C, ~next, n, u, next(c)(b))), Lo.Low.go(~C, ~next, n, t, next(c)(a)), heard.plain(~C, a, t, u => b => Lo.Low.go(~C, ~next, n, u, next(c)(b)), pl)) : Halts(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, _)
      ih(t)(next(c)(a))(w)
    case De.Dead.send{+t, +q, Tuple{e, w}}:
      %Equal.sym(Lo.Did, d, Lo.Did.send{t, q}, e) : Halts(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, ran(~C, ~next, n, _, c))
      waits.dead(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, t, q, c, w)

# LAW: low goes on, and ends as unsupported
def go.dead(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, left: Nat, act: H.Action<C>, +G: Nat, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +t: Lo.Tabs, w: De.Lost(~X, ~read, ~drive, ~restore, f, g, t)) -> Halts(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, Lo.Low.go(~C, ~next, left, t, act)):
  match left act:
    case 0n H.Action.done{+a}: done.dead(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, t, a, w)
    case 1n+_ H.Action.done{+a}: done.dead(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, t, a, w)
    case 0n H.Action.send{+c, +q}: acts.dead(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, t, H.Action.send{c, q}, w)
    case 1n+(+n) H.Action.send{+c, +q}: did.dead(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, n, c, Lo.Low.does(t, q), De.does.dead(~X, ~read, ~drive, ~restore, f, g, t, q, w), +t => +act => w => go.dead(~X, ~read, ~drive, ~restore, ~C, ~next, n, act, G, f, g, t, w))

# The turn
# --------

def Stay(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +c: C, +o: Oc.Outcome, +r: H.Response<H.Host<Bi.E(~X), X>>, +G: Nat, +n: Nat, +k: Co.Core<X>, +ops: List<&2, Nat>, +a: H.Answer) -> Data:
  Co.Three<{o == rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, Lo.Low.go(~C, ~next, n, Co.tabs.of(~X, f, k, ops), next(c)(a))) : Oc.Outcome},
    Co.Three<{r == H.Response{Co.loop.of(~X, f, k), a} : H.Response<H.Host<Bi.E(~X), X>>}, {De.plain(a) == True{} : Bool}, Co.Ok(~X, f, k)>, Co.Waits(~X, ~read, ~drive, ~restore, f, g, ops, Some{Co.raw.of(X, k)})>

type Turn<-Wrong: Data, -Core: Data, -Stop: @-k: Core -> Data, -Late: Data, -RH: Data, -Now: @-g: RH -> @-k: Core -> @-ops: List<&2, Nat> -> @-a: H.Answer -> Data, -Next: @-g: RH -> @-k: Core -> @-ops: List<&2, Nat> -> @-a: H.Answer -> Data> is Data:
  Turn.wrong{h: Wrong}
  Turn.stop{k: Core, h: Stop(k)}
  Turn.late{h: Late}
  Turn.now{g: RH, k: Core, ops: List<&2, Nat>, a: H.Answer, h: Now(g)(k)(ops)(a)}
  Turn.next{g: RH, k: Core, ops: List<&2, Nat>, a: H.Answer, h: Next(g)(k)(ops)(a)}

# wrong: both end as unsupported. stop: both end as not_done. late: the raw host has no fuel for a message. now: low goes on without a message. next: after one
def Turns(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +f: Co.Fix<X>, +c: C, +o: Oc.Outcome, +r: H.Response<H.Host<Bi.E(~X), X>>, -Late: Data, +G: Nat, +n: Nat, -Next: @-g: Raw.Raw.Host<X> -> @-k: Co.Core<X> -> @-ops: List<&2, Nat> -> @-a: H.Answer -> Data) -> Data:
  Turn<K.P2({o == Oc.Outcome.unsupported{} : Oc.Outcome}, Co.Wrong(~X, r)), Co.Core<X>, k => K.P2({o == Oc.Outcome.not_done{} : Oc.Outcome}, {r == H.Response{Co.loop.of(~X, f, k), H.Answer.not_done{}} : H.Response<H.Host<Bi.E(~X), X>>}),
    K.P2(Late, {o == Oc.Outcome.not_done{} : Oc.Outcome}), Raw.Raw.Host<X>, g => k => ops => a => Stay(~X, ~read, ~drive, ~restore, ~C, ~next, f, g, c, o, r, G, n, k, ops, a), Next>

def Nows(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +c: C, +G: Nat, +n: Nat, +d: Lo.Did, +r: H.Response<H.Host<Bi.E(~X), X>>) -> Data:
  Turns(~X, ~read, ~drive, ~restore, ~C, ~next, f, c, rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, ran(~C, ~next, n, d, c)), r, {G == 0n : Nat}, G, n, g => k => ops => a => Empty)


def halt.turn(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +c: C, +G: Nat, +n: Nat, +p: H.Pulse<Lo.Low<C>>, +r: H.Response<H.Host<Bi.E(~X), X>>, wrong: Co.Wrong(~X, r), h: Halts(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, p)) -> Turns(~X, ~read, ~drive, ~restore, ~C, ~next, f, c, rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, p), r, {G == 0n : Nat}, G, n, g => k => ops => a => Empty):
  match h:
    case Halt.wrong{e}: Turn.wrong{(e, wrong)}
    case Halt.late{e}: Turn.late{e}

def dead.now(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +c: C, +G: Nat, +n: Nat, +t: Lo.Tabs, +a: H.Answer, +r: H.Response<H.Host<Bi.E(~X), X>>, wrong: Co.Wrong(~X, r), h: Halts(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, Lo.Low.go(~C, ~next, n, t, next(c)(a))), pl: {De.plain(a) == True{} : Bool}) ->
  Nows(~X, ~read, ~drive, ~restore, ~C, ~next, f, g, c, G, n, Lo.Did.say{t, a}, r):
  %Equal.sym(H.Pulse<Lo.Low<C>>, Lo.Low.heard(~C, t, a, u => b => Lo.Low.go(~C, ~next, n, u, next(c)(b))), Lo.Low.go(~C, ~next, n, t, next(c)(a)), heard.plain(~C, a, t, u => b => Lo.Low.go(~C, ~next, n, u, next(c)(b)), pl)) :
    Turns(~X, ~read, ~drive, ~restore, ~C, ~next, f, c, rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, _), r, {G == 0n : Nat}, G, n, g => k => ops => a => Empty)
  halt.turn(~X, ~read, ~drive, ~restore, ~C, ~next, f, g, c, G, n, Lo.Low.go(~C, ~next, n, t, next(c)(a)), r, wrong, h)

def say.wrong(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +c: C, +G: Nat, +n: Nat, +t: Lo.Tabs, +a: H.Answer, +r: H.Response<H.Host<Bi.E(~X), X>>, wrong: Co.Wrong(~X, r), e: {a == H.Answer.unsupported{} : H.Answer}) -> Nows(~X, ~read, ~drive, ~restore, ~C, ~next, f, g, c, G, n, Lo.Did.say{t, a}, r):
  %Equal.sym(H.Answer, a, H.Answer.unsupported{}, e) : Nows(~X, ~read, ~drive, ~restore, ~C, ~next, f, g, c, G, n, Lo.Did.say{t, _}, r)
  Turn.wrong{(bad.is(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g), wrong)}

def doom.now(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +c: C, +G: Nat, +n: Nat, +t: Lo.Tabs, +a: H.Answer, +r: H.Response<H.Host<Bi.E(~X), X>>, wrong: Co.Wrong(~X, r), nn: {Co.is_not_done(a) == False{} : Bool}, w: De.Lost(~X, ~read, ~drive, ~restore, f, g, t), v: Ways(a)) ->
  Nows(~X, ~read, ~drive, ~restore, ~C, ~next, f, g, c, G, n, Lo.Did.say{t, a}, r):
  match v:
    case Way.wrong{e}: say.wrong(~X, ~read, ~drive, ~restore, ~C, ~next, f, g, c, G, n, t, a, r, wrong, e)
    case Way.stop{e}: K.ft(Nows(~X, ~read, ~drive, ~restore, ~C, ~next, f, g, c, G, n, Lo.Did.say{t, a}, r), (%e : {Co.is_not_done(_) == False{} : Bool}; nn))
    case Way.plain{+pl}: dead.now(~X, ~read, ~drive, ~restore, ~C, ~next, f, g, c, G, n, t, a, r, wrong, go.dead(~X, ~read, ~drive, ~restore, ~C, ~next, n, next(c)(a), G, f, g, t, w), pl)

def say.now(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +c: C, +G: Nat, +n: Nat, +k: Co.Core<X>, +ops: List<&2, Nat>, +a: H.Answer, ok: Co.Ok(~X, f, k), w: Co.Waits(~X, ~read, ~drive, ~restore, f, g, ops, Some{Co.raw.of(X, k)}), v: Ways(a)) ->
  Nows(~X, ~read, ~drive, ~restore, ~C, ~next, f, g, c, G, n, Lo.Did.say{Co.tabs.of(~X, f, k, ops), a}, H.Response{Co.loop.of(~X, f, k), a}):
  match v:
    case Way.wrong{+e}: say.wrong(~X, ~read, ~drive, ~restore, ~C, ~next, f, g, c, G, n, Co.tabs.of(~X, f, k, ops), a, H.Response{Co.loop.of(~X, f, k), a}, e, e)
    case Way.stop{+e}:
      %Equal.sym(H.Answer, a, H.Answer.not_done{}, e) : Nows(~X, ~read, ~drive, ~restore, ~C, ~next, f, g, c, G, n, Lo.Did.say{Co.tabs.of(~X, f, k, ops), _}, H.Response{Co.loop.of(~X, f, k), _})
      Turn.stop{k, (ends.is(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, [7n]), {==})}
    case Way.plain{+pl}:
      +t = Co.tabs.of(~X, f, k, ops)
      Turn.now{g, k, ops, a, Co.Three{
        Equal.cong(H.Pulse<Lo.Low<C>>, Oc.Outcome, z => rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, z), Lo.Low.heard(~C, t, a, u => b => Lo.Low.go(~C, ~next, n, u, next(c)(b))), Lo.Low.go(~C, ~next, n, t, next(c)(a)), heard.plain(~C, a, t, u => b => Lo.Low.go(~C, ~next, n, u, next(c)(b)), pl)),
        Co.Three{{==}, pl, ok}, w}}

# LAW: what low hears or says at once
def same.turn(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +c: C, +G: Nat, +n: Nat, +d: Lo.Did, +r: H.Response<H.Host<Bi.E(~X), X>>, h: Co.Same(~X, ~read, ~drive, ~restore, f, g, d, r)) -> Nows(~X, ~read, ~drive, ~restore, ~C, ~next, f, g, c, G, n, d, r):
  match h:
    case Co.Case.bad{Tuple{e, wrong}}:
      %Equal.sym(Lo.Did, d, Lo.Did.bad{}, e) : Nows(~X, ~read, ~drive, ~restore, ~C, ~next, f, g, c, G, n, _, r)
      Turn.wrong{(bad.is(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g), wrong)}
    case Co.Case.say{Co.Said{+k, +ops, +a, Co.Four{ed, er, ok, w}}}:
      %Equal.sym(Lo.Did, d, Lo.Did.say{Co.tabs.of(~X, f, k, ops), a}, ed) : Nows(~X, ~read, ~drive, ~restore, ~C, ~next, f, g, c, G, n, _, r)
      %Equal.sym(H.Response<H.Host<Bi.E(~X), X>>, r, H.Response{Co.loop.of(~X, f, k), a}, er) : Nows(~X, ~read, ~drive, ~restore, ~C, ~next, f, g, c, G, n, Lo.Did.say{Co.tabs.of(~X, f, k, ops), a}, _)
      say.now(~X, ~read, ~drive, ~restore, ~C, ~next, f, g, c, G, n, k, ops, a, ok, w, way.is(a))
    case Co.Case.doom{Co.Doom{+t, +a, Co.Four{ed, wrong, nn, w}}}:
      %Equal.sym(Lo.Did, d, Lo.Did.say{t, a}, ed) : Nows(~X, ~read, ~drive, ~restore, ~C, ~next, f, g, c, G, n, _, r)
      doom.now(~X, ~read, ~drive, ~restore, ~C, ~next, f, g, c, G, n, t, a, r, wrong, nn, w, way.is(a))

# With a message
# --------------

# the turn of low with n more requests, and Low.most() after a message
def Alls(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +c: C, +G: Nat, +n: Nat, +d: Lo.Did, +r: H.Response<H.Host<Bi.E(~X), X>>, +o: Oc.Outcome) -> Data:
  Turns(~X, ~read, ~drive, ~restore, ~C, ~next, f, c, o, r, {Nat.is_le(G, 1n) == True{} : Bool}, G, n,
    g => k => ops => a => K.P2({Nat.is_lt(0n, G) == True{} : Bool}, Stay(~X, ~read, ~drive, ~restore, ~C, ~next, f, g, c, o, r, K.pred(G), Lo.Low.most(), k, ops, a)))

def late.one(G: Nat, e: {G == 0n : Nat}) -> {Nat.is_le(G, 1n) == True{} : Bool}:
  %Equal.sym(Nat, G, 0n, e) : {Nat.is_le(_, 1n) == True{} : Bool}
  {==}

def now.all(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +c: C, +G: Nat, +n: Nat, +d: Lo.Did, +r: H.Response<H.Host<Bi.E(~X), X>>, h: Nows(~X, ~read, ~drive, ~restore, ~C, ~next, f, g, c, G, n, d, r)) -> Alls(~X, ~read, ~drive, ~restore, ~C, ~next, f, g, c, G, n, d, r, rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, ran(~C, ~next, n, d, c))):
  match h:
    case Turn.wrong{e}: Turn.wrong{e}
    case Turn.stop{+k, e}: Turn.stop{k, e}
    case Turn.late{Tuple{e, eo}}: Turn.late{(late.one(G, e), eo)}
    case Turn.now{+g2, +k, +ops, +a, s}: Turn.now{g2, k, ops, a, s}
    case Turn.next{_, _, _, _, e}: Empty.absurd(Alls(~X, ~read, ~drive, ~restore, ~C, ~next, f, g, c, G, n, d, r, rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, ran(~C, ~next, n, d, c))), e)

# after the message, one unit of fuel is gone
def then.all(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +c: C, +G: Nat, +n: Nat, +d: Lo.Did, +d0: Lo.Did, +r: H.Response<H.Host<Bi.E(~X), X>>, h: Nows(~X, ~read, ~drive, ~restore, ~C, ~next, f, g, c, G, Lo.Low.most(), d, r)) -> Alls(~X, ~read, ~drive, ~restore, ~C, ~next, f, g, c, 1n+G, n, d0, r, rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, ran(~C, ~next, Lo.Low.most(), d, c))):
  match h:
    case Turn.wrong{e}: Turn.wrong{e}
    case Turn.stop{+k, e}: Turn.stop{k, e}
    case Turn.late{Tuple{e, eo}}: Turn.late{((%Equal.sym(Nat, G, 0n, e) : {Nat.is_le(1n+_, 1n) == True{} : Bool}; {==}), eo)}
    case Turn.now{+g2, +k, +ops, +a, s}: Turn.next{g2, k, ops, a, ({==}, s)}
    case Turn.next{_, _, _, _, e}: Empty.absurd(Alls(~X, ~read, ~drive, ~restore, ~C, ~next, f, g, c, 1n+G, n, d0, r, rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, ran(~C, ~next, Lo.Low.most(), d, c))), e)

# the answers of the raw host
def after(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +f: Co.Fix<X>, +G: Nat, +s: Lo.Low<C>, m: Maybe<&2, Raw.Raw.Host<X>>) -> Oc.Outcome:
  Raw.Raw.turn(~X, m, v => answers => rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, v, Lo.Low.step(~C, ~next, s, answers)))

def heard.turn(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +c: C, +G: Nat, +n: Nat, +d0: Lo.Did, +r: H.Response<H.Host<Bi.E(~X), X>>, +t: Lo.Tabs, +q: Lo.Wait, m: Maybe<&2, Raw.Raw.Host<X>>, h: Co.Heard(~X, ~read, ~drive, ~restore, f, m, q, t, r)) -> Alls(~X, ~read, ~drive, ~restore, ~C, ~next, f, g, c, 1n+G, n, d0, r, after(~X, ~read, ~drive, ~restore, ~C, ~next, f, G, Lo.Low.waits{t, q, c}, m)):
  match m:
    case None{}: Turn.wrong{({==}, h)}
    case Some{Raw.Raw.Host{+ss, +hs, +top, +i, +qs, +vs, +out}}:
      %Equal.sym(Maybe<&2, List<&2, Nat>>, Raw.Raw.read(Raw.Raw.write(out)), Some{out}, Op.numbers.read(out)) :
        Alls(~X, ~read, ~drive, ~restore, ~C, ~next, f, g, c, 1n+G, n, d0, r, rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, Raw.Raw.Host{ss, hs, top, i, qs, vs, Nil{}}, ran(~C, ~next, Lo.Low.most(), Lo.Low.hears(q, _, t), c)))
      then.all(~X, ~read, ~drive, ~restore, ~C, ~next, f, Raw.Raw.Host{ss, hs, top, i, qs, vs, Nil{}}, c, G, n, Lo.Low.hears(q, Some{out}, t), d0, r, same.turn(~X, ~read, ~drive, ~restore, ~C, ~next, f, Raw.Raw.Host{ss, hs, top, i, qs, vs, Nil{}}, c, G, Lo.Low.most(), Lo.Low.hears(q, Some{out}, t), r, h))

def send.turn(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, G: Nat, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +c: C, +n: Nat, +r: H.Response<H.Host<Bi.E(~X), X>>, t: Lo.Tabs, +ops: List<&2, Nat>, +q: Lo.Wait, +m: Maybe<&2, Raw.Raw.Host<X>>, w: Co.Waits(~X, ~read, ~drive, ~restore, f, g, ops, m), h: Co.Heard(~X, ~read, ~drive, ~restore, f, m, q, Co.with_ops(t, Nil{}), r)) ->
  Alls(~X, ~read, ~drive, ~restore, ~C, ~next, f, g, c, G, n, Lo.Did.send{Co.with_ops(t, ops), q}, r, rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, ran(~C, ~next, n, Lo.Did.send{Co.with_ops(t, ops), q}, c))):
  match G t:
    case 0n Lo.Tabs{+table, +held, +slots, +marks, +top, +size, +links, +rt, _}: Turn.late{({==}, {==})}
    case 1n+(+G) Lo.Tabs{+table, +held, +slots, +marks, +top, +size, +links, +rt, +ops0}:
      %Equal.sym(Oc.Outcome, rawly(~X, ~read, ~drive, ~restore, ~C, ~next, 1n+G, f, g, H.Pulse.reply{Lo.Low.waits{Lo.Tabs{table, held, slots, marks, top, size, links, rt, Nil{}}, q, c}, Lo.Numbers.write(ops, Nil{})}), after(~X, ~read, ~drive, ~restore, ~C, ~next, f, G, Lo.Low.waits{Lo.Tabs{table, held, slots, marks, top, size, links, rt, Nil{}}, q, c}, m), Wa.waits.round(~X, ~read, ~drive, ~restore, ~Lo.Low<C>, ~Lo.Low.step(~C, ~next), G, f, g, Lo.Low.waits{Lo.Tabs{table, held, slots, marks, top, size, links, rt, Nil{}}, q, c}, ops, m, w)) :
        Alls(~X, ~read, ~drive, ~restore, ~C, ~next, f, g, c, 1n+G, n, Lo.Did.send{Lo.Tabs{table, held, slots, marks, top, size, links, rt, ops}, q}, r, _)
      heard.turn(~X, ~read, ~drive, ~restore, ~C, ~next, f, g, c, G, n, Lo.Did.send{Lo.Tabs{table, held, slots, marks, top, size, links, rt, ops}, q}, r, Lo.Tabs{table, held, slots, marks, top, size, links, rt, Nil{}}, q, m, h)

# LAW: the turn of low
def does.turn(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +c: C, +G: Nat, +n: Nat, +d: Lo.Did, +r: H.Response<H.Host<Bi.E(~X), X>>, h: Co.Does(~X, ~read, ~drive, ~restore, f, g, d, r)) -> Alls(~X, ~read, ~drive, ~restore, ~C, ~next, f, g, c, G, n, d, r, rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, ran(~C, ~next, n, d, c))):
  match h:
    case Co.Case2.now{s}: now.all(~X, ~read, ~drive, ~restore, ~C, ~next, f, g, c, G, n, d, r, same.turn(~X, ~read, ~drive, ~restore, ~C, ~next, f, g, c, G, n, d, r, s))
    case Co.Case2.send{Co.Send{+t, +ops, +q, +m, Co.Three{e, w, hd}}}:
      %Equal.sym(Lo.Did, d, Lo.Did.send{Co.with_ops(t, ops), q}, e) : Alls(~X, ~read, ~drive, ~restore, ~C, ~next, f, g, c, G, n, _, r, rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, ran(~C, ~next, n, _, c)))
      send.turn(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, c, n, r, t, ops, q, m, w, hd)
