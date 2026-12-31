# Where low stops, the loop has sent the same
# ===========================================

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
import ../Model/raw_fall.bend as Rf
import ./low_waits.bend as Wa
import ./low_firm.bend as Fr
import ./low_ask.bend as As
import ./low_restore.bend as Re
import ./low_dead.bend as De
import ./low_quiet.bend as Qu
import ./low_calm.bend as Ca
import ./low_turn.bend as Tu
import ./low_does.bend as Do
import ./low_ends.bend as En
import ./low_stops.bend as Sp


# When low sends nothing more
# ---------------------------

def end.none(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, n: Nat, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +s: Lo.Low<C>, +o: Oc.Outcome) -> {Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, H.Pulse.end{s, o}) == None{} : Maybe<&2, Raw.Raw.Host<X>>}:
  match n:
    case 0n: {==}
    case 1n+_: {==}

# a message, with what it makes of the host
def reply.is(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +n: Nat, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +s: Lo.Low<C>, +ops: List<&2, Nat>, +m: Maybe<&2, Raw.Raw.Host<X>>, w: Co.Waits(~X, ~read, ~drive, ~restore, f, g, ops, m)) ->
  {Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, H.Pulse.reply{s, Lo.Numbers.write(ops, Nil{})}) == Sp.turned(X, m, v => answers => Sp.next.stop(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, v, s, answers)) : Maybe<&2, Raw.Raw.Host<X>>}:
  %Sp.reply.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, s, Lo.Numbers.write(ops, Nil{})) : {_ == Sp.turned(X, m, v => answers => Sp.next.stop(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, v, s, answers)) : Maybe<&2, Raw.Raw.Host<X>>}
  Equal.cong(Maybe<&2, Raw.Raw.Host<X>>, Maybe<&2, Raw.Raw.Host<X>>, z => Sp.turned(X, z, v => answers => Sp.next.stop(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, v, s, answers)), Sp.Msg(~X, ~read, ~drive, ~restore, f, g, Lo.Numbers.write(ops, Nil{})), m, Sp.msg.is(~X, ~read, ~drive, ~restore, f, g, ops, m, w))

def acts.none(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +n: Nat, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, t: Lo.Tabs, +act: H.Action<C>, w: De.Lost(~X, ~read, ~drive, ~restore, f, g, t)) -> {Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Lo.Low.sends(~C, t, u => Lo.Low.acts{u, act})) == None{} : Maybe<&2, Raw.Raw.Host<X>>}:
  match t:
    case Lo.Tabs{+table, +held, +slots, +marks, +top, +size, +links, +rt, +ops}: reply.is(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Lo.Low.acts{Lo.Tabs{table, held, slots, marks, top, size, links, rt, Nil{}}, act}, ops, None{}, w)

def waits.none(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +n: Nat, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, t: Lo.Tabs, +q: Lo.Wait, +c: C, w: De.Lost(~X, ~read, ~drive, ~restore, f, g, t)) -> {Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Lo.Low.sends(~C, t, u => Lo.Low.waits{u, q, c})) == None{} : Maybe<&2, Raw.Raw.Host<X>>}:
  match t:
    case Lo.Tabs{+table, +held, +slots, +marks, +top, +size, +links, +rt, +ops}: reply.is(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Lo.Low.waits{Lo.Tabs{table, held, slots, marks, top, size, links, rt, Nil{}}, q, c}, ops, None{}, w)

def done.none(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +n: Nat, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, t: Lo.Tabs, +a: H.Answer, w: De.Lost(~X, ~read, ~drive, ~restore, f, g, t)) -> {Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Lo.Low.done(~C, t, a)) == None{} : Maybe<&2, Raw.Raw.Host<X>>}:
  match t:
    case Lo.Tabs{+table, +held, +slots, +marks, +top, +size, +links, +rt, Nil{}}: end.none(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Lo.Low.over{}, Oc.Outcome.halt{Nil{}, Raw.Raw.write(Lo.Low.end(Lo.Tabs{table, held, slots, marks, top, size, links, rt, Nil{}}, a))})
    case Lo.Tabs{+table, +held, +slots, +marks, +top, +size, +links, +rt, Con{+o, +rest}}: reply.is(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Lo.Low.acts{Lo.Tabs{table, held, slots, marks, top, size, links, rt, Nil{}}, H.Action.done{a}}, Con{o, rest}, None{}, w)

def did.none(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +n: Nat, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +left: Nat, +c: C, +d: Lo.Did, h: De.Dies(~X, ~read, ~drive, ~restore, f, g, d),
  ih: @+t: Lo.Tabs -> @+act: H.Action<C> -> De.Lost(~X, ~read, ~drive, ~restore, f, g, t) -> {Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Lo.Low.go(~C, ~next, left, t, act)) == None{} : Maybe<&2, Raw.Raw.Host<X>>}) -> {Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Tu.ran(~C, ~next, left, d, c)) == None{} : Maybe<&2, Raw.Raw.Host<X>>}:
  match h:
    case De.Dead.bad{e}:
      %Equal.sym(Lo.Did, d, Lo.Did.bad{}, e) : {Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Tu.ran(~C, ~next, left, _, c)) == None{} : Maybe<&2, Raw.Raw.Host<X>>}
      end.none(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Lo.Low.over{}, Oc.Outcome.halt{Nil{}, Nil{}})
    case De.Dead.say{+t, +a, Co.Three{e, pl, w}}:
      %Equal.sym(Lo.Did, d, Lo.Did.say{t, a}, e) : {Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Tu.ran(~C, ~next, left, _, c)) == None{} : Maybe<&2, Raw.Raw.Host<X>>}
      %Equal.sym(H.Pulse<Lo.Low<C>>, Lo.Low.heard(~C, t, a, u => b => Lo.Low.go(~C, ~next, left, u, next(c)(b))), Lo.Low.go(~C, ~next, left, t, next(c)(a)), Tu.heard.plain(~C, a, t, u => b => Lo.Low.go(~C, ~next, left, u, next(c)(b)), pl)) : {Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, _) == None{} : Maybe<&2, Raw.Raw.Host<X>>}
      ih(t)(next(c)(a))(w)
    case De.Dead.send{+t, +q, Tuple{e, w}}:
      %Equal.sym(Lo.Did, d, Lo.Did.send{t, q}, e) : {Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Tu.ran(~C, ~next, left, _, c)) == None{} : Maybe<&2, Raw.Raw.Host<X>>}
      waits.none(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, t, q, c, w)

# LAW: after an operation without a meaning, the raw host does not come to another input of low
def go.none(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, left: Nat, act: H.Action<C>, +n: Nat, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +t: Lo.Tabs, w: De.Lost(~X, ~read, ~drive, ~restore, f, g, t)) -> {Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Lo.Low.go(~C, ~next, left, t, act)) == None{} : Maybe<&2, Raw.Raw.Host<X>>}:
  match left act:
    case 0n H.Action.done{+a}: done.none(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, t, a, w)
    case 1n+_ H.Action.done{+a}: done.none(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, t, a, w)
    case 0n H.Action.send{+c, +q}: acts.none(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, t, H.Action.send{c, q}, w)
    case 1n+(+m) H.Action.send{+c, +q}: did.none(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, m, c, Lo.Low.does(t, q), De.does.dead(~X, ~read, ~drive, ~restore, f, g, t, q, w), +t => +act => w => go.none(~X, ~read, ~drive, ~restore, ~C, ~next, m, act, n, f, g, t, w))

# What was sent
# -------------

def sent.by(~X: Data, r: H.Response<H.Host<Bi.E(~X), X>>) -> List<&2, T.Bytes()>:
  Rf.sent(~X, Rf.state(~X, r))

def Kept(~X: Data, m: Maybe<&2, Raw.Raw.Host<X>>, +qs: List<&2, T.Bytes()>) -> Data:
  match m:
    case None{}: Unit
    case Some{v}: {Raw.Raw.sent(~X, v) == qs : List<&2, T.Bytes()>}

# the loop after F requests has sent the same as the host m
def Fell(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +h: H.Host<Bi.E(~X), X>, +act: H.Action<C>, +m: Maybe<&2, Raw.Raw.Host<X>>) -> Data:
  Co.Ex(Nat, F => Kept(~X, m, sent.by(~X, En.loops(~X, ~read, ~drive, ~restore, ~C, ~next, F, h, act))))

# after the answer r
def later(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, F: Nat, +c: C, r: H.Response<H.Host<Bi.E(~X), X>>) -> H.Response<H.Host<Bi.E(~X), X>>:
  H.Response.next(~H.Host<Bi.E(~X), X>, r, host => reply => En.loops(~X, ~read, ~drive, ~restore, ~C, ~next, F, host, next(c)(reply)))

def Later(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +c: C, +r: H.Response<H.Host<Bi.E(~X), X>>, +m: Maybe<&2, Raw.Raw.Host<X>>) -> Data:
  Co.Ex(Nat, F => Kept(~X, m, sent.by(~X, later(~X, ~read, ~drive, ~restore, ~C, ~next, F, c, r))))

def later.none(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +c: C, +r: H.Response<H.Host<Bi.E(~X), X>>, +m: Maybe<&2, Raw.Raw.Host<X>>, e: {m == None{} : Maybe<&2, Raw.Raw.Host<X>>}) -> Later(~X, ~read, ~drive, ~restore, ~C, ~next, c, r, m):
  %Equal.sym(Maybe<&2, Raw.Raw.Host<X>>, m, None{}, e) : Later(~X, ~read, ~drive, ~restore, ~C, ~next, c, r, _)
  (0n, Unit{})

def fell.none(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +h: H.Host<Bi.E(~X), X>, +act: H.Action<C>, +m: Maybe<&2, Raw.Raw.Host<X>>, e: {m == None{} : Maybe<&2, Raw.Raw.Host<X>>}) -> Fell(~X, ~read, ~drive, ~restore, ~C, ~next, h, act, m):
  %Equal.sym(Maybe<&2, Raw.Raw.Host<X>>, m, None{}, e) : Fell(~X, ~read, ~drive, ~restore, ~C, ~next, h, act, _)
  (0n, Unit{})

def fell.send(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +h: H.Host<Bi.E(~X), X>, +c: C, +q: H.Request, +m: Maybe<&2, Raw.Raw.Host<X>>, e: Later(~X, ~read, ~drive, ~restore, ~C, ~next, c, Co.Perform(~X, ~read, ~drive, ~restore, h, q), m)) -> Fell(~X, ~read, ~drive, ~restore, ~C, ~next, h, H.Action.send{c, q}, m):
  match e:
    case Tuple{+F, x}: (1n+F, x)

def host.sent(~X: Data, f: Co.Fix<X>, k: Co.Core<X>, -a: H.Answer) -> {Raw.Raw.sent(~X, Co.raw.of(X, k)) == sent.by(~X, H.Response{Co.loop.of(~X, f, k), a}) : List<&2, T.Bytes()>}:
  match f k:
    case Co.Fix{+roles, +x, +i, +rs, +ls} Co.Core{+table, +ps, +hs, +cs, +as, +ss, +marks, +top, +asked, +row}: {==}

def zero.sent(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, h: H.Host<Bi.E(~X), X>, act: H.Action<C>, -a: H.Answer) -> {sent.by(~X, H.Response{h, a}) == sent.by(~X, En.loops(~X, ~read, ~drive, ~restore, ~C, ~next, 0n, h, act)) : List<&2, T.Bytes()>}:
  match h act:
    case H.Host{_, _, _} H.Action.done{_}: {==}
    case H.Host{_, _, _} H.Action.send{_, _}: {==}

def next.zero(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +c: C, +h: H.Host<Bi.E(~X), X>, +a: H.Answer, v: Tu.Ways(a)) -> {sent.by(~X, H.Response{h, a}) == sent.by(~X, later(~X, ~read, ~drive, ~restore, ~C, ~next, 0n, c, H.Response{h, a})) : List<&2, T.Bytes()>}:
  match v:
    case Tu.Way.wrong{e}:
      %Equal.sym(H.Answer, a, H.Answer.unsupported{}, e) : {sent.by(~X, H.Response{h, _}) == sent.by(~X, later(~X, ~read, ~drive, ~restore, ~C, ~next, 0n, c, H.Response{h, _})) : List<&2, T.Bytes()>}
      {==}
    case Tu.Way.stop{e}:
      %Equal.sym(H.Answer, a, H.Answer.not_done{}, e) : {sent.by(~X, H.Response{h, _}) == sent.by(~X, later(~X, ~read, ~drive, ~restore, ~C, ~next, 0n, c, H.Response{h, _})) : List<&2, T.Bytes()>}
      {==}
    case Tu.Way.plain{pl}:
      %Equal.sym(H.Response<H.Host<Bi.E(~X), X>>, H.Answer.next(~H.Host<Bi.E(~X), X>, h, a, host => reply => En.loops(~X, ~read, ~drive, ~restore, ~C, ~next, 0n, host, next(c)(reply))), En.loops(~X, ~read, ~drive, ~restore, ~C, ~next, 0n, h, next(c)(a)), Tu.next.plain(~H.Host<Bi.E(~X), X>, a, h, host => reply => En.loops(~X, ~read, ~drive, ~restore, ~C, ~next, 0n, host, next(c)(reply)), pl)) :
        {sent.by(~X, H.Response{h, a}) == sent.by(~X, _) : List<&2, T.Bytes()>}
      zero.sent(~X, ~read, ~drive, ~restore, ~C, ~next, h, next(c)(a), a)

def sent.asked(~X: Data, v: Raw.Raw.Host<X>) -> {Raw.Raw.sent(~X, v) == List.reverse(&2, T.Bytes(), Qu.asked.of(X, v)) : List<&2, T.Bytes()>}:
  match v:
    case Raw.Raw.Host{_, _, _, _, _, _, _}: {==}

def sent.same(~X: Data, +v: Raw.Raw.Host<X>, +u: Raw.Raw.Host<X>, e: {Qu.asked.of(X, v) == Qu.asked.of(X, u) : List<&2, T.Bytes()>}) -> {Raw.Raw.sent(~X, v) == Raw.Raw.sent(~X, u) : List<&2, T.Bytes()>}:
  Equal.trans(List<&2, T.Bytes()>, Raw.Raw.sent(~X, v), List.reverse(&2, T.Bytes(), Qu.asked.of(X, v)), Raw.Raw.sent(~X, u), sent.asked(~X, v),
    Equal.trans(List<&2, T.Bytes()>, List.reverse(&2, T.Bytes(), Qu.asked.of(X, v)), List.reverse(&2, T.Bytes(), Qu.asked.of(X, u)), Raw.Raw.sent(~X, u), Equal.cong(List<&2, T.Bytes()>, List<&2, T.Bytes()>, z => List.reverse(&2, T.Bytes(), z), Qu.asked.of(X, v), Qu.asked.of(X, u), e),
      Equal.sym(List<&2, T.Bytes()>, Raw.Raw.sent(~X, u), List.reverse(&2, T.Bytes(), Qu.asked.of(X, u)), sent.asked(~X, u))))

# before a request, the loop has sent what the host v has sent
def fell.zero(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +f: Co.Fix<X>, +k: Co.Core<X>, +act: H.Action<C>, +v: Raw.Raw.Host<X>, e: {Qu.asked.of(X, v) == Qu.asked.of(X, Co.raw.of(X, k)) : List<&2, T.Bytes()>}) -> Fell(~X, ~read, ~drive, ~restore, ~C, ~next, Co.loop.of(~X, f, k), act, Some{v}):
  (0n, Equal.trans(List<&2, T.Bytes()>, Raw.Raw.sent(~X, v), Raw.Raw.sent(~X, Co.raw.of(X, k)), sent.by(~X, En.loops(~X, ~read, ~drive, ~restore, ~C, ~next, 0n, Co.loop.of(~X, f, k), act)), sent.same(~X, v, Co.raw.of(X, k), e),
    Equal.trans(List<&2, T.Bytes()>, Raw.Raw.sent(~X, Co.raw.of(X, k)), sent.by(~X, H.Response{Co.loop.of(~X, f, k), H.Answer.ok{}}), sent.by(~X, En.loops(~X, ~read, ~drive, ~restore, ~C, ~next, 0n, Co.loop.of(~X, f, k), act)), host.sent(~X, f, k, H.Answer.ok{}), zero.sent(~X, ~read, ~drive, ~restore, ~C, ~next, Co.loop.of(~X, f, k), act, H.Answer.ok{}))))

# The turn of low
# ---------------

def tabs.calm(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, f: Co.Fix<X>, k: Co.Core<X>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, h: Qu.Calm(~X, ~read, ~drive, ~restore, f, g, ops)) -> Ca.Lost(~X, ~read, ~drive, ~restore, f, g, Co.tabs.of(~X, f, k, ops)):
  match f k:
    case Co.Fix{+roles, +x, +i, +rs, +ls} Co.Core{+table, +ps, +hs, +cs, +as, +ss, +marks, +top, +asked, +row}: h

def calm.tabs(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, f: Co.Fix<X>, k: Co.Core<X>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, h: Ca.Lost(~X, ~read, ~drive, ~restore, f, g, Co.tabs.of(~X, f, k, ops))) -> Qu.Calm(~X, ~read, ~drive, ~restore, f, g, ops):
  match f k:
    case Co.Fix{+roles, +x, +i, +rs, +ls} Co.Core{+table, +ps, +hs, +cs, +as, +ss, +marks, +top, +asked, +row}: h

def Fells(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, -f: Co.Fix<X>, -n: Nat, -left: Nat) -> Type:
  @+act: H.Action<C> -> @+k: Co.Core<X> -> @+g: Raw.Raw.Host<X> -> @+ops: List<&2, Nat> -> Co.Ok(~X, f, k) -> Co.Waits(~X, ~read, ~drive, ~restore, f, g, ops, Some{Co.raw.of(X, k)}) -> Qu.Calm(~X, ~read, ~drive, ~restore, f, g, ops) ->
    Fell(~X, ~read, ~drive, ~restore, ~C, ~next, Co.loop.of(~X, f, k), act, Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Lo.Low.go(~C, ~next, left, Co.tabs.of(~X, f, k, ops), act)))

def plain.fell(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +c: C, +h: H.Host<Bi.E(~X), X>, +a: H.Answer, +m: Maybe<&2, Raw.Raw.Host<X>>, +pl: {De.plain(a) == True{} : Bool}, e: Fell(~X, ~read, ~drive, ~restore, ~C, ~next, h, next(c)(a), m)) -> Later(~X, ~read, ~drive, ~restore, ~C, ~next, c, H.Response{h, a}, m):
  match e:
    case Tuple{+F, x}:
      (F, (%Equal.sym(H.Response<H.Host<Bi.E(~X), X>>, H.Answer.next(~H.Host<Bi.E(~X), X>, h, a, host => reply => En.loops(~X, ~read, ~drive, ~restore, ~C, ~next, F, host, next(c)(reply))), En.loops(~X, ~read, ~drive, ~restore, ~C, ~next, F, h, next(c)(a)), Tu.next.plain(~H.Host<Bi.E(~X), X>, a, h, host => reply => En.loops(~X, ~read, ~drive, ~restore, ~C, ~next, F, host, next(c)(reply)), pl)) :
        Kept(~X, m, sent.by(~X, _)); x))

def wrong.fell(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +n: Nat, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +left: Nat, +c: C, +t: Lo.Tabs, +a: H.Answer, +r: H.Response<H.Host<Bi.E(~X), X>>, e: {a == H.Answer.unsupported{} : H.Answer}) -> Later(~X, ~read, ~drive, ~restore, ~C, ~next, c, r, Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Tu.ran(~C, ~next, left, Lo.Did.say{t, a}, c))):
  %Equal.sym(H.Answer, a, H.Answer.unsupported{}, e) : Later(~X, ~read, ~drive, ~restore, ~C, ~next, c, r, Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Tu.ran(~C, ~next, left, Lo.Did.say{t, _}, c)))
  later.none(~X, ~read, ~drive, ~restore, ~C, ~next, c, r, Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Lo.Low.wrong(~C)), end.none(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Lo.Low.over{}, Oc.Outcome.halt{Nil{}, Nil{}}))

def say.fell(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +n: Nat, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +left: Nat, +c: C, +k: Co.Core<X>, +ops: List<&2, Nat>, +a: H.Answer, ok: Co.Ok(~X, f, k), w: Co.Waits(~X, ~read, ~drive, ~restore, f, g, ops, Some{Co.raw.of(X, k)}), c0: Qu.Calm(~X, ~read, ~drive, ~restore, f, g, ops), v: Tu.Ways(a), ih: Fells(~X, ~read, ~drive, ~restore, ~C, ~next, f, n, left)) ->
  Later(~X, ~read, ~drive, ~restore, ~C, ~next, c, H.Response{Co.loop.of(~X, f, k), a}, Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Tu.ran(~C, ~next, left, Lo.Did.say{Co.tabs.of(~X, f, k, ops), a}, c))):
  match v:
    case Tu.Way.wrong{e}: wrong.fell(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, left, c, Co.tabs.of(~X, f, k, ops), a, H.Response{Co.loop.of(~X, f, k), a}, e)
    case Tu.Way.stop{e}:
      %Equal.sym(H.Answer, a, H.Answer.not_done{}, e) : Later(~X, ~read, ~drive, ~restore, ~C, ~next, c, H.Response{Co.loop.of(~X, f, k), _}, Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Tu.ran(~C, ~next, left, Lo.Did.say{Co.tabs.of(~X, f, k, ops), _}, c)))
      later.none(~X, ~read, ~drive, ~restore, ~C, ~next, c, H.Response{Co.loop.of(~X, f, k), H.Answer.not_done{}}, Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Lo.Low.ends(~C, [7n])), end.none(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Lo.Low.over{}, Oc.Outcome.halt{Nil{}, Raw.Raw.write([7n])}))
    case Tu.Way.plain{+pl}:
      %Equal.sym(H.Pulse<Lo.Low<C>>, Lo.Low.heard(~C, Co.tabs.of(~X, f, k, ops), a, u => b => Lo.Low.go(~C, ~next, left, u, next(c)(b))), Lo.Low.go(~C, ~next, left, Co.tabs.of(~X, f, k, ops), next(c)(a)), Tu.heard.plain(~C, a, Co.tabs.of(~X, f, k, ops), u => b => Lo.Low.go(~C, ~next, left, u, next(c)(b)), pl)) :
        Later(~X, ~read, ~drive, ~restore, ~C, ~next, c, H.Response{Co.loop.of(~X, f, k), a}, Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, _))
      plain.fell(~X, ~read, ~drive, ~restore, ~C, ~next, c, Co.loop.of(~X, f, k), a, Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Lo.Low.go(~C, ~next, left, Co.tabs.of(~X, f, k, ops), next(c)(a))), pl, ih(next(c)(a))(k)(g)(ops)(ok)(w)(c0))

def doom.fell(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +n: Nat, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +left: Nat, +c: C, +t: Lo.Tabs, +a: H.Answer, +r: H.Response<H.Host<Bi.E(~X), X>>, nn: {Co.is_not_done(a) == False{} : Bool}, w: De.Lost(~X, ~read, ~drive, ~restore, f, g, t), v: Tu.Ways(a)) ->
  Later(~X, ~read, ~drive, ~restore, ~C, ~next, c, r, Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Tu.ran(~C, ~next, left, Lo.Did.say{t, a}, c))):
  match v:
    case Tu.Way.wrong{e}: wrong.fell(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, left, c, t, a, r, e)
    case Tu.Way.stop{e}: K.ft(Later(~X, ~read, ~drive, ~restore, ~C, ~next, c, r, Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Tu.ran(~C, ~next, left, Lo.Did.say{t, a}, c))), (%e : {Co.is_not_done(_) == False{} : Bool}; nn))
    case Tu.Way.plain{+pl}:
      %Equal.sym(H.Pulse<Lo.Low<C>>, Lo.Low.heard(~C, t, a, u => b => Lo.Low.go(~C, ~next, left, u, next(c)(b))), Lo.Low.go(~C, ~next, left, t, next(c)(a)), Tu.heard.plain(~C, a, t, u => b => Lo.Low.go(~C, ~next, left, u, next(c)(b)), pl)) :
        Later(~X, ~read, ~drive, ~restore, ~C, ~next, c, r, Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, _))
      later.none(~X, ~read, ~drive, ~restore, ~C, ~next, c, r, Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Lo.Low.go(~C, ~next, left, t, next(c)(a))), go.none(~X, ~read, ~drive, ~restore, ~C, ~next, left, next(c)(a), n, f, g, t, w))

def same.fell(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +n: Nat, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +left: Nat, +c: C, +d: Lo.Did, +r: H.Response<H.Host<Bi.E(~X), X>>, h: Co.Same(~X, ~read, ~drive, ~restore, f, g, d, r), cd: Ca.CalmD(~X, ~read, ~drive, ~restore, f, g, d), ih: Fells(~X, ~read, ~drive, ~restore, ~C, ~next, f, n, left)) -> Later(~X, ~read, ~drive, ~restore, ~C, ~next, c, r, Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Tu.ran(~C, ~next, left, d, c))):
  match h:
    case Co.Case.bad{Tuple{e, _}}:
      %Equal.sym(Lo.Did, d, Lo.Did.bad{}, e) : Later(~X, ~read, ~drive, ~restore, ~C, ~next, c, r, Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Tu.ran(~C, ~next, left, _, c)))
      later.none(~X, ~read, ~drive, ~restore, ~C, ~next, c, r, Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Lo.Low.wrong(~C)), end.none(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Lo.Low.over{}, Oc.Outcome.halt{Nil{}, Nil{}}))
    case Co.Case.say{Co.Said{+k, +ops, +a, Co.Four{+ed, er, ok, w}}}:
      %Equal.sym(H.Response<H.Host<Bi.E(~X), X>>, r, H.Response{Co.loop.of(~X, f, k), a}, er) : Later(~X, ~read, ~drive, ~restore, ~C, ~next, c, _, Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Tu.ran(~C, ~next, left, d, c)))
      %Equal.sym(Lo.Did, d, Lo.Did.say{Co.tabs.of(~X, f, k, ops), a}, ed) : Later(~X, ~read, ~drive, ~restore, ~C, ~next, c, H.Response{Co.loop.of(~X, f, k), a}, Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Tu.ran(~C, ~next, left, _, c)))
      say.fell(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, left, c, k, ops, a, ok, w, calm.tabs(~X, ~read, ~drive, ~restore, f, k, g, ops, (%ed : Ca.CalmD(~X, ~read, ~drive, ~restore, f, g, _); cd)), Tu.way.is(a), ih)
    case Co.Case.doom{Co.Doom{+t, +a, Co.Four{ed, _, nn, w}}}:
      %Equal.sym(Lo.Did, d, Lo.Did.say{t, a}, ed) : Later(~X, ~read, ~drive, ~restore, ~C, ~next, c, r, Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Tu.ran(~C, ~next, left, _, c)))
      doom.fell(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, left, c, t, a, r, nn, w, Tu.way.is(a))

# A message
# ---------


# low has the answers of the host
def heard.fell(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +n: Nat, +f: Co.Fix<X>, +c: C, +r: H.Response<H.Host<Bi.E(~X), X>>, +t: Lo.Tabs, et: {Co.Tabs.ops(t) == Nil{} : List<&2, Nat>}, +q: Lo.Wait, +v: Raw.Raw.Host<X>, +out: List<&2, Nat>, h: Co.Same(~X, ~read, ~drive, ~restore, f, v, Lo.Low.hears(q, Some{out}, t), r), ih: Fells(~X, ~read, ~drive, ~restore, ~C, ~next, f, n, Lo.Low.most())) ->
  Later(~X, ~read, ~drive, ~restore, ~C, ~next, c, r, Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, v, Lo.Low.step(~C, ~next, Lo.Low.waits{t, q, c}, Raw.Raw.write(out)))):
  %Equal.sym(Maybe<&2, List<&2, Nat>>, Raw.Raw.read(Raw.Raw.write(out)), Some{out}, Op.numbers.read(out)) : Later(~X, ~read, ~drive, ~restore, ~C, ~next, c, r, Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, v, Tu.ran(~C, ~next, Lo.Low.most(), Lo.Low.hears(q, _, t), c)))
  same.fell(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, v, Lo.Low.most(), c, Lo.Low.hears(q, Some{out}, t), r, h, Ca.hears.calm(~X, ~read, ~drive, ~restore, f, v, q, Some{out}, t, (%Equal.sym(List<&2, Nat>, Co.Tabs.ops(t), Nil{}, et) : Qu.Calm(~X, ~read, ~drive, ~restore, f, v, _); Qu.calm.none(~X, ~read, ~drive, ~restore, f, v))), ih)

def quiet.turn(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, n: Nat, +f: Co.Fix<X>, +k: Co.Core<X>, +c: C, +q: H.Request, m: Maybe<&2, Raw.Raw.Host<X>>, +wt: Lo.Wait, +t: Lo.Tabs, et: {Co.Tabs.ops(t) == Nil{} : List<&2, Nat>}, +keeps: Qu.Keeps(X, m, Qu.asked.of(X, Co.raw.of(X, k))),
  h: Co.Heard(~X, ~read, ~drive, ~restore, f, m, wt, t, Co.Perform(~X, ~read, ~drive, ~restore, Co.loop.of(~X, f, k), q)), ih: @+p: Nat -> {n == 1n+p : Nat} -> Fells(~X, ~read, ~drive, ~restore, ~C, ~next, f, p, Lo.Low.most())) ->
  Fell(~X, ~read, ~drive, ~restore, ~C, ~next, Co.loop.of(~X, f, k), H.Action.send{c, q}, Sp.turned(X, m, v => answers => Sp.next.stop(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, v, Lo.Low.waits{t, wt, c}, answers))):
  match n m:
    case 0n None{}: (0n, Unit{})
    case 1n+_ None{}: (0n, Unit{})
    case 0n Some{Raw.Raw.Host{+ss, +hs, +top, +i, +qs, +vs, +out}}: fell.zero(~X, ~read, ~drive, ~restore, ~C, ~next, f, k, H.Action.send{c, q}, Raw.Raw.Host{ss, hs, top, i, qs, vs, Nil{}}, keeps)
    case 1n+(+p) Some{Raw.Raw.Host{+ss, +hs, +top, +i, +qs, +vs, +out}}:
      fell.send(~X, ~read, ~drive, ~restore, ~C, ~next, Co.loop.of(~X, f, k), c, q, Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, p, f, Raw.Raw.Host{ss, hs, top, i, qs, vs, Nil{}}, Lo.Low.step(~C, ~next, Lo.Low.waits{t, wt, c}, Raw.Raw.write(out))),
        heard.fell(~X, ~read, ~drive, ~restore, ~C, ~next, p, f, c, Co.Perform(~X, ~read, ~drive, ~restore, Co.loop.of(~X, f, k), q), t, et, wt, Raw.Raw.Host{ss, hs, top, i, qs, vs, Nil{}}, out, h, ih(p)({==})))

def firm.zero(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +f: Co.Fix<X>, +c: C, +v: Raw.Raw.Host<X>, +d: Lo.Did, +r: H.Response<H.Host<Bi.E(~X), X>>, h: Fr.Firm.say(~X, ~read, ~drive, ~restore, f, v, d, r)) -> Later(~X, ~read, ~drive, ~restore, ~C, ~next, c, r, Some{v}):
  match h:
    case Co.Doom{+k, +a, Co.Four{_, er, _, ev}}:
      %Equal.sym(H.Response<H.Host<Bi.E(~X), X>>, r, H.Response{Co.loop.of(~X, f, k), a}, er) : Later(~X, ~read, ~drive, ~restore, ~C, ~next, c, _, Some{v})
      %Equal.sym(Raw.Raw.Host<X>, v, Co.raw.of(X, k), ev) : Later(~X, ~read, ~drive, ~restore, ~C, ~next, c, H.Response{Co.loop.of(~X, f, k), a}, Some{_})
      (0n, Equal.trans(List<&2, T.Bytes()>, Raw.Raw.sent(~X, Co.raw.of(X, k)), sent.by(~X, H.Response{Co.loop.of(~X, f, k), a}), sent.by(~X, later(~X, ~read, ~drive, ~restore, ~C, ~next, 0n, c, H.Response{Co.loop.of(~X, f, k), a})), host.sent(~X, f, k, a), next.zero(~X, ~read, ~drive, ~restore, ~C, ~next, c, Co.loop.of(~X, f, k), a, Tu.way.is(a))))

def loud.turn(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, n: Nat, +f: Co.Fix<X>, +c: C, +r: H.Response<H.Host<Bi.E(~X), X>>, m: Maybe<&2, Raw.Raw.Host<X>>, +wt: Lo.Wait, +t: Lo.Tabs, et: {Co.Tabs.ops(t) == Nil{} : List<&2, Nat>},
  h: Fr.Firm(~X, ~read, ~drive, ~restore, f, m, wt, t, r), ih: @+p: Nat -> {n == 1n+p : Nat} -> Fells(~X, ~read, ~drive, ~restore, ~C, ~next, f, p, Lo.Low.most())) ->
  Later(~X, ~read, ~drive, ~restore, ~C, ~next, c, r, Sp.turned(X, m, v => answers => Sp.next.stop(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, v, Lo.Low.waits{t, wt, c}, answers))):
  match n m:
    case 0n None{}: (0n, Unit{})
    case 1n+_ None{}: (0n, Unit{})
    case 0n Some{Raw.Raw.Host{+ss, +hs, +top, +i, +qs, +vs, +out}}: firm.zero(~X, ~read, ~drive, ~restore, ~C, ~next, f, c, Raw.Raw.Host{ss, hs, top, i, qs, vs, Nil{}}, Lo.Low.hears(wt, Some{out}, t), r, h)
    case 1n+(+p) Some{Raw.Raw.Host{+ss, +hs, +top, +i, +qs, +vs, +out}}:
      heard.fell(~X, ~read, ~drive, ~restore, ~C, ~next, p, f, c, r, t, et, wt, Raw.Raw.Host{ss, hs, top, i, qs, vs, Nil{}}, out, Fr.firm.same(~X, ~read, ~drive, ~restore, f, Raw.Raw.Host{ss, hs, top, i, qs, vs, Nil{}}, Lo.Low.hears(wt, Some{out}, t), r, h), ih(p)({==}))


def quiet.send(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +n: Nat, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +left: Nat, +k: Co.Core<X>, +ops: List<&2, Nat>, +c: C, +q: H.Request, w: Co.Waits(~X, ~read, ~drive, ~restore, f, g, ops, Some{Co.raw.of(X, k)}), c0: Qu.Calm(~X, ~read, ~drive, ~restore, f, g, ops), t: Lo.Tabs, +o2: List<&2, Nat>, +wt: Lo.Wait, +m: Maybe<&2, Raw.Raw.Host<X>>,
  +w2: Co.Waits(~X, ~read, ~drive, ~restore, f, g, o2, m), h: Co.Heard(~X, ~read, ~drive, ~restore, f, m, wt, Co.with_ops(t, Nil{}), Co.Perform(~X, ~read, ~drive, ~restore, Co.loop.of(~X, f, k), q)), c2: Ca.CalmD(~X, ~read, ~drive, ~restore, f, g, Lo.Did.send{Co.with_ops(t, o2), wt}), ih: @+p: Nat -> {n == 1n+p : Nat} -> Fells(~X, ~read, ~drive, ~restore, ~C, ~next, f, p, Lo.Low.most())) ->
  Fell(~X, ~read, ~drive, ~restore, ~C, ~next, Co.loop.of(~X, f, k), H.Action.send{c, q}, Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Tu.ran(~C, ~next, left, Lo.Did.send{Co.with_ops(t, o2), wt}, c))):
  match t:
    case Lo.Tabs{+table, +held, +slots, +marks, +top, +size, +links, +rt, _}:
      %Equal.sym(Maybe<&2, Raw.Raw.Host<X>>, Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, H.Pulse.reply{Lo.Low.waits{Lo.Tabs{table, held, slots, marks, top, size, links, rt, Nil{}}, wt, c}, Lo.Numbers.write(o2, Nil{})}), Sp.turned(X, m, v => answers => Sp.next.stop(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, v, Lo.Low.waits{Lo.Tabs{table, held, slots, marks, top, size, links, rt, Nil{}}, wt, c}, answers)), reply.is(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Lo.Low.waits{Lo.Tabs{table, held, slots, marks, top, size, links, rt, Nil{}}, wt, c}, o2, m, w2)) :
        Fell(~X, ~read, ~drive, ~restore, ~C, ~next, Co.loop.of(~X, f, k), H.Action.send{c, q}, _)
      quiet.turn(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, k, c, q, m, wt, Lo.Tabs{table, held, slots, marks, top, size, links, rt, Nil{}}, {==},
        (%Equal.sym(List<&2, T.Bytes()>, Qu.asked.of(X, Co.raw.of(X, k)), Qu.asked.of(X, g), Qu.calm.keeps(~X, ~read, ~drive, ~restore, f, g, ops, Some{Co.raw.of(X, k)}, c0, w)) : Qu.Keeps(X, m, _); Qu.calm.keeps(~X, ~read, ~drive, ~restore, f, g, o2, m, c2, w2)), h, ih)

def loud.send(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +n: Nat, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +left: Nat, +c: C, +r: H.Response<H.Host<Bi.E(~X), X>>, t: Lo.Tabs, +o2: List<&2, Nat>, +wt: Lo.Wait, +m: Maybe<&2, Raw.Raw.Host<X>>,
  w2: Co.Waits(~X, ~read, ~drive, ~restore, f, g, o2, m), h: Fr.Firm(~X, ~read, ~drive, ~restore, f, m, wt, Co.with_ops(t, Nil{}), r), ih: @+p: Nat -> {n == 1n+p : Nat} -> Fells(~X, ~read, ~drive, ~restore, ~C, ~next, f, p, Lo.Low.most())) ->
  Later(~X, ~read, ~drive, ~restore, ~C, ~next, c, r, Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Tu.ran(~C, ~next, left, Lo.Did.send{Co.with_ops(t, o2), wt}, c))):
  match t:
    case Lo.Tabs{+table, +held, +slots, +marks, +top, +size, +links, +rt, _}:
      %Equal.sym(Maybe<&2, Raw.Raw.Host<X>>, Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, H.Pulse.reply{Lo.Low.waits{Lo.Tabs{table, held, slots, marks, top, size, links, rt, Nil{}}, wt, c}, Lo.Numbers.write(o2, Nil{})}), Sp.turned(X, m, v => answers => Sp.next.stop(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, v, Lo.Low.waits{Lo.Tabs{table, held, slots, marks, top, size, links, rt, Nil{}}, wt, c}, answers)), reply.is(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Lo.Low.waits{Lo.Tabs{table, held, slots, marks, top, size, links, rt, Nil{}}, wt, c}, o2, m, w2)) :
        Later(~X, ~read, ~drive, ~restore, ~C, ~next, c, r, _)
      loud.turn(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, c, r, m, wt, Lo.Tabs{table, held, slots, marks, top, size, links, rt, Nil{}}, {==}, h, ih)

# A request
# ---------

def quiet.fell(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +n: Nat, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +left: Nat, +k: Co.Core<X>, +ops: List<&2, Nat>, +c: C, +q: H.Request, w: Co.Waits(~X, ~read, ~drive, ~restore, f, g, ops, Some{Co.raw.of(X, k)}), c0: Qu.Calm(~X, ~read, ~drive, ~restore, f, g, ops), +d: Lo.Did,
  h: Co.Does(~X, ~read, ~drive, ~restore, f, g, d, Co.Perform(~X, ~read, ~drive, ~restore, Co.loop.of(~X, f, k), q)), cd: Ca.CalmD(~X, ~read, ~drive, ~restore, f, g, d), now: Fells(~X, ~read, ~drive, ~restore, ~C, ~next, f, n, left), ih: @+p: Nat -> {n == 1n+p : Nat} -> Fells(~X, ~read, ~drive, ~restore, ~C, ~next, f, p, Lo.Low.most())) -> Fell(~X, ~read, ~drive, ~restore, ~C, ~next, Co.loop.of(~X, f, k), H.Action.send{c, q}, Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Tu.ran(~C, ~next, left, d, c))):
  match h:
    case Co.Case2.now{s}: fell.send(~X, ~read, ~drive, ~restore, ~C, ~next, Co.loop.of(~X, f, k), c, q, Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Tu.ran(~C, ~next, left, d, c)), same.fell(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, left, c, d, Co.Perform(~X, ~read, ~drive, ~restore, Co.loop.of(~X, f, k), q), s, cd, now))
    case Co.Case2.send{Co.Send{+t, +o2, +wt, +m, Co.Three{+e, w2, hd}}}:
      %Equal.sym(Lo.Did, d, Lo.Did.send{Co.with_ops(t, o2), wt}, e) : Fell(~X, ~read, ~drive, ~restore, ~C, ~next, Co.loop.of(~X, f, k), H.Action.send{c, q}, Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Tu.ran(~C, ~next, left, _, c)))
      quiet.send(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, left, k, ops, c, q, w, c0, t, o2, wt, m, w2, hd, (%e : Ca.CalmD(~X, ~read, ~drive, ~restore, f, g, _); cd), ih)

def loud.fell(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +n: Nat, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +left: Nat, +c: C, +d: Lo.Did, +r: H.Response<H.Host<Bi.E(~X), X>>, h: Fr.Firms(~X, ~read, ~drive, ~restore, f, g, d, r), ih: @+p: Nat -> {n == 1n+p : Nat} -> Fells(~X, ~read, ~drive, ~restore, ~C, ~next, f, p, Lo.Low.most())) -> Later(~X, ~read, ~drive, ~restore, ~C, ~next, c, r, Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Tu.ran(~C, ~next, left, d, c))):
  match h:
    case Co.Case2.now{Tuple{e, _}}:
      %Equal.sym(Lo.Did, d, Lo.Did.bad{}, e) : Later(~X, ~read, ~drive, ~restore, ~C, ~next, c, r, Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Tu.ran(~C, ~next, left, _, c)))
      later.none(~X, ~read, ~drive, ~restore, ~C, ~next, c, r, Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Lo.Low.wrong(~C)), end.none(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Lo.Low.over{}, Oc.Outcome.halt{Nil{}, Nil{}}))
    case Co.Case2.send{Co.Send{+t, +o2, +wt, +m, Co.Three{e, w2, hd}}}:
      %Equal.sym(Lo.Did, d, Lo.Did.send{Co.with_ops(t, o2), wt}, e) : Later(~X, ~read, ~drive, ~restore, ~C, ~next, c, r, Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Tu.ran(~C, ~next, left, _, c)))
      loud.send(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, left, c, r, t, o2, wt, m, w2, hd, ih)

def firms.is(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, f: Co.Fix<X>, k: Co.Core<X>, q: H.Request, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, yes: {Ca.is_loud(q) == True{} : Bool}, ok: Co.Ok(~X, f, k), w: Co.Waits(~X, ~read, ~drive, ~restore, f, g, ops, Some{Co.raw.of(X, k)})) ->
  Fr.Firms(~X, ~read, ~drive, ~restore, f, g, Lo.Low.does(Co.tabs.of(~X, f, k, ops), q), Co.Perform(~X, ~read, ~drive, ~restore, Co.loop.of(~X, f, k), q)):
  match f k q:
    case Co.Fix{+roles, +x, +i, +rs, +ls} Co.Core{+table, +ps, +hs, +cs, +as, +ss, +marks, +top, +asked, +row} H.Request.ask{+r}: As.ask.firm(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, r, ok, w)
    case Co.Fix{+roles, +x, +i, +rs, +ls} Co.Core{+table, +ps, +hs, +cs, +as, +ss, +marks, +top, +asked, +row} H.Request.restore{+j}: Re.restore.firm(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, j, ok, w)
    case Co.Fix{+roles, +x, +i, +rs, +ls} Co.Core{+table, +ps, +hs, +cs, +as, +ss, +marks, +top, +asked, +row} H.Request.initial{}: K.ff(Fr.Firms(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, Lo.Low.does(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops), H.Request.initial{}), Co.Perform(~X, ~read, ~drive, ~restore, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), H.Request.initial{})), yes)
    case Co.Fix{+roles, +x, +i, +rs, +ls} Co.Core{+table, +ps, +hs, +cs, +as, +ss, +marks, +top, +asked, +row} H.Request.links{+j}: K.ff(Fr.Firms(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, Lo.Low.does(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops), H.Request.links{j}), Co.Perform(~X, ~read, ~drive, ~restore, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), H.Request.links{j})), yes)
    case Co.Fix{+roles, +x, +i, +rs, +ls} Co.Core{+table, +ps, +hs, +cs, +as, +ss, +marks, +top, +asked, +row} H.Request.decision{+j, +u}: K.ff(Fr.Firms(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, Lo.Low.does(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops), H.Request.decision{j, u}), Co.Perform(~X, ~read, ~drive, ~restore, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), H.Request.decision{j, u})), yes)
    case Co.Fix{+roles, +x, +i, +rs, +ls} Co.Core{+table, +ps, +hs, +cs, +as, +ss, +marks, +top, +asked, +row} H.Request.start{+j}: K.ff(Fr.Firms(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, Lo.Low.does(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops), H.Request.start{j}), Co.Perform(~X, ~read, ~drive, ~restore, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), H.Request.start{j})), yes)
    case Co.Fix{+roles, +x, +i, +rs, +ls} Co.Core{+table, +ps, +hs, +cs, +as, +ss, +marks, +top, +asked, +row} H.Request.step{+j, +u, +v}: K.ff(Fr.Firms(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, Lo.Low.does(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops), H.Request.step{j, u, v}), Co.Perform(~X, ~read, ~drive, ~restore, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), H.Request.step{j, u, v})), yes)
    case Co.Fix{+roles, +x, +i, +rs, +ls} Co.Core{+table, +ps, +hs, +cs, +as, +ss, +marks, +top, +asked, +row} H.Request.collect{+j}: K.ff(Fr.Firms(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, Lo.Low.does(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops), H.Request.collect{j}), Co.Perform(~X, ~read, ~drive, ~restore, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), H.Request.collect{j})), yes)
    case Co.Fix{+roles, +x, +i, +rs, +ls} Co.Core{+table, +ps, +hs, +cs, +as, +ss, +marks, +top, +asked, +row} H.Request.change{+u}: K.ff(Fr.Firms(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, Lo.Low.does(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops), H.Request.change{u}), Co.Perform(~X, ~read, ~drive, ~restore, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), H.Request.change{u})), yes)
    case Co.Fix{+roles, +x, +i, +rs, +ls} Co.Core{+table, +ps, +hs, +cs, +as, +ss, +marks, +top, +asked, +row} H.Request.stop{+j}: K.ff(Fr.Firms(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, Lo.Low.does(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops), H.Request.stop{j}), Co.Perform(~X, ~read, ~drive, ~restore, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), H.Request.stop{j})), yes)

def send.fell(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, free: Rl.Drive.is_free(X, drive), +n: Nat, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, copies: Rl.Links.are_copies(Do.links.of(X, f)), +left: Nat, +k: Co.Core<X>, +ops: List<&2, Nat>, +c: C, +q: H.Request, ok: Co.Ok(~X, f, k), +w: Co.Waits(~X, ~read, ~drive, ~restore, f, g, ops, Some{Co.raw.of(X, k)}), +c0: Qu.Calm(~X, ~read, ~drive, ~restore, f, g, ops),
  now: Fells(~X, ~read, ~drive, ~restore, ~C, ~next, f, n, left), ih: @+p: Nat -> {n == 1n+p : Nat} -> Fells(~X, ~read, ~drive, ~restore, ~C, ~next, f, p, Lo.Low.most()), b: Bool, +e: {Ca.is_loud(q) == b : Bool}) -> Fell(~X, ~read, ~drive, ~restore, ~C, ~next, Co.loop.of(~X, f, k), H.Action.send{c, q}, Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Lo.Low.go(~C, ~next, 1n+left, Co.tabs.of(~X, f, k, ops), H.Action.send{c, q}))):
  match b:
    case True{}:
      fell.send(~X, ~read, ~drive, ~restore, ~C, ~next, Co.loop.of(~X, f, k), c, q, Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Tu.ran(~C, ~next, left, Lo.Low.does(Co.tabs.of(~X, f, k, ops), q), c)),
        loud.fell(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, left, c, Lo.Low.does(Co.tabs.of(~X, f, k, ops), q), Co.Perform(~X, ~read, ~drive, ~restore, Co.loop.of(~X, f, k), q), firms.is(~X, ~read, ~drive, ~restore, f, k, q, g, ops, e, ok, w), ih))
    case False{}:
      quiet.fell(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, left, k, ops, c, q, w, c0, Lo.Low.does(Co.tabs.of(~X, f, k, ops), q), Do.does.is(~X, ~read, ~drive, ~restore, free, f, k, g, ops, copies, q, ok, w), Ca.does.calm(~X, ~read, ~drive, ~restore, f, g, Co.tabs.of(~X, f, k, ops), q, e, tabs.calm(~X, ~read, ~drive, ~restore, f, k, g, ops, c0)), now, ih)

# The operations that wait go out alone
# -------------------------------------

def flush.is(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +n: Nat, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, k: Co.Core<X>, +s: Lo.Low<C>, +ops: List<&2, Nat>, w: Co.Waits(~X, ~read, ~drive, ~restore, f, g, ops, Some{Co.raw.of(X, k)})) ->
  {Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, H.Pulse.reply{s, Lo.Numbers.write(ops, Nil{})}) == Sp.next.stop(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, Co.raw.of(X, k), s, Nil{}) : Maybe<&2, Raw.Raw.Host<X>>}:
  match k:
    case Co.Core{+table, +ps, +hs, +cs, +as, +ss, +marks, +top, +asked, +row}: reply.is(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, s, ops, Some{Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})}, w)

def acts.is(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +n: Nat, f: Co.Fix<X>, k: Co.Core<X>, +g: Raw.Raw.Host<X>, +act: H.Action<C>, +ops: List<&2, Nat>, w: Co.Waits(~X, ~read, ~drive, ~restore, f, g, ops, Some{Co.raw.of(X, k)})) ->
  {Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Lo.Low.sends(~C, Co.tabs.of(~X, f, k, ops), u => Lo.Low.acts{u, act})) == Sp.next.stop(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, Co.raw.of(X, k), Lo.Low.acts{Co.tabs.of(~X, f, k, Nil{}), act}, Nil{}) : Maybe<&2, Raw.Raw.Host<X>>}:
  match f k:
    case Co.Fix{+roles, +x, +i, +rs, +ls} Co.Core{+table, +ps, +hs, +cs, +as, +ss, +marks, +top, +asked, +row}: flush.is(~X, ~read, ~drive, ~restore, ~C, ~next, n, Co.Fix{roles, x, i, rs, ls}, g, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, Lo.Low.acts{Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, Nil{}), act}, ops, w)

def done.end(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +n: Nat, f: Co.Fix<X>, k: Co.Core<X>, +g: Raw.Raw.Host<X>, +a: H.Answer) -> {Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Lo.Low.done(~C, Co.tabs.of(~X, f, k, Nil{}), a)) == None{} : Maybe<&2, Raw.Raw.Host<X>>}:
  match f k:
    case Co.Fix{+roles, +x, +i, +rs, +ls} Co.Core{+table, +ps, +hs, +cs, +as, +ss, +marks, +top, +asked, +row}: end.none(~X, ~read, ~drive, ~restore, ~C, ~next, n, Co.Fix{roles, x, i, rs, ls}, g, Lo.Low.over{}, Oc.Outcome.halt{Nil{}, Raw.Raw.write(Lo.Low.end(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, Nil{}), a))})

def done.next(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, n: Nat, +f: Co.Fix<X>, +k: Co.Core<X>, +a: H.Answer) -> Fell(~X, ~read, ~drive, ~restore, ~C, ~next, Co.loop.of(~X, f, k), H.Action.done{a}, Sp.next.stop(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, Co.raw.of(X, k), Lo.Low.acts{Co.tabs.of(~X, f, k, Nil{}), H.Action.done{a}}, Nil{})):
  match n:
    case 0n: fell.zero(~X, ~read, ~drive, ~restore, ~C, ~next, f, k, H.Action.done{a}, Co.raw.of(X, k), {==})
    case 1n+(+n): fell.none(~X, ~read, ~drive, ~restore, ~C, ~next, Co.loop.of(~X, f, k), H.Action.done{a}, Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, Co.raw.of(X, k), Lo.Low.done(~C, Co.tabs.of(~X, f, k, Nil{}), a)), done.end(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, k, Co.raw.of(X, k), a))

def done.is(~X: Data, ~C: Data, f: Co.Fix<X>, k: Co.Core<X>, -a: H.Answer, -o: Nat, -rest: List<&2, Nat>) ->
  {Lo.Low.done(~C, Co.tabs.of(~X, f, k, Con{o, rest}), a) == Lo.Low.sends(~C, Co.tabs.of(~X, f, k, Con{o, rest}), u => Lo.Low.acts{u, H.Action.done{a}}) : H.Pulse<Lo.Low<C>>}:
  match f k:
    case Co.Fix{+roles, +x, +i, +rs, +ls} Co.Core{+table, +ps, +hs, +cs, +as, +ss, +marks, +top, +asked, +row}: {==}

def done.fell(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +n: Nat, +f: Co.Fix<X>, +k: Co.Core<X>, +g: Raw.Raw.Host<X>, +a: H.Answer, ops: List<&2, Nat>, w: Co.Waits(~X, ~read, ~drive, ~restore, f, g, ops, Some{Co.raw.of(X, k)})) -> Fell(~X, ~read, ~drive, ~restore, ~C, ~next, Co.loop.of(~X, f, k), H.Action.done{a}, Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Lo.Low.done(~C, Co.tabs.of(~X, f, k, ops), a))):
  match ops:
    case Nil{}: fell.none(~X, ~read, ~drive, ~restore, ~C, ~next, Co.loop.of(~X, f, k), H.Action.done{a}, Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Lo.Low.done(~C, Co.tabs.of(~X, f, k, Nil{}), a)), done.end(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, k, g, a))
    case Con{+o, +rest}:
      %Equal.sym(H.Pulse<Lo.Low<C>>, Lo.Low.done(~C, Co.tabs.of(~X, f, k, Con{o, rest}), a), Lo.Low.sends(~C, Co.tabs.of(~X, f, k, Con{o, rest}), u => Lo.Low.acts{u, H.Action.done{a}}), done.is(~X, ~C, f, k, a, o, rest)) : Fell(~X, ~read, ~drive, ~restore, ~C, ~next, Co.loop.of(~X, f, k), H.Action.done{a}, Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, _))
      %Equal.sym(Maybe<&2, Raw.Raw.Host<X>>, Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Lo.Low.sends(~C, Co.tabs.of(~X, f, k, Con{o, rest}), u => Lo.Low.acts{u, H.Action.done{a}})), Sp.next.stop(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, Co.raw.of(X, k), Lo.Low.acts{Co.tabs.of(~X, f, k, Nil{}), H.Action.done{a}}, Nil{}), acts.is(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, k, g, H.Action.done{a}, Con{o, rest}, w)) :
        Fell(~X, ~read, ~drive, ~restore, ~C, ~next, Co.loop.of(~X, f, k), H.Action.done{a}, _)
      done.next(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, k, a)

# LAW: where low stops, the loop has sent the same after some number of requests
def fell(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, ~free: Rl.Drive.is_free(X, drive), n: Nat, left: Nat, act: H.Action<C>, +f: Co.Fix<X>, +copies: Rl.Links.are_copies(Do.links.of(X, f)), +k: Co.Core<X>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, ok: Co.Ok(~X, f, k), w: Co.Waits(~X, ~read, ~drive, ~restore, f, g, ops, Some{Co.raw.of(X, k)}), c0: Qu.Calm(~X, ~read, ~drive, ~restore, f, g, ops)) ->
  Fell(~X, ~read, ~drive, ~restore, ~C, ~next, Co.loop.of(~X, f, k), act, Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, g, Lo.Low.go(~C, ~next, left, Co.tabs.of(~X, f, k, ops), act))):
  match n left act:
    case 0n 0n H.Action.done{+a}: done.fell(~X, ~read, ~drive, ~restore, ~C, ~next, 0n, f, k, g, a, ops, w)
    case 0n 1n+_ H.Action.done{+a}: done.fell(~X, ~read, ~drive, ~restore, ~C, ~next, 0n, f, k, g, a, ops, w)
    case 1n+(+n) 0n H.Action.done{+a}: done.fell(~X, ~read, ~drive, ~restore, ~C, ~next, 1n+n, f, k, g, a, ops, w)
    case 1n+(+n) 1n+_ H.Action.done{+a}: done.fell(~X, ~read, ~drive, ~restore, ~C, ~next, 1n+n, f, k, g, a, ops, w)
    case 0n 0n H.Action.send{+c, +q}:
      %Equal.sym(Maybe<&2, Raw.Raw.Host<X>>, Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, 0n, f, g, Lo.Low.sends(~C, Co.tabs.of(~X, f, k, ops), u => Lo.Low.acts{u, H.Action.send{c, q}})), Some{Co.raw.of(X, k)}, acts.is(~X, ~read, ~drive, ~restore, ~C, ~next, 0n, f, k, g, H.Action.send{c, q}, ops, w)) : Fell(~X, ~read, ~drive, ~restore, ~C, ~next, Co.loop.of(~X, f, k), H.Action.send{c, q}, _)
      fell.zero(~X, ~read, ~drive, ~restore, ~C, ~next, f, k, H.Action.send{c, q}, Co.raw.of(X, k), {==})
    case 1n+(+n) 0n H.Action.send{+c, +q}:
      %Equal.sym(Maybe<&2, Raw.Raw.Host<X>>, Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, 1n+n, f, g, Lo.Low.sends(~C, Co.tabs.of(~X, f, k, ops), u => Lo.Low.acts{u, H.Action.send{c, q}})), Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, f, Co.raw.of(X, k), Lo.Low.go(~C, ~next, Lo.Low.most(), Co.tabs.of(~X, f, k, Nil{}), H.Action.send{c, q})), acts.is(~X, ~read, ~drive, ~restore, ~C, ~next, 1n+n, f, k, g, H.Action.send{c, q}, ops, w)) :
        Fell(~X, ~read, ~drive, ~restore, ~C, ~next, Co.loop.of(~X, f, k), H.Action.send{c, q}, _)
      fell(~X, ~read, ~drive, ~restore, ~C, ~next, ~free, n, Lo.Low.most(), H.Action.send{c, q}, f, copies, k, Co.raw.of(X, k), Nil{}, ok, Wa.waits.none(~X, ~read, ~drive, ~restore, f, Co.raw.of(X, k)), Qu.calm.none(~X, ~read, ~drive, ~restore, f, Co.raw.of(X, k)))
    case 0n 1n+(+m) H.Action.send{+c, +q}:
      send.fell(~X, ~read, ~drive, ~restore, ~C, ~next, free, 0n, f, g, copies, m, k, ops, c, q, ok, w, c0, +act => +k => +g => +ops => ok => w => c0 => fell(~X, ~read, ~drive, ~restore, ~C, ~next, ~free, 0n, m, act, f, copies, k, g, ops, ok, w, c0),
        +p => e => K.zero.succ(Fells(~X, ~read, ~drive, ~restore, ~C, ~next, f, p, Lo.Low.most()), p, e), Ca.is_loud(q), {==})
    case 1n+(+n) 1n+(+m) H.Action.send{+c, +q}:
      send.fell(~X, ~read, ~drive, ~restore, ~C, ~next, free, 1n+n, f, g, copies, m, k, ops, c, q, ok, w, c0, +act => +k => +g => +ops => ok => w => c0 => fell(~X, ~read, ~drive, ~restore, ~C, ~next, ~free, 1n+n, m, act, f, copies, k, g, ops, ok, w, c0),
        +p => e => (%K.succ.inj(n, p, e) : Fells(~X, ~read, ~drive, ~restore, ~C, ~next, f, _, Lo.Low.most()); +act => +k => +g => +ops => ok => w => c0 => fell(~X, ~read, ~drive, ~restore, ~C, ~next, ~free, n, Lo.Low.most(), act, f, copies, k, g, ops, ok, w, c0)), Ca.is_loud(q), {==})
