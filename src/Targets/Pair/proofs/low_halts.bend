# Each end of low is a halt that sends nothing
# ============================================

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


def Halts(-C: Data, p: H.Pulse<Lo.Low<C>>) -> Data:
  match p:
    case H.Pulse.reply{_, _}: Unit
    case H.Pulse.end{_, Oc.Outcome.halt{+qs, _}}: {qs == Nil{} : List<&2, T.Bytes()>}
    case H.Pulse.end{_, _}: Empty

def sends.halts(~C: Data, t: Lo.Tabs, -more: Lo.Tabs -> Lo.Low<C>) -> Halts(C, Lo.Low.sends(~C, t, more)):
  match t:
    case Lo.Tabs{_, _, _, _, _, _, _, _, _}: Unit{}

def done.halts(~C: Data, t: Lo.Tabs, -a: H.Answer) -> Halts(C, Lo.Low.done(~C, t, a)):
  match t:
    case Lo.Tabs{_, _, _, _, _, _, _, _, Nil{}}: {==}
    case Lo.Tabs{_, _, _, _, _, _, _, _, Con{_, _}}: Unit{}

def heard.halts(~C: Data, a: H.Answer, +t: Lo.Tabs, -more: Lo.Tabs -> H.Answer -> H.Pulse<Lo.Low<C>>, h: @+t: Lo.Tabs -> @+a: H.Answer -> Halts(C, more(t)(a))) -> Halts(C, Lo.Low.heard(~C, t, a, more)):
  match a:
    case H.Answer.unsupported{}: {==}
    case H.Answer.not_done{}: {==}
    case H.Answer.ok{}: h(t)(H.Answer.ok{})
    case H.Answer.links{+x}: h(t)(H.Answer.links{x})
    case H.Answer.bit{+x}: h(t)(H.Answer.bit{x})
    case H.Answer.output{+x, +y}: h(t)(H.Answer.output{x, y})
    case H.Answer.region{+x}: h(t)(H.Answer.region{x})
    case H.Answer.lost{}: h(t)(H.Answer.lost{})
    case H.Answer.halt{+x}: h(t)(H.Answer.halt{x})
    case H.Answer.yield{}: h(t)(H.Answer.yield{})
    case H.Answer.out_of_memory{}: h(t)(H.Answer.out_of_memory{})
    case H.Answer.out_of_stack{}: h(t)(H.Answer.out_of_stack{})
    case H.Answer.refused{}: h(t)(H.Answer.refused{})
    case H.Answer.no_result{}: h(t)(H.Answer.no_result{})
    case H.Answer.trap{}: h(t)(H.Answer.trap{})

def did.halts(~C: Data, d: Lo.Did, +c: C, -more: C -> Lo.Tabs -> H.Answer -> H.Pulse<Lo.Low<C>>, h: @+t: Lo.Tabs -> @+a: H.Answer -> Halts(C, more(c)(t)(a))) -> Halts(C, Lo.Low.did(~C, d, c, more)):
  match d:
    case Lo.Did.bad{}: {==}
    case Lo.Did.say{+t, +a}: heard.halts(~C, a, t, u => b => more(c)(u)(b), h)
    case Lo.Did.send{+t, +q}: sends.halts(~C, t, u => Lo.Low.waits{u, q, c})

def go.halts(~C: Data, ~next: C -> H.Answer -> H.Action<C>, left: Nat, act: H.Action<C>, +t: Lo.Tabs) -> Halts(C, Lo.Low.go(~C, ~next, left, t, act)):
  match left act:
    case 0n H.Action.done{+a}: done.halts(~C, t, a)
    case 1n+_ H.Action.done{+a}: done.halts(~C, t, a)
    case 0n H.Action.send{+c, +q}: sends.halts(~C, t, u => Lo.Low.acts{u, H.Action.send{c, q}})
    case 1n+(+n) H.Action.send{+c, +q}: did.halts(~C, Lo.Low.does(t, q), c, e => u => a => Lo.Low.go(~C, ~next, n, u, next(e)(a)), +t => +a => go.halts(~C, ~next, n, next(c)(a), t))

def size.halts(~C: Data, ~next: C -> H.Answer -> H.Action<C>, ns: Maybe<&2, List<&2, Nat>>, +links: Ct.Links(), +act: H.Action<C>) -> Halts(C, Lo.Low.size(~C, ~next, ns, links, act)):
  match ns:
    case None{}: {==}
    case Some{Nil{}}: {==}
    case Some{Con{+n, Nil{}}}: go.halts(~C, ~next, Lo.Low.most(), act, Lo.Tabs.new(n, links))
    case Some{Con{_, Con{_, _}}}: {==}

# LAW: whatever low hears
def step.halts(~C: Data, ~next: C -> H.Answer -> H.Action<C>, s: Lo.Low<C>, +bs: T.Bytes()) -> Halts(C, Lo.Low.step(~C, ~next, s, bs)):
  match s:
    case Lo.Low.begins{+links, +act}: size.halts(~C, ~next, Raw.Raw.read(bs), links, act)
    case Lo.Low.acts{+t, +act}: go.halts(~C, ~next, Lo.Low.most(), act, t)
    case Lo.Low.waits{+t, +q, +c}: did.halts(~C, Lo.Low.hears(q, Raw.Raw.read(bs), t), c, e => u => a => Lo.Low.go(~C, ~next, Lo.Low.most(), u, next(e)(a)), +t => +a => go.halts(~C, ~next, Lo.Low.most(), next(c)(a), t))
    case Lo.Low.over{}: {==}

# with a coordinator that ends at once
def one.halts(+s: Lo.Low<Unit>, +bs: T.Bytes()) -> Halts(Unit, Lo.Low.step(~Unit, ~(_ => a => H.Action.done{a}), s, bs)):
  step.halts(~Unit, ~(_ => a => H.Action.done{a}), s, bs)
