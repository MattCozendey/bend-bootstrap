# Each step of low gives a request, or a result of bytes and no requests with it
# ==============================================================================

import Base
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../Model/host.bend as H
import ../Model/raw.bend as Raw
import ../control.bend as Ct
import ../low.bend as Lo

def Says(-S: Data, p: H.Pulse<S>) -> Type:
  Either<Sigma<S, t => Sigma<T.Bytes(), q => {p == H.Pulse.reply{t, q} : H.Pulse<S>}>>,
    Sigma<S, t => Sigma<T.Bytes(), bs => {p == H.Pulse.end{t, Oc.Outcome.halt{Nil{}, bs}} : H.Pulse<S>}>>>

def sends(~C: Data, t: Lo.Tabs, more: Lo.Tabs -> Lo.Low<C>) -> Says(Lo.Low<C>, Lo.Low.sends(~C, t, more)):
  match t:
    case Lo.Tabs{+table, +held, +slots, +marks, +top, +size, +links, +routes, +ops}:
      Inl{(more(Lo.Tabs{table, held, slots, marks, top, size, links, routes, Nil{}}), (Lo.Numbers.write(ops, Nil{}), {==}))}

def ends(~C: Data, +ns: List<&2, Nat>) -> Says(Lo.Low<C>, Lo.Low.ends(~C, ns)):
  Inr{(Lo.Low.over{}, (Raw.Raw.write(ns), {==}))}

def done(~C: Data, t: Lo.Tabs, +a: H.Answer) -> Says(Lo.Low<C>, Lo.Low.done(~C, t, a)):
  match t:
    case Lo.Tabs{+table, +held, +slots, +marks, +top, +size, +links, +routes, Nil{}}:
      ends(~C, Lo.Low.end(Lo.Tabs{table, held, slots, marks, top, size, links, routes, Nil{}}, a))
    case Lo.Tabs{+table, +held, +slots, +marks, +top, +size, +links, +routes, Con{+x, +xs}}:
      sends(~C, Lo.Tabs{table, held, slots, marks, top, size, links, routes, Con{x, xs}}, u => Lo.Low.acts{u, H.Action.done{a}})

def heard(~C: Data, +t: Lo.Tabs, a: H.Answer, -more: Lo.Tabs -> H.Answer -> H.Pulse<Lo.Low<C>>,
  h: @+t: Lo.Tabs -> @+a: H.Answer -> Says(Lo.Low<C>, more(t)(a))) -> Says(Lo.Low<C>, Lo.Low.heard(~C, t, a, more)):
  match a:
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
    case H.Answer.unsupported{}: ends(~C, Nil{})
    case H.Answer.trap{}: h(t)(H.Answer.trap{})
    case H.Answer.not_done{}: ends(~C, [7n])

def did(~C: Data, d: Lo.Did, +c: C, -more: C -> Lo.Tabs -> H.Answer -> H.Pulse<Lo.Low<C>>,
  h: @+t: Lo.Tabs -> @+a: H.Answer -> Says(Lo.Low<C>, more(c)(t)(a))) -> Says(Lo.Low<C>, Lo.Low.did(~C, d, c, more)):
  match d:
    case Lo.Did.say{+t, +a}: heard(~C, t, a, more(c), h)
    case Lo.Did.send{+t, +w}: sends(~C, t, u => Lo.Low.waits{u, w, c})
    case Lo.Did.bad{}: ends(~C, Nil{})

def go(~C: Data, ~next: C -> H.Answer -> H.Action<C>, left: Nat, +t: Lo.Tabs, action: H.Action<C>) -> Says(Lo.Low<C>, Lo.Low.go(~C, ~next, left, t, action)):
  match left action:
    case 0n H.Action.done{+a}: done(~C, t, a)
    case 1n+_ H.Action.done{+a}: done(~C, t, a)
    case 0n H.Action.send{+c, +q}: sends(~C, t, u => Lo.Low.acts{u, H.Action.send{c, q}})
    case 1n+(+n) H.Action.send{+c, +q}:
      did(~C, Lo.Low.does(t, q), c, d => u => a => Lo.Low.go(~C, ~next, n, u, next(d)(a)), +u => +a => go(~C, ~next, n, u, next(c)(a)))

def size(~C: Data, ~next: C -> H.Answer -> H.Action<C>, ns: Maybe<&2, List<&2, Nat>>, +links: Ct.Links(), +action: H.Action<C>) ->
  Says(Lo.Low<C>, Lo.Low.size(~C, ~next, ns, links, action)):
  match ns:
    case Some{Con{+n, Nil{}}}: go(~C, ~next, Lo.Low.most(), Lo.Tabs.new(n, links), action)
    case Some{Con{_, Con{_, _}}}: ends(~C, Nil{})
    case Some{Nil{}}: ends(~C, Nil{})
    case None{}: ends(~C, Nil{})

def step(~C: Data, ~next: C -> H.Answer -> H.Action<C>, s: Lo.Low<C>, +bs: T.Bytes()) -> Says(Lo.Low<C>, Lo.Low.step(~C, ~next, s, bs)):
  match s:
    case Lo.Low.begins{+links, +action}: size(~C, ~next, Raw.Raw.read(bs), links, action)
    case Lo.Low.acts{+t, +action}: go(~C, ~next, Lo.Low.most(), t, action)
    case Lo.Low.waits{+t, +w, +c}:
      did(~C, Lo.Low.hears(w, Raw.Raw.read(bs), t), c, d => u => a => Lo.Low.go(~C, ~next, Lo.Low.most(), u, next(d)(a)),
        +u => +a => go(~C, ~next, Lo.Low.most(), u, next(c)(a)))
    case Lo.Low.over{}: ends(~C, Nil{})
