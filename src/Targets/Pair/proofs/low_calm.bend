# What low sends keeps the requests of the session
# ================================================
# But for a request that asks the user, or that replays.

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
import ../packet.bend as Q
import ./low_waits.bend as Wa
import ./low_named.bend as Na
import ./low_quiet.bend as Qu

def plain(a: H.Answer) -> Bool:
  match a:
    case H.Answer.unsupported{}: False{}
    case H.Answer.not_done{}: False{}
    case H.Answer.ok{}: True{}
    case H.Answer.links{_}: True{}
    case H.Answer.bit{_}: True{}
    case H.Answer.output{_, _}: True{}
    case H.Answer.region{_}: True{}
    case H.Answer.lost{}: True{}
    case H.Answer.halt{_}: True{}
    case H.Answer.yield{}: True{}
    case H.Answer.out_of_memory{}: True{}
    case H.Answer.out_of_stack{}: True{}
    case H.Answer.refused{}: True{}
    case H.Answer.no_result{}: True{}
    case H.Answer.trap{}: True{}

# the requests that change what the session has sent
def is_loud(q: H.Request) -> Bool:
  match q:
    case H.Request.ask{_}: True{}
    case H.Request.restore{_}: True{}
    case H.Request.initial{}: False{}
    case H.Request.links{_}: False{}
    case H.Request.decision{_, _}: False{}
    case H.Request.start{_}: False{}
    case H.Request.step{_, _, _}: False{}
    case H.Request.collect{_}: False{}
    case H.Request.change{_}: False{}
    case H.Request.stop{_}: False{}

type Dead<-K: Data, -Bad: Data, -P: @-t: K -> @-a: H.Answer -> Data, -Q: @-t: K -> @-w: Lo.Wait -> Data> is Data:
  Dead.bad{e: Bad}
  Dead.say{t: K, a: H.Answer, h: P(t)(a)}
  Dead.send{t: K, w: Lo.Wait, h: Q(t)(w)}

def Lost(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +t: Lo.Tabs) -> Data:
  Qu.Calm(~X, ~read, ~drive, ~restore, f, g, Co.Tabs.ops(t))

def Dies(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +d: Lo.Did) -> Data:
  Dead<Lo.Tabs, {d == Lo.Did.bad{} : Lo.Did}, t => a => Co.Three<{d == Lo.Did.say{t, a} : Lo.Did}, {plain(a) == True{} : Bool}, Lost(~X, ~read, ~drive, ~restore, f, g, t)>,
    t => w => K.P2({d == Lo.Did.send{t, w} : Lo.Did}, Lost(~X, ~read, ~drive, ~restore, f, g, t))>


# one operation goes out
def sends(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +table: Ct.Table, +held: Tr.Tree<Maybe<&2, Nat>>, +slots: Tr.Tree<Maybe<&2, Lo.Slot>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +size: Nat, +links: Ct.Links(), +rt: Ct.Routes(), +ops: List<&2, Nat>, +o: Raw.Raw, +wait: Lo.Wait, qt: {Qu.is_quiet(o) == True{} : Bool}, w: Qu.Calm(~X, ~read, ~drive, ~restore, f, g, ops)) -> Dies(~X, ~read, ~drive, ~restore, f, g, Lo.Did.send{Lo.Tabs{table, held, slots, marks, top, size, links, rt, K.rev(Nat, Op.code(o), ops)}, wait}):
  Dead.send{Lo.Tabs{table, held, slots, marks, top, size, links, rt, K.rev(Nat, Op.code(o), ops)}, wait, ({==}, Qu.calm.one(~X, ~read, ~drive, ~restore, f, g, ops, o, qt, w))}

def initial.dead(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +table: Ct.Table, +held: Tr.Tree<Maybe<&2, Nat>>, +slots: Tr.Tree<Maybe<&2, Lo.Slot>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +size: Nat, +links: Ct.Links(), +rt: Ct.Routes(), +ops: List<&2, Nat>, w: Qu.Calm(~X, ~read, ~drive, ~restore, f, g, ops)) -> Dies(~X, ~read, ~drive, ~restore, f, g, Lo.Low.does(Lo.Tabs{table, held, slots, marks, top, size, links, rt, ops}, H.Request.initial{})):
  +iss = Ct.Table.issue(table, None{}, 0n, size)
  +held2 = Tn.Tree.nat.add(~Nat, held, Ct.Table.dest(table), 0n)
  %Equal.sym(Lo.Named, Lo.Named.of(iss, held2, slots, marks, top, size, links, rt, ops), Lo.Named{Lo.Tabs{Na.Issued.table(iss), held2, slots, marks, top, size, links, rt, ops}, Na.Issued.site(iss)}, Na.named.issued(iss, held2, slots, marks, top, size, links, rt, ops)) :
    Dies(~X, ~read, ~drive, ~restore, f, g, Lo.Did.named(_, r => H.Answer.region{r}))
  Dead.say{Lo.Tabs{Na.Issued.table(iss), held2, slots, marks, top, size, links, rt, ops}, H.Answer.region{Na.Issued.site(iss)}, Co.Three{{==}, {==}, w}}

def links.dead(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +table: Ct.Table, +held: Tr.Tree<Maybe<&2, Nat>>, +slots: Tr.Tree<Maybe<&2, Lo.Slot>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +size: Nat, +links: Ct.Links(), +rt: Ct.Routes(), +ops: List<&2, Nat>, l: Maybe<&2, Ct.Link>, w: Qu.Calm(~X, ~read, ~drive, ~restore, f, g, ops)) -> Dies(~X, ~read, ~drive, ~restore, f, g, Lo.Low.reach(l, Lo.Tabs{table, held, slots, marks, top, size, links, rt, ops})):
  match l:
    case None{}: Dead.bad{{==}}
    case Some{Ct.Link{_, _, +reach}}: Dead.say{Lo.Tabs{table, held, slots, marks, top, size, links, rt, ops}, H.Answer.links{reach}, Co.Three{{==}, {==}, w}}

def decision.dead(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +table: Ct.Table, +held: Tr.Tree<Maybe<&2, Nat>>, +slots: Tr.Tree<Maybe<&2, Lo.Slot>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +size: Nat, +links: Ct.Links(), +rt: Ct.Routes(), +ops: List<&2, Nat>, +k: Nat, d: H.Decision, l: Maybe<&2, Ct.Link>, w: Qu.Calm(~X, ~read, ~drive, ~restore, f, g, ops)) -> Dies(~X, ~read, ~drive, ~restore, f, g, Lo.Low.decides(k, l, d, Lo.Tabs{table, held, slots, marks, top, size, links, rt, ops})):
  match d l:
    case H.Decision.choice{} None{}: Dead.bad{{==}}
    case H.Decision.order{} None{}: Dead.bad{{==}}
    case H.Decision.wait{} None{}: Dead.bad{{==}}
    case H.Decision.choice{} Some{Ct.Link{_, +b, _}}: sends(~X, ~read, ~drive, ~restore, f, g, table, held, slots, marks, top, size, links, rt, ops, Raw.Raw.offer{b}, Lo.Wait.choice{k}, {==}, w)
    case H.Decision.order{} Some{Ct.Link{_, +b, _}}: sends(~X, ~read, ~drive, ~restore, f, g, table, held, slots, marks, top, size, links, rt, ops, Raw.Raw.ended{b}, Lo.Wait.ended{}, {==}, w)
    case H.Decision.wait{} Some{Ct.Link{+a, +b, _}}: sends(~X, ~read, ~drive, ~restore, f, g, table, held, slots, marks, top, size, links, rt, ops, Raw.Raw.until{b, a, Lo.Tabs.mark(Lo.Tabs{table, held, slots, marks, top, size, links, rt, ops}, k)}, Lo.Wait.ended{}, {==}, w)

def start.dead(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +table: Ct.Table, +held: Tr.Tree<Maybe<&2, Nat>>, +slots: Tr.Tree<Maybe<&2, Lo.Slot>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +size: Nat, +links: Ct.Links(), +rt: Ct.Routes(), +ops: List<&2, Nat>, +k: Nat, s: Maybe<&2, Lo.Slot>, w: Qu.Calm(~X, ~read, ~drive, ~restore, f, g, ops)) -> Dies(~X, ~read, ~drive, ~restore, f, g, Lo.Low.starts(k, s, Lo.Tabs{table, held, slots, marks, top, size, links, rt, ops})):
  match s:
    case None{}: sends(~X, ~read, ~drive, ~restore, f, g, table, held, slots, marks, top, size, links, rt, ops, Raw.Raw.open{k}, Lo.Wait.start{k}, {==}, w)
    case Some{_}: Dead.bad{{==}}

def collect.dead(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +table: Ct.Table, +held: Tr.Tree<Maybe<&2, Nat>>, +slots: Tr.Tree<Maybe<&2, Lo.Slot>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +size: Nat, +links: Ct.Links(), +rt: Ct.Routes(), +ops: List<&2, Nat>, +k: Nat, s: Maybe<&2, Lo.Slot>, w: Qu.Calm(~X, ~read, ~drive, ~restore, f, g, ops)) -> Dies(~X, ~read, ~drive, ~restore, f, g, Lo.Low.collects(k, s, Lo.Tabs{table, held, slots, marks, top, size, links, rt, ops})):
  match s:
    case None{}: Dead.bad{{==}}
    case Some{Lo.Slot.runs{}}: sends(~X, ~read, ~drive, ~restore, f, g, table, held, slots, marks, top, size, links, rt, ops, Raw.Raw.wait{k}, Lo.Wait.collect{k}, {==}, w)
    case Some{Lo.Slot.idle{}}: Dead.bad{{==}}
    case Some{Lo.Slot.ended{}}: Dead.bad{{==}}
    case Some{Lo.Slot.gone{}}: Dead.bad{{==}}

def closes(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +table: Ct.Table, +held: Tr.Tree<Maybe<&2, Nat>>, +slots: Tr.Tree<Maybe<&2, Lo.Slot>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +size: Nat, +links: Ct.Links(), +rt: Ct.Routes(), +ops: List<&2, Nat>, +k: Nat, w: Qu.Calm(~X, ~read, ~drive, ~restore, f, g, ops)) -> Dies(~X, ~read, ~drive, ~restore, f, g, Lo.Did.say{Lo.Tabs.set(Lo.Tabs.push(Lo.Tabs{table, held, slots, marks, top, size, links, rt, ops}, [k, 7n]), k, Lo.Slot.gone{}), H.Answer.ok{}}):
  Dead.say{Lo.Tabs{table, held, Tn.Tree.nat.add(~Lo.Slot, slots, k, Lo.Slot.gone{}), marks, top, size, links, rt, K.rev(Nat, Op.code(Raw.Raw.close{k}), ops)}, H.Answer.ok{}, Co.Three{{==}, {==}, Qu.calm.one(~X, ~read, ~drive, ~restore, f, g, ops, Raw.Raw.close{k}, {==}, w)}}

def stop.dead(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +table: Ct.Table, +held: Tr.Tree<Maybe<&2, Nat>>, +slots: Tr.Tree<Maybe<&2, Lo.Slot>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +size: Nat, +links: Ct.Links(), +rt: Ct.Routes(), +ops: List<&2, Nat>, +k: Nat, s: Maybe<&2, Lo.Slot>, w: Qu.Calm(~X, ~read, ~drive, ~restore, f, g, ops)) -> Dies(~X, ~read, ~drive, ~restore, f, g, Lo.Low.stops(k, s, Lo.Tabs{table, held, slots, marks, top, size, links, rt, ops})):
  match s:
    case None{}: Dead.bad{{==}}
    case Some{Lo.Slot.runs{}}: Dead.bad{{==}}
    case Some{Lo.Slot.idle{}}: closes(~X, ~read, ~drive, ~restore, f, g, table, held, slots, marks, top, size, links, rt, ops, k, w)
    case Some{Lo.Slot.ended{}}: closes(~X, ~read, ~drive, ~restore, f, g, table, held, slots, marks, top, size, links, rt, ops, k, w)
    case Some{Lo.Slot.gone{}}: Dead.say{Lo.Tabs{table, held, slots, marks, top, size, links, rt, ops}, H.Answer.ok{}, Co.Three{{==}, {==}, w}}

# The input
# ---------

type Rest<-K: Data, -Bad: Data, -P: @-t: K -> Data> is Data:
  Rest.bad{e: Bad}
  Rest.here{t: K, h: P(t)}

def Rests(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +t: Maybe<&2, Lo.Tabs>) -> Data:
  Rest<Lo.Tabs, {t == None{} : Maybe<&2, Lo.Tabs>}, u => K.P2({t == Some{u} : Maybe<&2, Lo.Tabs>}, Lost(~X, ~read, ~drive, ~restore, f, g, u))>

def push.dead(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, t: Lo.Tabs, +o: Raw.Raw, qt: {Qu.is_quiet(o) == True{} : Bool}, w: Lost(~X, ~read, ~drive, ~restore, f, g, t)) -> Lost(~X, ~read, ~drive, ~restore, f, g, Lo.Tabs.push(t, K.rev(Nat, Op.code(o), Nil{}))):
  match t:
    case Lo.Tabs{_, _, _, _, _, _, _, _, +ops}:
      %Equal.sym(List<&2, Nat>, List.append(&2, Nat, K.rev(Nat, Op.code(o), Nil{}), ops), K.rev(Nat, Op.code(o), ops), K.rev.app(Nat, Op.code(o), Nil{}, ops)) : Qu.Calm(~X, ~read, ~drive, ~restore, f, g, _)
      Qu.calm.one(~X, ~read, ~drive, ~restore, f, g, ops, o, qt, w)

def copy.dead(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, s: Maybe<&2, Lo.Spot>, +tail: H.Input, +t: Lo.Tabs, w: Lost(~X, ~read, ~drive, ~restore, f, g, t), ih: @+t: Lo.Tabs -> Lost(~X, ~read, ~drive, ~restore, f, g, t) -> Rests(~X, ~read, ~drive, ~restore, f, g, Lo.Tabs.input(tail, t))) ->
  Rests(~X, ~read, ~drive, ~restore, f, g, Maybe.bind(&2, Lo.Spot, Lo.Tabs, s, z => Lo.Tabs.part(z, t, u => Lo.Tabs.input(tail, u)))):
  match s:
    case None{}: Rest.bad{{==}}
    case Some{Lo.Spot{+h, +n}}: ih(Lo.Tabs.push(t, [n, 0n, h, 2n]))(push.dead(~X, ~read, ~drive, ~restore, f, g, t, Raw.Raw.part{h, 0n, n}, {==}, w))

def input.dead(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, inp: H.Input, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +t: Lo.Tabs, w: Lost(~X, ~read, ~drive, ~restore, f, g, t)) -> Rests(~X, ~read, ~drive, ~restore, f, g, Lo.Tabs.input(inp, t)):
  match inp:
    case H.Input.end{}: Rest.here{t, ({==}, w)}
    case H.Input.byte{+b, tail}: input.dead(~X, ~read, ~drive, ~restore, tail, f, g, Lo.Tabs.push(t, [Word.to_nat(8n, b), 1n]), push.dead(~X, ~read, ~drive, ~restore, f, g, t, Raw.Raw.byte{Word.to_nat(8n, b)}, {==}, w))
    case H.Input.copy{+r, +tail}: copy.dead(~X, ~read, ~drive, ~restore, f, g, Lo.Tabs.spot(t, r), tail, t, w, +t => w => input.dead(~X, ~read, ~drive, ~restore, tail, f, g, t, w))
    case H.Input.bind{_, _}: Rest.bad{{==}}

def freed.dead(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, h: Maybe<&2, Nat>, w: Qu.Calm(~X, ~read, ~drive, ~restore, f, g, ops)) -> Qu.Calm(~X, ~read, ~drive, ~restore, f, g, Lo.Tabs.freed(h, ops)):
  match h:
    case None{}: w
    case Some{0n}: w
    case Some{1n+(+k)}: Qu.calm.one(~X, ~read, ~drive, ~restore, f, g, ops, Raw.Raw.free{1n+k}, {==}, w)

def release.dead(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, zs: List<&2, Nat>, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +held: Tr.Tree<Maybe<&2, Nat>>, +table: Ct.Table, +slots: Tr.Tree<Maybe<&2, Lo.Slot>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +size: Nat, +links: Ct.Links(), +rt: Ct.Routes(), +ops: List<&2, Nat>, w: Qu.Calm(~X, ~read, ~drive, ~restore, f, g, ops)) ->
  Qu.Calm(~X, ~read, ~drive, ~restore, f, g, Co.Tabs.ops(Lo.Tabs.release(zs, held, table, slots, marks, top, size, links, rt, ops))):
  match zs:
    case Nil{}: w
    case Con{+a, rest}:
      +h = Tn.Tree.nat.get(~Nat, held, a)
      release.dead(~X, ~read, ~drive, ~restore, rest, f, g, Ct.Tree.erase(~Nat, held, a), table, slots, marks, top, size, links, rt, Lo.Tabs.freed(h, ops), freed.dead(~X, ~read, ~drive, ~restore, f, g, ops, h, w))

# The change
# ----------

def changed.dead(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +table: Ct.Table, +held: Tr.Tree<Maybe<&2, Nat>>, +slots: Tr.Tree<Maybe<&2, Lo.Slot>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +size: Nat, +links: Ct.Links(), +rt: Ct.Routes(), +ops: List<&2, Nat>, c: Maybe<&2, Ct.Changed>, w: Qu.Calm(~X, ~read, ~drive, ~restore, f, g, ops)) -> Dies(~X, ~read, ~drive, ~restore, f, g, Lo.Did.of(Lo.Tabs.changed(Lo.Tabs{table, held, slots, marks, top, size, links, rt, ops}, c), H.Answer.ok{})):
  match c:
    case None{}: Dead.bad{{==}}
    case Some{Ct.Changed{+t, +zs}}:
      Dead.say{Lo.Tabs.release(zs, held, t, slots, marks, top, size, links, rt, ops), H.Answer.ok{}, Co.Three{{==}, {==}, release.dead(~X, ~read, ~drive, ~restore, zs, f, g, held, t, slots, marks, top, size, links, rt, ops, w)}}

def ran.some(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +k: Nat, +drops: List<&2, H.Range>, t: Lo.Tabs, w: Lost(~X, ~read, ~drive, ~restore, f, g, t)) -> Dies(~X, ~read, ~drive, ~restore, f, g, Lo.Low.ran(k, drops, Some{t})):
  match t:
    case Lo.Tabs{+table, +held, +slots, +marks, +top, +size, +links, +rt, +ops}:
      changed.dead(~X, ~read, ~drive, ~restore, f, g, table, held, Tn.Tree.nat.add(~Lo.Slot, slots, k, Lo.Slot.runs{}), marks, top, size, links, rt, K.rev(Nat, Op.code(Raw.Raw.run{k}), ops), Ct.Table.change(table, H.Change{Nil{}, drops}),
        Qu.calm.one(~X, ~read, ~drive, ~restore, f, g, ops, Raw.Raw.run{k}, {==}, w))

def ran.dead(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +k: Nat, +drops: List<&2, H.Range>, +t: Maybe<&2, Lo.Tabs>, h: Rests(~X, ~read, ~drive, ~restore, f, g, t)) -> Dies(~X, ~read, ~drive, ~restore, f, g, Lo.Low.ran(k, drops, t)):
  match h:
    case Rest.bad{e}:
      %Equal.sym(Maybe<&2, Lo.Tabs>, t, None{}, e) : Dies(~X, ~read, ~drive, ~restore, f, g, Lo.Low.ran(k, drops, _))
      Dead.bad{{==}}
    case Rest.here{+u, Tuple{e, w}}:
      %Equal.sym(Maybe<&2, Lo.Tabs>, t, Some{u}, e) : Dies(~X, ~read, ~drive, ~restore, f, g, Lo.Low.ran(k, drops, _))
      ran.some(~X, ~read, ~drive, ~restore, f, g, k, drops, u, w)

def idle.dead(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +k: Nat, +drops: List<&2, H.Range>, b: Bool, +t: Maybe<&2, Lo.Tabs>, h: Rests(~X, ~read, ~drive, ~restore, f, g, t)) -> Dies(~X, ~read, ~drive, ~restore, f, g, Lo.Low.ran(k, drops, Bool.pick(Maybe<&2, Lo.Tabs>, b, t, None{}))):
  match b:
    case True{}: ran.dead(~X, ~read, ~drive, ~restore, f, g, k, drops, t, h)
    case False{}: Dead.bad{{==}}

def step.dead(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +table: Ct.Table, +held: Tr.Tree<Maybe<&2, Nat>>, +slots: Tr.Tree<Maybe<&2, Lo.Slot>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +size: Nat, +links: Ct.Links(), +rt: Ct.Routes(), +ops: List<&2, Nat>, +k: Nat, +keep: List<&2, H.Range>, +drops: List<&2, H.Range>, +inp: H.Input, s: Maybe<&2, Lo.Slot>, w: Qu.Calm(~X, ~read, ~drive, ~restore, f, g, ops)) -> Dies(~X, ~read, ~drive, ~restore, f, g, Lo.Low.runs(k, s, keep, drops, inp, Lo.Tabs{table, held, slots, marks, top, size, links, rt, ops})):
  match s:
    case None{}: Dead.bad{{==}}
    case Some{Lo.Slot.runs{}}: Dead.bad{{==}}
    case Some{Lo.Slot.ended{}}: Dead.bad{{==}}
    case Some{Lo.Slot.gone{}}: Dead.bad{{==}}
    case Some{Lo.Slot.idle{}}: idle.dead(~X, ~read, ~drive, ~restore, f, g, k, drops, Ct.Table.keep(keep, table), Lo.Tabs.input(inp, Lo.Tabs{table, held, slots, marks, top, size, links, rt, ops}), input.dead(~X, ~read, ~drive, ~restore, inp, f, g, Lo.Tabs{table, held, slots, marks, top, size, links, rt, ops}, w))

# LAW: a request from then on
def does.dead(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, t: Lo.Tabs, q: H.Request, no: {is_loud(q) == False{} : Bool}, w: Lost(~X, ~read, ~drive, ~restore, f, g, t)) -> Dies(~X, ~read, ~drive, ~restore, f, g, Lo.Low.does(t, q)):
  match t q:
    case Lo.Tabs{+table, +held, +slots, +marks, +top, +size, +links, +rt, +ops} H.Request.initial{}: initial.dead(~X, ~read, ~drive, ~restore, f, g, table, held, slots, marks, top, size, links, rt, ops, w)
    case Lo.Tabs{+table, +held, +slots, +marks, +top, +size, +links, +rt, +ops} H.Request.links{+k}: links.dead(~X, ~read, ~drive, ~restore, f, g, table, held, slots, marks, top, size, links, rt, ops, Tn.Tree.nat.get(~Ct.Link, links, k), w)
    case Lo.Tabs{+table, +held, +slots, +marks, +top, +size, +links, +rt, +ops} H.Request.decision{+k, d}: decision.dead(~X, ~read, ~drive, ~restore, f, g, table, held, slots, marks, top, size, links, rt, ops, k, d, Tn.Tree.nat.get(~Ct.Link, links, k), w)
    case Lo.Tabs{+table, +held, +slots, +marks, +top, +size, +links, +rt, +ops} H.Request.start{+k}: start.dead(~X, ~read, ~drive, ~restore, f, g, table, held, slots, marks, top, size, links, rt, ops, k, Tn.Tree.nat.get(~Lo.Slot, slots, k), w)
    case Lo.Tabs{+table, +held, +slots, +marks, +top, +size, +links, +rt, +ops} H.Request.step{+k, H.Change{+keep, +drops}, +inp}: step.dead(~X, ~read, ~drive, ~restore, f, g, table, held, slots, marks, top, size, links, rt, ops, k, keep, drops, inp, Tn.Tree.nat.get(~Lo.Slot, slots, k), w)
    case Lo.Tabs{+table, +held, +slots, +marks, +top, +size, +links, +rt, +ops} H.Request.collect{+k}: collect.dead(~X, ~read, ~drive, ~restore, f, g, table, held, slots, marks, top, size, links, rt, ops, k, Tn.Tree.nat.get(~Lo.Slot, slots, k), w)
    case Lo.Tabs{+table, +held, +slots, +marks, +top, +size, +links, +rt, +ops} H.Request.change{+c}: changed.dead(~X, ~read, ~drive, ~restore, f, g, table, held, slots, marks, top, size, links, rt, ops, Ct.Table.change(table, c), w)
    case Lo.Tabs{+table, +held, +slots, +marks, +top, +size, +links, +rt, +ops} H.Request.stop{+k}: stop.dead(~X, ~read, ~drive, ~restore, f, g, table, held, slots, marks, top, size, links, rt, ops, k, Tn.Tree.nat.get(~Lo.Slot, slots, k), w)
    case Lo.Tabs{+table, +held, +slots, +marks, +top, +size, +links, +rt, +ops} H.Request.ask{+r}: K.ft(Dies(~X, ~read, ~drive, ~restore, f, g, Lo.Low.does(Lo.Tabs{table, held, slots, marks, top, size, links, rt, ops}, H.Request.ask{r})), no)
    case Lo.Tabs{+table, +held, +slots, +marks, +top, +size, +links, +rt, +ops} H.Request.restore{+k}: K.ft(Dies(~X, ~read, ~drive, ~restore, f, g, Lo.Low.does(Lo.Tabs{table, held, slots, marks, top, size, links, rt, ops}, H.Request.restore{k})), no)

# The same for each thing that low can say
# ----------------------------------------

def CalmD(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, d: Lo.Did) -> Data:
  match d:
    case Lo.Did.bad{}: Unit
    case Lo.Did.say{t, _}: Lost(~X, ~read, ~drive, ~restore, f, g, t)
    case Lo.Did.send{t, _}: Lost(~X, ~read, ~drive, ~restore, f, g, t)

def dies.calm(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +d: Lo.Did, h: Dies(~X, ~read, ~drive, ~restore, f, g, d)) -> CalmD(~X, ~read, ~drive, ~restore, f, g, d):
  match h:
    case Dead.bad{e}:
      %Equal.sym(Lo.Did, d, Lo.Did.bad{}, e) : CalmD(~X, ~read, ~drive, ~restore, f, g, _)
      Unit{}
    case Dead.say{+t, +a, Co.Three{e, _, w}}:
      %Equal.sym(Lo.Did, d, Lo.Did.say{t, a}, e) : CalmD(~X, ~read, ~drive, ~restore, f, g, _)
      w
    case Dead.send{+t, +q, Tuple{e, w}}:
      %Equal.sym(Lo.Did, d, Lo.Did.send{t, q}, e) : CalmD(~X, ~read, ~drive, ~restore, f, g, _)
      w

# LAW: a request
def does.calm(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +t: Lo.Tabs, +q: H.Request, no: {is_loud(q) == False{} : Bool}, w: Lost(~X, ~read, ~drive, ~restore, f, g, t)) -> CalmD(~X, ~read, ~drive, ~restore, f, g, Lo.Low.does(t, q)):
  dies.calm(~X, ~read, ~drive, ~restore, f, g, Lo.Low.does(t, q), does.dead(~X, ~read, ~drive, ~restore, f, g, t, q, no, w))

# The answers of the host
# -----------------------

def CalmN(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, x: Lo.Named) -> Data:
  match x:
    case Lo.Named{t, _}: Lost(~X, ~read, ~drive, ~restore, f, g, t)

def set.calm(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, t: Lo.Tabs, -k: Nat, -s: Lo.Slot, w: Lost(~X, ~read, ~drive, ~restore, f, g, t)) -> Lost(~X, ~read, ~drive, ~restore, f, g, Lo.Tabs.set(t, k, s)):
  match t:
    case Lo.Tabs{_, _, _, _, _, _, _, _, _}: w

def mark.calm(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, t: Lo.Tabs, -k: Nat, -m: Nat, w: Lost(~X, ~read, ~drive, ~restore, f, g, t)) -> Lost(~X, ~read, ~drive, ~restore, f, g, Lo.Tabs.marked(t, k, m)):
  match t:
    case Lo.Tabs{_, _, _, _, _, _, _, _, _}: w

def named.calm(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, x: Lo.Named, -say: H.Range -> H.Answer, w: CalmN(~X, ~read, ~drive, ~restore, f, g, x)) -> CalmD(~X, ~read, ~drive, ~restore, f, g, Lo.Did.named(x, say)):
  match x:
    case Lo.Named{_, _}: w

def issued.calm(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, x: Ct.Issued, -held: Tr.Tree<Maybe<&2, Nat>>, -slots: Tr.Tree<Maybe<&2, Lo.Slot>>, -marks: Tr.Tree<Maybe<&2, Nat>>, -top: Nat, -size: Nat, -links: Ct.Links(), -rt: Ct.Routes(), -ops: List<&2, Nat>, w: Qu.Calm(~X, ~read, ~drive, ~restore, f, g, ops)) ->
  CalmN(~X, ~read, ~drive, ~restore, f, g, Lo.Named.of(x, held, slots, marks, top, size, links, rt, ops)):
  match x:
    case Ct.Issued{_, _}: w

def fresh.calm(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, t: Lo.Tabs, +n: Nat, w: Lost(~X, ~read, ~drive, ~restore, f, g, t)) -> CalmN(~X, ~read, ~drive, ~restore, f, g, Lo.Tabs.fresh(t, n)):
  match t:
    case Lo.Tabs{+table, +held, +slots, +marks, +top, +size, +links, +rt, +ops}:
      issued.calm(~X, ~read, ~drive, ~restore, f, g, Ct.Table.issue(table, None{}, 0n, n), Tn.Tree.nat.add(~Nat, held, Ct.Table.dest(table), top), slots, marks, 1n+top, size, links, rt, ops, w)

def part.calm(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, x: Lo.Named, +head: T.Bytes(), -more: Lo.Tabs -> H.Part -> Lo.Did, w: CalmN(~X, ~read, ~drive, ~restore, f, g, x), ih: @+t: Lo.Tabs -> @+p: H.Part -> Lost(~X, ~read, ~drive, ~restore, f, g, t) -> CalmD(~X, ~read, ~drive, ~restore, f, g, more(t)(p))) -> CalmD(~X, ~read, ~drive, ~restore, f, g, Lo.Low.part(x, head, more)):
  match x:
    case Lo.Named{+t, +r}: ih(t)(H.Part{r, head})(w)

def apart.calm(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, b: Bool, +a: Nat, +n: Nat, +k: Nat, +t: Lo.Tabs, w: Lost(~X, ~read, ~drive, ~restore, f, g, t)) -> CalmN(~X, ~read, ~drive, ~restore, f, g, Lo.Low.apart(b, a, n, k, t)):
  match b:
    case True{}: w
    case False{}: fresh.calm(~X, ~read, ~drive, ~restore, f, g, Lo.Tabs.push(t, [n, a, k, 5n]), n, push.dead(~X, ~read, ~drive, ~restore, f, g, t, Raw.Raw.copy{k, a, n}, {==}, w))

def parts.calm(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, entries: List<&2, Q.Entry>, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +k: Nat, +head: T.Bytes(), +t: Lo.Tabs, +rev: List<&2, H.Part>, w: Lost(~X, ~read, ~drive, ~restore, f, g, t)) -> CalmD(~X, ~read, ~drive, ~restore, f, g, Lo.Low.parts(entries, k, head, t, rev)):
  match entries:
    case Nil{}: w
    case Con{Q.Entry{+a, +n, +h}, +tail}:
      part.calm(~X, ~read, ~drive, ~restore, f, g, Lo.Low.apart(Lo.Low.is_bare(a, n, h), a, n, k, t), h, u => p => Lo.Low.parts(tail, k, head, u, Con{p, rev}), apart.calm(~X, ~read, ~drive, ~restore, f, g, Lo.Low.is_bare(a, n, h), a, n, k, t, w),
        +t => +p => w => parts.calm(~X, ~read, ~drive, ~restore, tail, f, g, k, head, t, Con{p, rev}, w))

def packet.calm(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +k: Nat, p: Maybe<&2, Q.Packet>, +t: Lo.Tabs, w: Lost(~X, ~read, ~drive, ~restore, f, g, t)) -> CalmD(~X, ~read, ~drive, ~restore, f, g, Lo.Low.packet(k, p, t)):
  match p:
    case None{}: Unit{}
    case Some{Q.Packet{+head, +parts}}: parts.calm(~X, ~read, ~drive, ~restore, parts, f, g, k, head, Lo.Tabs.set(t, k, Lo.Slot.idle{}), Nil{}, set.calm(~X, ~read, ~drive, ~restore, f, g, t, k, Lo.Slot.idle{}, w))

def stopped.calm(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, ns: List<&2, Nat>, +t: Lo.Tabs, w: Lost(~X, ~read, ~drive, ~restore, f, g, t)) -> CalmD(~X, ~read, ~drive, ~restore, f, g, Lo.Low.stopped(ns, t)):
  match ns:
    case Nil{}: Unit{}
    case Con{0n, _}: Unit{}
    case Con{1n, Nil{}}: Unit{}
    case Con{1n, Con{+n, Nil{}}}: named.calm(~X, ~read, ~drive, ~restore, f, g, Lo.Tabs.fresh(t, n), r => H.Answer.halt{r}, fresh.calm(~X, ~read, ~drive, ~restore, f, g, t, n, w))
    case Con{1n, Con{_, Con{_, _}}}: Unit{}
    case Con{2n, Nil{}}: w
    case Con{2n, Con{_, _}}: Unit{}
    case Con{3n, Nil{}}: w
    case Con{3n, Con{_, _}}: Unit{}
    case Con{4n, Nil{}}: w
    case Con{4n, Con{_, _}}: Unit{}
    case Con{5n, Nil{}}: w
    case Con{5n, Con{_, _}}: Unit{}
    case Con{6n, Nil{}}: w
    case Con{6n, Con{_, _}}: Unit{}
    case Con{7n, Nil{}}: w
    case Con{7n, Con{_, _}}: Unit{}
    case Con{8n+_, _}: Unit{}

def collected.calm(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +k: Nat, ns: List<&2, Nat>, +t: Lo.Tabs, w: Lost(~X, ~read, ~drive, ~restore, f, g, t)) -> CalmD(~X, ~read, ~drive, ~restore, f, g, Lo.Low.collected(k, ns, t)):
  match ns:
    case Nil{}: stopped.calm(~X, ~read, ~drive, ~restore, f, g, Nil{}, Lo.Tabs.set(t, k, Lo.Slot.ended{}), set.calm(~X, ~read, ~drive, ~restore, f, g, t, k, Lo.Slot.ended{}, w))
    case Con{0n, Nil{}}: stopped.calm(~X, ~read, ~drive, ~restore, f, g, [0n], Lo.Tabs.set(t, k, Lo.Slot.ended{}), set.calm(~X, ~read, ~drive, ~restore, f, g, t, k, Lo.Slot.ended{}, w))
    case Con{0n, Con{_, +bs}}: packet.calm(~X, ~read, ~drive, ~restore, f, g, k, Q.Packet.read(Lo.Numbers.bytes(bs)), t, w)
    case Con{1n, +r}: stopped.calm(~X, ~read, ~drive, ~restore, f, g, Con{1n, r}, Lo.Tabs.set(t, k, Lo.Slot.ended{}), set.calm(~X, ~read, ~drive, ~restore, f, g, t, k, Lo.Slot.ended{}, w))
    case Con{2n, +r}: stopped.calm(~X, ~read, ~drive, ~restore, f, g, Con{2n, r}, Lo.Tabs.set(t, k, Lo.Slot.ended{}), set.calm(~X, ~read, ~drive, ~restore, f, g, t, k, Lo.Slot.ended{}, w))
    case Con{3n, +r}: stopped.calm(~X, ~read, ~drive, ~restore, f, g, Con{3n, r}, Lo.Tabs.set(t, k, Lo.Slot.ended{}), set.calm(~X, ~read, ~drive, ~restore, f, g, t, k, Lo.Slot.ended{}, w))
    case Con{4n, +r}: stopped.calm(~X, ~read, ~drive, ~restore, f, g, Con{4n, r}, Lo.Tabs.set(t, k, Lo.Slot.ended{}), set.calm(~X, ~read, ~drive, ~restore, f, g, t, k, Lo.Slot.ended{}, w))
    case Con{5n, +r}: stopped.calm(~X, ~read, ~drive, ~restore, f, g, Con{5n, r}, Lo.Tabs.set(t, k, Lo.Slot.ended{}), set.calm(~X, ~read, ~drive, ~restore, f, g, t, k, Lo.Slot.ended{}, w))
    case Con{6n, +r}: stopped.calm(~X, ~read, ~drive, ~restore, f, g, Con{6n, r}, Lo.Tabs.set(t, k, Lo.Slot.ended{}), set.calm(~X, ~read, ~drive, ~restore, f, g, t, k, Lo.Slot.ended{}, w))
    case Con{7n, +r}: stopped.calm(~X, ~read, ~drive, ~restore, f, g, Con{7n, r}, Lo.Tabs.set(t, k, Lo.Slot.ended{}), set.calm(~X, ~read, ~drive, ~restore, f, g, t, k, Lo.Slot.ended{}, w))
    case Con{8n, +r}: stopped.calm(~X, ~read, ~drive, ~restore, f, g, Con{8n, r}, Lo.Tabs.set(t, k, Lo.Slot.ended{}), set.calm(~X, ~read, ~drive, ~restore, f, g, t, k, Lo.Slot.ended{}, w))
    case Con{9n, Nil{}}: set.calm(~X, ~read, ~drive, ~restore, f, g, t, k, Lo.Slot.ended{}, w)
    case Con{9n, Con{+a, +r}}: stopped.calm(~X, ~read, ~drive, ~restore, f, g, Con{9n, Con{a, r}}, Lo.Tabs.set(t, k, Lo.Slot.ended{}), set.calm(~X, ~read, ~drive, ~restore, f, g, t, k, Lo.Slot.ended{}, w))
    case Con{10n+(+j), +r}: stopped.calm(~X, ~read, ~drive, ~restore, f, g, Con{10n+j, r}, Lo.Tabs.set(t, k, Lo.Slot.ended{}), set.calm(~X, ~read, ~drive, ~restore, f, g, t, k, Lo.Slot.ended{}, w))

# LAW: what low makes of an answer
def hears.calm(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, q: Lo.Wait, ns: Maybe<&2, List<&2, Nat>>, +t: Lo.Tabs, w: Lost(~X, ~read, ~drive, ~restore, f, g, t)) -> CalmD(~X, ~read, ~drive, ~restore, f, g, Lo.Low.hears(q, ns, t)):
  match q ns:
    case Lo.Wait.start{_} None{}: Unit{}
    case Lo.Wait.choice{_} None{}: Unit{}
    case Lo.Wait.ended{} None{}: Unit{}
    case Lo.Wait.collect{_} None{}: Unit{}
    case Lo.Wait.ask{} None{}: Unit{}
    case Lo.Wait.restore{} None{}: Unit{}
    case Lo.Wait.start{+k} Some{Nil{}}: Unit{}
    case Lo.Wait.start{+k} Some{Con{0n, Nil{}}}: set.calm(~X, ~read, ~drive, ~restore, f, g, t, k, Lo.Slot.gone{}, w)
    case Lo.Wait.start{+k} Some{Con{0n, Con{_, _}}}: Unit{}
    case Lo.Wait.start{+k} Some{Con{1n, Nil{}}}: set.calm(~X, ~read, ~drive, ~restore, f, g, t, k, Lo.Slot.idle{}, w)
    case Lo.Wait.start{+k} Some{Con{1n, Con{_, _}}}: Unit{}
    case Lo.Wait.start{+k} Some{Con{2n+_, _}}: Unit{}
    case Lo.Wait.choice{+k} Some{Nil{}}: Unit{}
    case Lo.Wait.choice{+k} Some{Con{_, Nil{}}}: Unit{}
    case Lo.Wait.choice{+k} Some{Con{_, Con{+m, Nil{}}}}: mark.calm(~X, ~read, ~drive, ~restore, f, g, t, k, m, w)
    case Lo.Wait.choice{+k} Some{Con{_, Con{_, Con{_, _}}}}: Unit{}
    case Lo.Wait.ended{} Some{Nil{}}: Unit{}
    case Lo.Wait.ended{} Some{Con{_, Nil{}}}: w
    case Lo.Wait.ended{} Some{Con{_, Con{_, _}}}: Unit{}
    case Lo.Wait.collect{+k} Some{+ns}: collected.calm(~X, ~read, ~drive, ~restore, f, g, k, ns, t, w)
    case Lo.Wait.ask{} Some{Nil{}}: Unit{}
    case Lo.Wait.ask{} Some{Con{0n, Nil{}}}: w
    case Lo.Wait.ask{} Some{Con{0n, Con{_, _}}}: Unit{}
    case Lo.Wait.ask{} Some{Con{1n, Nil{}}}: Unit{}
    case Lo.Wait.ask{} Some{Con{1n, Con{+n, Nil{}}}}: named.calm(~X, ~read, ~drive, ~restore, f, g, Lo.Tabs.fresh(t, n), r => H.Answer.region{r}, fresh.calm(~X, ~read, ~drive, ~restore, f, g, t, n, w))
    case Lo.Wait.ask{} Some{Con{1n, Con{_, Con{_, _}}}}: Unit{}
    case Lo.Wait.ask{} Some{Con{2n+_, _}}: Unit{}
    case Lo.Wait.restore{} Some{Nil{}}: stopped.calm(~X, ~read, ~drive, ~restore, f, g, Nil{}, t, w)
    case Lo.Wait.restore{} Some{Con{0n, +r}}: stopped.calm(~X, ~read, ~drive, ~restore, f, g, Con{0n, r}, t, w)
    case Lo.Wait.restore{} Some{Con{1n, +r}}: stopped.calm(~X, ~read, ~drive, ~restore, f, g, Con{1n, r}, t, w)
    case Lo.Wait.restore{} Some{Con{2n, +r}}: stopped.calm(~X, ~read, ~drive, ~restore, f, g, Con{2n, r}, t, w)
    case Lo.Wait.restore{} Some{Con{3n, +r}}: stopped.calm(~X, ~read, ~drive, ~restore, f, g, Con{3n, r}, t, w)
    case Lo.Wait.restore{} Some{Con{4n, +r}}: stopped.calm(~X, ~read, ~drive, ~restore, f, g, Con{4n, r}, t, w)
    case Lo.Wait.restore{} Some{Con{5n, +r}}: stopped.calm(~X, ~read, ~drive, ~restore, f, g, Con{5n, r}, t, w)
    case Lo.Wait.restore{} Some{Con{6n, +r}}: stopped.calm(~X, ~read, ~drive, ~restore, f, g, Con{6n, r}, t, w)
    case Lo.Wait.restore{} Some{Con{7n, +r}}: stopped.calm(~X, ~read, ~drive, ~restore, f, g, Con{7n, r}, t, w)
    case Lo.Wait.restore{} Some{Con{8n, Nil{}}}: w
    case Lo.Wait.restore{} Some{Con{8n, Con{+a, +r}}}: stopped.calm(~X, ~read, ~drive, ~restore, f, g, Con{8n, Con{a, r}}, t, w)
    case Lo.Wait.restore{} Some{Con{9n+(+j), +r}}: stopped.calm(~X, ~read, ~drive, ~restore, f, g, Con{9n+j, r}, t, w)
