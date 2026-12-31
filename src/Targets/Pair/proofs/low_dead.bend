# After an operation without a meaning
# ====================================
# The loop has stopped. Low goes on until its next message, whatever its tables are, and the raw host stops there.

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
import ./low_named.bend as Na
import ./low_step.bend as Ste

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

type Dead<-K: Data, -Bad: Data, -P: @-t: K -> @-a: H.Answer -> Data, -Q: @-t: K -> @-w: Lo.Wait -> Data> is Data:
  Dead.bad{e: Bad}
  Dead.say{t: K, a: H.Answer, h: P(t)(a)}
  Dead.send{t: K, w: Lo.Wait, h: Q(t)(w)}

def Lost(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +t: Lo.Tabs) -> Data:
  Co.Waits(~X, ~read, ~drive, ~restore, f, g, Co.Tabs.ops(t), None{})

def Dies(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +d: Lo.Did) -> Data:
  Dead<Lo.Tabs, {d == Lo.Did.bad{} : Lo.Did}, t => a => Co.Three<{d == Lo.Did.say{t, a} : Lo.Did}, {plain(a) == True{} : Bool}, Lost(~X, ~read, ~drive, ~restore, f, g, t)>,
    t => w => K.P2({d == Lo.Did.send{t, w} : Lo.Did}, Lost(~X, ~read, ~drive, ~restore, f, g, t))>


# one operation goes out
def sends(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +table: Ct.Table, +held: Tr.Tree<Maybe<&2, Nat>>, +slots: Tr.Tree<Maybe<&2, Lo.Slot>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +size: Nat, +links: Ct.Links(), +rt: Ct.Routes(), +ops: List<&2, Nat>, +o: Raw.Raw, +wait: Lo.Wait, w: Co.Waits(~X, ~read, ~drive, ~restore, f, g, ops, None{})) -> Dies(~X, ~read, ~drive, ~restore, f, g, Lo.Did.send{Lo.Tabs{table, held, slots, marks, top, size, links, rt, K.rev(Nat, Op.code(o), ops)}, wait}):
  Dead.send{Lo.Tabs{table, held, slots, marks, top, size, links, rt, K.rev(Nat, Op.code(o), ops)}, wait, ({==}, Wa.waits.one(~X, ~read, ~drive, ~restore, f, g, ops, None{}, o, w))}

def initial.dead(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +table: Ct.Table, +held: Tr.Tree<Maybe<&2, Nat>>, +slots: Tr.Tree<Maybe<&2, Lo.Slot>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +size: Nat, +links: Ct.Links(), +rt: Ct.Routes(), +ops: List<&2, Nat>, w: Co.Waits(~X, ~read, ~drive, ~restore, f, g, ops, None{})) -> Dies(~X, ~read, ~drive, ~restore, f, g, Lo.Low.does(Lo.Tabs{table, held, slots, marks, top, size, links, rt, ops}, H.Request.initial{})):
  +iss = Ct.Table.issue(table, None{}, 0n, size)
  +held2 = Tn.Tree.nat.add(~Nat, held, Ct.Table.dest(table), 0n)
  %Equal.sym(Lo.Named, Lo.Named.of(iss, held2, slots, marks, top, size, links, rt, ops), Lo.Named{Lo.Tabs{Na.Issued.table(iss), held2, slots, marks, top, size, links, rt, ops}, Na.Issued.site(iss)}, Na.named.issued(iss, held2, slots, marks, top, size, links, rt, ops)) :
    Dies(~X, ~read, ~drive, ~restore, f, g, Lo.Did.named(_, r => H.Answer.region{r}))
  Dead.say{Lo.Tabs{Na.Issued.table(iss), held2, slots, marks, top, size, links, rt, ops}, H.Answer.region{Na.Issued.site(iss)}, Co.Three{{==}, {==}, w}}

def links.dead(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +table: Ct.Table, +held: Tr.Tree<Maybe<&2, Nat>>, +slots: Tr.Tree<Maybe<&2, Lo.Slot>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +size: Nat, +links: Ct.Links(), +rt: Ct.Routes(), +ops: List<&2, Nat>, l: Maybe<&2, Ct.Link>, w: Co.Waits(~X, ~read, ~drive, ~restore, f, g, ops, None{})) -> Dies(~X, ~read, ~drive, ~restore, f, g, Lo.Low.reach(l, Lo.Tabs{table, held, slots, marks, top, size, links, rt, ops})):
  match l:
    case None{}: Dead.bad{{==}}
    case Some{Ct.Link{_, _, +reach}}: Dead.say{Lo.Tabs{table, held, slots, marks, top, size, links, rt, ops}, H.Answer.links{reach}, Co.Three{{==}, {==}, w}}

def decision.dead(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +table: Ct.Table, +held: Tr.Tree<Maybe<&2, Nat>>, +slots: Tr.Tree<Maybe<&2, Lo.Slot>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +size: Nat, +links: Ct.Links(), +rt: Ct.Routes(), +ops: List<&2, Nat>, +k: Nat, d: H.Decision, l: Maybe<&2, Ct.Link>, w: Co.Waits(~X, ~read, ~drive, ~restore, f, g, ops, None{})) -> Dies(~X, ~read, ~drive, ~restore, f, g, Lo.Low.decides(k, l, d, Lo.Tabs{table, held, slots, marks, top, size, links, rt, ops})):
  match d l:
    case H.Decision.choice{} None{}: Dead.bad{{==}}
    case H.Decision.order{} None{}: Dead.bad{{==}}
    case H.Decision.wait{} None{}: Dead.bad{{==}}
    case H.Decision.choice{} Some{Ct.Link{_, +b, _}}: sends(~X, ~read, ~drive, ~restore, f, g, table, held, slots, marks, top, size, links, rt, ops, Raw.Raw.offer{b}, Lo.Wait.choice{k}, w)
    case H.Decision.order{} Some{Ct.Link{_, +b, _}}: sends(~X, ~read, ~drive, ~restore, f, g, table, held, slots, marks, top, size, links, rt, ops, Raw.Raw.ended{b}, Lo.Wait.ended{}, w)
    case H.Decision.wait{} Some{Ct.Link{+a, +b, _}}: sends(~X, ~read, ~drive, ~restore, f, g, table, held, slots, marks, top, size, links, rt, ops, Raw.Raw.until{b, a, Lo.Tabs.mark(Lo.Tabs{table, held, slots, marks, top, size, links, rt, ops}, k)}, Lo.Wait.ended{}, w)

def start.dead(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +table: Ct.Table, +held: Tr.Tree<Maybe<&2, Nat>>, +slots: Tr.Tree<Maybe<&2, Lo.Slot>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +size: Nat, +links: Ct.Links(), +rt: Ct.Routes(), +ops: List<&2, Nat>, +k: Nat, s: Maybe<&2, Lo.Slot>, w: Co.Waits(~X, ~read, ~drive, ~restore, f, g, ops, None{})) -> Dies(~X, ~read, ~drive, ~restore, f, g, Lo.Low.starts(k, s, Lo.Tabs{table, held, slots, marks, top, size, links, rt, ops})):
  match s:
    case None{}: sends(~X, ~read, ~drive, ~restore, f, g, table, held, slots, marks, top, size, links, rt, ops, Raw.Raw.open{k}, Lo.Wait.start{k}, w)
    case Some{_}: Dead.bad{{==}}

def collect.dead(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +table: Ct.Table, +held: Tr.Tree<Maybe<&2, Nat>>, +slots: Tr.Tree<Maybe<&2, Lo.Slot>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +size: Nat, +links: Ct.Links(), +rt: Ct.Routes(), +ops: List<&2, Nat>, +k: Nat, s: Maybe<&2, Lo.Slot>, w: Co.Waits(~X, ~read, ~drive, ~restore, f, g, ops, None{})) -> Dies(~X, ~read, ~drive, ~restore, f, g, Lo.Low.collects(k, s, Lo.Tabs{table, held, slots, marks, top, size, links, rt, ops})):
  match s:
    case None{}: Dead.bad{{==}}
    case Some{Lo.Slot.runs{}}: sends(~X, ~read, ~drive, ~restore, f, g, table, held, slots, marks, top, size, links, rt, ops, Raw.Raw.wait{k}, Lo.Wait.collect{k}, w)
    case Some{Lo.Slot.idle{}}: Dead.bad{{==}}
    case Some{Lo.Slot.ended{}}: Dead.bad{{==}}
    case Some{Lo.Slot.gone{}}: Dead.bad{{==}}

def closes(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +table: Ct.Table, +held: Tr.Tree<Maybe<&2, Nat>>, +slots: Tr.Tree<Maybe<&2, Lo.Slot>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +size: Nat, +links: Ct.Links(), +rt: Ct.Routes(), +ops: List<&2, Nat>, +k: Nat, w: Co.Waits(~X, ~read, ~drive, ~restore, f, g, ops, None{})) -> Dies(~X, ~read, ~drive, ~restore, f, g, Lo.Did.say{Lo.Tabs.set(Lo.Tabs.push(Lo.Tabs{table, held, slots, marks, top, size, links, rt, ops}, [k, 7n]), k, Lo.Slot.gone{}), H.Answer.ok{}}):
  Dead.say{Lo.Tabs{table, held, Tn.Tree.nat.add(~Lo.Slot, slots, k, Lo.Slot.gone{}), marks, top, size, links, rt, K.rev(Nat, Op.code(Raw.Raw.close{k}), ops)}, H.Answer.ok{}, Co.Three{{==}, {==}, Wa.waits.one(~X, ~read, ~drive, ~restore, f, g, ops, None{}, Raw.Raw.close{k}, w)}}

def stop.dead(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +table: Ct.Table, +held: Tr.Tree<Maybe<&2, Nat>>, +slots: Tr.Tree<Maybe<&2, Lo.Slot>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +size: Nat, +links: Ct.Links(), +rt: Ct.Routes(), +ops: List<&2, Nat>, +k: Nat, s: Maybe<&2, Lo.Slot>, w: Co.Waits(~X, ~read, ~drive, ~restore, f, g, ops, None{})) -> Dies(~X, ~read, ~drive, ~restore, f, g, Lo.Low.stops(k, s, Lo.Tabs{table, held, slots, marks, top, size, links, rt, ops})):
  match s:
    case None{}: Dead.bad{{==}}
    case Some{Lo.Slot.runs{}}: Dead.bad{{==}}
    case Some{Lo.Slot.idle{}}: closes(~X, ~read, ~drive, ~restore, f, g, table, held, slots, marks, top, size, links, rt, ops, k, w)
    case Some{Lo.Slot.ended{}}: closes(~X, ~read, ~drive, ~restore, f, g, table, held, slots, marks, top, size, links, rt, ops, k, w)
    case Some{Lo.Slot.gone{}}: Dead.say{Lo.Tabs{table, held, slots, marks, top, size, links, rt, ops}, H.Answer.ok{}, Co.Three{{==}, {==}, w}}

def ask.dead(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +table: Ct.Table, +held: Tr.Tree<Maybe<&2, Nat>>, +slots: Tr.Tree<Maybe<&2, Lo.Slot>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +size: Nat, +links: Ct.Links(), +rt: Ct.Routes(), +ops: List<&2, Nat>, s: Maybe<&2, Lo.Spot>, w: Co.Waits(~X, ~read, ~drive, ~restore, f, g, ops, None{})) -> Dies(~X, ~read, ~drive, ~restore, f, g, Lo.Low.asks(s, Lo.Tabs{table, held, slots, marks, top, size, links, rt, ops})):
  match s:
    case None{}: Dead.bad{{==}}
    case Some{Lo.Spot{+h, +n}}: sends(~X, ~read, ~drive, ~restore, f, g, table, held, slots, marks, top, size, links, rt, ops, Raw.Raw.ask{h, 0n, n}, Lo.Wait.ask{}, w)

def restore.dead(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +table: Ct.Table, +held: Tr.Tree<Maybe<&2, Nat>>, +slots: Tr.Tree<Maybe<&2, Lo.Slot>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +size: Nat, +links: Ct.Links(), +rt: Ct.Routes(), +ops: List<&2, Nat>, k: Nat, w: Co.Waits(~X, ~read, ~drive, ~restore, f, g, ops, None{})) -> Dies(~X, ~read, ~drive, ~restore, f, g, Lo.Low.does(Lo.Tabs{table, held, slots, marks, top, size, links, rt, ops}, H.Request.restore{k})):
  match k:
    case 0n: sends(~X, ~read, ~drive, ~restore, f, g, table, held, slots, marks, top, size, links, rt, ops, Raw.Raw.replay{}, Lo.Wait.restore{}, w)
    case 1n+_: Dead.bad{{==}}

# The input
# ---------

type Rest<-K: Data, -Bad: Data, -P: @-t: K -> Data> is Data:
  Rest.bad{e: Bad}
  Rest.here{t: K, h: P(t)}

def Rests(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +t: Maybe<&2, Lo.Tabs>) -> Data:
  Rest<Lo.Tabs, {t == None{} : Maybe<&2, Lo.Tabs>}, u => K.P2({t == Some{u} : Maybe<&2, Lo.Tabs>}, Lost(~X, ~read, ~drive, ~restore, f, g, u))>

def push.dead(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, t: Lo.Tabs, +o: Raw.Raw, w: Lost(~X, ~read, ~drive, ~restore, f, g, t)) -> Lost(~X, ~read, ~drive, ~restore, f, g, Lo.Tabs.push(t, K.rev(Nat, Op.code(o), Nil{}))):
  match t:
    case Lo.Tabs{_, _, _, _, _, _, _, _, +ops}:
      %Equal.sym(List<&2, Nat>, List.append(&2, Nat, K.rev(Nat, Op.code(o), Nil{}), ops), K.rev(Nat, Op.code(o), ops), K.rev.app(Nat, Op.code(o), Nil{}, ops)) : Co.Waits(~X, ~read, ~drive, ~restore, f, g, _, None{})
      Wa.waits.one(~X, ~read, ~drive, ~restore, f, g, ops, None{}, o, w)

def copy.dead(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, s: Maybe<&2, Lo.Spot>, +tail: H.Input, +t: Lo.Tabs, w: Lost(~X, ~read, ~drive, ~restore, f, g, t), ih: @+t: Lo.Tabs -> Lost(~X, ~read, ~drive, ~restore, f, g, t) -> Rests(~X, ~read, ~drive, ~restore, f, g, Lo.Tabs.input(tail, t))) ->
  Rests(~X, ~read, ~drive, ~restore, f, g, Maybe.bind(&2, Lo.Spot, Lo.Tabs, s, z => Lo.Tabs.part(z, t, u => Lo.Tabs.input(tail, u)))):
  match s:
    case None{}: Rest.bad{{==}}
    case Some{Lo.Spot{+h, +n}}: ih(Lo.Tabs.push(t, [n, 0n, h, 2n]))(push.dead(~X, ~read, ~drive, ~restore, f, g, t, Raw.Raw.part{h, 0n, n}, w))

def input.dead(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, inp: H.Input, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +t: Lo.Tabs, w: Lost(~X, ~read, ~drive, ~restore, f, g, t)) -> Rests(~X, ~read, ~drive, ~restore, f, g, Lo.Tabs.input(inp, t)):
  match inp:
    case H.Input.end{}: Rest.here{t, ({==}, w)}
    case H.Input.byte{+b, tail}: input.dead(~X, ~read, ~drive, ~restore, tail, f, g, Lo.Tabs.push(t, [Word.to_nat(8n, b), 1n]), push.dead(~X, ~read, ~drive, ~restore, f, g, t, Raw.Raw.byte{Word.to_nat(8n, b)}, w))
    case H.Input.copy{+r, +tail}: copy.dead(~X, ~read, ~drive, ~restore, f, g, Lo.Tabs.spot(t, r), tail, t, w, +t => w => input.dead(~X, ~read, ~drive, ~restore, tail, f, g, t, w))
    case H.Input.bind{_, _}: Rest.bad{{==}}

# The change
# ----------

def changed.dead(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +table: Ct.Table, +held: Tr.Tree<Maybe<&2, Nat>>, +slots: Tr.Tree<Maybe<&2, Lo.Slot>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +size: Nat, +links: Ct.Links(), +rt: Ct.Routes(), +ops: List<&2, Nat>, c: Maybe<&2, Ct.Changed>, w: Co.Waits(~X, ~read, ~drive, ~restore, f, g, ops, None{})) -> Dies(~X, ~read, ~drive, ~restore, f, g, Lo.Did.of(Lo.Tabs.changed(Lo.Tabs{table, held, slots, marks, top, size, links, rt, ops}, c), H.Answer.ok{})):
  match c:
    case None{}: Dead.bad{{==}}
    case Some{Ct.Changed{+t, +zs}}:
      Dead.say{Lo.Tabs.release(zs, held, t, slots, marks, top, size, links, rt, ops), H.Answer.ok{}, Co.Three{{==}, {==}, Ste.release.dead(~X, ~read, ~drive, ~restore, zs, f, g, held, t, slots, marks, top, size, links, rt, ops, w)}}

def ran.some(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +k: Nat, +drops: List<&2, H.Range>, t: Lo.Tabs, w: Lost(~X, ~read, ~drive, ~restore, f, g, t)) -> Dies(~X, ~read, ~drive, ~restore, f, g, Lo.Low.ran(k, drops, Some{t})):
  match t:
    case Lo.Tabs{+table, +held, +slots, +marks, +top, +size, +links, +rt, +ops}:
      changed.dead(~X, ~read, ~drive, ~restore, f, g, table, held, Tn.Tree.nat.add(~Lo.Slot, slots, k, Lo.Slot.runs{}), marks, top, size, links, rt, K.rev(Nat, Op.code(Raw.Raw.run{k}), ops), Ct.Table.change(table, H.Change{Nil{}, drops}),
        Wa.waits.one(~X, ~read, ~drive, ~restore, f, g, ops, None{}, Raw.Raw.run{k}, w))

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

def step.dead(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +table: Ct.Table, +held: Tr.Tree<Maybe<&2, Nat>>, +slots: Tr.Tree<Maybe<&2, Lo.Slot>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +size: Nat, +links: Ct.Links(), +rt: Ct.Routes(), +ops: List<&2, Nat>, +k: Nat, +keep: List<&2, H.Range>, +drops: List<&2, H.Range>, +inp: H.Input, s: Maybe<&2, Lo.Slot>, w: Co.Waits(~X, ~read, ~drive, ~restore, f, g, ops, None{})) -> Dies(~X, ~read, ~drive, ~restore, f, g, Lo.Low.runs(k, s, keep, drops, inp, Lo.Tabs{table, held, slots, marks, top, size, links, rt, ops})):
  match s:
    case None{}: Dead.bad{{==}}
    case Some{Lo.Slot.runs{}}: Dead.bad{{==}}
    case Some{Lo.Slot.ended{}}: Dead.bad{{==}}
    case Some{Lo.Slot.gone{}}: Dead.bad{{==}}
    case Some{Lo.Slot.idle{}}: idle.dead(~X, ~read, ~drive, ~restore, f, g, k, drops, Ct.Table.keep(keep, table), Lo.Tabs.input(inp, Lo.Tabs{table, held, slots, marks, top, size, links, rt, ops}), input.dead(~X, ~read, ~drive, ~restore, inp, f, g, Lo.Tabs{table, held, slots, marks, top, size, links, rt, ops}, w))

# LAW: a request from then on
def does.dead(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, t: Lo.Tabs, q: H.Request, w: Lost(~X, ~read, ~drive, ~restore, f, g, t)) -> Dies(~X, ~read, ~drive, ~restore, f, g, Lo.Low.does(t, q)):
  match t q:
    case Lo.Tabs{+table, +held, +slots, +marks, +top, +size, +links, +rt, +ops} H.Request.initial{}: initial.dead(~X, ~read, ~drive, ~restore, f, g, table, held, slots, marks, top, size, links, rt, ops, w)
    case Lo.Tabs{+table, +held, +slots, +marks, +top, +size, +links, +rt, +ops} H.Request.links{+k}: links.dead(~X, ~read, ~drive, ~restore, f, g, table, held, slots, marks, top, size, links, rt, ops, Tn.Tree.nat.get(~Ct.Link, links, k), w)
    case Lo.Tabs{+table, +held, +slots, +marks, +top, +size, +links, +rt, +ops} H.Request.decision{+k, d}: decision.dead(~X, ~read, ~drive, ~restore, f, g, table, held, slots, marks, top, size, links, rt, ops, k, d, Tn.Tree.nat.get(~Ct.Link, links, k), w)
    case Lo.Tabs{+table, +held, +slots, +marks, +top, +size, +links, +rt, +ops} H.Request.start{+k}: start.dead(~X, ~read, ~drive, ~restore, f, g, table, held, slots, marks, top, size, links, rt, ops, k, Tn.Tree.nat.get(~Lo.Slot, slots, k), w)
    case Lo.Tabs{+table, +held, +slots, +marks, +top, +size, +links, +rt, +ops} H.Request.step{+k, H.Change{+keep, +drops}, +inp}: step.dead(~X, ~read, ~drive, ~restore, f, g, table, held, slots, marks, top, size, links, rt, ops, k, keep, drops, inp, Tn.Tree.nat.get(~Lo.Slot, slots, k), w)
    case Lo.Tabs{+table, +held, +slots, +marks, +top, +size, +links, +rt, +ops} H.Request.collect{+k}: collect.dead(~X, ~read, ~drive, ~restore, f, g, table, held, slots, marks, top, size, links, rt, ops, k, Tn.Tree.nat.get(~Lo.Slot, slots, k), w)
    case Lo.Tabs{+table, +held, +slots, +marks, +top, +size, +links, +rt, +ops} H.Request.change{+c}: changed.dead(~X, ~read, ~drive, ~restore, f, g, table, held, slots, marks, top, size, links, rt, ops, Ct.Table.change(table, c), w)
    case Lo.Tabs{+table, +held, +slots, +marks, +top, +size, +links, +rt, +ops} H.Request.stop{+k}: stop.dead(~X, ~read, ~drive, ~restore, f, g, table, held, slots, marks, top, size, links, rt, ops, k, Tn.Tree.nat.get(~Lo.Slot, slots, k), w)
    case Lo.Tabs{+table, +held, +slots, +marks, +top, +size, +links, +rt, +ops} H.Request.ask{+r}: ask.dead(~X, ~read, ~drive, ~restore, f, g, table, held, slots, marks, top, size, links, rt, ops, Lo.Tabs.spot(Lo.Tabs{table, held, slots, marks, top, size, links, rt, ops}, r), w)
    case Lo.Tabs{+table, +held, +slots, +marks, +top, +size, +links, +rt, +ops} H.Request.restore{k}: restore.dead(~X, ~read, ~drive, ~restore, f, g, table, held, slots, marks, top, size, links, rt, ops, k, w)
