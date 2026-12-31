# A slot that stops
# =================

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
import ./low_fine.bend as Fi
import ./low_waits.bend as Wa
import ./low_slots.bend as Sl


def port.free(~X: Data, c: Maybe<&2, Co.Cell<X>>, +k: Nat) -> {H.Port.has(Maybe.map(&2, Co.Cell<X>, H.Port, z => Co.Cell.port(~X, z), c), k) == False{} : Bool}:
  match c:
    case None{}: {==}
    case Some{Co.Cell.idle{_}}: {==}
    case Some{Co.Cell.runs{_, _}}: {==}
    case Some{Co.Cell.ended{_}}: {==}
    case Some{Co.Cell.gone{_}}: {==}

# LAW: no input is a view, so no slot is read by another one
def ports.free(~X: Data, cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +k: Nat) -> {H.Ports.has(Co.ports.of(~X, cs), k) == False{} : Bool}:
  match cs:
    case Tr.Tree.none{}: {==}
    case Tr.Tree.node{+c, +l, +r}:
      +p = H.Port.has(Maybe.map(&2, Co.Cell<X>, H.Port, z => Co.Cell.port(~X, z), c), k)
      %Equal.sym(Bool, p, False{}, port.free(~X, c, k)) : {(_ || H.Ports.has(Co.ports.of(~X, l), k) || H.Ports.has(Co.ports.of(~X, r), k)) == False{} : Bool}
      %Equal.sym(Bool, H.Ports.has(Co.ports.of(~X, l), k), False{}, ports.free(~X, l, k)) : {(_ || H.Ports.has(Co.ports.of(~X, r), k)) == False{} : Bool}
      ports.free(~X, r, k)

def port.at(~X: Data, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +k: Nat, +v: Co.Cell<X>, e: {Tn.Tree.nat.get(~Co.Cell<X>, cs, k) == Some{v} : Maybe<&2, Co.Cell<X>>}) -> {Tn.Tree.nat.get(~H.Port, Co.ports.of(~X, cs), k) == Some{Co.Cell.port(~X, v)} : Maybe<&2, H.Port>}:
  Equal.trans(Maybe<&2, H.Port>, Tn.Tree.nat.get(~H.Port, Co.ports.of(~X, cs), k), Maybe.map(&2, Co.Cell<X>, H.Port, z => Co.Cell.port(~X, z), Tn.Tree.nat.get(~Co.Cell<X>, cs, k)), Some{Co.Cell.port(~X, v)},
    Tm.get.is(~Co.Cell<X>, ~H.Port, ~Co.Cell.port(~X), cs, k), Equal.cong(Maybe<&2, Co.Cell<X>>, Maybe<&2, H.Port>, z => Maybe.map(&2, Co.Cell<X>, H.Port, y => Co.Cell.port(~X, y), z), Tn.Tree.nat.get(~Co.Cell<X>, cs, k), Some{v}, e))

# a slot with the same port as before
def ports.same(~X: Data, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +k: Nat, +w: Co.Cell<X>, e: {Tn.Tree.nat.get(~H.Port, Co.ports.of(~X, cs), k) == Some{Co.Cell.port(~X, w)} : Maybe<&2, H.Port>}) -> {Co.ports.of(~X, cs) == Co.ports.of(~X, Tn.Tree.nat.add(~Co.Cell<X>, cs, k, w)) : H.Ports()}:
  Equal.trans(H.Ports(), Co.ports.of(~X, cs), Tn.Tree.nat.add(~H.Port, Co.ports.of(~X, cs), k, Co.Cell.port(~X, w)), Co.ports.of(~X, Tn.Tree.nat.add(~Co.Cell<X>, cs, k, w)),
    Equal.sym(H.Ports(), Tn.Tree.nat.add(~H.Port, Co.ports.of(~X, cs), k, Co.Cell.port(~X, w)), Co.ports.of(~X, cs), Tm.add.same(~H.Port, Co.ports.of(~X, cs), k, Co.Cell.port(~X, w), e)), Sl.ports.turned(~X, cs, k, w))

def freed.is(~X: Data, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +k: Nat) ->
  {Bool.pick(H.Response<H.Host<Bi.E(~X), X>>, H.Ports.has(Co.ports.of(~X, cs), k), H.Host.bad(~Bi.E(~X), ~X, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})), H.Response{H.Host{Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Co.ports.of(~X, cs), Tn.Tree.nat.set(~Maybe<&2, H.Actor<X>>, ~None{}, as, k, None{})}, H.Answer.ok{}}) == H.Response{H.Host{Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Co.ports.of(~X, cs), Tn.Tree.nat.set(~Maybe<&2, H.Actor<X>>, ~None{}, as, k, None{})}, H.Answer.ok{}} : H.Response<H.Host<Bi.E(~X), X>>}:
  Equal.cong(Bool, H.Response<H.Host<Bi.E(~X), X>>, z => Bool.pick(H.Response<H.Host<Bi.E(~X), X>>, z, H.Host.bad(~Bi.E(~X), ~X, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})), H.Response{H.Host{Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Co.ports.of(~X, cs), Tn.Tree.nat.set(~Maybe<&2, H.Actor<X>>, ~None{}, as, k, None{})}, H.Answer.ok{}}), H.Ports.has(Co.ports.of(~X, cs), k), False{}, ports.free(~X, cs, k))

def closed.is(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +k: Nat, +s: Raw.Raw.Slot<X>, es: {Tn.Tree.nat.get(~Raw.Raw.Slot<X>, ss, k) == Some{s} : Maybe<&2, Raw.Raw.Slot<X>>}) -> {Co.One(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Raw.Raw.close{k}) == Some{Co.raw.of(X, Sl.turned(~X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, k, Co.Cell.gone{True{}}, Fi.Edit.put{None{}}, Fi.Edit.put{Some{Raw.Raw.Slot.over{}}}))} : Maybe<&2, Raw.Raw.Host<X>>}:
  %Equal.sym(Maybe<&2, Raw.Raw.Slot<X>>, Tn.Tree.nat.get(~Raw.Raw.Slot<X>, ss, k), Some{s}, es) : {Raw.Raw.closed(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), k, _) == Some{Co.raw.of(X, Sl.turned(~X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, k, Co.Cell.gone{True{}}, Fi.Edit.put{None{}}, Fi.Edit.put{Some{Raw.Raw.Slot.over{}}}))} : Maybe<&2, Raw.Raw.Host<X>>}
  {==}

def Stops(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +k: Nat, d: Lo.Did) -> Data:
  Co.Does(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, d, Bool.pick(H.Response<H.Host<Bi.E(~X), X>>, H.Ports.has(Co.ports.of(~X, cs), k), H.Host.bad(~Bi.E(~X), ~X, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})), H.Response{H.Host{Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Co.ports.of(~X, cs), Tn.Tree.nat.set(~Maybe<&2, H.Actor<X>>, ~None{}, as, k, None{})}, H.Answer.ok{}}))

# a machine that is there goes
def stop.live(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +k: Nat, +s: Raw.Raw.Slot<X>, es: {Tn.Tree.nat.get(~Raw.Raw.Slot<X>, ss, k) == Some{s} : Maybe<&2, Raw.Raw.Slot<X>>}, +ep: {Tn.Tree.nat.get(~H.Port, Co.ports.of(~X, cs), k) == Some{H.Port.idle{0n}} : Maybe<&2, H.Port>}, +ok: Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), +w: Co.Waits(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, ops, Some{Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})})) ->
  Stops(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, k, Lo.Did.say{Lo.Tabs.set(Lo.Tabs.push(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops), [k, 7n]), k, Lo.Slot.gone{}), H.Answer.ok{}}):
  +new = Sl.turned(~X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, k, Co.Cell.gone{True{}}, Fi.Edit.put{None{}}, Fi.Edit.put{Some{Raw.Raw.Slot.over{}}})
  +nops = K.rev(Nat, Op.code(Raw.Raw.close{k}), ops)
  Co.Case2.now{Co.Case.say{Co.Said{new, nops, H.Answer.ok{}, Co.Four{
    Equal.cong(Lo.Tabs, Lo.Did, z => Lo.Did.say{z, H.Answer.ok{}}, Lo.Tabs.set(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, nops), k, Lo.Slot.gone{}), Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, new, nops),
      Sl.tabs.turned(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, nops, k, Co.Cell.gone{True{}}, Fi.Edit.put{None{}}, Fi.Edit.put{Some{Raw.Raw.Slot.over{}}})),
    Equal.trans(H.Response<H.Host<Bi.E(~X), X>>, Bool.pick(H.Response<H.Host<Bi.E(~X), X>>, H.Ports.has(Co.ports.of(~X, cs), k), H.Host.bad(~Bi.E(~X), ~X, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})), H.Response{H.Host{Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Co.ports.of(~X, cs), Tn.Tree.nat.set(~Maybe<&2, H.Actor<X>>, ~None{}, as, k, None{})}, H.Answer.ok{}}), H.Response{H.Host{Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Co.ports.of(~X, cs), Tn.Tree.nat.set(~Maybe<&2, H.Actor<X>>, ~None{}, as, k, None{})}, H.Answer.ok{}}, H.Response{Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, new), H.Answer.ok{}},
      freed.is(~X, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, k), Equal.cong(H.Ports(), H.Response<H.Host<Bi.E(~X), X>>, z => H.Response{H.Host{Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), z, Tn.Tree.nat.set(~Maybe<&2, H.Actor<X>>, ~None{}, as, k, None{})}, H.Answer.ok{}}, Co.ports.of(~X, cs), Co.ports.of(~X, Tn.Tree.nat.add(~Co.Cell<X>, cs, k, Co.Cell.gone{True{}})), ports.same(~X, cs, k, Co.Cell.gone{True{}}, ep))),
    Sl.ok.turned(~X, Co.Fix{roles, x, i, rs, ls}, table, ps, hs, cs, as, ss, marks, top, asked, row, k, Co.Cell.gone{True{}}, Fi.Edit.put{None{}}, Fi.Edit.put{Some{Raw.Raw.Slot.over{}}}, (Tp.nat.same(~Maybe<&2, H.Actor<X>>, ~None{}, as, k, None{}), Tp.get.same(~Raw.Raw.Slot<X>, ss, k, Raw.Raw.Slot.over{})), ok),
    Wa.waits.to(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, ops, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Raw.Raw.close{k}, Some{Co.raw.of(X, new)}, closed.is(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, k, s, es), w)}}}}

# the loop stops a slot again
def again.ok(~X: Data, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +k: Nat, +b: Bool, +ec: {Tn.Tree.nat.get(~Co.Cell<X>, cs, k) == Some{Co.Cell.gone{b}} : Maybe<&2, Co.Cell<X>>}, +ok: Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})) -> Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, Tn.Tree.nat.set(~Maybe<&2, H.Actor<X>>, ~None{}, as, k, None{}), ss, marks, top, asked, row}):
  +both = Sl.cell.known(~X, Co.Fix{roles, x, i, rs, ls}, table, ps, hs, cs, as, ss, marks, top, asked, row, k, Co.Cell.gone{b}, ec, ok)
  %Tm.add.same(~Co.Cell<X>, cs, k, Co.Cell.gone{b}, ec) : Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, _, Tn.Tree.nat.set(~Maybe<&2, H.Actor<X>>, ~None{}, as, k, None{}), ss, marks, top, asked, row})
  Sl.ok.turned(~X, Co.Fix{roles, x, i, rs, ls}, table, ps, hs, cs, as, ss, marks, top, asked, row, k, Co.Cell.gone{b}, Fi.Edit.put{None{}}, Fi.Edit.same{}, (Tp.nat.same(~Maybe<&2, H.Actor<X>>, ~None{}, as, k, None{}),
    K.p2.snd({Tn.Tree.nat.get(~H.Actor<X>, as, k) == Co.Cell.actor(X, Co.Cell.gone{b}) : Maybe<&2, H.Actor<X>>}, {Tn.Tree.nat.get(~Raw.Raw.Slot<X>, ss, k) == Co.Cell.raw(X, Co.Cell.gone{b}) : Maybe<&2, Raw.Raw.Slot<X>>}, both)), ok)

def stop.gone(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +k: Nat, +b: Bool, +ec: {Tn.Tree.nat.get(~Co.Cell<X>, cs, k) == Some{Co.Cell.gone{b}} : Maybe<&2, Co.Cell<X>>}, +ok: Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), +w: Co.Waits(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, ops, Some{Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})})) -> Stops(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, k, Lo.Did.say{Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops), H.Answer.ok{}}):
  Co.Case2.now{Co.Case.say{Co.Said{Co.Core{table, ps, hs, cs, Tn.Tree.nat.set(~Maybe<&2, H.Actor<X>>, ~None{}, as, k, None{}), ss, marks, top, asked, row}, ops, H.Answer.ok{}, Co.Four{{==},
    freed.is(~X, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, k),
    again.ok(~X, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, k, b, ec, ok), w}}}}

def Stop(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +k: Nat, s: Maybe<&2, Lo.Slot>, p: Maybe<&2, H.Port>) -> Data:
  Co.Does(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, Lo.Low.stops(k, s, Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops)), H.Host.stop(~Bi.E(~X), ~X, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Co.ports.of(~X, cs), as, k, p, Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})))

def raw.known(~X: Data, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +k: Nat, +v: Co.Cell<X>, ec: {Tn.Tree.nat.get(~Co.Cell<X>, cs, k) == Some{v} : Maybe<&2, Co.Cell<X>>}, ok: Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})) -> {Tn.Tree.nat.get(~Raw.Raw.Slot<X>, ss, k) == Co.Cell.raw(X, v) : Maybe<&2, Raw.Raw.Slot<X>>}:
  K.p2.snd({Tn.Tree.nat.get(~H.Actor<X>, as, k) == Co.Cell.actor(X, v) : Maybe<&2, H.Actor<X>>}, {Tn.Tree.nat.get(~Raw.Raw.Slot<X>, ss, k) == Co.Cell.raw(X, v) : Maybe<&2, Raw.Raw.Slot<X>>}, Sl.cell.known(~X, Co.Fix{roles, x, i, rs, ls}, table, ps, hs, cs, as, ss, marks, top, asked, row, k, v, ec, ok))

def stop.at(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +k: Nat, c: Maybe<&2, Co.Cell<X>>, +ec: {Tn.Tree.nat.get(~Co.Cell<X>, cs, k) == c : Maybe<&2, Co.Cell<X>>}, +ok: Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), +w: Co.Waits(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, ops, Some{Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})})) ->
  Stop(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, k, Maybe.map(&2, Co.Cell<X>, Lo.Slot, z => Co.Cell.slot(~X, z), c), Maybe.map(&2, Co.Cell<X>, H.Port, z => Co.Cell.port(~X, z), c)):
  match c:
    case None{}: Co.Case2.now{Co.Case.bad{({==}, {==})}}
    case Some{Co.Cell.runs{_, _}}: Co.Case2.now{Co.Case.bad{({==}, {==})}}
    case Some{Co.Cell.idle{+y}}: stop.live(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, k, Raw.Raw.Slot.idle{y}, raw.known(~X, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, k, Co.Cell.idle{y}, ec, ok), port.at(~X, cs, k, Co.Cell.idle{y}, ec), ok, w)
    case Some{Co.Cell.ended{+y}}: stop.live(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, k, Raw.Raw.Slot.over{}, raw.known(~X, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, k, Co.Cell.ended{y}, ec, ok), port.at(~X, cs, k, Co.Cell.ended{y}, ec), ok, w)
    case Some{Co.Cell.gone{+b}}: stop.gone(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, k, b, ec, ok, w)

# LAW: a stop
def stop.is(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +k: Nat, +ok: Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), +w: Co.Waits(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, ops, Some{Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})})) -> Co.Does(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, Lo.Low.does(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops), H.Request.stop{k}), Co.Perform(~X, ~read, ~drive, ~restore, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), H.Request.stop{k})):
  +c = Tn.Tree.nat.get(~Co.Cell<X>, cs, k)
  +s = Tn.Tree.nat.get(~Lo.Slot, Co.slots.of(~X, cs), k)
  +p = Tn.Tree.nat.get(~H.Port, Co.ports.of(~X, cs), k)
  (%Equal.sym(Maybe<&2, Lo.Slot>, s, Maybe.map(&2, Co.Cell<X>, Lo.Slot, z => Co.Cell.slot(~X, z), c), Tm.get.is(~Co.Cell<X>, ~Lo.Slot, ~Co.Cell.slot(~X), cs, k)) : Stop(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, k, _, p)
  %Equal.sym(Maybe<&2, H.Port>, p, Maybe.map(&2, Co.Cell<X>, H.Port, z => Co.Cell.port(~X, z), c), Tm.get.is(~Co.Cell<X>, ~H.Port, ~Co.Cell.port(~X), cs, k)) : Stop(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, k, Maybe.map(&2, Co.Cell<X>, Lo.Slot, z => Co.Cell.slot(~X, z), c), _)
  stop.at(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, k, c, {==}, ok, w))
