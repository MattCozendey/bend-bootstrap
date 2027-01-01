# A slot that starts, and one that stops
# ======================================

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


# the core with another state of the slot k
def turned(~X: Data, c: Co.Core<X>, +k: Nat, v: Co.Cell<X>, ea: Fi.Edit<H.Actor<X>>, es: Fi.Edit<Raw.Raw.Slot<X>>) -> Co.Core<X>:
  match c:
    case Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}: Co.Core{table, ps, hs, Tn.Tree.nat.add(~Co.Cell<X>, cs, k, v), Fi.edit(~H.Actor<X>, as, k, ea), Fi.edit(~Raw.Raw.Slot<X>, ss, k, es), marks, top, asked, row}

# LAW: the invariant holds when the new state agrees with the two hosts
def ok.turned(~X: Data, f: Co.Fix<X>, +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +k: Nat, +v: Co.Cell<X>, +ea: Fi.Edit<H.Actor<X>>, +es: Fi.Edit<Raw.Raw.Slot<X>>, new: Co.CellOk(~X, Fi.edit(~H.Actor<X>, as, k, ea), Fi.edit(~Raw.Raw.Slot<X>, ss, k, es), k, v), h: Co.Ok(~X, f, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})) -> Co.Ok(~X, f, turned(~X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, k, v, ea, es)):
  match f h:
    case Co.Fix{_, _, _, _, _} Co.Fine{privs, input, lt, cells, covers, actors, frees}:
      Co.Fine{privs, input, lt, Fi.turn.all(~X, cs, as, ss, k, v, ea, es, cells, new), Fi.lid.all(~X, ~Raw.Raw.Slot<X>, cs, ss, k, v, es, covers), Fi.lid.all(~X, ~H.Actor<X>, cs, as, k, v, ea, actors), frees}

def tabs.turned(~X: Data, f: Co.Fix<X>, c: Co.Core<X>, +ops: List<&2, Nat>, +k: Nat, +v: Co.Cell<X>, +ea: Fi.Edit<H.Actor<X>>, +es: Fi.Edit<Raw.Raw.Slot<X>>) ->
  {Lo.Tabs.set(Co.tabs.of(~X, f, c, ops), k, Co.Cell.slot(~X, v)) == Co.tabs.of(~X, f, turned(~X, c, k, v, ea, es), ops) : Lo.Tabs}:
  match f c:
    case Co.Fix{+roles, +x, +i, +rs, +ls} Co.Core{+table, +ps, +hs, +cs, +as, +ss, +marks, +top, +asked, +row}:
      Equal.cong(Tr.Tree<Maybe<&2, Lo.Slot>>, Lo.Tabs, z => Lo.Tabs{table, Co.held.of(ps), z, marks, top, Raw.Raw.size(i), ls, Ct.Routes.of(ls, Tr.Tree.none{}), ops}, Tn.Tree.nat.add(~Lo.Slot, Co.slots.of(~X, cs), k, Co.Cell.slot(~X, v)), Co.slots.of(~X, Tn.Tree.nat.add(~Co.Cell<X>, cs, k, v)),
        Equal.sym(Tr.Tree<Maybe<&2, Lo.Slot>>, Co.slots.of(~X, Tn.Tree.nat.add(~Co.Cell<X>, cs, k, v)), Tn.Tree.nat.add(~Lo.Slot, Co.slots.of(~X, cs), k, Co.Cell.slot(~X, v)), Tm.add.is(~Co.Cell<X>, ~Lo.Slot, ~Co.Cell.slot(~X), cs, k, v)))

def ports.turned(~X: Data, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +k: Nat, +v: Co.Cell<X>) -> {Tn.Tree.nat.add(~H.Port, Co.ports.of(~X, cs), k, Co.Cell.port(~X, v)) == Co.ports.of(~X, Tn.Tree.nat.add(~Co.Cell<X>, cs, k, v)) : H.Ports()}:
  Equal.sym(H.Ports(), Co.ports.of(~X, Tn.Tree.nat.add(~Co.Cell<X>, cs, k, v)), Tn.Tree.nat.add(~H.Port, Co.ports.of(~X, cs), k, Co.Cell.port(~X, v)), Tm.add.is(~Co.Cell<X>, ~H.Port, ~Co.Cell.port(~X), cs, k, v))

# What a slot is in the hosts
# ---------------------------

def cell.known(~X: Data, f: Co.Fix<X>, +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +k: Nat, -v: Co.Cell<X>, e: {Tn.Tree.nat.get(~Co.Cell<X>, cs, k) == Some{v} : Maybe<&2, Co.Cell<X>>}, h: Co.Ok(~X, f, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})) -> Co.CellOk(~X, as, ss, k, v):
  match f h:
    case Co.Fix{_, _, _, _, _} Co.Fine{_, _, _, cells, _, _, _}: Tg.one.got(~Co.Cell<X>, cs, Co.CellOk(~X, as, ss), k, v, e, cells)

def none.at(~X: Data, ~V: Data, m: Maybe<&2, V>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +vs: Tr.Tree<Maybe<&2, V>>, +k: Nat, +ec: {Tn.Tree.nat.get(~Co.Cell<X>, cs, k) == None{} : Maybe<&2, Co.Cell<X>>}, +em: {Tn.Tree.nat.get(~V, vs, k) == m : Maybe<&2, V>},
  h: Ta.All(V, vs, Co.Cover(~X, ~V, cs))) -> {m == None{} : Maybe<&2, V>}:
  match m:
    case None{}: {==}
    case Some{+v}:
      K.ff({Some{v} == None{} : Maybe<&2, V>}, (%ec : {Maybe.is_some(&2, Co.Cell<X>, _) == True{} : Bool}; Tg.one.got(~V, vs, Co.Cover(~X, ~V, cs), k, v, em, h)))

def none.known(~X: Data, f: Co.Fix<X>, +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +k: Nat, +e: {Tn.Tree.nat.get(~Co.Cell<X>, cs, k) == None{} : Maybe<&2, Co.Cell<X>>}, h: Co.Ok(~X, f, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})) ->
  K.P2({Tn.Tree.nat.get(~H.Actor<X>, as, k) == None{} : Maybe<&2, H.Actor<X>>}, {Tn.Tree.nat.get(~Raw.Raw.Slot<X>, ss, k) == None{} : Maybe<&2, Raw.Raw.Slot<X>>}):
  match f h:
    case Co.Fix{_, _, _, _, _} Co.Fine{_, _, _, _, covers, actors, _}:
      (none.at(~X, ~H.Actor<X>, Tn.Tree.nat.get(~H.Actor<X>, as, k), cs, as, k, e, {==}, actors), none.at(~X, ~Raw.Raw.Slot<X>, Tn.Tree.nat.get(~Raw.Raw.Slot<X>, ss, k), cs, ss, k, e, {==}, covers))

# Start
# -----


def Start(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +k: Nat, +s: Maybe<&2, Lo.Slot>, +p: Maybe<&2, H.Port>, +role: Maybe<&2, X>) -> Data:
  Co.Does(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, Lo.Low.starts(k, s, Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops)),
    H.Host.start(~Bi.E(~X), ~X, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), as, k, Bool.pick(Maybe<&2, H.Ports()>, Maybe.is_some(&2, H.Port, p), None{}, Some{Tn.Tree.nat.add(~H.Port, Co.ports.of(~X, cs), k, H.Port.idle{0n})}), role))

def opened.is(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +k: Nat, +role: Maybe<&2, X>, es: {Tn.Tree.nat.get(~Raw.Raw.Slot<X>, ss, k) == None{} : Maybe<&2, Raw.Raw.Slot<X>>}, eo: {Tn.Tree.nat.get(~X, roles, k) == role : Maybe<&2, X>}) ->
  {Co.One(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Raw.Raw.open{k}) == Raw.Raw.opened(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), k, None{}, role) : Maybe<&2, Raw.Raw.Host<X>>}:
  %eo : {Raw.Raw.opened(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), k, Tn.Tree.nat.get(~Raw.Raw.Slot<X>, ss, k), Tn.Tree.nat.get(~X, roles, k)) == Raw.Raw.opened(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), k, None{}, _) : Maybe<&2, Raw.Raw.Host<X>>}
  %Equal.sym(Maybe<&2, Raw.Raw.Slot<X>>, Tn.Tree.nat.get(~Raw.Raw.Slot<X>, ss, k), None{}, es) : {Raw.Raw.opened(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), k, _, Tn.Tree.nat.get(~X, roles, k)) == Raw.Raw.opened(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), k, None{}, Tn.Tree.nat.get(~X, roles, k)) : Maybe<&2, Raw.Raw.Host<X>>}
  {==}


def start.at(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +k: Nat, c: Maybe<&2, Co.Cell<X>>, role: Maybe<&2, X>, +ec: {Tn.Tree.nat.get(~Co.Cell<X>, cs, k) == c : Maybe<&2, Co.Cell<X>>}, +eo: {Tn.Tree.nat.get(~X, roles, k) == role : Maybe<&2, X>},
  +ok: Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), +w: Co.Waits(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, ops, Some{Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})})) ->
  Start(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, k, Maybe.map(&2, Co.Cell<X>, Lo.Slot, z => Co.Cell.slot(~X, z), c), Maybe.map(&2, Co.Cell<X>, H.Port, z => Co.Cell.port(~X, z), c), role):
  match c role:
    case Some{_} _: Co.Case2.now{Co.Case.bad{({==}, {==})}}
    case None{} None{}:
      +no = none.known(~X, Co.Fix{roles, x, i, rs, ls}, table, ps, hs, cs, as, ss, marks, top, asked, row, k, ec, ok)
      +na = K.p2.fst({Tn.Tree.nat.get(~H.Actor<X>, as, k) == None{} : Maybe<&2, H.Actor<X>>}, {Tn.Tree.nat.get(~Raw.Raw.Slot<X>, ss, k) == None{} : Maybe<&2, Raw.Raw.Slot<X>>}, no)
      +ns = K.p2.snd({Tn.Tree.nat.get(~H.Actor<X>, as, k) == None{} : Maybe<&2, H.Actor<X>>}, {Tn.Tree.nat.get(~Raw.Raw.Slot<X>, ss, k) == None{} : Maybe<&2, Raw.Raw.Slot<X>>}, no)
      Co.Case2.send{Co.Send{Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops), K.rev(Nat, Op.code(Raw.Raw.open{k}), ops), Lo.Wait.start{k}, Raw.Raw.opened(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), k, None{}, None{}), Co.Three{{==},
        Wa.waits.to(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, ops, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Raw.Raw.open{k}, Raw.Raw.opened(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), k, None{}, None{}), opened.is(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, k, None{}, ns, eo), w),
        Co.Case.say{Co.Said{turned(~X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, k, Co.Cell.gone{False{}}, Fi.Edit.same{}, Fi.Edit.same{}), Nil{}, H.Answer.lost{}, Co.Four{
          Equal.cong(Lo.Tabs, Lo.Did, z => Lo.Did.say{z, H.Answer.lost{}}, Lo.Tabs.set(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, Nil{}), k, Lo.Slot.gone{}), Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, turned(~X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, k, Co.Cell.gone{False{}}, Fi.Edit.same{}, Fi.Edit.same{}), Nil{}), tabs.turned(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, Nil{}, k, Co.Cell.gone{False{}}, Fi.Edit.same{}, Fi.Edit.same{})),
          Equal.cong(H.Ports(), H.Response<H.Host<Bi.E(~X), X>>, z => H.Response{H.Host{Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), z, as}, H.Answer.lost{}}, Tn.Tree.nat.add(~H.Port, Co.ports.of(~X, cs), k, H.Port.idle{0n}), Co.ports.of(~X, Tn.Tree.nat.add(~Co.Cell<X>, cs, k, Co.Cell.gone{False{}})), ports.turned(~X, cs, k, Co.Cell.gone{False{}})),
          ok.turned(~X, Co.Fix{roles, x, i, rs, ls}, table, ps, hs, cs, as, ss, marks, top, asked, row, k, Co.Cell.gone{False{}}, Fi.Edit.same{}, Fi.Edit.same{}, (na, ns), ok), Wa.waits.none(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}))}}}}}}
    case None{} Some{+y}:
      +no = none.known(~X, Co.Fix{roles, x, i, rs, ls}, table, ps, hs, cs, as, ss, marks, top, asked, row, k, ec, ok)
      +ns = K.p2.snd({Tn.Tree.nat.get(~H.Actor<X>, as, k) == None{} : Maybe<&2, H.Actor<X>>}, {Tn.Tree.nat.get(~Raw.Raw.Slot<X>, ss, k) == None{} : Maybe<&2, Raw.Raw.Slot<X>>}, no)
      Co.Case2.send{Co.Send{Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops), K.rev(Nat, Op.code(Raw.Raw.open{k}), ops), Lo.Wait.start{k}, Raw.Raw.opened(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), k, None{}, Some{y}), Co.Three{{==},
        Wa.waits.to(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, ops, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Raw.Raw.open{k}, Raw.Raw.opened(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), k, None{}, Some{y}), opened.is(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, k, Some{y}, ns, eo), w),
        Co.Case.say{Co.Said{turned(~X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, k, Co.Cell.idle{y}, Fi.Edit.put{Some{H.Actor{y, None{}}}}, Fi.Edit.put{Some{Raw.Raw.Slot.idle{y}}}), Nil{}, H.Answer.ok{}, Co.Four{
          Equal.cong(Lo.Tabs, Lo.Did, z => Lo.Did.say{z, H.Answer.ok{}}, Lo.Tabs.set(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, Nil{}), k, Lo.Slot.idle{}), Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, turned(~X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, k, Co.Cell.idle{y}, Fi.Edit.put{Some{H.Actor{y, None{}}}}, Fi.Edit.put{Some{Raw.Raw.Slot.idle{y}}}), Nil{}), tabs.turned(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, Nil{}, k, Co.Cell.idle{y}, Fi.Edit.put{Some{H.Actor{y, None{}}}}, Fi.Edit.put{Some{Raw.Raw.Slot.idle{y}}})),
          Equal.cong(H.Ports(), H.Response<H.Host<Bi.E(~X), X>>, z => H.Response{H.Host{Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), z, Tn.Tree.nat.add(~H.Actor<X>, as, k, H.Actor{y, None{}})}, H.Answer.ok{}}, Tn.Tree.nat.add(~H.Port, Co.ports.of(~X, cs), k, H.Port.idle{0n}), Co.ports.of(~X, Tn.Tree.nat.add(~Co.Cell<X>, cs, k, Co.Cell.idle{y})), ports.turned(~X, cs, k, Co.Cell.idle{y})),
          ok.turned(~X, Co.Fix{roles, x, i, rs, ls}, table, ps, hs, cs, as, ss, marks, top, asked, row, k, Co.Cell.idle{y}, Fi.Edit.put{Some{H.Actor{y, None{}}}}, Fi.Edit.put{Some{Raw.Raw.Slot.idle{y}}}, (Tp.get.same(~H.Actor<X>, as, k, H.Actor{y, None{}}), Tp.get.same(~Raw.Raw.Slot<X>, ss, k, Raw.Raw.Slot.idle{y})), ok),
          Wa.waits.none(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, turned(~X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, k, Co.Cell.idle{y}, Fi.Edit.put{Some{H.Actor{y, None{}}}}, Fi.Edit.put{Some{Raw.Raw.Slot.idle{y}}})))}}}}}}


# LAW: a start
def start.is(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +k: Nat, +ok: Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), +w: Co.Waits(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, ops, Some{Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})})) -> Co.Does(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, Lo.Low.does(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops), H.Request.start{k}), Co.Perform(~X, ~read, ~drive, ~restore, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), H.Request.start{k})):
  +c = Tn.Tree.nat.get(~Co.Cell<X>, cs, k)
  +s = Tn.Tree.nat.get(~Lo.Slot, Co.slots.of(~X, cs), k)
  +p = Tn.Tree.nat.get(~H.Port, Co.ports.of(~X, cs), k)
  (%Equal.sym(Maybe<&2, Lo.Slot>, s, Maybe.map(&2, Co.Cell<X>, Lo.Slot, z => Co.Cell.slot(~X, z), c), Tm.get.is(~Co.Cell<X>, ~Lo.Slot, ~Co.Cell.slot(~X), cs, k)) : Start(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, k, _, p, Tn.Tree.nat.get(~X, roles, k))
  %Equal.sym(Maybe<&2, H.Port>, p, Maybe.map(&2, Co.Cell<X>, H.Port, z => Co.Cell.port(~X, z), c), Tm.get.is(~Co.Cell<X>, ~H.Port, ~Co.Cell.port(~X), cs, k)) : Start(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, k, Maybe.map(&2, Co.Cell<X>, Lo.Slot, z => Co.Cell.slot(~X, z), c), _, Tn.Tree.nat.get(~X, roles, k))
  start.at(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, k, c, Tn.Tree.nat.get(~X, roles, k), {==}, {==}, ok, w))
