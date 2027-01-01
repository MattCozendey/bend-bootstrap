# The requests that the tables of low answer alone, and the decisions
# ===================================================================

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
import ./low_named.bend as Na
import ./low_slots.bend as Sl

# LAW: the input as a range
def initial.is(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +ok: Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), +w: Co.Waits(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, ops, Some{Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})})) -> Co.Does(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, Lo.Low.does(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops), H.Request.initial{}), Co.Perform(~X, ~read, ~drive, ~restore, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), H.Request.initial{})):
  +n = Raw.Raw.size(i)
  +new = Na.again(X, i, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, n)
  +at = Na.site(table, n)
  Co.Case2.now{Co.Case.say{Co.Said{new, ops, H.Answer.region{at}, Co.Four{
    Equal.cong(Lo.Named, Lo.Did, z => Lo.Did.named(z, r => H.Answer.region{r}), Lo.Low.first(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops)), Lo.Named{Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, new, ops), at}, Na.low.again(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops)),
    Equal.cong(H.Response<Bi.E(~X)>, H.Response<H.Host<Bi.E(~X), X>>, z => H.Host.reply(~Bi.E(~X), ~X, Co.ports.of(~X, cs), as, z), M.stored(~X, ~T.Bytes(), Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Ct.Table.issue(table, None{}, 0n, n), Some{i}), H.Response{Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, new), H.Answer.region{at}}, Na.loop.again(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, n)),
    Na.ok.again(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, n, ok), w}}}}

# Links
# -----

def links.at(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +k: Nat, l: Maybe<&2, Ct.Link>, +ok: Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), +w: Co.Waits(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, ops, Some{Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})})) ->
  Co.Does(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, Lo.Low.reach(l, Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops)), H.Host.reply(~Bi.E(~X), ~X, Co.ports.of(~X, cs), as, H.Response{Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Ct.Link.answer(l, H.Request.links{k}, False{})})):
  match l:
    case None{}: Co.Case2.now{Co.Case.bad{({==}, {==})}}
    case Some{Ct.Link{_, _, +reach}}: Co.Case2.now{Co.Case.say{Co.Said{Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops, H.Answer.links{reach}, Co.Four{{==}, {==}, ok, w}}}}

# LAW: the reach of a link
def links.is(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +k: Nat, +ok: Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), +w: Co.Waits(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, ops, Some{Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})})) -> Co.Does(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, Lo.Low.does(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops), H.Request.links{k}), Co.Perform(~X, ~read, ~drive, ~restore, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), H.Request.links{k})):
  links.at(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, k, Tn.Tree.nat.get(~Ct.Link, ls, k), ok, w)

# Decisions
# ---------

def Decision(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +k: Nat, +d: H.Decision, +l: Maybe<&2, Ct.Link>) -> Data:
  Co.Does(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, Lo.Low.decides(k, l, d, Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops)), H.Host.reply(~Bi.E(~X), ~X, Co.ports.of(~X, cs), as,
    M.decided(~X, ~T.Bytes(), Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), yes => g => H.Response{g, Ct.Link.answer(l, H.Request.decision{k, d}, yes)})))

# the row after a decision, and what it was
def row.next(row: List<&2, Raw.Raw.Seen>) -> List<&2, Raw.Raw.Seen>:
  match row:
    case Nil{}: Nil{}
    case Con{_, vs}: vs

def row.yes(row: List<&2, Raw.Raw.Seen>) -> Bool:
  match row:
    case Nil{}: False{}
    case Con{Raw.Raw.Seen{yes, _}, _}: yes

def row.mark(row: List<&2, Raw.Raw.Seen>) -> Nat:
  match row:
    case Nil{}: 0n
    case Con{Raw.Raw.Seen{_, mark}, _}: mark

def yes.is(b: Bool) -> {Lo.Low.yes(Raw.Raw.bit(b)) == H.Answer.bit{b} : H.Answer}:
  match b:
    case True{}: {==}
    case False{}: {==}

# the core after a decision

def decided.is(~X: Data, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +l: Maybe<&2, Ct.Link>, +q: H.Request) ->
  {H.Host.reply(~Bi.E(~X), ~X, Co.ports.of(~X, cs), as, M.decided(~X, ~T.Bytes(), Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), yes => g => H.Response{g, Ct.Link.answer(l, q, yes)})) == H.Response{Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row.next(row)}), Ct.Link.answer(l, q, row.yes(row))} : H.Response<H.Host<Bi.E(~X), X>>}:
  match row:
    case Nil{}: {==}
    case Con{Raw.Raw.Seen{_, _}, _}: {==}

def decided.wrong(~X: Data, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +q: H.Request) ->
  Co.Wrong(~X, H.Host.reply(~Bi.E(~X), ~X, Co.ports.of(~X, cs), as, M.decided(~X, ~T.Bytes(), Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), yes => g => H.Response{g, Ct.Link.answer(None{}, q, yes)}))):
  match row:
    case Nil{}: {==}
    case Con{Raw.Raw.Seen{_, _}, _}: {==}

def offer.is(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +k: Nat) -> {Co.One(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Raw.Raw.offer{k}) == Some{Co.raw.with(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row.next(row)}, Nil{}, [Raw.Raw.bit(row.yes(row)), row.mark(row)])} : Maybe<&2, Raw.Raw.Host<X>>}:
  match row:
    case Nil{}: {==}
    case Con{Raw.Raw.Seen{_, _}, _}: {==}

def ended.is(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +k: Nat) -> {Co.One(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Raw.Raw.ended{k}) == Some{Co.raw.with(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row.next(row)}, Nil{}, [Raw.Raw.bit(row.yes(row))])} : Maybe<&2, Raw.Raw.Host<X>>}:
  match row:
    case Nil{}: {==}
    case Con{Raw.Raw.Seen{_, _}, _}: {==}

def until.is(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +k: Nat, +m: Nat, +t: Nat) -> {Co.One(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Raw.Raw.until{k, m, t}) == Some{Co.raw.with(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row.next(row)}, Nil{}, [Raw.Raw.bit(row.yes(row))])} : Maybe<&2, Raw.Raw.Host<X>>}:
  match row:
    case Nil{}: {==}
    case Con{Raw.Raw.Seen{_, _}, _}: {==}

def decision.at(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +k: Nat, +d: H.Decision, l: Maybe<&2, Ct.Link>, +ok: Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), +w: Co.Waits(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, ops, Some{Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})})) -> Decision(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, k, d, l):
  match d l:
    case H.Decision.choice{} None{}:
      Co.Case2.now{Co.Case.bad{({==}, decided.wrong(~X, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, H.Request.decision{k, H.Decision.choice{}}))}}
    case H.Decision.order{} None{}:
      Co.Case2.now{Co.Case.bad{({==}, decided.wrong(~X, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, H.Request.decision{k, H.Decision.order{}}))}}
    case H.Decision.wait{} None{}:
      Co.Case2.now{Co.Case.bad{({==}, decided.wrong(~X, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, H.Request.decision{k, H.Decision.wait{}}))}}
    case H.Decision.choice{} Some{Ct.Link{+a, +b, +reach}}:
      Co.Case2.send{Co.Send{Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops), K.rev(Nat, Op.code(Raw.Raw.offer{b}), ops), Lo.Wait.choice{k}, Some{Co.raw.with(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row.next(row)}, Nil{}, [Raw.Raw.bit(row.yes(row)), row.mark(row)])}, Co.Three{{==},
        Wa.waits.to(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, ops, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Raw.Raw.offer{b}, Some{Co.raw.with(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row.next(row)}, Nil{}, [Raw.Raw.bit(row.yes(row)), row.mark(row)])}, offer.is(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, b), w),
        Co.Case.say{Co.Said{Co.Core{table, ps, hs, cs, as, ss, Tn.Tree.nat.add(~Nat, marks, k, row.mark(row)), top, asked, row.next(row)}, Nil{}, H.Answer.bit{row.yes(row)}, Co.Four{
          Equal.cong(H.Answer, Lo.Did, z => Lo.Did.say{Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, Tn.Tree.nat.add(~Nat, marks, k, row.mark(row)), top, asked, row.next(row)}, Nil{}), z}, Lo.Low.yes(Raw.Raw.bit(row.yes(row))), H.Answer.bit{row.yes(row)}, yes.is(row.yes(row))),
          decided.is(~X, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, Some{Ct.Link{a, b, reach}}, H.Request.decision{k, H.Decision.choice{}}), ok, Wa.waits.none(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, Tn.Tree.nat.add(~Nat, marks, k, row.mark(row)), top, asked, row.next(row)}))}}}}}}
    case H.Decision.order{} Some{Ct.Link{+a, +b, +reach}}:
      Co.Case2.send{Co.Send{Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops), K.rev(Nat, Op.code(Raw.Raw.ended{b}), ops), Lo.Wait.ended{}, Some{Co.raw.with(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row.next(row)}, Nil{}, [Raw.Raw.bit(row.yes(row))])}, Co.Three{{==},
        Wa.waits.to(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, ops, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Raw.Raw.ended{b}, Some{Co.raw.with(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row.next(row)}, Nil{}, [Raw.Raw.bit(row.yes(row))])}, ended.is(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, b), w),
        Co.Case.say{Co.Said{Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row.next(row)}, Nil{}, H.Answer.bit{row.yes(row)}, Co.Four{
          Equal.cong(H.Answer, Lo.Did, z => Lo.Did.say{Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row.next(row)}, Nil{}), z}, Lo.Low.yes(Raw.Raw.bit(row.yes(row))), H.Answer.bit{row.yes(row)}, yes.is(row.yes(row))),
          decided.is(~X, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, Some{Ct.Link{a, b, reach}}, H.Request.decision{k, H.Decision.order{}}), ok, Wa.waits.none(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row.next(row)}))}}}}}}
    case H.Decision.wait{} Some{Ct.Link{+a, +b, +reach}}:
      +t = Lo.Tabs.mark(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops), k)
      Co.Case2.send{Co.Send{Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops), K.rev(Nat, Op.code(Raw.Raw.until{b, a, t}), ops), Lo.Wait.ended{}, Some{Co.raw.with(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row.next(row)}, Nil{}, [Raw.Raw.bit(row.yes(row))])}, Co.Three{{==},
        Wa.waits.to(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, ops, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Raw.Raw.until{b, a, t}, Some{Co.raw.with(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row.next(row)}, Nil{}, [Raw.Raw.bit(row.yes(row))])}, until.is(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, b, a, t), w),
        Co.Case.say{Co.Said{Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row.next(row)}, Nil{}, H.Answer.bit{row.yes(row)}, Co.Four{
          Equal.cong(H.Answer, Lo.Did, z => Lo.Did.say{Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row.next(row)}, Nil{}), z}, Lo.Low.yes(Raw.Raw.bit(row.yes(row))), H.Answer.bit{row.yes(row)}, yes.is(row.yes(row))),
          decided.is(~X, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, Some{Ct.Link{a, b, reach}}, H.Request.decision{k, H.Decision.wait{}}), ok, Wa.waits.none(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row.next(row)}))}}}}}}

# LAW: a decision of the machines
def decision.is(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +k: Nat, +d: H.Decision, +ok: Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), +w: Co.Waits(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, ops, Some{Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})})) -> Co.Does(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, Lo.Low.does(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops), H.Request.decision{k, d}), Co.Perform(~X, ~read, ~drive, ~restore, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), H.Request.decision{k, d})):
  decision.at(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, k, d, Tn.Tree.nat.get(~Ct.Link, ls, k), ok, w)
