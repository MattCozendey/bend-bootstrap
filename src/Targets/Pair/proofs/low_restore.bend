# The ordinary program from its start
# ===================================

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
import ./low_firm.bend as Fr
import ./low_named.bend as Na
import ./low_ask.bend as As


# The result of a program
# -----------------------

# LAW: the result as a range
def halt.is(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +bs: T.Bytes(), ok: Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})) ->
  Fr.Firm.say(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, Na.fresh(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, bs, Raw.Raw.size(bs))), Lo.Did.named(Lo.Tabs.fresh(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, Nil{}), Raw.Raw.size(bs)), r => H.Answer.halt{r}),
    H.Host.reply(~Bi.E(~X), ~X, Co.ports.of(~X, cs), as, M.terminal.out(~X, ~T.Bytes(), Bi.private(~X, Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), bs)))):
  +n = Raw.Raw.size(bs)
  +new = Na.fresh(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, bs, n)
  +at = Na.site(table, n)
  Co.Doom{new, H.Answer.halt{at}, Co.Four{
    Equal.cong(Lo.Named, Lo.Did, z => Lo.Did.named(z, r => H.Answer.halt{r}), Lo.Tabs.fresh(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, Nil{}), n), Lo.Named{Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, new, Nil{}), at}, Na.low.fresh(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, Nil{}, bs, n)),
    Equal.cong(H.Response<Bi.E(~X)>, H.Response<H.Host<Bi.E(~X), X>>, z => H.Host.reply(~Bi.E(~X), ~X, Co.ports.of(~X, cs), as, M.terminal.out(~X, ~T.Bytes(), z)), M.stored(~X, ~T.Bytes(), Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Ct.Table.issue(table, None{}, 0n, n), Some{bs}), H.Response{Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, new), H.Answer.region{at}}, Na.loop.fresh(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, bs, n)),
    Na.ok.fresh(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, bs, n, ok), {==}}}

def halt.same(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +bs: T.Bytes(), ok: Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})) ->
  Co.Same(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, Na.fresh(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, bs, Raw.Raw.size(bs))), Lo.Did.named(Lo.Tabs.fresh(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, Nil{}), Raw.Raw.size(bs)), r => H.Answer.halt{r}),
    H.Host.reply(~Bi.E(~X), ~X, Co.ports.of(~X, cs), as, M.terminal.out(~X, ~T.Bytes(), Bi.private(~X, Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), bs)))):
  Fr.firm.same(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, Na.fresh(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, bs, Raw.Raw.size(bs))), Lo.Did.named(Lo.Tabs.fresh(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, Nil{}), Raw.Raw.size(bs)), r => H.Answer.halt{r}),
    H.Host.reply(~Bi.E(~X), ~X, Co.ports.of(~X, cs), as, M.terminal.out(~X, ~T.Bytes(), Bi.private(~X, Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), bs))), halt.is(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, bs, ok))

# The replay
# ----------


def len.reverse(+qs: List<&2, T.Bytes()>) -> {List.length(&2, T.Bytes(), qs) == List.length(&2, T.Bytes(), List.reverse(&2, T.Bytes(), qs)) : Nat}:
  Equal.sym(Nat, List.length(&2, T.Bytes(), List.reverse(&2, T.Bytes(), qs)), List.length(&2, T.Bytes(), qs),
    Equal.trans(Nat, K.len(T.Bytes(), K.rev(T.Bytes(), qs, Nil{})), Nat.add(K.len(T.Bytes(), qs), 0n), K.len(T.Bytes(), qs), K.rev.len(T.Bytes(), qs, Nil{}), K.add.zero(K.len(T.Bytes(), qs))))

# the state of the loop after a run that has sent qs
def sent.is(~X: Data, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +qs: List<&2, T.Bytes()>) -> {Bi.sent(~X, Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), qs, rs) == Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, List.reverse(&2, T.Bytes(), qs), row}) : Bi.E(~X)}:
  Equal.cong(Nat, Bi.E(~X), z => M.Env{M.Plan{roles, Ct.Routes.of(ls, Tr.Tree.none{}), x, i, rs}, Ct.Net{ls, Rl.Seen.fate(row)}, M.Mail{table, Co.mem.of(ps)}, List.drop(&2, T.Bytes(), rs, z), List.reverse(&2, T.Bytes(), qs)}, List.length(&2, T.Bytes(), qs), List.length(&2, T.Bytes(), List.reverse(&2, T.Bytes(), qs)), len.reverse(qs))

def Replay(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +o: Oc.Outcome) -> Data:
  Fr.Firm(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, Raw.Raw.replayed(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), _ => o), Lo.Wait.restore{}, Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, Nil{}), H.Host.reply(~Bi.E(~X), ~X, Co.ports.of(~X, cs), as, Bi.restored(~X, Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), rs, o)))


def replay.at(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +o: Oc.Outcome, +ok: Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})) -> Replay(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, o):
  match o:
    case Oc.Outcome.halt{+qs, +bs}:
      +n = Raw.Raw.size(bs)
      %Equal.sym(Maybe<&2, Raw.Raw.Host<X>>, Raw.Raw.hold(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, List.reverse(&2, T.Bytes(), qs), row}), bs, [1n, n]), Some{Co.raw.with(X, Na.fresh(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, List.reverse(&2, T.Bytes(), qs), row}, bs, n), Nil{}, [1n, n])}, As.raw.held(~X, table, ps, hs, cs, as, ss, marks, top, List.reverse(&2, T.Bytes(), qs), row, bs, n, [1n, n])) :
        Fr.Firm(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, _, Lo.Wait.restore{}, Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, Nil{}), H.Host.reply(~Bi.E(~X), ~X, Co.ports.of(~X, cs), as, Bi.restored(~X, Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), rs, Oc.Outcome.halt{qs, bs})))
      %Equal.sym(Bi.E(~X), Bi.sent(~X, Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), qs, rs), Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, List.reverse(&2, T.Bytes(), qs), row}), sent.is(~X, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, qs)) :
        Fr.Firm.say(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, Na.fresh(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, List.reverse(&2, T.Bytes(), qs), row}, bs, n)), Lo.Did.named(Lo.Tabs.fresh(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, List.reverse(&2, T.Bytes(), qs), row}, Nil{}), n), r => H.Answer.halt{r}), H.Host.reply(~Bi.E(~X), ~X, Co.ports.of(~X, cs), as, M.terminal.out(~X, ~T.Bytes(), Bi.private(~X, _, bs))))
      halt.is(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, List.reverse(&2, T.Bytes(), qs), row, bs, ok)
    case Oc.Outcome.yield{+qs}:
      Co.Doom{Co.Core{table, ps, hs, cs, as, ss, marks, top, List.reverse(&2, T.Bytes(), qs), row}, H.Answer.yield{}, Co.Four{{==},
        Equal.cong(Bi.E(~X), H.Response<H.Host<Bi.E(~X), X>>, z => H.Response{H.Host{z, Co.ports.of(~X, cs), as}, H.Answer.yield{}}, Bi.sent(~X, Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), qs, rs), Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, List.reverse(&2, T.Bytes(), qs), row}), sent.is(~X, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, qs)), ok, {==}}}
    case Oc.Outcome.out_of_memory{}: Co.Doom{Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, H.Answer.out_of_memory{}, Co.Four{{==}, {==}, ok, {==}}}
    case Oc.Outcome.out_of_stack{}: Co.Doom{Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, H.Answer.out_of_stack{}, Co.Four{{==}, {==}, ok, {==}}}
    case Oc.Outcome.refused{}: Co.Doom{Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, H.Answer.refused{}, Co.Four{{==}, {==}, ok, {==}}}
    case Oc.Outcome.no_result{}: Co.Doom{Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, H.Answer.no_result{}, Co.Four{{==}, {==}, ok, {==}}}
    case Oc.Outcome.trap{}: Co.Doom{Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, H.Answer.trap{}, Co.Four{{==}, {==}, ok, {==}}}
    case Oc.Outcome.not_done{}: Co.Doom{Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, H.Answer.not_done{}, Co.Four{{==}, {==}, ok, {==}}}
    case Oc.Outcome.unsupported{}: {==}

# LAW: a replay
def restore.firm(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, k: Nat, +ok: Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), +w: Co.Waits(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, ops, Some{Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})})) -> Fr.Firms(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, Lo.Low.does(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops), H.Request.restore{k}), Co.Perform(~X, ~read, ~drive, ~restore, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), H.Request.restore{k})):
  match k:
    case 0n:
      +o = restore(x)(i)(rs)(List.reverse(&2, T.Bytes(), asked))
      Co.Case2.send{Co.Send{Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops), K.rev(Nat, Op.code(Raw.Raw.replay{}), ops), Lo.Wait.restore{}, Raw.Raw.replayed(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), restore(x)(i)(rs)), Co.Three{{==},
        Wa.waits.to(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, ops, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Raw.Raw.replay{}, Raw.Raw.replayed(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), restore(x)(i)(rs)), {==}, w), replay.at(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, o, ok)}}}
    case 1n+_: Co.Case2.now{({==}, {==})}

# LAW: a replay, as each request
def restore.is(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +k: Nat, +ok: Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), +w: Co.Waits(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, ops, Some{Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})})) -> Co.Does(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, Lo.Low.does(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops), H.Request.restore{k}), Co.Perform(~X, ~read, ~drive, ~restore, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), H.Request.restore{k})):
  Fr.firms.does(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, Lo.Low.does(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops), H.Request.restore{k}), Co.Perform(~X, ~read, ~drive, ~restore, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), H.Request.restore{k}), restore.firm(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, k, ok, w))
