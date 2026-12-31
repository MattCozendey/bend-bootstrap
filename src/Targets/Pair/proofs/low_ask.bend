# A request to the user
# =====================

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
import ./low_spot.bend as Sp

def head(xs: List<&2, T.Bytes()>) -> Maybe<&2, T.Bytes()>:
  match xs:
    case Nil{}: None{}
    case Con{b, _}: Some{b}

# the response of a request, as many as were sent before it are used up
def next.is(qs: List<&2, T.Bytes()>, rs: List<&2, T.Bytes()>) -> {Raw.Raw.next(qs, rs) == head(List.drop(&2, T.Bytes(), rs, List.length(&2, T.Bytes(), qs))) : Maybe<&2, T.Bytes()>}:
  match qs rs:
    case Nil{} Nil{}: {==}
    case Nil{} Con{_, _}: {==}
    case Con{_, _} Nil{}: {==}
    case Con{_, qs} Con{_, rs}: next.is(qs, rs)

def drop.rest(n: Nat, rs: List<&2, T.Bytes()>) -> {List.drop(&2, T.Bytes(), rs, 1n+n) == H.List.rest(~T.Bytes(), List.drop(&2, T.Bytes(), rs, n)) : List<&2, T.Bytes()>}:
  match n rs:
    case 0n Nil{}: {==}
    case 0n Con{_, more}: K.drop.zero(T.Bytes(), more)
    case 1n+_ Nil{}: {==}
    case 1n+m Con{_, more}: drop.rest(m, more)

# the session has sent bs

def sent.is(~X: Data, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +q: T.Bytes()) -> {M.Env{M.Plan{roles, Ct.Routes.of(ls, Tr.Tree.none{}), x, i, rs}, Ct.Net{ls, Rl.Seen.fate(row)}, M.Mail{table, Co.mem.of(ps)}, H.List.rest(~T.Bytes(), List.drop(&2, T.Bytes(), rs, List.length(&2, T.Bytes(), asked))), Con{q, asked}} == Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, Con{q, asked}, row}) : Bi.E(~X)}:
  Equal.cong(List<&2, T.Bytes()>, Bi.E(~X), z => M.Env{M.Plan{roles, Ct.Routes.of(ls, Tr.Tree.none{}), x, i, rs}, Ct.Net{ls, Rl.Seen.fate(row)}, M.Mail{table, Co.mem.of(ps)}, z, Con{q, asked}}, H.List.rest(~T.Bytes(), List.drop(&2, T.Bytes(), rs, List.length(&2, T.Bytes(), asked))), List.drop(&2, T.Bytes(), rs, 1n+List.length(&2, T.Bytes(), asked)),
    Equal.sym(List<&2, T.Bytes()>, List.drop(&2, T.Bytes(), rs, 1n+List.length(&2, T.Bytes(), asked)), H.List.rest(~T.Bytes(), List.drop(&2, T.Bytes(), rs, List.length(&2, T.Bytes(), asked))), drop.rest(List.length(&2, T.Bytes(), asked), rs)))

# what the raw host answers to the request q, with the response m
def replied.is(~X: Data, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +q: T.Bytes()) -> {Raw.Raw.asked(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Some{q}, rs) == Raw.Raw.replied(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, Con{q, asked}, row}), head(List.drop(&2, T.Bytes(), rs, List.length(&2, T.Bytes(), asked)))) : Maybe<&2, Raw.Raw.Host<X>>}:
  Equal.cong(Maybe<&2, T.Bytes()>, Maybe<&2, Raw.Raw.Host<X>>, z => Raw.Raw.replied(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, Con{q, asked}, row}), z), Raw.Raw.next(asked, rs), head(List.drop(&2, T.Bytes(), rs, List.length(&2, T.Bytes(), asked))), next.is(asked, rs))

def Reply(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +q: T.Bytes(), +d: List<&2, T.Bytes()>) -> Data:
  Co.Heard(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, Raw.Raw.replied(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, Con{q, asked}, row}), head(d)), Lo.Wait.ask{}, Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, Nil{}), H.Host.reply(~Bi.E(~X), ~X, Co.ports.of(~X, cs), as, Bi.ask(~X, M.Env{M.Plan{roles, Ct.Routes.of(ls, Tr.Tree.none{}), x, i, rs}, Ct.Net{ls, Rl.Seen.fate(row)}, M.Mail{table, Co.mem.of(ps)}, d, asked}, q)))

def raw.held(~X: Data, +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +bs: T.Bytes(), +n: Nat, +ns: List<&2, Nat>) -> {Raw.Raw.hold(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), bs, ns) == Some{Co.raw.with(X, Na.fresh(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, bs, n), Nil{}, ns)} : Maybe<&2, Raw.Raw.Host<X>>}:
  Na.raw.fresh(~X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, Nil{}, Nil{}, bs, n, ns)

def reply.at(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +q: T.Bytes(), d: List<&2, T.Bytes()>, +ed: {List.drop(&2, T.Bytes(), rs, List.length(&2, T.Bytes(), asked)) == d : List<&2, T.Bytes()>}, +ok: Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})) -> Reply(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, Con{q, asked}, row}), ops, q, d):
  match d:
    case Nil{}:
      Co.Case.say{Co.Said{Co.Core{table, ps, hs, cs, as, ss, marks, top, Con{q, asked}, row}, Nil{}, H.Answer.yield{}, Co.Four{{==},
        Equal.cong(Bi.E(~X), H.Response<H.Host<Bi.E(~X), X>>, z => H.Response{H.Host{z, Co.ports.of(~X, cs), as}, H.Answer.yield{}}, M.Env{M.Plan{roles, Ct.Routes.of(ls, Tr.Tree.none{}), x, i, rs}, Ct.Net{ls, Rl.Seen.fate(row)}, M.Mail{table, Co.mem.of(ps)}, Nil{}, Con{q, asked}}, Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, Con{q, asked}, row}),
          (%ed : {M.Env{M.Plan{roles, Ct.Routes.of(ls, Tr.Tree.none{}), x, i, rs}, Ct.Net{ls, Rl.Seen.fate(row)}, M.Mail{table, Co.mem.of(ps)}, H.List.rest(~T.Bytes(), _), Con{q, asked}} == Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, Con{q, asked}, row}) : Bi.E(~X)}; sent.is(~X, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, q))),
        ok, Wa.waits.none(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, Con{q, asked}, row}))}}}
    case Con{+b, +more}:
      +n = Raw.Raw.size(b)
      +new = Na.fresh(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, Con{q, asked}, row}, b, n)
      +at = Na.site(table, n)
      %Equal.sym(Maybe<&2, Raw.Raw.Host<X>>, Raw.Raw.hold(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, Con{q, asked}, row}), b, [1n, n]), Some{Co.raw.with(X, new, Nil{}, [1n, n])}, raw.held(~X, table, ps, hs, cs, as, ss, marks, top, Con{q, asked}, row, b, n, [1n, n])) :
        Co.Heard(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, _, Lo.Wait.ask{}, Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, Nil{}), H.Host.reply(~Bi.E(~X), ~X, Co.ports.of(~X, cs), as, Bi.ask(~X, M.Env{M.Plan{roles, Ct.Routes.of(ls, Tr.Tree.none{}), x, i, rs}, Ct.Net{ls, Rl.Seen.fate(row)}, M.Mail{table, Co.mem.of(ps)}, Con{b, more}, asked}, q)))
      Co.Case.say{Co.Said{new, Nil{}, H.Answer.region{at}, Co.Four{
        Equal.cong(Lo.Named, Lo.Did, z => Lo.Did.named(z, r => H.Answer.region{r}), Lo.Tabs.fresh(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, Con{q, asked}, row}, Nil{}), n), Lo.Named{Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, new, Nil{}), at}, Na.low.fresh(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, Con{q, asked}, row}, Nil{}, b, n)),
        Equal.trans(H.Response<H.Host<Bi.E(~X), X>>, H.Host.reply(~Bi.E(~X), ~X, Co.ports.of(~X, cs), as, M.stored(~X, ~T.Bytes(), M.Env{M.Plan{roles, Ct.Routes.of(ls, Tr.Tree.none{}), x, i, rs}, Ct.Net{ls, Rl.Seen.fate(row)}, M.Mail{table, Co.mem.of(ps)}, more, Con{q, asked}}, Ct.Table.issue(table, None{}, 0n, n), Some{b})),
          H.Host.reply(~Bi.E(~X), ~X, Co.ports.of(~X, cs), as, M.stored(~X, ~T.Bytes(), Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, Con{q, asked}, row}), Ct.Table.issue(table, None{}, 0n, n), Some{b})), H.Response{Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, new), H.Answer.region{at}},
          Equal.cong(Bi.E(~X), H.Response<H.Host<Bi.E(~X), X>>, z => H.Host.reply(~Bi.E(~X), ~X, Co.ports.of(~X, cs), as, M.stored(~X, ~T.Bytes(), z, Ct.Table.issue(table, None{}, 0n, n), Some{b})), M.Env{M.Plan{roles, Ct.Routes.of(ls, Tr.Tree.none{}), x, i, rs}, Ct.Net{ls, Rl.Seen.fate(row)}, M.Mail{table, Co.mem.of(ps)}, more, Con{q, asked}}, Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, Con{q, asked}, row}),
            (%ed : {M.Env{M.Plan{roles, Ct.Routes.of(ls, Tr.Tree.none{}), x, i, rs}, Ct.Net{ls, Rl.Seen.fate(row)}, M.Mail{table, Co.mem.of(ps)}, H.List.rest(~T.Bytes(), _), Con{q, asked}} == Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, Con{q, asked}, row}) : Bi.E(~X)}; sent.is(~X, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, q))),
          Equal.cong(H.Response<Bi.E(~X)>, H.Response<H.Host<Bi.E(~X), X>>, z => H.Host.reply(~Bi.E(~X), ~X, Co.ports.of(~X, cs), as, z), M.stored(~X, ~T.Bytes(), Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, Con{q, asked}, row}), Ct.Table.issue(table, None{}, 0n, n), Some{b}), H.Response{Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, new), H.Answer.region{at}}, Na.loop.fresh(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, Con{q, asked}, row}, b, n))),
        Na.ok.fresh(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, Con{q, asked}, row}, b, n, ok), Wa.waits.none(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, new))}}}

# The request
# -----------

def ask.op(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +h: Nat, +n: Nat, +m: Maybe<&2, T.Bytes()>, e: {Raw.Raw.take(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), h, 0n, n) == m : Maybe<&2, T.Bytes()>}) -> {Co.One(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Raw.Raw.ask{h, 0n, n}) == Raw.Raw.asked(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), m, rs) : Maybe<&2, Raw.Raw.Host<X>>}:
  Equal.cong(Maybe<&2, T.Bytes()>, Maybe<&2, Raw.Raw.Host<X>>, z => Raw.Raw.asked(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), z, rs), Raw.Raw.take(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), h, 0n, n), m, e)

# what the loop makes of the bytes m
def asks(~X: Data, h: H.Host<Bi.E(~X), X>, +ps: H.Ports(), xs: Tr.Tree<Maybe<&2, H.Actor<X>>>, +e: Bi.E(~X), m: Maybe<&2, T.Bytes()>) -> H.Response<H.Host<Bi.E(~X), X>>:
  Maybe.default(&2, H.Response<H.Host<Bi.E(~X), X>>, Maybe.map(&2, T.Bytes(), H.Response<H.Host<Bi.E(~X), X>>, bs => H.Host.reply(~Bi.E(~X), ~X, ps, xs, Bi.ask(~X, e, bs)), m), H.Host.bad(~Bi.E(~X), ~X, h))

def expose(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, b: Maybe<&2, H.Backing>) -> H.Response<H.Host<Bi.E(~X), X>>:
  H.Host.expose(~Bi.E(~X), ~X, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Co.ports.of(~X, cs), as, b, o => c => m => H.Host.read(~X, as, read, z => size => Bi.local(~X, Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), z, size), o, c, m), bs => Bi.ask(~X, Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), bs))

def expose.is(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, b: Maybe<&2, H.Backing>) -> {expose(~X, ~read, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, b) == asks(~X, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Co.ports.of(~X, cs), as, Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Sp.sight(~X, ~read, Co.ports.of(~X, cs), as, Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), b)) : H.Response<H.Host<Bi.E(~X), X>>}:
  match b:
    case None{}: {==}
    case Some{H.Backing{_, _, _, _}}: {==}

def Asks(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +s: Maybe<&2, Lo.Spot>, +m: Maybe<&2, T.Bytes()>) -> Data:
  Co.Does(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, Lo.Low.asks(s, Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops)), asks(~X, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Co.ports.of(~X, cs), as, Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), m))

def heard.at(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +m: Maybe<&2, T.Bytes()>, +ok: Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})) ->
  Co.Heard(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, Raw.Raw.asked(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), m, rs), Lo.Wait.ask{}, Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, Nil{}), asks(~X, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Co.ports.of(~X, cs), as, Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), m)):
  match m:
    case None{}: {==}
    case Some{+q}:
      %Equal.sym(Maybe<&2, Raw.Raw.Host<X>>, Raw.Raw.asked(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Some{q}, rs), Raw.Raw.replied(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, Con{q, asked}, row}), head(List.drop(&2, T.Bytes(), rs, List.length(&2, T.Bytes(), asked)))), replied.is(~X, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, q)) :
        Co.Heard(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, _, Lo.Wait.ask{}, Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, Nil{}), asks(~X, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Co.ports.of(~X, cs), as, Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Some{q}))
      reply.at(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, q, List.drop(&2, T.Bytes(), rs, List.length(&2, T.Bytes(), asked)), {==}, ok)

def ask.at(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +b: Maybe<&2, H.Backing>, h: Sp.At(~X, ~read, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, b), +ok: Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), +w: Co.Waits(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, ops, Some{Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})})) ->
  Asks(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, Lo.Tabs.spot.at(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, Nil{}), b), Sp.sight(~X, ~read, Co.ports.of(~X, cs), as, Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), b)):
  match h:
    case Sp.Found.lost{Tuple{+es, +el}}:
      %Equal.sym(Maybe<&2, Lo.Spot>, Lo.Tabs.spot.at(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, Nil{}), b), None{}, es) : Asks(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, _, Sp.sight(~X, ~read, Co.ports.of(~X, cs), as, Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), b))
      %Equal.sym(Maybe<&2, T.Bytes()>, Sp.sight(~X, ~read, Co.ports.of(~X, cs), as, Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), b), None{}, el) : Asks(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, None{}, _)
      Co.Case2.now{Co.Case.bad{({==}, {==})}}
    case Sp.Found.here{+k, +n, +m, Co.Three{+es, +el, +et}}:
      %Equal.sym(Maybe<&2, Lo.Spot>, Lo.Tabs.spot.at(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, Nil{}), b), Some{Lo.Spot{k, n}}, es) : Asks(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, _, Sp.sight(~X, ~read, Co.ports.of(~X, cs), as, Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), b))
      %Equal.sym(Maybe<&2, T.Bytes()>, Sp.sight(~X, ~read, Co.ports.of(~X, cs), as, Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), b), m, el) : Asks(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, Some{Lo.Spot{k, n}}, _)
      Co.Case2.send{Co.Send{Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops), K.rev(Nat, Op.code(Raw.Raw.ask{k, 0n, n}), ops), Lo.Wait.ask{}, Raw.Raw.asked(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), m, rs), Co.Three{{==},
        Wa.waits.to(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, ops, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Raw.Raw.ask{k, 0n, n}, Raw.Raw.asked(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), m, rs), ask.op(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, k, n, m, et), w), heard.at(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, m, ok)}}}

# LAW: a request to the user
def ask.is(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +r: H.Range, +ok: Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), +w: Co.Waits(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, ops, Some{Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})})) -> Co.Does(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, Lo.Low.does(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops), H.Request.ask{r}), Co.Perform(~X, ~read, ~drive, ~restore, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), H.Request.ask{r})):
  +b = H.Range.lookup(r, Ct.Table.live(table))
  %Equal.sym(H.Response<H.Host<Bi.E(~X), X>>, expose(~X, ~read, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, b), asks(~X, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Co.ports.of(~X, cs), as, Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Sp.sight(~X, ~read, Co.ports.of(~X, cs), as, Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), b)), expose.is(~X, ~read, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, b)) : Co.Does(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, Lo.Low.does(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops), H.Request.ask{r}), _)
  %Sp.spot.ops(~X, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, ops, b) : Co.Does(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, Lo.Low.asks(_, Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops)), asks(~X, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Co.ports.of(~X, cs), as, Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Sp.sight(~X, ~read, Co.ports.of(~X, cs), as, Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), b)))
  ask.at(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, b, Sp.found.is(~X, ~read, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, r, ok), ok, w)
