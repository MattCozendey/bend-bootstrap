# The ranges of a message
# =======================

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
import ./low_fine.bend as Fi
import ./low_waits.bend as Wa
import ./low_named.bend as Na


# Each link copies
# ----------------

def Never(m: Maybe<&2, R.Reach>) -> Data:
  match m:
    case None{}: Unit
    case Some{+r}: {r == R.Reach.never{} : R.Reach}

def join.never(a: Maybe<&2, R.Reach>, b: Maybe<&2, R.Reach>, ha: Never(a), hb: Never(b)) -> Never(Ct.Reach.join(a, b)):
  match a b ha hb:
    case None{} None{} _ _: Unit{}
    case None{} Some{_} _ e: e
    case Some{_} None{} e _: e
    case Some{+x} Some{+y} e f:
      %Equal.sym(R.Reach, x, R.Reach.never{}, e) : {Ct.Reach.least(_, y) == R.Reach.never{} : R.Reach}
      {==}

def here.never(m: Maybe<&2, R.Reach>, h: Ta.Holds(R.Reach, m, r => {r == R.Reach.never{} : R.Reach})) -> Never(m):
  match m h:
    case None{} _: Unit{}
    case Some{_} Tuple{e, _}: e

def all.never(row: Tr.Tree<Maybe<&2, R.Reach>>, h: Ta.All(R.Reach, row, b => r => {r == R.Reach.never{} : R.Reach})) -> Never(Ct.Reach.all(row)):
  match row h:
    case Tr.Tree.none{} _: Unit{}
    case Tr.Tree.node{+m, +l, +r} Tuple{hm, Tuple{hl, hr}}:
      join.never(m, Ct.Reach.join(Ct.Reach.all(l), Ct.Reach.all(r)), here.never(m, hm), join.never(Ct.Reach.all(l), Ct.Reach.all(r), all.never(l, hl), all.never(r, hr)))

def never.is(m: Maybe<&2, R.Reach>, h: Never(m)) -> {Maybe.default(&2, R.Reach, m, R.Reach.never{}) == R.Reach.never{} : R.Reach}:
  match m h:
    case None{} _: {==}
    case Some{_} e: e

def row.never(m: Maybe<&2, Tr.Tree<Maybe<&2, R.Reach>>>, h: Ta.Holds(Tr.Tree<Maybe<&2, R.Reach>>, m, row => Ta.All(R.Reach, row, b => r => {r == R.Reach.never{} : R.Reach}))) -> Never(Maybe.bind(&2, Tr.Tree<Maybe<&2, R.Reach>>, R.Reach, m, Ct.Reach.all)):
  match m h:
    case None{} _: Unit{}
    case Some{+row} Tuple{e, _}: all.never(row, e)

# LAW: each slot gives a copy
def gives.never(+ls: Ct.Links(), +k: Nat, h: Rl.Links.are_copies(ls)) -> {Ct.Routes.gives(Ct.Routes.of(ls, Tr.Tree.none{}), k) == R.Reach.never{} : R.Reach}:
  +m = Tn.Tree.nat.get(~Tr.Tree<Maybe<&2, R.Reach>>, Ct.Routes.of(ls, Tr.Tree.none{}), k)
  never.is(Maybe.bind(&2, Tr.Tree<Maybe<&2, R.Reach>>, R.Reach, m, Ct.Reach.all), row.never(m, Ta.get.all(~Tr.Tree<Maybe<&2, R.Reach>>, Ct.Routes.of(ls, Tr.Tree.none{}), a => row => Ta.All(R.Reach, row, b => r => {r == R.Reach.never{} : R.Reach}), k, h)))

# After a range that is not there
# -------------------------------

def Ends(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +head: T.Bytes(), +d: Lo.Did) -> Data:
  Co.Ex(Lo.Tabs, t => Co.Ex(List<&2, H.Part>, r => K.P2({d == Lo.Did.say{t, H.Answer.output{head, r}} : Lo.Did}, Co.Waits(~X, ~read, ~drive, ~restore, f, g, Co.Tabs.ops(t), None{}))))

def more.dead(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +tail: List<&2, Q.Entry>, +k: Nat, +head: T.Bytes(), +a: Nat, +n: Nat, +h: T.Bytes(), t: Lo.Tabs, +rev: List<&2, H.Part>, w: Co.Waits(~X, ~read, ~drive, ~restore, f, g, Co.Tabs.ops(t), None{}),
  ih: @+t: Lo.Tabs -> @+rev: List<&2, H.Part> -> Co.Waits(~X, ~read, ~drive, ~restore, f, g, Co.Tabs.ops(t), None{}) -> Ends(~X, ~read, ~drive, ~restore, f, g, head, Lo.Low.parts(tail, k, head, t, rev))) ->
  Ends(~X, ~read, ~drive, ~restore, f, g, head, Lo.Low.part(Lo.Tabs.fresh(Lo.Tabs.push(t, [n, a, k, 5n]), n), h, u => p => Lo.Low.parts(tail, k, head, u, Con{p, rev}))):
  match t:
    case Lo.Tabs{+table, +held, +slots, +marks, +top, +size, +links, +rt, +ops}:
      +iss = Ct.Table.issue(table, None{}, 0n, n)
      +held2 = Tn.Tree.nat.add(~Nat, held, Ct.Table.dest(table), top)
      +o2 = K.rev(Nat, Op.code(Raw.Raw.copy{k, a, n}), ops)
      %Equal.sym(Lo.Named, Lo.Named.of(iss, held2, slots, marks, 1n+top, size, links, rt, o2), Lo.Named{Lo.Tabs{Na.Issued.table(iss), held2, slots, marks, 1n+top, size, links, rt, o2}, Na.Issued.site(iss)}, Na.named.issued(iss, held2, slots, marks, 1n+top, size, links, rt, o2)) :
        Ends(~X, ~read, ~drive, ~restore, f, g, head, Lo.Low.part(_, h, u => p => Lo.Low.parts(tail, k, head, u, Con{p, rev})))
      ih(Lo.Tabs{Na.Issued.table(iss), held2, slots, marks, 1n+top, size, links, rt, o2})(Con{H.Part{Na.Issued.site(iss), h}, rev})(Wa.waits.one(~X, ~read, ~drive, ~restore, f, g, ops, None{}, Raw.Raw.copy{k, a, n}, w))

# LAW: low still answers with ranges, and stops at its next message
def parts.dead(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, entries: List<&2, Q.Entry>, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +k: Nat, +head: T.Bytes(), +t: Lo.Tabs, +rev: List<&2, H.Part>, +w: Co.Waits(~X, ~read, ~drive, ~restore, f, g, Co.Tabs.ops(t), None{})) ->
  Ends(~X, ~read, ~drive, ~restore, f, g, head, Lo.Low.parts(entries, k, head, t, rev)):
  match entries:
    case Nil{}: (t, (List.reverse(&2, H.Part, rev), ({==}, w)))
    case Con{Q.Entry{0n, 0n, Con{+b, +bs}}, tail}: parts.dead(~X, ~read, ~drive, ~restore, tail, f, g, k, head, t, Con{H.Part{H.Range{0n, 0n, 0n, 0n}, Con{b, bs}}, rev}, w)
    case Con{Q.Entry{0n, 0n, Nil{}}, +tail}: more.dead(~X, ~read, ~drive, ~restore, f, g, tail, k, head, 0n, 0n, Nil{}, t, rev, w, +t => +rev => w => parts.dead(~X, ~read, ~drive, ~restore, tail, f, g, k, head, t, rev, w))
    case Con{Q.Entry{0n, 1n+(+n), +h}, +tail}: more.dead(~X, ~read, ~drive, ~restore, f, g, tail, k, head, 0n, 1n+n, h, t, rev, w, +t => +rev => w => parts.dead(~X, ~read, ~drive, ~restore, tail, f, g, k, head, t, rev, w))
    case Con{Q.Entry{1n+(+a), +n, +h}, +tail}: more.dead(~X, ~read, ~drive, ~restore, f, g, tail, k, head, 1n+a, n, h, t, rev, w, +t => +rev => w => parts.dead(~X, ~read, ~drive, ~restore, tail, f, g, k, head, t, rev, w))

# The ranges
# ----------

# what the loop makes of what it has published, when the machine waits again
def land(~X: Data, +ps: H.Ports(), +old: Tr.Tree<Maybe<&2, H.Actor<X>>>, +k: Nat, +y: X, +x: X, r: H.Response<Bi.E(~X)>) -> H.Response<H.Host<Bi.E(~X), X>>:
  H.Host.landed(~Bi.E(~X), ~X, ps, old, k, y, x, r)


def Alls(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +old: Tr.Tree<Maybe<&2, H.Actor<X>>>, +k: Nat, +y: X, +z: X, +head: T.Bytes(), +rev: List<&2, H.Part>, +entries: List<&2, Q.Entry>) -> Data:
  Co.Same(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, Lo.Low.parts(entries, k, head, Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops), rev), land(~X, Co.ports.of(~X, cs), old, k, y, z, Bi.publish.all(~X, ~read, entries, z, Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), k, head, rev)))

def One(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +old: Tr.Tree<Maybe<&2, H.Actor<X>>>, +k: Nat, +y: X, +z: X, +head: T.Bytes(), +rev: List<&2, H.Part>, +tail: List<&2, Q.Entry>, +a: Nat, +n: Nat, +h: T.Bytes(), +re: R.Reach, +m: Maybe<&2, T.Bytes()>) -> Data:
  Co.Same(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, Lo.Low.part(Lo.Tabs.fresh(Lo.Tabs.push(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops), [n, a, k, 5n]), n), h, u => p => Lo.Low.parts(tail, k, head, u, Con{p, rev})),
    land(~X, Co.ports.of(~X, cs), old, k, y, z, M.publish.next(~X, ~T.Bytes(), Bi.publish.one(~X, Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), k, a, n, re, m), h, next => part => Bi.publish.all(~X, ~read, tail, z, next, k, head, Con{part, rev}))))

def dead.same(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +head: T.Bytes(), +d: Lo.Did, +r: H.Response<H.Host<Bi.E(~X), X>>, wrong: Co.Wrong(~X, r), h: Ends(~X, ~read, ~drive, ~restore, f, g, head, d)) -> Co.Same(~X, ~read, ~drive, ~restore, f, g, d, r):
  match h:
    case Tuple{+t, Tuple{+ps, Tuple{e, w}}}: Co.Case.doom{Co.Doom{t, H.Answer.output{head, ps}, Co.Four{e, wrong, {==}, w}}}

def copy.op(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +k: Nat, +z: X, +a: Nat, +n: Nat, +m: Maybe<&2, T.Bytes()>, es: {Tn.Tree.nat.get(~Raw.Raw.Slot<X>, ss, k) == Some{Raw.Raw.Slot.idle{z}} : Maybe<&2, Raw.Raw.Slot<X>>}, em: {read(z)(a)(n) == m : Maybe<&2, T.Bytes()>}) ->
  {Co.One(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Raw.Raw.copy{k, a, n}) == Maybe.bind(&2, T.Bytes(), Raw.Raw.Host<X>, m, bs => Raw.Raw.hold(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), bs, Nil{})) : Maybe<&2, Raw.Raw.Host<X>>}:
  %em : {Raw.Raw.copied(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Tn.Tree.nat.get(~Raw.Raw.Slot<X>, ss, k), x => read(x)(a)(n)) == Maybe.bind(&2, T.Bytes(), Raw.Raw.Host<X>, _, bs => Raw.Raw.hold(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), bs, Nil{})) : Maybe<&2, Raw.Raw.Host<X>>}
  %Equal.sym(Maybe<&2, Raw.Raw.Slot<X>>, Tn.Tree.nat.get(~Raw.Raw.Slot<X>, ss, k), Some{Raw.Raw.Slot.idle{z}}, es) :
    {Raw.Raw.copied(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), _, x => read(x)(a)(n)) == Maybe.bind(&2, T.Bytes(), Raw.Raw.Host<X>, read(z)(a)(n), bs => Raw.Raw.hold(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), bs, Nil{})) : Maybe<&2, Raw.Raw.Host<X>>}
  {==}

def tail.dead(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +old: Tr.Tree<Maybe<&2, H.Actor<X>>>, +k: Nat, +y: X, +z: X, +head: T.Bytes(), +rev: List<&2, H.Part>, +tail: List<&2, Q.Entry>, +a: Nat, +n: Nat, +h: T.Bytes(), w: Co.Waits(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, K.rev(Nat, Op.code(Raw.Raw.copy{k, a, n}), ops), None{})) ->
  Ends(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, head, Lo.Low.part(Lo.Tabs.fresh(Lo.Tabs.push(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops), [n, a, k, 5n]), n), h, u => p => Lo.Low.parts(tail, k, head, u, Con{p, rev}))):
  %Equal.sym(Lo.Named, Lo.Tabs.fresh(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, K.rev(Nat, Op.code(Raw.Raw.copy{k, a, n}), ops)), n), Lo.Named{Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Na.fresh(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, Nil{}, n), K.rev(Nat, Op.code(Raw.Raw.copy{k, a, n}), ops)), Na.site(table, n)}, Na.low.fresh(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, K.rev(Nat, Op.code(Raw.Raw.copy{k, a, n}), ops), Nil{}, n)) :
    Ends(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, head, Lo.Low.part(_, h, u => p => Lo.Low.parts(tail, k, head, u, Con{p, rev})))
  parts.dead(~X, ~read, ~drive, ~restore, tail, Co.Fix{roles, x, i, rs, ls}, g, k, head, Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Na.fresh(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, Nil{}, n), K.rev(Nat, Op.code(Raw.Raw.copy{k, a, n}), ops)), Con{H.Part{Na.site(table, n), h}, rev}, w)

def one.is(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +old: Tr.Tree<Maybe<&2, H.Actor<X>>>, +k: Nat, +y: X, +z: X, +head: T.Bytes(), +rev: List<&2, H.Part>, +tail: List<&2, Q.Entry>, +a: Nat, +n: Nat, +h: T.Bytes(), m: Maybe<&2, T.Bytes()>, ok: Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), w: Co.Waits(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, K.rev(Nat, Op.code(Raw.Raw.copy{k, a, n}), ops), Maybe.bind(&2, T.Bytes(), Raw.Raw.Host<X>, m, bs => Raw.Raw.hold(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), bs, Nil{}))),
  ih: @+table: Ct.Table -> @+ps: Tr.Tree<Maybe<&2, Co.Priv>> -> @+hs: Tr.Tree<Maybe<&2, Co.Hold>> -> @+top: Nat -> @+ops: List<&2, Nat> -> @+rev: List<&2, H.Part> -> Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}) -> Co.Waits(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, ops, Some{Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})}) -> Alls(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, old, k, y, z, head, rev, tail)) -> One(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, old, k, y, z, head, rev, tail, a, n, h, R.Reach.never{}, m):
  match m:
    case None{}:
      dead.same(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, head, Lo.Low.part(Lo.Tabs.fresh(Lo.Tabs.push(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops), [n, a, k, 5n]), n), h, u => p => Lo.Low.parts(tail, k, head, u, Con{p, rev})),
        land(~X, Co.ports.of(~X, cs), old, k, y, z, M.publish.next(~X, ~T.Bytes(), Bi.publish.one(~X, Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), k, a, n, R.Reach.never{}, None{}), h, next => part => Bi.publish.all(~X, ~read, tail, z, next, k, head, Con{part, rev}))), {==},
        tail.dead(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, old, k, y, z, head, rev, tail, a, n, h, w))
    case Some{+bs}:
      %Equal.sym(Lo.Named, Lo.Tabs.fresh(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, K.rev(Nat, Op.code(Raw.Raw.copy{k, a, n}), ops)), n), Lo.Named{Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Na.fresh(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, bs, n), K.rev(Nat, Op.code(Raw.Raw.copy{k, a, n}), ops)), Na.site(table, n)}, Na.low.fresh(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, K.rev(Nat, Op.code(Raw.Raw.copy{k, a, n}), ops), bs, n)) :
        Co.Same(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, Lo.Low.part(_, h, u => p => Lo.Low.parts(tail, k, head, u, Con{p, rev})),
          land(~X, Co.ports.of(~X, cs), old, k, y, z, M.publish.next(~X, ~T.Bytes(), M.stored(~X, ~T.Bytes(), Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Ct.Table.issue(table, None{}, 0n, n), Some{bs}), h, next => part => Bi.publish.all(~X, ~read, tail, z, next, k, head, Con{part, rev}))))
      %Equal.sym(H.Response<Bi.E(~X)>, M.stored(~X, ~T.Bytes(), Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Ct.Table.issue(table, None{}, 0n, n), Some{bs}), H.Response{Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Na.fresh(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, bs, n)), H.Answer.region{Na.site(table, n)}}, Na.loop.fresh(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, bs, n)) :
        Co.Same(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, Lo.Low.parts(tail, k, head, Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Na.fresh(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, bs, n), K.rev(Nat, Op.code(Raw.Raw.copy{k, a, n}), ops)), Con{H.Part{Na.site(table, n), h}, rev}),
          land(~X, Co.ports.of(~X, cs), old, k, y, z, M.publish.next(~X, ~T.Bytes(), _, h, next => part => Bi.publish.all(~X, ~read, tail, z, next, k, head, Con{part, rev}))))
      ih(Na.Issued.table(Ct.Table.issue(table, None{}, 0n, n)))(Tn.Tree.nat.add(~Co.Priv, ps, Ct.Table.dest(table), Co.Priv{top, bs}))(Tn.Tree.nat.add(~Co.Hold, hs, top, Co.Hold{bs, Ct.Table.dest(table)}))(1n+top)(K.rev(Nat, Op.code(Raw.Raw.copy{k, a, n}), ops))(Con{H.Part{Na.site(table, n), h}, rev})(Na.ok.fresh(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, bs, n, ok))(
        (%Na.raw.fresh(~X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, Nil{}, Nil{}, bs, n, Nil{}) : Co.Waits(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, K.rev(Nat, Op.code(Raw.Raw.copy{k, a, n}), ops), _); w))

def step.one(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +old: Tr.Tree<Maybe<&2, H.Actor<X>>>, +k: Nat, +y: X, +z: X, +head: T.Bytes(), +rev: List<&2, H.Part>, +tail: List<&2, Q.Entry>, +a: Nat, +n: Nat, +h: T.Bytes(), +never: {Ct.Routes.gives(Ct.Routes.of(ls, Tr.Tree.none{}), k) == R.Reach.never{} : R.Reach}, +es: {Tn.Tree.nat.get(~Raw.Raw.Slot<X>, ss, k) == Some{Raw.Raw.Slot.idle{z}} : Maybe<&2, Raw.Raw.Slot<X>>}, +ok: Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), +w: Co.Waits(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, ops, Some{Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})}),
  ih: @+table: Ct.Table -> @+ps: Tr.Tree<Maybe<&2, Co.Priv>> -> @+hs: Tr.Tree<Maybe<&2, Co.Hold>> -> @+top: Nat -> @+ops: List<&2, Nat> -> @+rev: List<&2, H.Part> -> Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}) -> Co.Waits(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, ops, Some{Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})}) -> Alls(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, old, k, y, z, head, rev, tail)) -> One(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, old, k, y, z, head, rev, tail, a, n, h, M.gives(~X, ~T.Bytes(), Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), k), read(z)(a)(n)):
  +m = read(z)(a)(n)
  %Equal.sym(R.Reach, Ct.Routes.gives(Ct.Routes.of(ls, Tr.Tree.none{}), k), R.Reach.never{}, never) : One(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, old, k, y, z, head, rev, tail, a, n, h, _, m)
  one.is(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, old, k, y, z, head, rev, tail, a, n, h, m, ok, Wa.waits.to(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, ops, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Raw.Raw.copy{k, a, n}, Maybe.bind(&2, T.Bytes(), Raw.Raw.Host<X>, m, bs => Raw.Raw.hold(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), bs, Nil{})), copy.op(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, k, z, a, n, m, es, {==}), w), ih)

# LAW: the ranges of a message are copies, for the loop and for the raw host
def parts.is(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, entries: List<&2, Q.Entry>, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +old: Tr.Tree<Maybe<&2, H.Actor<X>>>, +k: Nat, +y: X, +z: X, +head: T.Bytes(), +rev: List<&2, H.Part>, +ea: {Tn.Tree.nat.add(~H.Actor<X>, old, k, H.Actor{z, None{}}) == as : Tr.Tree<Maybe<&2, H.Actor<X>>>},
  +never: {Ct.Routes.gives(Ct.Routes.of(ls, Tr.Tree.none{}), k) == R.Reach.never{} : R.Reach}, +es: {Tn.Tree.nat.get(~Raw.Raw.Slot<X>, ss, k) == Some{Raw.Raw.Slot.idle{z}} : Maybe<&2, Raw.Raw.Slot<X>>}, +ok: Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), +w: Co.Waits(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, ops, Some{Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})})) -> Alls(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, old, k, y, z, head, rev, entries):
  match entries:
    case Nil{}:
      +out = List.reverse(&2, H.Part, rev)
      Co.Case.say{Co.Said{Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops, H.Answer.output{head, out}, Co.Four{{==},
        Equal.cong(Tr.Tree<Maybe<&2, H.Actor<X>>>, H.Response<H.Host<Bi.E(~X), X>>, q => H.Response{H.Host{Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Co.ports.of(~X, cs), q}, H.Answer.output{head, out}}, Tn.Tree.nat.add(~H.Actor<X>, old, k, H.Actor{z, None{}}), as, ea), ok, w}}}
    case Con{Q.Entry{0n, 0n, Con{+b, +bs}}, tail}: parts.is(~X, ~read, ~drive, ~restore, tail, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, old, k, y, z, head, Con{H.Part{H.Range{0n, 0n, 0n, 0n}, Con{b, bs}}, rev}, ea, never, es, ok, w)
    case Con{Q.Entry{0n, 0n, Nil{}}, +tail}: step.one(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, old, k, y, z, head, rev, tail, 0n, 0n, Nil{}, never, es, ok, w, +table => +ps => +hs => +top => +ops => +rev => ok => w => parts.is(~X, ~read, ~drive, ~restore, tail, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, old, k, y, z, head, rev, ea, never, es, ok, w))
    case Con{Q.Entry{0n, 1n+(+n), +h}, +tail}: step.one(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, old, k, y, z, head, rev, tail, 0n, 1n+n, h, never, es, ok, w, +table => +ps => +hs => +top => +ops => +rev => ok => w => parts.is(~X, ~read, ~drive, ~restore, tail, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, old, k, y, z, head, rev, ea, never, es, ok, w))
    case Con{Q.Entry{1n+(+a), +n, +h}, +tail}: step.one(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, old, k, y, z, head, rev, tail, 1n+a, n, h, never, es, ok, w, +table => +ps => +hs => +top => +ops => +rev => ok => w => parts.is(~X, ~read, ~drive, ~restore, tail, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, old, k, y, z, head, rev, ea, never, es, ok, w))
