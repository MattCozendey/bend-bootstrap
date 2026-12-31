# A new private range, in the loop, in the tables of low and in the raw host
# ==========================================================================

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


def Issued.table(i: Ct.Issued) -> Ct.Table:
  match i:
    case Ct.Issued{t, _}: t

def Issued.site(i: Ct.Issued) -> H.Range:
  match i:
    case Ct.Issued{_, r}: r

# the range of n bytes in the table
def site(k: Ct.Table, n: Nat) -> H.Range:
  Issued.site(Ct.Table.issue(k, None{}, 0n, n))

# the core with a new handle for the bytes bs, in a range of n bytes
def fresh(-X: Data, k: Co.Core<X>, +bs: T.Bytes(), n: Nat) -> Co.Core<X>:
  match k:
    case Co.Core{+table, ps, hs, cs, as, ss, marks, +top, asked, row}:
      Co.Core{Issued.table(Ct.Table.issue(table, None{}, 0n, n)), Tn.Tree.nat.add(~Co.Priv, ps, Ct.Table.dest(table), Co.Priv{top, bs}), Tn.Tree.nat.add(~Co.Hold, hs, top, Co.Hold{bs, Ct.Table.dest(table)}), cs, as, ss, marks, 1n+top, asked, row}

# the core with one more range for the input
def again(-X: Data, i: T.Bytes(), k: Co.Core<X>, n: Nat) -> Co.Core<X>:
  match k:
    case Co.Core{+table, ps, hs, cs, as, ss, marks, top, asked, row}:
      Co.Core{Issued.table(Ct.Table.issue(table, None{}, 0n, n)), Tn.Tree.nat.add(~Co.Priv, ps, Ct.Table.dest(table), Co.Priv{0n, i}), hs, cs, as, ss, marks, top, asked, row}

def input.of(-X: Data, f: Co.Fix<X>) -> T.Bytes():
  match f:
    case Co.Fix{_, _, i, _, _}: i

def table.of(-X: Data, k: Co.Core<X>) -> Ct.Table:
  match k:
    case Co.Core{table, _, _, _, _, _, _, _, _, _}: table

def named.issued(iss: Ct.Issued, +held: Tr.Tree<Maybe<&2, Nat>>, +slots: Tr.Tree<Maybe<&2, Lo.Slot>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +size: Nat, +ls: Ct.Links(), +rt: Ct.Routes(), +ops: List<&2, Nat>) ->
  {Lo.Named.of(iss, held, slots, marks, top, size, ls, rt, ops) == Lo.Named{Lo.Tabs{Issued.table(iss), held, slots, marks, top, size, ls, rt, ops}, Issued.site(iss)} : Lo.Named}:
  match iss:
    case Ct.Issued{_, _}: {==}

# LAW: low names the newest handle
def low.fresh(~X: Data, f: Co.Fix<X>, k: Co.Core<X>, +ops: List<&2, Nat>, +bs: T.Bytes(), +n: Nat) ->
  {Lo.Tabs.fresh(Co.tabs.of(~X, f, k, ops), n) == Lo.Named{Co.tabs.of(~X, f, fresh(X, k, bs, n), ops), site(table.of(X, k), n)} : Lo.Named}:
  match f k:
    case Co.Fix{+roles, +x, +i, +rs, +ls} Co.Core{+table, +ps, +hs, +cs, +as, +ss, +marks, +top, +asked, +row}:
      +iss = Ct.Table.issue(table, None{}, 0n, n)
      +rt = Ct.Routes.of(ls, Tr.Tree.none{})
      Equal.trans(Lo.Named, Lo.Named.of(iss, Tn.Tree.nat.add(~Nat, Co.held.of(ps), Ct.Table.dest(table), top), Co.slots.of(~X, cs), marks, 1n+top, Raw.Raw.size(i), ls, rt, ops),
        Lo.Named{Lo.Tabs{Issued.table(iss), Tn.Tree.nat.add(~Nat, Co.held.of(ps), Ct.Table.dest(table), top), Co.slots.of(~X, cs), marks, 1n+top, Raw.Raw.size(i), ls, rt, ops}, Issued.site(iss)},
        Lo.Named{Lo.Tabs{Issued.table(iss), Co.held.of(Tn.Tree.nat.add(~Co.Priv, ps, Ct.Table.dest(table), Co.Priv{top, bs})), Co.slots.of(~X, cs), marks, 1n+top, Raw.Raw.size(i), ls, rt, ops}, Issued.site(iss)},
        named.issued(iss, Tn.Tree.nat.add(~Nat, Co.held.of(ps), Ct.Table.dest(table), top), Co.slots.of(~X, cs), marks, 1n+top, Raw.Raw.size(i), ls, rt, ops),
        Equal.cong(Tr.Tree<Maybe<&2, Nat>>, Lo.Named, z => Lo.Named{Lo.Tabs{Issued.table(iss), z, Co.slots.of(~X, cs), marks, 1n+top, Raw.Raw.size(i), ls, rt, ops}, Issued.site(iss)},
          Tn.Tree.nat.add(~Nat, Co.held.of(ps), Ct.Table.dest(table), top), Co.held.of(Tn.Tree.nat.add(~Co.Priv, ps, Ct.Table.dest(table), Co.Priv{top, bs})),
          Equal.sym(Tr.Tree<Maybe<&2, Nat>>, Co.held.of(Tn.Tree.nat.add(~Co.Priv, ps, Ct.Table.dest(table), Co.Priv{top, bs})), Tn.Tree.nat.add(~Nat, Co.held.of(ps), Ct.Table.dest(table), top), Tm.add.is(~Co.Priv, ~Nat, ~Co.Priv.handle, ps, Ct.Table.dest(table), Co.Priv{top, bs}))))

# LAW: low names the input again
def low.again(~X: Data, f: Co.Fix<X>, k: Co.Core<X>, +ops: List<&2, Nat>) ->
  {Lo.Low.first(Co.tabs.of(~X, f, k, ops)) == Lo.Named{Co.tabs.of(~X, f, again(X, input.of(X, f), k, Raw.Raw.size(input.of(X, f))), ops), site(table.of(X, k), Raw.Raw.size(input.of(X, f)))} : Lo.Named}:
  match f k:
    case Co.Fix{+roles, +x, +i, +rs, +ls} Co.Core{+table, +ps, +hs, +cs, +as, +ss, +marks, +top, +asked, +row}:
      +n = Raw.Raw.size(i)
      +iss = Ct.Table.issue(table, None{}, 0n, n)
      +rt = Ct.Routes.of(ls, Tr.Tree.none{})
      Equal.trans(Lo.Named, Lo.Named.of(iss, Tn.Tree.nat.add(~Nat, Co.held.of(ps), Ct.Table.dest(table), 0n), Co.slots.of(~X, cs), marks, top, n, ls, rt, ops),
        Lo.Named{Lo.Tabs{Issued.table(iss), Tn.Tree.nat.add(~Nat, Co.held.of(ps), Ct.Table.dest(table), 0n), Co.slots.of(~X, cs), marks, top, n, ls, rt, ops}, Issued.site(iss)},
        Lo.Named{Lo.Tabs{Issued.table(iss), Co.held.of(Tn.Tree.nat.add(~Co.Priv, ps, Ct.Table.dest(table), Co.Priv{0n, i})), Co.slots.of(~X, cs), marks, top, n, ls, rt, ops}, Issued.site(iss)},
        named.issued(iss, Tn.Tree.nat.add(~Nat, Co.held.of(ps), Ct.Table.dest(table), 0n), Co.slots.of(~X, cs), marks, top, n, ls, rt, ops),
        Equal.cong(Tr.Tree<Maybe<&2, Nat>>, Lo.Named, z => Lo.Named{Lo.Tabs{Issued.table(iss), z, Co.slots.of(~X, cs), marks, top, n, ls, rt, ops}, Issued.site(iss)},
          Tn.Tree.nat.add(~Nat, Co.held.of(ps), Ct.Table.dest(table), 0n), Co.held.of(Tn.Tree.nat.add(~Co.Priv, ps, Ct.Table.dest(table), Co.Priv{0n, i})),
          Equal.sym(Tr.Tree<Maybe<&2, Nat>>, Co.held.of(Tn.Tree.nat.add(~Co.Priv, ps, Ct.Table.dest(table), Co.Priv{0n, i})), Tn.Tree.nat.add(~Nat, Co.held.of(ps), Ct.Table.dest(table), 0n), Tm.add.is(~Co.Priv, ~Nat, ~Co.Priv.handle, ps, Ct.Table.dest(table), Co.Priv{0n, i}))))

def stored.issued(~X: Data, iss: Ct.Issued, +p: M.Plan<X, T.Bytes()>, +l: Ct.Net, +old: Ct.Table, +m: Tr.Tree<Maybe<&2, T.Bytes()>>, +rs: List<&2, T.Bytes()>, +seen: List<&2, T.Bytes()>, +bs: T.Bytes()) ->
  {M.stored(~X, ~T.Bytes(), M.Env{p, l, M.Mail{old, m}, rs, seen}, iss, Some{bs}) == H.Response{M.Env{p, l, M.Mail{Issued.table(iss), Tn.Tree.nat.add(~T.Bytes(), m, Ct.Table.dest(old), bs)}, rs, seen}, H.Answer.region{Issued.site(iss)}} : H.Response<Bi.E(~X)>}:
  match iss:
    case Ct.Issued{_, _}: {==}

# LAW: the loop stores the bytes at the new range
def loop.stored(~X: Data, +iss: Ct.Issued, +p: M.Plan<X, T.Bytes()>, +l: Ct.Net, +old: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +rs: List<&2, T.Bytes()>, +seen: List<&2, T.Bytes()>, +h: Nat, +bs: T.Bytes()) ->
  {M.stored(~X, ~T.Bytes(), M.Env{p, l, M.Mail{old, Co.mem.of(ps)}, rs, seen}, iss, Some{bs})
    == H.Response{M.Env{p, l, M.Mail{Issued.table(iss), Co.mem.of(Tn.Tree.nat.add(~Co.Priv, ps, Ct.Table.dest(old), Co.Priv{h, bs}))}, rs, seen}, H.Answer.region{Issued.site(iss)}} : H.Response<Bi.E(~X)>}:
  %Equal.sym(Tr.Tree<Maybe<&2, T.Bytes()>>, Co.mem.of(Tn.Tree.nat.add(~Co.Priv, ps, Ct.Table.dest(old), Co.Priv{h, bs})), Tn.Tree.nat.add(~T.Bytes(), Co.mem.of(ps), Ct.Table.dest(old), bs), Tm.add.is(~Co.Priv, ~T.Bytes(), ~Co.Priv.bytes, ps, Ct.Table.dest(old), Co.Priv{h, bs})) :
    {M.stored(~X, ~T.Bytes(), M.Env{p, l, M.Mail{old, Co.mem.of(ps)}, rs, seen}, iss, Some{bs}) == H.Response{M.Env{p, l, M.Mail{Issued.table(iss), _}, rs, seen}, H.Answer.region{Issued.site(iss)}} : H.Response<Bi.E(~X)>}
  stored.issued(~X, iss, p, l, old, Co.mem.of(ps), rs, seen, bs)

def loop.fresh(~X: Data, f: Co.Fix<X>, k: Co.Core<X>, +bs: T.Bytes(), +n: Nat) ->
  {M.stored(~X, ~T.Bytes(), Co.env.of(~X, f, k), Ct.Table.issue(table.of(X, k), None{}, 0n, n), Some{bs}) == H.Response{Co.env.of(~X, f, fresh(X, k, bs, n)), H.Answer.region{site(table.of(X, k), n)}} : H.Response<Bi.E(~X)>}:
  match f k:
    case Co.Fix{+roles, +x, +i, +rs, +ls} Co.Core{+table, +ps, +hs, +cs, +as, +ss, +marks, +top, +asked, +row}:
      loop.stored(~X, Ct.Table.issue(table, None{}, 0n, n), M.Plan{roles, Ct.Routes.of(ls, Tr.Tree.none{}), x, i, rs}, Ct.Net{ls, Rl.Seen.fate(row)}, table, ps, List.drop(&2, T.Bytes(), rs, List.length(&2, T.Bytes(), asked)), asked, top, bs)

def loop.again(~X: Data, f: Co.Fix<X>, k: Co.Core<X>, +n: Nat) ->
  {M.stored(~X, ~T.Bytes(), Co.env.of(~X, f, k), Ct.Table.issue(table.of(X, k), None{}, 0n, n), Some{input.of(X, f)}) == H.Response{Co.env.of(~X, f, again(X, input.of(X, f), k, n)), H.Answer.region{site(table.of(X, k), n)}} : H.Response<Bi.E(~X)>}:
  match f k:
    case Co.Fix{+roles, +x, +i, +rs, +ls} Co.Core{+table, +ps, +hs, +cs, +as, +ss, +marks, +top, +asked, +row}:
      loop.stored(~X, Ct.Table.issue(table, None{}, 0n, n), M.Plan{roles, Ct.Routes.of(ls, Tr.Tree.none{}), x, i, rs}, Ct.Net{ls, Rl.Seen.fate(row)}, table, ps, List.drop(&2, T.Bytes(), rs, List.length(&2, T.Bytes(), asked)), asked, 0n, i)

# LAW: the raw host holds the bytes at its newest handle
def raw.fresh(~X: Data, k: Co.Core<X>, +j: T.Bytes(), +out: List<&2, Nat>, +bs: T.Bytes(), +n: Nat, +ns: List<&2, Nat>) ->
  {Raw.Raw.hold(~X, Co.raw.with(X, k, j, out), bs, ns) == Some{Co.raw.with(X, fresh(X, k, bs, n), j, List.append(&2, Nat, out, ns))} : Maybe<&2, Raw.Raw.Host<X>>}:
  match k:
    case Co.Core{+table, +ps, +hs, +cs, +as, +ss, +marks, +top, +asked, +row}:
      %Equal.sym(Tr.Tree<Maybe<&2, T.Bytes()>>, Co.bytes.of(Tn.Tree.nat.add(~Co.Hold, hs, top, Co.Hold{bs, Ct.Table.dest(table)})), Tn.Tree.nat.add(~T.Bytes(), Co.bytes.of(hs), top, bs), Tm.add.is(~Co.Hold, ~T.Bytes(), ~Co.Hold.bytes, hs, top, Co.Hold{bs, Ct.Table.dest(table)})) :
        {Raw.Raw.hold(~X, Co.raw.with(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, j, out), bs, ns) == Some{Raw.Raw.Host{ss, _, 1n+top, j, asked, row, List.append(&2, Nat, out, ns)}} : Maybe<&2, Raw.Raw.Host<X>>}
      {==}

def raw.again(-X: Data, i: T.Bytes(), k: Co.Core<X>, -j: T.Bytes(), -out: List<&2, Nat>, n: Nat) -> {Co.raw.with(X, k, j, out) == Co.raw.with(X, again(X, i, k, n), j, out) : Raw.Raw.Host<X>}:
  match k:
    case Co.Core{+table, +ps, +hs, +cs, +as, +ss, +marks, +top, +asked, +row}: {==}

# The invariant
# -------------

def issue.free(table: Ct.Table, +n: Nat, h: Ta.All(H.Backing, Ct.Table.live(table), Co.Free)) -> Ta.All(H.Backing, Ct.Table.live(Issued.table(Ct.Table.issue(table, None{}, 0n, n))), Co.Free):
  match table:
    case Ct.Table{+live, Nil{}, +next, +stamp, +top}: Ta.set.all(~H.Backing, live, Co.Free, next, Some{H.Backing{None{}, stamp, top, n}}, ({==}, Unit{}), h)
    case Ct.Table{+live, Con{+i, _}, _, +stamp, +top}: Ta.set.all(~H.Backing, live, Co.Free, i, Some{H.Backing{None{}, stamp, top, n}}, ({==}, Unit{}), h)

def ok.fresh(~X: Data, f: Co.Fix<X>, k: Co.Core<X>, +bs: T.Bytes(), +n: Nat, h: Co.Ok(~X, f, k)) -> Co.Ok(~X, f, fresh(X, k, bs, n)):
  match f k h:
    case Co.Fix{+roles, +x, +i, +rs, +ls} Co.Core{+table, +ps, +hs, +cs, +as, +ss, +marks, 0n, +asked, +row} Co.Fine{_, _, lt, _, _, _, _}: K.ff(Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, fresh(X, Co.Core{table, ps, hs, cs, as, ss, marks, 0n, asked, row}, bs, n)), lt)
    case Co.Fix{+roles, +x, +i, +rs, +ls} Co.Core{+table, +ps, +hs, +cs, +as, +ss, +marks, 1n+(+top), +asked, +row} Co.Fine{privs, input, lt, cells, covers, actors, frees}:
      Co.Fine{Fi.new.all(i, hs, top, ps, Ct.Table.dest(table), bs, privs),
        Equal.trans(Maybe<&2, Co.Hold>, Tn.Tree.nat.get(~Co.Hold, Tn.Tree.nat.add(~Co.Hold, hs, 1n+top, Co.Hold{bs, Ct.Table.dest(table)}), 0n), Tn.Tree.nat.get(~Co.Hold, hs, 0n), Some{Co.Hold{i, 0n}}, Tp.get.other(~Co.Hold, hs, 1n+top, 0n, Co.Hold{bs, Ct.Table.dest(table)}, {==}), input),
        {==}, cells, covers, actors, issue.free(table, n, frees)}

def ok.again(~X: Data, f: Co.Fix<X>, k: Co.Core<X>, +n: Nat, h: Co.Ok(~X, f, k)) -> Co.Ok(~X, f, again(X, input.of(X, f), k, n)):
  match f k h:
    case Co.Fix{+roles, +x, +i, +rs, +ls} Co.Core{+table, +ps, +hs, +cs, +as, +ss, +marks, +top, +asked, +row} Co.Fine{privs, input, lt, cells, covers, actors, frees}:
      Co.Fine{Ta.set.all(~Co.Priv, ps, Co.PrivOk(i, hs, top), Ct.Table.dest(table), Some{Co.Priv{0n, i}}, ({==}, Unit{}), privs), input, lt, cells, covers, actors, issue.free(table, n, frees)}
