# A private range, for the loop, for low and for the raw host
# ===========================================================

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


# what the loop reads at a range
def sight(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, +ps: H.Ports(), xs: Tr.Tree<Maybe<&2, H.Actor<X>>>, e: Bi.E(~X), b: Maybe<&2, H.Backing>) -> Maybe<&2, T.Bytes()>:
  match b:
    case None{}: None{}
    case Some{H.Backing{owner, _, a, n}}: H.Host.public(owner, ps, o => c => m => H.Host.read(~X, xs, read, x => size => Bi.local(~X, e, x, size), o, c, m), a, n)

type Found<-Lost: Data, -Here: @-h: Nat -> @-n: Nat -> @-m: Maybe<&2, T.Bytes()> -> Data> is Data:
  Found.lost{e: Lost}
  Found.here{h: Nat, n: Nat, m: Maybe<&2, T.Bytes()>, e: Here(h)(n)(m)}

# lost: neither low nor the loop has bytes there. here: the loop reads what the raw host takes from the handle
def At(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +b: Maybe<&2, H.Backing>) -> Data:
  Found<K.P2({Lo.Tabs.spot.at(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, Nil{}), b) == None{} : Maybe<&2, Lo.Spot>}, {sight(~X, ~read, Co.ports.of(~X, cs), as, Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), b) == None{} : Maybe<&2, T.Bytes()>}),
    h => n => m => Co.Three<{Lo.Tabs.spot.at(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, Nil{}), b) == Some{Lo.Spot{h, n}} : Maybe<&2, Lo.Spot>},
      {sight(~X, ~read, Co.ports.of(~X, cs), as, Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), b) == m : Maybe<&2, T.Bytes()>}, {Raw.Raw.take(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), h, 0n, n) == m : Maybe<&2, T.Bytes()>}>>

# No range has an owner
# ---------------------

def Own(b: Maybe<&2, H.Backing>) -> Data:
  match b:
    case None{}: Unit
    case Some{H.Backing{+o, _, _, _}}: {o == None{} : Maybe<&2, Nat>}

def pick.own(c: Bool, +o: Maybe<&2, Nat>, +v: Nat, +a: Nat, +n: Nat, e: {o == None{} : Maybe<&2, Nat>}) -> Own(Bool.pick(Maybe<&2, H.Backing>, c, Some{H.Backing{o, v, a, n}}, None{})):
  match c:
    case True{}: e
    case False{}: Unit{}

def cut.own(b: Maybe<&2, H.Backing>, +i: Nat, +v: Nat, +a: Nat, +n: Nat, h: Ta.Holds(H.Backing, b, Co.Free(i))) -> Own(H.Range.cut(H.Range{i, v, a, n}, b)):
  match b h:
    case None{} _: Unit{}
    case Some{H.Backing{+o, +stamp, +base, +size}} Tuple{e, _}: pick.own(Nat.is_eq(v, stamp) && Nat.is_le(Nat.add(a, n), size), o, v, Nat.add(base, a), n, e)

def lookup.own(+t: H.Regions(), r: H.Range, h: Ta.All(H.Backing, t, Co.Free)) -> Own(H.Range.lookup(r, t)):
  match r:
    case H.Range{+i, +v, +a, +n}: cut.own(Tn.Tree.nat.get(~H.Backing, t, i), i, v, a, n, Ta.get.all(~H.Backing, t, Co.Free, i, h))

# The bytes of a handle
# ---------------------

def cut.size(+bs: T.Bytes(), +n: Nat) -> Maybe<&2, T.Bytes()>:
  Bool.pick(Maybe<&2, T.Bytes()>, Nat.is_le(n, Raw.Raw.size(bs)), Some{List.take(&2, Word(8n), bs, n)}, None{})

def bytes.at(+hs: Tr.Tree<Maybe<&2, Co.Hold>>, +h: Nat, +bs: T.Bytes(), +a: Nat, e: {Tn.Tree.nat.get(~Co.Hold, hs, h) == Some{Co.Hold{bs, a}} : Maybe<&2, Co.Hold>}) -> {Tn.Tree.nat.get(~T.Bytes(), Co.bytes.of(hs), h) == Some{bs} : Maybe<&2, T.Bytes()>}:
  Equal.trans(Maybe<&2, T.Bytes()>, Tn.Tree.nat.get(~T.Bytes(), Co.bytes.of(hs), h), Maybe.map(&2, Co.Hold, T.Bytes(), z => Co.Hold.bytes(z), Tn.Tree.nat.get(~Co.Hold, hs, h)), Some{bs},
    Tm.get.is(~Co.Hold, ~T.Bytes(), ~Co.Hold.bytes, hs, h), Equal.cong(Maybe<&2, Co.Hold>, Maybe<&2, T.Bytes()>, z => Maybe.map(&2, Co.Hold, T.Bytes(), y => Co.Hold.bytes(y), z), Tn.Tree.nat.get(~Co.Hold, hs, h), Some{Co.Hold{bs, a}}, e))

def hold.of(+i: T.Bytes(), +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +top: Nat, +a: Nat, h: Nat, +bs: T.Bytes(), +zero: {Tn.Tree.nat.get(~Co.Hold, hs, 0n) == Some{Co.Hold{i, 0n}} : Maybe<&2, Co.Hold>}, p: Co.PrivOk(i, hs, top, a, Co.Priv{h, bs})) ->
  {Tn.Tree.nat.get(~T.Bytes(), Co.bytes.of(hs), h) == Some{bs} : Maybe<&2, T.Bytes()>}:
  match h p:
    case 0n e: (%Equal.sym(T.Bytes(), bs, i, e) : {Tn.Tree.nat.get(~T.Bytes(), Co.bytes.of(hs), 0n) == Some{_} : Maybe<&2, T.Bytes()>}; bytes.at(hs, 0n, i, 0n, zero))
    case 1n+(+k) Tuple{_, e}: bytes.at(hs, 1n+k, bs, a, e)

def take.is(-X: Data, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +h: Nat, +bs: T.Bytes(), +n: Nat, e: {Tn.Tree.nat.get(~T.Bytes(), Co.bytes.of(hs), h) == Some{bs} : Maybe<&2, T.Bytes()>}) ->
  {Maybe.bind(&2, T.Bytes(), T.Bytes(), Tn.Tree.nat.get(~T.Bytes(), Co.bytes.of(hs), h), +bs => Bool.pick(Maybe<&2, T.Bytes()>, Nat.is_le(Nat.add(0n, n), Raw.Raw.size(bs)), Some{List.take(&2, Word(8n), List.drop(&2, Word(8n), bs, 0n), n)}, None{})) == cut.size(bs, n) : Maybe<&2, T.Bytes()>}:
  %Equal.sym(Maybe<&2, T.Bytes()>, Tn.Tree.nat.get(~T.Bytes(), Co.bytes.of(hs), h), Some{bs}, e) :
    {Maybe.bind(&2, T.Bytes(), T.Bytes(), _, +bs => Bool.pick(Maybe<&2, T.Bytes()>, Nat.is_le(Nat.add(0n, n), Raw.Raw.size(bs)), Some{List.take(&2, Word(8n), List.drop(&2, Word(8n), bs, 0n), n)}, None{})) == cut.size(bs, n) : Maybe<&2, T.Bytes()>}
  Equal.cong(T.Bytes(), Maybe<&2, T.Bytes()>, z => Bool.pick(Maybe<&2, T.Bytes()>, Nat.is_le(n, Raw.Raw.size(bs)), Some{List.take(&2, Word(8n), z, n)}, None{}), List.drop(&2, Word(8n), bs, 0n), bs, K.drop.zero(Word(8n), bs))

# The range
# ---------

def held.at(+ps: Tr.Tree<Maybe<&2, Co.Priv>>, +a: Nat, +p: Maybe<&2, Co.Priv>, +e: {Tn.Tree.nat.get(~Co.Priv, ps, a) == p : Maybe<&2, Co.Priv>}) ->
  K.P2({Tn.Tree.nat.get(~Nat, Co.held.of(ps), a) == Maybe.map(&2, Co.Priv, Nat, z => Co.Priv.handle(z), p) : Maybe<&2, Nat>}, {Tn.Tree.nat.get(~T.Bytes(), Co.mem.of(ps), a) == Maybe.map(&2, Co.Priv, T.Bytes(), z => Co.Priv.bytes(z), p) : Maybe<&2, T.Bytes()>}):
  %e : K.P2({Tn.Tree.nat.get(~Nat, Co.held.of(ps), a) == Maybe.map(&2, Co.Priv, Nat, z => Co.Priv.handle(z), _) : Maybe<&2, Nat>}, {Tn.Tree.nat.get(~T.Bytes(), Co.mem.of(ps), a) == Maybe.map(&2, Co.Priv, T.Bytes(), z => Co.Priv.bytes(z), _) : Maybe<&2, T.Bytes()>})
  (Tm.get.is(~Co.Priv, ~Nat, ~Co.Priv.handle, ps, a), Tm.get.is(~Co.Priv, ~T.Bytes(), ~Co.Priv.bytes, ps, a))

def found.at(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +v: Nat, +a: Nat, +n: Nat, p: Maybe<&2, Co.Priv>, +e: {Tn.Tree.nat.get(~Co.Priv, ps, a) == p : Maybe<&2, Co.Priv>}, h: Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})) ->
  At(~X, ~read, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, Some{H.Backing{None{}, v, a, n}}):
  match p h:
    case None{} _:
      +both = held.at(ps, a, None{}, e)
      Found.lost{(
        Equal.cong(Maybe<&2, Nat>, Maybe<&2, Lo.Spot>, z => Maybe.map(&2, Nat, Lo.Spot, h => Lo.Spot{h, n}, z), Tn.Tree.nat.get(~Nat, Co.held.of(ps), a), None{}, K.p2.fst({Tn.Tree.nat.get(~Nat, Co.held.of(ps), a) == None{} : Maybe<&2, Nat>}, {Tn.Tree.nat.get(~T.Bytes(), Co.mem.of(ps), a) == None{} : Maybe<&2, T.Bytes()>}, both)),
        Equal.cong(Maybe<&2, T.Bytes()>, Maybe<&2, T.Bytes()>, z => Maybe.bind(&2, T.Bytes(), T.Bytes(), z, +xs => cut.size(xs, n)), Tn.Tree.nat.get(~T.Bytes(), Co.mem.of(ps), a), None{}, K.p2.snd({Tn.Tree.nat.get(~Nat, Co.held.of(ps), a) == None{} : Maybe<&2, Nat>}, {Tn.Tree.nat.get(~T.Bytes(), Co.mem.of(ps), a) == None{} : Maybe<&2, T.Bytes()>}, both)))}
    case Some{Co.Priv{+k, +bs}} Co.Fine{privs, input, lt, cells, covers, actors, frees}:
      +both = held.at(ps, a, Some{Co.Priv{k, bs}}, e)
      Found.here{k, n, cut.size(bs, n), Co.Three{
        Equal.cong(Maybe<&2, Nat>, Maybe<&2, Lo.Spot>, z => Maybe.map(&2, Nat, Lo.Spot, h => Lo.Spot{h, n}, z), Tn.Tree.nat.get(~Nat, Co.held.of(ps), a), Some{k}, K.p2.fst({Tn.Tree.nat.get(~Nat, Co.held.of(ps), a) == Some{k} : Maybe<&2, Nat>}, {Tn.Tree.nat.get(~T.Bytes(), Co.mem.of(ps), a) == Some{bs} : Maybe<&2, T.Bytes()>}, both)),
        Equal.cong(Maybe<&2, T.Bytes()>, Maybe<&2, T.Bytes()>, z => Maybe.bind(&2, T.Bytes(), T.Bytes(), z, +xs => cut.size(xs, n)), Tn.Tree.nat.get(~T.Bytes(), Co.mem.of(ps), a), Some{bs}, K.p2.snd({Tn.Tree.nat.get(~Nat, Co.held.of(ps), a) == Some{k} : Maybe<&2, Nat>}, {Tn.Tree.nat.get(~T.Bytes(), Co.mem.of(ps), a) == Some{bs} : Maybe<&2, T.Bytes()>}, both)),
        take.is(X, hs, k, bs, n, hold.of(i, hs, top, a, k, bs, input, Tg.one.got(~Co.Priv, ps, Co.PrivOk(i, hs, top), a, Co.Priv{k, bs}, e, privs)))}}

def found.site(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, b: Maybe<&2, H.Backing>, own: Own(b), h: Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})) -> At(~X, ~read, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, b):
  match b own:
    case None{} _: Found.lost{({==}, {==})}
    case Some{H.Backing{None{}, +v, +a, +n}} _: found.at(~X, ~read, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, v, a, n, Tn.Tree.nat.get(~Co.Priv, ps, a), {==}, h)
    case Some{H.Backing{Some{+o}, +v, +a, +n}} e: K.none.some(Nat, At(~X, ~read, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, Some{H.Backing{Some{o}, v, a, n}}), o, Equal.sym(Maybe<&2, Nat>, Some{o}, None{}, e))

def frees.of(~X: Data, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, h: Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})) -> Ta.All(H.Backing, Ct.Table.live(table), Co.Free):
  match h:
    case Co.Fine{_, _, _, _, _, _, frees}: frees

# LAW: the bytes at a range
def found.is(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +r: H.Range, +h: Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})) -> At(~X, ~read, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, H.Range.lookup(r, Ct.Table.live(table))):
  found.site(~X, ~read, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, H.Range.lookup(r, Ct.Table.live(table)), lookup.own(Ct.Table.live(table), r, frees.of(~X, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, h)), h)

# the operations that wait do not matter
def spot.ops(~X: Data, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +ops: List<&2, Nat>, b: Maybe<&2, H.Backing>) -> {Lo.Tabs.spot.at(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, Nil{}), b) == Lo.Tabs.spot.at(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops), b) : Maybe<&2, Lo.Spot>}:
  match b:
    case None{}: {==}
    case Some{H.Backing{None{}, _, _, _}}: {==}
    case Some{H.Backing{Some{_}, _, _, _}}: {==}
