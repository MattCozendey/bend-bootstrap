# A change of the tables: the ranges that go
# ==========================================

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
import ./erase.bend as Er
import ./low_fine.bend as Fi
import ./low_waits.bend as Wa
import ./low_spot.bend as Sp


# The images of an erased tree
# ----------------------------

def node.is(~A: Data, ~B: Data, ~f: A -> B, x: Maybe<&2, A>, l: Tr.Tree<Maybe<&2, A>>, r: Tr.Tree<Maybe<&2, A>>) ->
  {Tm.Img(~A, ~B, ~f, Ct.Tree.node(~A, x, l, r)) == Ct.Tree.node(~B, Maybe.map(&2, A, B, a => f(a), x), Tm.Img(~A, ~B, ~f, l), Tm.Img(~A, ~B, ~f, r)) : Tr.Tree<Maybe<&2, B>>}:
  match x l r:
    case None{} Tr.Tree.none{} Tr.Tree.none{}: {==}
    case None{} Tr.Tree.none{} Tr.Tree.node{_, _, _}: {==}
    case None{} Tr.Tree.node{_, _, _} Tr.Tree.none{}: {==}
    case None{} Tr.Tree.node{_, _, _} Tr.Tree.node{_, _, _}: {==}
    case Some{_} Tr.Tree.none{} Tr.Tree.none{}: {==}
    case Some{_} Tr.Tree.none{} Tr.Tree.node{_, _, _}: {==}
    case Some{_} Tr.Tree.node{_, _, _} Tr.Tree.none{}: {==}
    case Some{_} Tr.Tree.node{_, _, _} Tr.Tree.node{_, _, _}: {==}

def erase.if(~A: Data, ~B: Data, ~f: A -> B, b: Bool, +y: Maybe<&2, A>, +l: Tr.Tree<Maybe<&2, A>>, +r: Tr.Tree<Maybe<&2, A>>, +l2: Tr.Tree<Maybe<&2, A>>, +r2: Tr.Tree<Maybe<&2, A>>, +ml: Tr.Tree<Maybe<&2, B>>, +mr: Tr.Tree<Maybe<&2, B>>,
  hl: {Tm.Img(~A, ~B, ~f, l2) == ml : Tr.Tree<Maybe<&2, B>>}, hr: {Tm.Img(~A, ~B, ~f, r2) == mr : Tr.Tree<Maybe<&2, B>>}) ->
  {Tm.Img(~A, ~B, ~f, Bool.pick(Unit -> Tr.Tree<Maybe<&2, A>>, b, _ => Ct.Tree.node(~A, y, l2, r), _ => Ct.Tree.node(~A, y, l, r2))(Unit{})) ==
    Bool.pick(Unit -> Tr.Tree<Maybe<&2, B>>, b, _ => Ct.Tree.node(~B, Maybe.map(&2, A, B, a => f(a), y), ml, Tm.Img(~A, ~B, ~f, r)), _ => Ct.Tree.node(~B, Maybe.map(&2, A, B, a => f(a), y), Tm.Img(~A, ~B, ~f, l), mr))(Unit{}) : Tr.Tree<Maybe<&2, B>>}:
  match b:
    case True{}:
      %hl : {Tm.Img(~A, ~B, ~f, Ct.Tree.node(~A, y, l2, r)) == Ct.Tree.node(~B, Maybe.map(&2, A, B, a => f(a), y), _, Tm.Img(~A, ~B, ~f, r)) : Tr.Tree<Maybe<&2, B>>}
      node.is(~A, ~B, ~f, y, l2, r)
    case False{}:
      %hr : {Tm.Img(~A, ~B, ~f, Ct.Tree.node(~A, y, l, r2)) == Ct.Tree.node(~B, Maybe.map(&2, A, B, a => f(a), y), Tm.Img(~A, ~B, ~f, l), _) : Tr.Tree<Maybe<&2, B>>}
      node.is(~A, ~B, ~f, y, l, r2)

# LAW: the image of a tree without an entry
def erase.is(~A: Data, ~B: Data, ~f: A -> B, t: Tr.Tree<Maybe<&2, A>>, +i: Nat) ->
  {Tm.Img(~A, ~B, ~f, Ct.Tree.erase(~A, t, i)) == Ct.Tree.erase(~B, Tm.Img(~A, ~B, ~f, t), i) : Tr.Tree<Maybe<&2, B>>}:
  match t i:
    case Tr.Tree.none{} _: {==}
    case Tr.Tree.node{_, +l, +r} 0n: node.is(~A, ~B, ~f, None{}, l, r)
    case Tr.Tree.node{+y, +l, +r} 1n+(+p):
      +k = Nat.div(p, 2n)
      erase.if(~A, ~B, ~f, Tn.Nat.is_even(p), y, l, r, Ct.Tree.erase(~A, l, k), Ct.Tree.erase(~A, r, k), Ct.Tree.erase(~B, Tm.Img(~A, ~B, ~f, l), k), Ct.Tree.erase(~B, Tm.Img(~A, ~B, ~f, r), k),
        erase.is(~A, ~B, ~f, l, k), erase.is(~A, ~B, ~f, r, k))

def release.mem(ls: List<&2, Nat>, +ps: Tr.Tree<Maybe<&2, Co.Priv>>) -> {Ct.Tree.release(~T.Bytes(), ls, Co.mem.of(ps)) == Co.mem.of(Ct.Tree.release(~Co.Priv, ls, ps)) : Tr.Tree<Maybe<&2, T.Bytes()>>}:
  match ls:
    case Nil{}: {==}
    case Con{+a, +rest}:
      %erase.is(~Co.Priv, ~T.Bytes(), ~Co.Priv.bytes, ps, a) : {Ct.Tree.release(~T.Bytes(), rest, _) == Co.mem.of(Ct.Tree.release(~Co.Priv, rest, Ct.Tree.erase(~Co.Priv, ps, a))) : Tr.Tree<Maybe<&2, T.Bytes()>>}
      release.mem(rest, Ct.Tree.erase(~Co.Priv, ps, a))

# One range that goes
# -------------------

# its handle goes too, but for the input
def holds.next(p: Maybe<&2, Co.Priv>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>) -> Tr.Tree<Maybe<&2, Co.Hold>>:
  match p:
    case None{}: hs
    case Some{Co.Priv{0n, _}}: hs
    case Some{Co.Priv{1n+h, _}}: Fi.without(hs, 1n+h)


def none.other(+hs: Tr.Tree<Maybe<&2, Co.Hold>>, +h: Nat, +i: T.Bytes(), e: {Tn.Tree.nat.get(~Co.Hold, hs, 0n) == Some{Co.Hold{i, 0n}} : Maybe<&2, Co.Hold>}) -> {Tn.Tree.nat.get(~Co.Hold, Fi.without(hs, 1n+h), 0n) == Some{Co.Hold{i, 0n}} : Maybe<&2, Co.Hold>}:
  Equal.trans(Maybe<&2, Co.Hold>, Tn.Tree.nat.get(~Co.Hold, Fi.without(hs, 1n+h), 0n), Tn.Tree.nat.get(~Co.Hold, hs, 0n), Some{Co.Hold{i, 0n}}, Tp.nat.other(~Maybe<&2, Co.Hold>, ~None{}, hs, 1n+h, 0n, None{}, {==}), e)

def next.ok(~X: Data, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +a: Nat, p: Maybe<&2, Co.Priv>, e: {Tn.Tree.nat.get(~Co.Priv, ps, a) == p : Maybe<&2, Co.Priv>}, h: Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})) -> Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, Ct.Tree.erase(~Co.Priv, ps, a), holds.next(p, hs), cs, as, ss, marks, top, asked, row}):
  match p h:
    case None{} Co.Fine{privs, input, lt, cells, covers, actors, frees}: Co.Fine{Er.erase.all(~Co.Priv, ps, Co.PrivOk(i, hs, top), a, privs), input, lt, cells, covers, actors, frees}
    case Some{Co.Priv{0n, _}} Co.Fine{privs, input, lt, cells, covers, actors, frees}: Co.Fine{Er.erase.all(~Co.Priv, ps, Co.PrivOk(i, hs, top), a, privs), input, lt, cells, covers, actors, frees}
    case Some{Co.Priv{1n+(+k), +bs}} Co.Fine{+privs, input, lt, cells, covers, actors, frees}:
      Co.Fine{Fi.gone.all(i, hs, top, ps, a, k, bs, privs, K.p2.snd({Nat.is_lt(1n+k, top) == True{} : Bool}, {Tn.Tree.nat.get(~Co.Hold, hs, 1n+k) == Some{Co.Hold{bs, a}} : Maybe<&2, Co.Hold>}, Tg.one.got(~Co.Priv, ps, Co.PrivOk(i, hs, top), a, Co.Priv{1n+k, bs}, e, privs))),
        none.other(hs, k, i, input), lt, cells, covers, actors, frees}

def take.none(+m: Tr.Tree<Maybe<&2, T.Bytes()>>, +k: Nat, +bs: T.Bytes(), e: {Tn.Tree.nat.get(~T.Bytes(), m, k) == Some{bs} : Maybe<&2, T.Bytes()>}) ->
  {Maybe.bind(&2, T.Bytes(), T.Bytes(), Tn.Tree.nat.get(~T.Bytes(), m, k), +bs => Bool.pick(Maybe<&2, T.Bytes()>, Nat.is_le(Nat.add(0n, 0n), Raw.Raw.size(bs)), Some{List.take(&2, Word(8n), List.drop(&2, Word(8n), bs, 0n), 0n)}, None{})) == Some{List.take(&2, Word(8n), List.drop(&2, Word(8n), bs, 0n), 0n)} : Maybe<&2, T.Bytes()>}:
  %Equal.sym(Maybe<&2, T.Bytes()>, Tn.Tree.nat.get(~T.Bytes(), m, k), Some{bs}, e) :
    {Maybe.bind(&2, T.Bytes(), T.Bytes(), _, +bs => Bool.pick(Maybe<&2, T.Bytes()>, Nat.is_le(Nat.add(0n, 0n), Raw.Raw.size(bs)), Some{List.take(&2, Word(8n), List.drop(&2, Word(8n), bs, 0n), 0n)}, None{})) == Some{List.take(&2, Word(8n), List.drop(&2, Word(8n), bs, 0n), 0n)} : Maybe<&2, T.Bytes()>}
  Equal.cong(Bool, Maybe<&2, T.Bytes()>, z => Bool.pick(Maybe<&2, T.Bytes()>, z, Some{List.take(&2, Word(8n), List.drop(&2, Word(8n), bs, 0n), 0n)}, None{}), Nat.is_le(0n, Raw.Raw.size(bs)), True{}, K.le.of_zero(Raw.Raw.size(bs)))

def freed.is(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +a: Nat, +k: Nat, +bs: T.Bytes(), e: {Tn.Tree.nat.get(~Co.Hold, hs, 1n+k) == Some{Co.Hold{bs, a}} : Maybe<&2, Co.Hold>}) -> {Co.One(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Raw.Raw.free{1n+k}) == Some{Co.raw.of(X, Co.Core{table, Ct.Tree.erase(~Co.Priv, ps, a), Fi.without(hs, 1n+k), cs, as, ss, marks, top, asked, row})} : Maybe<&2, Raw.Raw.Host<X>>}:
  +some = List.take(&2, Word(8n), List.drop(&2, Word(8n), bs, 0n), 0n)
  %Equal.sym(Tr.Tree<Maybe<&2, T.Bytes()>>, Co.bytes.of(Fi.without(hs, 1n+k)), Tn.Tree.nat.set(~Maybe<&2, T.Bytes()>, ~None{}, Co.bytes.of(hs), 1n+k, None{}), Tm.set.is(~Co.Hold, ~T.Bytes(), ~Co.Hold.bytes, hs, 1n+k, None{})) :
    {Co.One(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Raw.Raw.free{1n+k}) == Some{Raw.Raw.Host{ss, _, top, Nil{}, asked, row, Nil{}}} : Maybe<&2, Raw.Raw.Host<X>>}
  Equal.cong(Maybe<&2, T.Bytes()>, Maybe<&2, Raw.Raw.Host<X>>, z => Raw.Raw.freed(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), 1n+k, z), Raw.Raw.take(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), 1n+k, 0n, 0n), Some{some}, take.none(Co.bytes.of(hs), 1n+k, bs, Sp.bytes.at(hs, 1n+k, bs, a, e)))

def next.waits(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +a: Nat, p: Maybe<&2, Co.Priv>, e: {Tn.Tree.nat.get(~Co.Priv, ps, a) == p : Maybe<&2, Co.Priv>}, +ok: Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), +w: Co.Waits(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, ops, Some{Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})})) ->
  Co.Waits(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, Lo.Tabs.freed(Maybe.map(&2, Co.Priv, Nat, z => Co.Priv.handle(z), p), ops), Some{Co.raw.of(X, Co.Core{table, Ct.Tree.erase(~Co.Priv, ps, a), holds.next(p, hs), cs, as, ss, marks, top, asked, row})}):
  match p ok:
    case None{} _: w
    case Some{Co.Priv{0n, _}} _: w
    case Some{Co.Priv{1n+(+k), +bs}} Co.Fine{+privs, _, _, _, _, _, _}:
      Wa.waits.to(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, ops, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Raw.Raw.free{1n+k}, Some{Co.raw.of(X, Co.Core{table, Ct.Tree.erase(~Co.Priv, ps, a), Fi.without(hs, 1n+k), cs, as, ss, marks, top, asked, row})}, freed.is(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, a, k, bs,
        K.p2.snd({Nat.is_lt(1n+k, top) == True{} : Bool}, {Tn.Tree.nat.get(~Co.Hold, hs, 1n+k) == Some{Co.Hold{bs, a}} : Maybe<&2, Co.Hold>}, Tg.one.got(~Co.Priv, ps, Co.PrivOk(i, hs, top), a, Co.Priv{1n+k, bs}, e, privs))), w)

# All of them
# -----------

type Gone<-K: Data, -P: @-hs: Tr.Tree<Maybe<&2, Co.Hold>> -> @-ops: List<&2, Nat> -> Data> is Data:
  Gone{hs: Tr.Tree<Maybe<&2, Co.Hold>>, ops: List<&2, Nat>, h: P(hs)(ops)}

def Goes(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +zs: List<&2, Nat>, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +t: Lo.Tabs) -> Data:
  Gone<Nat, h => o => Co.Three<{t == Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, Ct.Tree.release(~Co.Priv, zs, ps), h, cs, as, ss, marks, top, asked, row}, o) : Lo.Tabs},
    Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, Ct.Tree.release(~Co.Priv, zs, ps), h, cs, as, ss, marks, top, asked, row}), Co.Waits(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, o, Some{Co.raw.of(X, Co.Core{table, Ct.Tree.release(~Co.Priv, zs, ps), h, cs, as, ss, marks, top, asked, row})})>>

# LAW: low frees the handle of each range that goes
def release.is(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, zs: List<&2, Nat>, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +ok: Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), +w: Co.Waits(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, ops, Some{Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})})) ->
  Goes(~X, ~read, ~drive, ~restore, zs, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, Lo.Tabs.release(zs, Co.held.of(ps), table, Co.slots.of(~X, cs), marks, top, Raw.Raw.size(i), ls, Ct.Routes.of(ls, Tr.Tree.none{}), ops)):
  match zs:
    case Nil{}: Gone{hs, ops, Co.Three{{==}, ok, w}}
    case Con{+a, +rest}:
      +p = Tn.Tree.nat.get(~Co.Priv, ps, a)
      %erase.is(~Co.Priv, ~Nat, ~Co.Priv.handle, ps, a) : Goes(~X, ~read, ~drive, ~restore, Con{a, rest}, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, Lo.Tabs.release(rest, _, table, Co.slots.of(~X, cs), marks, top, Raw.Raw.size(i), ls, Ct.Routes.of(ls, Tr.Tree.none{}), Lo.Tabs.freed(Tn.Tree.nat.get(~Nat, Co.held.of(ps), a), ops)))
      %Equal.sym(Maybe<&2, Nat>, Tn.Tree.nat.get(~Nat, Co.held.of(ps), a), Maybe.map(&2, Co.Priv, Nat, z => Co.Priv.handle(z), p), Tm.get.is(~Co.Priv, ~Nat, ~Co.Priv.handle, ps, a)) :
        Goes(~X, ~read, ~drive, ~restore, Con{a, rest}, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, Lo.Tabs.release(rest, Co.held.of(Ct.Tree.erase(~Co.Priv, ps, a)), table, Co.slots.of(~X, cs), marks, top, Raw.Raw.size(i), ls, Ct.Routes.of(ls, Tr.Tree.none{}), Lo.Tabs.freed(_, ops)))
      release.is(~X, ~read, ~drive, ~restore, rest, roles, x, i, rs, ls, table, Ct.Tree.erase(~Co.Priv, ps, a), holds.next(p, hs), cs, as, ss, marks, top, asked, row, g, Lo.Tabs.freed(Maybe.map(&2, Co.Priv, Nat, z => Co.Priv.handle(z), p), ops),
        next.ok(~X, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, a, p, {==}, ok), next.waits(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, a, p, {==}, ok, w))

# The table
# ---------

def Frees(c: Maybe<&2, Ct.Changed>) -> Data:
  match c:
    case None{}: Unit
    case Some{Ct.Changed{t, _}}: Ta.All(H.Backing, Ct.Table.live(t), Co.Free)

def pick.free(b: Bool, +t: Ct.Table, +zs: List<&2, Nat>, h: Ta.All(H.Backing, Ct.Table.live(t), Co.Free)) -> Frees(Bool.pick(Maybe<&2, Ct.Changed>, b, Some{Ct.Changed{t, zs}}, None{})):
  match b:
    case True{}: h
    case False{}: Unit{}

def drop.free(t: Ct.Table, +zs: List<&2, Nat>, +i: Nat, +g: Nat, +n: Nat, old: Maybe<&2, H.Backing>, h: Ta.All(H.Backing, Ct.Table.live(t), Co.Free)) -> Frees(Ct.Changed.drop(Ct.Changed{t, zs}, i, g, n, old)):
  match t old:
    case Ct.Table{_, _, _, _, _} None{}: Unit{}
    case Ct.Table{+live, +free, +next, +stamp, +top} Some{H.Backing{+owner, +version, +a, +length}}:
      pick.free(Nat.is_eq(g, version) && Nat.is_eq(n, length), Ct.Table{Tn.Tree.nat.set(~Maybe<&2, H.Backing>, ~None{}, live, i, None{}), Con{i, free}, next, stamp, top},
        Bool.pick(List<&2, Nat>, Maybe.is_some(&2, Nat, owner), zs, Con{a, zs}), Ta.set.all(~H.Backing, live, Co.Free, i, None{}, Unit{}, h))

def apply.free(drops: List<&2, H.Range>, c: Maybe<&2, Ct.Changed>, h: Frees(c)) -> Frees(Ct.Changed.apply(drops, c)):
  match drops c:
    case Nil{} None{}: Unit{}
    case Nil{} Some{Ct.Changed{_, _}}: h
    case Con{H.Range{_, _, 0n, _}, _} None{}: Unit{}
    case Con{H.Range{_, _, 1n+_, _}, _} None{}: Unit{}
    case Con{H.Range{_, _, 1n+_, _}, _} Some{_}: Unit{}
    case Con{H.Range{+i, +g, 0n, +n}, rest} Some{Ct.Changed{+t, +zs}}:
      +old = Tn.Tree.nat.get(~H.Backing, Ct.Table.live(t), i)
      apply.free(rest, Ct.Changed.drop(Ct.Changed{t, zs}, i, g, n, old), drop.free(t, zs, i, g, n, old, h))

def keep.free(b: Bool, +t: Ct.Table, +drops: List<&2, H.Range>, h: Ta.All(H.Backing, Ct.Table.live(t), Co.Free)) -> Frees(Bool.pick(Maybe<&2, Ct.Changed>, b, Ct.Changed.apply(drops, Some{Ct.Changed{t, Nil{}}}), None{})):
  match b:
    case True{}: apply.free(drops, Some{Ct.Changed{t, Nil{}}}, h)
    case False{}: Unit{}

# LAW: a change gives no range an owner
def change.free(+t: Ct.Table, c: H.Change, h: Ta.All(H.Backing, Ct.Table.live(t), Co.Free)) -> Frees(Ct.Table.change(t, c)):
  match c:
    case H.Change{+keep, +drops}: keep.free(Ct.Table.keep(keep, t), t, drops, h)

# The change
# ----------

type Moved<-Lost: Data, -P: @-t: Ct.Table -> @-ps: Tr.Tree<Maybe<&2, Co.Priv>> -> @-hs: Tr.Tree<Maybe<&2, Co.Hold>> -> @-ops: List<&2, Nat> -> Data> is Data:
  Moved.lost{e: Lost}
  Moved.here{t: Ct.Table, ps: Tr.Tree<Maybe<&2, Co.Priv>>, hs: Tr.Tree<Maybe<&2, Co.Hold>>, ops: List<&2, Nat>, h: P(t)(ps)(hs)(ops)}

def Moves(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +c: Maybe<&2, Ct.Changed>) -> Data:
  Moved<{c == None{} : Maybe<&2, Ct.Changed>},
    t => p => h => o => Co.Four<{Lo.Tabs.changed(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops), c) == Some{Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{t, p, h, cs, as, ss, marks, top, asked, row}, o)} : Maybe<&2, Lo.Tabs>},
      {Maybe.map(&2, Ct.Changed, Bi.E(~X), z => M.changed(~X, ~T.Bytes(), Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), z), c) == Some{Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{t, p, h, cs, as, ss, marks, top, asked, row})} : Maybe<&2, Bi.E(~X)>},
      Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{t, p, h, cs, as, ss, marks, top, asked, row}), Co.Waits(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, o, Some{Co.raw.of(X, Co.Core{t, p, h, cs, as, ss, marks, top, asked, row})})>>

def ok.table(~X: Data, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +t: Ct.Table, h: Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), f: Ta.All(H.Backing, Ct.Table.live(t), Co.Free)) -> Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{t, ps, hs, cs, as, ss, marks, top, asked, row}):
  match h:
    case Co.Fine{privs, input, lt, cells, covers, actors, _}: Co.Fine{privs, input, lt, cells, covers, actors, f}

def moves.gone(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +t: Ct.Table, +zs: List<&2, Nat>, h: Goes(~X, ~read, ~drive, ~restore, zs, roles, x, i, rs, ls, t, ps, hs, cs, as, ss, marks, top, asked, row, g, Lo.Tabs.release(zs, Co.held.of(ps), t, Co.slots.of(~X, cs), marks, top, Raw.Raw.size(i), ls, Ct.Routes.of(ls, Tr.Tree.none{}), ops))) ->
  Moves(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, Some{Ct.Changed{t, zs}}):
  match h:
    case Gone{+hs2, +ops2, Co.Three{e, ok, w}}:
      Moved.here{t, Ct.Tree.release(~Co.Priv, zs, ps), hs2, ops2, Co.Four{
        Equal.cong(Lo.Tabs, Maybe<&2, Lo.Tabs>, z => Some{z}, Lo.Tabs.release(zs, Co.held.of(ps), t, Co.slots.of(~X, cs), marks, top, Raw.Raw.size(i), ls, Ct.Routes.of(ls, Tr.Tree.none{}), ops), Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{t, Ct.Tree.release(~Co.Priv, zs, ps), hs2, cs, as, ss, marks, top, asked, row}, ops2), e),
        Equal.cong(Tr.Tree<Maybe<&2, T.Bytes()>>, Maybe<&2, Bi.E(~X)>, z => Some{M.Env{M.Plan{roles, Ct.Routes.of(ls, Tr.Tree.none{}), x, i, rs}, Ct.Net{ls, Rl.Seen.fate(row)}, M.Mail{t, z}, List.drop(&2, T.Bytes(), rs, List.length(&2, T.Bytes(), asked)), asked}},
          Ct.Tree.release(~T.Bytes(), zs, Co.mem.of(ps)), Co.mem.of(Ct.Tree.release(~Co.Priv, zs, ps)), release.mem(zs, ps)), ok, w}}

def moves.at(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, c: Maybe<&2, Ct.Changed>, f: Frees(c), +ok: Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), +w: Co.Waits(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, ops, Some{Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})})) -> Moves(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, c):
  match c f:
    case None{} _: Moved.lost{{==}}
    case Some{Ct.Changed{+t, +zs}} f: moves.gone(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, t, zs, release.is(~X, ~read, ~drive, ~restore, zs, roles, x, i, rs, ls, t, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, ok.table(~X, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, t, ok, f), w))

# LAW: a change, for low and for the loop
def moves.is(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +c: H.Change, +ok: Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), +w: Co.Waits(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, ops, Some{Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})})) -> Moves(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, Ct.Table.change(table, c)):
  moves.at(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, Ct.Table.change(table, c), change.free(table, c, Sp.frees.of(~X, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, ok)), ok, w)

def Changes(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +c: Maybe<&2, Ct.Changed>) -> Data:
  Co.Same(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, Lo.Did.of(Lo.Tabs.changed(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops), c), H.Answer.ok{}), Maybe.default(&2, H.Response<H.Host<Bi.E(~X), X>>, Maybe.map(&2, Bi.E(~X), H.Response<H.Host<Bi.E(~X), X>>,
    env => H.Response{H.Host{env, Co.ports.of(~X, cs), as}, H.Answer.ok{}}, Maybe.map(&2, Ct.Changed, Bi.E(~X), z => M.changed(~X, ~T.Bytes(), Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), z), c)), H.Host.bad(~Bi.E(~X), ~X, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}))))

def changes.at(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +c: Maybe<&2, Ct.Changed>, h: Moves(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, c)) -> Changes(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, c):
  match h:
    case Moved.lost{e}:
      %Equal.sym(Maybe<&2, Ct.Changed>, c, None{}, e) : Changes(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, _)
      Co.Case.bad{({==}, {==})}
    case Moved.here{+t, +p, +h2, +o, Co.Four{el, er, ok, w}}:
            Co.Case.say{Co.Said{Co.Core{t, p, h2, cs, as, ss, marks, top, asked, row}, o, H.Answer.ok{}, Co.Four{
        Equal.cong(Maybe<&2, Lo.Tabs>, Lo.Did, z => Lo.Did.of(z, H.Answer.ok{}), Lo.Tabs.changed(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops), c), Some{Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{t, p, h2, cs, as, ss, marks, top, asked, row}, o)}, el),
        Equal.cong(Maybe<&2, Bi.E(~X)>, H.Response<H.Host<Bi.E(~X), X>>, z => Maybe.default(&2, H.Response<H.Host<Bi.E(~X), X>>, Maybe.map(&2, Bi.E(~X), H.Response<H.Host<Bi.E(~X), X>>, env => H.Response{H.Host{env, Co.ports.of(~X, cs), as}, H.Answer.ok{}}, z), H.Host.bad(~Bi.E(~X), ~X, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}))),
          Maybe.map(&2, Ct.Changed, Bi.E(~X), z => M.changed(~X, ~T.Bytes(), Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), z), c), Some{Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{t, p, h2, cs, as, ss, marks, top, asked, row})}, er), ok, w}}}

# LAW: a request to change
def change.is(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +c: H.Change, +ok: Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), +w: Co.Waits(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, ops, Some{Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})})) -> Co.Does(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, Lo.Low.does(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops), H.Request.change{c}), Co.Perform(~X, ~read, ~drive, ~restore, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), H.Request.change{c})):
  Co.Case2.now{changes.at(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, Ct.Table.change(table, c), moves.is(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, c, ok, w))}
