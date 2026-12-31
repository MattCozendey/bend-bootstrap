# The input of a step
# ===================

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
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ./low_waits.bend as Wa
import ./low_spot.bend as Sp

# A byte as a number
# ------------------

def Most(n: Nat) -> Nat:
  match n:
    case 0n: 1n
    case 1n+p: Nat.double(Most(p))

def fits(n: Nat, x: Word(n)) -> {Nat.is_le(1n+Word.to_nat(n, x), Most(n)) == True{} : Bool}:
  match n x:
    case 0n WNil{}: {==}
    case 1n+(+p) WCon{True{}, +t}: K.double.le(1n+Word.to_nat(p, t), Most(p), fits(p, t))
    case 1n+(+p) WCon{False{}, +t}:
      K.le.trans(1n+Nat.double(Word.to_nat(p, t)), 2n+Nat.double(Word.to_nat(p, t)), Nat.double(Most(p)), K.lt.weak(1n+Nat.double(Word.to_nat(p, t)), 2n+Nat.double(Word.to_nat(p, t)), K.lt.next(1n+Nat.double(Word.to_nat(p, t)))),
        K.double.le(1n+Word.to_nat(p, t), Most(p), fits(p, t)))

def byte.fits(+b: Word(8n)) -> {Nat.is_lt(Word.to_nat(8n, b), 256n) == True{} : Bool}:
  K.le.lt(Word.to_nat(8n, b), 256n, fits(8n, b))

# LAW: the raw host adds the byte that low has sent
def byte.is(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +j: T.Bytes(), +b: Word(8n)) -> {Co.One(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, Co.raw.with(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, j, Nil{}), Raw.Raw.byte{Word.to_nat(8n, b)}) == Some{Co.raw.with(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, List.append(&2, Word(8n), j, [b]), Nil{})} : Maybe<&2, Raw.Raw.Host<X>>}:
  +n = Word.to_nat(8n, b)
  %Equal.sym(Bool, Nat.is_lt(n, 256n), True{}, byte.fits(b)) :
    {Raw.Raw.add(~X, Co.raw.with(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, j, Nil{}), Bool.pick(Maybe<&2, T.Bytes()>, _, Some{[Sd.Word.from_nat(8n, n)]}, None{})) == Some{Co.raw.with(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, List.append(&2, Word(8n), j, [b]), Nil{})} : Maybe<&2, Raw.Raw.Host<X>>}
  Equal.cong(Word(8n), Maybe<&2, Raw.Raw.Host<X>>, z => Some{Co.raw.with(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, List.append(&2, Word(8n), j, [z]), Nil{})}, Sd.Word.from_nat(8n, n), b, Q.inc.to(8n, b))

# An input that has no meaning any more
# -------------------------------------

type Rest<-Lost: Data, -P: @-ops: List<&2, Nat> -> Data> is Data:
  Rest.lost{e: Lost}
  Rest.here{ops: List<&2, Nat>, h: P(ops)}

def Dead(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +t: Maybe<&2, Lo.Tabs>) -> Data:
  Rest<{t == None{} : Maybe<&2, Lo.Tabs>}, o => K.P2({t == Some{Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, o)} : Maybe<&2, Lo.Tabs>}, Co.Waits(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, o, None{}))>

def copy.dead(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +tail: H.Input, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, s: Maybe<&2, Lo.Spot>, w: Co.Waits(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, ops, None{}),
  ih: @+o: List<&2, Nat> -> Co.Waits(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, o, None{}) -> Dead(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, o, Lo.Tabs.input(tail, Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, o)))) ->
  Dead(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, Maybe.bind(&2, Lo.Spot, Lo.Tabs, s, z => Lo.Tabs.part(z, Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops), u => Lo.Tabs.input(tail, u)))):
  match s:
    case None{}: Rest.lost{{==}}
    case Some{Lo.Spot{+h, +n}}:
      ih(K.rev(Nat, Op.code(Raw.Raw.part{h, 0n, n}), ops))(Wa.waits.one(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, ops, None{}, Raw.Raw.part{h, 0n, n}, w))

# LAW: low only adds to the operations
def input.dead(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, inp: H.Input, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +w: Co.Waits(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, ops, None{})) -> Dead(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, Lo.Tabs.input(inp, Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops))):
  match inp:
    case H.Input.end{}: Rest.here{ops, ({==}, w)}
    case H.Input.byte{+b, tail}:
      input.dead(~X, ~read, ~drive, ~restore, tail, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, K.rev(Nat, Op.code(Raw.Raw.byte{Word.to_nat(8n, b)}), ops), Wa.waits.one(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, ops, None{}, Raw.Raw.byte{Word.to_nat(8n, b)}, w))
    case H.Input.copy{+r, +tail}: copy.dead(~X, ~read, ~drive, ~restore, tail, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, Lo.Tabs.spot(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops), r), w, +o => v => input.dead(~X, ~read, ~drive, ~restore, tail, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, o, v))
    case H.Input.bind{_, _}: Rest.lost{{==}}

# The input, for the loop and for the raw host
# --------------------------------------------


# the input that the loop makes
def image(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +k: Nat, inp: H.Input) -> Maybe<&2, H.InputImage>:
  H.InputImage.of(~Bi.E(~X), ~X, ~M.route(~X, ~T.Bytes()), ~read, ~(s => x => size => Bi.local(~X, s, x, size)), Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), as, inp, k, Co.ports.of(~X, cs), Ct.Table.live(table))

def part(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +k: Nat, b: Maybe<&2, H.Backing>, bind: Bool, tail: Maybe<&2, H.InputImage>) -> Maybe<&2, H.InputImage>:
  H.InputImage.part(k, b, bind, tail, o => a => n => H.Host.read(~X, as, read, z => size => Bi.local(~X, Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), z, size), o, a, n), M.route(~X, ~T.Bytes(), Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})))

# LAW: an input is always a copy
def part.is(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +k: Nat, b: Maybe<&2, H.Backing>, +tail: Maybe<&2, H.InputImage>, own: Sp.Own(b)) ->
  {part(~X, ~read, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, k, b, False{}, tail) == Maybe.bind(&2, T.Bytes(), H.InputImage, Sp.sight(~X, ~read, Co.ports.of(~X, cs), as, Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), b), z => H.InputImage.add(z, tail)) : Maybe<&2, H.InputImage>}:
  match b own:
    case None{} _: {==}
    case Some{H.Backing{None{}, _, _, _}} _: {==}
    case Some{H.Backing{Some{+o}, +v, +a, +n}} e:
      K.none.some(Nat, {part(~X, ~read, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, k, Some{H.Backing{Some{o}, v, a, n}}, False{}, tail) == Maybe.bind(&2, T.Bytes(), H.InputImage, Sp.sight(~X, ~read, Co.ports.of(~X, cs), as, Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Some{H.Backing{Some{o}, v, a, n}}), z => H.InputImage.add(z, tail)) : Maybe<&2, H.InputImage>}, o,
        Equal.sym(Maybe<&2, Nat>, Some{o}, None{}, e))

def bind.none(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +k: Nat, b: Maybe<&2, H.Backing>, tail: Maybe<&2, H.InputImage>, own: Sp.Own(b)) -> {part(~X, ~read, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, k, b, True{}, tail) == None{} : Maybe<&2, H.InputImage>}:
  match b tail own:
    case None{} None{} _: {==}
    case None{} Some{_} _: {==}
    case Some{H.Backing{None{}, _, _, _}} None{} _: {==}
    case Some{H.Backing{None{}, _, _, _}} Some{_} _: {==}
    case Some{H.Backing{Some{_}, _, _, _}} None{} _: {==}
    case Some{H.Backing{Some{+o}, +v, +a, +n}} Some{+t} e:
      K.none.some(Nat, {part(~X, ~read, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, k, Some{H.Backing{Some{o}, v, a, n}}, True{}, Some{t}) == None{} : Maybe<&2, H.InputImage>}, o, Equal.sym(Maybe<&2, Nat>, Some{o}, None{}, e))

type Got<-Lost: Data, -P: @-ops: List<&2, Nat> -> Data, -Q: @-ops: List<&2, Nat> -> @-bs: T.Bytes() -> Data> is Data:
  Got.lost{e: Lost}
  Got.doom{ops: List<&2, Nat>, h: P(ops)}
  Got.here{ops: List<&2, Nat>, bs: T.Bytes(), h: Q(ops)(bs)}

# lost: low and the loop both refuse the input. doom: only the loop does, since a handle has not as many bytes. here: the raw host has the input of the loop
def Gets(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +j: T.Bytes(), +t: Maybe<&2, Lo.Tabs>, +it: Maybe<&2, H.InputImage>) -> Data:
  Got<K.P2({t == None{} : Maybe<&2, Lo.Tabs>}, {it == None{} : Maybe<&2, H.InputImage>}),
    o => Co.Three<{t == Some{Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, o)} : Maybe<&2, Lo.Tabs>}, {it == None{} : Maybe<&2, H.InputImage>}, Co.Waits(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, o, None{})>,
    o => bs => Co.Three<{t == Some{Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, o)} : Maybe<&2, Lo.Tabs>}, {it == Some{H.InputImage{False{}, bs, Co.ports.of(~X, cs), Nil{}}} : Maybe<&2, H.InputImage>},
      Co.Waits(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, o, Some{Co.raw.with(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, List.append(&2, Word(8n), j, bs), Nil{})})>>

def more.waits(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +a: T.Bytes(), +b: T.Bytes(), e: {a == b : T.Bytes()}, w: Co.Waits(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, ops, Some{Co.raw.with(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, a, Nil{})})) -> Co.Waits(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, ops, Some{Co.raw.with(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, b, Nil{})}):
  %e : Co.Waits(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, ops, Some{Co.raw.with(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, _, Nil{})})
  w

def add.gets(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +j: T.Bytes(), +q: T.Bytes(), +t: Maybe<&2, Lo.Tabs>, +it: Maybe<&2, H.InputImage>, h: Gets(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, List.append(&2, Word(8n), j, q), t, it)) ->
  Gets(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, j, t, H.InputImage.add(q, it)):
  match h:
    case Got.lost{Tuple{et, ei}}: Got.lost{(et, Equal.cong(Maybe<&2, H.InputImage>, Maybe<&2, H.InputImage>, z => H.InputImage.add(q, z), it, None{}, ei))}
    case Got.doom{+o, Co.Three{et, ei, w}}: Got.doom{o, Co.Three{et, Equal.cong(Maybe<&2, H.InputImage>, Maybe<&2, H.InputImage>, z => H.InputImage.add(q, z), it, None{}, ei), w}}
    case Got.here{+o, +bs, Co.Three{et, ei, w}}:
      Got.here{o, List.append(&2, Word(8n), q, bs), Co.Three{et, Equal.cong(Maybe<&2, H.InputImage>, Maybe<&2, H.InputImage>, z => H.InputImage.add(q, z), it, Some{H.InputImage{False{}, bs, Co.ports.of(~X, cs), Nil{}}}, ei),
        more.waits(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, o, List.append(&2, Word(8n), List.append(&2, Word(8n), j, q), bs), List.append(&2, Word(8n), j, List.append(&2, Word(8n), q, bs)), K.app.assoc(Word(8n), j, q, bs), w)}}

def dead.gets(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +j: T.Bytes(), +ops: List<&2, Nat>, +t: Maybe<&2, Lo.Tabs>, h: Dead(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, t)) -> Gets(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, j, t, None{}):
  match h:
    case Rest.lost{e}: Got.lost{(e, {==})}
    case Rest.here{+o, Tuple{e, w}}: Got.doom{o, Co.Three{e, {==}, w}}

def part.op(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +j: T.Bytes(), +h: Nat, +n: Nat, +m: Maybe<&2, T.Bytes()>, e: {Raw.Raw.take(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), h, 0n, n) == m : Maybe<&2, T.Bytes()>}) ->
  {Co.One(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, Co.raw.with(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, j, Nil{}), Raw.Raw.part{h, 0n, n}) == Raw.Raw.add(~X, Co.raw.with(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, j, Nil{}), m) : Maybe<&2, Raw.Raw.Host<X>>}:
  Equal.cong(Maybe<&2, T.Bytes()>, Maybe<&2, Raw.Raw.Host<X>>, z => Raw.Raw.add(~X, Co.raw.with(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, j, Nil{}), z), Raw.Raw.take(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), h, 0n, n), m, e)

def took.gets(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +tail: H.Input, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +j: T.Bytes(), +it: Maybe<&2, H.InputImage>, m: Maybe<&2, T.Bytes()>, w: Co.Waits(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, ops, Raw.Raw.add(~X, Co.raw.with(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, j, Nil{}), m)),
  ih: @+j: T.Bytes() -> @+o: List<&2, Nat> -> Co.Waits(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, o, Some{Co.raw.with(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, j, Nil{})}) -> Gets(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, j, Lo.Tabs.input(tail, Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, o)), it)) ->
  Gets(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, j, Lo.Tabs.input(tail, Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops)), Maybe.bind(&2, T.Bytes(), H.InputImage, m, z => H.InputImage.add(z, it))):
  match m:
    case None{}: dead.gets(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, j, ops, Lo.Tabs.input(tail, Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops)), input.dead(~X, ~read, ~drive, ~restore, tail, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, w))
    case Some{+q}: add.gets(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, j, q, Lo.Tabs.input(tail, Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops)), it, ih(List.append(&2, Word(8n), j, q))(ops)(w))

def Copies(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +tail: H.Input, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +j: T.Bytes(), +it: Maybe<&2, H.InputImage>, +s: Maybe<&2, Lo.Spot>, +m: Maybe<&2, T.Bytes()>) -> Data:
  Gets(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, j, Maybe.bind(&2, Lo.Spot, Lo.Tabs, s, z => Lo.Tabs.part(z, Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops), u => Lo.Tabs.input(tail, u))), Maybe.bind(&2, T.Bytes(), H.InputImage, m, z => H.InputImage.add(z, it)))

def copy.gets(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +tail: H.Input, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +j: T.Bytes(), +it: Maybe<&2, H.InputImage>, +b: Maybe<&2, H.Backing>, at: Sp.At(~X, ~read, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, b), w: Co.Waits(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, ops, Some{Co.raw.with(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, j, Nil{})}),
  ih: @+j: T.Bytes() -> @+o: List<&2, Nat> -> Co.Waits(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, o, Some{Co.raw.with(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, j, Nil{})}) -> Gets(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, j, Lo.Tabs.input(tail, Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, o)), it)) ->
  Copies(~X, ~read, ~drive, ~restore, tail, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, j, it, Lo.Tabs.spot.at(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, Nil{}), b), Sp.sight(~X, ~read, Co.ports.of(~X, cs), as, Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), b)):
  match at:
    case Sp.Found.lost{Tuple{+es, +el}}:
      %Equal.sym(Maybe<&2, Lo.Spot>, Lo.Tabs.spot.at(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, Nil{}), b), None{}, es) : Copies(~X, ~read, ~drive, ~restore, tail, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, j, it, _, Sp.sight(~X, ~read, Co.ports.of(~X, cs), as, Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), b))
      %Equal.sym(Maybe<&2, T.Bytes()>, Sp.sight(~X, ~read, Co.ports.of(~X, cs), as, Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), b), None{}, el) : Copies(~X, ~read, ~drive, ~restore, tail, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, j, it, None{}, _)
      Got.lost{({==}, {==})}
    case Sp.Found.here{+k, +n, +m, Co.Three{+es, +el, +et}}:
      %Equal.sym(Maybe<&2, Lo.Spot>, Lo.Tabs.spot.at(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, Nil{}), b), Some{Lo.Spot{k, n}}, es) : Copies(~X, ~read, ~drive, ~restore, tail, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, j, it, _, Sp.sight(~X, ~read, Co.ports.of(~X, cs), as, Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), b))
      %Equal.sym(Maybe<&2, T.Bytes()>, Sp.sight(~X, ~read, Co.ports.of(~X, cs), as, Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), b), m, el) : Copies(~X, ~read, ~drive, ~restore, tail, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, j, it, Some{Lo.Spot{k, n}}, _)
      took.gets(~X, ~read, ~drive, ~restore, tail, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, K.rev(Nat, Op.code(Raw.Raw.part{k, 0n, n}), ops), j, it, m,
        Wa.waits.to(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, ops, Co.raw.with(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, j, Nil{}), Raw.Raw.part{k, 0n, n}, Raw.Raw.add(~X, Co.raw.with(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, j, Nil{}), m), part.op(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, j, k, n, m, et), w), ih)

# LAW: the input of a step
def input.is(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, inp: H.Input, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +k: Nat, +ops: List<&2, Nat>, +j: T.Bytes(), +ok: Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), +w: Co.Waits(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, ops, Some{Co.raw.with(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, j, Nil{})})) ->
  Gets(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, j, Lo.Tabs.input(inp, Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops)), image(~X, ~read, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, k, inp)):
  match inp:
    case H.Input.end{}: Got.here{ops, Nil{}, Co.Three{{==}, {==}, more.waits(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, j, List.append(&2, Word(8n), j, Nil{}), Equal.sym(T.Bytes(), List.append(&2, Word(8n), j, Nil{}), j, K.app.nil(Word(8n), j)), w)}}
    case H.Input.byte{+b, +tail}:
      add.gets(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, j, [b], Lo.Tabs.input(tail, Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, K.rev(Nat, Op.code(Raw.Raw.byte{Word.to_nat(8n, b)}), ops))), image(~X, ~read, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, k, tail),
        input.is(~X, ~read, ~drive, ~restore, tail, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, k, K.rev(Nat, Op.code(Raw.Raw.byte{Word.to_nat(8n, b)}), ops), List.append(&2, Word(8n), j, [b]), ok,
          Wa.waits.to(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, ops, Co.raw.with(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, j, Nil{}), Raw.Raw.byte{Word.to_nat(8n, b)}, Some{Co.raw.with(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, List.append(&2, Word(8n), j, [b]), Nil{})}, byte.is(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, j, b), w)))
    case H.Input.copy{+r, +tail}:
      +live = Ct.Table.live(table)
      +b = H.Range.lookup(r, live)
      +it = image(~X, ~read, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, k, tail)
      %Equal.sym(Maybe<&2, H.InputImage>, part(~X, ~read, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, k, b, False{}, it), Maybe.bind(&2, T.Bytes(), H.InputImage, Sp.sight(~X, ~read, Co.ports.of(~X, cs), as, Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), b), z => H.InputImage.add(z, it)), part.is(~X, ~read, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, k, b, it, Sp.lookup.own(live, r, Sp.frees.of(~X, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, ok)))) :
        Gets(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, j, Lo.Tabs.input(H.Input.copy{r, tail}, Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops)), _)
      %Sp.spot.ops(~X, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, ops, b) : Copies(~X, ~read, ~drive, ~restore, tail, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, j, it, _, Sp.sight(~X, ~read, Co.ports.of(~X, cs), as, Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), b))
      copy.gets(~X, ~read, ~drive, ~restore, tail, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, j, it, b, Sp.found.is(~X, ~read, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, r, ok), w, +j => +o => v => input.is(~X, ~read, ~drive, ~restore, tail, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, k, o, j, ok, v))
    case H.Input.bind{+r, +tail}:
      +live = Ct.Table.live(table)
      Got.lost{({==}, bind.none(~X, ~read, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, k, H.Range.lookup(r, live), image(~X, ~read, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, k, tail), Sp.lookup.own(live, r, Sp.frees.of(~X, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, ok))))}
