# A step
# ======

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
import ./low_spot.bend as Sp
import ./low_slots.bend as Sl
import ./low_stop.bend as St
import ./low_change.bend as Ch
import ./low_input.bend as In


# Nothing is lent, so a machine may write everywhere
# --------------------------------------------------

def backing.safe(b: Maybe<&2, H.Backing>, -i: Nat, +k: Nat, +a: Nat, +e: Nat, h: Ta.Holds(H.Backing, b, Co.Free(i))) -> {H.Backing.safe(b, k, a, e) == True{} : Bool}:
  match b h:
    case None{} _: {==}
    case Some{H.Backing{None{}, _, _, _}} _: {==}
    case Some{H.Backing{Some{+o}, +v, +c, +n}} Tuple{e1, _}:
      K.none.some(Nat, {H.Backing.safe(Some{H.Backing{Some{o}, v, c, n}}, k, a, e) == True{} : Bool}, o, Equal.sym(Maybe<&2, Nat>, Some{o}, None{}, e1))

def regions.safe(t: H.Regions(), -f: Nat -> Nat, +k: Nat, +a: Nat, +e: Nat, h: Ta.All(H.Backing, t, j => Co.Free(f(j)))) -> {H.Regions.safe(t, k, a, e) == True{} : Bool}:
  match t h:
    case Tr.Tree.none{} _: {==}
    case Tr.Tree.node{+b, +l, +r} Tuple{hb, Tuple{hl, hr}}:
      K.and.i(H.Backing.safe(b, k, a, e) && H.Regions.safe(l, k, a, e), H.Regions.safe(r, k, a, e),
        K.and.i(H.Backing.safe(b, k, a, e), H.Regions.safe(l, k, a, e), backing.safe(b, f(0n), k, a, e, hb), regions.safe(l, j => f(Ta.Child(0n, j)), k, a, e, hl)), regions.safe(r, j => f(Ta.Child(1n, j)), k, a, e, hr))

def port.safe(~X: Data, c: Maybe<&2, Co.Cell<X>>, +k: Nat, +a: Nat, +e: Nat) -> {H.Port.safe(Maybe.map(&2, Co.Cell<X>, H.Port, z => Co.Cell.port(~X, z), c), k, a, e) == True{} : Bool}:
  match c:
    case None{}: {==}
    case Some{Co.Cell.idle{_}}: {==}
    case Some{Co.Cell.runs{_, _}}: {==}
    case Some{Co.Cell.ended{_}}: {==}
    case Some{Co.Cell.gone{_}}: {==}

def ports.safe(~X: Data, cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +k: Nat, +a: Nat, +e: Nat) -> {H.Ports.safe(Co.ports.of(~X, cs), k, a, e) == True{} : Bool}:
  match cs:
    case Tr.Tree.none{}: {==}
    case Tr.Tree.node{+c, +l, +r}:
      +p = Maybe.map(&2, Co.Cell<X>, H.Port, z => Co.Cell.port(~X, z), c)
      K.and.i(H.Port.safe(p, k, a, e) && H.Ports.safe(Co.ports.of(~X, l), k, a, e), H.Ports.safe(Co.ports.of(~X, r), k, a, e),
        K.and.i(H.Port.safe(p, k, a, e), H.Ports.safe(Co.ports.of(~X, l), k, a, e), port.safe(~X, c, k, a, e), ports.safe(~X, l, k, a, e)), ports.safe(~X, r, k, a, e))

def live.safe(~X: Data, +t: H.Regions(), +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +k: Nat, h: Ta.All(H.Backing, t, Co.Free), +a: Nat, +n: Nat) -> {H.Live.safe(H.Live{k, t, Co.ports.of(~X, cs)}, a, n) == True{} : Bool}:
  +e = Nat.add(a, n)
  %Equal.sym(Bool, H.Regions.safe(t, k, a, e) && H.Ports.safe(Co.ports.of(~X, cs), k, a, e), True{}, K.and.i(H.Regions.safe(t, k, a, e), H.Ports.safe(Co.ports.of(~X, cs), k, a, e), regions.safe(t, j => j, k, a, e, h), ports.safe(~X, cs, k, a, e))) :
    {(Nat.is_eq(n, 0n) || _) == True{} : Bool}
  K.or.t(Nat.is_eq(n, 0n))

# The end of a step that has no meaning
# -------------------------------------

def freed.dead(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, h: Maybe<&2, Nat>, w: Co.Waits(~X, ~read, ~drive, ~restore, f, g, ops, None{})) -> Co.Waits(~X, ~read, ~drive, ~restore, f, g, Lo.Tabs.freed(h, ops), None{}):
  match h:
    case None{}: w
    case Some{0n}: w
    case Some{1n+(+k)}: Wa.waits.one(~X, ~read, ~drive, ~restore, f, g, ops, None{}, Raw.Raw.free{1n+k}, w)

def release.dead(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, zs: List<&2, Nat>, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +held: Tr.Tree<Maybe<&2, Nat>>, +table: Ct.Table, +slots: Tr.Tree<Maybe<&2, Lo.Slot>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +size: Nat, +links: Ct.Links(), +rt: Ct.Routes(), +ops: List<&2, Nat>, w: Co.Waits(~X, ~read, ~drive, ~restore, f, g, ops, None{})) ->
  Co.Waits(~X, ~read, ~drive, ~restore, f, g, Co.Tabs.ops(Lo.Tabs.release(zs, held, table, slots, marks, top, size, links, rt, ops)), None{}):
  match zs:
    case Nil{}: w
    case Con{+a, rest}:
      +h = Tn.Tree.nat.get(~Nat, held, a)
      release.dead(~X, ~read, ~drive, ~restore, rest, f, g, Ct.Tree.erase(~Nat, held, a), table, slots, marks, top, size, links, rt, Lo.Tabs.freed(h, ops), freed.dead(~X, ~read, ~drive, ~restore, f, g, ops, h, w))

# low goes on, but the loop has stopped, and the raw host will at the next message
def dead.same(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +k: Nat, c: Maybe<&2, Ct.Changed>, +r: H.Response<H.Host<Bi.E(~X), X>>, wrong: Co.Wrong(~X, r), w: Co.Waits(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, K.rev(Nat, Op.code(Raw.Raw.run{k}), ops), None{})) ->
  Co.Same(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, Lo.Did.of(Lo.Tabs.changed(Lo.Tabs.set(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, K.rev(Nat, Op.code(Raw.Raw.run{k}), ops)), k, Lo.Slot.runs{}), c), H.Answer.ok{}), r):
  match c:
    case None{}: Co.Case.bad{({==}, wrong)}
    case Some{Ct.Changed{+t, +zs}}:
      +slots = Tn.Tree.nat.add(~Lo.Slot, Co.slots.of(~X, cs), k, Lo.Slot.runs{})
      +rt = Ct.Routes.of(ls, Tr.Tree.none{})
      Co.Case.doom{Co.Doom{Lo.Tabs.release(zs, Co.held.of(ps), t, slots, marks, top, Raw.Raw.size(i), ls, rt, K.rev(Nat, Op.code(Raw.Raw.run{k}), ops)), H.Answer.ok{}, Co.Four{{==}, wrong, {==},
        release.dead(~X, ~read, ~drive, ~restore, zs, Co.Fix{roles, x, i, rs, ls}, g, Co.held.of(ps), t, slots, marks, top, Raw.Raw.size(i), ls, rt, K.rev(Nat, Op.code(Raw.Raw.run{k}), ops), w)}}}

# The step
# --------

# what the loop makes of the port, the input and the change
def begun(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +k: Nat, +y: X, p: Maybe<&2, H.Port>, img: Maybe<&2, H.InputImage>, c: Maybe<&2, Ct.Changed>) -> H.Response<H.Host<Bi.E(~X), X>>:
  H.Host.record(~Bi.E(~X), ~X, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), as, k, y, H.Port.launch(~X, k, p, img, m => bs => drive(H.Live{k, Ct.Table.live(table), Co.ports.of(~X, cs)})(m)(y)(bs)), Maybe.map(&2, Ct.Changed, Bi.E(~X), z => M.changed(~X, ~T.Bytes(), Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), z), c))

# the same after the machine has started
def launched(~X: Data, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +k: Nat, +y: X, d: Maybe<&2, H.Pulse<X>>, c: Maybe<&2, Ct.Changed>) -> H.Response<H.Host<Bi.E(~X), X>>:
  H.Host.record(~Bi.E(~X), ~X, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), as, k, y, Maybe.map(&2, H.Pulse<X>, H.Launch<X>, r => H.Launch{Tn.Tree.nat.add(~H.Port, Co.ports.of(~X, cs), k, H.Port.running{Nil{}}), r}, d), Maybe.map(&2, Ct.Changed, Bi.E(~X), z => M.changed(~X, ~T.Bytes(), Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), z), c))


def run.op(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +k: Nat, +y: X, +bs: T.Bytes(), +d: Maybe<&2, H.Pulse<X>>, es: {Tn.Tree.nat.get(~Raw.Raw.Slot<X>, ss, k) == Some{Raw.Raw.Slot.idle{y}} : Maybe<&2, Raw.Raw.Slot<X>>}, ed: {drive(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}})(False{})(y)(bs) == d : Maybe<&2, H.Pulse<X>>}) ->
  {Co.One(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, Co.raw.with(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, bs, Nil{}), Raw.Raw.run{k}) == Raw.Raw.started(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), k, d) : Maybe<&2, Raw.Raw.Host<X>>}:
  %ed : {Raw.Raw.running(~X, Co.raw.with(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, bs, Nil{}), k, Tn.Tree.nat.get(~Raw.Raw.Slot<X>, ss, k), drive(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}})(False{})) == Raw.Raw.started(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), k, _) : Maybe<&2, Raw.Raw.Host<X>>}
  %Equal.sym(Maybe<&2, Raw.Raw.Slot<X>>, Tn.Tree.nat.get(~Raw.Raw.Slot<X>, ss, k), Some{Raw.Raw.Slot.idle{y}}, es) :
    {Raw.Raw.running(~X, Co.raw.with(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, bs, Nil{}), k, _, drive(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}})(False{})) == Raw.Raw.started(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), k, drive(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}})(False{})(y)(bs)) : Maybe<&2, Raw.Raw.Host<X>>}
  {==}

def ran.same(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +k: Nat, +y: X, +p: H.Pulse<X>, +c: Maybe<&2, Ct.Changed>, h: Ch.Moves(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, Tn.Tree.nat.add(~Co.Cell<X>, cs, k, Co.Cell.runs{y, p}), Fi.edit(~H.Actor<X>, as, k, Fi.Edit.put{Some{H.Actor{y, Some{p}}}}), Fi.edit(~Raw.Raw.Slot<X>, ss, k, Fi.Edit.put{Some{Raw.Raw.Slot.busy{p}}}), marks, top, asked, row, g, K.rev(Nat, Op.code(Raw.Raw.run{k}), ops), c)) ->
  Co.Same(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, Lo.Did.of(Lo.Tabs.changed(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, Tn.Tree.nat.add(~Co.Cell<X>, cs, k, Co.Cell.runs{y, p}), Fi.edit(~H.Actor<X>, as, k, Fi.Edit.put{Some{H.Actor{y, Some{p}}}}), Fi.edit(~Raw.Raw.Slot<X>, ss, k, Fi.Edit.put{Some{Raw.Raw.Slot.busy{p}}}), marks, top, asked, row}, K.rev(Nat, Op.code(Raw.Raw.run{k}), ops)), c), H.Answer.ok{}), launched(~X, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, k, y, Some{p}, c)):
  match h:
    case Ch.Moved.lost{e}:
      %Equal.sym(Maybe<&2, Ct.Changed>, c, None{}, e) : Co.Same(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, Lo.Did.of(Lo.Tabs.changed(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, Tn.Tree.nat.add(~Co.Cell<X>, cs, k, Co.Cell.runs{y, p}), Fi.edit(~H.Actor<X>, as, k, Fi.Edit.put{Some{H.Actor{y, Some{p}}}}), Fi.edit(~Raw.Raw.Slot<X>, ss, k, Fi.Edit.put{Some{Raw.Raw.Slot.busy{p}}}), marks, top, asked, row}, K.rev(Nat, Op.code(Raw.Raw.run{k}), ops)), _), H.Answer.ok{}), launched(~X, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, k, y, Some{p}, _))
      Co.Case.bad{({==}, {==})}
    case Ch.Moved.here{+t, +p2, +h2, +o, Co.Four{el, +er, ok, w}}:
      Co.Case.say{Co.Said{Co.Core{t, p2, h2, Tn.Tree.nat.add(~Co.Cell<X>, cs, k, Co.Cell.runs{y, p}), Fi.edit(~H.Actor<X>, as, k, Fi.Edit.put{Some{H.Actor{y, Some{p}}}}), Fi.edit(~Raw.Raw.Slot<X>, ss, k, Fi.Edit.put{Some{Raw.Raw.Slot.busy{p}}}), marks, top, asked, row}, o, H.Answer.ok{}, Co.Four{
        Equal.cong(Maybe<&2, Lo.Tabs>, Lo.Did, z => Lo.Did.of(z, H.Answer.ok{}), Lo.Tabs.changed(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, Tn.Tree.nat.add(~Co.Cell<X>, cs, k, Co.Cell.runs{y, p}), Fi.edit(~H.Actor<X>, as, k, Fi.Edit.put{Some{H.Actor{y, Some{p}}}}), Fi.edit(~Raw.Raw.Slot<X>, ss, k, Fi.Edit.put{Some{Raw.Raw.Slot.busy{p}}}), marks, top, asked, row}, K.rev(Nat, Op.code(Raw.Raw.run{k}), ops)), c), Some{Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{t, p2, h2, Tn.Tree.nat.add(~Co.Cell<X>, cs, k, Co.Cell.runs{y, p}), Fi.edit(~H.Actor<X>, as, k, Fi.Edit.put{Some{H.Actor{y, Some{p}}}}), Fi.edit(~Raw.Raw.Slot<X>, ss, k, Fi.Edit.put{Some{Raw.Raw.Slot.busy{p}}}), marks, top, asked, row}, o)}, el),
        Equal.trans(H.Response<H.Host<Bi.E(~X), X>>, launched(~X, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, k, y, Some{p}, c), H.Response{H.Host{Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{t, p2, h2, Tn.Tree.nat.add(~Co.Cell<X>, cs, k, Co.Cell.runs{y, p}), Fi.edit(~H.Actor<X>, as, k, Fi.Edit.put{Some{H.Actor{y, Some{p}}}}), Fi.edit(~Raw.Raw.Slot<X>, ss, k, Fi.Edit.put{Some{Raw.Raw.Slot.busy{p}}}), marks, top, asked, row}), Tn.Tree.nat.add(~H.Port, Co.ports.of(~X, cs), k, H.Port.running{Nil{}}), Tn.Tree.nat.add(~H.Actor<X>, as, k, H.Actor{y, Some{p}})}, H.Answer.ok{}}, H.Response{Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{t, p2, h2, Tn.Tree.nat.add(~Co.Cell<X>, cs, k, Co.Cell.runs{y, p}), Fi.edit(~H.Actor<X>, as, k, Fi.Edit.put{Some{H.Actor{y, Some{p}}}}), Fi.edit(~Raw.Raw.Slot<X>, ss, k, Fi.Edit.put{Some{Raw.Raw.Slot.busy{p}}}), marks, top, asked, row}), H.Answer.ok{}},
          Equal.cong(Maybe<&2, Bi.E(~X)>, H.Response<H.Host<Bi.E(~X), X>>, z => H.Host.record(~Bi.E(~X), ~X, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), as, k, y, Some{H.Launch{Tn.Tree.nat.add(~H.Port, Co.ports.of(~X, cs), k, H.Port.running{Nil{}}), p}}, z), Maybe.map(&2, Ct.Changed, Bi.E(~X), z => M.changed(~X, ~T.Bytes(), Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), z), c), Some{Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{t, p2, h2, Tn.Tree.nat.add(~Co.Cell<X>, cs, k, Co.Cell.runs{y, p}), Fi.edit(~H.Actor<X>, as, k, Fi.Edit.put{Some{H.Actor{y, Some{p}}}}), Fi.edit(~Raw.Raw.Slot<X>, ss, k, Fi.Edit.put{Some{Raw.Raw.Slot.busy{p}}}), marks, top, asked, row})}, er),
          Equal.cong(H.Ports(), H.Response<H.Host<Bi.E(~X), X>>, z => H.Response{H.Host{Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{t, p2, h2, Tn.Tree.nat.add(~Co.Cell<X>, cs, k, Co.Cell.runs{y, p}), Fi.edit(~H.Actor<X>, as, k, Fi.Edit.put{Some{H.Actor{y, Some{p}}}}), Fi.edit(~Raw.Raw.Slot<X>, ss, k, Fi.Edit.put{Some{Raw.Raw.Slot.busy{p}}}), marks, top, asked, row}), z, Tn.Tree.nat.add(~H.Actor<X>, as, k, H.Actor{y, Some{p}})}, H.Answer.ok{}}, Tn.Tree.nat.add(~H.Port, Co.ports.of(~X, cs), k, H.Port.running{Nil{}}), Co.ports.of(~X, Tn.Tree.nat.add(~Co.Cell<X>, cs, k, Co.Cell.runs{y, p})), Sl.ports.turned(~X, cs, k, Co.Cell.runs{y, p}))), ok, w}}}

def launch.same(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +k: Nat, +y: X, d: Maybe<&2, H.Pulse<X>>, +c: Maybe<&2, Ct.Changed>, frees: Ch.Frees(c), +ok: Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), w: Co.Waits(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, K.rev(Nat, Op.code(Raw.Raw.run{k}), ops), Raw.Raw.started(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), k, d))) ->
  Co.Same(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, Lo.Did.of(Lo.Tabs.changed(Lo.Tabs.set(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, K.rev(Nat, Op.code(Raw.Raw.run{k}), ops)), k, Lo.Slot.runs{}), c), H.Answer.ok{}), launched(~X, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, k, y, d, c)):
  match d:
    case None{}: dead.same(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, k, c, launched(~X, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, k, y, None{}, c), {==}, w)
    case Some{+p}:
      %Equal.sym(Lo.Tabs, Lo.Tabs.set(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, K.rev(Nat, Op.code(Raw.Raw.run{k}), ops)), k, Lo.Slot.runs{}), Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, Tn.Tree.nat.add(~Co.Cell<X>, cs, k, Co.Cell.runs{y, p}), Fi.edit(~H.Actor<X>, as, k, Fi.Edit.put{Some{H.Actor{y, Some{p}}}}), Fi.edit(~Raw.Raw.Slot<X>, ss, k, Fi.Edit.put{Some{Raw.Raw.Slot.busy{p}}}), marks, top, asked, row}, K.rev(Nat, Op.code(Raw.Raw.run{k}), ops)), Sl.tabs.turned(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, K.rev(Nat, Op.code(Raw.Raw.run{k}), ops), k, Co.Cell.runs{y, p}, Fi.Edit.put{Some{H.Actor{y, Some{p}}}}, Fi.Edit.put{Some{Raw.Raw.Slot.busy{p}}})) :
        Co.Same(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, Lo.Did.of(Lo.Tabs.changed(_, c), H.Answer.ok{}), launched(~X, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, k, y, Some{p}, c))
      ran.same(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, k, y, p, c, Ch.moves.at(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, Tn.Tree.nat.add(~Co.Cell<X>, cs, k, Co.Cell.runs{y, p}), Fi.edit(~H.Actor<X>, as, k, Fi.Edit.put{Some{H.Actor{y, Some{p}}}}), Fi.edit(~Raw.Raw.Slot<X>, ss, k, Fi.Edit.put{Some{Raw.Raw.Slot.busy{p}}}), marks, top, asked, row, g, K.rev(Nat, Op.code(Raw.Raw.run{k}), ops), c, frees,
        Sl.ok.turned(~X, Co.Fix{roles, x, i, rs, ls}, table, ps, hs, cs, as, ss, marks, top, asked, row, k, Co.Cell.runs{y, p}, Fi.Edit.put{Some{H.Actor{y, Some{p}}}}, Fi.Edit.put{Some{Raw.Raw.Slot.busy{p}}}, (Tp.get.same(~H.Actor<X>, as, k, H.Actor{y, Some{p}}), Tp.get.same(~Raw.Raw.Slot<X>, ss, k, Raw.Raw.Slot.busy{p})), ok), w))

# after the input
def Begins(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +k: Nat, +y: X, +drops: List<&2, H.Range>, +t: Maybe<&2, Lo.Tabs>, +p: Maybe<&2, H.Port>, +img: Maybe<&2, H.InputImage>) -> Data:
  Co.Same(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, Lo.Low.ran(k, drops, t), begun(~X, ~read, ~drive, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, k, y, p, img, Ct.Table.change(table, H.Change{Nil{}, drops})))

def begun.none(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +k: Nat, +y: X, c: Maybe<&2, Ct.Changed>) ->
  Co.Wrong(~X, begun(~X, ~read, ~drive, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, k, y, Some{H.Port.idle{0n}}, None{}, c)):
  match c:
    case None{}: {==}
    case Some{_}: {==}

def begins.at(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, free: Rl.Drive.is_free(X, drive), +k: Nat, +y: X, +drops: List<&2, H.Range>, +t: Maybe<&2, Lo.Tabs>, +img: Maybe<&2, H.InputImage>, h: In.Gets(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, Nil{}, t, img),
  +es: {Tn.Tree.nat.get(~Raw.Raw.Slot<X>, ss, k) == Some{Raw.Raw.Slot.idle{y}} : Maybe<&2, Raw.Raw.Slot<X>>}, +ok: Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})) -> Begins(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, k, y, drops, t, Some{H.Port.idle{0n}}, img):
  match h:
    case In.Got.lost{Tuple{+et, +ei}}:
      %Equal.sym(Maybe<&2, Lo.Tabs>, t, None{}, et) : Begins(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, k, y, drops, _, Some{H.Port.idle{0n}}, img)
      %Equal.sym(Maybe<&2, H.InputImage>, img, None{}, ei) : Begins(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, k, y, drops, None{}, Some{H.Port.idle{0n}}, _)
      Co.Case.bad{({==}, begun.none(~X, ~read, ~drive, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, k, y, Ct.Table.change(table, H.Change{Nil{}, drops})))}
    case In.Got.doom{+o, Co.Three{+et, +ei, w}}:
      %Equal.sym(Maybe<&2, Lo.Tabs>, t, Some{Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, o)}, et) : Begins(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, k, y, drops, _, Some{H.Port.idle{0n}}, img)
      %Equal.sym(Maybe<&2, H.InputImage>, img, None{}, ei) : Begins(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, k, y, drops, Some{Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, o)}, Some{H.Port.idle{0n}}, _)
      dead.same(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, o, k, Ct.Table.change(table, H.Change{Nil{}, drops}), begun(~X, ~read, ~drive, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, k, y, Some{H.Port.idle{0n}}, None{}, Ct.Table.change(table, H.Change{Nil{}, drops})), begun.none(~X, ~read, ~drive, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, k, y, Ct.Table.change(table, H.Change{Nil{}, drops})),
        Wa.waits.one(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, o, None{}, Raw.Raw.run{k}, w))
    case In.Got.here{+o, +bs, Co.Three{+et, +ei, w}}:
      +d = drive(H.Live{k, Tr.Tree.none{}, Tr.Tree.none{}})(False{})(y)(bs)
      %Equal.sym(Maybe<&2, Lo.Tabs>, t, Some{Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, o)}, et) : Begins(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, k, y, drops, _, Some{H.Port.idle{0n}}, img)
      %Equal.sym(Maybe<&2, H.InputImage>, img, Some{H.InputImage{False{}, bs, Co.ports.of(~X, cs), Nil{}}}, ei) : Begins(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, k, y, drops, Some{Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, o)}, Some{H.Port.idle{0n}}, _)
      %Equal.sym(Maybe<&2, H.Pulse<X>>, drive(H.Live{k, Ct.Table.live(table), Co.ports.of(~X, cs)})(False{})(y)(bs), d, free(k)(Ct.Table.live(table))(Co.ports.of(~X, cs))(y)(bs)(+a => +n => live.safe(~X, Ct.Table.live(table), cs, k, Sp.frees.of(~X, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, ok), a, n))) :
        Co.Same(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, Lo.Low.ran(k, drops, Some{Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, o)}), launched(~X, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, k, y, _, Ct.Table.change(table, H.Change{Nil{}, drops})))
      launch.same(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, o, k, y, d, Ct.Table.change(table, H.Change{Nil{}, drops}), Ch.change.free(table, H.Change{Nil{}, drops}, Sp.frees.of(~X, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, ok)), ok,
        Wa.waits.to(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, o, Co.raw.with(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, bs, Nil{}), Raw.Raw.run{k}, Raw.Raw.started(~X, Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), k, d), run.op(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, k, y, bs, d, es, {==}), w))

# what the loop does with the machine cur and the tables e
def launches(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +k: Nat, drops: List<&2, H.Range>, inp: H.Input, cur: Maybe<&2, H.Actor<X>>, e: Maybe<&2, Bi.E(~X)>) -> H.Response<H.Host<Bi.E(~X), X>>:
  H.Host.launch(~Bi.E(~X), ~X, ~M.route(~X, ~T.Bytes()), ~read, ~(s => x => size => Bi.local(~X, s, x, size)), Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), Co.ports.of(~X, cs), as, k, cur, e, inp, drops,
    e => M.registry(~X, ~T.Bytes(), e), s => c => M.change(~X, ~T.Bytes(), s, c), e => k => l => m => y => bs => drive(l)(m)(y)(bs))

# the tables of the loop, when the ranges that stay are there
def stays(~X: Data, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, b: Bool) -> Maybe<&2, Bi.E(~X)>:
  Maybe.map(&2, Ct.Changed, Bi.E(~X), z => M.changed(~X, ~T.Bytes(), Co.env.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), z), Bool.pick(Maybe<&2, Ct.Changed>, b, Some{Ct.Changed{table, Nil{}}}, None{}))

def Steps(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +k: Nat, +keep: List<&2, H.Range>, +drops: List<&2, H.Range>, +inp: H.Input, +s: Maybe<&2, Lo.Slot>, +cur: Maybe<&2, H.Actor<X>>) -> Data:
  Co.Same(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, Lo.Low.runs(k, s, keep, drops, inp, Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops)), launches(~X, ~read, ~drive, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, k, drops, inp, cur, stays(~X, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, Ct.Table.keep(keep, table))))

# a machine that waits for its input
def Turns(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +k: Nat, +y: X, +drops: List<&2, H.Range>, +inp: H.Input, +b: Bool) -> Data:
  Co.Same(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, Lo.Low.ran(k, drops, Bool.pick(Maybe<&2, Lo.Tabs>, b, Lo.Tabs.input(inp, Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops)), None{})),
    launches(~X, ~read, ~drive, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, k, drops, inp, Some{H.Actor{y, None{}}}, stays(~X, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, b)))

def idle.step(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, free: Rl.Drive.is_free(X, drive), +k: Nat, +y: X, +drops: List<&2, H.Range>, +inp: H.Input, b: Bool, +ep: {Tn.Tree.nat.get(~H.Port, Co.ports.of(~X, cs), k) == Some{H.Port.idle{0n}} : Maybe<&2, H.Port>},
  +es: {Tn.Tree.nat.get(~Raw.Raw.Slot<X>, ss, k) == Some{Raw.Raw.Slot.idle{y}} : Maybe<&2, Raw.Raw.Slot<X>>}, +ok: Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), +w: Co.Waits(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, ops, Some{Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})})) -> Turns(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, k, y, drops, inp, b):
  match b:
    case False{}: Co.Case.bad{({==}, {==})}
    case True{}:
      +t = Lo.Tabs.input(inp, Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops))
      +img = In.image(~X, ~read, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, k, inp)
      %Equal.sym(Maybe<&2, H.Port>, Tn.Tree.nat.get(~H.Port, Co.ports.of(~X, cs), k), Some{H.Port.idle{0n}}, ep) : Begins(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, k, y, drops, t, _, img)
      begins.at(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, free, k, y, drops, t, img, In.input.is(~X, ~read, ~drive, ~restore, inp, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, k, ops, Nil{}, ok, w), es, ok)

def actor.known(~X: Data, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +k: Nat, +v: Co.Cell<X>, ec: {Tn.Tree.nat.get(~Co.Cell<X>, cs, k) == Some{v} : Maybe<&2, Co.Cell<X>>}, ok: Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})) -> {Tn.Tree.nat.get(~H.Actor<X>, as, k) == Co.Cell.actor(X, v) : Maybe<&2, H.Actor<X>>}:
  K.p2.fst({Tn.Tree.nat.get(~H.Actor<X>, as, k) == Co.Cell.actor(X, v) : Maybe<&2, H.Actor<X>>}, {Tn.Tree.nat.get(~Raw.Raw.Slot<X>, ss, k) == Co.Cell.raw(X, v) : Maybe<&2, Raw.Raw.Slot<X>>}, Sl.cell.known(~X, Co.Fix{roles, x, i, rs, ls}, table, ps, hs, cs, as, ss, marks, top, asked, row, k, v, ec, ok))

def actor.none(~X: Data, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +k: Nat, +e: {Tn.Tree.nat.get(~Co.Cell<X>, cs, k) == None{} : Maybe<&2, Co.Cell<X>>}, h: Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})) -> {Tn.Tree.nat.get(~H.Actor<X>, as, k) == None{} : Maybe<&2, H.Actor<X>>}:
  K.p2.fst({Tn.Tree.nat.get(~H.Actor<X>, as, k) == None{} : Maybe<&2, H.Actor<X>>}, {Tn.Tree.nat.get(~Raw.Raw.Slot<X>, ss, k) == None{} : Maybe<&2, Raw.Raw.Slot<X>>}, Sl.none.known(~X, Co.Fix{roles, x, i, rs, ls}, table, ps, hs, cs, as, ss, marks, top, asked, row, k, e, h))

def step.at(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, free: Rl.Drive.is_free(X, drive), +k: Nat, +keep: List<&2, H.Range>, +drops: List<&2, H.Range>, +inp: H.Input, c: Maybe<&2, Co.Cell<X>>, +ec: {Tn.Tree.nat.get(~Co.Cell<X>, cs, k) == c : Maybe<&2, Co.Cell<X>>}, +ok: Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), +w: Co.Waits(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, ops, Some{Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})})) ->
  Steps(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, k, keep, drops, inp, Maybe.map(&2, Co.Cell<X>, Lo.Slot, z => Co.Cell.slot(~X, z), c), Tn.Tree.nat.get(~H.Actor<X>, as, k)):
  match c:
    case None{}:
      %Equal.sym(Maybe<&2, H.Actor<X>>, Tn.Tree.nat.get(~H.Actor<X>, as, k), None{}, actor.none(~X, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, k, ec, ok)) : Steps(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, k, keep, drops, inp, None{}, _)
      Co.Case.bad{({==}, {==})}
    case Some{Co.Cell.idle{+y}}:
      %Equal.sym(Maybe<&2, H.Actor<X>>, Tn.Tree.nat.get(~H.Actor<X>, as, k), Some{H.Actor{y, None{}}}, actor.known(~X, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, k, Co.Cell.idle{y}, ec, ok)) : Steps(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, k, keep, drops, inp, Some{Lo.Slot.idle{}}, _)
      idle.step(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, free, k, y, drops, inp, Ct.Table.keep(keep, table), St.port.at(~X, cs, k, Co.Cell.idle{y}, ec), St.raw.known(~X, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, k, Co.Cell.idle{y}, ec, ok), ok, w)
    case Some{Co.Cell.runs{+y, +p}}:
      %Equal.sym(Maybe<&2, H.Actor<X>>, Tn.Tree.nat.get(~H.Actor<X>, as, k), Some{H.Actor{y, Some{p}}}, actor.known(~X, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, k, Co.Cell.runs{y, p}, ec, ok)) : Steps(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, k, keep, drops, inp, Some{Lo.Slot.runs{}}, _)
      Co.Case.bad{({==}, {==})}
    case Some{Co.Cell.ended{+y}}:
      %Equal.sym(Maybe<&2, H.Actor<X>>, Tn.Tree.nat.get(~H.Actor<X>, as, k), Some{H.Actor.ended{y}}, actor.known(~X, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, k, Co.Cell.ended{y}, ec, ok)) : Steps(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, k, keep, drops, inp, Some{Lo.Slot.ended{}}, _)
      Co.Case.bad{({==}, {==})}
    case Some{Co.Cell.gone{+b}}:
      %Equal.sym(Maybe<&2, H.Actor<X>>, Tn.Tree.nat.get(~H.Actor<X>, as, k), None{}, actor.known(~X, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, k, Co.Cell.gone{b}, ec, ok)) : Steps(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, k, keep, drops, inp, Some{Lo.Slot.gone{}}, _)
      Co.Case.bad{({==}, {==})}

# LAW: a step
def step.is(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +table: Ct.Table, +ps: Tr.Tree<Maybe<&2, Co.Priv>>, +hs: Tr.Tree<Maybe<&2, Co.Hold>>, +cs: Tr.Tree<Maybe<&2, Co.Cell<X>>>, +as: Tr.Tree<Maybe<&2, H.Actor<X>>>, +ss: Tr.Tree<Maybe<&2, Raw.Raw.Slot<X>>>, +marks: Tr.Tree<Maybe<&2, Nat>>, +top: Nat, +asked: List<&2, T.Bytes()>, +row: List<&2, Raw.Raw.Seen>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, free: Rl.Drive.is_free(X, drive), +k: Nat, c: H.Change, +inp: H.Input, +ok: Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), +w: Co.Waits(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, ops, Some{Co.raw.of(X, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row})})) -> Co.Does(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, g, Lo.Low.does(Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}, ops), H.Request.step{k, c, inp}), Co.Perform(~X, ~read, ~drive, ~restore, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Co.Core{table, ps, hs, cs, as, ss, marks, top, asked, row}), H.Request.step{k, c, inp})):
  match c:
    case H.Change{+keep, +drops}:
      Co.Case2.now{(
        %Equal.sym(Maybe<&2, Lo.Slot>, Tn.Tree.nat.get(~Lo.Slot, Co.slots.of(~X, cs), k), Maybe.map(&2, Co.Cell<X>, Lo.Slot, z => Co.Cell.slot(~X, z), Tn.Tree.nat.get(~Co.Cell<X>, cs, k)), Tm.get.is(~Co.Cell<X>, ~Lo.Slot, ~Co.Cell.slot(~X), cs, k)) :
          Steps(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, k, keep, drops, inp, _, Tn.Tree.nat.get(~H.Actor<X>, as, k));
        step.at(~X, ~read, ~drive, ~restore, roles, x, i, rs, ls, table, ps, hs, cs, as, ss, marks, top, asked, row, g, ops, free, k, keep, drops, inp, Tn.Tree.nat.get(~Co.Cell<X>, cs, k), {==}, ok, w))}
