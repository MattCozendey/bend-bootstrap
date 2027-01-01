# The raw host with low does what the loop does
# =============================================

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
import ./low_waits.bend as Wa
import ./low_turn.bend as Tu
import ./low_does.bend as Do
import ./low_ends.bend as En
import ./low_loop.bend as Lp


# nothing is stored but the input
def first.core(-X: Data, i: T.Bytes(), row: List<&2, Raw.Raw.Seen>) -> Co.Core<X>:
  Co.Core{Ct.Table.new(), Tr.Tree.none{}, Tn.Tree.nat.add(~Co.Hold, Tr.Tree.none{}, 0n, Co.Hold{i, 0n}), Tr.Tree.none{}, Tr.Tree.none{}, Tr.Tree.none{}, Tr.Tree.none{}, 1n, Nil{}, row}

def first.ok(~X: Data, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +row: List<&2, Raw.Raw.Seen>) -> Co.Ok(~X, Co.Fix{roles, x, i, rs, ls}, first.core(X, i, row)):
  Co.Fine{Unit{}, {==}, {==}, Unit{}, Unit{}, Unit{}, Unit{}}

def raw.is(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +G: Nat, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +row: List<&2, Raw.Raw.Seen>, +act: H.Action<C>) -> {Rl.by_raw(~X, ~read, ~drive, ~restore, ~C, ~Lo.Low<C>, ~Lo.Low.start(~C), ~Lo.Low.step(~C, ~next), G, roles, x, i, rs, ls, act, row) == Tu.rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, first.core(X, i, row)), Lo.Low.go(~C, ~next, Lo.Low.most(), Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, first.core(X, i, row), Nil{}), act)) : Oc.Outcome}:
  Equal.cong(Maybe<&2, List<&2, Nat>>, Oc.Outcome, z => Tu.rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, first.core(X, i, row)), Lo.Low.size(~C, ~next, z, ls, act)), Raw.Raw.read(Raw.Raw.write([Raw.Raw.size(i)])), Some{[Raw.Raw.size(i)]}, Op.numbers.read([Raw.Raw.size(i)]))

def loop.is(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +F: Nat, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +row: List<&2, Raw.Raw.Seen>, +act: H.Action<C>) -> {Rl.by_loop(~X, ~read, ~drive, ~restore, ~C, ~next, F, roles, x, i, rs, ls, act, row) == En.loopy(~X, ~read, ~drive, ~restore, ~C, ~next, F, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, first.core(X, i, row)), act) : Oc.Outcome}:
  Equal.cong(List<&2, T.Bytes()>, Oc.Outcome, z => En.loopy(~X, ~read, ~drive, ~restore, ~C, ~next, F, H.Host{M.Env{M.Plan{roles, Ct.Routes.of(ls, Tr.Tree.none{}), x, i, rs}, Ct.Net{ls, Rl.Seen.fate(row)}, M.Mail{Ct.Table.new(), Tr.Tree.none{}}, z, Nil{}}, Tr.Tree.none{}, Tr.Tree.none{}}, act),
    rs, List.drop(&2, T.Bytes(), rs, 0n), Equal.sym(List<&2, T.Bytes()>, List.drop(&2, T.Bytes(), rs, 0n), rs, K.drop.zero(T.Bytes(), rs)))

def twice(n: Nat) -> {Nat.add(n, n) == Nat.double(n) : Nat}:
  match n:
    case 0n: {==}
    case 1n+(+p):
      %Equal.sym(Nat, Nat.add(p, 1n+p), 1n+Nat.add(p, p), K.add.succ(p, p)) : {1n+_ == 2n+Nat.double(p) : Nat}
      Equal.cong(Nat, Nat, z => 2n+z, Nat.add(p, p), Nat.double(p), twice(p))

# the first request needs no round of its own
def begins(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, ~free: Rl.Drive.is_free(X, drive), F: Nat, act: H.Action<C>, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +row: List<&2, Raw.Raw.Seen>, +copies: Rl.Links.are_copies(ls), +G: Nat, b: {Nat.is_le(Nat.double(F), G) == True{} : Bool},
  e: {Rl.is_done(En.loopy(~X, ~read, ~drive, ~restore, ~C, ~next, F, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, first.core(X, i, row)), act)) == True{} : Bool}) ->
  {Tu.rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, first.core(X, i, row)), Lo.Low.go(~C, ~next, Lo.Low.most(), Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, first.core(X, i, row), Nil{}), act)) == En.loopy(~X, ~read, ~drive, ~restore, ~C, ~next, F, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, first.core(X, i, row)), act) : Oc.Outcome}:
  match F act:
    case 0n H.Action.done{+a}: En.done.now(~X, ~read, ~drive, ~restore, ~C, ~next, G, Co.Fix{roles, x, i, rs, ls}, first.core(X, i, row), a, first.ok(~X, roles, x, i, rs, ls, row))
    case 1n+_ H.Action.done{+a}: En.done.now(~X, ~read, ~drive, ~restore, ~C, ~next, G, Co.Fix{roles, x, i, rs, ls}, first.core(X, i, row), a, first.ok(~X, roles, x, i, rs, ls, row))
    case 0n H.Action.send{+c, +q}: Lp.never.done(~X, ~read, ~drive, ~restore, ~C, ~next, Co.Fix{roles, x, i, rs, ls}, first.core(X, i, row), c, q, Tu.rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, first.core(X, i, row)), Lo.Low.go(~C, ~next, Lo.Low.most(), Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, first.core(X, i, row), Nil{}), H.Action.send{c, q})), e)
    case 1n+(+F) H.Action.send{+c, +q}:
      Lp.first.send(~X, ~read, ~drive, ~restore, ~C, ~next, free, Co.Fix{roles, x, i, rs, ls}, copies, F, G, 999n, c, q, first.core(X, i, row), Co.raw.of(X, first.core(X, i, row)), Nil{}, b, first.ok(~X, roles, x, i, rs, ls, row), Wa.waits.none(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, first.core(X, i, row))), e,
        +G => +left => +act => +k => +g => +ops => b => ok => w => e => Lp.first(~X, ~read, ~drive, ~restore, ~C, ~next, ~free, F, Co.Fix{roles, x, i, rs, ls}, copies, G, left, act, k, g, ops, b, ok, w, e))

def half.one(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, ~free: Rl.Drive.is_free(X, drive), +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +row: List<&2, Raw.Raw.Seen>, +act: H.Action<C>, +copies: Rl.Links.are_copies(ls), +F: Nat, +G: Nat, b: {Nat.is_le(Nat.add(F, F), G) == True{} : Bool}, e: {Rl.is_done(Rl.by_loop(~X, ~read, ~drive, ~restore, ~C, ~next, F, roles, x, i, rs, ls, act, row)) == True{} : Bool}) -> {Rl.by_raw(~X, ~read, ~drive, ~restore, ~C, ~Lo.Low<C>, ~Lo.Low.start(~C), ~Lo.Low.step(~C, ~next), G, roles, x, i, rs, ls, act, row) == Rl.by_loop(~X, ~read, ~drive, ~restore, ~C, ~next, F, roles, x, i, rs, ls, act, row) : Oc.Outcome}:
  +el = loop.is(~X, ~read, ~drive, ~restore, ~C, ~next, F, roles, x, i, rs, ls, row, act)
  Equal.trans(Oc.Outcome, Rl.by_raw(~X, ~read, ~drive, ~restore, ~C, ~Lo.Low<C>, ~Lo.Low.start(~C), ~Lo.Low.step(~C, ~next), G, roles, x, i, rs, ls, act, row), En.loopy(~X, ~read, ~drive, ~restore, ~C, ~next, F, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, first.core(X, i, row)), act), Rl.by_loop(~X, ~read, ~drive, ~restore, ~C, ~next, F, roles, x, i, rs, ls, act, row),
    Equal.trans(Oc.Outcome, Rl.by_raw(~X, ~read, ~drive, ~restore, ~C, ~Lo.Low<C>, ~Lo.Low.start(~C), ~Lo.Low.step(~C, ~next), G, roles, x, i, rs, ls, act, row), Tu.rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, first.core(X, i, row)), Lo.Low.go(~C, ~next, Lo.Low.most(), Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, first.core(X, i, row), Nil{}), act)), En.loopy(~X, ~read, ~drive, ~restore, ~C, ~next, F, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, first.core(X, i, row)), act), raw.is(~X, ~read, ~drive, ~restore, ~C, ~next, G, roles, x, i, rs, ls, row, act),
      begins(~X, ~read, ~drive, ~restore, ~C, ~next, ~free, F, act, roles, x, i, rs, ls, row, copies, G, (%twice(F) : {Nat.is_le(_, G) == True{} : Bool}; b), (%el : {Rl.is_done(_) == True{} : Bool}; e))),
    Equal.sym(Oc.Outcome, Rl.by_loop(~X, ~read, ~drive, ~restore, ~C, ~next, F, roles, x, i, rs, ls, act, row), En.loopy(~X, ~read, ~drive, ~restore, ~C, ~next, F, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, first.core(X, i, row)), act), el))

def Ends(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +row: List<&2, Raw.Raw.Seen>, +act: H.Action<C>, +G: Nat) -> Type:
  Sigma<Nat, F => {Rl.by_raw(~X, ~read, ~drive, ~restore, ~C, ~Lo.Low<C>, ~Lo.Low.start(~C), ~Lo.Low.step(~C, ~next), G, roles, x, i, rs, ls, act, row) == Rl.by_loop(~X, ~read, ~drive, ~restore, ~C, ~next, F, roles, x, i, rs, ls, act, row) : Oc.Outcome}>

def half.some(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +row: List<&2, Raw.Raw.Seen>, +act: H.Action<C>, +G: Nat, +F: Nat, e: {Tu.rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, first.core(X, i, row)), Lo.Low.go(~C, ~next, Lo.Low.most(), Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, first.core(X, i, row), Nil{}), act)) == En.loopy(~X, ~read, ~drive, ~restore, ~C, ~next, F, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, first.core(X, i, row)), act) : Oc.Outcome}) -> Ends(~X, ~read, ~drive, ~restore, ~C, ~next, roles, x, i, rs, ls, row, act, G):
  (F, Equal.trans(Oc.Outcome, Rl.by_raw(~X, ~read, ~drive, ~restore, ~C, ~Lo.Low<C>, ~Lo.Low.start(~C), ~Lo.Low.step(~C, ~next), G, roles, x, i, rs, ls, act, row), En.loopy(~X, ~read, ~drive, ~restore, ~C, ~next, F, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, first.core(X, i, row)), act), Rl.by_loop(~X, ~read, ~drive, ~restore, ~C, ~next, F, roles, x, i, rs, ls, act, row),
    Equal.trans(Oc.Outcome, Rl.by_raw(~X, ~read, ~drive, ~restore, ~C, ~Lo.Low<C>, ~Lo.Low.start(~C), ~Lo.Low.step(~C, ~next), G, roles, x, i, rs, ls, act, row), Tu.rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, first.core(X, i, row)), Lo.Low.go(~C, ~next, Lo.Low.most(), Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, first.core(X, i, row), Nil{}), act)), En.loopy(~X, ~read, ~drive, ~restore, ~C, ~next, F, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, first.core(X, i, row)), act), raw.is(~X, ~read, ~drive, ~restore, ~C, ~next, G, roles, x, i, rs, ls, row, act), e),
    Equal.sym(Oc.Outcome, Rl.by_loop(~X, ~read, ~drive, ~restore, ~C, ~next, F, roles, x, i, rs, ls, act, row), En.loopy(~X, ~read, ~drive, ~restore, ~C, ~next, F, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, first.core(X, i, row)), act), loop.is(~X, ~read, ~drive, ~restore, ~C, ~next, F, roles, x, i, rs, ls, row, act))))

# a run that is not done is a run of the loop without a request
def half.sent(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +row: List<&2, Raw.Raw.Seen>, +c: C, +q: H.Request, +G: Nat, h: Lp.Somes(~X, ~read, ~drive, ~restore, ~C, ~next, Co.Fix{roles, x, i, rs, ls}, first.core(X, i, row), H.Action.send{c, q}, Tu.rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, first.core(X, i, row)), Lo.Low.go(~C, ~next, Lo.Low.most(), Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, first.core(X, i, row), Nil{}), H.Action.send{c, q})))) ->
  Ends(~X, ~read, ~drive, ~restore, ~C, ~next, roles, x, i, rs, ls, row, H.Action.send{c, q}, G):
  match h:
    case Lp.Some2.at{+F, e}: half.some(~X, ~read, ~drive, ~restore, ~C, ~next, roles, x, i, rs, ls, row, H.Action.send{c, q}, G, F, e)
    case Lp.Some2.late{e}:
      half.some(~X, ~read, ~drive, ~restore, ~C, ~next, roles, x, i, rs, ls, row, H.Action.send{c, q}, G, 0n, Equal.trans(Oc.Outcome, Tu.rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, first.core(X, i, row)), Lo.Low.go(~C, ~next, Lo.Low.most(), Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, first.core(X, i, row), Nil{}), H.Action.send{c, q})), Oc.Outcome.not_done{}, En.loopy(~X, ~read, ~drive, ~restore, ~C, ~next, 0n, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, first.core(X, i, row)), H.Action.send{c, q}), e,
        Equal.sym(Oc.Outcome, En.loopy(~X, ~read, ~drive, ~restore, ~C, ~next, 0n, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, first.core(X, i, row)), H.Action.send{c, q}), Oc.Outcome.not_done{}, Lp.nothing.done(~X, ~read, ~drive, ~restore, ~C, ~next, Co.Fix{roles, x, i, rs, ls}, first.core(X, i, row), c, q))))

def half.two(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, ~free: Rl.Drive.is_free(X, drive), act: H.Action<C>, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +row: List<&2, Raw.Raw.Seen>, +copies: Rl.Links.are_copies(ls), +G: Nat) -> Ends(~X, ~read, ~drive, ~restore, ~C, ~next, roles, x, i, rs, ls, row, act, G):
  match act:
    case H.Action.done{+a}: half.some(~X, ~read, ~drive, ~restore, ~C, ~next, roles, x, i, rs, ls, row, H.Action.done{a}, G, 0n, En.done.now(~X, ~read, ~drive, ~restore, ~C, ~next, G, Co.Fix{roles, x, i, rs, ls}, first.core(X, i, row), a, first.ok(~X, roles, x, i, rs, ls, row)))
    case H.Action.send{+c, +q}: half.sent(~X, ~read, ~drive, ~restore, ~C, ~next, roles, x, i, rs, ls, row, c, q, G, Lp.second(~X, ~read, ~drive, ~restore, ~C, ~next, ~free, G, Lo.Low.most(), H.Action.send{c, q}, Co.Fix{roles, x, i, rs, ls}, copies, first.core(X, i, row), Co.raw.of(X, first.core(X, i, row)), Nil{}, first.ok(~X, roles, x, i, rs, ls, row), Wa.waits.none(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, first.core(X, i, row)))))

# LAW: low is a program for each machine and each coordinator
def low.is_loop(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~free: Rl.Drive.is_free(X, drive),
  ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>) ->
  Rl.Session.is_loop(~X, ~read, ~drive, ~free, ~restore, ~C, ~next, ~Lo.Low<C>, ~Lo.Low.start(~C), ~Lo.Low.step(~C, ~next)):
  +roles => +x => +i => +rs => +ls => +act => +row => +copies =>
    (+F => +G => b => e => half.one(~X, ~read, ~drive, ~restore, ~C, ~next, ~free, roles, x, i, rs, ls, row, act, copies, F, G, b, e), +G => half.two(~X, ~read, ~drive, ~restore, ~C, ~next, ~free, act, roles, x, i, rs, ls, row, copies, G))
