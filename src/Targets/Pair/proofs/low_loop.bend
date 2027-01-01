# A run with low is a run of the loop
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
import ./low_waits.bend as Wa
import ./low_dead.bend as De
import ./low_turn.bend as Tu
import ./low_does.bend as Do
import ./low_ends.bend as En


def after.stay(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +f: Co.Fix<X>, +F: Nat, +c: C, +r: H.Response<H.Host<Bi.E(~X), X>>, +k2: Co.Core<X>, +a: H.Answer, er: {r == H.Response{Co.loop.of(~X, f, k2), a} : H.Response<H.Host<Bi.E(~X), X>>}, pl: {De.plain(a) == True{} : Bool}) -> {En.after(~X, ~read, ~drive, ~restore, ~C, ~next, F, c, r) == En.loopy(~X, ~read, ~drive, ~restore, ~C, ~next, F, Co.loop.of(~X, f, k2), next(c)(a)) : Oc.Outcome}:
  Equal.trans(Oc.Outcome, En.after(~X, ~read, ~drive, ~restore, ~C, ~next, F, c, r), En.after(~X, ~read, ~drive, ~restore, ~C, ~next, F, c, H.Response{Co.loop.of(~X, f, k2), a}), En.loopy(~X, ~read, ~drive, ~restore, ~C, ~next, F, Co.loop.of(~X, f, k2), next(c)(a)),
    Equal.cong(H.Response<H.Host<Bi.E(~X), X>>, Oc.Outcome, z => En.after(~X, ~read, ~drive, ~restore, ~C, ~next, F, c, z), r, H.Response{Co.loop.of(~X, f, k2), a}, er), En.after.plain(~X, ~read, ~drive, ~restore, ~C, ~next, F, c, Co.loop.of(~X, f, k2), a, pl))

# When the loop ends
# ------------------

def First(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, -f: Co.Fix<X>, -F: Nat) -> Type:
  @+G: Nat -> @+left: Nat -> @+act: H.Action<C> -> @+k: Co.Core<X> -> @+g: Raw.Raw.Host<X> -> @+ops: List<&2, Nat> -> {Nat.is_le(1n+Nat.double(F), G) == True{} : Bool} ->
    Co.Ok(~X, f, k) -> Co.Waits(~X, ~read, ~drive, ~restore, f, g, ops, Some{Co.raw.of(X, k)}) -> {Rl.is_done(En.loopy(~X, ~read, ~drive, ~restore, ~C, ~next, F, Co.loop.of(~X, f, k), act)) == True{} : Bool} ->
    {Tu.rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, Lo.Low.go(~C, ~next, left, Co.tabs.of(~X, f, k, ops), act)) == En.loopy(~X, ~read, ~drive, ~restore, ~C, ~next, F, Co.loop.of(~X, f, k), act) : Oc.Outcome}

def first.stay(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +f: Co.Fix<X>, +F: Nat, +g2: Raw.Raw.Host<X>, +c: C, +o: Oc.Outcome, +r: H.Response<H.Host<Bi.E(~X), X>>, +G: Nat, +n: Nat, +k2: Co.Core<X>, +ops2: List<&2, Nat>, +a: H.Answer, b: {Nat.is_le(1n+Nat.double(F), G) == True{} : Bool},
  e: {Rl.is_done(En.after(~X, ~read, ~drive, ~restore, ~C, ~next, F, c, r)) == True{} : Bool}, h: Tu.Stay(~X, ~read, ~drive, ~restore, ~C, ~next, f, g2, c, o, r, G, n, k2, ops2, a), ih: First(~X, ~read, ~drive, ~restore, ~C, ~next, f, F)) -> {o == En.after(~X, ~read, ~drive, ~restore, ~C, ~next, F, c, r) : Oc.Outcome}:
  match h:
    case Co.Three{eo, Co.Three{+er, +pl, ok}, w}:
      +eq = after.stay(~X, ~read, ~drive, ~restore, ~C, ~next, f, F, c, r, k2, a, er, pl)
      Equal.trans(Oc.Outcome, o, En.loopy(~X, ~read, ~drive, ~restore, ~C, ~next, F, Co.loop.of(~X, f, k2), next(c)(a)), En.after(~X, ~read, ~drive, ~restore, ~C, ~next, F, c, r),
        Equal.trans(Oc.Outcome, o, Tu.rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g2, Lo.Low.go(~C, ~next, n, Co.tabs.of(~X, f, k2, ops2), next(c)(a))), En.loopy(~X, ~read, ~drive, ~restore, ~C, ~next, F, Co.loop.of(~X, f, k2), next(c)(a)), eo,
          ih(G)(n)(next(c)(a))(k2)(g2)(ops2)(b)(ok)(w)((%eq : {Rl.is_done(_) == True{} : Bool}; e))),
        Equal.sym(Oc.Outcome, En.after(~X, ~read, ~drive, ~restore, ~C, ~next, F, c, r), En.loopy(~X, ~read, ~drive, ~restore, ~C, ~next, F, Co.loop.of(~X, f, k2), next(c)(a)), eq))

def less.pred(G: Nat, +a: Nat, h: {Nat.is_le(1n+a, G) == True{} : Bool}) -> {Nat.is_le(a, K.pred(G)) == True{} : Bool}:
  match G:
    case 0n: K.ff({Nat.is_le(a, K.pred(0n)) == True{} : Bool}, h)
    case 1n+_: h

def less.one(+G: Nat, +a: Nat, h: {Nat.is_le(1n+a, G) == True{} : Bool}) -> {Nat.is_le(a, G) == True{} : Bool}:
  K.le.trans(a, 1n+a, G, K.lt.weak(a, 1n+a, K.lt.next(a)), h)

def first.turn(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +f: Co.Fix<X>, +F: Nat, +g: Raw.Raw.Host<X>, +c: C, +G: Nat, +n: Nat, +d: Lo.Did, +r: H.Response<H.Host<Bi.E(~X), X>>, +o: Oc.Outcome, +b: {Nat.is_le(2n+Nat.double(F), G) == True{} : Bool},
  e: {Rl.is_done(En.after(~X, ~read, ~drive, ~restore, ~C, ~next, F, c, r)) == True{} : Bool}, h: Tu.Alls(~X, ~read, ~drive, ~restore, ~C, ~next, f, g, c, G, n, d, r, o), ih: First(~X, ~read, ~drive, ~restore, ~C, ~next, f, F)) -> {o == En.after(~X, ~read, ~drive, ~restore, ~C, ~next, F, c, r) : Oc.Outcome}:
  match h:
    case Tu.Turn.wrong{Tuple{eo, wrong}}: Equal.trans(Oc.Outcome, o, Oc.Outcome.unsupported{}, En.after(~X, ~read, ~drive, ~restore, ~C, ~next, F, c, r), eo, Equal.sym(Oc.Outcome, En.after(~X, ~read, ~drive, ~restore, ~C, ~next, F, c, r), Oc.Outcome.unsupported{}, En.after.wrong(~X, ~read, ~drive, ~restore, ~C, ~next, F, c, r, wrong)))
    case Tu.Turn.stop{+k2, Tuple{_, er}}:
      K.ff({o == En.after(~X, ~read, ~drive, ~restore, ~C, ~next, F, c, r) : Oc.Outcome}, (
        %Equal.trans(Oc.Outcome, En.after(~X, ~read, ~drive, ~restore, ~C, ~next, F, c, r), En.after(~X, ~read, ~drive, ~restore, ~C, ~next, F, c, H.Response{Co.loop.of(~X, f, k2), H.Answer.not_done{}}), Oc.Outcome.not_done{}, Equal.cong(H.Response<H.Host<Bi.E(~X), X>>, Oc.Outcome, z => En.after(~X, ~read, ~drive, ~restore, ~C, ~next, F, c, z), r, H.Response{Co.loop.of(~X, f, k2), H.Answer.not_done{}}, er), En.after.stop(~X, ~read, ~drive, ~restore, ~C, ~next, F, c, f, k2)) :
          {Rl.is_done(_) == True{} : Bool};
        e))
    case Tu.Turn.late{Tuple{le, _}}: K.ff({o == En.after(~X, ~read, ~drive, ~restore, ~C, ~next, F, c, r) : Oc.Outcome}, K.le.trans(2n+Nat.double(F), G, 1n, b, le))
    case Tu.Turn.now{+g2, +k2, +ops2, +a, s}: first.stay(~X, ~read, ~drive, ~restore, ~C, ~next, f, F, g2, c, o, r, G, n, k2, ops2, a, less.one(G, 1n+Nat.double(F), b), e, s, ih)
    case Tu.Turn.next{+g2, +k2, +ops2, +a, Tuple{_, s}}: first.stay(~X, ~read, ~drive, ~restore, ~C, ~next, f, F, g2, c, o, r, K.pred(G), Lo.Low.most(), k2, ops2, a, less.pred(G, 1n+Nat.double(F), b), e, s, ih)

# one request
def first.send(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, free: Rl.Drive.is_free(X, drive), +f: Co.Fix<X>, copies: Rl.Links.are_copies(Do.links.of(X, f)), +F: Nat, +G: Nat, +n: Nat, +c: C, +q: H.Request, +k: Co.Core<X>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, b: {Nat.is_le(2n+Nat.double(F), G) == True{} : Bool},
  ok: Co.Ok(~X, f, k), w: Co.Waits(~X, ~read, ~drive, ~restore, f, g, ops, Some{Co.raw.of(X, k)}), e: {Rl.is_done(En.loopy(~X, ~read, ~drive, ~restore, ~C, ~next, 1n+F, Co.loop.of(~X, f, k), H.Action.send{c, q})) == True{} : Bool}, ih: First(~X, ~read, ~drive, ~restore, ~C, ~next, f, F)) ->
  {Tu.rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, Lo.Low.go(~C, ~next, 1n+n, Co.tabs.of(~X, f, k, ops), H.Action.send{c, q})) == En.loopy(~X, ~read, ~drive, ~restore, ~C, ~next, 1n+F, Co.loop.of(~X, f, k), H.Action.send{c, q}) : Oc.Outcome}:
  +d = Lo.Low.does(Co.tabs.of(~X, f, k, ops), q)
  +r = Co.Perform(~X, ~read, ~drive, ~restore, Co.loop.of(~X, f, k), q)
  first.turn(~X, ~read, ~drive, ~restore, ~C, ~next, f, F, g, c, G, n, d, r, Tu.rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, Tu.ran(~C, ~next, n, d, c)), b, e, Tu.does.turn(~X, ~read, ~drive, ~restore, ~C, ~next, f, g, c, G, n, d, r, Do.does.is(~X, ~read, ~drive, ~restore, free, f, k, g, ops, copies, q, ok, w)), ih)

def first.done(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +f: Co.Fix<X>, +F: Nat, +G: Nat, +a: H.Answer, +k: Co.Core<X>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, b: {Nat.is_le(1n+Nat.double(F), G) == True{} : Bool}, h: En.Dones(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, k, g, a, ops)) ->
  {Tu.rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, Lo.Low.done(~C, Co.tabs.of(~X, f, k, ops), a)) == En.loopy(~X, ~read, ~drive, ~restore, ~C, ~next, F, Co.loop.of(~X, f, k), H.Action.done{a}) : Oc.Outcome}:
  match h:
    case En.Done.at{e}:
      Equal.trans(Oc.Outcome, Tu.rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, Lo.Low.done(~C, Co.tabs.of(~X, f, k, ops), a)), En.seen(~X, ~read, H.Response{Co.loop.of(~X, f, k), a}), En.loopy(~X, ~read, ~drive, ~restore, ~C, ~next, F, Co.loop.of(~X, f, k), H.Action.done{a}), e,
        Equal.sym(Oc.Outcome, En.loopy(~X, ~read, ~drive, ~restore, ~C, ~next, F, Co.loop.of(~X, f, k), H.Action.done{a}), En.seen(~X, ~read, H.Response{Co.loop.of(~X, f, k), a}), En.done.loop(~X, ~read, ~drive, ~restore, ~C, ~next, F, Co.loop.of(~X, f, k), a)))
    case En.Done.late{Tuple{eg, _}}:
      K.ff({Tu.rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, Lo.Low.done(~C, Co.tabs.of(~X, f, k, ops), a)) == En.loopy(~X, ~read, ~drive, ~restore, ~C, ~next, F, Co.loop.of(~X, f, k), H.Action.done{a}) : Oc.Outcome}, (%eg : {Nat.is_le(1n+Nat.double(F), _) == True{} : Bool}; b))

# no request without a message is left
def first.flush(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, free: Rl.Drive.is_free(X, drive), +f: Co.Fix<X>, copies: Rl.Links.are_copies(Do.links.of(X, f)), +F: Nat, G: Nat, +c: C, +q: H.Request, +k: Co.Core<X>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, b: {Nat.is_le(3n+Nat.double(F), G) == True{} : Bool},
  ok: Co.Ok(~X, f, k), w: Co.Waits(~X, ~read, ~drive, ~restore, f, g, ops, Some{Co.raw.of(X, k)}), e: {Rl.is_done(En.loopy(~X, ~read, ~drive, ~restore, ~C, ~next, 1n+F, Co.loop.of(~X, f, k), H.Action.send{c, q})) == True{} : Bool}, ih: First(~X, ~read, ~drive, ~restore, ~C, ~next, f, F)) ->
  {Tu.rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, Lo.Low.go(~C, ~next, 0n, Co.tabs.of(~X, f, k, ops), H.Action.send{c, q})) == En.loopy(~X, ~read, ~drive, ~restore, ~C, ~next, 1n+F, Co.loop.of(~X, f, k), H.Action.send{c, q}) : Oc.Outcome}:
  match G:
    case 0n: K.ff({Tu.rawly(~X, ~read, ~drive, ~restore, ~C, ~next, 0n, f, g, Lo.Low.go(~C, ~next, 0n, Co.tabs.of(~X, f, k, ops), H.Action.send{c, q})) == En.loopy(~X, ~read, ~drive, ~restore, ~C, ~next, 1n+F, Co.loop.of(~X, f, k), H.Action.send{c, q}) : Oc.Outcome}, b)
    case 1n+(+G):
      Equal.trans(Oc.Outcome, Tu.rawly(~X, ~read, ~drive, ~restore, ~C, ~next, 1n+G, f, g, Lo.Low.sends(~C, Co.tabs.of(~X, f, k, ops), u => Lo.Low.acts{u, H.Action.send{c, q}})), Tu.rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, Co.raw.of(X, k), Lo.Low.go(~C, ~next, Lo.Low.most(), Co.tabs.of(~X, f, k, Nil{}), H.Action.send{c, q})),
        En.loopy(~X, ~read, ~drive, ~restore, ~C, ~next, 1n+F, Co.loop.of(~X, f, k), H.Action.send{c, q}), En.acts.is(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, k, g, H.Action.send{c, q}, ops, w),
        first.send(~X, ~read, ~drive, ~restore, ~C, ~next, free, f, copies, F, G, 999n, c, q, k, Co.raw.of(X, k), Nil{}, b, ok, Wa.waits.none(~X, ~read, ~drive, ~restore, f, Co.raw.of(X, k)), e, ih))

def nothing.done(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, f: Co.Fix<X>, k: Co.Core<X>, +c: C, +q: H.Request) -> {En.loopy(~X, ~read, ~drive, ~restore, ~C, ~next, 0n, Co.loop.of(~X, f, k), H.Action.send{c, q}) == Oc.Outcome.not_done{} : Oc.Outcome}:
  match f k:
    case Co.Fix{+roles, +x, +i, +rs, +ls} Co.Core{+table, +ps, +hs, +cs, +as, +ss, +marks, +top, +asked, +row}: {==}

def never.done(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +f: Co.Fix<X>, +k: Co.Core<X>, +c: C, +q: H.Request, +o: Oc.Outcome, e: {Rl.is_done(En.loopy(~X, ~read, ~drive, ~restore, ~C, ~next, 0n, Co.loop.of(~X, f, k), H.Action.send{c, q})) == True{} : Bool}) -> {o == En.loopy(~X, ~read, ~drive, ~restore, ~C, ~next, 0n, Co.loop.of(~X, f, k), H.Action.send{c, q}) : Oc.Outcome}:
  K.ff({o == En.loopy(~X, ~read, ~drive, ~restore, ~C, ~next, 0n, Co.loop.of(~X, f, k), H.Action.send{c, q}) : Oc.Outcome}, (%nothing.done(~X, ~read, ~drive, ~restore, ~C, ~next, f, k, c, q) : {Rl.is_done(_) == True{} : Bool}; e))

# LAW: when the loop ends within F requests, the raw host ends in the same way
def first(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, ~free: Rl.Drive.is_free(X, drive), F: Nat, +f: Co.Fix<X>, +copies: Rl.Links.are_copies(Do.links.of(X, f)), +G: Nat, left: Nat, act: H.Action<C>, +k: Co.Core<X>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, b: {Nat.is_le(1n+Nat.double(F), G) == True{} : Bool},
  ok: Co.Ok(~X, f, k), w: Co.Waits(~X, ~read, ~drive, ~restore, f, g, ops, Some{Co.raw.of(X, k)}), e: {Rl.is_done(En.loopy(~X, ~read, ~drive, ~restore, ~C, ~next, F, Co.loop.of(~X, f, k), act)) == True{} : Bool}) -> {Tu.rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, Lo.Low.go(~C, ~next, left, Co.tabs.of(~X, f, k, ops), act)) == En.loopy(~X, ~read, ~drive, ~restore, ~C, ~next, F, Co.loop.of(~X, f, k), act) : Oc.Outcome}:
  match F left act:
    case 0n 0n H.Action.done{+a}: first.done(~X, ~read, ~drive, ~restore, ~C, ~next, f, 0n, G, a, k, g, ops, b, En.done.is(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, k, g, a, ops, ok, w))
    case 0n 1n+_ H.Action.done{+a}: first.done(~X, ~read, ~drive, ~restore, ~C, ~next, f, 0n, G, a, k, g, ops, b, En.done.is(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, k, g, a, ops, ok, w))
    case 1n+(+F) 0n H.Action.done{+a}: first.done(~X, ~read, ~drive, ~restore, ~C, ~next, f, 1n+F, G, a, k, g, ops, b, En.done.is(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, k, g, a, ops, ok, w))
    case 1n+(+F) 1n+_ H.Action.done{+a}: first.done(~X, ~read, ~drive, ~restore, ~C, ~next, f, 1n+F, G, a, k, g, ops, b, En.done.is(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, k, g, a, ops, ok, w))
    case 0n 0n H.Action.send{+c, +q}: never.done(~X, ~read, ~drive, ~restore, ~C, ~next, f, k, c, q, Tu.rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, Lo.Low.go(~C, ~next, 0n, Co.tabs.of(~X, f, k, ops), H.Action.send{c, q})), e)
    case 0n 1n+(+n) H.Action.send{+c, +q}: never.done(~X, ~read, ~drive, ~restore, ~C, ~next, f, k, c, q, Tu.rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, Lo.Low.go(~C, ~next, 1n+n, Co.tabs.of(~X, f, k, ops), H.Action.send{c, q})), e)
    case 1n+(+F) 0n H.Action.send{+c, +q}:
      first.flush(~X, ~read, ~drive, ~restore, ~C, ~next, free, f, copies, F, G, c, q, k, g, ops, b, ok, w, e, +G => +left => +act => +k => +g => +ops => b => ok => w => e => first(~X, ~read, ~drive, ~restore, ~C, ~next, ~free, F, f, copies, G, left, act, k, g, ops, b, ok, w, e))
    case 1n+(+F) 1n+(+n) H.Action.send{+c, +q}:
      first.send(~X, ~read, ~drive, ~restore, ~C, ~next, free, f, copies, F, G, n, c, q, k, g, ops, less.one(G, 2n+Nat.double(F), b), ok, w, e, +G => +left => +act => +k => +g => +ops => b => ok => w => e => first(~X, ~read, ~drive, ~restore, ~C, ~next, ~free, F, f, copies, G, left, act, k, g, ops, b, ok, w, e))

# Whatever the host does
# ----------------------

type Some2<-K: Data, -A: Data, -P: @-F: K -> Data> is Data:
  Some2.late{e: A}
  Some2.at{F: K, e: P(F)}

def Somes(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +f: Co.Fix<X>, +k: Co.Core<X>, +act: H.Action<C>, +o: Oc.Outcome) -> Data:
  Some2<Nat, {o == Oc.Outcome.not_done{} : Oc.Outcome}, F => {o == En.loopy(~X, ~read, ~drive, ~restore, ~C, ~next, F, Co.loop.of(~X, f, k), act) : Oc.Outcome}>

def Afters(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +c: C, +r: H.Response<H.Host<Bi.E(~X), X>>, +o: Oc.Outcome) -> Data:
  Some2<Nat, {o == Oc.Outcome.not_done{} : Oc.Outcome}, F => {o == En.after(~X, ~read, ~drive, ~restore, ~C, ~next, F, c, r) : Oc.Outcome}>

def Second(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, -f: Co.Fix<X>, -G: Nat, -left: Nat) -> Type:
  @+act: H.Action<C> -> @+k: Co.Core<X> -> @+g: Raw.Raw.Host<X> -> @+ops: List<&2, Nat> -> Co.Ok(~X, f, k) -> Co.Waits(~X, ~read, ~drive, ~restore, f, g, ops, Some{Co.raw.of(X, k)}) -> Somes(~X, ~read, ~drive, ~restore, ~C, ~next, f, k, act, Tu.rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, Lo.Low.go(~C, ~next, left, Co.tabs.of(~X, f, k, ops), act)))

def second.from(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +f: Co.Fix<X>, +c: C, +o: Oc.Outcome, +p: Oc.Outcome, +r: H.Response<H.Host<Bi.E(~X), X>>, +k2: Co.Core<X>, +a: H.Answer, eo: {o == p : Oc.Outcome}, er: {r == H.Response{Co.loop.of(~X, f, k2), a} : H.Response<H.Host<Bi.E(~X), X>>}, pl: {De.plain(a) == True{} : Bool}, h: Somes(~X, ~read, ~drive, ~restore, ~C, ~next, f, k2, next(c)(a), p)) -> Afters(~X, ~read, ~drive, ~restore, ~C, ~next, c, r, o):
  match h:
    case Some2.late{e}: Some2.late{Equal.trans(Oc.Outcome, o, p, Oc.Outcome.not_done{}, eo, e)}
    case Some2.at{+F, e}:
      Some2.at{F, Equal.trans(Oc.Outcome, o, En.loopy(~X, ~read, ~drive, ~restore, ~C, ~next, F, Co.loop.of(~X, f, k2), next(c)(a)), En.after(~X, ~read, ~drive, ~restore, ~C, ~next, F, c, r), Equal.trans(Oc.Outcome, o, p, En.loopy(~X, ~read, ~drive, ~restore, ~C, ~next, F, Co.loop.of(~X, f, k2), next(c)(a)), eo, e),
        Equal.sym(Oc.Outcome, En.after(~X, ~read, ~drive, ~restore, ~C, ~next, F, c, r), En.loopy(~X, ~read, ~drive, ~restore, ~C, ~next, F, Co.loop.of(~X, f, k2), next(c)(a)), after.stay(~X, ~read, ~drive, ~restore, ~C, ~next, f, F, c, r, k2, a, er, pl)))}

def second.stay(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +f: Co.Fix<X>, +g2: Raw.Raw.Host<X>, +c: C, +o: Oc.Outcome, +r: H.Response<H.Host<Bi.E(~X), X>>, +G: Nat, +n: Nat, +k2: Co.Core<X>, +ops2: List<&2, Nat>, +a: H.Answer, h: Tu.Stay(~X, ~read, ~drive, ~restore, ~C, ~next, f, g2, c, o, r, G, n, k2, ops2, a), ih: Second(~X, ~read, ~drive, ~restore, ~C, ~next, f, G, n)) -> Afters(~X, ~read, ~drive, ~restore, ~C, ~next, c, r, o):
  match h:
    case Co.Three{eo, Co.Three{er, pl, ok}, w}:
      second.from(~X, ~read, ~drive, ~restore, ~C, ~next, f, c, o, Tu.rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g2, Lo.Low.go(~C, ~next, n, Co.tabs.of(~X, f, k2, ops2), next(c)(a))), r, k2, a, eo, er, pl, ih(next(c)(a))(k2)(g2)(ops2)(ok)(w))

def second.turn(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +c: C, +G: Nat, +n: Nat, +d: Lo.Did, +r: H.Response<H.Host<Bi.E(~X), X>>, +o: Oc.Outcome, h: Tu.Alls(~X, ~read, ~drive, ~restore, ~C, ~next, f, g, c, G, n, d, r, o), ih: Second(~X, ~read, ~drive, ~restore, ~C, ~next, f, G, n), next2: {Nat.is_lt(0n, G) == True{} : Bool} -> Second(~X, ~read, ~drive, ~restore, ~C, ~next, f, K.pred(G), Lo.Low.most())) ->
  Afters(~X, ~read, ~drive, ~restore, ~C, ~next, c, r, o):
  match h:
    case Tu.Turn.wrong{Tuple{eo, wrong}}: Some2.at{0n, Equal.trans(Oc.Outcome, o, Oc.Outcome.unsupported{}, En.after(~X, ~read, ~drive, ~restore, ~C, ~next, 0n, c, r), eo, Equal.sym(Oc.Outcome, En.after(~X, ~read, ~drive, ~restore, ~C, ~next, 0n, c, r), Oc.Outcome.unsupported{}, En.after.wrong(~X, ~read, ~drive, ~restore, ~C, ~next, 0n, c, r, wrong)))}
    case Tu.Turn.stop{_, Tuple{eo, _}}: Some2.late{eo}
    case Tu.Turn.late{Tuple{_, eo}}: Some2.late{eo}
    case Tu.Turn.now{+g2, +k2, +ops2, +a, s}: second.stay(~X, ~read, ~drive, ~restore, ~C, ~next, f, g2, c, o, r, G, n, k2, ops2, a, s, ih)
    case Tu.Turn.next{+g2, +k2, +ops2, +a, Tuple{lt, s}}: second.stay(~X, ~read, ~drive, ~restore, ~C, ~next, f, g2, c, o, r, K.pred(G), Lo.Low.most(), k2, ops2, a, s, next2(lt))

def one.more(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +f: Co.Fix<X>, +k: Co.Core<X>, +c: C, +q: H.Request, +o: Oc.Outcome, h: Afters(~X, ~read, ~drive, ~restore, ~C, ~next, c, Co.Perform(~X, ~read, ~drive, ~restore, Co.loop.of(~X, f, k), q), o)) -> Somes(~X, ~read, ~drive, ~restore, ~C, ~next, f, k, H.Action.send{c, q}, o):
  match h:
    case Some2.late{e}: Some2.late{e}
    case Some2.at{+F, e}: Some2.at{1n+F, e}

def second.send(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, free: Rl.Drive.is_free(X, drive), +f: Co.Fix<X>, copies: Rl.Links.are_copies(Do.links.of(X, f)), +G: Nat, +n: Nat, +c: C, +q: H.Request, +k: Co.Core<X>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, ok: Co.Ok(~X, f, k), w: Co.Waits(~X, ~read, ~drive, ~restore, f, g, ops, Some{Co.raw.of(X, k)}),
  ih: Second(~X, ~read, ~drive, ~restore, ~C, ~next, f, G, n), next2: {Nat.is_lt(0n, G) == True{} : Bool} -> Second(~X, ~read, ~drive, ~restore, ~C, ~next, f, K.pred(G), Lo.Low.most())) ->
  Somes(~X, ~read, ~drive, ~restore, ~C, ~next, f, k, H.Action.send{c, q}, Tu.rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, Lo.Low.go(~C, ~next, 1n+n, Co.tabs.of(~X, f, k, ops), H.Action.send{c, q}))):
  +d = Lo.Low.does(Co.tabs.of(~X, f, k, ops), q)
  +r = Co.Perform(~X, ~read, ~drive, ~restore, Co.loop.of(~X, f, k), q)
  +o = Tu.rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, Tu.ran(~C, ~next, n, d, c))
  one.more(~X, ~read, ~drive, ~restore, ~C, ~next, f, k, c, q, o, second.turn(~X, ~read, ~drive, ~restore, ~C, ~next, f, g, c, G, n, d, r, o, Tu.does.turn(~X, ~read, ~drive, ~restore, ~C, ~next, f, g, c, G, n, d, r, Do.does.is(~X, ~read, ~drive, ~restore, free, f, k, g, ops, copies, q, ok, w)), ih, next2))

def second.done(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +f: Co.Fix<X>, +G: Nat, +a: H.Answer, +k: Co.Core<X>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, h: En.Dones(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, k, g, a, ops)) -> Somes(~X, ~read, ~drive, ~restore, ~C, ~next, f, k, H.Action.done{a}, Tu.rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, Lo.Low.done(~C, Co.tabs.of(~X, f, k, ops), a))):
  match h:
    case En.Done.at{e}: Some2.at{0n, e}
    case En.Done.late{Tuple{_, e}}: Some2.late{e}

# LAW: with any fuel, the raw host ends as the loop does with some fuel, or it is not done
def second(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, ~free: Rl.Drive.is_free(X, drive), G: Nat, left: Nat, act: H.Action<C>, +f: Co.Fix<X>, +copies: Rl.Links.are_copies(Do.links.of(X, f)), +k: Co.Core<X>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, ok: Co.Ok(~X, f, k), w: Co.Waits(~X, ~read, ~drive, ~restore, f, g, ops, Some{Co.raw.of(X, k)})) ->
  Somes(~X, ~read, ~drive, ~restore, ~C, ~next, f, k, act, Tu.rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, g, Lo.Low.go(~C, ~next, left, Co.tabs.of(~X, f, k, ops), act))):
  match G left act:
    case 0n 0n H.Action.done{+a}: second.done(~X, ~read, ~drive, ~restore, ~C, ~next, f, 0n, a, k, g, ops, En.done.is(~X, ~read, ~drive, ~restore, ~C, ~next, 0n, f, k, g, a, ops, ok, w))
    case 0n 1n+_ H.Action.done{+a}: second.done(~X, ~read, ~drive, ~restore, ~C, ~next, f, 0n, a, k, g, ops, En.done.is(~X, ~read, ~drive, ~restore, ~C, ~next, 0n, f, k, g, a, ops, ok, w))
    case 1n+(+G) 0n H.Action.done{+a}: second.done(~X, ~read, ~drive, ~restore, ~C, ~next, f, 1n+G, a, k, g, ops, En.done.is(~X, ~read, ~drive, ~restore, ~C, ~next, 1n+G, f, k, g, a, ops, ok, w))
    case 1n+(+G) 1n+_ H.Action.done{+a}: second.done(~X, ~read, ~drive, ~restore, ~C, ~next, f, 1n+G, a, k, g, ops, En.done.is(~X, ~read, ~drive, ~restore, ~C, ~next, 1n+G, f, k, g, a, ops, ok, w))
    case 0n 0n H.Action.send{+c, +q}: Some2.late{En.acts.late(~X, ~read, ~drive, ~restore, ~C, ~next, f, k, g, H.Action.send{c, q}, ops)}
    case 1n+(+G) 0n H.Action.send{+c, +q}:
      %Equal.sym(Oc.Outcome, Tu.rawly(~X, ~read, ~drive, ~restore, ~C, ~next, 1n+G, f, g, Lo.Low.sends(~C, Co.tabs.of(~X, f, k, ops), u => Lo.Low.acts{u, H.Action.send{c, q}})), Tu.rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, Co.raw.of(X, k), Lo.Low.go(~C, ~next, Lo.Low.most(), Co.tabs.of(~X, f, k, Nil{}), H.Action.send{c, q})),
        En.acts.is(~X, ~read, ~drive, ~restore, ~C, ~next, G, f, k, g, H.Action.send{c, q}, ops, w)) : Somes(~X, ~read, ~drive, ~restore, ~C, ~next, f, k, H.Action.send{c, q}, _)
      second(~X, ~read, ~drive, ~restore, ~C, ~next, ~free, G, Lo.Low.most(), H.Action.send{c, q}, f, copies, k, Co.raw.of(X, k), Nil{}, ok, Wa.waits.none(~X, ~read, ~drive, ~restore, f, Co.raw.of(X, k)))
    case 0n 1n+(+n) H.Action.send{+c, +q}:
      second.send(~X, ~read, ~drive, ~restore, ~C, ~next, free, f, copies, 0n, n, c, q, k, g, ops, ok, w, +act => +k => +g => +ops => ok => w => second(~X, ~read, ~drive, ~restore, ~C, ~next, ~free, 0n, n, act, f, copies, k, g, ops, ok, w),
        lt => K.ff(Second(~X, ~read, ~drive, ~restore, ~C, ~next, f, 0n, Lo.Low.most()), lt))
    case 1n+(+G) 1n+(+n) H.Action.send{+c, +q}:
      second.send(~X, ~read, ~drive, ~restore, ~C, ~next, free, f, copies, 1n+G, n, c, q, k, g, ops, ok, w, +act => +k => +g => +ops => ok => w => second(~X, ~read, ~drive, ~restore, ~C, ~next, ~free, 1n+G, n, act, f, copies, k, g, ops, ok, w),
        lt => +act => +k => +g => +ops => ok => w => second(~X, ~read, ~drive, ~restore, ~C, ~next, ~free, G, Lo.Low.most(), act, f, copies, k, g, ops, ok, w))
