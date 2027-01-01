# A run of low that stops is the run that goes on, or the fall of the loop
# =======================================================================
#
# LEMMA run.fell: as low_limit.bend, but in the first case the end is the one of the raw host within the same number of rounds.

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
import ../Model/follows.bend as F
import ../Model/proofs/small.bend as S
import ../Model/raw_fall.bend as Rf
import ./low_waits.bend as Wa
import ./low_quiet.bend as Qu
import ./low_turn.bend as Tu
import ./low_ends.bend as En
import ./low_host.bend as Ho
import ./low_stops.bend as Sp
import ./low_fall.bend as Fl
import ./low_limit.bend as Li

def Fallen(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +G: Nat, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +row: List<&2, Raw.Raw.Seen>, +act: H.Action<C>, +a: Oc.Outcome) -> Type:
  Either<{a == Rl.by_raw(~X, ~read, ~drive, ~restore, ~C, ~Lo.Low<C>, ~Lo.Low.start(~C), ~Lo.Low.step(~C, ~next), G, roles, x, i, rs, ls, act, row) : Oc.Outcome},
    Sigma<Nat, J => {a == Rf.fall(~X, ~restore, x, i, rs, Rf.sent(~X, Rf.reached(~X, ~read, ~drive, ~restore, ~C, ~next, J, roles, x, i, rs, ls, act, row))) : Oc.Outcome}>>

def fell.at(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +row: List<&2, Raw.Raw.Seen>, +act: H.Action<C>, +a: Oc.Outcome, +G: Nat, +v: Raw.Raw.Host<X>, +e: {a == Sp.falls(~X, ~restore, Co.Fix{roles, x, i, rs, ls}, Raw.Raw.sent(~X, v)) : Oc.Outcome}, h: Fl.Fell(~X, ~read, ~drive, ~restore, ~C, ~next, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Ho.first.core(X, i, row)), act, Some{v})) -> Fallen(~X, ~read, ~drive, ~restore, ~C, ~next, G, roles, x, i, rs, ls, row, act, a):
  match h:
    case Tuple{+J, k}:
      Inr{(J, Equal.trans(Oc.Outcome, a, Rf.fall(~X, ~restore, x, i, rs, Raw.Raw.sent(~X, v)), Rf.fall(~X, ~restore, x, i, rs, Rf.sent(~X, Rf.reached(~X, ~read, ~drive, ~restore, ~C, ~next, J, roles, x, i, rs, ls, act, row))), e,
        Equal.cong(List<&2, T.Bytes()>, Oc.Outcome, z => Rf.fall(~X, ~restore, x, i, rs, z), Raw.Raw.sent(~X, v), Rf.sent(~X, Rf.reached(~X, ~read, ~drive, ~restore, ~C, ~next, J, roles, x, i, rs, ls, act, row)),
          Equal.trans(List<&2, T.Bytes()>, Raw.Raw.sent(~X, v), Fl.sent.by(~X, En.loops(~X, ~read, ~drive, ~restore, ~C, ~next, J, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Ho.first.core(X, i, row)), act)), Rf.sent(~X, Rf.reached(~X, ~read, ~drive, ~restore, ~C, ~next, J, roles, x, i, rs, ls, act, row)), k,
            Equal.sym(List<&2, T.Bytes()>, Rf.sent(~X, Rf.reached(~X, ~read, ~drive, ~restore, ~C, ~next, J, roles, x, i, rs, ls, act, row)), Fl.sent.by(~X, En.loops(~X, ~read, ~drive, ~restore, ~C, ~next, J, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Ho.first.core(X, i, row)), act)), Li.reached.is(~X, ~read, ~drive, ~restore, ~C, ~next, J, roles, x, i, rs, ls, row, act))))))}

def cuts.fell(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +row: List<&2, Raw.Raw.Seen>, +act: H.Action<C>, +G: Nat, +n: Nat, +o: Oc.Outcome, +a: Oc.Outcome, +e: {a == Sp.cut(~X, ~read, ~drive, ~restore, ~C, ~next, G, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, Ho.first.core(X, i, row)), n, o, Lo.Low.go(~C, ~next, Lo.Low.most(), Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Ho.first.core(X, i, row), Nil{}), act)) : Oc.Outcome}, h: Sp.Cuts(~X, ~read, ~drive, ~restore, ~C, ~next, Co.Fix{roles, x, i, rs, ls}, Sp.cut(~X, ~read, ~drive, ~restore, ~C, ~next, G, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, Ho.first.core(X, i, row)), n, o, Lo.Low.go(~C, ~next, Lo.Low.most(), Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Ho.first.core(X, i, row), Nil{}), act)), Tu.rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, Ho.first.core(X, i, row)), Lo.Low.go(~C, ~next, Lo.Low.most(), Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Ho.first.core(X, i, row), Nil{}), act)), Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, Ho.first.core(X, i, row)), Lo.Low.go(~C, ~next, Lo.Low.most(), Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Ho.first.core(X, i, row), Nil{}), act))),
  fe: Fl.Fell(~X, ~read, ~drive, ~restore, ~C, ~next, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Ho.first.core(X, i, row)), act, Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, Ho.first.core(X, i, row)), Lo.Low.go(~C, ~next, Lo.Low.most(), Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Ho.first.core(X, i, row), Nil{}), act)))) -> Fallen(~X, ~read, ~drive, ~restore, ~C, ~next, G, roles, x, i, rs, ls, row, act, a):
  match h:
    case Sp.Cutting.same{+s}:
      Inl{Equal.trans(Oc.Outcome, a, Sp.cut(~X, ~read, ~drive, ~restore, ~C, ~next, G, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, Ho.first.core(X, i, row)), n, o, Lo.Low.go(~C, ~next, Lo.Low.most(), Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Ho.first.core(X, i, row), Nil{}), act)), Rl.by_raw(~X, ~read, ~drive, ~restore, ~C, ~Lo.Low<C>, ~Lo.Low.start(~C), ~Lo.Low.step(~C, ~next), G, roles, x, i, rs, ls, act, row), e,
        Equal.trans(Oc.Outcome, Sp.cut(~X, ~read, ~drive, ~restore, ~C, ~next, G, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, Ho.first.core(X, i, row)), n, o, Lo.Low.go(~C, ~next, Lo.Low.most(), Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Ho.first.core(X, i, row), Nil{}), act)), Tu.rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, Ho.first.core(X, i, row)), Lo.Low.go(~C, ~next, Lo.Low.most(), Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Ho.first.core(X, i, row), Nil{}), act)), Rl.by_raw(~X, ~read, ~drive, ~restore, ~C, ~Lo.Low<C>, ~Lo.Low.start(~C), ~Lo.Low.step(~C, ~next), G, roles, x, i, rs, ls, act, row), s, Equal.sym(Oc.Outcome, Rl.by_raw(~X, ~read, ~drive, ~restore, ~C, ~Lo.Low<C>, ~Lo.Low.start(~C), ~Lo.Low.step(~C, ~next), G, roles, x, i, rs, ls, act, row), Tu.rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, Ho.first.core(X, i, row)), Lo.Low.go(~C, ~next, Lo.Low.most(), Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Ho.first.core(X, i, row), Nil{}), act)), Ho.raw.is(~X, ~read, ~drive, ~restore, ~C, ~next, G, roles, x, i, rs, ls, row, act))))}
    case Sp.Cutting.fell{+v, Tuple{+es, +ef}}:
      fell.at(~X, ~read, ~drive, ~restore, ~C, ~next, roles, x, i, rs, ls, row, act, a, G, v, Equal.trans(Oc.Outcome, a, Sp.cut(~X, ~read, ~drive, ~restore, ~C, ~next, G, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, Ho.first.core(X, i, row)), n, o, Lo.Low.go(~C, ~next, Lo.Low.most(), Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Ho.first.core(X, i, row), Nil{}), act)), Sp.falls(~X, ~restore, Co.Fix{roles, x, i, rs, ls}, Raw.Raw.sent(~X, v)), e, ef), (%es : Fl.Fell(~X, ~read, ~drive, ~restore, ~C, ~next, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Ho.first.core(X, i, row)), act, _); fe))

def run.fell(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, ~free: Rl.Drive.is_free(X, drive), +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +row: List<&2, Raw.Raw.Seen>, +act: H.Action<C>, +copies: Rl.Links.are_copies(ls), n: Nat, +o: Oc.Outcome, +l: {Rf.is_limit(o) == True{} : Bool}, +G: Nat) -> Fallen(~X, ~read, ~drive, ~restore, ~C, ~next, G, roles, x, i, rs, ls, row, act, Li.run(~X, ~read, ~drive, ~restore, ~C, ~next, G, roles, x, i, rs, ls, row, act, n, o)):
  match n:
    case 0n:
      fell.at(~X, ~read, ~drive, ~restore, ~C, ~next, roles, x, i, rs, ls, row, act, Li.run(~X, ~read, ~drive, ~restore, ~C, ~next, G, roles, x, i, rs, ls, row, act, 0n, o), G, Co.raw.of(X, Ho.first.core(X, i, row)), Sp.limit.falls(~X, ~read, ~drive, ~restore, ~C, ~next, G, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, Ho.first.core(X, i, row)), F.Cut{0n, o, Lo.Low.begins{ls, act}}, o, l), Fl.fell.zero(~X, ~read, ~drive, ~restore, ~C, ~next, Co.Fix{roles, x, i, rs, ls}, Ho.first.core(X, i, row), act, Co.raw.of(X, Ho.first.core(X, i, row)), {==}))
    case 1n+(+n):
      cuts.fell(~X, ~read, ~drive, ~restore, ~C, ~next, roles, x, i, rs, ls, row, act, G, n, o, Li.run(~X, ~read, ~drive, ~restore, ~C, ~next, G, roles, x, i, rs, ls, row, act, 1n+n, o), Li.run.cut(~X, ~read, ~drive, ~restore, ~C, ~next, G, roles, x, i, rs, ls, row, act, n, o), Sp.cut.is(~X, ~read, ~drive, ~restore, ~C, ~next, G, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, Ho.first.core(X, i, row)), n, o, Lo.Low.go(~C, ~next, Lo.Low.most(), Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Ho.first.core(X, i, row), Nil{}), act), l),
        Fl.fell(~X, ~read, ~drive, ~restore, ~C, ~next, ~free, n, Lo.Low.most(), act, Co.Fix{roles, x, i, rs, ls}, copies, Ho.first.core(X, i, row), Co.raw.of(X, Ho.first.core(X, i, row)), Nil{}, Ho.first.ok(~X, roles, x, i, rs, ls, row), Wa.waits.none(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, Ho.first.core(X, i, row))), Qu.calm.none(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, Ho.first.core(X, i, row)))))

# in the world of small.bend
def small.fell(+roles: Tr.Tree<Maybe<&2, Unit>>, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +row: List<&2, Raw.Raw.Seen>, +act: H.Action<Unit>, +copies: Rl.Links.are_copies(ls), +n: Nat, +o: Oc.Outcome, +l: {Rf.is_limit(o) == True{} : Bool}, +G: Nat) ->
  Fallen(~Unit, ~S.read, ~S.guarded, ~S.restore, ~Unit, ~S.next, G, roles, Unit{}, i, rs, ls, row, act, Li.run(~Unit, ~S.read, ~S.guarded, ~S.restore, ~Unit, ~S.next, G, roles, Unit{}, i, rs, ls, row, act, n, o)):
  run.fell(~Unit, ~S.read, ~S.guarded, ~S.restore, ~Unit, ~S.next, ~S.free, roles, Unit{}, i, rs, ls, row, act, copies, n, o, l, G)
