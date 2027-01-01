# The fall of the raw host with low is a fall of the loop
# =======================================================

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


# the run of low that stops with o before its input n + 1
def run(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, G: Nat, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +row: List<&2, Raw.Raw.Seen>, act: H.Action<C>, n: Nat, o: Oc.Outcome) -> Oc.Outcome:
  Raw.Raw.session(~X, ~(l => y => bs => drive(l)(False{})(y)(bs)), ~read, ~restore, ~F.Cut<Lo.Low<C>>, ~(k => a => F.Cut.next(~Lo.Low<C>, ~Lo.Low.step(~C, ~next), k, a)), G, F.Cut{n, o, Lo.Low.begins{ls, act}}, Raw.Raw.Plan{roles, x, i, rs}, row)

def Falls(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +row: List<&2, Raw.Raw.Seen>, +act: H.Action<C>, +a: Oc.Outcome) -> Type:
  Sigma<Nat, J => Either<{a == Rl.by_loop(~X, ~read, ~drive, ~restore, ~C, ~next, J, roles, x, i, rs, ls, act, row) : Oc.Outcome}, {a == Rf.fall(~X, ~restore, x, i, rs, Rf.sent(~X, Rf.reached(~X, ~read, ~drive, ~restore, ~C, ~next, J, roles, x, i, rs, ls, act, row))) : Oc.Outcome}>>

# the loop of the statement is the one of the ghost state
def reached.is(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +J: Nat, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +row: List<&2, Raw.Raw.Seen>, +act: H.Action<C>) -> {Rf.sent(~X, Rf.reached(~X, ~read, ~drive, ~restore, ~C, ~next, J, roles, x, i, rs, ls, act, row)) == Fl.sent.by(~X, En.loops(~X, ~read, ~drive, ~restore, ~C, ~next, J, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Ho.first.core(X, i, row)), act)) : List<&2, T.Bytes()>}:
  Equal.cong(List<&2, T.Bytes()>, List<&2, T.Bytes()>, z => Fl.sent.by(~X, En.loops(~X, ~read, ~drive, ~restore, ~C, ~next, J, H.Host{M.Env{M.Plan{roles, Ct.Routes.of(ls, Tr.Tree.none{}), x, i, rs}, Ct.Net{ls, Rl.Seen.fate(row)}, M.Mail{Ct.Table.new(), Tr.Tree.none{}}, z, Nil{}}, Tr.Tree.none{}, Tr.Tree.none{}}, act)),
    rs, List.drop(&2, T.Bytes(), rs, 0n), Equal.sym(List<&2, T.Bytes()>, List.drop(&2, T.Bytes(), rs, 0n), rs, K.drop.zero(T.Bytes(), rs)))

def fall.at(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +row: List<&2, Raw.Raw.Seen>, +act: H.Action<C>, +a: Oc.Outcome, +v: Raw.Raw.Host<X>, +e: {a == Sp.falls(~X, ~restore, Co.Fix{roles, x, i, rs, ls}, Raw.Raw.sent(~X, v)) : Oc.Outcome}, h: Fl.Fell(~X, ~read, ~drive, ~restore, ~C, ~next, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Ho.first.core(X, i, row)), act, Some{v})) -> Falls(~X, ~read, ~drive, ~restore, ~C, ~next, roles, x, i, rs, ls, row, act, a):
  match h:
    case Tuple{+J, k}:
      (J, Inr{Equal.trans(Oc.Outcome, a, Rf.fall(~X, ~restore, x, i, rs, Raw.Raw.sent(~X, v)), Rf.fall(~X, ~restore, x, i, rs, Rf.sent(~X, Rf.reached(~X, ~read, ~drive, ~restore, ~C, ~next, J, roles, x, i, rs, ls, act, row))), e,
        Equal.cong(List<&2, T.Bytes()>, Oc.Outcome, z => Rf.fall(~X, ~restore, x, i, rs, z), Raw.Raw.sent(~X, v), Rf.sent(~X, Rf.reached(~X, ~read, ~drive, ~restore, ~C, ~next, J, roles, x, i, rs, ls, act, row)),
          Equal.trans(List<&2, T.Bytes()>, Raw.Raw.sent(~X, v), Fl.sent.by(~X, En.loops(~X, ~read, ~drive, ~restore, ~C, ~next, J, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Ho.first.core(X, i, row)), act)), Rf.sent(~X, Rf.reached(~X, ~read, ~drive, ~restore, ~C, ~next, J, roles, x, i, rs, ls, act, row)), k,
            Equal.sym(List<&2, T.Bytes()>, Rf.sent(~X, Rf.reached(~X, ~read, ~drive, ~restore, ~C, ~next, J, roles, x, i, rs, ls, act, row)), Fl.sent.by(~X, En.loops(~X, ~read, ~drive, ~restore, ~C, ~next, J, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Ho.first.core(X, i, row)), act)), reached.is(~X, ~read, ~drive, ~restore, ~C, ~next, J, roles, x, i, rs, ls, row, act)))))})

def same.at(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +row: List<&2, Raw.Raw.Seen>, +act: H.Action<C>, +G: Nat, +a: Oc.Outcome, +e: {a == Rl.by_raw(~X, ~read, ~drive, ~restore, ~C, ~Lo.Low<C>, ~Lo.Low.start(~C), ~Lo.Low.step(~C, ~next), G, roles, x, i, rs, ls, act, row) : Oc.Outcome}, h: Ho.Ends(~X, ~read, ~drive, ~restore, ~C, ~next, roles, x, i, rs, ls, row, act, G)) -> Falls(~X, ~read, ~drive, ~restore, ~C, ~next, roles, x, i, rs, ls, row, act, a):
  match h:
    case Tuple{+J, k}: (J, Inl{Equal.trans(Oc.Outcome, a, Rl.by_raw(~X, ~read, ~drive, ~restore, ~C, ~Lo.Low<C>, ~Lo.Low.start(~C), ~Lo.Low.step(~C, ~next), G, roles, x, i, rs, ls, act, row), Rl.by_loop(~X, ~read, ~drive, ~restore, ~C, ~next, J, roles, x, i, rs, ls, act, row), e, k)})

# after its first input
def run.cut(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +G: Nat, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +row: List<&2, Raw.Raw.Seen>, +act: H.Action<C>, +n: Nat, +o: Oc.Outcome) -> {run(~X, ~read, ~drive, ~restore, ~C, ~next, G, roles, x, i, rs, ls, row, act, 1n+n, o) == Sp.cut(~X, ~read, ~drive, ~restore, ~C, ~next, G, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, Ho.first.core(X, i, row)), n, o, Lo.Low.go(~C, ~next, Lo.Low.most(), Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Ho.first.core(X, i, row), Nil{}), act)) : Oc.Outcome}:
  Equal.cong(Maybe<&2, List<&2, Nat>>, Oc.Outcome, z => Sp.cut(~X, ~read, ~drive, ~restore, ~C, ~next, G, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, Ho.first.core(X, i, row)), n, o, Lo.Low.size(~C, ~next, z, ls, act)), Raw.Raw.read(Raw.Raw.write([Raw.Raw.size(i)])), Some{[Raw.Raw.size(i)]}, Op.numbers.read([Raw.Raw.size(i)]))

def cuts.fall(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +row: List<&2, Raw.Raw.Seen>, +act: H.Action<C>, +G: Nat, +n: Nat, +o: Oc.Outcome, +a: Oc.Outcome, +e: {a == Sp.cut(~X, ~read, ~drive, ~restore, ~C, ~next, G, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, Ho.first.core(X, i, row)), n, o, Lo.Low.go(~C, ~next, Lo.Low.most(), Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Ho.first.core(X, i, row), Nil{}), act)) : Oc.Outcome}, h: Sp.Cuts(~X, ~read, ~drive, ~restore, ~C, ~next, Co.Fix{roles, x, i, rs, ls}, Sp.cut(~X, ~read, ~drive, ~restore, ~C, ~next, G, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, Ho.first.core(X, i, row)), n, o, Lo.Low.go(~C, ~next, Lo.Low.most(), Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Ho.first.core(X, i, row), Nil{}), act)), Tu.rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, Ho.first.core(X, i, row)), Lo.Low.go(~C, ~next, Lo.Low.most(), Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Ho.first.core(X, i, row), Nil{}), act)), Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, Ho.first.core(X, i, row)), Lo.Low.go(~C, ~next, Lo.Low.most(), Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Ho.first.core(X, i, row), Nil{}), act))),
  two: Ho.Ends(~X, ~read, ~drive, ~restore, ~C, ~next, roles, x, i, rs, ls, row, act, G), fe: Fl.Fell(~X, ~read, ~drive, ~restore, ~C, ~next, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Ho.first.core(X, i, row)), act, Sp.stops(~X, ~read, ~drive, ~restore, ~C, ~next, n, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, Ho.first.core(X, i, row)), Lo.Low.go(~C, ~next, Lo.Low.most(), Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Ho.first.core(X, i, row), Nil{}), act)))) -> Falls(~X, ~read, ~drive, ~restore, ~C, ~next, roles, x, i, rs, ls, row, act, a):
  match h:
    case Sp.Cutting.same{+s}:
      same.at(~X, ~read, ~drive, ~restore, ~C, ~next, roles, x, i, rs, ls, row, act, G, a, Equal.trans(Oc.Outcome, a, Sp.cut(~X, ~read, ~drive, ~restore, ~C, ~next, G, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, Ho.first.core(X, i, row)), n, o, Lo.Low.go(~C, ~next, Lo.Low.most(), Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Ho.first.core(X, i, row), Nil{}), act)), Rl.by_raw(~X, ~read, ~drive, ~restore, ~C, ~Lo.Low<C>, ~Lo.Low.start(~C), ~Lo.Low.step(~C, ~next), G, roles, x, i, rs, ls, act, row), e,
        Equal.trans(Oc.Outcome, Sp.cut(~X, ~read, ~drive, ~restore, ~C, ~next, G, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, Ho.first.core(X, i, row)), n, o, Lo.Low.go(~C, ~next, Lo.Low.most(), Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Ho.first.core(X, i, row), Nil{}), act)), Tu.rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, Ho.first.core(X, i, row)), Lo.Low.go(~C, ~next, Lo.Low.most(), Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Ho.first.core(X, i, row), Nil{}), act)), Rl.by_raw(~X, ~read, ~drive, ~restore, ~C, ~Lo.Low<C>, ~Lo.Low.start(~C), ~Lo.Low.step(~C, ~next), G, roles, x, i, rs, ls, act, row), s, Equal.sym(Oc.Outcome, Rl.by_raw(~X, ~read, ~drive, ~restore, ~C, ~Lo.Low<C>, ~Lo.Low.start(~C), ~Lo.Low.step(~C, ~next), G, roles, x, i, rs, ls, act, row), Tu.rawly(~X, ~read, ~drive, ~restore, ~C, ~next, G, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, Ho.first.core(X, i, row)), Lo.Low.go(~C, ~next, Lo.Low.most(), Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Ho.first.core(X, i, row), Nil{}), act)), Ho.raw.is(~X, ~read, ~drive, ~restore, ~C, ~next, G, roles, x, i, rs, ls, row, act)))), two)
    case Sp.Cutting.fell{+v, Tuple{+es, +ef}}:
      fall.at(~X, ~read, ~drive, ~restore, ~C, ~next, roles, x, i, rs, ls, row, act, a, v, Equal.trans(Oc.Outcome, a, Sp.cut(~X, ~read, ~drive, ~restore, ~C, ~next, G, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, Ho.first.core(X, i, row)), n, o, Lo.Low.go(~C, ~next, Lo.Low.most(), Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Ho.first.core(X, i, row), Nil{}), act)), Sp.falls(~X, ~restore, Co.Fix{roles, x, i, rs, ls}, Raw.Raw.sent(~X, v)), e, ef), (%es : Fl.Fell(~X, ~read, ~drive, ~restore, ~C, ~next, Co.loop.of(~X, Co.Fix{roles, x, i, rs, ls}, Ho.first.core(X, i, row)), act, _); fe))

def run.falls(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>, ~free: Rl.Drive.is_free(X, drive), +roles: Tr.Tree<Maybe<&2, X>>, +x: X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>, +ls: Ct.Links(), +row: List<&2, Raw.Raw.Seen>, +act: H.Action<C>, +copies: Rl.Links.are_copies(ls), n: Nat, +o: Oc.Outcome, +l: {Rf.is_limit(o) == True{} : Bool}, +G: Nat) -> Falls(~X, ~read, ~drive, ~restore, ~C, ~next, roles, x, i, rs, ls, row, act, run(~X, ~read, ~drive, ~restore, ~C, ~next, G, roles, x, i, rs, ls, row, act, n, o)):
  match n:
    case 0n:
      fall.at(~X, ~read, ~drive, ~restore, ~C, ~next, roles, x, i, rs, ls, row, act, run(~X, ~read, ~drive, ~restore, ~C, ~next, G, roles, x, i, rs, ls, row, act, 0n, o), Co.raw.of(X, Ho.first.core(X, i, row)), Sp.limit.falls(~X, ~read, ~drive, ~restore, ~C, ~next, G, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, Ho.first.core(X, i, row)), F.Cut{0n, o, Lo.Low.begins{ls, act}}, o, l), Fl.fell.zero(~X, ~read, ~drive, ~restore, ~C, ~next, Co.Fix{roles, x, i, rs, ls}, Ho.first.core(X, i, row), act, Co.raw.of(X, Ho.first.core(X, i, row)), {==}))
    case 1n+(+n):
      cuts.fall(~X, ~read, ~drive, ~restore, ~C, ~next, roles, x, i, rs, ls, row, act, G, n, o, run(~X, ~read, ~drive, ~restore, ~C, ~next, G, roles, x, i, rs, ls, row, act, 1n+n, o), run.cut(~X, ~read, ~drive, ~restore, ~C, ~next, G, roles, x, i, rs, ls, row, act, n, o), Sp.cut.is(~X, ~read, ~drive, ~restore, ~C, ~next, G, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, Ho.first.core(X, i, row)), n, o, Lo.Low.go(~C, ~next, Lo.Low.most(), Co.tabs.of(~X, Co.Fix{roles, x, i, rs, ls}, Ho.first.core(X, i, row), Nil{}), act), l), Ho.half.two(~X, ~read, ~drive, ~restore, ~C, ~next, ~free, act, roles, x, i, rs, ls, row, copies, G),
        Fl.fell(~X, ~read, ~drive, ~restore, ~C, ~next, ~free, n, Lo.Low.most(), act, Co.Fix{roles, x, i, rs, ls}, copies, Ho.first.core(X, i, row), Co.raw.of(X, Ho.first.core(X, i, row)), Nil{}, Ho.first.ok(~X, roles, x, i, rs, ls, row), Wa.waits.none(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, Ho.first.core(X, i, row))), Qu.calm.none(~X, ~read, ~drive, ~restore, Co.Fix{roles, x, i, rs, ls}, Co.raw.of(X, Ho.first.core(X, i, row)))))

# LAW: low is a program for each machine and each coordinator, also where it stops
def low.falls(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~free: Rl.Drive.is_free(X, drive),
  ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~C: Data, ~next: C -> H.Answer -> H.Action<C>) ->
  Rf.Fall.is_loop(~X, ~read, ~drive, ~free, ~restore, ~C, ~next, ~Lo.Low<C>, ~Lo.Low.start(~C), ~Lo.Low.step(~C, ~next)):
  +roles => +x => +i => +rs => +ls => +act => +row => +copies => +n => +o => +l => +G => run.falls(~X, ~read, ~drive, ~restore, ~C, ~next, ~free, roles, x, i, rs, ls, row, act, copies, n, o, l, G)

# in the world of small.bend
def small.falls() -> Rf.Fall.is_loop(~Unit, ~S.read, ~S.guarded, ~S.free, ~S.restore, ~Unit, ~S.next, ~Lo.Low<Unit>, ~Lo.Low.start(~Unit), ~Lo.Low.step(~Unit, ~S.next)):
  low.falls(~Unit, ~S.read, ~S.guarded, ~S.free, ~S.restore, ~Unit, ~S.next)
