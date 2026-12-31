# The operations that wait, one more and all of them
# ==================================================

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

def waits.none(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>) -> Co.Waits(~X, ~read, ~drive, ~restore, f, g, Nil{}, Some{g}):
  (Nil{}, ({==}, {==}))

# LAW: one more operation waits
def waits.one(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +m: Maybe<&2, Raw.Raw.Host<X>>, +o: Raw.Raw, h: Co.Waits(~X, ~read, ~drive, ~restore, f, g, ops, m)) ->
  Co.Waits(~X, ~read, ~drive, ~restore, f, g, K.rev(Nat, Op.code(o), ops), Maybe.bind(&2, Raw.Raw.Host<X>, Raw.Raw.Host<X>, m, v => Co.One(~X, ~read, ~drive, ~restore, f, v, o))):
  match h:
    case Tuple{+os, Tuple{+er, +ea}}:
      +cs = Op.code(o)
      +one = K.app(Nat, cs, Nil{})
      (K.app(Raw.Raw, os, [o]), (
        K.trans4(List<&2, Nat>, K.rev(Nat, K.rev(Nat, cs, ops), Nil{}), K.rev(Nat, ops, one), K.app(Nat, K.rev(Nat, ops, Nil{}), one), K.app(Nat, Op.codes(os), one), Op.codes(K.app(Raw.Raw, os, [o])),
          K.rev.rev(Nat, cs, ops, Nil{}), Equal.sym(List<&2, Nat>, K.app(Nat, K.rev(Nat, ops, Nil{}), one), K.rev(Nat, ops, one), K.rev.app(Nat, ops, Nil{}, one)),
          Equal.cong(List<&2, Nat>, List<&2, Nat>, z => K.app(Nat, z, one), K.rev(Nat, ops, Nil{}), Op.codes(os), er),
          Equal.sym(List<&2, Nat>, Op.codes(K.app(Raw.Raw, os, [o])), K.app(Nat, Op.codes(os), one), Op.codes.app(os, [o]))),
        K.trans3(Maybe<&2, Raw.Raw.Host<X>>, Co.All(~X, ~read, ~drive, ~restore, f, K.app(Raw.Raw, os, [o]), Some{g}), Co.All(~X, ~read, ~drive, ~restore, f, [o], Co.All(~X, ~read, ~drive, ~restore, f, os, Some{g})), Co.All(~X, ~read, ~drive, ~restore, f, [o], m), Maybe.bind(&2, Raw.Raw.Host<X>, Raw.Raw.Host<X>, m, v => Co.One(~X, ~read, ~drive, ~restore, f, v, o)),
          Op.all.app(~X, ~(l => y => bs => drive(l)(False{})(y)(bs)), ~read, ~restore, Co.plan.of(X, f), os, [o], Some{g}), Equal.cong(Maybe<&2, Raw.Raw.Host<X>>, Maybe<&2, Raw.Raw.Host<X>>, z => Co.All(~X, ~read, ~drive, ~restore, f, [o], z), Co.All(~X, ~read, ~drive, ~restore, f, os, Some{g}), m, ea),
          Op.all.one(~X, ~(l => y => bs => drive(l)(False{})(y)(bs)), ~read, ~restore, Co.plan.of(X, f), o, m))))

# LAW: the round of the host with all of them
def waits.round(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, ~S: Data, ~next: S -> T.Bytes() -> H.Pulse<S>, +n: Nat, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +s: S, +ops: List<&2, Nat>, +m: Maybe<&2, Raw.Raw.Host<X>>, h: Co.Waits(~X, ~read, ~drive, ~restore, f, g, ops, m)) ->
  {Raw.Raw.loop(~X, ~(l => y => bs => drive(l)(False{})(y)(bs)), ~read, ~restore, ~S, ~next, 1n+n, Co.plan.of(X, f), g, H.Pulse.reply{s, Lo.Numbers.write(ops, Nil{})})
    == Raw.Raw.turn(~X, m, v => answers => Raw.Raw.loop(~X, ~(l => y => bs => drive(l)(False{})(y)(bs)), ~read, ~restore, ~S, ~next, n, Co.plan.of(X, f), v, next(s)(answers))) : Oc.Outcome}:
  match h:
    case Tuple{+os, Tuple{+er, +ea}}:
      Equal.trans(Oc.Outcome, Raw.Raw.loop(~X, ~(l => y => bs => drive(l)(False{})(y)(bs)), ~read, ~restore, ~S, ~next, 1n+n, Co.plan.of(X, f), g, H.Pulse.reply{s, Lo.Numbers.write(ops, Nil{})}),
        Raw.Raw.turn(~X, Co.All(~X, ~read, ~drive, ~restore, f, os, Some{g}), v => answers => Raw.Raw.loop(~X, ~(l => y => bs => drive(l)(False{})(y)(bs)), ~read, ~restore, ~S, ~next, n, Co.plan.of(X, f), v, next(s)(answers))),
        Raw.Raw.turn(~X, m, v => answers => Raw.Raw.loop(~X, ~(l => y => bs => drive(l)(False{})(y)(bs)), ~read, ~restore, ~S, ~next, n, Co.plan.of(X, f), v, next(s)(answers))),
        Op.round(~X, ~(l => y => bs => drive(l)(False{})(y)(bs)), ~read, ~restore, ~S, ~next, n, Co.plan.of(X, f), g, s, ops, os, er),
        Equal.cong(Maybe<&2, Raw.Raw.Host<X>>, Oc.Outcome, z => Raw.Raw.turn(~X, z, v => answers => Raw.Raw.loop(~X, ~(l => y => bs => drive(l)(False{})(y)(bs)), ~read, ~restore, ~S, ~next, n, Co.plan.of(X, f), v, next(s)(answers))), Co.All(~X, ~read, ~drive, ~restore, f, os, Some{g}), m, ea))

def nil.codes(+os: List<&2, Raw.Raw>, e: {Nil{} == Op.codes(os) : List<&2, Nat>}) -> {os == Nil{} : List<&2, Raw.Raw>}:
  K.some.inj(List<&2, Raw.Raw>, os, Nil{}, Equal.trans(Maybe<&2, List<&2, Raw.Raw>>, Some{os}, Raw.Raw.ops(Op.codes(os)), Some{Nil{}},
    Equal.sym(Maybe<&2, List<&2, Raw.Raw>>, Raw.Raw.ops(Op.codes(os)), Some{os}, Op.codes.read(os)),
    (%e : {Raw.Raw.ops(_) == Some{Nil{}} : Maybe<&2, List<&2, Raw.Raw>>}; {==})))

# LAW: a host with nothing that waits is the one of the last message
def waits.empty(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +m: Maybe<&2, Raw.Raw.Host<X>>, h: Co.Waits(~X, ~read, ~drive, ~restore, f, g, Nil{}, m)) -> {Some{g} == m : Maybe<&2, Raw.Raw.Host<X>>}:
  match h:
    case Tuple{+os, Tuple{+er, +ea}}:
      %ea : {Some{g} == _ : Maybe<&2, Raw.Raw.Host<X>>}
      %Equal.sym(List<&2, Raw.Raw>, os, Nil{}, nil.codes(os, er)) : {Some{g} == Co.All(~X, ~read, ~drive, ~restore, f, _, Some{g}) : Maybe<&2, Raw.Raw.Host<X>>}
      {==}

# one more operation, when what it gives is known
def waits.to(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +ops: List<&2, Nat>, +h: Raw.Raw.Host<X>, +o: Raw.Raw, +m: Maybe<&2, Raw.Raw.Host<X>>, e: {Co.One(~X, ~read, ~drive, ~restore, f, h, o) == m : Maybe<&2, Raw.Raw.Host<X>>}, w: Co.Waits(~X, ~read, ~drive, ~restore, f, g, ops, Some{h})) ->
  Co.Waits(~X, ~read, ~drive, ~restore, f, g, K.rev(Nat, Op.code(o), ops), m):
  %e : Co.Waits(~X, ~read, ~drive, ~restore, f, g, K.rev(Nat, Op.code(o), ops), _)
  waits.one(~X, ~read, ~drive, ~restore, f, g, ops, Some{h}, o, w)
