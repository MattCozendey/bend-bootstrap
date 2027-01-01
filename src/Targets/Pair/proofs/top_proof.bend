# The coordinator over the slots does exactly what the pair of nest.bend does
# ===========================================================================
#
# LAW: Coordinator.is_exact of top_exact.bend. top_pair.bend gives what the pair keeps, and top_begins.bend that it has it at its begin.

import Base
import ../../../Compiler/Flow/spec.bend as Fs
import ../../shared/target.bend as T
import ../../shared/reach.bend as R
import ../../Wasm/Model/impl.bend as W
import ../../Wasm/Model/host.bend as Wh
import ../Model/host.bend as H
import ../body.bend as Bo
import ../instances.bend as I
import ./top_text.bend as X
import ./top_exact.bend as Ex
import ./top_law.bend as La
import ./top_begins.bend as Bg

# LAW
def exact(~Da: Data, ~Db: Data, ~Sa: Data, ~Sb: Data, ~A: Data, ~B: Data, ~size_a: Da -> Sa, ~size_b: Db -> Sb,
  ~start_a: T.Bytes() -> Da -> A, ~start_b: T.Bytes() -> Db -> B, ~read_a: A -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~read_b: B -> Nat -> Nat -> Maybe<&2, T.Bytes()>,
  ~drive_a: H.Live -> Bool -> Nat -> A -> T.Bytes() -> Maybe<&2, H.Pulse<A>>, ~drive_b: H.Live -> Bool -> Nat -> B -> T.Bytes() -> Maybe<&2, H.Pulse<B>>,
  ~names: Fs.Prog -> Bo.Names, ~into_a: Nat -> A -> I.X, ~into_b: Nat -> B -> I.X,
  ~is_a: X.Into(~A, ~read_a, ~drive_a, ~into_a), ~is_b: X.Into(~B, ~read_b, ~drive_b, ~into_b)) -> Ex.Coordinator.is_exact(~Da, ~Db, ~Sa, ~Sb, ~A, ~B, ~size_a, ~size_b, ~start_a, ~start_b, ~read_a, ~read_b, ~drive_a, ~drive_b, ~names, ~into_a, ~into_b, ~is_a, ~is_b):
  La.given(~Da, ~Db, ~Sa, ~Sb, ~A, ~B, ~size_a, ~size_b, ~start_a, ~start_b, ~read_a, ~read_b, ~drive_a, ~drive_b, ~names, ~into_a, ~into_b, ~is_a, ~is_b, Bg.begins(~Da, ~Db, ~Sa, ~Sb, ~A, ~B, ~size_a, ~size_b, ~start_a, ~start_b, ~read_a, ~read_b, ~drive_a, ~drive_b, ~names, ~into_a, ~into_b, ~is_a, ~is_b))

# A use with two WASM machines, since a template that nothing uses is not checked
def use.exact() -> Ex.use.is_exact():
  exact(~W.Wasm.Engine, ~W.Wasm.Engine, ~Unit, ~Unit, ~Wh.Wasm.Resident, ~Wh.Wasm.Resident, ~X.use.size, ~X.use.size, ~Wh.Wasm.resident, ~Wh.Wasm.resident,
    ~Wh.Wasm.read, ~Wh.Wasm.read, ~(l => m => f => x => bs => Wh.Wasm.drive(l, m, f, x, bs)), ~(l => m => f => x => bs => Wh.Wasm.drive(l, m, f, x, bs)), ~X.use.none,
    ~(f => w => I.X.wasm{f, w}), ~(f => w => I.X.wasm{f, w}), ~X.use.into(), ~X.use.into())
