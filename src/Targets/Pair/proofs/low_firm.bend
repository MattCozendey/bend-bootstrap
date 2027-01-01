# The requests that can change what the session has sent
# ======================================================
# When the raw host has an answer to one of them, then the loop has the same.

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

def Firm.say(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, f: Co.Fix<X>, v: Raw.Raw.Host<X>, d: Lo.Did, r: H.Response<H.Host<Bi.E(~X), X>>) -> Data:
  Co.Doom<Co.Core<X>, k => a => Co.Four<{d == Lo.Did.say{Co.tabs.of(~X, f, k, Nil{}), a} : Lo.Did}, {r == H.Response{Co.loop.of(~X, f, k), a} : H.Response<H.Host<Bi.E(~X), X>>}, Co.Ok(~X, f, k), {v == Co.raw.of(X, k) : Raw.Raw.Host<X>}>>

def Firm(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, m: Maybe<&2, Raw.Raw.Host<X>>, w: Lo.Wait, t: Lo.Tabs, r: H.Response<H.Host<Bi.E(~X), X>>) -> Data:
  match m:
    case None{}: Co.Wrong(~X, r)
    case Some{Raw.Raw.Host{ss, hs, top, i, qs, vs, out}}: Firm.say(~X, ~read, ~drive, ~restore, f, Raw.Raw.Host{ss, hs, top, i, qs, vs, Nil{}}, Lo.Low.hears(w, Some{out}, t), r)

def Firms(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +d: Lo.Did, +r: H.Response<H.Host<Bi.E(~X), X>>) -> Data:
  Co.Case2<K.P2({d == Lo.Did.bad{} : Lo.Did}, Co.Wrong(~X, r)),
    Co.Send<Raw.Raw.Host<X>, t => ops => w => m => Co.Three<{d == Lo.Did.send{Co.with_ops(t, ops), w} : Lo.Did}, Co.Waits(~X, ~read, ~drive, ~restore, f, g, ops, m), Firm(~X, ~read, ~drive, ~restore, f, m, w, Co.with_ops(t, Nil{}), r)>>>

def firm.same(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +v: Raw.Raw.Host<X>, +d: Lo.Did, +r: H.Response<H.Host<Bi.E(~X), X>>, h: Firm.say(~X, ~read, ~drive, ~restore, f, v, d, r)) -> Co.Same(~X, ~read, ~drive, ~restore, f, v, d, r):
  match h:
    case Co.Doom{+k, +a, Co.Four{ed, er, ok, +ev}}:
      Co.Case.say{Co.Said{k, Nil{}, a, Co.Four{ed, er, ok, (%ev : Co.Waits(~X, ~read, ~drive, ~restore, f, v, Nil{}, Some{_}); Wa.waits.none(~X, ~read, ~drive, ~restore, f, v))}}}

def firm.heard(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, m: Maybe<&2, Raw.Raw.Host<X>>, +w: Lo.Wait, +t: Lo.Tabs, +r: H.Response<H.Host<Bi.E(~X), X>>, h: Firm(~X, ~read, ~drive, ~restore, f, m, w, t, r)) -> Co.Heard(~X, ~read, ~drive, ~restore, f, m, w, t, r):
  match m:
    case None{}: h
    case Some{Raw.Raw.Host{+ss, +hs, +top, +i, +qs, +vs, +out}}: firm.same(~X, ~read, ~drive, ~restore, f, Raw.Raw.Host{ss, hs, top, i, qs, vs, Nil{}}, Lo.Low.hears(w, Some{out}, t), r, h)

# LAW: as each request
def firms.does(~X: Data, ~read: X -> Nat -> Nat -> Maybe<&2, T.Bytes()>, ~drive: H.Live -> Bool -> X -> T.Bytes() -> Maybe<&2, H.Pulse<X>>, ~restore: X -> T.Bytes() -> List<&2, T.Bytes()> -> List<&2, T.Bytes()> -> Oc.Outcome, +f: Co.Fix<X>, +g: Raw.Raw.Host<X>, +d: Lo.Did, +r: H.Response<H.Host<Bi.E(~X), X>>, h: Firms(~X, ~read, ~drive, ~restore, f, g, d, r)) -> Co.Does(~X, ~read, ~drive, ~restore, f, g, d, r):
  match h:
    case Co.Case2.now{e}: Co.Case2.now{Co.Case.bad{e}}
    case Co.Case2.send{Co.Send{+t, +ops, +w, +m, Co.Three{e, wa, fi}}}: Co.Case2.send{Co.Send{t, ops, w, m, Co.Three{e, wa, firm.heard(~X, ~read, ~drive, ~restore, f, m, w, Co.with_ops(t, Nil{}), r, fi)}}}
