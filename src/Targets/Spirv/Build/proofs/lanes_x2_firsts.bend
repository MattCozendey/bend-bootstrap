# X2: the two laws of the first module
# ====================================
#
# Only the texts. First.law is proven in lanes_x2_dispatch.bend; ./lanes_x2_join.bend uses both.

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../shared/target.bend as T
import ../../../shared/roles/proofs/turns_flow.bend as F
import ../../Model/impl.bend as Sv
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/host/one.bend as On
import ./lanes_boots.bend as Br
import ./lanes_x2.bend as X

# LAW, lanesorder with lanesslice: a dispatch of the first module
def First.law() -> Type:
  @+z: X.Fixed -> @+o: Br.Says -> @+c: Maybe<&2, Nat> -> @+t: Nat -> @+n: Nat -> @+us: X.Bs() -> @+asked: X.Bs() -> @+k: F.Fn() -> @+j: T.Bytes() -> @+s: Fl.Step -> @+xs: X.Bs() -> @+qs: X.Bs() -> @+odd: Bool -> @+e: U32 -> @+w0: Nat -> @+left: Maybe<&2, Nat> -> @+order: List<&2, Nat> -> @+ts: X.Rounds() -> @+gs: X.Grows() -> @+bs: Mm.Buffers -> X.Held(True{}, z, X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, On.Fresh(bs, Sv.Spirv.turn(ts))) -> X.Dispatched(z, X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, order, ts, gs, X.Goes(z, X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, order, ts, gs, bs))

# LAW, lanesorder with lanesslice: the host after it
def First.host.law() -> Type:
  @+z: X.Fixed -> @+o: Br.Says -> @+c: Maybe<&2, Nat> -> @+t: Nat -> @+n: Nat -> @+us: X.Bs() -> @+asked: X.Bs() -> @+k: F.Fn() -> @+j: T.Bytes() -> @+s: Fl.Step -> @+xs: X.Bs() -> @+qs: X.Bs() -> @+odd: Bool -> @+e: U32 -> @+w0: Nat -> @+left: Maybe<&2, Nat> -> @+order: List<&2, Nat> -> @+ts: X.Rounds() -> @+gs: X.Grows() -> @+ds: Mm.Buffers -> X.Grants(X.Run.free(X.Fixed.run(z)), gs) -> X.Held(False{}, z, X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, Mm.Buffers.settle(ds)) -> X.Hosted.any(z, X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, X.Serves(z, X.Pos{X.Place.first{o, c}, t, n, us, asked, k, j, s, xs, qs, odd, e, w0, left}, order, ts, gs, ds))
