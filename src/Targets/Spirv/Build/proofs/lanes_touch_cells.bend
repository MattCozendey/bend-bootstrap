# The cells of the first lane are those of the deal
# =================================================
#
# The deal (./lanes_stay_places.bend) is made from some cells of the state before the first lane, and the chain of the lanes (./lanes_null_chain.bend) begins with some cells of this state. A state can have more than one: the words that are shown are not written down. So a proof about touches needs that they are the same ones.

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/deals.bend as D
import ../../Machine/proofs/dispatch_deal.bend as Dd
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_lane.bend as L
import ./lanes_null_agree.bend as Ag
import ./lanes_stay_one.bend as So
import ./lanes_stay_deal.bend as De
import ./lanes_stay_places.bend as Pl

def Cells() -> Data:
  Maybe<&2, S.Cells>

# the places xs come from the cells c, in the buffers bs of the start
def Made(c: Cells(), +t: N.Turn, +w0: Nat, +a: S.All, +bs: Mm.Buffers, +xs: Dd.Places()) -> Data:
  match c:
    case Some{+cs}:
      Hp.Ex(U32, m => Hp.Ex(U32, p => Hp.Ex(U32, k => Hp.Ex(U32, c => Gc.And(Pl.On(t, w0, a, cs, bs, m, p, k, c), {xs == Pl.Places.on(t, a, cs, bs, p, k, c) : Dd.Places()})))))
    case None{}:
      Gc.And(N.Mid.stop(t, 0n, w0, a, bs), {xs == Pl.Free(Pl.Memory(bs), Nil{}, 0n, 0, 0) : Dd.Places()})

def From(+c: Cells(), +t: N.Turn, +w0: Nat, +a: S.All, +b0: Mm.Buffers, +ds: D.Deals()) -> Data:
  Hp.Ex(Dd.Places(), xs => Gc.And(De.Shaped(t, De.Code(b0), De.Arrays(b0), xs, ds), Made(c, t, w0, a, N.Started(M.Turn.two(t), b0), xs)))

# PREMISE: the cells at the start of the chain are those of the deal. Ag.Root does not say so yet
def From.law(-Of: So.Rel()) -> Type:
  @+h0: L.Here -> @+c0: Cells() -> @+ds: D.Deals() -> Ag.Root(Of, h0, c0, ds) -> From(c0, L.Here.t(h0), L.Here.w0(h0), L.Here.a(h0), L.Here.bs(h0), ds)
