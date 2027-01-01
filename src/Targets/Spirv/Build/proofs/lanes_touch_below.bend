# The lanes before one, for the proof of that one
# ===============================================
#
# Kept.law of ./lanes_null_agree.bend comes from the touches of a lane, and the touches of a lane come from the lanes before it. So the proof goes by the number of the lane. Below: the law for each lane before the lane k. LEMMA back: with it, the state at k has the words that
# the later lanes may see.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/together_same.bend as Sa
import ../../Machine/proofs/together_seq.bend as Sq
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/deals.bend as D
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_null_chain.bend as Ch
import ./lanes_null_agree.bend as Ag
import ./lanes_stay_one.bend as So

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Cells() -> Data:
  Maybe<&2, S.Cells>

def Kept.at(+p: Nat, -Of: So.Rel()) -> Type:
  @+h0: L.Here -> @+c0: Cells() -> @+ds: D.Deals() -> @+h: L.Here -> @+w: Cells() -> @+v: Cells() -> @+b: S.All -> @+i: N.Far -> @+n: Mm.Buffers -> @+ts: T.Touches() -> @+j: Nat -> @+e: {L.Here.l(h) == p : Nat} -> Ag.Knows(Of, h0, c0, ds, h, w) -> Ch.Did(h, w, v, b, i, n) ->
    {Nat.is_lt(L.Here.l(h), j) == True{} : Bool} -> Zo.Inside(ts, D.Zones(j, ds)) -> Sa.Agree(ts, n, L.Here.bs(h))

def Below(k: Nat, -Of: So.Rel()) -> Type:
  match k:
    case 0n:
      Unit
    case 1n++p:
      Kept.at(p, Of) & Below(p, Of)

# LEMMA
def back(k: Nat, -Of: So.Rel(), laws: Below(k, Of), +h0: L.Here, +c0: Cells(), +ds: D.Deals(), +r: Ag.Root(Of, h0, c0, ds), +h: L.Here, +w: Cells(), c: Ch.Chain(k, h0, c0, h, w), +ts: T.Touches(), +j: Nat, +le: Yes(Nat.is_le(k, j)), +z: Zo.Inside(ts, D.Zones(j, ds))) -> Sa.Agree(ts, L.Here.bs(h), L.Here.bs(h0)):
  match k laws c:
    case 0n _ Tuple{+e, _}:
      %Equal.sym(L.Here, h, h0, e) : Sa.Agree(ts, L.Here.bs(_), L.Here.bs(h0))
      Sq.agree.refl(ts, L.Here.bs(h0))
    case 1n++p Tuple{one, more} Tuple{+g, Tuple{+v, Tuple{+b, Tuple{+i, Tuple{+n, Tuple{Tuple{Tuple{+e, +q}, Tuple{+st, +d}}, +c}}}}}}:
      %Equal.sym(L.Here, h, Ch.After(g, b, i, n), e) : Sa.Agree(ts, L.Here.bs(_), L.Here.bs(h0))
      Sq.agree.trans(ts, n, L.Here.bs(g), L.Here.bs(h0),
        one(h0)(c0)(ds)(g)(v)(w)(b)(i)(n)(ts)(j)(q)(((r, (%Equal.sym(Nat, L.Here.l(g), p, q) : Ch.Chain(_, h0, c0, g, v); c)), st))(d)((%Equal.sym(Nat, L.Here.l(g), p, q) : Yes(Nat.is_lt(_, j)); K.le.lt(p, j, le)))(z),
        back(p, Of, more, h0, c0, ds, r, g, v, c, ts, j, K.le.trans(p, 1n+p, j, K.le.succ(p, p, K.le.refl(p)), le), z))
