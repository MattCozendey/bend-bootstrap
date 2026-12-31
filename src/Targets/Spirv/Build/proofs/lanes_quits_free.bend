# Fc of a lane that works for an offer
# ====================================
#
# The state speaks of the save of the lane (yb), where the link 44 says how many entries come before the first free one. The variable Fc before that save (vs) is at most this number (./lanes_quits_most.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas_then.bend as T
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/lens.bend as Le
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_lane.bend as L
import ./lanes_bridge.bend as Br
import ./lanes_end_facts.bend as Ef
import ./lanes_end_few.bend as F
import ./lanes_end_ids.bend as Id
import ./lanes_end_law.bend as El
import ./lanes_end_there.bend as Et
import ./lanes_own_law.bend as Ol
import ./lanes_quits_most.bend as Qm

def Vs() -> Data:
  List<&2, U32>

def of.slot(+l: Nat, +two: Nat, +yb: Mm.Buffers, +v: Mm.Buffers, +fc: U32, +f: U32, +sm: Sw.Small(two), +vw: S.View.of(yb, l, two, v), +lk: S.Link.is(v, two, 44, f), h: Qm.Most(l, two, yb, fc)) -> Gc.Le(U32.to_nat(fc), U32.to_nat(f)):
  match h:
    case (+x, (+le, sl)):
      %Id.link.one(v, two, 44, x, f, Ol.link.at(l, two, yb, v, sm, vw, 44n, x, {==}, sl), lk) : Gc.Le(U32.to_nat(fc), U32.to_nat(_))
      le

def with(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +v: Mm.Buffers, +fc: U32, +f: U32, +hl: Gc.Le(1n+l, 64n), +g1: Et.Longs(two, yb), +rn: {T.Code(L.Save.code(), Gr.U(l), vs, bs) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}, +hf: Ef.Has(vs, G.Fail(), 0), +so: L.Sound(Gr.U(l), Me.St{vs, bs}), +hc: Ef.Has(vs, G.Fc(), fc),
  +vw: S.View.of(yb, l, two, v), +lk: S.Link.is(v, two, 44, f), +lf: Gc.Le(U32.to_nat(f), 8n), va: Gc.And(Le.Enough(vs), El.Vars(l, two, b, w, vs, bs))) -> Gc.Le(U32.to_nat(fc), U32.to_nat(f)):
  match va:
    case Tuple{+en, Tuple{+rm, Tuple{+g0, Tuple{+fx, _}}}}:
      +sm = {Et.small(two, yb, g1) : Sw.Small(two)}
      of.slot(l, two, yb, v, fc, f, sm, vw, lk, Qm.most(l, two, b, w, vs, bs, yv, yb, hl, en, g0, g1, rm, F.few(l, two, yb, sm, (v, (vw, (f, (lk, lf))))), fx, hf, so, fc, hc, rn))

def bit(+l: Nat, +two: Nat, +r: Bool, +w: Nat, +d: M.Disp, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +v: Mm.Buffers, +fc: U32, +f: U32, +hl: Gc.Le(1n+l, 64n), +ft: M.Fits(d, two, w, yb), +rn: {T.Code(L.Save.code(), Gr.U(l), vs, bs) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}, +hf: Ef.Has(vs, G.Fail(), 0), +so: L.Sound(Gr.U(l), Me.St{vs, bs}), +hc: Ef.Has(vs, G.Fc(), fc),
  +vw: S.View.of(yb, l, two, v), +lk: S.Link.is(v, two, 44, f), +lf: Gc.Le(U32.to_nat(f), 8n), kn: Ol.Kept(l, two, Me.Bit(r), w, d, vs, bs)) -> Gc.Le(U32.to_nat(fc), U32.to_nat(f)):
  with(l, two, Bool.not(r), w, vs, bs, yv, yb, v, fc, f, hl, Et.longs(d, two, w, yb, ft), rn, hf, so, hc, vw, lk, lf, El.vars.of(d, l, two, r, w, vs, bs, yv, yb, hl, rn, ft, kn))

# LEMMA
def free(+l: Nat, +two: Nat, +r: U32, +hr: {U32.is_lt(r, 2) == True{} : Bool}, +w: Nat, +d: M.Disp, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +v: Mm.Buffers, +fc: U32, +f: U32, +hl: Gc.Le(1n+l, 64n), +ft: M.Fits(d, two, w, yb), +rn: {T.Code(L.Save.code(), Gr.U(l), vs, bs) == Some{Me.St{yv, yb}} : Maybe<&2, Me.St>}, +hf: Ef.Has(vs, G.Fail(), 0), +so: L.Sound(Gr.U(l), Me.St{vs, bs}), +hc: Ef.Has(vs, G.Fc(), fc),
  +vw: S.View.of(yb, l, two, v), +lk: S.Link.is(v, two, 44, f), +lf: Gc.Le(U32.to_nat(f), 8n), +kn: Ol.Kept(l, two, r, w, d, vs, bs)) -> Gc.Le(U32.to_nat(fc), U32.to_nat(f)):
  bit(l, two, U32.is_eq(r, 1), w, d, vs, bs, yv, yb, v, fc, f, hl, ft, rn, hf, so, hc, vw, lk, lf, (%Equal.sym(U32, Me.Bit(U32.is_eq(r, 1)), r, Br.bit.of(r, hr)) : Ol.Kept(l, two, _, w, d, vs, bs); kn))
