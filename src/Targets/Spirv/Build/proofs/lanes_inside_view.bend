# What a lane that works sees before its turn
# ============================================
#
# The state says the words of a lane as they are when it has saved them, and its turn runs from its variables and from its slice before the save. LEMMA lane: the lane sees some v of its slice, its variables are those of its slice, and what it
# sees after the save is Out of ./lanes_saves_on.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/zones.bend as Zo
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_lane.bend as L
import ./lanes_links.bend as Ln
import ./lanes_bridge.bend as Br
import ./lanes_rest.bend as Re
import ./lanes_rest_told.bend as Rd
import ./lanes_rest_word.bend as Wo
import ./lanes_on_view.bend as V
import ./lanes_saved.bend as Sa
import ./lanes_saved_places.bend as Pl
import ./lanes_joins_keeps.bend as Jk
import ./lanes_end_facts.bend as Ef
import ./lanes_end_law.bend as El
import ../../Machine/proofs/lens.bend as Len
import ./lanes_end_rests.bend as Er
import ./lanes_end_there.bend as Et
import ./lanes_quits_saves.bend as Qs
import ./lanes_quits_vars.bend as Qv
import ./lanes_quits_zero.bend as Q0
import ./lanes_inside_law.bend as I
import ./lanes_known_on.bend as Ko
import ./lanes_saves_on.bend as So
import ./lanes_ready_save.bend as Ry
import ./lanes_inside_links.bend as Il
import ../../Machine/proofs/slice.bend as Sc

def Vs() -> Data:
  List<&2, U32>

def Mst() -> Data:
  Maybe<&2, Me.St>

# the variables that no turn sets
def Fixed(+l: Nat, +two: Nat, +vs: Vs()) -> Data:
  Gc.And(S.Vars.has(vs, G.Fail(), 0), Hp.Ex(Bool, b => Hp.Ex(Nat, w => Ef.Fix(l, two, b, w, vs))))

# bs: the buffers before the save, us: after it
def Lane(+l: Nat, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +v: Mm.Buffers, +us: Mm.Buffers) -> Data:
  Gc.And(Gc.And(V.Sees(vs, v, bs, Ko.Start(l, two), Ko.Size(two)), S.View.of(us, l, two, So.Out(two, vs, v))), Gc.And(Gc.And(Le.Room(vs), So.Sized(two, v)), Gc.And(S.Control.is(v, 0, 0), Fixed(l, two, vs))))

def lane.vars(+l: Nat, +two: Nat, +b: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +y: Me.St, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(two), +hf: Ef.Has(vs, G.Fail(), 0), +so: L.Sound(Gr.U(l), Me.St{vs, bs}), +rn: {L.Does(L.Save.code(), Gr.U(l), Me.St{vs, bs}) == Some{y} : Mst()},
  h: Gc.And(Len.Enough(vs), El.Vars(l, two, b, w, vs, bs))) -> Lane(l, two, vs, bs, Qs.At(l, two, bs), C.St.bs(y)):
  (_, (+rm, (+g0, (+fx, _)))) = h
  +sm = {Rd.small(two, ro) : Sw.Small(two)}
  +hb = {Qv.based(l, two, b, w, vs, fx) : Ef.Has(vs, G.Base(), Ln.Start(l, two))}
  +v = {Qs.At(l, two, bs) : Mm.Buffers}
  +vw = {Qs.view(l, two, bs, hl, g0, sm) : S.View.of(bs, l, two, v)}
  +zb = {Q0.before(l, two, vs, bs, rm, hb, so, Et.there(l, two, bs, 0n, hl, {==}, g0)) : Q0.Zero(l, two, bs)}
  +se = {Qs.sees(l, two, vs, bs, v, sm, hb, vw) : V.Sees(vs, v, bs, Ko.Start(l, two), Ko.Size(two))}
  +sz = {Ry.sized(two, l, bs, v, K.p2.snd(Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), Sc.Yes(Nu.fits(Nm.n30(), Sl.Slice.size(two))), sm), vw) : So.Sized(two, v)}
  +s0 = {Q0.seen(l, two, bs, v, zb, vw) : S.Control.is(v, 0, 0)}
  ((se, So.found(two, Gr.U(l), vs, v, bs, Ko.Start(l, two), 0, y, ((rm, sz), ((hf, Qv.reled(l, two, b, w, vs, fx)), (s0, {==}))), se, rn)), ((rm, sz), (s0, (hf, (b, (w, fx))))))

def Found(+h: L.Here, +x: Me.St, +u: Me.St) -> Data:
  Lane(L.Here.l(h), L.Here.two(h), C.St.vs(x), C.St.bs(x), Qs.At(L.Here.l(h), L.Here.two(h), C.St.bs(x)), C.St.bs(u))

def lane.bit(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +w: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +b0: Mm.Buffers, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ft: M.Fits(d, N.Prog.two(g), w, yb), +rn: {L.Does(L.Save.code(), Gr.U(l), Me.St{vs, bs}) == Some{Me.St{yv, yb}} : Mst()},
  +k: I.Works(L.Here{N.Turn{g, q, s, Me.Bit(r), e, w}, d, l, w0, most, a, j, b0}, Me.St{vs, bs})) -> Found(L.Here{N.Turn{g, q, s, Me.Bit(r), e, w}, d, l, w0, most, a, j, b0}, Me.St{vs, bs}, Me.St{yv, yb}):
  (_, (_, ((+kn, (+lo, (_, (+hf, (_, (_, (_, (_, (_, (_, (+so, _))))))))))), (_, _)))) = k
  +two = N.Prog.two(g)
  lane.vars(l, two, Bool.not(r), w, vs, bs, Me.St{yv, yb}, hl, Qs.room(d, two, w, yb, ft), hf, so, rn, El.vars.of(d, l, two, r, w, vs, bs, yv, yb, hl, rn, ft, (kn, lo)))

# LEMMA. x: the lane that works, and u what it saves
def lane(+h: L.Here, +x: Me.St, +u: Me.St, +hl: Gc.Le(1n+L.Here.l(h), 64n), +hr: {U32.is_lt(L.Turn.r(L.Here.t(h)), 2) == True{} : Bool}, +ft: M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(L.Here.t(h)), C.St.bs(u)), +rn: I.Saves(h, x, u), +k: I.Works(h, x)) -> Found(h, x, u):
  match h x u hl hr ft rn k:
    case L.Here{N.Turn{+g, +q, +s, +r, +e, +w}, +d, +l, +w0, +most, +a, +j, +b0} Me.St{+vs, +bs} Me.St{+yv, +yb} +hl +hr +ft +rn k:
      lane.bit(g, q, s, U32.is_eq(r, 1), e, w, d, l, w0, most, a, j, b0, vs, bs, yv, yb, hl, ft, rn,
        (%Equal.sym(U32, Me.Bit(U32.is_eq(r, 1)), r, Br.bit.of(r, hr)) : I.Works(L.Here{N.Turn{g, q, s, _, e, w}, d, l, w0, most, a, j, b0}, Me.St{vs, bs}); k))
