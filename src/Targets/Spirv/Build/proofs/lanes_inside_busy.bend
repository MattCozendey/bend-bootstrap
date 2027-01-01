# What the state says of a lane that works, from its variables
# ============================================================
#
# The state is of the buffers in which the lane has saved its words. The save writes the words 6 to 10 and six links (./lanes_save_keeps.bend), so the word 0, the word 17 and the parked place are as before it. LEMMA told: the
# first lane has the status 0, and it is Free of ./lanes_inside_find.bend. Any other lane has the word 17 at 1.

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
import ./lanes_inside_slice.bend as Is
import ./lanes_inside_find.bend as Fi
import ./lanes_inside_law.bend as I
import ./lanes_inside_stop.bend as St
import ./lanes_inside_rest.bend as Rs

def Vs() -> Data:
  List<&2, U32>

def Mst() -> Data:
  Maybe<&2, Me.St>

def Told(l: Nat, +two: Nat, +u: Mm.Buffers) -> Data:
  match l:
    case 0n:
      Gc.And(S.Control.is(u, 0, 0), Fi.Free(two, u))
    case 1n++i:
      Fi.Works(1n+i, two, u)

# The save
# --------

# LEMMA
def saved(+g: N.Prog, +l: Nat, +cs: S.Cells, +b: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +y: Me.St, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +g0: Et.Longs(N.Prog.two(g), bs), +rm: Le.Room(vs), +hf: Ef.Has(vs, G.Fail(), 0), +so: L.Sound(Gr.U(l), Me.St{vs, bs}), +fx: Ef.Fix(l, N.Prog.two(g), b, w, vs), +rn: {L.Does(L.Save.code(), Gr.U(l), Me.St{vs, bs}) == Some{y} : Mst()}) -> Sa.Keeps(Rs.Zones(g, l, cs, Nil{}), bs, C.St.bs(y)):
  +two = N.Prog.two(g)
  +sm = {Rd.small(two, ro) : Sw.Small(two)}
  +hb = {Qv.based(l, two, b, w, vs, fx) : Ef.Has(vs, G.Base(), Ln.Start(l, two))}
  +vb = {Qs.At(l, two, bs) : Mm.Buffers}
  +vw = {Qs.view(l, two, bs, hl, g0, sm) : S.View.of(bs, l, two, vb)}
  +zb = {Q0.before(l, two, vs, bs, rm, hb, so, Et.there(l, two, bs, 0n, hl, {==}, g0)) : Q0.Zero(l, two, bs)}
  +zs = {Rs.Zones(g, l, cs, Nil{}) : Zo.Zones()}
  Pl.keeps.from(zs, bs, bs, C.St.bs(y), Pl.from.none(zs, bs), Jk.one(l, two, zs, vs, bs, y, vb, Jk.saved(l, two, zs, hl, ro, Jk.step(g, l, cs, Nil{}, Nil{}, Nil{})), rm, Qs.sees(l, two, vs, bs, vb, sm, hb, vw), Qv.reled(l, two, b, w, vs, fx), rn, (hf, Q0.seen(l, two, bs, vb, zb, vw))))

# a link of the slice of l
def link(+g: N.Prog, +l: Nat, +cs: S.Cells, +bs: Mm.Buffers, +yb: Mm.Buffers, +i: U32, +x: U32, +hi: Gc.Le(1n+U32.to_nat(i), 128n), +n: Is.No(Zo.Zones.have(Wo.Rel(), Wo.At0(i))), +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +g1: Et.Longs(N.Prog.two(g), yb), +kp: Sa.Keeps(Rs.Zones(g, l, cs, Nil{}), bs, yb), h: N.Lane.link(bs, N.Prog.two(g), l, i, x)) -> N.Lane.link(yb, N.Prog.two(g), l, i, x):
  match h:
    case Tuple{+v, Tuple{+vw, +a}}:
      +two = N.Prog.two(g)
      +y = {Qs.At(l, two, yb) : Mm.Buffers}
      +yw = {Qs.view(l, two, yb, hl, g1, Rd.small(two, ro)) : S.View.of(yb, l, two, y)}
      (y, (yw, Is.links(g, l, cs, bs, yb, v, y, i, x, hi, n, ((hl, ro), (kp, (vw, yw))), a)))

# the word 0 of the first lane
def zero(+g: N.Prog, +cs: S.Cells, +bs: Mm.Buffers, +yb: Mm.Buffers, +k: Rs.Wrote(g, 0n, cs, Nil{}, bs, yb), h: Q0.Zero(0n, N.Prog.two(g), bs)) -> S.Control.is(yb, 0, 0):
  Rs.raw(g, cs, Nil{}, bs, yb, 0, 0, Is.low.no(0n, N.Prog.two(g), 0n, 0, {==}, {==}), k, h)

def free(+g: N.Prog, +cs: S.Cells, +bs: Mm.Buffers, +yb: Mm.Buffers, +k: Rs.Wrote(g, 0n, cs, Nil{}, bs, yb), h: Gc.Alt(S.Link.is(bs, N.Prog.two(g), G.At.park(), 0), S.Link.is(bs, N.Prog.two(g), 17, 1))) -> Fi.Free(N.Prog.two(g), yb):
  match h:
    case Inl{a}:
      Inl{Rs.link(g, cs, Nil{}, bs, yb, G.At.park(), 0, {==}, {==}, k, a)}
    case Inr{a}:
      Inr{Rs.link(g, cs, Nil{}, bs, yb, 17, 1, {==}, {==}, k, a)}

def told.of(l: Nat, +g: N.Prog, +cs: S.Cells, +b: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +y: Me.St, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +g0: Et.Longs(N.Prog.two(g), bs), +g1: Et.Longs(N.Prog.two(g), C.St.bs(y)), +rm: Le.Room(vs), +so: L.Sound(Gr.U(l), Me.St{vs, bs}), +fx: Ef.Fix(l, N.Prog.two(g), b, w, vs), +kp: Sa.Keeps(Rs.Zones(g, l, cs, Nil{}), bs, C.St.bs(y)),
  bu: L.Either.lane(l, Gc.Alt(S.Link.is(bs, N.Prog.two(g), G.At.park(), 0), S.Link.is(bs, N.Prog.two(g), 17, 1)), N.Lane.link(bs, N.Prog.two(g), l, 17, 1))) -> Told(l, N.Prog.two(g), C.St.bs(y)):
  match l hl so fx kp bu:
    case 0n +hl +so +fx +kp bu:
      +two = N.Prog.two(g)
      +k = {((hl, ro), kp) : Rs.Wrote(g, 0n, cs, Nil{}, bs, C.St.bs(y))}
      +hb = {Qv.based(0n, two, b, w, vs, fx) : Ef.Has(vs, G.Base(), Ln.Start(0n, two))}
      (zero(g, cs, bs, C.St.bs(y), k, Q0.before(0n, two, vs, bs, rm, hb, so, Et.there(0n, two, bs, 0n, hl, {==}, g0))), free(g, cs, bs, C.St.bs(y), k, bu))
    case 1n++i +hl _ _ +kp bu:
      link(g, 1n+i, cs, bs, C.St.bs(y), 17, 1, {==}, {==}, hl, ro, g1, kp, bu)

# The lane
# --------

def told.vars(+g: N.Prog, +l: Nat, +cs: S.Cells, +b: Bool, +w: Nat, +vs: Vs(), +bs: Mm.Buffers, +y: Me.St, +hl: Gc.Le(1n+l, 64n), +ro: Re.Room(N.Prog.two(g)), +g1: Et.Longs(N.Prog.two(g), C.St.bs(y)), +hf: Ef.Has(vs, G.Fail(), 0), +so: L.Sound(Gr.U(l), Me.St{vs, bs}), +rn: {L.Does(L.Save.code(), Gr.U(l), Me.St{vs, bs}) == Some{y} : Mst()},
  bu: L.Either.lane(l, Gc.Alt(S.Link.is(bs, N.Prog.two(g), G.At.park(), 0), S.Link.is(bs, N.Prog.two(g), 17, 1)), N.Lane.link(bs, N.Prog.two(g), l, 17, 1)), h: Gc.And(Len.Enough(vs), El.Vars(l, N.Prog.two(g), b, w, vs, bs))) -> Told(l, N.Prog.two(g), C.St.bs(y)):
  (_, (+rm, (+g0, (+fx, _)))) = h
  told.of(l, g, cs, b, w, vs, bs, y, hl, ro, g0, g1, rm, so, fx, saved(g, l, cs, b, w, vs, bs, y, hl, ro, g0, rm, hf, so, fx, rn), bu)

def told.bit(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: Bool, +e: U32, +w: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +b0: Mm.Buffers, +cs: S.Cells, +vs: Vs(), +bs: Mm.Buffers, +yv: Vs(), +yb: Mm.Buffers, +hl: Gc.Le(1n+l, 64n), +ft: M.Fits(d, N.Prog.two(g), w, yb), +rn: {L.Does(L.Save.code(), Gr.U(l), Me.St{vs, bs}) == Some{Me.St{yv, yb}} : Mst()},
  +k: I.Works(L.Here{N.Turn{g, q, s, Me.Bit(r), e, w}, d, l, w0, most, a, j, b0}, Me.St{vs, bs})) -> Told(l, N.Prog.two(g), yb):
  (_, (_, ((+kn, (+lo, (_, (+hf, (_, (_, (_, (_, (_, (_, (+so, _))))))))))), (_, +bu)))) = k
  +two = N.Prog.two(g)
  told.vars(g, l, cs, Bool.not(r), w, vs, bs, Me.St{yv, yb}, hl, Qs.room(d, two, w, yb, ft), Et.longs(d, two, w, yb, ft), hf, so, rn, bu, El.vars.of(d, l, two, r, w, vs, bs, yv, yb, hl, rn, ft, (kn, lo)))

# LEMMA. x: the lane that works, and u what it saves
def told(+h: L.Here, +cs: S.Cells, +x: Me.St, +u: Me.St, +hl: Gc.Le(1n+L.Here.l(h), 64n), +hr: {U32.is_lt(L.Turn.r(L.Here.t(h)), 2) == True{} : Bool}, +ft: M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(L.Here.t(h)), C.St.bs(u)), +rn: I.Saves(h, x, u), +k: I.Works(h, x)) -> Told(L.Here.l(h), L.Here.two(h), C.St.bs(u)):
  match h x u hl hr ft rn k:
    case L.Here{N.Turn{+g, +q, +s, +r, +e, +w}, +d, +l, +w0, +most, +a, +j, +b0} Me.St{+vs, +bs} Me.St{+yv, +yb} +hl +hr +ft +rn k:
      told.bit(g, q, s, U32.is_eq(r, 1), e, w, d, l, w0, most, a, j, b0, cs, vs, bs, yv, yb, hl, ft, rn,
        (%Equal.sym(U32, Me.Bit(U32.is_eq(r, 1)), r, Br.bit.of(r, hr)) : I.Works(L.Here{N.Turn{g, q, s, _, e, w}, d, l, w0, most, a, j, b0}, Me.St{vs, bs}); k))
