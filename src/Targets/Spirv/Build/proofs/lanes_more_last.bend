# The end of the first lane after Show is in the memory
# =====================================================
#
#   last    LEMMA: the first lane ends in the pages that it has
#   right   LEMMA: so Ends.right of ./lanes_rest.bend holds for the cells after Show

import Base
import Base
import ./lanes_shows_after.bend as Af
import ./lanes_shows_asked.bend as Ak
import ./lanes_apart.bend as Ap
import ./lanes_areas.bend as Ard
import ./lanes_behind_spaces.bend as Bsp
import ./lanes_shows_cells.bend as Ce
import ./lanes_due_places.bend as Dpl
import ../../Machine/group.bend as G
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/u32_group.bend as Gr
import ./lanes_holds.bend as H
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ./lanes_shows_lane.bend as Lax
import ./lanes_enter_step.bend as Les
import ./lanes_more_class.bend as Mcl
import ./lanes_more_call.bend as Mcx
import ./lanes_more_due.bend as Mdu
import ./lanes_more_first.bend as Mf
import ./lanes_make_grows.bend as Mgr
import ../../Model/shared/memory.bend as Mm
import ./lanes_make_numbers.bend as Mn
import ./lanes_more_places.bend as Mpx
import ./lanes_more_seen.bend as Mse
import ./lanes_more_space.bend as Msp
import ./lanes_now.bend as N
import ./lanes_note_areas.bend as Nar
import ./lanes_more_news.bend as Ne
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Compiler/Native/impl.bend as Nt
import ./lanes_pieces.bend as P
import ./lanes_shows_pages.bend as Pg
import ./lanes_show_room.bend as Rm
import ./lanes_rest_real.bend as Rr
import ./lanes_rest.bend as Rst
import ../../../../Compiler/Runtime/impl.bend as Rt
import ./lanes_state.bend as S
import ./lanes_show_code.bend as Scd
import ./lanes_show_space.bend as Ss
import ../../Machine/proofs/writes.bend as W
import ./lanes_watch.bend as Wa

def Vs() -> Data:
  List<&2, U32>

def Bs() -> Data:
  Mm.Buffers

def Mu() -> Data:
  Maybe<&2, U32>

# The end
# -------

def old.le(+en: Nat, +pu: Nat, +pa: Nat, +ep: {en == Mn.W(pu) : Nat}, +lp: Gc.Le(pu, pa)) -> Gc.Le(en, Mn.W(pa)):
  %Equal.sym(Nat, en, Mn.W(pu), ep) : Gc.Le(_, Mn.W(pa))
  Mgr.wider(pu, pa, lp)

def last.at(q: Bool, g: Bool, +b: Bool, +ne: Nat, +tp: Nat, +en: Nat, +np: Nat, +pu: Nat, +pa: Nat, +ep: {en == Mn.W(pu) : Nat}, +lp: Gc.Le(pu, pa), +us: Gc.Le(Ss.Used(b, q, g, ne, tp, pu, np), pa)) -> Gc.Le(Ss.End(b, q, g, ne, tp, en, np), Mn.W(pa)):
  match q g us:
    case True{} True{} us:
      Mgr.wider(Mn.Pages(Ss.Far(np, Ss.At(b, tp, ne))), pa, us)
    case True{} False{} _:
      old.le(en, pu, pa, ep, lp)
    case False{} _ _:
      old.le(en, pu, pa, ep, lp)

def last.of(+b: Bool, +q: Bool, +g: Bool, +t: Bool, +mb: Bool, +b3: Bool, +b0: Bool, +nd: U32, +sh: U32, +e: Nat, +lr: Nat, +tp: Nat, +en: Nat, +pu: Nat, +pa: Nat, +st: Nat, +lm: Nat, +np: Nat, +nb: U32, +nu: Rm.Nursery(nb, np), +nt: Mn.Near(tp), +nr: Mn.Near(e), +nn: Mn.Near(en), +ep: {en == Mn.W(pu) : Nat}, +lp: Gc.Le(pu, pa), +hpa: Gc.Le(pa, U32.to_nat(65535)),
  +an: Af.Answers(b, q, g, t, mb, b3, b0, 0, nd, sh, e, lr, tp, en, Gr.U(pa), st, lm, nb)) -> Gc.Le(Ss.End(b, q, g, e, tp, en, np), Mn.W(pa)):
  +o = Ss.At(b, tp, e)
  +hq = {K.p2.snd({U32.is_eq(S.Bytes(lr), S.Bytes(lm)) == b : Bool}, {Scd.Takes(0, Scd.Free(b, S.Bytes(e), S.Bytes(st)), S.Bytes(lm), S.Bytes(o), S.Bytes(en), nd, Gr.U(pa), nb) == q : Bool}, Af.in.room(b, q, g, t, mb, b3, b0, 0, nd, sh, e, lr, tp, en, Gr.U(pa), st, lm, nb, an)) : {Scd.Takes(0, Scd.Free(b, S.Bytes(e), S.Bytes(st)), S.Bytes(lm), S.Bytes(o), S.Bytes(en), nd, Gr.U(pa), nb) == q : Bool}}
  +no = {Lax.near.at(b, tp, e, nt, nr) : Mn.Near(o)}
  last.at(q, g, b, e, tp, en, np, pu, pa, ep, lp, Pg.used(q, g, b, 0, Scd.Free(b, S.Bytes(e), S.Bytes(st)), S.Bytes(lm), e, tp, S.Bytes(en), nd, pa, pu, nb, np, nu, no, hpa, lp, {==}, hq))

def last.own(+two: Nat, +vs: Vs(), +v: Bs(), +u: Bs(), +ne: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +pu: Nat, +pa: Nat, +em: {Mdu.M(vs) == 0 : U32}, +r: Mse.Regs(v, start, lim, Ne.Base(bb), hp, lr, tp, en), +yes: {Ak.Room(two, vs, v) == True{} : Bool}, +so: Mcl.Some(two, vs, v), +nu: Mcx.Nums(Ak.Limit(v), ne, start, lim, Ne.Base(bb), old, hp, lr, fr, tp, en), h: Mse.Pu(u, v, en, pu, pa)) ->
  Gc.Le(Ss.End(Ak.Limit(v), Mdu.Q(two, vs, v, S.Bytes(ne)), Mdu.Gq(two, vs, v, S.Bytes(ne)), ne, tp, en, Mcl.Np(two, vs, v)), Mn.W(pa)):
  ((_, ((+nne, _), (+ntp, +nen))), _) = nu
  ((+ep, (+lp, (+hpa, _))), (_, +e34)) = h
  +sa = {Mcx.says(two, vs, v, 0, Gr.U(pa), ne, start, lim, Ne.Base(bb), hp, lr, tp, en, em, e34, r, yes) : Mcx.Says(two, vs, v, 0, Gr.U(pa), ne, start, lim, hp, lr, tp, en)}
  +an = {Wa.fst(Mcx.Ans(two, vs, v, 0, Gr.U(pa), ne, lr, start, lim, tp, en), Mcx.Rm1(two, vs, v, 0, Gr.U(pa), S.Bytes(hp), S.Bytes(start), S.Bytes(lim), S.Bytes(tp), S.Bytes(en)), sa) : Mcx.Ans(two, vs, v, 0, Gr.U(pa), ne, lr, start, lim, tp, en)}
  last.of(Ak.Limit(v), Mdu.Q(two, vs, v, S.Bytes(ne)), Mdu.Gq(two, vs, v, S.Bytes(ne)), Mdu.Tq(two, vs, v, S.Bytes(ne)), Mdu.Far.me(vs), Mdu.B3(two, v), Mdu.B0(two, v), Ak.Link(two, v, G.At.need()), Ak.Link(two, v, G.At.short()), ne, lr, tp, en, pu, pa, start, lim, Mcl.Np(two, vs, v), Mdu.Nb(two, vs, v), Mcl.nursery(two, vs, v, so), ntp, nne, nen, ep, lp, hpa, an)

# LEMMA. The first lane has the pages pa
def Most(+u: Bs(), +e: Nat) -> Data:
  Hp.Ex(Nat, pa => Gc.And(Gc.And(Dpl.Small(pa), Wa.Pages(u, pa)), Gc.Le(e, Mn.W(pa))))

def small(+pa: Nat, +h: Gc.Le(pa, U32.to_nat(65535))) -> Dpl.Small(pa):
  K.le.lt(pa, Nm.n65536(), K.le.trans(1n+pa, 1n+U32.to_nat(65535), Nm.n65536(), h, {==}))

def most.pu(+u: Bs(), +v: Bs(), +en: Nat, +pu: Nat, +pa: Nat, h: Mse.Pu(u, v, en, pu, pa)) -> Gc.And({en == Mn.W(pu) : Nat}, Gc.And(Dpl.Small(pa), Wa.Pages(u, pa))):
  ((+e, (_, (+hpa, +hs))), _) = h
  (e, (small(pa, hpa), hs))

def most.of(+two: Nat, +vs: Vs(), +v: Bs(), +u: Bs(), +ne: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +pu: Nat, +pa: Nat, +em: {Mdu.M(vs) == 0 : U32}, +r: Mse.Regs(v, start, lim, Ne.Base(bb), hp, lr, tp, en), +yes: {Ak.Room(two, vs, v) == True{} : Bool}, +so: Mcl.Some(two, vs, v), +nu: Mcx.Nums(Ak.Limit(v), ne, start, lim, Ne.Base(bb), old, hp, lr, fr, tp, en), +h: Mse.Pu(u, v, en, pu, pa)) ->
  Most(u, Ss.End(Ak.Limit(v), Mdu.Q(two, vs, v, S.Bytes(ne)), Mdu.Gq(two, vs, v, S.Bytes(ne)), ne, tp, en, Mcl.Np(two, vs, v))):
  (pa, (Wa.snd({en == Mn.W(pu) : Nat}, Gc.And(Dpl.Small(pa), Wa.Pages(u, pa)), most.pu(u, v, en, pu, pa, h)), last.own(two, vs, v, u, ne, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, pu, pa, em, r, yes, so, nu, h)))

def most(+two: Nat, +vs: Vs(), +v: Bs(), +u: Bs(), +ne: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +em: {Mdu.M(vs) == 0 : U32}, +r: Mse.Regs(v, start, lim, Ne.Base(bb), hp, lr, tp, en), +yes: {Ak.Room(two, vs, v) == True{} : Bool}, +so: Mcl.Some(two, vs, v), +nu: Mcx.Nums(Ak.Limit(v), ne, start, lim, Ne.Base(bb), old, hp, lr, fr, tp, en), h: Mse.End(0n, u, v, en)) ->
  Most(u, Ss.End(Ak.Limit(v), Mdu.Q(two, vs, v, S.Bytes(ne)), Mdu.Gq(two, vs, v, S.Bytes(ne)), ne, tp, en, Mcl.Np(two, vs, v))):
  (+pu, (+pa, +k)) = h
  most.of(two, vs, v, u, ne, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, pu, pa, em, r, yes, so, nu, k)

# The places
# ----------

def start.four(+start: Nat, +old: Nat, +start2: Nat, +a: Gc.Le(4n, start), +b: Gc.Le(4n, old), h: Gc.Alt(Gc.Le(start, start2), Gc.Le(old, start2))) -> Gc.Le(4n, start2):
  match h:
    case Inl{l}:
      K.le.trans(4n, start, start2, a, l)
    case Inr{l}:
      K.le.trans(4n, old, start2, b, l)

def later(+y: Rt.Layout, s: S.Space, s2: S.Space, h: Mf.Later(s, s2), r: N.Places.real(S.Space.spans(y, s))) -> N.Places.real(S.Space.spans(y, s2)):
  match s s2 h r:
    case S.Space{+start, +lim, +base, +old, _, _} S.Space{+start2, +lim2, +base2, +old2, _, _} Tuple{Tuple{a, +ol}, Tuple{_, +eb}} Tuple{+w, Tuple{+x, Tuple{+z, _}}}:
      ((%Equal.sym(Nat, base2, base, eb) : Gc.Le(4n, Nat.sub(_, S.Watch.words())); w), (start.four(start, old, start2, x, z, a), (K.le.trans(4n, old, old2, z, ol), Unit{})))

def order(+y: Rt.Layout, s: S.Space, h: Les.Order(y, s)) -> Rr.Order(y, s):
  match s h:
    case S.Space{_, _, _, _, _, _} h:
      h

def Mine(l: Nat, +u: Bs(), +e: Nat) -> Data:
  match l:
    case 0n:
      Most(u, e)
    case 1n+_:
      Unit

def mine(l: Nat, +two: Nat, +vs: Vs(), +v: Bs(), +u: Bs(), +ne: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +em: {Mdu.M(vs) == Gr.U(l) : U32}, +r: Mse.Regs(v, start, lim, Ne.Base(bb), hp, lr, tp, en), +yes: {Ak.Room(two, vs, v) == True{} : Bool}, +so: Mcl.Some(two, vs, v), +nu: Mcx.Nums(Ak.Limit(v), ne, start, lim, Ne.Base(bb), old, hp, lr, fr, tp, en), h: Mse.End(l, u, v, en)) ->
  Mine(l, u, Ss.End(Ak.Limit(v), Mdu.Q(two, vs, v, S.Bytes(ne)), Mdu.Gq(two, vs, v, S.Bytes(ne)), ne, tp, en, Mcl.Np(two, vs, v))):
  match l em h:
    case 0n +em h:
      most(two, vs, v, u, ne, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, em, r, yes, so, nu, h)
    case 1n+_ _ _:
      Unit{}

def own.real(+y: Rt.Layout, +u: Bs(), +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +s: S.Space, +of: Ap.Of(ss, l, s), +re: N.Cells.real(y, u, S.Cells{m0, shown, notes, ss})) -> N.Places.real(S.Space.spans(y, s)):
  Ard.real.of(ss, y, l, s, of, Nar.first(notes, S.Spaces.spans(ss, y), Nar.first(shown, Ap.app(notes, S.Spaces.spans(ss, y)), Msp.real.places(y, u, m0, shown, notes, ss, re))))

def first.in(+y: Rt.Layout, +ss: List<&2, S.Lane>, +s2: S.Space, +pa: Nat, +fit: S.Space.fit(y, s2), +od: Les.Order(y, s2), +r: N.Places.real(S.Space.spans(y, s2)), +e: Gc.Le(Ap.Space.end(s2), Mn.W(pa))) -> Ap.Within(Rst.Own.spans(P.Lanes.put(ss, 0n, s2), 0n, y), 0n, Dpl.Total(pa)):
  %Equal.sym(H.Spots(), Rst.Own.spans(P.Lanes.put(ss, 0n, s2), 0n, y), Ap.app(S.Space.spans(y, s2), Nil{}), Les.own(P.Lanes.put(ss, 0n, s2), y, 0n, s2, Ce.put.of(ss, 0n, s2))) : Ap.Within(_, 0n, Dpl.Total(pa))
  Rr.within.app(S.Space.spans(y, s2), Nil{}, 0n, Dpl.Total(pa), (%Dpl.total(pa) : Ap.Within(S.Space.spans(y, s2), 0n, _); Rr.one.within(y, s2, Mn.W(pa), Rr.start.le(y, s2, fit), Rr.old.le(y, s2, fit), order(y, s2, od), e, r)), Unit{})

# LEMMA. u: the state before the turn, u0: the one in which the lane read its pages
def right(l: Nat, +g: N.Prog, +m0: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +m1: H.Mem(), +shown1: H.Spots(), +notes1: H.Spots(), +s: S.Space, +s2: S.Space, +u: Bs(), +u0: Bs(), +w: Bs(),
  +of: Ap.Of(ss, l, s), +fit: S.Space.fit(N.Prog.layout(g), s2), +od: Les.Order(N.Prog.layout(g), s2), +ri: Mpx.Right(l, N.Prog.layout(g), s, s2), +re: N.Cells.real(N.Prog.layout(g), u, S.Cells{m0, shown, notes, ss}), +sz: {W.Size(w, 1) == W.Size(u0, 1) : Mu()}, mo: Mine(l, u0, Ap.Space.end(s2))) -> Rst.Ends.right(l, g, S.Cells{m1, shown1, notes1, P.Lanes.put(ss, l, s2)}, w):
  match l of ri mo:
    case 0n +of +ri Tuple{+pa, Tuple{Tuple{+sm, +pg}, +le}}:
      +y = N.Prog.layout(g)
      Bsp.sized(Rst.Own.spans(P.Lanes.put(ss, 0n, s2), 0n, y), w, pa, sm, Equal.trans(Mu(), W.Size(w, 1), W.Size(u0, 1), Some{U32.mul(U32.from_nat(pa), 16384)}, sz, pg), first.in(y, ss, s2, pa, fit, od, later(y, s, s2, ri, own.real(y, u, m0, shown, notes, ss, 0n, s, of, re)), le))
    case 1n+_ _ _ _:
      Unit{}
