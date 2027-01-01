# The pages of a lane after Show
# ==============================
#
#   page   LEMMA: the end of the lane after Show is an end of whole pages, as Spaces.pages of ./lanes_now.bend asks it

import Base
import Base
import ./lanes_shows_after.bend as Af
import ./lanes_shows_asked.bend as Ak
import ./lanes_shows_free.bend as Fe
import ../../Link/proofs/frames.bend as Fm
import ../../Machine/group.bend as G
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/u32_group.bend as Gr
import ./lanes_holds.bend as H
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ./lanes_shows_lane.bend as Lax
import ./lanes_more_class.bend as Mcl
import ./lanes_more_call.bend as Mcx
import ./lanes_more_due.bend as Mdu
import ./lanes_make_grows.bend as Mgr
import ../../Model/shared/memory.bend as Mm
import ./lanes_make_numbers.bend as Mn
import ./lanes_more_seen.bend as Mse
import ./lanes_now.bend as N
import ./lanes_more_news.bend as Ne
import ../../../../Compiler/Native/impl.bend as Nt
import ./lanes_shows_pages.bend as Pg
import ./lanes_show_room.bend as Rm
import ../../../../Compiler/Runtime/impl.bend as Rt
import ./lanes_state.bend as S
import ./lanes_show_code.bend as Scd
import ./lanes_show_space.bend as Ss
import ./lanes_watch.bend as Wa

def Vs() -> Data:
  List<&2, U32>

def Bs() -> Data:
  Mm.Buffers

# what Spaces.pages says of one lane
def Page(+y: Rt.Layout, +e: Nat) -> Data:
  Hp.Ex(Nat, p => Gc.And({e == Nat.mul(p, N.Page.words()) : Nat}, Gc.And(Gc.Le(Rt.Layout.pages(y), p), Gc.Le(p, N.Pages.most()))))

def most(+p: Nat, +pa: Nat, +h: Gc.Le(p, pa), +k: Gc.Le(pa, U32.to_nat(65535))) -> Gc.Le(p, N.Pages.most()):
  K.le.trans(p, U32.to_nat(65535), N.Pages.most(), K.le.trans(p, pa, U32.to_nat(65535), h, k), {==})

def same.not(-G: Type, +x: Nat, +h: Gc.Le(1n+x, x)) -> G:
  K.ft(G, Equal.trans(Bool, True{}, Nat.is_eq(x, x), False{}, Equal.sym(Bool, Nat.is_eq(x, x), True{}, K.eq.refl(x)), K.lt.ne(x, x, K.le.lt(x, x, h))))

# fewer words are in fewer pages
def less(c: Bool, +a: Nat, +b: Nat, +e: {Nat.is_lt(b, a) == c : Bool}, +h: Gc.Le(1n+Mn.W(a), Mn.W(b))) -> Gc.Le(a, b):
  match c:
    case True{}:
      same.not(Gc.Le(a, b), Mn.W(a), K.le.trans(1n+Mn.W(a), Mn.W(b), Mn.W(a), h, Mgr.wider(b, a, K.lt.weak(b, a, e))))
    case False{}:
      K.lt.not(b, a, e)

def far.pages(+p0: Nat, +f: Nat, +h: Gc.Le(1n+Mn.W(p0), f)) -> Gc.Le(p0, Mn.Pages(f)):
  +t = {(%Equal.sym(Nat, Mn.W(Mn.Pages(f)), Mn.T(13n, Mn.Pages(f)), Fm.mul.times2(13n, Mn.Pages(f))) : Gc.Le(f, _); Mn.behind(f)) : Gc.Le(f, Mn.W(Mn.Pages(f)))}
  less(Nat.is_lt(Mn.Pages(f), p0), p0, Mn.Pages(f), {==}, K.le.trans(1n+Mn.W(p0), f, Mn.W(Mn.Pages(f)), h, t))

def first.of(q: Bool, g: Bool, +y: Rt.Layout, +b: Bool, +ne: Nat, +tp: Nat, +en: Nat, +np: Nat, +pu: Nat, +pa: Nat, +ep: {en == Mn.W(pu) : Nat}, +ha: Gc.Le(pa, U32.to_nat(65535)), +us: Gc.Le(Ss.Used(b, q, g, ne, tp, pu, np), pa), +nn: Mn.Near(en), nf: Ss.Need(q, Ss.Far(np, Ss.At(b, tp, ne))), +lg: {U32.is_lt(S.Bytes(en), S.Bytes(Ss.Far(np, Ss.At(b, tp, ne)))) == g : Bool}, +h: Page(y, en)) -> Page(y, Ss.End(b, q, g, ne, tp, en, np)):
  match q g nf h:
    case True{} True{} nf Tuple{+p0, Tuple{+e0, Tuple{+lo, _}}}:
      +f = Ss.Far(np, Ss.At(b, tp, ne))
      (Mn.Pages(f), ({==}, (K.le.trans(Rt.Layout.pages(y), p0, Mn.Pages(f), lo, far.pages(p0, f, (%e0 : Gc.Le(1n+_, f); K.lt.le(en, f, Rm.bytes.lt(en, f, nn, nf, True{}, lg))))), most(Mn.Pages(f), pa, us, ha))))
    case True{} False{} _ h:
      h
    case False{} _ _ h:
      h

def own.of(+b: Bool, +q: Bool, +g: Bool, +t: Bool, +mb: Bool, +b3: Bool, +b0: Bool, +nd: U32, +sh: U32, +y: Rt.Layout, +e: Nat, +lr: Nat, +tp: Nat, +en: Nat, +pu: Nat, +pa: Nat, +st: Nat, +lm: Nat, +np: Nat, +nb: U32, +nu: Rm.Nursery(nb, np), +nt: Mn.Near(tp), +nr: Mn.Near(e), +nn: Mn.Near(en), +ep: {en == Mn.W(pu) : Nat}, +lp: Gc.Le(pu, pa), +hpa: Gc.Le(pa, U32.to_nat(65535)),
  +an: Af.Answers(b, q, g, t, mb, b3, b0, 0, nd, sh, e, lr, tp, en, Gr.U(pa), st, lm, nb), +h: Page(y, en)) -> Page(y, Ss.End(b, q, g, e, tp, en, np)):
  +o = Ss.At(b, tp, e)
  +hq = {K.p2.snd({U32.is_eq(S.Bytes(lr), S.Bytes(lm)) == b : Bool}, {Scd.Takes(0, Scd.Free(b, S.Bytes(e), S.Bytes(st)), S.Bytes(lm), S.Bytes(o), S.Bytes(en), nd, Gr.U(pa), nb) == q : Bool}, Af.in.room(b, q, g, t, mb, b3, b0, 0, nd, sh, e, lr, tp, en, Gr.U(pa), st, lm, nb, an)) : {Scd.Takes(0, Scd.Free(b, S.Bytes(e), S.Bytes(st)), S.Bytes(lm), S.Bytes(o), S.Bytes(en), nd, Gr.U(pa), nb) == q : Bool}}
  +no = {Lax.near.at(b, tp, e, nt, nr) : Mn.Near(o)}
  first.of(q, g, y, b, e, tp, en, np, pu, pa, ep, hpa, Pg.used(q, g, b, 0, Scd.Free(b, S.Bytes(e), S.Bytes(st)), S.Bytes(lm), e, tp, S.Bytes(en), nd, pa, pu, nb, np, nu, no, hpa, lp, {==}, hq), nn,
    Lax.far.first(q, 0, Scd.Free(b, S.Bytes(e), S.Bytes(st)), S.Bytes(lm), o, S.Bytes(en), nd, pa, nb, np, nu, no, hpa, {==}, hq), Lax.longer(b, q, g, t, mb, b3, b0, 0, nd, sh, e, lr, tp, en, Gr.U(pa), st, lm, nb, np, nu, an), h)

def own(+two: Nat, +vs: Vs(), +v: Bs(), +u: Bs(), +y: Rt.Layout, +ne: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +pu: Nat, +pa: Nat, +em: {Mdu.M(vs) == 0 : U32}, +r: Mse.Regs(v, start, lim, Ne.Base(bb), hp, lr, tp, en), +yes: {Ak.Room(two, vs, v) == True{} : Bool}, +so: Mcl.Some(two, vs, v), +nu: Mcx.Nums(Ak.Limit(v), ne, start, lim, Ne.Base(bb), old, hp, lr, fr, tp, en), h: Mse.Pu(u, v, en, pu, pa), +pg: Page(y, en)) ->
  Page(y, Ss.End(Ak.Limit(v), Mdu.Q(two, vs, v, S.Bytes(ne)), Mdu.Gq(two, vs, v, S.Bytes(ne)), ne, tp, en, Mcl.Np(two, vs, v))):
  ((_, ((+nne, _), (+ntp, +nen))), _) = nu
  ((+ep, (+lp, (+hpa, _))), (_, +e34)) = h
  +sa = {Mcx.says(two, vs, v, 0, Gr.U(pa), ne, start, lim, Ne.Base(bb), hp, lr, tp, en, em, e34, r, yes) : Mcx.Says(two, vs, v, 0, Gr.U(pa), ne, start, lim, hp, lr, tp, en)}
  +an = {Wa.fst(Mcx.Ans(two, vs, v, 0, Gr.U(pa), ne, lr, start, lim, tp, en), Mcx.Rm1(two, vs, v, 0, Gr.U(pa), S.Bytes(hp), S.Bytes(start), S.Bytes(lim), S.Bytes(tp), S.Bytes(en)), sa) : Mcx.Ans(two, vs, v, 0, Gr.U(pa), ne, lr, start, lim, tp, en)}
  own.of(Ak.Limit(v), Mdu.Q(two, vs, v, S.Bytes(ne)), Mdu.Gq(two, vs, v, S.Bytes(ne)), Mdu.Tq(two, vs, v, S.Bytes(ne)), Mdu.Far.me(vs), Mdu.B3(two, v), Mdu.B0(two, v), Ak.Link(two, v, G.At.need()), Ak.Link(two, v, G.At.short()), y, ne, lr, tp, en, pu, pa, start, lim, Mcl.Np(two, vs, v), Mdu.Nb(two, vs, v), Mcl.nursery(two, vs, v, so), ntp, nne, nen, ep, lp, hpa, an, pg)

def other.of(q: Bool, g: Bool, +y: Rt.Layout, +i: Nat, +b: Bool, +ne: Nat, +tp: Nat, +en: Nat, +np: Nat, f: Fe.Fits(q, g, 1n+i, Ss.At(b, tp, ne), en, np), +h: Page(y, en)) -> Page(y, Ss.End(b, q, g, ne, tp, en, np)):
  match q g f:
    case True{} True{} Tuple{e, _}:
      K.ft(Page(y, Ss.End(b, True{}, True{}, ne, tp, en, np)), e)
    case True{} False{} _:
      h
    case False{} _ _:
      h

# LEMMA
def page(l: Nat, +two: Nat, +vs: Vs(), +v: Bs(), +u: Bs(), +y: Rt.Layout, +ne: Nat, +start: Nat, +lim: Nat, +bb: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +em: {Mdu.M(vs) == Gr.U(l) : U32}, +r: Mse.Regs(v, start, lim, Ne.Base(bb), hp, lr, tp, en), +yes: {Ak.Room(two, vs, v) == True{} : Bool}, +so: Mcl.Some(two, vs, v), +nu: Mcx.Nums(Ak.Limit(v), ne, start, lim, Ne.Base(bb), old, hp, lr, fr, tp, en), h: Mse.End(l, u, v, en), f: Fe.Fits(Mdu.Q(two, vs, v, S.Bytes(ne)), Mdu.Gq(two, vs, v, S.Bytes(ne)), l, Ss.At(Ak.Limit(v), tp, ne), en, Mcl.Np(two, vs, v)), +pg: Page(y, en)) ->
  Page(y, Ss.End(Ak.Limit(v), Mdu.Q(two, vs, v, S.Bytes(ne)), Mdu.Gq(two, vs, v, S.Bytes(ne)), ne, tp, en, Mcl.Np(two, vs, v))):
  match l h f:
    case 0n Tuple{+pu, Tuple{+pa, +h}} _:
      own(two, vs, v, u, y, ne, start, lim, bb, old, hp, lr, fr, to, tp, full, en, next, new, olds, pu, pa, em, r, yes, so, nu, h, pg)
    case 1n++i _ f:
      other.of(Mdu.Q(two, vs, v, S.Bytes(ne)), Mdu.Gq(two, vs, v, S.Bytes(ne)), y, i, Ak.Limit(v), ne, tp, en, Mcl.Np(two, vs, v), f, pg)
