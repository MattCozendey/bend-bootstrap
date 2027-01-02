# collector: the law ensure
# =========================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ../../../Shared/proofs/lin.bend as L
import ./gc_mem.bend as M
import ./gc_sim.bend as Se
import ./gc_fits.bend as Ft
import ./gc_ensure.bend as En
import ./gc_reach.bend as Re
import ./gc_room.bend as Rm
import ./gc_funs.bend as Fu
import ./gc_major.bend as Mj
import ./gc_steps.bend as St
import ./gc_collect.bend as Cl
import ./gc_tidy.bend as Ti

# The invariant with a larger memory
# ----------------------------------

def fit.ended(+y: Rt.Layout, r: Sp.Regs, -new: List<&2, Sp.Spot>, -old: List<&2, Sp.Spot>, +end: Nat, up: Sp.Le(Sp.Regs.end(r), end), h: Sp.Regs.fit(y, r, new, old)) -> Sp.Regs.fit(y, Hp.Regs.ended(r, end), new, old):
  match r up h:
    case Sp.Regs{_, _, _, _, +top, _, +en, _} u Inl{Tuple{a, Tuple{b, Tuple{c, Tuple{d, e}}}}}:
      Inl{(a, (b, (c, (d, K.le.trans(top, en, end, e, u)))))}
    case Sp.Regs{_, +lim, _, _, _, _, +en, _} u Inr{Tuple{a, Tuple{b, Tuple{c, Tuple{d, e}}}}}:
      Inr{(a, (b, (c, (d, K.le.trans(Nat.add(Rt.Layout.spare(y), lim), en, end, e, u)))))}

def bounds.ended(+y: Rt.Layout, lq: Sp.Lim, r: Sp.Regs, +end: Nat, +up: Sp.Le(Sp.Regs.end(r), end), h: Sp.Lim.bounds(y, lq, r)) -> Sp.Lim.bounds(y, lq, Hp.Regs.ended(r, end)):
  match lq r up h:
    case Sp.Lim.none{} Sp.Regs{_, _, _, _, _, _, _, _} _ _:
      Unit{}
    case Sp.Lim.most{_, _} Sp.Regs{_, _, _, _, _, _, _, _} _ Tuple{f, Inl{b}}:
      (f, Inl{b})
    case Sp.Lim.most{_, _} Sp.Regs{_, +lim, _, _, +top, _, +en, _} +u Tuple{f, Inr{Tuple{a, b}}}:
      (f, Inr{(Rm.ready.le(y, top, top, en, end, a, K.le.refl(top), u), Rm.ready.le(y, lim, lim, en, end, b, K.le.refl(lim), u))})

def live.engine(+y: Rt.Layout, +lq: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, live: Hp.Live(y, lq, max, r, g, new, old)) -> En.Engine(g):
  ((_, (_, (_, (le, most)))), _) = live
  En.engine.of(g, (le, Ft.upto.le(Hp.Eng.max(g), Sp.Pages.most(), most)))

def live.pages(+y: Rt.Layout, +lq: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, live: Hp.Live(y, lq, max, r, g, new, old)) -> {Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}:
  ((_, (_, (pg, _))), _) = live
  pg

def live.fits(+y: Rt.Layout, +lq: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, live: Hp.Live(y, lq, max, r, g, new, old)) -> Sp.Lim.fits(y, lq, Hp.State.of(Nil{}, r, g), r):
  (_, (f, _)) = live
  f

def live.max(+y: Rt.Layout, +lq: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, live: Hp.Live(y, lq, max, r, g, new, old)) -> {Hp.Eng.max(g) == max : Nat}:
  (_, (_, e)) = live
  e

def roomy.of(+y: Rt.Layout, lq: Sp.Lim, +g: Hp.Eng, +max: Nat, +e: Nat, grants: Sp.Lim.grants(y, lq, Hp.Eng.max(g), Hp.Eng.oks(g)), em: {Hp.Eng.max(g) == max : Nat},
  room: Sp.Alt({Hp.Lim.is_none(lq) == True{} : Bool}, Sp.Le(Nat.add(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), e), Nat.mul(max, Nt.Page.words())))) -> Re.Roomy(y, lq, g, e):
  match lq grants em room:
    case Sp.Lim.none{} _ _ _:
      Unit{}
    case Sp.Lim.most{_, _} _ _ Inl{no}:
      K.ff(Re.Roomy(y, lq, g, e), no)
    case Sp.Lim.most{_, _} Tuple{nil, _} em0 Inr{le}:
      Inr{(nil, (%Equal.sym(Nat, Hp.Eng.max(g), max, em0) : Sp.Le(Nat.add(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), e), Nat.mul(_, Nt.Page.words())); le : Sp.Le(Nat.add(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), e), Nat.mul(Hp.Eng.max(g), Nt.Page.words()))))}

# only a run whose memory is not known can end for want of it
def reached(+y: Rt.Layout, lq: Sp.Lim, +g: Hp.Eng, +h: Hp.Eng, +e: Nat, +end: Nat, +ok: Bool, pg: {end == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, gr: En.Grown(g, h), room: Re.Roomy(y, lq, g, e),
  a: En.Reached(y, e, end, ok, g, h)) -> Sp.Alt(Sp.And({ok == True{} : Bool}, Sp.Le(e, end)), Sp.And({ok == False{} : Bool}, {Hp.Lim.is_none(lq) == True{} : Bool})):
  match lq room a:
    case _ _ Inl{_}:
      a
    case Sp.Lim.none{} _ Inr{Tuple{b, _}}:
      Inr{(b, {==})}
    case Sp.Lim.most{_, _} Inl{there} Inr{Tuple{_, Tuple{lt, _}}}:
      Se.no.both(Sp.Alt(Sp.And({ok == True{} : Bool}, Sp.Le(e, end)), Sp.And({ok == False{} : Bool}, {False{} == True{} : Bool})), end, e, lt, K.le.trans(e, Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), end, there, Re.grown.end(g, h, end, pg, gr)))
    case Sp.Lim.most{_, _} Inr{Tuple{nil, rm}} Inr{Tuple{_, Tuple{lt, why}}}:
      Re.stop.no(Sp.Alt(Sp.And({ok == True{} : Bool}, Sp.Le(e, end)), Sp.And({ok == False{} : Bool}, {False{} == True{} : Bool})), y, g, h, e, end, pg, lt, nil, rm, why)

def grows.of(+y: Rt.Layout, +lq: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: Hp.Live(y, lq, max, r, g, new, old), +e: Nat, +fs: List<&2, Nt.Fun>, +room: Re.Roomy(y, lq, g, e),
  s: En.Ensured(y, 2n+max, e, m, r, g, fs)) ->
  &h: Hp.Eng -> &ok: Bool -> &end: Nat -> Sp.And(Hp.Live(y, lq, max, Hp.Regs.ended(r, end), h, new, old), Sp.Alt(Sp.And({ok == True{} : Bool}, Sp.Le(e, end)), Sp.And({ok == False{} : Bool}, {Hp.Lim.is_none(lq) == True{} : Bool}))) &
    (@+p: Nat -> Sp.Runs(p, max, Sp.Fn.run(1n+p, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{e}], Hp.State.of(m, r, g), fs),
      Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Hp.State.of(m, Hp.Regs.ended(r, end), h)})):
  (+h, (+end, (+ok, (+run, (+pg, (+gr, (+up, alt))))))) = s
  (h, (ok, (end, (({\{Tuple: \{Tuple: _ => \{Tuple: fit => \{Tuple: _ => \{Tuple: le => most => \{Tuple: \{Tuple: gs => bs => em => (({==}, (fit.ended(y, r, new, old, end, up, fit), (Equal.trans(Nat, Sp.Regs.end(Hp.Regs.ended(r, end)), end, Nat.mul(Hp.Eng.pages(h), Nt.Page.words()), En.ended.end(r, end), pg), {\{Tuple: e2 => \{Tuple: _ => \{Tuple: le2 => _ => (le2, (%Equal.sym(Nat, Hp.Eng.max(h), Hp.Eng.max(g), e2) : Sp.Upto(_, Sp.Pages.most()); most : Sp.Upto(Hp.Eng.max(h), Sp.Pages.most()))); \{}}; \{}}; \{}} : @gr2: En.Grown(g, h) -> Sp.And(Sp.Le(Hp.Eng.pages(h), Hp.Eng.max(h)), Sp.Upto(Hp.Eng.max(h), Sp.Pages.most()))}(gr)))), ((Cl.grants.later(y, lq, g, h, gr, gs), bounds.ended(y, lq, r, end, up, bs)), Equal.trans(Nat, Hp.Eng.max(h), Hp.Eng.max(g), max, Re.max.later(g, h, gr), em))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @+live2: Hp.Live(y, lq, max, r, g, new, old) -> Hp.Live(y, lq, max, Hp.Regs.ended(r, end), h, new, old)}(live), reached(y, lq, g, h, e, end, ok, pg, gr, room, alt)),
    +p => {\{Inl: +w1675 => Inl{w1675}; \{Inr: \{Tuple: x => lt => Inr{(x, K.lt.le.lt(1n+p, 2n+max, 1n+Sp.Steps(max), lt, L.le([max, Nat.mul(max, Nt.Page.words()), Nat.double(Nat.mul(max, Nt.Page.words())), Nat.double(Nat.double(Nat.mul(max, Nt.Page.words())))], [L.F{L.V{0n}, L.V{1n}}, L.F{L.V{1n}, L.V{2n}}, L.F{L.V{2n}, L.V{3n}}], L.P{L.C{2n}, L.V{0n}}, L.P{L.C{1n}, L.P{L.C{64n}, L.V{3n}}}, (Rm.le.times(max, Nt.Page.words(), {==}), (Ti.double.le(Nat.mul(max, Nt.Page.words())), (Ti.double.le(Nat.double(Nat.mul(max, Nt.Page.words()))), {==}))))))}; \{}}; \{}}} : @h2: St.Later(1n+p, 2n+max, En.Ensure(1n+p, e, m, r, g, fs), Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Hp.State.of(m, Hp.Regs.ended(r, end), h)}) -> Sp.Runs(p, max, En.Ensure(1n+p, e, m, r, g, fs), Nt.Res.ret{Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Hp.State.of(m, Hp.Regs.ended(r, end), h)})}(St.later(1n+p, 2n+max, Nt.Fn.rt{Rt.Rt.ensure()}, [Nt.Wd.adr{e}], Hp.State.of(m, r, g), fs, Bool.pick(Nt.Wd, ok, Nt.Wd.num{0n}, Nt.Wd.none{}), Hp.State.of(m, Hp.Regs.ended(r, end), h), run))))))

def ensured(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +fs: List<&2, Nt.Fun>, +linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs), +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, g: Hp.Eng, +max: Nat, +em: {Hp.Eng.max(g) == max : Nat}, +ok: En.Engine(g),
  +pg: {Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}) -> En.Ensured(y, 2n+max, e, m, r, g, fs):
  match g em ok:
    case Hp.Eng{+pages, +top, +oks} +em0 Tuple{le, most}:
      %em0 : En.Ensured(y, 2n+_, e, m, r, g, fs)
      En.ensure.run(2n+top, y, fs, Fu.ensure(y, fs, linked), Mj.fine.grow(y, fine), e, m, r, pages, top, M.le.or(e, Sp.Regs.end(r)), oks, pg, le, most, K.le.add(2n+top, pages))

def Hp.ensure(y, fine, fs, linked, q, max, m, r, g, new, old, live, e, room):
  grows.of(y, q, max, m, r, g, new, old, live, e, fs, roomy.of(y, q, g, max, e, Cl.grants.of(y, q, Nil{}, r, g, live.fits(y, q, max, r, g, new, old, live)), live.max(y, q, max, r, g, new, old, live), room),
    ensured(y, fine, fs, linked, e, m, r, g, max, live.max(y, q, max, r, g, new, old, live), live.engine(y, q, max, r, g, new, old, live), live.pages(y, q, max, r, g, new, old, live)))
