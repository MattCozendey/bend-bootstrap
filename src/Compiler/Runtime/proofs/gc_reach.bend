# collector: Rt.ensure never fails within the bounds of a run
# ===========================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ../../../Shared/proofs/lin.bend as L
import ./gc_mem.bend as M
import ./gc_ensure.bend as En
import ./gc_need.bend as Nd
import ./gc_sim.bend as Se
import ./terms.bend as Te

# What is known of the memory
# ---------------------------

# the memory reaches the address e; or the engine g has the memory for it, and for one
# grow more
def Roomy(+y: Rt.Layout, lq: Sp.Lim, +g: Hp.Eng, +e: Nat) -> Data:
  match lq:
    case Sp.Lim.none{}:
      Unit
    case Sp.Lim.most{_, _}:
      Sp.Alt(Sp.Le(e, Hp.mul.words(g)),
        Sp.And({Hp.Eng.oks(g) == Nil{} : List<&2, Bool>}, Sp.Le(Nat.add(Te.mul.words(y), e), Hp.mul.words2(g))))

# the bounds of a run, when Reg.full is at full
def Bound(+y: Rt.Layout, lq: Sp.Lim, +g: Hp.Eng, +full: Nat) -> Data:
  match lq:
    case Sp.Lim.none{}:
      Unit
    case Sp.Lim.most{+l, +a0}:
      Sp.And({Hp.Eng.oks(g) == Nil{} : List<&2, Bool>}, Nd.Few(l, a0, Rt.Layout.old(y), Rt.Layout.spare(y), Rt.Layout.slack(y), Rt.Layout.nursery(y), Te.mul.words(y), Nt.Nat.half(Nat.add(40n, l)),
        Hp.mul.words2(g), full))

def oks.later(+g: Hp.Eng, +h: Hp.Eng, gr: En.Grown(g, h), e: {Hp.Eng.oks(g) == Nil{} : List<&2, Bool>}) -> {Hp.Eng.oks(h) == Nil{} : List<&2, Bool>}:
  (_, (_, (_, (+ks, d)))) = gr
  {\{Nil: e2 => Equal.sym(List<&2, Bool>, Nil{}, Hp.Eng.oks(h), e2); \{Con: b => rest => e2 => K.ft({Hp.Eng.oks(h) == Nil{} : List<&2, Bool>}, Equal.cong(List<&2, Bool>, Bool, bs => {\{Nil: True{}; \{Con: _ => _ => False{}; \{}}} : @bs2: List<&2, Bool> -> Bool}(bs), Nil{}, Con{b, En.Oks.app(rest, Hp.Eng.oks(h))}, e2)); \{}}} : @ks2: List<&2, Bool> -> @e2: {Nil{} == En.Oks.app(ks2, Hp.Eng.oks(h)) : List<&2, Bool>} -> {Hp.Eng.oks(h) == Nil{} : List<&2, Bool>}}(ks, (%e : {_ == En.Oks.app(ks, Hp.Eng.oks(h)) : List<&2, Bool>}; d))

def max.later(-g: Hp.Eng, -h: Hp.Eng, gr: En.Grown(g, h)) -> {Hp.Eng.max(h) == Hp.Eng.max(g) : Nat}:
  (a, _) = gr
  a

def bound.later(+y: Rt.Layout, lq: Sp.Lim, +g: Hp.Eng, +h: Hp.Eng, +full: Nat, +gr: En.Grown(g, h), b: Bound(y, lq, g, full)) -> Bound(y, lq, h, full):
  match lq b:
    case Sp.Lim.none{} _:
      Unit{}
    case Sp.Lim.most{+l, +a0} Tuple{e, f}:
      (oks.later(g, h, gr, e), (%Equal.sym(Nat, Hp.Eng.max(h), Hp.Eng.max(g), max.later(g, h, gr)) :
          Nd.Few(l, a0, Rt.Layout.old(y), Rt.Layout.spare(y), Rt.Layout.slack(y), Rt.Layout.nursery(y), Te.mul.words(y), Nt.Nat.half(Nat.add(40n, l)), Nat.mul(_, Nt.Page.words()), full); f
        : Nd.Few(l, a0, Rt.Layout.old(y), Rt.Layout.spare(y), Rt.Layout.slack(y), Rt.Layout.nursery(y), Te.mul.words(y), Nt.Nat.half(Nat.add(40n, l)), Hp.mul.words2(h), full)))

# Grows
# -----

# how Rt.ensure ends: the memory reaches e; or there is no more, which only Lim.none allows
def Reach(+y: Rt.Layout, +lq: Sp.Lim, +k: Nat, +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>) -> Data:
  Sp.Alt(
    Hp.Ex(Hp.Eng, h => Hp.Ex(Nat, end => Sp.And({En.Ensure(k, e, m, r, g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(m, Hp.Regs.ended(r, end), h)} : Nt.Res},
      Sp.And({end == Hp.mul.words(h) : Nat}, Sp.And(En.Grown(g, h), Sp.And(Sp.Le(Sp.Regs.end(r), end), Sp.Le(e, end))))))),
    Hp.Ex(Hp.Eng, h => Hp.Ex(Nat, end => Sp.And({En.Ensure(k, e, m, r, g, fs) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, Hp.Regs.ended(r, end), h)} : Nt.Res},
      Sp.And(En.Grown(g, h), Sp.And(K.Yes(Hp.Lim.is_none(lq)), En.Stopped(y, g, h)))))))

def stop.no(-G: Type, +y: Rt.Layout, +g: Hp.Eng, +h: Hp.Eng, +e: Nat, +end: Nat, pg: {end == Hp.mul.words(h) : Nat}, lt: Sp.Le(1n+end, e), nil: {Hp.Eng.oks(g) == Nil{} : List<&2, Bool>},
  room: Sp.Le(Nat.add(Te.mul.words(y), e), Hp.mul.words2(g)), why: En.Stopped(y, g, h)) -> G:
  match why:
    case Inl{r}:
      K.ff(G, (%nil : K.Yes(Sp.Answers.refuse(_)); r : K.Yes(False{})))
    case Inr{l}:
      K.ff(G, L.le([Nt.Page.words(), Te.mul.words(y), Hp.mul.words2(g), e, end], [L.F{L.P{L.V{0n}, L.V{2n}}, L.P{L.V{1n}, L.V{4n}}}, L.F{L.P{L.C{1n}, L.V{4n}}, L.V{3n}}, L.F{L.P{L.V{1n}, L.V{3n}}, L.V{2n}}], L.C{1n}, L.C{0n}, ((%Equal.sym(Nat, Nat.add(Te.mul.words(y), end), Nat.mul(Nat.add(Rt.Layout.grow(y), Hp.Eng.pages(h)), Nt.Page.words()), En.end.up(Rt.Layout.grow(y), end, Hp.Eng.pages(h), pg)) : Sp.Le(Nat.add(Nt.Page.words(), Hp.mul.words2(g)), _); L.le.mul(1n+Hp.Eng.max(g), Nat.add(Rt.Layout.grow(y), Hp.Eng.pages(h)), Nt.Page.words(), l)), (lt, (room, {==})))))

# the memory does not shrink
def grown.end(+g: Hp.Eng, +h: Hp.Eng, -end: Nat, pg: {end == Hp.mul.words(h) : Nat}, gr: En.Grown(g, h)) -> Sp.Le(Hp.mul.words(g), end):
  (_, (le, _)) = gr
  %Equal.sym(Nat, end, Hp.mul.words(h), pg) : Sp.Le(Hp.mul.words(g), _)
  L.le.mul(Hp.Eng.pages(g), Hp.Eng.pages(h), Nt.Page.words(), le)

def engine.le(g: Hp.Eng, ok: En.Engine(g)) -> Sp.Le(Hp.Eng.pages(g), Hp.Eng.max(g)):
  match g ok:
    case Hp.Eng{_, _, _} Tuple{le, _}:
      le

def engine.later(g: Hp.Eng, h: Hp.Eng, gr: En.Grown(g, h), ok: En.Engine(g)) -> En.Engine(h):
  match g h gr ok:
    case Hp.Eng{_, +max, _} Hp.Eng{_, +max2, _} Tuple{e, Tuple{_, Tuple{le, _}}} Tuple{_, most}:
      (le, (%Equal.sym(Nat, max2, max, e) : Sp.Le(_, U32.to_nat(Sp.Pages.most())); most : Sp.le.most(max2)))

def ensured.eng(+k: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.ensure()}) == Some{Rt.Fun.ensure(y)} : Maybe<&2, Nt.Fun>}, +some: Sp.Le(1n, Rt.Layout.grow(y)), +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, g: Hp.Eng,
  +pg: {Sp.Regs.end(r) == Hp.mul.words(g) : Nat}, +ok: En.Engine(g), +fuel: Sp.Le(2n+Hp.Eng.max(g), k)) -> En.Ensured(y, k, e, m, r, g, fs):
  match g ok:
    case Hp.Eng{+pages, +max, +oks} Tuple{le, most}:
      En.ensure.run(k, y, fs, found, some, e, m, r, pages, max, M.le.or(e, Sp.Regs.end(r)), oks, pg, le, most, K.le.trans(2n+max, k, Nat.add(k, pages), fuel, K.le.add(k, pages)))

def reach.eng(+k: Nat, +y: Rt.Layout, +lq: Sp.Lim, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.ensure()}) == Some{Rt.Fun.ensure(y)} : Maybe<&2, Nt.Fun>}, +some: Sp.Le(1n, Rt.Layout.grow(y)), +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng,
  +pg: {Sp.Regs.end(r) == Hp.mul.words(g) : Nat}, +ok: En.Engine(g), +fuel: Sp.Le(2n+Hp.Eng.max(g), k), room: Roomy(y, lq, g, e)) -> Reach(y, lq, k, e, m, r, g, fs):
  -t2 = En.Ensure(k, e, m, r, g, fs)
  {\{Tuple: +h => \{Tuple: +end => (-t1 = Hp.State.of(m, Hp.Regs.ended(r, end), h); \{Tuple: ok2 => \{Tuple: run => \{Tuple: pg2 => \{Tuple: gr => \{Tuple: up => \{Inl: \{Tuple: o => le => Inl{(h, (end, ((%o : {t2 == Nt.Res.ret{Bool.pick(Nt.Wd, _, Nt.Wd.num{0n}, Nt.Wd.none{}), t1} : Nt.Res}; run : {t2 == Nt.Res.ret{Nt.Wd.num{0n}, t1} : Nt.Res}), (pg2, (gr, (up, le))))))}; \{}}; \{Inr: \{Tuple: o => \{Tuple: lt => why => {\{Sp.Lim.none: _ => Inr{(h, (end, ((%o : {t2 == Nt.Res.ret{Bool.pick(Nt.Wd, _, Nt.Wd.num{0n}, Nt.Wd.none{}), t1} : Nt.Res}; run : {t2 == Nt.Res.ret{Nt.Wd.none{}, t1} : Nt.Res}), (gr, ({==}, why)))))}; \{Sp.Lim.most: +l => +a0 => (-t3 = Reach(y, Sp.Lim.most{l, a0}, k, e, m, r, g, fs); \{Inl: there => Se.no.both(t3, end, e, lt, K.le.trans(e, Hp.mul.words(g), end, there, grown.end(g, h, end, pg2, gr))); \{Inr: \{Tuple: nil => rm => stop.no(t3, y, g, h, e, end, pg2, lt, nil, rm, why); \{}}; \{}}}); \{}}} : @+lq2: Sp.Lim -> @room2: Roomy(y, lq2, g, e) -> Reach(y, lq2, k, e, m, r, g, fs)}(lq, room); \{}}; \{}}; \{}}}; \{}}; \{}}; \{}}; \{}}; \{}}); \{}}; \{}} : @s2: En.Ensured(y, k, e, m, r, g, fs) -> Reach(y, lq, k, e, m, r, g, fs)}(ensured.eng(k, y, fs, found, some, e, m, r, g, pg, ok, fuel))

# Two parts of a run
# ------------------

def refuse.app(ks: List<&2, Bool>, -xs: List<&2, Bool>, h: K.Yes(Sp.Answers.refuse(xs))) -> K.Yes(Sp.Answers.refuse(En.Oks.app(ks, xs))):
  match ks:
    case Nil{}:
      h
    case Con{True{}, +rest}:
      refuse.app(rest, xs, h)
    case Con{False{}, _}:
      {==}

def grown.join(+g: Hp.Eng, +h: Hp.Eng, +k: Hp.Eng, a: En.Grown(g, h), b: En.Grown(h, k)) -> En.Grown(g, k):
  (a1, (a2, (_, (+ks, a4)))) = a
  (b1, (b2, (b3, (+js, b4)))) = b
  (Equal.trans(Nat, Hp.Eng.max(k), Hp.Eng.max(h), Hp.Eng.max(g), b1, a1), (K.le.trans(Hp.Eng.pages(g), Hp.Eng.pages(h), Hp.Eng.pages(k), a2, b2), (b3, (En.Oks.app(ks, js),
    (%Equal.sym(List<&2, Bool>, En.Oks.app(En.Oks.app(ks, js), Hp.Eng.oks(k)), En.Oks.app(ks, En.Oks.app(js, Hp.Eng.oks(k))), K.app.assoc(Bool, ks, js, Hp.Eng.oks(k))) : {Hp.Eng.oks(g) == _ : List<&2, Bool>}; %b4 : {Hp.Eng.oks(g) == En.Oks.app(ks, _) : List<&2, Bool>}; a4)))))

def stopped.join(+y: Rt.Layout, +g: Hp.Eng, +h: Hp.Eng, +k: Hp.Eng, a: En.Grown(g, h), s: En.Stopped(y, h, k)) -> En.Stopped(y, g, k):
  (a1, (_, (_, (+ks, a4)))) = a
  match s:
    case Inl{e}:
      Inl{(%Equal.sym(List<&2, Bool>, Hp.Eng.oks(g), En.Oks.app(ks, Hp.Eng.oks(h)), a4) : K.Yes(Sp.Answers.refuse(_)); refuse.app(ks, Hp.Eng.oks(h), e) : K.Yes(Sp.Answers.refuse(Hp.Eng.oks(g))))}
    case Inr{e}:
      Inr{(%a1 : Sp.Le(1n+_, Nat.add(Rt.Layout.grow(y), Hp.Eng.pages(k))); e : Sp.Le(1n+Hp.Eng.max(g), Nat.add(Rt.Layout.grow(y), Hp.Eng.pages(k))))}
