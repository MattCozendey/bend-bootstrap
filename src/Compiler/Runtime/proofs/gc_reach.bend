# collector: Rt.ensure never fails within the bounds of a run
# ===========================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_mem.bend as M
import ./gc_ensure.bend as En
import ./gc_need.bend as Nd
import ./gc_sim.bend as Se
import ../../../Shared/proofs/nums.bend as Nu

# What is known of the memory
# ---------------------------

# the memory reaches the address e; or the engine g has the memory for it, and for one
# grow more
def Roomy(+y: Rt.Layout, lq: Sp.Lim, +g: Hp.Eng, +e: Nat) -> Data:
  match lq:
    case Sp.Lim.none{}:
      Unit
    case Sp.Lim.most{_, _}:
      Sp.Alt(Sp.Le(e, Nat.mul(Hp.Eng.pages(g), Nt.Page.words())),
        Sp.And({Hp.Eng.oks(g) == Nil{} : List<&2, Bool>}, Sp.Le(Nat.add(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), e), Nat.mul(Hp.Eng.max(g), Nt.Page.words()))))

# the bounds of a run, when Reg.full is at full
def Bound(+y: Rt.Layout, lq: Sp.Lim, +g: Hp.Eng, +full: Nat) -> Data:
  match lq:
    case Sp.Lim.none{}:
      Unit
    case Sp.Lim.most{+l, +a0}:
      Sp.And({Hp.Eng.oks(g) == Nil{} : List<&2, Bool>}, Nd.Few(l, a0, Rt.Layout.old(y), Rt.Layout.spare(y), Rt.Layout.slack(y), Rt.Layout.nursery(y), Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), Nt.Nat.half(Nat.add(Nu.n40(), l)),
        Nat.mul(Hp.Eng.max(g), Nt.Page.words()), full))

def is_nil(bs: List<&2, Bool>) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

# the same engine after some grows
def app.nil(ks: List<&2, Bool>, -xs: List<&2, Bool>, e: {Nil{} == En.Oks.app(ks, xs) : List<&2, Bool>}) -> {xs == Nil{} : List<&2, Bool>}:
  match ks:
    case Nil{}:
      Equal.sym(List<&2, Bool>, Nil{}, xs, e)
    case Con{+b, +rest}:
      K.ft({xs == Nil{} : List<&2, Bool>}, Equal.cong(List<&2, Bool>, Bool, bs => is_nil(bs), Nil{}, Con{b, En.Oks.app(rest, xs)}, e))

def oks.later(+g: Hp.Eng, +h: Hp.Eng, gr: En.Grown(g, h), e: {Hp.Eng.oks(g) == Nil{} : List<&2, Bool>}) -> {Hp.Eng.oks(h) == Nil{} : List<&2, Bool>}:
  (_, (_, (_, (+ks, d)))) = gr
  app.nil(ks, Hp.Eng.oks(h), Equal.trans(List<&2, Bool>, Nil{}, Hp.Eng.oks(g), En.Oks.app(ks, Hp.Eng.oks(h)), Equal.sym(List<&2, Bool>, Hp.Eng.oks(g), Nil{}, e), d))

def max.later(-g: Hp.Eng, -h: Hp.Eng, gr: En.Grown(g, h)) -> {Hp.Eng.max(h) == Hp.Eng.max(g) : Nat}:
  (a, _) = gr
  a

def bound.later(+y: Rt.Layout, lq: Sp.Lim, +g: Hp.Eng, +h: Hp.Eng, +full: Nat, +gr: En.Grown(g, h), b: Bound(y, lq, g, full)) -> Bound(y, lq, h, full):
  match lq b:
    case Sp.Lim.none{} _:
      Unit{}
    case Sp.Lim.most{+l, +a0} Tuple{e, f}:
      (oks.later(g, h, gr, e), (%Equal.sym(Nat, Hp.Eng.max(h), Hp.Eng.max(g), max.later(g, h, gr)) :
          Nd.Few(l, a0, Rt.Layout.old(y), Rt.Layout.spare(y), Rt.Layout.slack(y), Rt.Layout.nursery(y), Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), Nt.Nat.half(Nat.add(Nu.n40(), l)), Nat.mul(_, Nt.Page.words()), full); f
        : Nd.Few(l, a0, Rt.Layout.old(y), Rt.Layout.spare(y), Rt.Layout.slack(y), Rt.Layout.nursery(y), Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), Nt.Nat.half(Nat.add(Nu.n40(), l)), Nat.mul(Hp.Eng.max(h), Nt.Page.words()), full)))

# Grows
# -----

# how Rt.ensure ends: the memory reaches e; or there is no more, which only Lim.none allows
def Reach(+y: Rt.Layout, +lq: Sp.Lim, +k: Nat, +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>) -> Data:
  Sp.Alt(
    Hp.Ex(Hp.Eng, h => Hp.Ex(Nat, end => Sp.And({En.Ensure(k, e, m, r, g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(m, Hp.Regs.ended(r, end), h)} : Nt.Res},
      Sp.And({end == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, Sp.And(En.Grown(g, h), Sp.And(Sp.Le(Sp.Regs.end(r), end), Sp.Le(e, end))))))),
    Hp.Ex(Hp.Eng, h => Hp.Ex(Nat, end => Sp.And({En.Ensure(k, e, m, r, g, fs) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, Hp.Regs.ended(r, end), h)} : Nt.Res},
      Sp.And(En.Grown(g, h), Sp.And({Hp.Lim.is_none(lq) == True{} : Bool}, En.Stopped(y, g, h)))))))

# at the limit there was the room
def limit.no(+pw: Nat, +g: Nat, +p: Nat, +e: Nat, +end: Nat, +a: Sp.Le(Nat.add(pw, p), Nat.add(g, end)), +b: Sp.Le(1n+end, e), +c: Sp.Le(Nat.add(g, e), p)) -> Sp.Le(1n, 0n):
  L.lin([pw, g, p, e, end], L.C{1n}, L.C{0n}, [L.F{L.P{L.V{0n}, L.V{2n}}, L.P{L.V{1n}, L.V{4n}}}, L.F{L.P{L.C{1n}, L.V{4n}}, L.V{3n}}, L.F{L.P{L.V{1n}, L.V{3n}}, L.V{2n}}], (a, (b, (c, Unit{}))), {==})

def mul.up(+a: Nat, +b: Nat, +pw: Nat, h: Sp.Le(1n+a, b)) -> Sp.Le(Nat.add(pw, Nat.mul(a, pw)), Nat.mul(b, pw)):
  L.le.mul(1n+a, b, pw, h)

def limit.sum(+y: Rt.Layout, +n: Nat, +max: Nat, +end: Nat, e: {end == Nat.mul(n, Nt.Page.words()) : Nat}, h: Sp.Le(1n+max, Nat.add(Rt.Layout.grow(y), n))) ->
  Sp.Le(Nat.add(Nt.Page.words(), Nat.mul(max, Nt.Page.words())), Nat.add(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), end)):
  %Equal.sym(Nat, Nat.add(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), end), Nat.mul(Nat.add(Rt.Layout.grow(y), n), Nt.Page.words()), En.end.up(Rt.Layout.grow(y), end, n, e)) : Sp.Le(Nat.add(Nt.Page.words(), Nat.mul(max, Nt.Page.words())), _)
  mul.up(max, Nat.add(Rt.Layout.grow(y), n), Nt.Page.words(), h)

def stop.no(-G: Type, +y: Rt.Layout, +g: Hp.Eng, +h: Hp.Eng, +e: Nat, +end: Nat, pg: {end == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, lt: Sp.Le(1n+end, e), nil: {Hp.Eng.oks(g) == Nil{} : List<&2, Bool>},
  room: Sp.Le(Nat.add(Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), e), Nat.mul(Hp.Eng.max(g), Nt.Page.words())), why: En.Stopped(y, g, h)) -> G:
  match why:
    case Inl{r}:
      K.ff(G, (%nil : {Sp.Answers.refuse(_) == True{} : Bool}; r : {False{} == True{} : Bool}))
    case Inr{l}:
      K.ff(G, limit.no(Nt.Page.words(), Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), Nat.mul(Hp.Eng.max(g), Nt.Page.words()), e, end, limit.sum(y, Hp.Eng.pages(h), Hp.Eng.max(g), end, pg, l), lt, room))

# the memory does not shrink
def grown.end(+g: Hp.Eng, +h: Hp.Eng, -end: Nat, pg: {end == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, gr: En.Grown(g, h)) -> Sp.Le(Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), end):
  (_, (le, _)) = gr
  %Equal.sym(Nat, end, Nat.mul(Hp.Eng.pages(h), Nt.Page.words()), pg) : Sp.Le(Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), _)
  L.le.mul(Hp.Eng.pages(g), Hp.Eng.pages(h), Nt.Page.words(), le)

def reach.no(+y: Rt.Layout, +lq: Sp.Lim, +k: Nat, +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, +h: Hp.Eng, +end: Nat, run: {En.Ensure(k, e, m, r, g, fs) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, Hp.Regs.ended(r, end), h)} : Nt.Res},
  pg: {end == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, gr: En.Grown(g, h), lt: Sp.Le(1n+end, e), why: En.Stopped(y, g, h), room: Roomy(y, lq, g, e)) -> Reach(y, lq, k, e, m, r, g, fs):
  match lq room:
    case Sp.Lim.none{} _:
      Inr{(h, (end, (run, (gr, ({==}, why)))))}
    case Sp.Lim.most{+l, +a0} Inl{there}:
      Se.no.both(Reach(y, Sp.Lim.most{l, a0}, k, e, m, r, g, fs), end, e, lt, K.le.trans(e, Nat.mul(Hp.Eng.pages(g), Nt.Page.words()), end, there, grown.end(g, h, end, pg, gr)))
    case Sp.Lim.most{+l, +a0} Inr{Tuple{nil, rm}}:
      stop.no(Reach(y, Sp.Lim.most{l, a0}, k, e, m, r, g, fs), y, g, h, e, end, pg, lt, nil, rm, why)

def reach.of(+y: Rt.Layout, +lq: Sp.Lim, +k: Nat, +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +fs: List<&2, Nt.Fun>, s: En.Ensured(y, k, e, m, r, g, fs), room: Roomy(y, lq, g, e)) -> Reach(y, lq, k, e, m, r, g, fs):
  (+h, (+end, (+ok, (run, (pg, (gr, (up, alt))))))) = s
  match alt:
    case Inl{(o, le)}:
      Inl{(h, (end, ((%o : {En.Ensure(k, e, m, r, g, fs) == Nt.Res.ret{Bool.pick(Nt.Wd, _, Nt.Wd.num{0n}, Nt.Wd.none{}), Hp.State.of(m, Hp.Regs.ended(r, end), h)} : Nt.Res}; run
          : {En.Ensure(k, e, m, r, g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(m, Hp.Regs.ended(r, end), h)} : Nt.Res}), (pg, (gr, (up, le))))))}
    case Inr{(o, (lt, why))}:
      reach.no(y, lq, k, e, m, r, g, fs, h, end, (%o : {En.Ensure(k, e, m, r, g, fs) == Nt.Res.ret{Bool.pick(Nt.Wd, _, Nt.Wd.num{0n}, Nt.Wd.none{}), Hp.State.of(m, Hp.Regs.ended(r, end), h)} : Nt.Res}; run
        : {En.Ensure(k, e, m, r, g, fs) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, Hp.Regs.ended(r, end), h)} : Nt.Res}), pg, gr, lt, why, room)

def engine.le(g: Hp.Eng, ok: En.Engine(g)) -> Sp.Le(Hp.Eng.pages(g), Hp.Eng.max(g)):
  match g ok:
    case Hp.Eng{_, _, _} Tuple{le, _}:
      le

def engine.later(g: Hp.Eng, h: Hp.Eng, gr: En.Grown(g, h), ok: En.Engine(g)) -> En.Engine(h):
  match g h gr ok:
    case Hp.Eng{_, +max, _} Hp.Eng{_, +max2, _} Tuple{e, Tuple{_, Tuple{le, _}}} Tuple{_, most}:
      (le, (%Equal.sym(Nat, max2, max, e) : Sp.Le(_, U32.to_nat(Sp.Pages.most())); most : Sp.Le(max2, U32.to_nat(Sp.Pages.most()))))

def ensured.eng(+k: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.ensure()}) == Some{Rt.Fun.ensure(y)} : Maybe<&2, Nt.Fun>}, +some: Sp.Le(1n, Rt.Layout.grow(y)), +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, g: Hp.Eng,
  +pg: {Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +ok: En.Engine(g), +fuel: Sp.Le(2n+Hp.Eng.max(g), k)) -> En.Ensured(y, k, e, m, r, g, fs):
  match g ok:
    case Hp.Eng{+pages, +max, +oks} Tuple{le, most}:
      En.ensure.run(k, y, fs, found, some, e, m, r, pages, max, M.le.or(e, Sp.Regs.end(r)), oks, pg, le, most, K.le.trans(2n+max, k, Nat.add(k, pages), fuel, K.le.add(k, pages)))

def reach.eng(+k: Nat, +y: Rt.Layout, +lq: Sp.Lim, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.ensure()}) == Some{Rt.Fun.ensure(y)} : Maybe<&2, Nt.Fun>}, +some: Sp.Le(1n, Rt.Layout.grow(y)), +e: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng,
  +pg: {Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +ok: En.Engine(g), +fuel: Sp.Le(2n+Hp.Eng.max(g), k), room: Roomy(y, lq, g, e)) -> Reach(y, lq, k, e, m, r, g, fs):
  reach.of(y, lq, k, e, m, r, g, fs, ensured.eng(k, y, fs, found, some, e, m, r, g, pg, ok, fuel), room)

# Two parts of a run
# ------------------

def refuse.app(ks: List<&2, Bool>, -xs: List<&2, Bool>, h: {Sp.Answers.refuse(xs) == True{} : Bool}) -> {Sp.Answers.refuse(En.Oks.app(ks, xs)) == True{} : Bool}:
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
    Equal.trans(List<&2, Bool>, Hp.Eng.oks(g), En.Oks.app(ks, Hp.Eng.oks(h)), En.Oks.app(En.Oks.app(ks, js), Hp.Eng.oks(k)), a4,
      Equal.trans(List<&2, Bool>, En.Oks.app(ks, Hp.Eng.oks(h)), En.Oks.app(ks, En.Oks.app(js, Hp.Eng.oks(k))), En.Oks.app(En.Oks.app(ks, js), Hp.Eng.oks(k)),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, os => En.Oks.app(ks, os), Hp.Eng.oks(h), En.Oks.app(js, Hp.Eng.oks(k)), b4),
        Equal.sym(List<&2, Bool>, En.Oks.app(En.Oks.app(ks, js), Hp.Eng.oks(k)), En.Oks.app(ks, En.Oks.app(js, Hp.Eng.oks(k))), K.app.assoc(Bool, ks, js, Hp.Eng.oks(k)))))))))

def stopped.join(+y: Rt.Layout, +g: Hp.Eng, +h: Hp.Eng, +k: Hp.Eng, a: En.Grown(g, h), s: En.Stopped(y, h, k)) -> En.Stopped(y, g, k):
  (a1, (_, (_, (+ks, a4)))) = a
  match s:
    case Inl{e}:
      Inl{(%Equal.sym(List<&2, Bool>, Hp.Eng.oks(g), En.Oks.app(ks, Hp.Eng.oks(h)), a4) : {Sp.Answers.refuse(_) == True{} : Bool}; refuse.app(ks, Hp.Eng.oks(h), e) : {Sp.Answers.refuse(Hp.Eng.oks(g)) == True{} : Bool})}
    case Inr{e}:
      Inr{(%a1 : Sp.Le(1n+_, Nat.add(Rt.Layout.grow(y), Hp.Eng.pages(k))); e : Sp.Le(1n+Hp.Eng.max(g), Nat.add(Rt.Layout.grow(y), Hp.Eng.pages(k))))}
