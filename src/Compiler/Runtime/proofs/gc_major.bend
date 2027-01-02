# collector: Rt.major
# ===================
#
# The young cells of the old space, those from the address b on, move past it and slide
# down; with b at its start these are all cells. The code is in parts, the last one first:
# each fact gives the end of the run from the one after it.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ../../../Shared/proofs/lin.bend as L
import ./gc_mem.bend as M
import ./gc_keep.bend as Kp
import ./gc_write.bend as Wr
import ./gc_does.bend as D
import ./gc_ops.bend as O
import ./gc_fits.bend as Ft
import ./gc_held.bend as Hd
import ./gc_list.bend as Li
import ./gc_copy.bend as Cp
import ./gc_move.bend as Mv
import ./gc_inv.bend as In
import ./gc_pass.bend as Ps
import ./gc_look.bend as Lk
import ./gc_done.bend as Dn
import ./gc_all.bend as Al
import ./gc_slide.bend as Sl
import ./gc_down.bend as Dw
import ./gc_low.bend as Lw
import ./gc_free.bend as Fe
import ./gc_ensure.bend as En
import ./gc_need.bend as Nd
import ./gc_reach.bend as Re
import ./gc_room.bend as Rm
import ./gc_funs.bend as Fu
import ./gc_num.bend as Nm
import ./gc_marks.bend as Mk
import ./gc_young.bend as Yo
import ../../../Shared/proofs/split.bend as By

# the code c ends a collection that started with the engine g
def Ends(+y: Rt.Layout, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +c: Nt.Ins, +q: Nat, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Data:
  Hp.Ex(Rm.Got, e => Sp.And(D.Does(c, q, ls, s, fs, Rm.Got.res(e)), Rm.Got.is(y, lq, fl, dn, g, xs, a, e)))

# the registers while the cells from b to t move
def Regs.major(+y: Rt.Layout, +b: Nat, +t: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd) -> Sp.Regs:
  Sp.Regs{Rt.Layout.start(y), Rt.Layout.lim(y), Nt.Wd.adr{b}, Nt.Wd.adr{t}, top, full, end, next}

# After the slide
# ---------------

def Code.low(+y: Rt.Layout) -> Nt.Ins:
  Nt.Ins.let{Rt.Span(Rt.L(3n), Rt.Reg(Nt.Reg.top())), Nt.Ins.set{Nt.Reg.top(), Rt.Plus(Rt.L(4n), Rt.L(9n)),
    Nt.Ins.set{Nt.Reg.to(), Rt.Exp.wide(y, Rt.L(9n)),
      Nt.Ins.set{Nt.Reg.full(), Nt.Exp.if{Nt.Test.eq{}, Rt.L(4n), Rt.A(Rt.Layout.old(y)), Rt.Plus(Rt.Plus(Rt.Reg(Nt.Reg.top()), Rt.Op1(Nt.Op.half{}, Rt.L(9n))), Rt.N(Rt.Layout.slack(y))), Rt.Reg(Nt.Reg.full())},
        Rt.Go(Rt.Rt.room(), [Rt.L(4n), Rt.L(2n)])}}}}

# how far the old space may grow before its young part moves again: this part starts at b
# and has u words
def Half.old(+y: Rt.Layout, +top: Nat) -> Nat:
  Nt.Nat.half(Nat.sub(top, Rt.Layout.old(y)))

def Spread(+y: Rt.Layout, +top: Nat) -> Nat:
  Bool.pick(Nat, Nat.is_lt(Rt.Layout.slack(y), Half.old(y, top)), Half.old(y, top), Rt.Layout.slack(y))

def Wider(+y: Rt.Layout, +top: Nat, +u: Nat) -> Nat:
  Nat.add(Spread(y, top), Nat.add(Nat.add(u, u), top))

def Wide(+y: Rt.Layout, +b: Nat, +u: Nat) -> Nat:
  Wider(y, Nat.add(u, b), u)

# and before all of it does
def Far(+y: Rt.Layout, +b: Nat, +u: Nat) -> Nat:
  Nat.add(Rt.Layout.slack(y), Nat.add(Nt.Nat.half(u), Nat.add(u, b)))

# Reg.full then: it is new when all cells were young
def Full.of(+y: Rt.Layout, +b: Nat, +u: Nat, +full: Nat) -> Nat:
  Bool.pick(Nat, Nat.is_eq(b, Rt.Layout.old(y)), Far(y, b, u), full)

def low.two(+h: Nat, +t: Nat, +end: Nat, +ask: Nat, +hh: Sp.Le(h, end), +ht: Sp.Le(t, end)) -> Sp.Le(Nat.add(h, t), Nat.add(ask, Nat.add(end, end))):
  L.le([h, t, end, ask], [L.F{L.V{0n}, L.V{2n}}, L.F{L.V{1n}, L.V{2n}}], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{3n}, L.P{L.V{2n}, L.V{2n}}}, (hh, (ht, {==})))

def half.less(+u: Nat) -> Sp.Le(Nt.Nat.half(u), u):
  K.le.trans(Nt.Nat.half(u), Nat.add(Nt.Nat.half(u), Nt.Nat.half(u)), u, K.le.add(Nt.Nat.half(u), Nt.Nat.half(u)), Fe.half.le(u))

# half of what the old space holds, and the larger one of it and the slack
def Half.exp(+y: Rt.Layout, +x: Nat) -> Maybe<&2, Nt.Wd>:
  Nt.Exp.op.run(Nt.Op.half{}, Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{x}, Nt.Wd.adr{Rt.Layout.old(y)}), Some{Hd.any()})

def Spread.exp(+y: Rt.Layout, +x: Nat) -> Maybe<&2, Nt.Wd>:
  Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.lt{}, Some{Nt.Wd.num{Rt.Layout.slack(y)}}, Half.exp(y, x)), Half.exp(y, x), Some{Nt.Wd.num{Rt.Layout.slack(y)}})

def half.old.le(+y: Rt.Layout, +x: Nat, +end: Nat, +ox: Sp.Le(Rt.Layout.old(y), x), +xe: Sp.Le(x, end)) -> Sp.Le(Half.old(y, x), end):
  +d = Nat.sub(x, Rt.Layout.old(y))
  K.le.trans(Nt.Nat.half(d), d, end, half.less(d), K.le.trans(d, x, end, Sl.sub.le(x, Rt.Layout.old(y), ox), xe))

def wider.exp(+y: Rt.Layout, +x: Nat, +u: Nat, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +slack: Sp.Le(Rt.Layout.slack(y), U32.to_nat(Sp.Ask.most())), +ue: Sp.Le(u, Nat.add(end, end)), +xe: Sp.Le(x, end), +ox: Sp.Le(Rt.Layout.old(y), x)) ->
  {Nt.Exp.op.run(Nt.Op.plus{}, Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{x}}, Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{u}, Nt.Wd.num{u})), Spread.exp(y, x)) == Some{Nt.Wd.adr{Wider(y, x, u)}} : Maybe<&2, Nt.Wd>}:
  +s = Spread(y, x)
  +two = Nat.add(u, u)
  +p = Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{u}, Nt.Wd.num{u})
  +q = Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{x}}, p)
  %Equal.sym(Maybe<&2, Nt.Wd>, Spread.exp(y, x), Some{Nt.Wd.num{s}}, (%Equal.sym(Maybe<&2, Nt.Wd>, Half.exp(y, x), Some{Nt.Wd.num{Half.old(y, x)}}, (+o = Rt.Layout.old(y); +d = Nat.sub(x, o); Mv.with(Nt.Op.half{}, Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{x}, Nt.Wd.adr{o}), Nt.Wd.num{d}, Hd.any(), Some{Nt.Wd.num{Half.old(y, x)}}, O.span(x, o, ox, Ft.below(d, end, c, K.le.trans(d, x, end, Sl.sub.le(x, o, ox), xe))), O.half(d, Hd.any(), Ft.below(Nt.Nat.half(d), end, c, half.old.le(y, x, end, ox, xe)))))) : {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.lt{}, Some{Nt.Wd.num{Rt.Layout.slack(y)}}, _), _, Some{Nt.Wd.num{Rt.Layout.slack(y)}}) == Some{Nt.Wd.num{Spread(y, x)}} : Maybe<&2, Nt.Wd>}; By.bool(Nat.is_lt(Rt.Layout.slack(y), Half.old(y, x)), b => {Nt.Exp.if.run(Some{b}, Some{Nt.Wd.num{Half.old(y, x)}}, Some{Nt.Wd.num{Rt.Layout.slack(y)}}) == Some{Nt.Wd.num{Bool.pick(Nat, b, Half.old(y, x), Rt.Layout.slack(y))}} : Maybe<&2, Nt.Wd>}, {==}, {==}))) : {Nt.Exp.op.run(Nt.Op.plus{}, q, _) == Some{Nt.Wd.adr{Wider(y, x, u)}} : Maybe<&2, Nt.Wd>}
  Mv.with(Nt.Op.plus{}, q, Nt.Wd.adr{Nat.add(two, x)}, Nt.Wd.num{s}, Some{Nt.Wd.adr{Wider(y, x, u)}},
    Mv.with.at(Nt.Op.plus{}, p, Nt.Wd.adr{x}, Nt.Wd.num{two}, Some{Nt.Wd.adr{Nat.add(two, x)}}, O.add(u, u, Ft.far(Nat.add(u, u), end, c, (+e = {L.P{L.V{1n}, L.V{1n}} : L.E}; L.le([u, end, U32.to_nat(Sp.Ask.most())], [L.F{L.V{0n}, e}, L.F{L.V{0n}, e}], L.P{L.V{0n}, L.V{0n}}, L.P{L.V{2n}, L.P{L.V{1n}, L.P{e, e}}}, (ue, (ue, {==})))))),
      O.plus(x, two, Ft.far(Nat.add(Nat.add(u, u), x), end, c, (+e2 = {L.P{L.V{2n}, L.V{2n}} : L.E}; L.le([u, x, end, U32.to_nat(Sp.Ask.most())], [L.F{L.V{0n}, e2}, L.F{L.V{0n}, e2}, L.F{L.V{1n}, L.V{2n}}], L.P{L.P{L.V{0n}, L.V{0n}}, L.V{1n}}, L.P{L.V{3n}, L.P{L.V{2n}, L.P{e2, e2}}}, (ue, (ue, (xe, {==})))))))),
    O.plus(Nat.add(two, x), s, Ft.far(Nat.add(Spread(y, x), Nat.add(Nat.add(u, u), x)), end, c, (+e3 = {L.P{L.V{3n}, L.V{3n}} : L.E}; L.le([Spread(y, x), u, x, end, U32.to_nat(Sp.Ask.most())], [L.F{L.V{0n}, L.V{4n}}, L.F{L.V{1n}, e3}, L.F{L.V{1n}, e3}, L.F{L.V{2n}, L.V{3n}}], L.P{L.V{0n}, L.P{L.P{L.V{1n}, L.V{1n}}, L.V{2n}}}, L.P{L.V{4n}, L.P{L.V{3n}, L.P{e3, e3}}}, (By.bool(Nat.is_lt(Rt.Layout.slack(y), Half.old(y, x)), b2 => Sp.Le(Bool.pick(Nat, b2, Half.old(y, x), Rt.Layout.slack(y)), U32.to_nat(Sp.Ask.most())), K.le.trans(Half.old(y, x), end, U32.to_nat(Sp.Ask.most()), half.old.le(y, x, end, ox, xe), Ft.cap.ask(end, c)), slack), (ue, (ue, (xe, {==})))))))))

# the new Reg.full
def Far.exp(+y: Rt.Layout, +b: Nat, +u: Nat) -> Maybe<&2, Nt.Wd>:
  Nt.Exp.op.run(Nt.Op.plus{}, Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{Nat.add(u, b)}}, Nt.Op.run(Nt.Op.half{}, Nt.Wd.num{u}, Hd.any())), Some{Nt.Wd.num{Rt.Layout.slack(y)}})

# all cells are young; or the memory up to end is there to collect all of them later, with a
# more words
def Later(+y: Rt.Layout, lq: Sp.Lim, +b: Nat, +a: Nat, +t: Nat, +end: Nat) -> Data:
  match lq:
    case Sp.Lim.none{}:
      Unit
    case Sp.Lim.most{_, _}:
      Sp.Alt({b == Rt.Layout.old(y) : Nat}, Sp.Regs.ready(y, Nat.add(a, t), end))

def Low.bound(+y: Rt.Layout, +lq: Sp.Lim, +g: Hp.Eng, +a: Nat, +b: Nat, +u: Nat, +full: Nat, +end: Nat) -> Data:
  Sp.And(Re.Bound(y, lq, g, full), Rm.Asks(y, lq, a, Nat.add(u, b), full, end))

# or the old one stays, and the memory for later is there
def bound.later(+y: Rt.Layout, lq: Sp.Lim, +g: Hp.Eng, +full: Nat, +a: Nat, +t: Nat, +b: Nat, +u: Nat, +end: Nat, bd: Re.Bound(y, lq, g, full), lt: Later(y, lq, b, a, t, end), no: {Nat.is_eq(b, Rt.Layout.old(y)) == False{} : Bool}, +ub: Sp.Le(Nat.add(u, b), t)) ->
  Low.bound(y, lq, g, a, b, u, full, end):
  match lq bd lt:
    case Sp.Lim.none{} _ _:
      (Unit{}, Unit{})
    case Sp.Lim.most{_, _} d Inl{e}:
      K.ft(Low.bound(y, lq, g, a, b, u, full, end), Equal.trans(Bool, True{}, Nat.is_eq(b, Rt.Layout.old(y)), False{}, (%e : {True{} == Nat.is_eq(b, _) : Bool}; Equal.sym(Bool, Nat.is_eq(b, b), True{}, K.eq.refl(b))), no))
    case Sp.Lim.most{_, _} d Inr{r}:
      (d, Inr{Rm.ready.le(y, Nat.add(a, Nat.add(u, b)), Nat.add(a, t), end, end, r, K.le.mono(a, Nat.add(u, b), t, ub), K.le.refl(end))})

def down.eq(+x: Nat, +n: Nat, +old: Nat, +t: Nat, e: {Nat.add(x, old) == t : Nat}) -> {Nat.sub(Nat.add(n, t), x) == Nat.add(n, old) : Nat}:
  Lw.sub.of(x, Nat.add(n, old), Nat.add(n, t), Equal.trans(Nat, Nat.add(x, Nat.add(n, old)), Nat.add(n, Nat.add(x, old)), Nat.add(n, t), K.add.swap(n, x, old), Equal.cong(Nat, Nat, b => Nat.add(n, b), Nat.add(x, old), t, e)))

# the old space after the slide: the cells ns went down, and the cells rest are as before
def Low.rest(+y: Rt.Layout, +b: Nat, +u: Nat, +full: Nat, +end: Nat, +next: Nt.Wd) -> Rm.Rest:
  Rm.Rest{Nt.Wd.adr{b}, Nt.Wd.adr{Wide(y, b, u)}, Nat.add(u, b), Full.of(y, b, u, full), end, next}

# The scan and the slide
# ----------------------

def Code.scan(+y: Rt.Layout) -> Nt.Ins:
  Nt.Ins.set{Nt.Reg.top(), Rt.Plus(Rt.L(3n), Rt.L(1n)), Nt.Ins.set{Nt.Reg.to(), Rt.L(3n),
    Nt.Ins.call{Rt.Rt.scan(), [Rt.L(3n)], Nt.Ins.call{Rt.Rt.slide(), [Rt.L(3n), Rt.L(4n)], Code.low(y)}}}}

# the memory of arrays is below all cells
def flat.low(+m: List<&2, Nt.Wd>, +vs: List<&2, Nt.Wd>, +a: Nat, +fl: Nt.Wd, two: Sp.Le(2n, a), e: {Nt.Mem.get(m, Nt.Flat.at()) == fl : Nt.Wd}) -> {Nt.Mem.get(Nt.Mem.put(vs, m, a), Nt.Flat.at()) == fl : Nt.Wd}:
  Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Mem.put(vs, m, a), Nt.Flat.at()), Nt.Mem.get(m, Nt.Flat.at()), fl, M.get.low(vs, m, a, Nt.Flat.at(), two), e)

# What holds of a collection
# --------------------------

# the trees xs of the roots, a words of room, in a linked program, within the bounds of lq
def Good(+y: Rt.Layout, +lq: Sp.Lim, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat) -> Data:
  Sp.And(Sp.Layout.fine(y), Sp.And(Sp.Funs.in(Rt.Runtime.funs.of(y), fs), Sp.And(Sp.Le(Sp.Tree.count(xs), 40n), Sp.And(Sp.Lim.asks(lq, xs, a), Sp.Le(a, U32.to_nat(Sp.Ask.most()))))))

# for a variable a: Bend would count for a sum
def good.of(+y: Rt.Layout, +lq: Sp.Lim, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat, fine: Sp.Layout.fine(y), linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs), few: Sp.Le(Sp.Tree.count(xs), 40n), asks: Sp.Lim.asks(lq, xs, a), ask: Sp.Le(a, U32.to_nat(Sp.Ask.most()))) ->
  Good(y, lq, fs, xs, a):
  (fine, (linked, (few, (asks, ask))))

def good.fine(+y: Rt.Layout, +lq: Sp.Lim, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat, good: Good(y, lq, fs, xs, a)) -> Sp.Layout.fine(y):
  (fine, _) = good
  fine

def good.linked(+y: Rt.Layout, +lq: Sp.Lim, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat, good: Good(y, lq, fs, xs, a)) -> Sp.Funs.in(Rt.Runtime.funs.of(y), fs):
  (_, (linked, _)) = good
  linked

def fine.start(+y: Rt.Layout, fine: Sp.Layout.fine(y)) -> Sp.Le(4n, Rt.Layout.start(y)):
  (a, _) = fine
  K.le.trans(4n, 32n, Rt.Layout.start(y), {==}, a)

def fine.spare(+y: Rt.Layout, fine: Sp.Layout.fine(y)) -> Sp.Le(Rt.Layout.spare(y), Rt.Layout.nursery(y)):
  (_, (_, (a, _))) = fine
  a

def fine.grow(+y: Rt.Layout, fine: Sp.Layout.fine(y)) -> Sp.Le(1n, Rt.Layout.grow(y)):
  (_, (_, (_, (_, (a, _))))) = fine
  M.lt.to(0n, Rt.Layout.grow(y), a)

def fine.slack(+y: Rt.Layout, fine: Sp.Layout.fine(y)) -> Sp.Le(Rt.Layout.slack(y), U32.to_nat(Sp.Ask.most())):
  (_, (_, (_, (_, (_, (a, _)))))) = fine
  a

# there are steps for the whole memory, and for a grow of each page
def steps.up(+g: Hp.Eng, +q: Nat, +h: Rm.Enough(g, q)) -> Rm.Enough(g, 1n+q):
  K.le.succ(4n+Nat.mul(Hp.Eng.max(g), Nt.Page.words()), q, h)

def steps.max(+g: Hp.Eng, +q: Nat, +h: Rm.Enough(g, q)) -> Sp.Le(2n+Hp.Eng.max(g), q):
  K.le.trans(2n+Hp.Eng.max(g), 4n+Hp.Eng.max(g), q, L.le.up(2n, 2n+Hp.Eng.max(g)), Rm.enough.max(Hp.Eng.max(g), Nt.Page.words(), q, {==}, h))

def enough.later(+g: Hp.Eng, +h: Hp.Eng, +q: Nat, gr: En.Grown(g, h), e: Rm.Enough(g, q)) -> Rm.Enough(h, q):
  %Equal.sym(Nat, Hp.Eng.max(h), Hp.Eng.max(g), Re.max.later(g, h, gr)) : Sp.Le(4n+Nat.mul(_, Nt.Page.words()), q)
  e

# when dn is True, all cells of the old space move
def Fresh(dn: Bool, +y: Rt.Layout, +b: Nat) -> Data:
  match dn:
    case True{}:
      {b == Rt.Layout.old(y) : Nat}
    case False{}:
      Unit

# The whole function
# ------------------

def Code.major(+y: Rt.Layout) -> Nt.Ins:
  Nt.Ins.let{Rt.Reg(Nt.Reg.top()), Nt.Ins.let{Rt.Reg(Nt.Reg.from()), Nt.Ins.call{Rt.Rt.ensure(), [Rt.Plus(Rt.Plus(Rt.L(3n), Rt.L(1n)), Rt.Span(Rt.L(4n), Rt.L(3n)))],
    Rt.If1(Nt.Test.none{}, Rt.L(5n), Rt.Ret(Nt.Wd.none{}), Nt.Ins.call{Rt.Rt.copy(), [Rt.L(0n), Rt.L(3n), Rt.L(1n)], Code.scan(y)})}}}

# the address that it asks for
def Major.arg(+n: Nat, +t: Nat, +b: Nat) -> Nat:
  Nat.add(Nat.sub(t, b), Nat.add(n, t))

def ask.few(+n: Nat, +few: Sp.Le(n, 40n)) -> Sp.Le(n, U32.to_nat(Sp.Ask.most())):
  Nm.le.trans(n, U32.to_nat(40), U32.to_nat(Sp.Ask.most()), few, Nm.lit.le(40, Sp.Ask.most(), {==}))

def roots.fit(+n: Nat, +t: Nat, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +few: Sp.Le(n, 40n), +te: Sp.Le(t, end)) -> {Nt.Nat.fits(Nat.add(n, t)) == True{} : Bool}:
  Ft.near(Nat.add(n, t), end, c, Rm.room.two(n, t, end, U32.to_nat(Sp.Ask.most()), ask.few(n, few), te))

def major.exp(+n: Nat, +t: Nat, +b: Nat, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +few: Sp.Le(n, 40n), +te: Sp.Le(t, end), +bt: Sp.Le(b, t)) ->
  {Nt.Wds.cons(Nt.Exp.op.run(Nt.Op.plus{}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{t}, Nt.Wd.num{n}), Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{t}, Nt.Wd.adr{b})), Some{Nil{}}) == Some{[Nt.Wd.adr{Major.arg(n, t, b)}]} : Maybe<&2, List<&2, Nt.Wd>>}:
  +d = Nat.sub(t, b)
  +de = K.le.trans(d, t, end, Sl.sub.le(t, b, bt), te)
  +p1 = Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{t}, Nt.Wd.num{n})
  +p2 = Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{t}, Nt.Wd.adr{b})
  Ps.one(Nt.Exp.op.run(Nt.Op.plus{}, p1, p2), Nt.Wd.adr{Major.arg(n, t, b)}, Sl.both(Nt.Op.plus{}, p1, p2, Nt.Wd.adr{Nat.add(n, t)}, Nt.Wd.num{d}, Some{Nt.Wd.adr{Major.arg(n, t, b)}},
    O.plus(t, n, roots.fit(n, t, end, c, few, te)), O.span(t, b, bt, Ft.below(d, end, c, de)),
    O.plus(Nat.add(n, t), d, Ft.near(Nat.add(d, Nat.add(n, t)), end, c, Rm.room.sum(d, n, t, end, U32.to_nat(Sp.Ask.most()), de, ask.few(n, few), te)))))

def Regs.rest(+y: Rt.Layout, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd) -> Sp.Regs:
  Rm.Rest.regs(y, Rm.Rest{from, to, top, full, end, next})

# how the old space is before it: its young cells start at b, and they have room for the n
# roots among them
def Aged(+y: Rt.Layout, +cs: List<&2, Sp.Spot>, +n: Nat, +t: Nat, +b: Nat) -> Data:
  Sp.And(Sp.Spots.aged(cs, Rt.Layout.old(y), t, b), Sp.Le(Nat.add(Mk.Size(Yo.Young(cs)), Nat.add(n, b)), t))

# Rt.major with the roots at r, in the old space
def Majored(+y: Rt.Layout, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +k: Nat, +r: Nat, +n: Nat, +a: Nat, +m: List<&2, Nt.Wd>, +rg: Sp.Regs, +g: Hp.Eng, +xs: Sp.Tree, +fs: List<&2, Nt.Fun>) -> Data:
  Hp.Ex(Rm.Got, e => Sp.And({Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.major()}, [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}], Hp.State.of(m, rg, g), fs) == Rm.Got.res(e) : Nt.Res}, Rm.Got.is(y, lq, fl, dn, g, xs, a, e)))

def major.reach(+q: Nat, +y: Rt.Layout, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat, +good: Good(y, lq, fs, xs, a), +r: Nat, +m: List<&2, Nt.Wd>, +b: Nat, +to: Nt.Wd, +t: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +cs: List<&2, Sp.Spot>,
  +ok: En.Engine(g), +c: Ft.Cap(Sp.Pages.most(), end), +enough: Rm.Enough(g, q), +ag: Aged(y, cs, Sp.Tree.count(xs), t, b), +bt: Sp.Le(b, t), +te: Sp.Le(t, end), +hx: Sp.Holds.list(xs, m, Nil{}, cs, r), +wf: {Nt.Mem.get(m, Nt.Flat.at()) == fl : Nt.Wd}, +yo: Fresh(dn, y, b), +rn: Sp.Le(Nat.add(Sp.Tree.count(xs), r), t),
  +bd: Re.Bound(y, lq, g, full), +lt: Later(y, lq, b, a, t, end), +re: Re.Reach(y, lq, 1n+q, Major.arg(Sp.Tree.count(xs), t, b), m, Regs.rest(y, Nt.Wd.adr{b}, to, t, full, end, next), g, fs)) ->
  Ends(y, lq, fl, dn, g, xs, a, Code.major(y), 1n+q, [Nt.Wd.adr{r}, Nt.Wd.num{Sp.Tree.count(xs)}, Nt.Wd.num{a}], Hp.State.of(m, Regs.rest(y, Nt.Wd.adr{b}, to, t, full, end, next), g), fs):
  match good re:
    case Tuple{fine, Tuple{linked, Tuple{few, Tuple{asks, ask}}}} Inl{Tuple{+h, Tuple{+end1, Tuple{run, Tuple{+pg1, Tuple{+gr, Tuple{up, le}}}}}}}:
      +n = Sp.Tree.count(xs)
      +ok1 = Re.engine.later(g, h, gr, ok)
      +c1 = En.cap.of(h, end1, ok1, pg1)
      +e2 = Major.arg(n, t, b)
      +nt = K.le.trans(Nat.add(n, t), e2, end1, L.le.up(Nat.sub(t, b), Nat.add(n, t)), le)
      {\{Tuple: +e => \{Tuple: rst => got => (e, ((Nt.Wd.adr{t}, ({==}, (Nt.Wd.adr{b}, ({==}, ([Nt.Wd.adr{e2}], (Nt.Wd.num{0n}, (Hp.State.of(m, Regs.rest(y, Nt.Wd.adr{b}, to, t, full, end1, next), h), (major.exp(n, t, b, end, c, few, te, bt), (run, Inr{({==}, ([Nt.Wd.adr{r}, Nt.Wd.adr{t}, Nt.Wd.num{n}], (Nt.Wd.num{0n}, (Hp.State.of(Cp.Copied(n, m, r, t), Regs.rest(y, Nt.Wd.adr{b}, to, t, full, end1, next), h), ({==}, (Cp.copy.run(1n+q, n, m, Regs.rest(y, Nt.Wd.adr{b}, to, t, full, end1, next), h, fs, Fu.copy(y, fs, linked), r, t, end1, pg1, c1, (rn, nt), {\{Tuple: ages => _ => (+old = Rt.Layout.old(y); K.le.trans(2n, 4n, t, {==}, K.le.trans(4n, Rt.Layout.start(y), t, fine.start(y, fine), K.le.trans(Rt.Layout.start(y), old, t, K.le.add(Rt.Layout.start(y), Rt.Layout.nursery(y)), K.le.trans(old, b, t, K.p2.fst(Sp.Le(old, b), Sp.Le(b, t), Wr.aged.from(cs, old, t, b, ages)), bt))))); \{}} : @ag2: Aged(y, cs, n, t, b) -> Sp.Le(2n, t)}(ag), K.le.trans(n, end1, q, K.le.trans(n, Nat.add(n, t), end1, K.le.add(n, t), nt), K.le.trans(end1, 4n+end1, q, L.le.up(4n, end1), Rm.enough.end(q, end1, Nat.mul(Hp.Eng.max(h), Nt.Page.words()), enough.later(g, h, q, gr, enough), Rm.end.most(h, end1, ok1, pg1))))), rst))))))}))))))))), Rm.got.back(y, lq, fl, dn, g, h, xs, a, e, gr, got))); \{}}; \{}} : @rest2: Ends(y, lq, fl, dn, h, xs, a, Code.scan(y), 1n+q, [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}, Nt.Wd.adr{t}, Nt.Wd.adr{b}, Nt.Wd.num{0n}, Nt.Wd.num{0n}], Hp.State.of(Cp.Copied(n, m, r, t), Regs.rest(y, Nt.Wd.adr{b}, to, t, full, end1, next), h), fs) -> Ends(y, lq, fl, dn, g, xs, a, Code.major(y), 1n+q, [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}], Hp.State.of(m, Regs.rest(y, Nt.Wd.adr{b}, to, t, full, end, next), g), fs)}({\{Tuple: fine3 => \{Tuple: linked3 => \{Tuple: few3 => \{Tuple: asks3 => ask3 => \{Tuple: ages2 => sz => (+old3 = Rt.Layout.old(y); +n4 = Sp.Tree.count(xs); +ys = Yo.Young(cs); +rest = Yo.Under(cs); +ens = Nat.add(Mk.Size(ys), Nat.add(n4, t)); +m1 = Cp.Copied(n4, m, r, t); +fy = Yo.parts.young(cs, old3, t, b, ages2); +shut = Yo.parts.under(cs, old3, t, b, ages2); +fr = Wr.aged.from(cs, old3, t, b, ages2); +ob = K.p2.fst(Sp.Le(old3, b), Sp.Le(b, t), fr); +bt2 = K.p2.snd(Sp.Le(old3, b), Sp.Le(b, t), fr); +fo = K.le.trans(4n, Rt.Layout.start(y), old3, fine.start(y, fine3), K.le.add(Rt.Layout.start(y), Rt.Layout.nursery(y))); +keeps = Hp.put(m, Nil{}, cs, Hp.Mem.words(n4, m, r), t, K.le.trans(4n, old3, t, fo, K.le.trans(old3, b, t, ob, bt2)), Unit{}, Wr.aged.above(cs, old3, t, b, ages2, t, List.length(&2, Nt.Wd, Hp.Mem.words(n4, m, r)), K.le.refl(t))); +h0 = Li.list.put(xs, m, Nil{}, cs, r, m1, Nil{}, cs, t, keeps, Li.words.put(n4, m, r, m, t), hx); +h1 = Yo.turn(xs, m1, ys, rest, old3, b, t, fy, shut, Sp.At.list{t}, (%Equal.sym(List<&2, Sp.Spot>, Kp.app(ys, rest), cs, Yo.parts.app(cs)) : Sp.Holds.list(xs, m1, Nil{}, _, t); h0 : Sp.Holds.list(xs, m1, Nil{}, Kp.app(ys, rest), t))); +ze = {In.Zone{b, t, t, Nat.add(n4, t), ens, ys, rest, xs, fl} : In.Zone}; +v = {Lk.Env{Rt.Layout.start(y), Rt.Layout.lim(y), full, end1, next, h, fs, end1} : Lk.Env}; +se = Rm.enough.end(1n+q, end1, Nat.mul(Hp.Eng.max(h), Nt.Page.words()), steps.up(h, q, enough.later(g, h, q, gr, enough)), Rm.end.most(h, end1, ok1, pg1)); +ee = L.le([Mk.Size(ys), n4, t, b, Nat.sub(t, b), end1], [L.F{L.P{L.V{0n}, L.P{L.V{1n}, L.V{3n}}}, L.V{2n}}, L.F{L.V{2n}, L.P{L.V{4n}, L.V{3n}}}, L.F{L.P{L.V{4n}, L.P{L.V{1n}, L.V{2n}}}, L.V{5n}}], L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.V{5n}, (sz, (L.le.rev(t, Nat.add(Nat.sub(t, b), b), Equal.trans(Nat, Nat.add(Nat.sub(t, b), b), Nat.add(b, Nat.sub(t, b)), t, K.add.comm(Nat.sub(t, b), b), K.le.sub(b, t, bt2))), (le, {==})))); +fuel = L.le([t, ens, q, end1], [L.F{L.V{1n}, L.V{3n}}, L.F{L.P{L.C{4n}, L.V{3n}}, L.P{L.C{1n}, L.V{2n}}}], L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.P{L.C{1n}, L.V{2n}}, L.V{0n}}, (ee, (se, {==}))); {\{Tuple: +fine2 => \{Tuple: linked2 => \{Tuple: few2 => \{Tuple: asks2 => ask2 => \{Tuple: +m2 => \{Tuple: +top => \{Tuple: +ns => \{Tuple: +zs => \{Tuple: run1 => \{Tuple: \{Tuple: f2 => \{Tuple: hx2 => \{Tuple: hz => \{Tuple: +fit => \{Tuple: +sum => \{Tuple: tens => pz => le2 => (+old2 = Rt.Layout.old(y); +n3 = Sp.Tree.count(xs); +x = Nat.sub(t, b); +u = Nat.sub(top, t); +cz = Sp.Tree.count(zs); +m3 = Lw.Slid(cz, x, b, t, m2); +te2 = K.le.trans(top, Nat.add(Mk.Size(ys), Nat.add(n3, t)), end1, tens, ee); +ntop = Wr.fit.le(ns, Nat.add(n3, t), top, fit); +fit2 = Lw.fit.down(ns, t, Nat.add(n3, t), top, L.le.up(n3, t), fit); +tt = Wr.fit.le(ns, t, top, fit2); +ob2 = Wr.aged.le(rest, old2, b, b, Yo.shut.aged(rest, old2, b, shut)); +four = K.le.trans(4n, old2, b, K.le.trans(4n, Rt.Layout.start(y), old2, fine.start(y, fine2), K.le.add(Rt.Layout.start(y), Rt.Layout.nursery(y))), ob2); +ex = Equal.trans(Nat, Nat.add(x, b), Nat.add(b, x), t, K.add.comm(x, b), K.le.sub(b, t, bt2)); +ub = L.le([u, t, top, Mk.Size(ys), n3, b], [L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.F{L.V{2n}, L.P{L.V{3n}, L.P{L.V{4n}, L.V{1n}}}}, L.F{L.P{L.V{3n}, L.P{L.V{4n}, L.V{5n}}}, L.V{1n}}], L.P{L.V{0n}, L.V{5n}}, L.V{1n}, (L.eq.le(Nat.add(u, t), top, Equal.trans(Nat, Nat.add(u, t), Nat.add(t, u), top, K.add.comm(u, t), K.le.sub(t, top, tt))), (tens, (sz, {==})))); +nz = L.le.cancel(t, n3, cz, L.le([t, n3, cz, top], [L.F{L.P{L.V{1n}, L.V{0n}}, L.V{3n}}, L.F{L.V{3n}, L.P{L.V{2n}, L.V{0n}}}], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{0n}, L.V{2n}}, (ntop, (L.le.rev(top, Nat.add(cz, t), sum), {==})))); +cze = K.le.trans(cz, top, end1, (%sum : Sp.Le(cz, _); K.le.add(cz, t) : Sp.Le(cz, top)), te2); +hold3 = Lw.slid.list(xs, zs, x, b, t, top, m2, ns, rest, old2, four, ex, fit2, shut, hz, sum, hx2, nz); +hold4 = Lw.slid.list(zs, zs, x, b, t, top, m2, ns, rest, old2, four, ex, fit2, shut, hz, sum, hz, K.le.refl(cz)); +dense = By.bool(dn, dn2 => @fr2: Fresh(dn2, y, b) -> Rm.Dense(dn2, y, m3, Kp.app(Lw.Shift.spots(x, ns), rest), Nat.add(u, b), n3, b, xs), fr2 => (+e4 = {fr2 : {b == Rt.Layout.old(y) : Nat}}; %Equal.sym(Nat, b, Rt.Layout.old(y), e4) : Rm.Dense(True{}, y, m3, Kp.app(Lw.Shift.spots(x, ns), rest), Nat.add(u, _), n3, _, xs); (zs, ((%e4 : Sp.Holds.list(zs, m3, Nil{}, Kp.app(Lw.Shift.spots(x, ns), rest), _); hold4), (Equal.cong(Nat, Nat, k => Nat.add(k, Rt.Layout.old(y)), Sp.Tree.count(zs), u, Equal.sym(Nat, u, Sp.Tree.count(zs), Lw.sub.of(t, cz, top, Equal.trans(Nat, Nat.add(t, cz), Nat.add(cz, t), top, K.add.comm(t, cz), sum)))), (K.le.refl(Rt.Layout.old(y)), (L.le.right(n3, u, Rt.Layout.old(y), (%Equal.sym(Nat, u, Sp.Tree.count(zs), Lw.sub.of(t, cz, top, Equal.trans(Nat, Nat.add(t, cz), Nat.add(cz, t), top, K.add.comm(t, cz), sum))) : Sp.Le(n3, _); nz)), pz)))))), fr2 => Unit{})(yo); +rest3 = {(+n2 = Sp.Tree.count(xs); +u3 = Nat.sub(top, t); +x2 = Nat.sub(t, b); +qs = Lw.Shift.spots(x2, ns); +tt2 = K.le.trans(t, Nat.add(n2, t), top, L.le.up(n2, t), Wr.fit.le(ns, Nat.add(n2, t), top, fit)); +tu = K.le.sub(t, top, tt2); +eu = Equal.trans(Nat, Nat.add(u3, t), Nat.add(t, u3), top, K.add.comm(u3, t), tu); +ex2 = Equal.trans(Nat, Nat.add(x2, b), Nat.add(b, x2), t, K.add.comm(x2, b), K.le.sub(b, t, bt2)); +f3 = {(+xt = {(%ex2 : Sp.Le(x2, _); K.le.add(x2, b)) : Sp.Le(x2, t)}; +xn = K.le.trans(x2, t, Nat.add(n2, t), xt, L.le.up(n2, t)); %down.eq(x2, n2, b, t, ex2) : Sp.Spots.fit(Lw.Shift.spots(x2, ns), _, Nat.add(u3, b)); %down.eq(x2, u3, b, t, ex2) : Sp.Spots.fit(Lw.Shift.spots(x2, ns), Nat.sub(Nat.add(n2, t), x2), _); Lw.fit.shift(ns, x2, Nat.add(n2, t), Nat.add(u3, t), xn, K.le.trans(x2, t, Nat.add(u3, t), xt, L.le.up(u3, t)), (%Equal.sym(Nat, Nat.add(u3, t), top, eu) : Sp.Spots.fit(ns, Nat.add(n2, t), _); fit : Sp.Spots.fit(ns, Nat.add(n2, t), Nat.add(u3, t))))) : Sp.Spots.fit(Lw.Shift.spots(x2, ns), Nat.add(n2, b), Nat.add(u3, b))}; (pg1, (c1, (ok1, (({==}, ({==}, Yo.join(qs, rest, Rt.Layout.old(y), b, Nat.add(n2, b), Nat.add(u3, b), f3, shut, L.le.up(n2, b)))), (K.le.trans(Nat.add(u3, b), t, end1, ub, K.le.trans(t, top, end1, tt2, te2)), (Wr.fit.le(qs, Nat.add(n2, b), Nat.add(u3, b), f3), By.bool.of(Nat.is_eq(b, Rt.Layout.old(y)), eq => Low.bound(y, lq, h, a, b, u3, Bool.pick(Nat, eq, Far(y, b, u3), full), end1), +same => {\{Sp.Lim.none: _ => _ => (Unit{}, Unit{}); \{Sp.Lim.most: +l => +w1221 => \{Tuple: o => \{Tuple: _ => r22 => \{Tuple: hw => ha => (%Equal.sym(Nat, b, Rt.Layout.old(y), K.eq.nat(b, Rt.Layout.old(y), same)) : Low.bound(y, Sp.Lim.most{l, w1221}, h, a, _, u3, Far(y, _, u3), end1); ((o, (Nd.need.full(l, Rt.Layout.old(y), Rt.Layout.slack(y), u3, L.le.cancel(t, u3, Nat.add(40n, l), L.le([u3, t, top, Sp.Tree.words(xs), Sp.Tree.count(xs), l], [L.F{L.P{L.V{1n}, L.V{0n}}, L.V{2n}}, L.F{L.V{2n}, L.P{L.V{3n}, L.P{L.V{4n}, L.V{1n}}}}, L.F{L.V{3n}, L.V{5n}}, L.F{L.V{4n}, L.C{40n}}], L.P{L.V{1n}, L.V{0n}}, L.P{L.V{1n}, L.P{L.C{40n}, L.V{5n}}}, (L.eq.le(Nat.add(t, u3), top, tu), (le2, (hw, (few2, {==}))))))), r22)), Inl{(ha, K.le.trans(Nat.add(u3, Rt.Layout.old(y)), Nat.add(Nt.Nat.half(u3), Nat.add(u3, Rt.Layout.old(y))), Far(y, Rt.Layout.old(y), u3), L.le.up(Nt.Nat.half(u3), Nat.add(u3, Rt.Layout.old(y))), L.le.up(Rt.Layout.slack(y), Nat.add(Nt.Nat.half(u3), Nat.add(u3, Rt.Layout.old(y))))))})); \{}}; \{}}; \{}}; \{}}} : @lq22: Sp.Lim -> @bd2: Re.Bound(y, lq22, h, full) -> @k2: Sp.Lim.asks(lq22, xs, a) -> Low.bound(y, lq22, h, a, b, u3, Far(y, b, u3), end1)}(lq, Re.bound.later(y, lq, g, h, full, gr, bd), asks2), +same => bound.later(y, lq, h, full, a, t, b, u3, end1, Re.bound.later(y, lq, g, h, full, gr, bd), {\{Sp.Lim.none: _ => Unit{}; \{Sp.Lim.most: _ => _ => \{Inl: +w1220 => Inl{w1220}; \{Inr: r2 => Inr{Rm.ready.le(y, Nat.add(a, t), Nat.add(a, t), end, end1, r2, K.le.refl(Nat.add(a, t)), up)}; \{}}}; \{}}} : @lq2: Sp.Lim -> @h2: Later(y, lq2, b, a, t, end) -> Later(y, lq2, b, a, t, end1)}(lq, lt), same, ub))))))))) : Rm.Rest.is(y, Low.rest(y, b, Nat.sub(top, t), full, end1, next), lq, h, Kp.app(Lw.Shift.spots(Nat.sub(t, b), ns), rest), b, xs, a)}; +se2 = Rm.enough.end(1n+q, end1, Nat.mul(Hp.Eng.max(h), Nt.Page.words()), steps.up(h, q, enough.later(g, h, q, gr, enough)), Rm.end.most(h, end1, ok1, pg1)); {\{Tuple: +e3 => \{Tuple: rest22 => got2 => (e3, ((Nt.Wd.adr{Nat.add(n3, t)}, (O.plus(t, n3, Ft.below(Nat.add(n3, t), end1, c1, K.le.trans(Nat.add(n3, t), top, end1, ntop, te2))), (Nt.Wd.adr{t}, ({==}, ([Nt.Wd.adr{t}], (Nt.Wd.num{0n}, (Hp.State.of(m2, Regs.major(y, b, t, top, full, end1, next), h), ({==}, (run1, ([Nt.Wd.adr{t}, Nt.Wd.adr{b}], (Nt.Wd.num{0n}, (Hp.State.of(m3, Regs.major(y, b, t, top, full, end1, next), h), ({==}, (Sl.slide.run(1n+q, cz, x, t, b, m2, Rt.Layout.start(y), Rt.Layout.lim(y), Nt.Wd.adr{b}, t, top, full, end1, next, h, fs, Fu.slide(y, fs, linked2), end1, pg1, c1, K.le.trans(2n, 4n, b, {==}, four), te2, bt2, {==}, Sl.sub.le(t, b, bt2), K.le.trans(t, top, end1, tt, te2), sum, K.le.trans(1n+cz, 4n+end1, 1n+q, K.le.trans(1n+cz, 1n+end1, 4n+end1, cze, L.le.up(3n, 1n+end1)), se2), Dw.words.of(zs, x, t, top, m2, ns, rest, t, fit2, Yo.shut.out(rest, old2, b, t, top, top, shut, bt2, K.le.trans(b, t, top, bt2, tt)), K.le.trans(4n, b, t, four, bt2), hz)), rest22)))))))))))))), got2)); \{}}; \{}} : @low2: Ends(y, lq, fl, dn, h, xs, a, Code.low(y), 1n+q, [Nt.Wd.adr{r}, Nt.Wd.num{n3}, Nt.Wd.num{a}, Nt.Wd.adr{t}, Nt.Wd.adr{b}, Nt.Wd.num{0n}, Nt.Wd.num{0n}, Nt.Wd.num{0n}, Nt.Wd.num{0n}], Hp.State.of(m3, Regs.major(y, b, t, top, full, end1, next), h), fs) -> Ends(y, lq, fl, dn, h, xs, a, Code.scan(y), 1n+q, [Nt.Wd.adr{r}, Nt.Wd.num{n3}, Nt.Wd.num{a}, Nt.Wd.adr{t}, Nt.Wd.adr{b}, Nt.Wd.num{0n}, Nt.Wd.num{0n}], Hp.State.of(m1, Sp.Regs{Rt.Layout.start(y), Rt.Layout.lim(y), Nt.Wd.adr{b}, to, t, full, end1, next}, h), fs)}({\{Tuple: +e22 => \{Tuple: run2 => got3 => (+u2 = Nat.sub(top, t); +uu = K.le.trans(u2, top, end1, Sl.sub.le(top, t, tt), te2); (e22, ((Nt.Wd.num{u2}, (O.span(top, t, tt, Ft.below(u2, end1, c1, uu)), (Nt.Wd.adr{Nat.add(u2, b)}, (O.plus(b, u2, Ft.below(Nat.add(u2, b), end1, c1, K.le.trans(Nat.add(u, b), t, end1, ub, K.le.trans(t, top, end1, tt, te2)))), (Nt.Wd.adr{Wide(y, b, u2)}, (wider.exp(y, Nat.add(u2, b), u2, end1, c1, fine.slack(y, fine2), K.le.trans(u2, end1, Nat.add(end1, end1), uu, K.le.add(end1, end1)), K.le.trans(Nat.add(u, b), t, end1, ub, K.le.trans(t, top, end1, tt, te2)), K.le.trans(Rt.Layout.old(y), b, Nat.add(u2, b), ob2, L.le.up(u2, b))), (Nt.Wd.adr{Full.of(y, b, u2, full)}, ((%Equal.sym(Maybe<&2, Nt.Wd>, Far.exp(y, b, u2), Some{Nt.Wd.adr{Far(y, b, u2)}}, (+h22 = Nt.Nat.half(u2); +he2 = K.le.trans(h22, u2, end1, half.less(u2), uu); +p = Nt.Op.run(Nt.Op.half{}, Nt.Wd.num{u2}, Hd.any()); Mv.with(Nt.Op.plus{}, Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{Nat.add(u2, b)}}, p), Nt.Wd.adr{Nat.add(h22, Nat.add(u2, b))}, Nt.Wd.num{Rt.Layout.slack(y)}, Some{Nt.Wd.adr{Far(y, b, u2)}}, Mv.with.at(Nt.Op.plus{}, p, Nt.Wd.adr{Nat.add(u2, b)}, Nt.Wd.num{h22}, Some{Nt.Wd.adr{Nat.add(h22, Nat.add(u2, b))}}, O.half(u2, Hd.any(), Ft.below(h22, end1, c1, he2)), O.plus(Nat.add(u2, b), h22, Ft.near(Nat.add(h22, Nat.add(u2, b)), end1, c1, low.two(h22, Nat.add(u2, b), end1, U32.to_nat(Sp.Ask.most()), he2, K.le.trans(Nat.add(u, b), t, end1, ub, K.le.trans(t, top, end1, tt, te2)))))), O.plus(Nat.add(h22, Nat.add(u2, b)), Rt.Layout.slack(y), Ft.near(Nat.add(Rt.Layout.slack(y), Nat.add(h22, Nat.add(u2, b))), end1, c1, L.le([Rt.Layout.slack(y), h22, Nat.add(u2, b), end1, U32.to_nat(Sp.Ask.most())], [L.F{L.V{0n}, L.V{4n}}, L.F{L.V{1n}, L.V{3n}}, L.F{L.V{2n}, L.V{3n}}], L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.V{4n}, L.P{L.V{3n}, L.V{3n}}}, (fine.slack(y, fine2), (he2, (K.le.trans(Nat.add(u, b), t, end1, ub, K.le.trans(t, top, end1, tt, te2)), {==}))))))))) : {Nt.Exp.if.run(Some{Nat.is_eq(b, Rt.Layout.old(y))}, _, Some{Nt.Wd.adr{full}}) == Some{Nt.Wd.adr{Full.of(y, b, u2, full)}} : Maybe<&2, Nt.Wd>}; Fe.pick.run(Nat.is_eq(b, Rt.Layout.old(y)), Far(y, b, u2), full)), ([Nt.Wd.adr{b}, Nt.Wd.num{a}], ({==}, run2)))))))))), got3))); \{}}; \{}} : @rm2: Rm.Roomed(y, lq, fl, dn, 1n+q, b, a, m3, Rm.Rest{Nt.Wd.adr{b}, Nt.Wd.adr{Wide(y, b, Nat.sub(top, t))}, Nat.add(Nat.sub(top, t), b), Full.of(y, b, Nat.sub(top, t), full), end1, next}, h, xs, fs) -> Ends(y, lq, fl, dn, h, xs, a, Code.low(y), 1n+q, [Nt.Wd.adr{r}, Nt.Wd.num{n3}, Nt.Wd.num{a}, Nt.Wd.adr{t}, Nt.Wd.adr{b}, Nt.Wd.num{0n}, Nt.Wd.num{0n}, Nt.Wd.num{0n}, Nt.Wd.num{0n}], Hp.State.of(m3, Regs.major(y, b, t, top, full, end1, next), h), fs)}(Rm.room.run(q, y, fine2, lq, fl, dn, fs, Fu.room(y, fs, linked2), Fu.ensure(y, fs, linked2), fine.grow(y, fine2), b, a, ask2, m3, Low.rest(y, b, u, full, end1, next), h, Kp.app(Lw.Shift.spots(x, ns), rest), xs, hold3, flat.low(m2, Sl.Shift.words(x, t, Hp.Mem.words(cz, m2, t)), b, fl, K.le.trans(2n, 4n, b, {==}, four), f2), dense, rest3, fine.spare(y, fine2), steps.max(h, q, enough.later(g, h, q, gr, enough)), M.le.or(a, Nat.sub(Rt.Layout.nursery(y), Rt.Layout.spare(y))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @+good2: Good(y, lq, fs, xs, a) -> @+all2: Al.All(Lk.Env{Rt.Layout.start(y), Rt.Layout.lim(y), full, end1, next, h, fs, end1}, In.Zone{b, t, t, Nat.add(Sp.Tree.count(xs), t), Nat.add(Mk.Size(ys), Nat.add(Sp.Tree.count(xs), t)), ys, rest, xs, fl}, 1n+q, m1) -> Ends(y, lq, fl, dn, h, xs, a, Code.scan(y), 1n+q, [Nt.Wd.adr{r}, Nt.Wd.num{Sp.Tree.count(xs)}, Nt.Wd.num{a}, Nt.Wd.adr{t}, Nt.Wd.adr{b}, Nt.Wd.num{0n}, Nt.Wd.num{0n}], Hp.State.of(m1, Sp.Regs{Rt.Layout.start(y), Rt.Layout.lim(y), Nt.Wd.adr{b}, to, t, full, end1, next}, h), fs)}((fine3, (linked3, (few3, (asks3, ask3)))), Al.scan.all(1n+q, v, ze, m1, (pg1, (c1, (Fu.scan(y, fs, linked3), (Fu.move(y, fs, linked3), (Fu.copy(y, fs, linked3), Fu.follow(y, fs, linked3)))))), (K.le.trans(4n, old3, b, fo, ob), (fy, ((K.le.refl(t), Yo.shut.out(rest, old3, b, b, t, t, shut, K.le.refl(b), bt2)), L.le.up(n4, t)))), (flat.low(m, Hp.Mem.words(n4, m, r), t, fl, K.le.trans(2n, 4n, t, {==}, K.le.trans(4n, old3, t, fo, K.le.trans(old3, b, t, ob, bt2))), wf), ({==}, (h1, K.le.refl(ens)))), (ee, fuel)))); \{}}; \{}}; \{}}; \{}}; \{}} : @+good3: Good(y, lq, fs, xs, a) -> @+ag3: Aged(y, cs, Sp.Tree.count(xs), t, b) -> Ends(y, lq, fl, dn, h, xs, a, Code.scan(y), 1n+q, [Nt.Wd.adr{r}, Nt.Wd.num{Sp.Tree.count(xs)}, Nt.Wd.num{a}, Nt.Wd.adr{t}, Nt.Wd.adr{b}, Nt.Wd.num{0n}, Nt.Wd.num{0n}], Hp.State.of(Cp.Copied(Sp.Tree.count(xs), m, r, t), Regs.rest(y, Nt.Wd.adr{b}, to, t, full, end1, next), h), fs)}((fine, (linked, (few, (asks, ask)))), ag))
    case Tuple{_, Tuple{_, Tuple{few, _}}} Inr{Tuple{h, Tuple{end1, Tuple{run, Tuple{gr, Tuple{no, why}}}}}}:
      +n = Sp.Tree.count(xs)
      +rg1 = Regs.rest(y, Nt.Wd.adr{b}, to, t, full, end1, next)
      (Rm.Got.full{m, rg1, h}, ((Nt.Wd.adr{t}, ({==}, (Nt.Wd.adr{b}, ({==}, ([Nt.Wd.adr{Major.arg(n, t, b)}], (Nt.Wd.none{}, (Hp.State.of(m, rg1, h), (major.exp(n, t, b, end, c, few, te, bt), (run,
        Inl{({==}, (Nt.Wd.none{}, ({==}, {==})))}))))))))), (gr, (no, why))))

def major.run(+q: Nat, +y: Rt.Layout, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat, +good: Good(y, lq, fs, xs, a), +r: Nat, +m: List<&2, Nt.Wd>, +b: Nat, +to: Nt.Wd, +t: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +cs: List<&2, Sp.Spot>,
  +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +ok: En.Engine(g), +c: Ft.Cap(Sp.Pages.most(), end), +enough: Rm.Enough(g, q), +ag: Aged(y, cs, Sp.Tree.count(xs), t, b), +te: Sp.Le(t, end), +hx: Sp.Holds.list(xs, m, Nil{}, cs, r), +wf: {Nt.Mem.get(m, Nt.Flat.at()) == fl : Nt.Wd}, +yo: Fresh(dn, y, b),
  +rn: Sp.Le(Nat.add(Sp.Tree.count(xs), r), t), +bd: Re.Bound(y, lq, g, full), +lt: Later(y, lq, b, a, t, end), +room: Re.Roomy(y, lq, g, Major.arg(Sp.Tree.count(xs), t, b))) ->
  Majored(y, lq, fl, dn, 2n+q, r, Sp.Tree.count(xs), a, m, Regs.rest(y, Nt.Wd.adr{b}, to, t, full, end, next), g, xs, fs):
  (fine, (linked, _)) = good
  (ages, _) = ag
  +rg = Regs.rest(y, Nt.Wd.adr{b}, to, t, full, end, next)
  +bt = K.p2.snd(Sp.Le(Rt.Layout.old(y), b), Sp.Le(b, t), Wr.aged.from(cs, Rt.Layout.old(y), t, b, ages))
  {\{Tuple: +e => \{Tuple: run => got => (e, (D.fun.run(Rt.Fun.major(y), 1n+q, [Nt.Wd.adr{r}, Nt.Wd.num{Sp.Tree.count(xs)}, Nt.Wd.num{a}], Hp.State.of(m, rg, g), fs, Rm.Got.res(e), Fu.major(y, fs, linked), {==}, run), got)); \{}}; \{}} : @h2: Ends(y, lq, fl, dn, g, xs, a, Code.major(y), 1n+q, [Nt.Wd.adr{r}, Nt.Wd.num{Sp.Tree.count(xs)}, Nt.Wd.num{a}], Hp.State.of(m, rg, g), fs) -> Majored(y, lq, fl, dn, 1n+(1n+q), r, Sp.Tree.count(xs), a, m, rg, g, xs, fs)}(major.reach(q, y, lq, fl, dn, fs, xs, a, good, r, m, b, to, t, full, end, next, g, cs, ok, c, enough, ag, bt, te, hx, wf, yo, rn, bd, lt, Re.reach.eng(1n+q, y, lq, fs, Fu.ensure(y, fs, linked), fine.grow(y, fine), Major.arg(Sp.Tree.count(xs), t, b), m, rg, g, pg, ok, K.le.succ(2n+Hp.Eng.max(g), q, steps.max(g, q, enough)), room)))
