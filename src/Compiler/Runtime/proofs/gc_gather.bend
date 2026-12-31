# collector: Rt.gather
# ====================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_mem.bend as M
import ./gc_keep.bend as Kp
import ./gc_write.bend as Wr
import ./gc_does.bend as D
import ./gc_ops.bend as O
import ./gc_fits.bend as Ft
import ./gc_move.bend as Mv
import ./gc_inv.bend as In
import ./gc_pass.bend as Ps
import ./gc_look.bend as Lk
import ./gc_done.bend as Dn
import ./gc_all.bend as Al
import ./gc_slide.bend as Sl
import ./gc_low.bend as Lw
import ./gc_ensure.bend as En
import ./gc_need.bend as Nd
import ./gc_reach.bend as Re
import ./gc_room.bend as Rm
import ./gc_funs.bend as Fu
import ./gc_major.bend as Mj
import ./gc_sim.bend as Sm
import ./gc_marks.bend as Mk
import ./gc_young.bend as Yo
import ./gc_free.bend as Fe
import ./gc_core.bend as Cr
import ./gc_lows.bend as Lws
import ../../../Shared/proofs/nums.bend as Nu

def below(+y: Rt.Layout, +m: List<&2, Nt.Wd>, +fl: Lws.Low, +r: Nat, h: Lws.Low.rooted(y, m, fl, r)) -> Lws.Low.below(y, m, fl):
  (b, _) = h
  b

# After the scan of the nursery
# -----------------------------

def Go.room() -> Nt.Ins:
  Rt.Go(Rt.Rt.room(), [Rt.L(0n), Rt.L(2n)])

def Go.major() -> Nt.Ins:
  Rt.Go(Rt.Rt.major(), [Rt.L(0n), Rt.L(1n), Rt.L(2n)])

# the old space ends past the limit: the memory for a later collection of all cells is asked
# for
def Code.check(+y: Rt.Layout) -> Nt.Ins:
  +top = Rt.Reg(Nt.Reg.top())
  Nt.Ins.call{Rt.Rt.ensure(), [Rt.Plus(Rt.Plus(top, Rt.Span(Rt.A(Rt.Layout.old(y)), top)), Nt.Exp.op{Nt.Op.add{}, Nt.Exp.op{Nt.Op.add{}, Rt.L(2n), Rt.L(2n)}, Rt.N(Rt.Layout.again(y))})],
    Rt.If1(Nt.Test.none{}, Rt.L(7n), Nt.Ins.set{Nt.Reg.from(), Rt.A(Rt.Layout.old(y)), Go.major()}, Rt.Lt(top, Rt.L(5n), Go.room(), Go.major()))}

def Code.after(+y: Rt.Layout) -> Nt.Ins:
  Nt.Ins.set{Nt.Reg.hp(), Rt.A(Rt.Layout.start(y)), Nt.Ins.set{Nt.Reg.from(), Rt.L(4n), Nt.Ins.set{Nt.Reg.to(), Rt.L(5n),
    Rt.Lt(Rt.Reg(Nt.Reg.top()), Rt.L(3n), Go.room(), Code.check(y))}}}

# the registers after the scan, and with an empty nursery
def Regs.after(+y: Rt.Layout, +hp: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd) -> Sp.Regs:
  Sp.Regs{hp, Rt.Layout.lim(y), Nt.Wd.adr{Rt.Layout.start(y)}, Nt.Wd.adr{hp}, top, full, end, next}

def Rest.after(+b: Nat, +c: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd) -> Rm.Rest:
  Rm.Rest{Nt.Wd.adr{b}, Nt.Wd.adr{c}, top, full, end, next}

# the state with them
def St(+y: Rt.Layout, +m: List<&2, Nt.Wd>, +b: Nat, +c: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng) -> Nt.State:
  Hp.State.of(m, Rm.Rest.regs(y, Rest.after(b, c, top, full, end, next)), g)

# the words of the call: v is the limit, and b and c were in Reg.from and Reg.to
def Ls(+r: Nat, +n: Nat, +a: Nat, +v: Nat, +b: Nat, +c: Nat) -> List<&2, Nt.Wd>:
  [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}, Nt.Wd.adr{v}, Nt.Wd.adr{b}, Nt.Wd.adr{c}, Nt.Wd.num{0n}]

# the collection of the old space can not need more: the roots were put at r, when the
# nursery had used words
def Both(+used: Nat, +r: Nat, +old: Nat, +end: Nat) -> Data:
  Sp.Le(Nat.add(Nat.add(Nat.add(used, Nat.add(Nu.n40(), r)), Nat.add(used, Nat.add(Nu.n40(), r))), Nu.n40()), Nat.add(old, end))

# the old space and its room ended at r, as today; or the memory up to end is there
def Rooted(+y: Rt.Layout, lq: Sp.Lim, +used: Nat, +r: Nat, +full: Nat, +end: Nat) -> Data:
  match lq:
    case Sp.Lim.none{}:
      Unit
    case Sp.Lim.most{_, +a0}:
      Sp.Alt(Sp.Le(r, Nat.add(Rt.Layout.spare(y), Nat.add(a0, full))), Both(used, r, Rt.Layout.old(y), end))

def both.later(+used: Nat, +r: Nat, +old: Nat, +end: Nat, +end2: Nat, +h: Both(used, r, old, end), +up: Sp.Le(end, end2)) -> Both(used, r, old, end2):
  +t = {L.P{L.V{0n}, L.P{L.C{Nu.n40()}, L.V{1n}}} : L.E}
  L.lin([used, r, old, end, end2], L.P{L.P{t, t}, L.C{Nu.n40()}}, L.P{L.V{2n}, L.V{4n}}, [L.F{L.P{L.P{t, t}, L.C{Nu.n40()}}, L.P{L.V{2n}, L.V{3n}}}, L.F{L.V{3n}, L.V{4n}}], (h, (up, Unit{})), {==})

def rooted.later(+y: Rt.Layout, lq: Sp.Lim, +used: Nat, +r: Nat, +full: Nat, +end: Nat, +end2: Nat, h: Rooted(y, lq, used, r, full, end), +up: Sp.Le(end, end2)) -> Rooted(y, lq, used, r, full, end2):
  match lq h:
    case Sp.Lim.none{} _:
      Unit{}
    case Sp.Lim.most{_, _} Inl{a}:
      Inl{a}
    case Sp.Lim.most{_, _} Inr{b}:
      Inr{both.later(used, r, Rt.Layout.old(y), end, end2, b, up)}

# what Rt.major asks for is there then
def both.major(+used: Nat, +r: Nat, +old: Nat, +end: Nat, +n: Nat, +t: Nat, +d: Nat, +h: Both(used, r, old, end), +few: Sp.Le(n, Nu.n40()), +ft: Sp.Le(t, Nat.add(used, Nat.add(n, r))), +fd: Sp.Le(Nat.add(old, d), t)) -> Sp.Le(Nat.add(d, Nat.add(n, t)), end):
  +x = {L.P{L.V{0n}, L.P{L.C{Nu.n40()}, L.V{1n}}} : L.E}
  +fn = {L.F{L.V{4n}, L.C{Nu.n40()}} : L.F}
  +tt = {L.F{L.V{5n}, L.P{L.V{0n}, L.P{L.V{4n}, L.V{1n}}}} : L.F}
  L.lin([used, r, old, end, n, t, d], L.P{L.V{6n}, L.P{L.V{4n}, L.V{5n}}}, L.V{3n}, [L.F{L.P{L.P{x, x}, L.C{Nu.n40()}}, L.P{L.V{2n}, L.V{3n}}}, fn, fn, fn, tt, tt, L.F{L.P{L.V{2n}, L.V{6n}}, L.V{5n}}],
    (h, (few, (few, (few, (ft, (ft, (fd, Unit{}))))))), {==})

def asks.room(+y: Rt.Layout, lq: Sp.Lim, +xs: Sp.Tree, +a: Nat, +top: Nat, +full: Nat, +end: Nat, k: Sp.Lim.asks(lq, xs, a), lt: Sp.Le(1n+top, full)) -> Rm.Asks(y, lq, a, top, full, end):
  match lq k:
    case Sp.Lim.none{} _:
      Unit{}
    case Sp.Lim.most{_, _} Tuple{_, ha}:
      Inl{(ha, K.le.trans(top, 1n+top, full, K.le.succ(top, top, K.le.refl(top)), lt))}

def roomy.major(+y: Rt.Layout, lq: Sp.Lim, +g: Hp.Eng, +n: Nat, +r: Nat, +used: Nat, +top: Nat, +full: Nat, +end: Nat, pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, b: Re.Bound(y, lq, g, full), k: Rooted(y, lq, used, r, full, end),
  few: Cr.Few(lq, n), +fu: Sp.Le(used, Rt.Layout.nursery(y)), +ft: Sp.Le(top, Nat.add(used, Nat.add(n, r))), +ot: Sp.Le(Rt.Layout.old(y), top)) -> Re.Roomy(y, lq, g, Mj.Major.arg(n, top, Rt.Layout.old(y))):
  match lq pg b k few:
    case Sp.Lim.none{} _ _ _ _:
      Unit{}
    case Sp.Lim.most{+l, +a0} _ Tuple{e, f} Inl{fr} few:
      Inr{(e, Nd.need.major(l, a0, Rt.Layout.old(y), Rt.Layout.spare(y), Rt.Layout.slack(y), Rt.Layout.nursery(y), Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), Nt.Nat.half(Nat.add(Nu.n40(), l)), Nat.mul(Hp.Eng.max(g), Nt.Page.words()), full, f, r, used, n, top,
        Nat.sub(top, Rt.Layout.old(y)), fr, fu, few, ft, L.le.eq(Nat.add(Rt.Layout.old(y), Nat.sub(top, Rt.Layout.old(y))), top, K.le.sub(Rt.Layout.old(y), top, ot))))}
    case Sp.Lim.most{_, _} p _ Inr{h} few:
      +d = Nat.sub(top, Rt.Layout.old(y))
      Inl{(%p : Sp.Le(Nat.add(d, Nat.add(n, top)), _); both.major(used, r, Rt.Layout.old(y), end, n, top, d, h, few, ft, L.le.eq(Nat.add(Rt.Layout.old(y), d), top, K.le.sub(Rt.Layout.old(y), top, ot)))
        : Sp.Le(Nat.add(d, Nat.add(n, top)), Nat.mul(Hp.Eng.pages(g), Nt.Page.words())))}

# The words of the code
# ---------------------

# the address up to which the memory is wanted: room for a words, and for the next
# collection of the old space
def Late.arg(+y: Rt.Layout, +a: Nat, +top: Nat) -> Nat:
  Nat.add(Nat.add(Rt.Layout.again(y), Nat.add(a, a)), Nat.add(Nat.sub(top, Rt.Layout.old(y)), top))

def late.sum(+x: Nat, +d: Nat, +top: Nat, +end: Nat, +w: Nat, +hx: Sp.Le(x, w), +hd: Sp.Le(d, end), +ht: Sp.Le(top, end)) -> Sp.Le(Nat.add(x, Nat.add(d, top)), Nat.add(w, Nat.add(end, end))):
  L.le.both(x, w, Nat.add(d, top), Nat.add(end, end), hx, L.le.both(d, end, top, end, hd, ht))

def late.one(+x: Nat, +end: Nat, +w: Nat, +hx: Sp.Le(x, w)) -> Sp.Le(x, Nat.add(w, Nat.add(end, end))):
  K.le.trans(x, w, Nat.add(w, Nat.add(end, end)), hx, K.le.add(w, Nat.add(end, end)))

def late.twice(+ag: Nat, +x: Nat, +end: Nat, +w: Nat, +hx: Sp.Le(Nat.add(ag, x), w)) -> Sp.Le(x, Nat.add(w, Nat.add(end, end))):
  late.one(x, end, w, K.le.trans(x, Nat.add(ag, x), w, L.le.up(ag, x), hx))

def late.exp(+y: Rt.Layout, +a: Nat, +top: Nat, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +ask: Sp.Le(a, U32.to_nat(Ft.Ask.wide())), +again: Sp.Le(Rt.Layout.again(y), U32.to_nat(Sp.Again.most())), +te: Sp.Le(top, end), +ot: Sp.Le(Rt.Layout.old(y), top)) ->
  {Nt.Wds.cons(Nt.Exp.op.run(Nt.Op.plus{}, Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{top}}, Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{top}, Nt.Wd.adr{Rt.Layout.old(y)})), Nt.Exp.op.run(Nt.Op.add{}, Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{a}, Nt.Wd.num{a}), Some{Nt.Wd.num{Rt.Layout.again(y)}})),
    Some{Nil{}}) == Some{[Nt.Wd.adr{Late.arg(y, a, top)}]} : Maybe<&2, List<&2, Nt.Wd>>}:
  +old = Rt.Layout.old(y)
  +d = Nat.sub(top, old)
  +ag = Rt.Layout.again(y)
  +x = Nat.add(ag, Nat.add(a, a))
  +de = K.le.trans(d, top, end, Sl.sub.le(top, old, ot), te)
  +hx = Ft.wider.twice(ag, a, again, ask)
  +p1 = Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{top}, Nt.Wd.adr{old})
  +p2 = Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{top}}, p1)
  +p3 = Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{a}, Nt.Wd.num{a})
  +p4 = Nt.Exp.op.run(Nt.Op.add{}, p3, Some{Nt.Wd.num{ag}})
  Ps.one(Nt.Exp.op.run(Nt.Op.plus{}, p2, p4), Nt.Wd.adr{Late.arg(y, a, top)}, Sl.both(Nt.Op.plus{}, p2, p4, Nt.Wd.adr{Nat.add(d, top)}, Nt.Wd.num{x}, Some{Nt.Wd.adr{Late.arg(y, a, top)}},
    Mv.with.at(Nt.Op.plus{}, p1, Nt.Wd.adr{top}, Nt.Wd.num{d}, Some{Nt.Wd.adr{Nat.add(d, top)}}, O.span(top, old, ot, Ft.below(d, end, c, de)), O.plus(top, d, Ft.near(Nat.add(d, top), end, c, Mj.low.two(d, top, end, U32.to_nat(Sp.Ask.most()), de, te)))),
    Mv.with(Nt.Op.add{}, p3, Nt.Wd.num{Nat.add(a, a)}, Nt.Wd.num{ag}, Some{Nt.Wd.num{x}},
      O.add(a, a, Ft.wider(Nat.add(a, a), end, c, late.twice(ag, Nat.add(a, a), end, U32.to_nat(Ft.Wider.most()), hx))), O.add(Nat.add(a, a), ag, Ft.wider(x, end, c, late.one(x, end, U32.to_nat(Ft.Wider.most()), hx)))),
    O.plus(Nat.add(d, top), x, Ft.wider(Nat.add(x, Nat.add(d, top)), end, c, late.sum(x, d, top, end, U32.to_nat(Ft.Wider.most()), hx, de, te)))))

# The branches
# ------------

# the old space is small enough
def after.room(+q: Nat, +y: Rt.Layout, +lq: Sp.Lim, +fl: Lws.Low, +dn: Bool, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +fs: List<&2, Nt.Fun>, +r: Nat, +n: Nat, +m: List<&2, Nt.Wd>, +v: Nat, +b: Nat, +c: Nat, +hp: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +lt: Sp.Le(1n+top, v),
  rm: Rm.Roomed(y, lq, fl, dn, q, r, a, m, Rest.after(b, c, top, full, end, next), g, xs, fs)) -> Mj.Ends(y, lq, fl, dn, g, xs, a, Code.after(y), q, Ls(r, n, a, v, b, c), Hp.State.of(m, Regs.after(y, hp, top, full, end, next), g), fs):
  (+e, (run, got)) = rm
  (e, ((Nt.Wd.adr{Rt.Layout.start(y)}, ({==}, (Nt.Wd.adr{b}, ({==}, (Nt.Wd.adr{c}, ({==}, Inl{(O.lt.yes(top, v, lt), ([Nt.Wd.adr{r}, Nt.Wd.num{a}], ({==}, run)))})))))), got))

# it is not
def after.late(+q: Nat, +y: Rt.Layout, +lq: Sp.Lim, +fl: Lws.Low, +dn: Bool, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +fs: List<&2, Nt.Fun>, +r: Nat, +n: Nat, +m: List<&2, Nt.Wd>, +v: Nat, +b: Nat, +c: Nat, +hp: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +le: Sp.Le(v, top),
  h: Mj.Ends(y, lq, fl, dn, g, xs, a, Code.check(y), q, Ls(r, n, a, v, b, c), St(y, m, b, c, top, full, end, next, g), fs)) -> Mj.Ends(y, lq, fl, dn, g, xs, a, Code.after(y), q, Ls(r, n, a, v, b, c), Hp.State.of(m, Regs.after(y, hp, top, full, end, next), g), fs):
  (+e, (run, got)) = h
  (e, ((Nt.Wd.adr{Rt.Layout.start(y)}, ({==}, (Nt.Wd.adr{b}, ({==}, (Nt.Wd.adr{c}, ({==}, Inr{(O.lt.no(top, v, le), run)})))))), got))

# the words of the call of Rt.ensure
def Late.exp(+y: Rt.Layout, +a: Nat, +top: Nat) -> Data:
  {Nt.Wds.cons(Nt.Exp.op.run(Nt.Op.plus{}, Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{top}}, Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{top}, Nt.Wd.adr{Rt.Layout.old(y)})), Nt.Exp.op.run(Nt.Op.add{}, Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{a}, Nt.Wd.num{a}), Some{Nt.Wd.num{Rt.Layout.again(y)}})),
    Some{Nil{}}) == Some{[Nt.Wd.adr{Late.arg(y, a, top)}]} : Maybe<&2, List<&2, Nt.Wd>>}

# the memory is there now: the old space may get longer
def check.room(+q: Nat, +y: Rt.Layout, +lq: Sp.Lim, +fl: Lws.Low, +dn: Bool, +g: Hp.Eng, +h: Hp.Eng, +xs: Sp.Tree, +a: Nat, +fs: List<&2, Nt.Fun>, +r: Nat, +n: Nat, +m: List<&2, Nt.Wd>, +v: Nat, +b: Nat, +c: Nat, +top: Nat, +full: Nat, +end: Nat, +end1: Nat, +next: Nt.Wd,
  exp: Late.exp(y, a, top), run: {En.Ensure(q, Late.arg(y, a, top), m, Rm.Rest.regs(y, Rest.after(b, c, top, full, end, next)), g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, St(y, m, b, c, top, full, end1, next, h)} : Nt.Res}, +lt: Sp.Le(1n+top, c),
  +gr: En.Grown(g, h), rm: Rm.Roomed(y, lq, fl, dn, q, r, a, m, Rest.after(b, c, top, full, end1, next), h, xs, fs)) -> Mj.Ends(y, lq, fl, dn, g, xs, a, Code.check(y), q, Ls(r, n, a, v, b, c), St(y, m, b, c, top, full, end, next, g), fs):
  (+e, (go, got)) = rm
  (e, (([Nt.Wd.adr{Late.arg(y, a, top)}], (Nt.Wd.num{0n}, (St(y, m, b, c, top, full, end1, next, h), (exp, (run, Inr{({==}, Inl{(O.lt.yes(top, c, lt), ([Nt.Wd.adr{r}, Nt.Wd.num{a}], ({==}, go)))})}))))),
    Rm.got.back(y, lq, fl, dn, g, h, xs, a, e, gr, got)))

# or its young cells move
def check.young(+q: Nat, +y: Rt.Layout, +lq: Sp.Lim, +fl: Lws.Low, +dn: Bool, +g: Hp.Eng, +h: Hp.Eng, +xs: Sp.Tree, +a: Nat, +fs: List<&2, Nt.Fun>, +r: Nat, +n: Nat, +m: List<&2, Nt.Wd>, +v: Nat, +b: Nat, +c: Nat, +top: Nat, +full: Nat, +end: Nat, +end1: Nat, +next: Nt.Wd,
  exp: Late.exp(y, a, top), run: {En.Ensure(q, Late.arg(y, a, top), m, Rm.Rest.regs(y, Rest.after(b, c, top, full, end, next)), g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, St(y, m, b, c, top, full, end1, next, h)} : Nt.Res}, +le: Sp.Le(c, top),
  +gr: En.Grown(g, h), mj: Mj.Majored(y, lq, fl, dn, q, r, n, a, m, Rm.Rest.regs(y, Rest.after(b, c, top, full, end1, next)), h, xs, fs)) -> Mj.Ends(y, lq, fl, dn, g, xs, a, Code.check(y), q, Ls(r, n, a, v, b, c), St(y, m, b, c, top, full, end, next, g), fs):
  (+e, (go, got)) = mj
  (e, (([Nt.Wd.adr{Late.arg(y, a, top)}], (Nt.Wd.num{0n}, (St(y, m, b, c, top, full, end1, next, h), (exp, (run, Inr{({==}, Inr{(O.lt.no(top, c, le), ([Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}], ({==}, go)))})}))))),
    Rm.got.back(y, lq, fl, dn, g, h, xs, a, e, gr, got)))

# there is less memory: all cells are collected now
def check.all(+q: Nat, +y: Rt.Layout, +lq: Sp.Lim, +fl: Lws.Low, +dn: Bool, +g: Hp.Eng, +h: Hp.Eng, +xs: Sp.Tree, +a: Nat, +fs: List<&2, Nt.Fun>, +r: Nat, +n: Nat, +m: List<&2, Nt.Wd>, +v: Nat, +b: Nat, +c: Nat, +top: Nat, +full: Nat, +end: Nat, +end1: Nat, +next: Nt.Wd,
  exp: Late.exp(y, a, top), run: {En.Ensure(q, Late.arg(y, a, top), m, Rm.Rest.regs(y, Rest.after(b, c, top, full, end, next)), g, fs) == Nt.Res.ret{Nt.Wd.none{}, St(y, m, b, c, top, full, end1, next, h)} : Nt.Res},
  +gr: En.Grown(g, h), mj: Mj.Majored(y, lq, fl, dn, q, r, n, a, m, Rm.Rest.regs(y, Rest.after(Rt.Layout.old(y), c, top, full, end1, next)), h, xs, fs)) -> Mj.Ends(y, lq, fl, dn, g, xs, a, Code.check(y), q, Ls(r, n, a, v, b, c), St(y, m, b, c, top, full, end, next, g), fs):
  (+e, (go, got)) = mj
  (e, (([Nt.Wd.adr{Late.arg(y, a, top)}], (Nt.Wd.none{}, (St(y, m, b, c, top, full, end1, next, h), (exp, (run, Inl{({==}, (Nt.Wd.adr{Rt.Layout.old(y)}, ({==}, ([Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}], ({==}, go)))))}))))),
    Rm.got.back(y, lq, fl, dn, g, h, xs, a, e, gr, got)))

# a memory up to this address is enough for the next collection
def late.sums(+ag: Nat, +a: Nat, +top: Nat, +old: Nat, +d: Nat, +end: Nat, +h: Sp.Le(Nat.add(Nat.add(ag, Nat.add(a, a)), Nat.add(d, top)), end), +e: Sp.Le(top, Nat.add(old, d))) -> Sp.Le(Nat.add(Nat.add(Nat.add(a, top), Nat.add(a, top)), ag), Nat.add(old, end)):
  +t = {L.P{L.V{1n}, L.V{2n}} : L.E}
  L.lin([ag, a, top, old, d, end], L.P{L.P{t, t}, L.V{0n}}, L.P{L.V{3n}, L.V{5n}}, [L.F{L.P{L.P{L.V{0n}, L.P{L.V{1n}, L.V{1n}}}, L.P{L.V{4n}, L.V{2n}}}, L.V{5n}}, L.F{L.V{2n}, L.P{L.V{3n}, L.V{4n}}}], (h, (e, Unit{})), {==})

def late.ready(+y: Rt.Layout, +a: Nat, +top: Nat, +end: Nat, +h: Sp.Le(Late.arg(y, a, top), end), +ot: Sp.Le(Rt.Layout.old(y), top)) -> Sp.Regs.ready(y, Nat.add(a, top), end):
  late.sums(Rt.Layout.again(y), a, top, Rt.Layout.old(y), Nat.sub(top, Rt.Layout.old(y)), end, h, L.eq.le(top, Nat.add(Rt.Layout.old(y), Nat.sub(top, Rt.Layout.old(y))), K.le.sub(Rt.Layout.old(y), top, ot)))

def asks.late(+y: Rt.Layout, lq: Sp.Lim, +a: Nat, +top: Nat, +full: Nat, +end: Nat, h: Sp.Regs.ready(y, Nat.add(a, top), end)) -> Rm.Asks(y, lq, a, top, full, end):
  match lq:
    case Sp.Lim.none{}:
      Unit{}
    case Sp.Lim.most{_, _}:
      Inr{h}

def fine.again(+y: Rt.Layout, fine: Sp.Layout.fine(y)) -> Sp.Le(Rt.Layout.again(y), U32.to_nat(Sp.Again.most())):
  (_, (_, (_, (_, (_, (_, (_, (_, (_, h))))))))) = fine
  h

def later.all(+y: Rt.Layout, lq: Sp.Lim, +b: Nat, +a: Nat, +t: Nat, +end: Nat, e: {b == Rt.Layout.old(y) : Nat}) -> Mj.Later(y, lq, b, a, t, end):
  match lq:
    case Sp.Lim.none{}:
      Unit{}
    case Sp.Lim.most{_, _}:
      Inl{e}

def later.there(+y: Rt.Layout, lq: Sp.Lim, +b: Nat, +a: Nat, +t: Nat, +end: Nat, h: Sp.Regs.ready(y, Nat.add(a, t), end)) -> Mj.Later(y, lq, b, a, t, end):
  match lq:
    case Sp.Lim.none{}:
      Unit{}
    case Sp.Lim.most{_, _}:
      Inr{h}

# such a memory has the words that the young cells need to move
def young.sum(+nur: Nat, +spare: Nat, +a: Nat, +d: Nat, +top: Nat, +e: Nat, +n: Nat, +end: Nat, +h: Sp.Le(Nat.add(Nat.add(Nat.add(Nat.mul(2n, Nat.add(nur, spare)), Nu.n126()), Nat.add(a, a)), Nat.add(d, top)), end), +few: Sp.Le(n, Nu.n40()), +ed: Sp.Le(e, d)) -> Sp.Le(Nat.add(e, Nat.add(n, top)), end):
  L.lin([nur, spare, a, d, top, e, n, end], L.P{L.V{5n}, L.P{L.V{6n}, L.V{4n}}}, L.V{7n}, [L.F{L.P{L.P{Fe.Again.sum(0n, 1n), L.P{L.V{2n}, L.V{2n}}}, L.P{L.V{3n}, L.V{4n}}}, L.V{7n}}, L.F{L.V{6n}, L.C{Nu.n40()}}, L.F{L.V{5n}, L.V{3n}}], (h, (few, (ed, Unit{}))), {==})

# from a later address on there are fewer words
def sub.less(+t: Nat, +lo: Nat, +b: Nat, +lb: Sp.Le(lo, b), +bt: Sp.Le(b, t)) -> Sp.Le(Nat.sub(t, b), Nat.sub(t, lo)):
  +d = Nat.sub(t, b)
  L.le.less(lo, d, Nat.sub(t, lo), (%Equal.sym(Nat, Nat.add(lo, Nat.sub(t, lo)), t, K.le.sub(lo, t, K.le.trans(lo, b, t, lb, bt))) : Sp.Le(Nat.add(lo, d), _);
    %K.le.sub(b, t, bt) : Sp.Le(Nat.add(lo, d), _); L.le.right(lo, b, d, lb) : Sp.Le(Nat.add(lo, d), Nat.add(lo, Nat.sub(t, lo)))))

def roomy.young(+y: Rt.Layout, lq: Sp.Lim, +g: Hp.Eng, +n: Nat, +a: Nat, +b: Nat, +top: Nat, +end: Nat, pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +h: Sp.Le(Late.arg(y, a, top), end), few: Cr.Few(lq, n),
  +lb: Sp.Le(Rt.Layout.old(y), b), +bt: Sp.Le(b, top)) -> Re.Roomy(y, lq, g, Mj.Major.arg(n, top, b)):
  match lq few:
    case Sp.Lim.none{} _:
      Unit{}
    case Sp.Lim.most{_, _} few:
      Inl{(%pg : Sp.Le(Mj.Major.arg(n, top, b), _); young.sum(Rt.Layout.nursery(y), Rt.Layout.spare(y), a, Nat.sub(top, Rt.Layout.old(y)), top, Nat.sub(top, b), n, end, h, few, sub.less(top, Rt.Layout.old(y), b, lb, bt))
        : Sp.Le(Mj.Major.arg(n, top, b), Nat.mul(Hp.Eng.pages(g), Nt.Page.words())))}

# when dn is True, all cells of the old space are collected: the limits say so
def Whole(dn: Bool, +y: Rt.Layout, +v: Nat, +b: Nat, +c: Nat) -> Data:
  match dn:
    case True{}:
      Sp.And({v == 0n : Nat}, Sp.And({b == Rt.Layout.old(y) : Nat}, {c == Rt.Layout.old(y) : Nat}))
    case False{}:
      Unit

def whole.fresh(dn: Bool, +y: Rt.Layout, +v: Nat, +b: Nat, +c: Nat, al: Whole(dn, y, v, b, c)) -> Mj.Fresh(dn, y, b):
  match dn al:
    case True{} Tuple{_, Tuple{e, _}}:
      e
    case False{} _:
      Unit{}

def fresh.old(dn: Bool, +y: Rt.Layout) -> Mj.Fresh(dn, y, Rt.Layout.old(y)):
  match dn:
    case True{}:
      {==}
    case False{}:
      Unit{}

# such a collection does not end before it moves them
def whole.limit(dn: Bool, +y: Rt.Layout, +v: Nat, +b: Nat, +c: Nat, +m: List<&2, Nt.Wd>, +cs: List<&2, Sp.Spot>, +top: Nat, +n: Nat, +r: Nat, +xs: Sp.Tree, al: Whole(dn, y, v, b, c), +lt: Sp.Le(1n+top, v)) -> Rm.Dense(dn, y, m, cs, top, n, r, xs):
  match dn al:
    case True{} Tuple{e, _}:
      K.ff(Rm.Dense(True{}, y, m, cs, top, n, r, xs), (%e : Sp.Le(1n+top, _); lt))
    case False{} _:
      Unit{}

def whole.far(dn: Bool, +y: Rt.Layout, +v: Nat, +b: Nat, +c: Nat, +m: List<&2, Nt.Wd>, +cs: List<&2, Sp.Spot>, +top: Nat, +n: Nat, +r: Nat, +xs: Sp.Tree, al: Whole(dn, y, v, b, c), +lt: Sp.Le(1n+top, c), +ot: Sp.Le(Rt.Layout.old(y), top)) -> Rm.Dense(dn, y, m, cs, top, n, r, xs):
  match dn al:
    case True{} Tuple{_, Tuple{_, e}}:
      K.ff(Rm.Dense(True{}, y, m, cs, top, n, r, xs), L.lin([top], L.C{1n}, L.C{0n}, [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{0n}}], (K.le.trans(1n+top, Rt.Layout.old(y), top, (%e : Sp.Le(1n+top, _); lt), ot), Unit{}), {==}))
    case False{} _:
      Unit{}

# Rt.ensure was asked for the memory: the engine is h after it, and its memory ends at end1
def check.there(+q: Nat, +y: Rt.Layout, +lq: Sp.Lim, +fl: Lws.Low, +dn: Bool, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat, +good: Mj.Good(y, lq, fs, xs, a), +r: Nat, +m: List<&2, Nt.Wd>, +v: Nat, +b: Nat, +c: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +cs: List<&2, Sp.Spot>,
  +ag: Mj.Aged(y, cs, Sp.Tree.count(xs), top, b), +hx: Sp.Holds.list(xs, m, Nil{}, cs, r), +wf: Lws.Low.rooted(y, m, fl, r), +al: Whole(dn, y, v, b, c), +rn: Sp.Le(Nat.add(Sp.Tree.count(xs), r), top), +exp: Late.exp(y, a, top), +h: Hp.Eng, +end1: Nat, +ok1: En.Engine(h), +enough: Rm.Enough(h, q), +pg1: {end1 == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat},
  +te: Sp.Le(top, end1), +b1: Re.Bound(y, lq, h, full), +gr: En.Grown(g, h), +le: Sp.Le(Late.arg(y, a, top), end1),
  +run: {En.Ensure(2n+q, Late.arg(y, a, top), m, Rm.Rest.regs(y, Rest.after(b, c, top, full, end, next)), g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, St(y, m, b, c, top, full, end1, next, h)} : Nt.Res}, o: Sp.Alt(Sp.Le(c, top), Sp.Le(1n+top, c))) ->
  Mj.Ends(y, lq, fl, dn, g, xs, a, Code.check(y), 2n+q, Ls(r, Sp.Tree.count(xs), a, v, b, c), St(y, m, b, c, top, full, end, next, g), fs):
  match good ag o:
    case Tuple{fine, Tuple{linked, Tuple{few, Tuple{asks, ask}}}} Tuple{ages, sz} Inl{far}:
      +fr = Wr.aged.from(cs, Rt.Layout.old(y), top, b, ages)
      +lb = L.fst(Sp.Le(Rt.Layout.old(y), b), Sp.Le(b, top), fr)
      +bt = L.snd(Sp.Le(Rt.Layout.old(y), b), Sp.Le(b, top), fr)
      check.young(2n+q, y, lq, fl, dn, g, h, xs, a, fs, r, Sp.Tree.count(xs), m, v, b, c, top, full, end, end1, next, exp, run, far, gr,
        Mj.major.run(q, y, lq, fl, dn, fs, xs, a, (fine, (linked, (few, (asks, ask)))), r, m, b, Nt.Wd.adr{c}, top, full, end1, next, h, cs, pg1, ok1, En.cap.of(h, end1, ok1, pg1), enough, (ages, sz), te, hx, below(y, m, fl, r, wf), whole.fresh(dn, y, v, b, c, al), rn, b1,
          later.there(y, lq, b, a, top, end1, late.ready(y, a, top, end1, le, K.le.trans(Rt.Layout.old(y), b, top, lb, bt))), roomy.young(y, lq, h, Sp.Tree.count(xs), a, b, top, end1, pg1, le, few, lb, bt)))
    case Tuple{fine, Tuple{linked, Tuple{few, Tuple{asks, ask}}}} Tuple{ages, sz} Inr{+lt}:
      check.room(2n+q, y, lq, fl, dn, g, h, xs, a, fs, r, Sp.Tree.count(xs), m, v, b, c, top, full, end, end1, next, exp, run, lt, gr,
        Rm.room.run(1n+q, y, fine, lq, fl, dn, fs, Cr.room(y, fs, linked), Cr.ensure(y, fs, linked), Mj.fine.grow(y, fine), r, a, ask, m, Rest.after(b, c, top, full, end1, next), h, cs, xs, hx, wf, whole.far(dn, y, v, b, c, m, cs, top, Sp.Tree.count(xs), r, xs, al, lt, Wr.aged.le(cs, Rt.Layout.old(y), top, b, ages)),
          (pg1, (En.cap.of(h, end1, ok1, pg1), (ok1, (({==}, ({==}, ages)), (te, (rn, (b1, asks.late(y, lq, a, top, full, end1, late.ready(y, a, top, end1, le, Wr.aged.le(cs, Rt.Layout.old(y), top, b, ages)))))))))),
          Mj.fine.spare(y, fine), K.le.succ(2n+Hp.Eng.max(h), q, Mj.steps.max(h, q, enough)), M.le.or(a, Nat.sub(Rt.Layout.nursery(y), Rt.Layout.spare(y)))))

# without this memory all cells are young ones
def aged.all(+y: Rt.Layout, +cs: List<&2, Sp.Spot>, +n: Nat, +t: Nat, +b: Nat, +ag: Mj.Aged(y, cs, n, t, b)) -> Mj.Aged(y, Yo.Plain(cs), n, t, Rt.Layout.old(y)):
  (ages, sz) = ag
  (Yo.fit.aged(Yo.Plain(cs), Rt.Layout.old(y), t, Yo.plain.fit(cs, Rt.Layout.old(y), t, b, ages)), Yo.size.all(cs, Rt.Layout.old(y), n, b, t, ages, sz))

def aged.ages(+y: Rt.Layout, +cs: List<&2, Sp.Spot>, +n: Nat, +t: Nat, +b: Nat, ag: Mj.Aged(y, cs, n, t, b)) -> Sp.Spots.aged(cs, Rt.Layout.old(y), t, b):
  (ages, _) = ag
  ages

def check.of(+q: Nat, +y: Rt.Layout, +lq: Sp.Lim, +fl: Lws.Low, +dn: Bool, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat, +good: Mj.Good(y, lq, fs, xs, a), +r: Nat, +m: List<&2, Nt.Wd>, +v: Nat, +b: Nat, +c: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +cs: List<&2, Sp.Spot>,
  +ok: En.Engine(g), +enough: Rm.Enough(g, q), +ag: Mj.Aged(y, cs, Sp.Tree.count(xs), top, b), +te: Sp.Le(top, end), +hx: Sp.Holds.list(xs, m, Nil{}, cs, r), +wf: Lws.Low.rooted(y, m, fl, r), +al: Whole(dn, y, v, b, c), +rn: Sp.Le(Nat.add(Sp.Tree.count(xs), r), top), +bd: Re.Bound(y, lq, g, full), +used: Nat, +rt: Rooted(y, lq, used, r, full, end),
  +fu: Sp.Le(used, Rt.Layout.nursery(y)), +ft: Sp.Le(top, Nat.add(used, Nat.add(Sp.Tree.count(xs), r))), +exp: Late.exp(y, a, top), s: En.Ensured(y, 2n+q, Late.arg(y, a, top), m, Rm.Rest.regs(y, Rest.after(b, c, top, full, end, next)), g, fs)) ->
  Mj.Ends(y, lq, fl, dn, g, xs, a, Code.check(y), 2n+q, Ls(r, Sp.Tree.count(xs), a, v, b, c), St(y, m, b, c, top, full, end, next, g), fs):
  (fine, (linked, (few, (asks, ask)))) = good
  (+h, (+end1, (+ok1, (run, (+pg1, (+gr, (+up, alt))))))) = s
  match alt:
    case Inl{(o, le)}:
      +rg = Rm.Rest.regs(y, Rest.after(b, c, top, full, end, next))
      +arg = Late.arg(y, a, top)
      +w = St(y, m, b, c, top, full, end1, next, h)
      check.there(q, y, lq, fl, dn, fs, xs, a, (fine, (linked, (few, (asks, ask)))), r, m, v, b, c, top, full, end, next, g, cs, ag, hx, wf, al, rn, exp, h, end1, Re.engine.later(g, h, gr, ok), Mj.enough.later(g, h, q, gr, enough), pg1, K.le.trans(top, end, end1, te, up), Re.bound.later(y, lq, g, h, full, gr, bd), gr, le,
        (%o : {En.Ensure(2n+q, arg, m, rg, g, fs) == Nt.Res.ret{Bool.pick(Nt.Wd, _, Nt.Wd.num{0n}, Nt.Wd.none{}), w} : Nt.Res}; run : {En.Ensure(2n+q, arg, m, rg, g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, w} : Nt.Res}), M.le.or(c, top))
    case Inr{(o, _)}:
      +rg = Rm.Rest.regs(y, Rest.after(b, c, top, full, end, next))
      +e1 = Re.engine.later(g, h, gr, ok)
      +b1 = Re.bound.later(y, lq, g, h, full, gr, bd)
      +arg = Late.arg(y, a, top)
      +w = St(y, m, b, c, top, full, end1, next, h)
      +old = Rt.Layout.old(y)
      +ps = Yo.Plain(cs)
      +ap = aged.all(y, cs, Sp.Tree.count(xs), top, b, ag)
      +fp = Yo.plain.fit(cs, old, top, b, aged.ages(y, cs, Sp.Tree.count(xs), top, b, ag))
      check.all(2n+q, y, lq, fl, dn, g, h, xs, a, fs, r, Sp.Tree.count(xs), m, v, b, c, top, full, end, end1, next, exp,
        (%o : {En.Ensure(2n+q, arg, m, rg, g, fs) == Nt.Res.ret{Bool.pick(Nt.Wd, _, Nt.Wd.num{0n}, Nt.Wd.none{}), w} : Nt.Res}; run : {En.Ensure(2n+q, arg, m, rg, g, fs) == Nt.Res.ret{Nt.Wd.none{}, w} : Nt.Res}), gr,
        Mj.major.run(q, y, lq, fl, dn, fs, xs, a, (fine, (linked, (few, (asks, ask)))), r, m, old, Nt.Wd.adr{c}, top, full, end1, next, h, ps, pg1, e1, En.cap.of(h, end1, e1, pg1), Mj.enough.later(g, h, q, gr, enough), ap, K.le.trans(top, end, end1, te, up), Yo.plain(xs, m, Nil{}, cs, old, top, fp, Sp.At.list{r}, hx), below(y, m, fl, r, wf), fresh.old(dn, y), rn, b1,
          later.all(y, lq, old, a, top, end1, {==}), roomy.major(y, lq, h, Sp.Tree.count(xs), r, used, top, full, end1, pg1, b1, rooted.later(y, lq, used, r, full, end, end1, rt, up), few, fu, ft, Wr.fit.le(ps, old, top, fp))))

# the old space ends past the limit
def check.go(+q: Nat, +y: Rt.Layout, +lq: Sp.Lim, +fl: Lws.Low, +dn: Bool, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat, +good: Mj.Good(y, lq, fs, xs, a), +r: Nat, +m: List<&2, Nt.Wd>, +v: Nat, +b: Nat, +c: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +cs: List<&2, Sp.Spot>,
  +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +ok: En.Engine(g), +cap: Ft.Cap(Sp.Pages.most(), end), +enough: Rm.Enough(g, q), +ag: Mj.Aged(y, cs, Sp.Tree.count(xs), top, b), +te: Sp.Le(top, end), +hx: Sp.Holds.list(xs, m, Nil{}, cs, r), +wf: Lws.Low.rooted(y, m, fl, r), +al: Whole(dn, y, v, b, c),
  +rn: Sp.Le(Nat.add(Sp.Tree.count(xs), r), top), +bd: Re.Bound(y, lq, g, full), +used: Nat, +rt: Rooted(y, lq, used, r, full, end), +fu: Sp.Le(used, Rt.Layout.nursery(y)), +ft: Sp.Le(top, Nat.add(used, Nat.add(Sp.Tree.count(xs), r)))) ->
  Mj.Ends(y, lq, fl, dn, g, xs, a, Code.check(y), 2n+q, Ls(r, Sp.Tree.count(xs), a, v, b, c), St(y, m, b, c, top, full, end, next, g), fs):
  (fine, (linked, (few, (asks, ask)))) = good
  check.of(q, y, lq, fl, dn, fs, xs, a, (fine, (linked, (few, (asks, ask)))), r, m, v, b, c, top, full, end, next, g, cs, ok, enough, ag, te, hx, wf, al, rn, bd, used, rt, fu, ft,
      late.exp(y, a, top, end, cap, ask, fine.again(y, fine), te, Wr.aged.le(cs, Rt.Layout.old(y), top, b, aged.ages(y, cs, Sp.Tree.count(xs), top, b, ag))),
      Re.ensured.eng(2n+q, y, fs, Cr.ensure(y, fs, linked), Mj.fine.grow(y, fine), Late.arg(y, a, top), m, Rm.Rest.regs(y, Rest.after(b, c, top, full, end, next)), g, pg, ok, K.le.trans(2n+Hp.Eng.max(g), q, 2n+q, Mj.steps.max(g, q, enough), L.le.up(2n, q))))

def after(+q: Nat, +y: Rt.Layout, +lq: Sp.Lim, +fl: Lws.Low, +dn: Bool, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat, +good: Mj.Good(y, lq, fs, xs, a), +r: Nat, +m: List<&2, Nt.Wd>, +v: Nat, +b: Nat, +c: Nat, +hp: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +cs: List<&2, Sp.Spot>,
  +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +ok: En.Engine(g), +cap: Ft.Cap(Sp.Pages.most(), end), +enough: Rm.Enough(g, q), +ag: Mj.Aged(y, cs, Sp.Tree.count(xs), top, b), +te: Sp.Le(top, end), +hx: Sp.Holds.list(xs, m, Nil{}, cs, r), +wf: Lws.Low.rooted(y, m, fl, r), +al: Whole(dn, y, v, b, c),
  +rn: Sp.Le(Nat.add(Sp.Tree.count(xs), r), top), +bd: Re.Bound(y, lq, g, full), +used: Nat, +rt: Rooted(y, lq, used, r, full, end), +fu: Sp.Le(used, Rt.Layout.nursery(y)), +ft: Sp.Le(top, Nat.add(used, Nat.add(Sp.Tree.count(xs), r))), +vf: Sp.Le(v, full),
  o: Sp.Alt(Sp.Le(v, top), Sp.Le(1n+top, v))) -> Mj.Ends(y, lq, fl, dn, g, xs, a, Code.after(y), 2n+q, Ls(r, Sp.Tree.count(xs), a, v, b, c), Hp.State.of(m, Regs.after(y, hp, top, full, end, next), g), fs):
  match good o:
    case Tuple{fine, Tuple{linked, rest}} Inl{le}:
      after.late(2n+q, y, lq, fl, dn, g, xs, a, fs, r, Sp.Tree.count(xs), m, v, b, c, hp, top, full, end, next, le,
        check.go(q, y, lq, fl, dn, fs, xs, a, (fine, (linked, rest)), r, m, v, b, c, top, full, end, next, g, cs, pg, ok, cap, enough, ag, te, hx, wf, al, rn, bd, used, rt, fu, ft))
    case Tuple{fine, Tuple{linked, Tuple{few, Tuple{asks, ask}}}} Inr{+lt}:
      after.room(2n+q, y, lq, fl, dn, g, xs, a, fs, r, Sp.Tree.count(xs), m, v, b, c, hp, top, full, end, next, lt, Rm.room.run(1n+q, y, fine, lq, fl, dn, fs, Cr.room(y, fs, linked), Cr.ensure(y, fs, linked), Mj.fine.grow(y, fine), r, a, ask, m,
        Rest.after(b, c, top, full, end, next), g, cs, xs, hx, wf, whole.limit(dn, y, v, b, c, m, cs, top, Sp.Tree.count(xs), r, xs, al, lt), (pg, (cap, (ok, (({==}, ({==}, aged.ages(y, cs, Sp.Tree.count(xs), top, b, ag))), (te, (rn, (bd, asks.room(y, lq, xs, a, top, full, end, asks, K.le.trans(1n+top, v, full, lt, vf))))))))),
        Mj.fine.spare(y, fine), K.le.succ(2n+Hp.Eng.max(g), q, Mj.steps.max(g, q, enough)), M.le.or(a, Nat.sub(Rt.Layout.nursery(y), Rt.Layout.spare(y)))))

# The scan
# --------

# the address that the memory reaches: the roots at r, and a copy of the nursery
def Gather.arg(+y: Rt.Layout, +hp: Nat, +n: Nat, +r: Nat) -> Nat:
  Nat.add(Nat.sub(hp, Rt.Layout.start(y)), Nat.add(n, r))

def used.le(+y: Rt.Layout, +hp: Nat, +le: Sp.Le(hp, Rt.Layout.old(y)), +st: Sp.Le(Rt.Layout.start(y), hp)) -> Sp.Le(Nat.sub(hp, Rt.Layout.start(y)), Rt.Layout.nursery(y)):
  L.le.less(Rt.Layout.start(y), Nat.sub(hp, Rt.Layout.start(y)), Rt.Layout.nursery(y), (%Equal.sym(Nat, Nat.add(Rt.Layout.start(y), Nat.sub(hp, Rt.Layout.start(y))), hp, K.le.sub(Rt.Layout.start(y), hp, st)) : Sp.Le(_, Nat.add(Rt.Layout.start(y), Rt.Layout.nursery(y))); le
    : Sp.Le(Nat.add(Rt.Layout.start(y), Nat.sub(hp, Rt.Layout.start(y))), Nat.add(Rt.Layout.start(y), Rt.Layout.nursery(y)))))

def after.of(+q: Nat, +y: Rt.Layout, +lq: Sp.Lim, +fl: Lws.Low, +dn: Bool, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat, +good: Mj.Good(y, lq, fs, xs, a), +r: Nat, +v: Nat, +b: Nat, +c: Nat, +hp: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>,
  +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +ok: En.Engine(g), +cap: Ft.Cap(Sp.Pages.most(), end), +enough: Rm.Enough(g, q), +fo: Sp.Spots.aged(old, Rt.Layout.old(y), r, b), +ho: Sp.Le(hp, Rt.Layout.old(y)), +st: Sp.Le(Rt.Layout.start(y), hp),
  +ee: Sp.Le(Gather.arg(y, hp, Sp.Tree.count(xs), r), end), +bd: Re.Bound(y, lq, g, full), +rt: Rooted(y, lq, Nat.sub(hp, Rt.Layout.start(y)), r, full, end), +vf: Sp.Le(v, full), +m: List<&2, Nt.Wd>, +m2: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +zs: Sp.Tree,
  +al: Whole(dn, y, v, b, c), +ov: Sp.Le(Lws.Low.over(fl), Rt.Layout.start(y)), +hn: Dn.Heap.new(In.Zone{Rt.Layout.start(y), hp, r, Nat.add(Sp.Tree.count(xs), r), Gather.arg(y, hp, Sp.Tree.count(xs), r), new, old, xs, fl, m}, m2, top, ns, zs)) ->
  Mj.Ends(y, lq, fl, dn, g, xs, a, Code.after(y), 2n+q, Ls(r, Sp.Tree.count(xs), a, v, b, c), Hp.State.of(m2, Regs.after(y, hp, top, full, end, next), g), fs):
  (wl, (hx, (_, (fit, (_, (tens, _)))))) = hn
  +n = Sp.Tree.count(xs)
  +lo = Rt.Layout.old(y)
  after(q, y, lq, fl, dn, fs, xs, a, good, r, m2, v, b, c, hp, top, full, end, next, g, Kp.app(ns, old), pg, ok, cap, enough,
    (Wr.aged.app(ns, old, lo, r, Nat.add(n, r), top, b, fit, fo, L.le.up(n, r)), Yo.size.new(ns, old, lo, n, r, b, top, fit, fo)), K.le.trans(top, Gather.arg(y, hp, n, r), end, tens, ee), hx, ((wl, ov), Wr.aged.le(old, lo, r, b, fo)), al,
    Wr.fit.le(ns, Nat.add(n, r), top, fit), bd, Nat.sub(hp, Rt.Layout.start(y)), rt, used.le(y, hp, ho, st), tens, vf, M.le.or(v, top))

# the words that it is called with: the roots, their number, the words of room, the limit
def Gather.words(+r: Nat, +n: Nat, +a: Nat, +v: Nat) -> List<&2, Nt.Wd>:
  [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}, Nt.Wd.adr{v}]

# Rt.gather with the roots at r, past the old space
def Gathered(+y: Rt.Layout, +lq: Sp.Lim, +fl: Lws.Low, +dn: Bool, +k: Nat, +r: Nat, +n: Nat, +a: Nat, +v: Nat, +m: List<&2, Nt.Wd>, +rg: Sp.Regs, +g: Hp.Eng, +xs: Sp.Tree, +fs: List<&2, Nt.Fun>) -> Data:
  Hp.Ex(Rm.Got, e => Sp.And({Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.gather()}, Gather.words(r, n, a, v), Hp.State.of(m, rg, g), fs) == Rm.Got.res(e) : Nt.Res}, Rm.Got.is(y, lq, fl, dn, g, xs, a, e)))

def gathered(+q: Nat, +y: Rt.Layout, +lq: Sp.Lim, +fl: Lws.Low, +dn: Bool, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat, +r: Nat, +n: Nat, +m: List<&2, Nt.Wd>, +v: Nat, +b: Nat, +c: Nat, +hp: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng,
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.gather()}) == Some{Rt.Fun.gather(y)} : Maybe<&2, Nt.Fun>}, +m2: List<&2, Nt.Wd>, +top2: Nat,
  +run: {Ps.Scan(q, r, m, Regs.after(y, hp, top, full, end, next), g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(m2, Regs.after(y, hp, top2, full, end, next), g)} : Nt.Res},
  h: Mj.Ends(y, lq, fl, dn, g, xs, a, Code.after(y), q, Ls(r, n, a, v, b, c), Hp.State.of(m2, Regs.after(y, hp, top2, full, end, next), g), fs)) ->
  Gathered(y, lq, fl, dn, 1n+q, r, n, a, v, m, Sp.Regs{hp, Rt.Layout.lim(y), Nt.Wd.adr{b}, Nt.Wd.adr{c}, top, full, end, next}, g, xs, fs):
  (+e, (rest, got)) = h
  (e, (D.fun.run(Rt.Fun.gather(y), q, Gather.words(r, n, a, v), Hp.State.of(m, Sp.Regs{hp, Rt.Layout.lim(y), Nt.Wd.adr{b}, Nt.Wd.adr{c}, top, full, end, next}, g), fs, Rm.Got.res(e), found, {==},
    (Nt.Wd.adr{b}, ({==}, (Nt.Wd.adr{c}, ({==}, (Nt.Wd.adr{Rt.Layout.start(y)}, ({==}, (Nt.Wd.adr{hp}, ({==}, ([Nt.Wd.adr{r}], (Nt.Wd.num{0n}, (Hp.State.of(m2, Regs.after(y, hp, top2, full, end, next), g), ({==}, (run, rest)))))))))))))), got))

def gather.of(+q: Nat, +y: Rt.Layout, +lq: Sp.Lim, +fl: Lws.Low, +dn: Bool, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat, +good: Mj.Good(y, lq, fs, xs, a), +r: Nat, +m: List<&2, Nt.Wd>, +v: Nat, +b: Nat, +c: Nat, +hp: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>,
  +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +ok: En.Engine(g), +cap: Ft.Cap(Sp.Pages.most(), end), +enough: Rm.Enough(g, q), +fo: Sp.Spots.aged(old, Rt.Layout.old(y), r, b), +ho: Sp.Le(hp, Rt.Layout.old(y)), +st: Sp.Le(Rt.Layout.start(y), hp),
  +ee: Sp.Le(Gather.arg(y, hp, Sp.Tree.count(xs), r), end), +bd: Re.Bound(y, lq, g, full), +rt: Rooted(y, lq, Nat.sub(hp, Rt.Layout.start(y)), r, full, end), +vf: Sp.Le(v, full),
  +al: Whole(dn, y, v, b, c), +ov: Sp.Le(Lws.Low.over(fl), Rt.Layout.start(y)), +all: Al.All(Lk.Env{hp, Rt.Layout.lim(y), full, end, next, g, fs, end}, In.Zone{Rt.Layout.start(y), hp, r, Nat.add(Sp.Tree.count(xs), r), Gather.arg(y, hp, Sp.Tree.count(xs), r), new, old, xs, fl, m}, 2n+q, m)) ->
  Gathered(y, lq, fl, dn, 3n+q, r, Sp.Tree.count(xs), a, v, m, Sp.Regs{hp, Rt.Layout.lim(y), Nt.Wd.adr{b}, Nt.Wd.adr{c}, Nat.add(Sp.Tree.count(xs), r), full, end, next}, g, xs, fs):
  match good all:
    case Tuple{fine, Tuple{linked, rest}} Tuple{+m2, Tuple{+top, Tuple{+ns, Tuple{+zs, Tuple{run, Tuple{hn, _}}}}}}:
      +n = Sp.Tree.count(xs)
      gathered(2n+q, y, lq, fl, dn, fs, xs, a, r, n, m, v, b, c, hp, Nat.add(n, r), full, end, next, g, Cr.gather(y, fs, linked), m2, top, run, after.of(q, y, lq, fl, dn, fs, xs, a, (fine, (linked, rest)), r, v, b, c, hp, full, end, next, g, new, old, pg, ok, cap, enough, fo, ho, st, ee, bd, rt, vf, m, m2, top, ns, zs, al, ov, hn))

def gather.run(+q: Nat, +y: Rt.Layout, +lq: Sp.Lim, +fl: Lws.Low, +dn: Bool, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat, +good: Mj.Good(y, lq, fs, xs, a), +r: Nat, +m: List<&2, Nt.Wd>, +v: Nat, +b: Nat, +c: Nat, +hp: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>,
  +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +ok: En.Engine(g), +enough: Rm.Enough(g, q), +fn: Sp.Spots.fit(new, Rt.Layout.start(y), hp), +fo: Sp.Spots.aged(old, Rt.Layout.old(y), r, b), +ho: Sp.Le(hp, Rt.Layout.old(y)),
  +ee: Sp.Le(Gather.arg(y, hp, Sp.Tree.count(xs), r), end), +bd: Re.Bound(y, lq, g, full), +rt: Rooted(y, lq, Nat.sub(hp, Rt.Layout.start(y)), r, full, end), +vf: Sp.Le(v, full), +hx: Sp.Holds.list(xs, m, new, old, r), +wf: Lws.Low.below(y, m, fl), +al: Whole(dn, y, v, b, c)) ->
  Gathered(y, lq, fl, dn, 3n+q, r, Sp.Tree.count(xs), a, v, m, Sp.Regs{hp, Rt.Layout.lim(y), Nt.Wd.adr{b}, Nt.Wd.adr{c}, Nat.add(Sp.Tree.count(xs), r), full, end, next}, g, xs, fs):
  (fine, (linked, rest)) = good
  (wl, ov) = wf
  +n = Sp.Tree.count(xs)
  +lo = Rt.Layout.start(y)
  +st = Wr.fit.le(new, lo, hp, fn)
  +e1 = Gather.arg(y, hp, n, r)
  +cap = En.cap.of(g, end, ok, pg)
  +or = Wr.aged.le(old, Rt.Layout.old(y), r, b, fo)
  +se = Rm.enough.end(q, end, Nat.mul(Hp.Eng.max(g), Nt.Page.words()), enough, Rm.end.most(g, end, ok, pg))
  +fuel = L.lin([hp, e1, q, r, end, Rt.Layout.old(y)], L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.P{L.C{2n}, L.V{2n}}, L.V{3n}}, [L.F{L.V{1n}, L.V{4n}}, L.F{L.P{L.C{4n}, L.V{4n}}, L.V{2n}}, L.F{L.V{0n}, L.V{5n}}, L.F{L.V{5n}, L.V{3n}}], (ee, (se, (ho, (or, Unit{})))), {==})
  gather.of(q, y, lq, fl, dn, fs, xs, a, good, r, m, v, b, c, hp, full, end, next, g, new, old, pg, ok, cap, enough, fo, ho, st, ee, bd, rt, vf, al, ov,
    Al.scan.all(2n+q, Lk.Env{hp, Rt.Layout.lim(y), full, end, next, g, fs, end}, In.Zone{lo, hp, r, Nat.add(n, r), e1, new, old, xs, fl, m}, m, (pg, (cap, (Cr.scan(y, fs, linked), (Cr.move(y, fs, linked), (Cr.copy(y, fs, linked), Cr.follow(y, fs, linked)))))),
      ((Mj.fine.start(y, fine), ov), (fn, ((K.le.trans(hp, Rt.Layout.old(y), r, ho, or), Sm.far.of(old, lo, hp, r, e1, Yo.aged.over(old, Rt.Layout.old(y), r, b, fo, lo, hp, r, ho, K.le.refl(r)))), L.le.up(n, r)))),
      ((wl, {==}), ({==}, (hx, Al.left.start(Mk.Size(new), lo, hp, Nat.add(n, r), e1, Mk.size.le(new, lo, hp, fn), K.le.refl(e1))))), (ee, fuel)))
