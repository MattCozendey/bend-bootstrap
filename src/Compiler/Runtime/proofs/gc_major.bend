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
import ./gc_lin.bend as L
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
import ./gc_sim.bend as Sm
import ./gc_marks.bend as Mk
import ./gc_young.bend as Yo
import ../../../Shared/proofs/nums.bend as Nu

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
  L.lin([h, t, end, ask], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{3n}, L.P{L.V{2n}, L.V{2n}}}, [L.F{L.V{0n}, L.V{2n}}, L.F{L.V{1n}, L.V{2n}}], (hh, (ht, Unit{})), {==})

def low.three(+s: Nat, +h: Nat, +t: Nat, +end: Nat, +ask: Nat, +hs: Sp.Le(s, ask), +hh: Sp.Le(h, end), +ht: Sp.Le(t, end)) -> Sp.Le(Nat.add(s, Nat.add(h, t)), Nat.add(ask, Nat.add(end, end))):
  L.lin([s, h, t, end, ask], L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.V{4n}, L.P{L.V{3n}, L.V{3n}}}, [L.F{L.V{0n}, L.V{4n}}, L.F{L.V{1n}, L.V{3n}}, L.F{L.V{2n}, L.V{3n}}], (hs, (hh, (ht, Unit{}))), {==})

def half.less(+u: Nat) -> Sp.Le(Nt.Nat.half(u), u):
  K.le.trans(Nt.Nat.half(u), Nat.add(Nt.Nat.half(u), Nt.Nat.half(u)), u, K.le.add(Nt.Nat.half(u), Nt.Nat.half(u)), Fe.half.le(u))

# the new Reg.to. The sums are for any number ask: with the large one Bend would count
def wide.two(+u: Nat, +end: Nat, +ask: Nat, +hu: Sp.Le(u, Nat.add(end, end))) -> Sp.Le(Nat.add(u, u), Ft.Five(ask, end)):
  +e = {L.P{L.V{1n}, L.V{1n}} : L.E}
  L.lin([u, end, ask], L.P{L.V{0n}, L.V{0n}}, L.P{L.V{2n}, L.P{L.V{1n}, L.P{e, e}}}, [L.F{L.V{0n}, e}, L.F{L.V{0n}, e}], (hu, (hu, Unit{})), {==})

def wide.three(+u: Nat, +x: Nat, +end: Nat, +ask: Nat, +hu: Sp.Le(u, Nat.add(end, end)), +hx: Sp.Le(x, end)) -> Sp.Le(Nat.add(Nat.add(u, u), x), Ft.Five(ask, end)):
  +e = {L.P{L.V{2n}, L.V{2n}} : L.E}
  L.lin([u, x, end, ask], L.P{L.P{L.V{0n}, L.V{0n}}, L.V{1n}}, L.P{L.V{3n}, L.P{L.V{2n}, L.P{e, e}}}, [L.F{L.V{0n}, e}, L.F{L.V{0n}, e}, L.F{L.V{1n}, L.V{2n}}], (hu, (hu, (hx, Unit{}))), {==})

def wide.le(+s: Nat, +u: Nat, +x: Nat, +end: Nat, +ask: Nat, +hs: Sp.Le(s, ask), +hu: Sp.Le(u, Nat.add(end, end)), +hx: Sp.Le(x, end)) -> Sp.Le(Nat.add(s, Nat.add(Nat.add(u, u), x)), Ft.Five(ask, end)):
  +e = {L.P{L.V{3n}, L.V{3n}} : L.E}
  L.lin([s, u, x, end, ask], L.P{L.V{0n}, L.P{L.P{L.V{1n}, L.V{1n}}, L.V{2n}}}, L.P{L.V{4n}, L.P{L.V{3n}, L.P{e, e}}}, [L.F{L.V{0n}, L.V{4n}}, L.F{L.V{1n}, e}, L.F{L.V{1n}, e}, L.F{L.V{2n}, L.V{3n}}], (hs, (hu, (hu, (hx, Unit{})))), {==})

# half of what the old space holds, and the larger one of it and the slack
def Half.exp(+y: Rt.Layout, +x: Nat) -> Maybe<&2, Nt.Wd>:
  Nt.Exp.op.run(Nt.Op.half{}, Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{x}, Nt.Wd.adr{Rt.Layout.old(y)}), Some{Hd.any()})

def Spread.exp(+y: Rt.Layout, +x: Nat) -> Maybe<&2, Nt.Wd>:
  Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.lt{}, Some{Nt.Wd.num{Rt.Layout.slack(y)}}, Half.exp(y, x)), Half.exp(y, x), Some{Nt.Wd.num{Rt.Layout.slack(y)}})

def pick.num(b: Bool, +x: Nat, +z: Nat) -> {Nt.Exp.if.run(Some{b}, Some{Nt.Wd.num{x}}, Some{Nt.Wd.num{z}}) == Some{Nt.Wd.num{Bool.pick(Nat, b, x, z)}} : Maybe<&2, Nt.Wd>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def pick.most(b: Bool, -x: Nat, -z: Nat, -k: Nat, hx: Sp.Le(x, k), hz: Sp.Le(z, k)) -> Sp.Le(Bool.pick(Nat, b, x, z), k):
  match b:
    case True{}:
      hx
    case False{}:
      hz

def half.old.le(+y: Rt.Layout, +x: Nat, +end: Nat, +ox: Sp.Le(Rt.Layout.old(y), x), +xe: Sp.Le(x, end)) -> Sp.Le(Half.old(y, x), end):
  +d = Nat.sub(x, Rt.Layout.old(y))
  K.le.trans(Nt.Nat.half(d), d, end, half.less(d), K.le.trans(d, x, end, Sl.sub.le(x, Rt.Layout.old(y), ox), xe))

def half.exp(+y: Rt.Layout, +x: Nat, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +ox: Sp.Le(Rt.Layout.old(y), x), +xe: Sp.Le(x, end)) -> {Half.exp(y, x) == Some{Nt.Wd.num{Half.old(y, x)}} : Maybe<&2, Nt.Wd>}:
  +o = Rt.Layout.old(y)
  +d = Nat.sub(x, o)
  Mv.with(Nt.Op.half{}, Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{x}, Nt.Wd.adr{o}), Nt.Wd.num{d}, Hd.any(), Some{Nt.Wd.num{Half.old(y, x)}},
    O.span(x, o, ox, Ft.below(d, end, c, K.le.trans(d, x, end, Sl.sub.le(x, o, ox), xe))), O.half(d, Hd.any(), Ft.below(Nt.Nat.half(d), end, c, half.old.le(y, x, end, ox, xe))))

def spread.exp(+y: Rt.Layout, +x: Nat, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +ox: Sp.Le(Rt.Layout.old(y), x), +xe: Sp.Le(x, end)) -> {Spread.exp(y, x) == Some{Nt.Wd.num{Spread(y, x)}} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, Half.exp(y, x), Some{Nt.Wd.num{Half.old(y, x)}}, half.exp(y, x, end, c, ox, xe)) : {Nt.Exp.if.run(Nt.Exp.test.run(Nt.Test.lt{}, Some{Nt.Wd.num{Rt.Layout.slack(y)}}, _), _, Some{Nt.Wd.num{Rt.Layout.slack(y)}}) == Some{Nt.Wd.num{Spread(y, x)}} : Maybe<&2, Nt.Wd>}
  pick.num(Nat.is_lt(Rt.Layout.slack(y), Half.old(y, x)), Half.old(y, x), Rt.Layout.slack(y))

def spread.le(+y: Rt.Layout, +x: Nat, +end: Nat, +ask: Nat, +slack: Sp.Le(Rt.Layout.slack(y), ask), +ox: Sp.Le(Rt.Layout.old(y), x), +xe: Sp.Le(x, end), +ea: Sp.Le(end, ask)) -> Sp.Le(Spread(y, x), ask):
  pick.most(Nat.is_lt(Rt.Layout.slack(y), Half.old(y, x)), Half.old(y, x), Rt.Layout.slack(y), ask, K.le.trans(Half.old(y, x), end, ask, half.old.le(y, x, end, ox, xe), ea), slack)

def wider.exp(+y: Rt.Layout, +x: Nat, +u: Nat, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +slack: Sp.Le(Rt.Layout.slack(y), U32.to_nat(Sp.Ask.most())), +ue: Sp.Le(u, Nat.add(end, end)), +xe: Sp.Le(x, end), +ox: Sp.Le(Rt.Layout.old(y), x)) ->
  {Nt.Exp.op.run(Nt.Op.plus{}, Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{x}}, Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{u}, Nt.Wd.num{u})), Spread.exp(y, x)) == Some{Nt.Wd.adr{Wider(y, x, u)}} : Maybe<&2, Nt.Wd>}:
  +s = Spread(y, x)
  +two = Nat.add(u, u)
  +p = Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{u}, Nt.Wd.num{u})
  +q = Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{x}}, p)
  %Equal.sym(Maybe<&2, Nt.Wd>, Spread.exp(y, x), Some{Nt.Wd.num{s}}, spread.exp(y, x, end, c, ox, xe)) : {Nt.Exp.op.run(Nt.Op.plus{}, q, _) == Some{Nt.Wd.adr{Wider(y, x, u)}} : Maybe<&2, Nt.Wd>}
  Mv.with(Nt.Op.plus{}, q, Nt.Wd.adr{Nat.add(two, x)}, Nt.Wd.num{s}, Some{Nt.Wd.adr{Wider(y, x, u)}},
    Mv.with.at(Nt.Op.plus{}, p, Nt.Wd.adr{x}, Nt.Wd.num{two}, Some{Nt.Wd.adr{Nat.add(two, x)}}, O.add(u, u, Ft.far(Nat.add(u, u), end, c, wide.two(u, end, U32.to_nat(Sp.Ask.most()), ue))),
      O.plus(x, two, Ft.far(Nat.add(Nat.add(u, u), x), end, c, wide.three(u, x, end, U32.to_nat(Sp.Ask.most()), ue, xe)))),
    O.plus(Nat.add(two, x), s, Ft.far(Nat.add(Spread(y, x), Nat.add(Nat.add(u, u), x)), end, c, wide.le(Spread(y, x), u, x, end, U32.to_nat(Sp.Ask.most()), spread.le(y, x, end, U32.to_nat(Sp.Ask.most()), slack, ox, xe, Ft.cap.ask(end, c)), ue, xe))))

def wide.exp(+y: Rt.Layout, +b: Nat, +u: Nat, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +slack: Sp.Le(Rt.Layout.slack(y), U32.to_nat(Sp.Ask.most())), +ue: Sp.Le(u, end), +te: Sp.Le(Nat.add(u, b), end), +ob: Sp.Le(Rt.Layout.old(y), b)) ->
  {Nt.Exp.op.run(Nt.Op.plus{}, Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{Nat.add(u, b)}}, Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{u}, Nt.Wd.num{u})), Spread.exp(y, Nat.add(u, b))) == Some{Nt.Wd.adr{Wide(y, b, u)}} : Maybe<&2, Nt.Wd>}:
  wider.exp(y, Nat.add(u, b), u, end, c, slack, K.le.trans(u, end, Nat.add(end, end), ue, K.le.add(end, end)), te, K.le.trans(Rt.Layout.old(y), b, Nat.add(u, b), ob, L.le.up(u, b)))

# the new Reg.full
def Far.exp(+y: Rt.Layout, +b: Nat, +u: Nat) -> Maybe<&2, Nt.Wd>:
  Nt.Exp.op.run(Nt.Op.plus{}, Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{Nat.add(u, b)}}, Nt.Op.run(Nt.Op.half{}, Nt.Wd.num{u}, Hd.any())), Some{Nt.Wd.num{Rt.Layout.slack(y)}})

def far.exp(+y: Rt.Layout, +b: Nat, +u: Nat, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +slack: Sp.Le(Rt.Layout.slack(y), U32.to_nat(Sp.Ask.most())), +ue: Sp.Le(u, end), +te: Sp.Le(Nat.add(u, b), end)) -> {Far.exp(y, b, u) == Some{Nt.Wd.adr{Far(y, b, u)}} : Maybe<&2, Nt.Wd>}:
  +h = Nt.Nat.half(u)
  +he = K.le.trans(h, u, end, half.less(u), ue)
  +p = Nt.Op.run(Nt.Op.half{}, Nt.Wd.num{u}, Hd.any())
  Mv.with(Nt.Op.plus{}, Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{Nat.add(u, b)}}, p), Nt.Wd.adr{Nat.add(h, Nat.add(u, b))}, Nt.Wd.num{Rt.Layout.slack(y)}, Some{Nt.Wd.adr{Far(y, b, u)}},
    Mv.with.at(Nt.Op.plus{}, p, Nt.Wd.adr{Nat.add(u, b)}, Nt.Wd.num{h}, Some{Nt.Wd.adr{Nat.add(h, Nat.add(u, b))}}, O.half(u, Hd.any(), Ft.below(h, end, c, he)),
      O.plus(Nat.add(u, b), h, Ft.near(Nat.add(h, Nat.add(u, b)), end, c, low.two(h, Nat.add(u, b), end, U32.to_nat(Sp.Ask.most()), he, te)))),
    O.plus(Nat.add(h, Nat.add(u, b)), Rt.Layout.slack(y), Ft.near(Nat.add(Rt.Layout.slack(y), Nat.add(h, Nat.add(u, b))), end, c, low.three(Rt.Layout.slack(y), h, Nat.add(u, b), end, U32.to_nat(Sp.Ask.most()), slack, he, te))))

def full.exp(+y: Rt.Layout, +b: Nat, +u: Nat, +full: Nat, e: {Far.exp(y, b, u) == Some{Nt.Wd.adr{Far(y, b, u)}} : Maybe<&2, Nt.Wd>}) ->
  {Nt.Exp.if.run(Some{Nat.is_eq(b, Rt.Layout.old(y))}, Far.exp(y, b, u), Some{Nt.Wd.adr{full}}) == Some{Nt.Wd.adr{Full.of(y, b, u, full)}} : Maybe<&2, Nt.Wd>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, Far.exp(y, b, u), Some{Nt.Wd.adr{Far(y, b, u)}}, e) : {Nt.Exp.if.run(Some{Nat.is_eq(b, Rt.Layout.old(y))}, _, Some{Nt.Wd.adr{full}}) == Some{Nt.Wd.adr{Full.of(y, b, u, full)}} : Maybe<&2, Nt.Wd>}
  Fe.pick.run(Nat.is_eq(b, Rt.Layout.old(y)), Far(y, b, u), full)

def major.low(+q: Nat, +y: Rt.Layout, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +fs: List<&2, Nt.Fun>, +r: Nat, +n: Nat, +a: Nat, +t: Nat, +b: Nat, +w5: Nt.Wd, +w6: Nt.Wd, +w7: Nt.Wd, +w8: Nt.Wd, +m: List<&2, Nt.Wd>, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +xs: Sp.Tree,
  +c: Ft.Cap(Sp.Pages.most(), end), +slack: Sp.Le(Rt.Layout.slack(y), U32.to_nat(Sp.Ask.most())), +tt: Sp.Le(t, top), +te: Sp.Le(top, end), +ue: Sp.Le(Nat.add(Nat.sub(top, t), b), end), +ob: Sp.Le(Rt.Layout.old(y), b),
  rm: Rm.Roomed(y, lq, fl, dn, q, b, a, m, Rm.Rest{Nt.Wd.adr{b}, Nt.Wd.adr{Wide(y, b, Nat.sub(top, t))}, Nat.add(Nat.sub(top, t), b), Full.of(y, b, Nat.sub(top, t), full), end, next}, g, xs, fs)) ->
  Ends(y, lq, fl, dn, g, xs, a, Code.low(y), q, [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}, Nt.Wd.adr{t}, Nt.Wd.adr{b}, w5, w6, w7, w8], Hp.State.of(m, Regs.major(y, b, t, top, full, end, next), g), fs):
  (+e, (run, got)) = rm
  +u = Nat.sub(top, t)
  +uu = K.le.trans(u, top, end, Sl.sub.le(top, t, tt), te)
  (e, ((Nt.Wd.num{u}, (O.span(top, t, tt, Ft.below(u, end, c, uu)), (Nt.Wd.adr{Nat.add(u, b)}, (O.plus(b, u, Ft.below(Nat.add(u, b), end, c, ue)), (Nt.Wd.adr{Wide(y, b, u)}, (wide.exp(y, b, u, end, c, slack, uu, ue, ob),
    (Nt.Wd.adr{Full.of(y, b, u, full)}, (full.exp(y, b, u, full, far.exp(y, b, u, end, c, slack, uu, ue)), ([Nt.Wd.adr{b}, Nt.Wd.num{a}], ({==}, run)))))))))), got))

# The old space after the slide
# -----------------------------

def kept.sum(+u: Nat, +t: Nat, +top: Nat, +w: Nat, +n: Nat, +l: Nat, +e: Sp.Le(Nat.add(t, u), top), +le: Sp.Le(top, Nat.add(w, Nat.add(n, t))), +hw: Sp.Le(w, l), +hn: Sp.Le(n, Nu.n40())) -> Sp.Le(u, Nat.add(Nu.n40(), l)):
  L.le.less(t, u, Nat.add(Nu.n40(), l), L.lin([u, t, top, w, n, l], L.P{L.V{1n}, L.V{0n}}, L.P{L.V{1n}, L.P{L.C{Nu.n40()}, L.V{5n}}}, [L.F{L.P{L.V{1n}, L.V{0n}}, L.V{2n}}, L.F{L.V{2n}, L.P{L.V{3n}, L.P{L.V{4n}, L.V{1n}}}}, L.F{L.V{3n}, L.V{5n}}, L.F{L.V{4n}, L.C{Nu.n40()}}],
    (e, (le, (hw, (hn, Unit{})))), {==}))

# all cells are young; or the memory up to end is there to collect all of them later, with a
# more words
def Later(+y: Rt.Layout, lq: Sp.Lim, +b: Nat, +a: Nat, +t: Nat, +end: Nat) -> Data:
  match lq:
    case Sp.Lim.none{}:
      Unit
    case Sp.Lim.most{_, _}:
      Sp.Alt({b == Rt.Layout.old(y) : Nat}, Sp.Regs.ready(y, Nat.add(a, t), end))

def later.up(+y: Rt.Layout, lq: Sp.Lim, +b: Nat, +a: Nat, +t: Nat, +end: Nat, +end2: Nat, h: Later(y, lq, b, a, t, end), +up: Sp.Le(end, end2)) -> Later(y, lq, b, a, t, end2):
  match lq h:
    case Sp.Lim.none{} _:
      Unit{}
    case Sp.Lim.most{_, _} Inl{e}:
      Inl{e}
    case Sp.Lim.most{_, _} Inr{r}:
      Inr{Rm.ready.le(y, Nat.add(a, t), Nat.add(a, t), end, end2, r, K.le.refl(Nat.add(a, t)), up)}

def Low.bound(+y: Rt.Layout, +lq: Sp.Lim, +g: Hp.Eng, +a: Nat, +b: Nat, +u: Nat, +full: Nat, +end: Nat) -> Data:
  Sp.And(Re.Bound(y, lq, g, full), Rm.Asks(y, lq, a, Nat.add(u, b), full, end))

# the bounds of a run hold for the new Reg.full
def bound.full(+y: Rt.Layout, lq: Sp.Lim, +g: Hp.Eng, +full: Nat, +xs: Sp.Tree, +a: Nat, +t: Nat, +top: Nat, +b: Nat, +u: Nat, bd: Re.Bound(y, lq, g, full), k: Sp.Lim.asks(lq, xs, a), eb: {b == Rt.Layout.old(y) : Nat}, +e: Sp.Le(Nat.add(t, u), top),
  +le: Sp.Le(top, Nat.add(Sp.Tree.words(xs), Nat.add(Sp.Tree.count(xs), t))), +few: Sp.Le(Sp.Tree.count(xs), Nu.n40()), +end: Nat) -> Low.bound(y, lq, g, a, b, u, Far(y, b, u), end):
  match lq bd k:
    case Sp.Lim.none{} _ _:
      (Unit{}, Unit{})
    case Sp.Lim.most{+l, +a0} Tuple{o, Tuple{_, r}} Tuple{hw, ha}:
      %Equal.sym(Nat, b, Rt.Layout.old(y), eb) : Low.bound(y, Sp.Lim.most{l, a0}, g, a, _, u, Far(y, _, u), end)
      ((o, (Nd.need.full(l, Rt.Layout.old(y), Rt.Layout.slack(y), u, kept.sum(u, t, top, Sp.Tree.words(xs), Sp.Tree.count(xs), l, e, le, hw, few)), r)),
        Inl{(ha, K.le.trans(Nat.add(u, Rt.Layout.old(y)), Nat.add(Nt.Nat.half(u), Nat.add(u, Rt.Layout.old(y))), Far(y, Rt.Layout.old(y), u), L.le.up(Nt.Nat.half(u), Nat.add(u, Rt.Layout.old(y))), L.le.up(Rt.Layout.slack(y), Nat.add(Nt.Nat.half(u), Nat.add(u, Rt.Layout.old(y))))))})

# or the old one stays, and the memory for later is there
def bound.later(+y: Rt.Layout, lq: Sp.Lim, +g: Hp.Eng, +full: Nat, +a: Nat, +t: Nat, +b: Nat, +u: Nat, +end: Nat, bd: Re.Bound(y, lq, g, full), lt: Later(y, lq, b, a, t, end), no: {Nat.is_eq(b, Rt.Layout.old(y)) == False{} : Bool}, +ub: Sp.Le(Nat.add(u, b), t)) ->
  Low.bound(y, lq, g, a, b, u, full, end):
  match lq bd lt:
    case Sp.Lim.none{} _ _:
      (Unit{}, Unit{})
    case Sp.Lim.most{+l, +a0} d Inl{e}:
      K.ft(Low.bound(y, Sp.Lim.most{l, a0}, g, a, b, u, full, end), Equal.trans(Bool, True{}, Nat.is_eq(b, Rt.Layout.old(y)), False{}, (%e : {True{} == Nat.is_eq(b, _) : Bool}; Equal.sym(Bool, Nat.is_eq(b, b), True{}, K.eq.refl(b))), no))
    case Sp.Lim.most{_, _} d Inr{r}:
      (d, Inr{Rm.ready.le(y, Nat.add(a, Nat.add(u, b)), Nat.add(a, t), end, end, r, K.le.mono(a, Nat.add(u, b), t, ub), K.le.refl(end))})

def bound.low(eq: Bool, +y: Rt.Layout, +lq: Sp.Lim, +g: Hp.Eng, +full: Nat, +xs: Sp.Tree, +a: Nat, +t: Nat, +top: Nat, +b: Nat, +u: Nat, +end: Nat, bd: Re.Bound(y, lq, g, full), k: Sp.Lim.asks(lq, xs, a), lt: Later(y, lq, b, a, t, end), +same: {Nat.is_eq(b, Rt.Layout.old(y)) == eq : Bool},
  +e: Sp.Le(Nat.add(t, u), top), +le: Sp.Le(top, Nat.add(Sp.Tree.words(xs), Nat.add(Sp.Tree.count(xs), t))), +few: Sp.Le(Sp.Tree.count(xs), Nu.n40()), +ub: Sp.Le(Nat.add(u, b), t)) -> Low.bound(y, lq, g, a, b, u, Bool.pick(Nat, eq, Far(y, b, u), full), end):
  match eq:
    case True{}:
      bound.full(y, lq, g, full, xs, a, t, top, b, u, bd, k, K.eq.nat(b, Rt.Layout.old(y), same), e, le, few, end)
    case False{}:
      bound.later(y, lq, g, full, a, t, b, u, end, bd, lt, same, ub)

def down.eq(+x: Nat, +n: Nat, +old: Nat, +t: Nat, e: {Nat.add(x, old) == t : Nat}) -> {Nat.sub(Nat.add(n, t), x) == Nat.add(n, old) : Nat}:
  Lw.sub.of(x, Nat.add(n, old), Nat.add(n, t), Equal.trans(Nat, Nat.add(x, Nat.add(n, old)), Nat.add(n, Nat.add(x, old)), Nat.add(n, t), K.add.swap(n, x, old), Equal.cong(Nat, Nat, b => Nat.add(n, b), Nat.add(x, old), t, e)))

# the cells, from the end of the roots to the new top
def cells.low(+ns: List<&2, Sp.Spot>, +x: Nat, +n: Nat, +old: Nat, +t: Nat, +top: Nat, +u: Nat, +ex: {Nat.add(x, old) == t : Nat}, +eu: {Nat.add(u, t) == top : Nat}, +fit: Sp.Spots.fit(ns, Nat.add(n, t), top)) ->
  Sp.Spots.fit(Lw.Shift.spots(x, ns), Nat.add(n, old), Nat.add(u, old)):
  +xt = {(%ex : Sp.Le(x, _); K.le.add(x, old)) : Sp.Le(x, t)}
  +xn = K.le.trans(x, t, Nat.add(n, t), xt, L.le.up(n, t))
  %down.eq(x, n, old, t, ex) : Sp.Spots.fit(Lw.Shift.spots(x, ns), _, Nat.add(u, old))
  %down.eq(x, u, old, t, ex) : Sp.Spots.fit(Lw.Shift.spots(x, ns), Nat.sub(Nat.add(n, t), x), _)
  Lw.fit.shift(ns, x, Nat.add(n, t), Nat.add(u, t), xn, K.le.trans(x, t, Nat.add(u, t), xt, L.le.up(u, t)), (%Equal.sym(Nat, Nat.add(u, t), top, eu) : Sp.Spots.fit(ns, Nat.add(n, t), _); fit : Sp.Spots.fit(ns, Nat.add(n, t), Nat.add(u, t))))

# the old space after the slide: the cells ns went down, and the cells rest are as before
def Low.rest(+y: Rt.Layout, +b: Nat, +u: Nat, +full: Nat, +end: Nat, +next: Nt.Wd) -> Rm.Rest:
  Rm.Rest{Nt.Wd.adr{b}, Nt.Wd.adr{Wide(y, b, u)}, Nat.add(u, b), Full.of(y, b, u, full), end, next}

def rest.low(+y: Rt.Layout, +lq: Sp.Lim, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +t: Nat, +b: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +ns: List<&2, Sp.Spot>, +rest: List<&2, Sp.Spot>, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +ok: En.Engine(g),
  +bt: Sp.Le(b, t), +shut: Yo.Shut(rest, Rt.Layout.old(y), b), +fit: Sp.Spots.fit(ns, Nat.add(Sp.Tree.count(xs), t), top), +te: Sp.Le(top, end), +le: Sp.Le(top, Nat.add(Sp.Tree.words(xs), Nat.add(Sp.Tree.count(xs), t))), +few: Sp.Le(Sp.Tree.count(xs), Nu.n40()),
  +bd: Re.Bound(y, lq, g, full), +k: Sp.Lim.asks(lq, xs, a), +lt: Later(y, lq, b, a, t, end), +ub: Sp.Le(Nat.add(Nat.sub(top, t), b), t)) ->
  Rm.Rest.is(y, Low.rest(y, b, Nat.sub(top, t), full, end, next), lq, g, Kp.app(Lw.Shift.spots(Nat.sub(t, b), ns), rest), b, xs, a):
  +n = Sp.Tree.count(xs)
  +u = Nat.sub(top, t)
  +x = Nat.sub(t, b)
  +qs = Lw.Shift.spots(x, ns)
  +tt = K.le.trans(t, Nat.add(n, t), top, L.le.up(n, t), Wr.fit.le(ns, Nat.add(n, t), top, fit))
  +tu = K.le.sub(t, top, tt)
  +eu = Equal.trans(Nat, Nat.add(u, t), Nat.add(t, u), top, K.add.comm(u, t), tu)
  +ex = Equal.trans(Nat, Nat.add(x, b), Nat.add(b, x), t, K.add.comm(x, b), K.le.sub(b, t, bt))
  +f3 = cells.low(ns, x, n, b, t, top, u, ex, eu, fit)
  (pg, (c, (ok, (({==}, ({==}, Yo.join(qs, rest, Rt.Layout.old(y), b, Nat.add(n, b), Nat.add(u, b), f3, shut, L.le.up(n, b)))),
    (K.le.trans(Nat.add(u, b), t, end, ub, K.le.trans(t, top, end, tt, te)), (Wr.fit.le(qs, Nat.add(n, b), Nat.add(u, b), f3),
      bound.low(Nat.is_eq(b, Rt.Layout.old(y)), y, lq, g, full, xs, a, t, top, b, u, end, bd, k, lt, {==}, L.le.eq(Nat.add(t, u), top, tu), le, few, ub)))))))

# The scan and the slide
# ----------------------

def Code.scan(+y: Rt.Layout) -> Nt.Ins:
  Nt.Ins.set{Nt.Reg.top(), Rt.Plus(Rt.L(3n), Rt.L(1n)), Nt.Ins.set{Nt.Reg.to(), Rt.L(3n),
    Nt.Ins.call{Rt.Rt.scan(), [Rt.L(3n)], Nt.Ins.call{Rt.Rt.slide(), [Rt.L(3n), Rt.L(4n)], Code.low(y)}}}}

def scan.wrap(+q: Nat, +y: Rt.Layout, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +fs: List<&2, Nt.Fun>, +r: Nat, +n: Nat, +a: Nat, +t: Nat, +b: Nat, +w5: Nt.Wd, +w6: Nt.Wd, +m1: List<&2, Nt.Wd>, +to: Nt.Wd, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +xs: Sp.Tree,
  +c: Ft.Cap(Sp.Pages.most(), end), +nt: Sp.Le(Nat.add(n, t), end), +m2: List<&2, Nt.Wd>, +top2: Nat, +m3: List<&2, Nt.Wd>,
  +run1: {Ps.Scan(q, t, m1, Regs.major(y, b, t, Nat.add(n, t), full, end, next), g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(m2, Regs.major(y, b, t, top2, full, end, next), g)} : Nt.Res},
  +run2: {Sl.Slide(q, t, b, m2, Regs.major(y, b, t, top2, full, end, next), g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(m3, Regs.major(y, b, t, top2, full, end, next), g)} : Nt.Res},
  low: Ends(y, lq, fl, dn, g, xs, a, Code.low(y), q, [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}, Nt.Wd.adr{t}, Nt.Wd.adr{b}, w5, w6, Nt.Wd.num{0n}, Nt.Wd.num{0n}], Hp.State.of(m3, Regs.major(y, b, t, top2, full, end, next), g), fs)) ->
  Ends(y, lq, fl, dn, g, xs, a, Code.scan(y), q, [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}, Nt.Wd.adr{t}, Nt.Wd.adr{b}, w5, w6], Hp.State.of(m1, Sp.Regs{Rt.Layout.start(y), Rt.Layout.lim(y), Nt.Wd.adr{b}, to, t, full, end, next}, g), fs):
  (+e, (rest, got)) = low
  (e, ((Nt.Wd.adr{Nat.add(n, t)}, (O.plus(t, n, Ft.below(Nat.add(n, t), end, c, nt)), (Nt.Wd.adr{t}, ({==},
    ([Nt.Wd.adr{t}], (Nt.Wd.num{0n}, (Hp.State.of(m2, Regs.major(y, b, t, top2, full, end, next), g), ({==}, (run1,
      ([Nt.Wd.adr{t}, Nt.Wd.adr{b}], (Nt.Wd.num{0n}, (Hp.State.of(m3, Regs.major(y, b, t, top2, full, end, next), g), ({==}, (run2, rest)))))))))))))), got))

# the memory of arrays is below all cells
def flat.low(+m: List<&2, Nt.Wd>, +vs: List<&2, Nt.Wd>, +a: Nat, +fl: Nt.Wd, two: Sp.Le(2n, a), e: {Nt.Mem.get(m, Nt.Flat.at()) == fl : Nt.Wd}) -> {Nt.Mem.get(Nt.Mem.put(vs, m, a), Nt.Flat.at()) == fl : Nt.Wd}:
  Equal.trans(Nt.Wd, Nt.Mem.get(Nt.Mem.put(vs, m, a), Nt.Flat.at()), Nt.Mem.get(m, Nt.Flat.at()), fl, M.get.low(vs, m, a, Nt.Flat.at(), two), e)

# What holds of a collection
# --------------------------

# the trees xs of the roots, a words of room, in a linked program, within the bounds of lq
def Good(+y: Rt.Layout, +lq: Sp.Lim, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat) -> Data:
  Sp.And(Sp.Layout.fine(y), Sp.And(Sp.Funs.in(Rt.Runtime.funs.of(y), fs), Sp.And(Sp.Le(Sp.Tree.count(xs), Nu.n40()), Sp.And(Sp.Lim.asks(lq, xs, a), Sp.Le(a, U32.to_nat(Sp.Ask.most()))))))

# for a variable a: Bend would count for a sum
def good.of(+y: Rt.Layout, +lq: Sp.Lim, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat, fine: Sp.Layout.fine(y), linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs), few: Sp.Le(Sp.Tree.count(xs), Nu.n40()), asks: Sp.Lim.asks(lq, xs, a), ask: Sp.Le(a, U32.to_nat(Sp.Ask.most()))) ->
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
  K.le.trans(4n, Nu.n32(), Rt.Layout.start(y), {==}, a)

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

# there are steps for n words of the memory
def steps.below(+g: Hp.Eng, +q: Nat, +n: Nat, +end: Nat, +ok: En.Engine(g), +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +enough: Rm.Enough(g, q), +le: Sp.Le(n, end)) -> Sp.Le(1n+n, 1n+q):
  K.le.trans(n, end, q, le, K.le.trans(end, 4n+end, q, L.le.up(4n, end), Rm.enough.end(q, end, Nat.mul(Hp.Eng.max(g), Nt.Page.words()), enough, Rm.end.most(g, end, ok, pg))))

def enough.later(+g: Hp.Eng, +h: Hp.Eng, +q: Nat, gr: En.Grown(g, h), e: Rm.Enough(g, q)) -> Rm.Enough(h, q):
  %Equal.sym(Nat, Hp.Eng.max(h), Hp.Eng.max(g), Re.max.later(g, h, gr)) : Sp.Le(4n+Nat.mul(_, Nt.Page.words()), q)
  e

# the sums: ys is the size of the cells that moved, and top their new end
def under.le(+u: Nat, +t: Nat, +top: Nat, +ys: Nat, +n: Nat, +b: Nat, +e: Sp.Le(Nat.add(u, t), top), +le: Sp.Le(top, Nat.add(ys, Nat.add(n, t))), +sz: Sp.Le(Nat.add(ys, Nat.add(n, b)), t)) -> Sp.Le(Nat.add(u, b), t):
  L.lin([u, t, top, ys, n, b], L.P{L.V{0n}, L.V{5n}}, L.V{1n}, [L.F{L.P{L.V{0n}, L.V{1n}}, L.V{2n}}, L.F{L.V{2n}, L.P{L.V{3n}, L.P{L.V{4n}, L.V{1n}}}}, L.F{L.P{L.V{3n}, L.P{L.V{4n}, L.V{5n}}}, L.V{1n}}], (e, (le, (sz, Unit{}))), {==})

# when dn is True, all cells of the old space move
def Fresh(dn: Bool, +y: Rt.Layout, +b: Nat) -> Data:
  match dn:
    case True{}:
      {b == Rt.Layout.old(y) : Nat}
    case False{}:
      Unit

def dense.low(dn: Bool, +y: Rt.Layout, +b: Nat, +m: List<&2, Nt.Wd>, +cs: List<&2, Sp.Spot>, +zs: Sp.Tree, +u: Nat, fr: Fresh(dn, y, b), hz: Sp.Holds.list(zs, m, Nil{}, cs, b), +eu: {u == Sp.Tree.count(zs) : Nat}, +n: Nat, +nz: Sp.Le(n, Sp.Tree.count(zs)), +xs: Sp.Tree, +pz: In.Parts(zs, xs)) -> Rm.Dense(dn, y, m, cs, Nat.add(u, b), n, b, xs):
  match dn:
    case False{}:
      Unit{}
    case True{}:
      +e = {fr : {b == Rt.Layout.old(y) : Nat}}
      %Equal.sym(Nat, b, Rt.Layout.old(y), e) : Rm.Dense(True{}, y, m, cs, Nat.add(u, _), n, _, xs)
      (zs, ((%e : Sp.Holds.list(zs, m, Nil{}, cs, _); hz), (Equal.cong(Nat, Nat, k => Nat.add(k, Rt.Layout.old(y)), Sp.Tree.count(zs), u, Equal.sym(Nat, u, Sp.Tree.count(zs), eu)), (K.le.refl(Rt.Layout.old(y)), (L.le.right(n, u, Rt.Layout.old(y), (%Equal.sym(Nat, u, Sp.Tree.count(zs), eu) : Sp.Le(n, _); nz)), pz)))))

# the cells ys from b to t have moved past t: the scan is over. The cells rest stay
def major.scan(+q: Nat, +y: Rt.Layout, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat, +good: Good(y, lq, fs, xs, a), +r: Nat, +t: Nat, +b: Nat, +w5: Nt.Wd, +w6: Nt.Wd, +m1: List<&2, Nt.Wd>, +to: Nt.Wd, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng,
  +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +ok: En.Engine(g), +enough: Rm.Enough(g, q), +bt: Sp.Le(b, t), +bd: Re.Bound(y, lq, g, full), +lt: Later(y, lq, b, a, t, end), +ys: List<&2, Sp.Spot>, +rest: List<&2, Sp.Spot>, +shut: Yo.Shut(rest, Rt.Layout.old(y), b),
  +sz: Sp.Le(Nat.add(Mk.Size(ys), Nat.add(Sp.Tree.count(xs), b)), t), +he: Sp.Le(Nat.add(Mk.Size(ys), Nat.add(Sp.Tree.count(xs), t)), end),
  +yo: Fresh(dn, y, b), +all: Al.All(Lk.Env{Rt.Layout.start(y), Rt.Layout.lim(y), full, end, next, g, fs, end}, In.Zone{b, t, t, Nat.add(Sp.Tree.count(xs), t), Nat.add(Mk.Size(ys), Nat.add(Sp.Tree.count(xs), t)), ys, rest, xs, fl, m1}, 1n+q, m1)) ->
  Ends(y, lq, fl, dn, g, xs, a, Code.scan(y), 1n+q, [Nt.Wd.adr{r}, Nt.Wd.num{Sp.Tree.count(xs)}, Nt.Wd.num{a}, Nt.Wd.adr{t}, Nt.Wd.adr{b}, w5, w6], Hp.State.of(m1, Sp.Regs{Rt.Layout.start(y), Rt.Layout.lim(y), Nt.Wd.adr{b}, to, t, full, end, next}, g), fs):
  (fine, (linked, (few, (asks, ask)))) = good
  (+m2, (+top, (+ns, (+zs, (run1, ((f2, (hx, (hz, (fit, (sum, (tens, (pz, _))))))), le)))))) = all
  +old = Rt.Layout.old(y)
  +n = Sp.Tree.count(xs)
  +x = Nat.sub(t, b)
  +u = Nat.sub(top, t)
  +cz = Sp.Tree.count(zs)
  +m3 = Lw.Slid(cz, x, b, t, m2)
  +te = K.le.trans(top, Nat.add(Mk.Size(ys), Nat.add(n, t)), end, tens, he)
  +ntop = Wr.fit.le(ns, Nat.add(n, t), top, fit)
  +fit2 = Lw.fit.down(ns, t, Nat.add(n, t), top, L.le.up(n, t), fit)
  +tt = Wr.fit.le(ns, t, top, fit2)
  +ob = Wr.aged.le(rest, old, b, b, Yo.shut.aged(rest, old, b, shut))
  +four = K.le.trans(4n, old, b, K.le.trans(4n, Rt.Layout.start(y), old, fine.start(y, fine), K.le.add(Rt.Layout.start(y), Rt.Layout.nursery(y))), ob)
  +ex = Equal.trans(Nat, Nat.add(x, b), Nat.add(b, x), t, K.add.comm(x, b), K.le.sub(b, t, bt))
  +ub = under.le(u, t, top, Mk.Size(ys), n, b, L.le.eq(Nat.add(u, t), top, Equal.trans(Nat, Nat.add(u, t), Nat.add(t, u), top, K.add.comm(u, t), K.le.sub(t, top, tt))), tens, sz)
  +nz = L.le.less(t, n, cz, L.lin([t, n, cz, top], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{0n}, L.V{2n}}, [L.F{L.P{L.V{1n}, L.V{0n}}, L.V{3n}}, L.F{L.V{3n}, L.P{L.V{2n}, L.V{0n}}}], (ntop, (L.eq.le(top, Nat.add(cz, t), sum), Unit{})), {==}))
  +cze = K.le.trans(cz, top, end, (%sum : Sp.Le(cz, _); K.le.add(cz, t) : Sp.Le(cz, top)), te)
  +hold3 = Lw.slid.list(xs, zs, x, b, t, top, m2, ns, rest, old, four, ex, fit2, shut, hz, sum, hx, nz)
  +hold4 = Lw.slid.list(zs, zs, x, b, t, top, m2, ns, rest, old, four, ex, fit2, shut, hz, sum, hz, K.le.refl(cz))
  +dense = dense.low(dn, y, b, m3, Kp.app(Lw.Shift.spots(x, ns), rest), zs, u, yo, hold4, Lw.sub.of(t, cz, top, Equal.trans(Nat, Nat.add(t, cz), Nat.add(cz, t), top, K.add.comm(t, cz), sum)), n, nz, xs, pz)
  +rest3 = rest.low(y, lq, g, xs, a, t, b, top, full, end, next, ns, rest, pg, c, ok, bt, shut, fit, te, le, few, bd, asks, lt, ub)
  +se = Rm.enough.end(1n+q, end, Nat.mul(Hp.Eng.max(g), Nt.Page.words()), steps.up(g, q, enough), Rm.end.most(g, end, ok, pg))
  scan.wrap(1n+q, y, lq, fl, dn, fs, r, n, a, t, b, w5, w6, m1, to, full, end, next, g, xs, c, K.le.trans(Nat.add(n, t), top, end, ntop, te), m2, top, m3, run1,
    Sl.slide.run(1n+q, cz, x, t, b, m2, Rt.Layout.start(y), Rt.Layout.lim(y), Nt.Wd.adr{b}, t, top, full, end, next, g, fs, Fu.slide(y, fs, linked), end, pg, c, K.le.trans(2n, 4n, b, {==}, four), te, bt, {==}, Sl.sub.le(t, b, bt), K.le.trans(t, top, end, tt, te), sum,
      K.le.trans(1n+cz, 4n+end, 1n+q, K.le.trans(1n+cz, 1n+end, 4n+end, cze, L.le.up(3n, 1n+end)), se), Dw.words.of(zs, x, t, top, m2, ns, rest, t, fit2, Yo.shut.out(rest, old, b, t, top, top, shut, bt, K.le.trans(b, t, top, bt, tt)), K.le.trans(4n, b, t, four, bt), hz)),
    major.low(1n+q, y, lq, fl, dn, fs, r, n, a, t, b, w5, w6, Nt.Wd.num{0n}, Nt.Wd.num{0n}, m3, top, full, end, next, g, xs, c, fine.slack(y, fine), tt, te, K.le.trans(Nat.add(u, b), t, end, ub, K.le.trans(t, top, end, tt, te)), ob,
      Rm.room.run(q, y, fine, lq, fl, dn, fs, Fu.room(y, fs, linked), Fu.ensure(y, fs, linked), fine.grow(y, fine), b, a, ask, m3, Low.rest(y, b, u, full, end, next), g, Kp.app(Lw.Shift.spots(x, ns), rest), xs, hold3, flat.low(m2, Sl.Shift.words(x, t, Hp.Mem.words(cz, m2, t)), b, fl, K.le.trans(2n, 4n, b, {==}, four), f2), dense, rest3, fine.spare(y, fine),
        steps.max(g, q, enough), M.le.or(a, Nat.sub(Rt.Layout.nursery(y), Rt.Layout.spare(y))))))

# The whole function
# ------------------

def Code.major(+y: Rt.Layout) -> Nt.Ins:
  Nt.Ins.let{Rt.Reg(Nt.Reg.top()), Nt.Ins.let{Rt.Reg(Nt.Reg.from()), Nt.Ins.call{Rt.Rt.ensure(), [Rt.Plus(Rt.Plus(Rt.L(3n), Rt.L(1n)), Rt.Span(Rt.L(4n), Rt.L(3n)))],
    Rt.If1(Nt.Test.none{}, Rt.L(5n), Rt.Ret(Nt.Wd.none{}), Nt.Ins.call{Rt.Rt.copy(), [Rt.L(0n), Rt.L(3n), Rt.L(1n)], Code.scan(y)})}}}

# the address that it asks for
def Major.arg(+n: Nat, +t: Nat, +b: Nat) -> Nat:
  Nat.add(Nat.sub(t, b), Nat.add(n, t))

def ask.few(+n: Nat, +l: U32, +few: Sp.Le(n, Nu.n40()), ok: {U32.is_le(40, l) == True{} : Bool}) -> Sp.Le(n, U32.to_nat(l)):
  K.le.trans(n, U32.to_nat(40), U32.to_nat(l), few, Nm.lit.le(40, l, ok))

def roots.fit(+n: Nat, +t: Nat, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +few: Sp.Le(n, Nu.n40()), +te: Sp.Le(t, end)) -> {Nt.Nat.fits(Nat.add(n, t)) == True{} : Bool}:
  Ft.near(Nat.add(n, t), end, c, Rm.room.two(n, t, end, U32.to_nat(Sp.Ask.most()), ask.few(n, Sp.Ask.most(), few, {==}), te))

def major.exp(+n: Nat, +t: Nat, +b: Nat, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +few: Sp.Le(n, Nu.n40()), +te: Sp.Le(t, end), +bt: Sp.Le(b, t)) ->
  {Nt.Wds.cons(Nt.Exp.op.run(Nt.Op.plus{}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{t}, Nt.Wd.num{n}), Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{t}, Nt.Wd.adr{b})), Some{Nil{}}) == Some{[Nt.Wd.adr{Major.arg(n, t, b)}]} : Maybe<&2, List<&2, Nt.Wd>>}:
  +d = Nat.sub(t, b)
  +de = K.le.trans(d, t, end, Sl.sub.le(t, b, bt), te)
  +p1 = Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{t}, Nt.Wd.num{n})
  +p2 = Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{t}, Nt.Wd.adr{b})
  Ps.one(Nt.Exp.op.run(Nt.Op.plus{}, p1, p2), Nt.Wd.adr{Major.arg(n, t, b)}, Sl.both(Nt.Op.plus{}, p1, p2, Nt.Wd.adr{Nat.add(n, t)}, Nt.Wd.num{d}, Some{Nt.Wd.adr{Major.arg(n, t, b)}},
    O.plus(t, n, roots.fit(n, t, end, c, few, te)), O.span(t, b, bt, Ft.below(d, end, c, de)),
    O.plus(Nat.add(n, t), d, Ft.near(Nat.add(d, Nat.add(n, t)), end, c, Rm.room.sum(d, n, t, end, U32.to_nat(Sp.Ask.most()), de, ask.few(n, Sp.Ask.most(), few, {==}), te)))))

# the end of the code from the copy of the roots on
def copy.wrap(+q: Nat, +y: Rt.Layout, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +fs: List<&2, Nt.Fun>, +r: Nat, +n: Nat, +a: Nat, +t: Nat, +b: Nat, +m: List<&2, Nt.Wd>, +rg: Sp.Regs, +g: Hp.Eng, +h: Hp.Eng, +xs: Sp.Tree, +c0: {Nt.State.exp(Hp.State.of(m, rg, g), Rt.Reg(Nt.Reg.top()), []) == Some{Nt.Wd.adr{t}} : Maybe<&2, Nt.Wd>},
  +c1: {Nt.State.exp(Hp.State.of(m, rg, g), Rt.Reg(Nt.Reg.from()), []) == Some{Nt.Wd.adr{b}} : Maybe<&2, Nt.Wd>},
  +e2: Nat, +rg1: Sp.Regs, +args: {Nt.State.exps(Hp.State.of(m, rg, g), [Rt.Plus(Rt.Plus(Rt.L(3n), Rt.L(1n)), Rt.Span(Rt.L(4n), Rt.L(3n)))], [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}, Nt.Wd.adr{t}, Nt.Wd.adr{b}]) == Some{[Nt.Wd.adr{e2}]} : Maybe<&2, List<&2, Nt.Wd>>},
  +run1: {En.Ensure(q, e2, m, rg, g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(m, rg1, h)} : Nt.Res}, +m1: List<&2, Nt.Wd>,
  +run2: {Sp.Fn.run(q, Nt.Fn.rt{Rt.Rt.copy()}, [Nt.Wd.adr{r}, Nt.Wd.adr{t}, Nt.Wd.num{n}], Hp.State.of(m, rg1, h), fs) == Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(m1, rg1, h)} : Nt.Res},
  +gr: En.Grown(g, h), rest: Ends(y, lq, fl, dn, h, xs, a, Code.scan(y), q, [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}, Nt.Wd.adr{t}, Nt.Wd.adr{b}, Nt.Wd.num{0n}, Nt.Wd.num{0n}], Hp.State.of(m1, rg1, h), fs)) ->
  Ends(y, lq, fl, dn, g, xs, a, Code.major(y), q, [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}], Hp.State.of(m, rg, g), fs):
  (+e, (rst, got)) = rest
  (e, ((Nt.Wd.adr{t}, (c0, (Nt.Wd.adr{b}, (c1, ([Nt.Wd.adr{e2}], (Nt.Wd.num{0n}, (Hp.State.of(m, rg1, h), (args, (run1, Inr{({==},
    ([Nt.Wd.adr{r}, Nt.Wd.adr{t}, Nt.Wd.num{n}], (Nt.Wd.num{0n}, (Hp.State.of(m1, rg1, h), ({==}, (run2, rst))))))}))))))))), Rm.got.back(y, lq, fl, dn, g, h, xs, a, e, gr, got)))

def Regs.rest(+y: Rt.Layout, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd) -> Sp.Regs:
  Rm.Rest.regs(y, Rm.Rest{from, to, top, full, end, next})

# how the old space is before it: its young cells start at b, and they have room for the n
# roots among them
def Aged(+y: Rt.Layout, +cs: List<&2, Sp.Spot>, +n: Nat, +t: Nat, +b: Nat) -> Data:
  Sp.And(Sp.Spots.aged(cs, Rt.Layout.old(y), t, b), Sp.Le(Nat.add(Mk.Size(Yo.Young(cs)), Nat.add(n, b)), t))

def ens.le(+ys: Nat, +n: Nat, +t: Nat, +b: Nat, +d: Nat, +end: Nat, +sz: Sp.Le(Nat.add(ys, Nat.add(n, b)), t), +e: Sp.Le(t, Nat.add(d, b)), +le: Sp.Le(Nat.add(d, Nat.add(n, t)), end)) -> Sp.Le(Nat.add(ys, Nat.add(n, t)), end):
  L.lin([ys, n, t, b, d, end], L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.V{5n}, [L.F{L.P{L.V{0n}, L.P{L.V{1n}, L.V{3n}}}, L.V{2n}}, L.F{L.V{2n}, L.P{L.V{4n}, L.V{3n}}}, L.F{L.P{L.V{4n}, L.P{L.V{1n}, L.V{2n}}}, L.V{5n}}], (sz, (e, (le, Unit{}))), {==})

def aged.two(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +cs: List<&2, Sp.Spot>, +n: Nat, +t: Nat, +b: Nat, ag: Aged(y, cs, n, t, b), bt: Sp.Le(b, t)) -> Sp.Le(2n, t):
  (ages, _) = ag
  +old = Rt.Layout.old(y)
  K.le.trans(2n, 4n, t, {==}, K.le.trans(4n, Rt.Layout.start(y), t, fine.start(y, fine), K.le.trans(Rt.Layout.start(y), old, t, K.le.add(Rt.Layout.start(y), Rt.Layout.nursery(y)),
    K.le.trans(old, b, t, L.fst(Sp.Le(old, b), Sp.Le(b, t), Wr.aged.from(cs, old, t, b, ages)), bt))))

# the memory reaches e2: the young cells of cs, up to t, move past it
def major.go(+q: Nat, +y: Rt.Layout, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat, +good: Good(y, lq, fs, xs, a), +r: Nat, +m: List<&2, Nt.Wd>, +b: Nat, +to: Nt.Wd, +t: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +h: Hp.Eng, +cs: List<&2, Sp.Spot>,
  +pg: {end == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, +ok: En.Engine(h), +c: Ft.Cap(Sp.Pages.most(), end), +enough: Rm.Enough(h, q), +ag: Aged(y, cs, Sp.Tree.count(xs), t, b), +hx: Sp.Holds.list(xs, m, Nil{}, cs, r), +wf: {Nt.Mem.get(m, Nt.Flat.at()) == fl : Nt.Wd}, +yo: Fresh(dn, y, b),
  +bd: Re.Bound(y, lq, h, full), +lt: Later(y, lq, b, a, t, end), +le: Sp.Le(Major.arg(Sp.Tree.count(xs), t, b), end)) ->
  Ends(y, lq, fl, dn, h, xs, a, Code.scan(y), 1n+q, [Nt.Wd.adr{r}, Nt.Wd.num{Sp.Tree.count(xs)}, Nt.Wd.num{a}, Nt.Wd.adr{t}, Nt.Wd.adr{b}, Nt.Wd.num{0n}, Nt.Wd.num{0n}], Hp.State.of(Cp.Copied(Sp.Tree.count(xs), m, r, t), Regs.rest(y, Nt.Wd.adr{b}, to, t, full, end, next), h), fs):
  (fine, (linked, (few, (asks, ask)))) = good
  (ages, sz) = ag
  +old = Rt.Layout.old(y)
  +n = Sp.Tree.count(xs)
  +ys = Yo.Young(cs)
  +rest = Yo.Under(cs)
  +ens = Nat.add(Mk.Size(ys), Nat.add(n, t))
  +m1 = Cp.Copied(n, m, r, t)
  +fy = Yo.parts.young(cs, old, t, b, ages)
  +shut = Yo.parts.under(cs, old, t, b, ages)
  +fr = Wr.aged.from(cs, old, t, b, ages)
  +ob = L.fst(Sp.Le(old, b), Sp.Le(b, t), fr)
  +bt = L.snd(Sp.Le(old, b), Sp.Le(b, t), fr)
  +fo = K.le.trans(4n, Rt.Layout.start(y), old, fine.start(y, fine), K.le.add(Rt.Layout.start(y), Rt.Layout.nursery(y)))
  +keeps = Hp.put(m, Nil{}, cs, Hp.Mem.words(n, m, r), t, K.le.trans(4n, old, t, fo, K.le.trans(old, b, t, ob, bt)), Unit{}, Wr.aged.above(cs, old, t, b, ages, t, List.length(&2, Nt.Wd, Hp.Mem.words(n, m, r)), K.le.refl(t)))
  +h0 = Li.list.put(xs, m, Nil{}, cs, r, m1, Nil{}, cs, t, keeps, Li.words.put(n, m, r, m, t), hx)
  +h1 = Yo.turn(xs, m1, ys, rest, old, b, t, fy, shut, Sp.At.list{t}, (%Equal.sym(List<&2, Sp.Spot>, Kp.app(ys, rest), cs, Yo.parts.app(cs)) : Sp.Holds.list(xs, m1, Nil{}, _, t); h0 : Sp.Holds.list(xs, m1, Nil{}, Kp.app(ys, rest), t)))
  +ze = {In.Zone{b, t, t, Nat.add(n, t), ens, ys, rest, xs, fl, m1} : In.Zone}
  +v = {Lk.Env{Rt.Layout.start(y), Rt.Layout.lim(y), full, end, next, h, fs, end} : Lk.Env}
  +se = Rm.enough.end(1n+q, end, Nat.mul(Hp.Eng.max(h), Nt.Page.words()), steps.up(h, q, enough), Rm.end.most(h, end, ok, pg))
  +ee = ens.le(Mk.Size(ys), n, t, b, Nat.sub(t, b), end, sz, L.eq.le(t, Nat.add(Nat.sub(t, b), b), Equal.trans(Nat, Nat.add(Nat.sub(t, b), b), Nat.add(b, Nat.sub(t, b)), t, K.add.comm(Nat.sub(t, b), b), K.le.sub(b, t, bt))), le)
  +fuel = L.lin([t, ens, q, end], L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.P{L.C{1n}, L.V{2n}}, L.V{0n}}, [L.F{L.V{1n}, L.V{3n}}, L.F{L.P{L.C{4n}, L.V{3n}}, L.P{L.C{1n}, L.V{2n}}}], (ee, (se, Unit{})), {==})
  major.scan(q, y, lq, fl, dn, fs, xs, a, (fine, (linked, (few, (asks, ask)))), r, t, b, Nt.Wd.num{0n}, Nt.Wd.num{0n}, m1, to, full, end, next, h, pg, c, ok, enough, bt, bd, lt, ys, rest, shut, sz, ee, yo,
    Al.scan.all(1n+q, v, ze, m1, (pg, (c, (Fu.scan(y, fs, linked), (Fu.move(y, fs, linked), (Fu.copy(y, fs, linked), Fu.follow(y, fs, linked)))))), (K.le.trans(4n, old, b, fo, ob), (fy, ((K.le.refl(t), Sm.far.of(rest, b, t, t, ens, Yo.shut.out(rest, old, b, b, t, t, shut, K.le.refl(b), bt))), L.le.up(n, t)))), ((flat.low(m, Hp.Mem.words(n, m, r), t, fl, K.le.trans(2n, 4n, t, {==}, K.le.trans(4n, old, t, fo, K.le.trans(old, b, t, ob, bt))), wf), {==}), ({==}, (h1, K.le.refl(ens)))), (ee, fuel)))

# Rt.major with the roots at r, in the old space
def Majored(+y: Rt.Layout, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +k: Nat, +r: Nat, +n: Nat, +a: Nat, +m: List<&2, Nt.Wd>, +rg: Sp.Regs, +g: Hp.Eng, +xs: Sp.Tree, +fs: List<&2, Nt.Fun>) -> Data:
  Hp.Ex(Rm.Got, e => Sp.And({Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.major()}, [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}], Hp.State.of(m, rg, g), fs) == Rm.Got.res(e) : Nt.Res}, Rm.Got.is(y, lq, fl, dn, g, xs, a, e)))

def majored(+y: Rt.Layout, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +q: Nat, +r: Nat, +n: Nat, +a: Nat, +m: List<&2, Nt.Wd>, +rg: Sp.Regs, +g: Hp.Eng, +xs: Sp.Tree, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.major()}) == Some{Rt.Fun.major(y)} : Maybe<&2, Nt.Fun>},
  h: Ends(y, lq, fl, dn, g, xs, a, Code.major(y), q, [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}], Hp.State.of(m, rg, g), fs)) -> Majored(y, lq, fl, dn, 1n+q, r, n, a, m, rg, g, xs, fs):
  (+e, (run, got)) = h
  (e, (D.fun.run(Rt.Fun.major(y), q, [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}], Hp.State.of(m, rg, g), fs, Rm.Got.res(e), found, {==}, run), got))

def major.reach(+q: Nat, +y: Rt.Layout, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat, +good: Good(y, lq, fs, xs, a), +r: Nat, +m: List<&2, Nt.Wd>, +b: Nat, +to: Nt.Wd, +t: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +cs: List<&2, Sp.Spot>,
  +ok: En.Engine(g), +c: Ft.Cap(Sp.Pages.most(), end), +enough: Rm.Enough(g, q), +ag: Aged(y, cs, Sp.Tree.count(xs), t, b), +bt: Sp.Le(b, t), +te: Sp.Le(t, end), +hx: Sp.Holds.list(xs, m, Nil{}, cs, r), +wf: {Nt.Mem.get(m, Nt.Flat.at()) == fl : Nt.Wd}, +yo: Fresh(dn, y, b), +rn: Sp.Le(Nat.add(Sp.Tree.count(xs), r), t),
  +bd: Re.Bound(y, lq, g, full), +lt: Later(y, lq, b, a, t, end), +re: Re.Reach(y, lq, 1n+q, Major.arg(Sp.Tree.count(xs), t, b), m, Regs.rest(y, Nt.Wd.adr{b}, to, t, full, end, next), g, fs)) ->
  Ends(y, lq, fl, dn, g, xs, a, Code.major(y), 1n+q, [Nt.Wd.adr{r}, Nt.Wd.num{Sp.Tree.count(xs)}, Nt.Wd.num{a}], Hp.State.of(m, Regs.rest(y, Nt.Wd.adr{b}, to, t, full, end, next), g), fs):
  match good re:
    case Tuple{fine, Tuple{linked, Tuple{few, Tuple{asks, ask}}}} Inl{Tuple{h, Tuple{end1, Tuple{run, Tuple{pg1, Tuple{gr, Tuple{up, le}}}}}}}:
      +n = Sp.Tree.count(xs)
      +ok1 = Re.engine.later(g, h, gr, ok)
      +c1 = En.cap.of(h, end1, ok1, pg1)
      +e2 = Major.arg(n, t, b)
      +nt = K.le.trans(Nat.add(n, t), e2, end1, L.le.up(Nat.sub(t, b), Nat.add(n, t)), le)
      copy.wrap(1n+q, y, lq, fl, dn, fs, r, n, a, t, b, m, Regs.rest(y, Nt.Wd.adr{b}, to, t, full, end, next), g, h, xs, {==}, {==}, e2, Regs.rest(y, Nt.Wd.adr{b}, to, t, full, end1, next), major.exp(n, t, b, end, c, few, te, bt), run, Cp.Copied(n, m, r, t),
        Cp.copy.run(1n+q, n, m, Regs.rest(y, Nt.Wd.adr{b}, to, t, full, end1, next), h, fs, Fu.copy(y, fs, linked), r, t, end1, pg1, c1, (rn, nt), aged.two(y, fine, cs, n, t, b, ag, bt), steps.below(h, q, n, end1, ok1, pg1, enough.later(g, h, q, gr, enough), K.le.trans(n, Nat.add(n, t), end1, K.le.add(n, t), nt))), gr,
        major.go(q, y, lq, fl, dn, fs, xs, a, (fine, (linked, (few, (asks, ask)))), r, m, b, to, t, full, end1, next, h, cs, pg1, ok1, c1, enough.later(g, h, q, gr, enough), ag, hx, wf, yo, Re.bound.later(y, lq, g, h, full, gr, bd), later.up(y, lq, b, a, t, end, end1, lt, up), le))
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
  +bt = L.snd(Sp.Le(Rt.Layout.old(y), b), Sp.Le(b, t), Wr.aged.from(cs, Rt.Layout.old(y), t, b, ages))
  majored(y, lq, fl, dn, 1n+q, r, Sp.Tree.count(xs), a, m, rg, g, xs, fs, Fu.major(y, fs, linked), major.reach(q, y, lq, fl, dn, fs, xs, a, good, r, m, b, to, t, full, end, next, g, cs, ok, c, enough, ag, bt, te, hx, wf, yo, rn, bd, lt,
    Re.reach.eng(1n+q, y, lq, fs, Fu.ensure(y, fs, linked), fine.grow(y, fine), Major.arg(Sp.Tree.count(xs), t, b), m, rg, g, pg, ok, K.le.succ(2n+Hp.Eng.max(g), q, steps.max(g, q, enough)), room)))
