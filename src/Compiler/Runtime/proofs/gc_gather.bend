# collector: Rt.gather
# ====================

import Base
import ../../shared/wasm/kit.bend as K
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
import ./gc_scan.bend as Sc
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

# After the scan of the nursery
# -----------------------------

def Go.room() -> Nt.Ins:
  Rt.Go(Rt.Rt.room(), [Rt.L(0n), Rt.L(2n)])

def Go.major() -> Nt.Ins:
  Rt.Go(Rt.Rt.major(), [Rt.L(0n), Rt.L(1n), Rt.L(2n)])

# the old space ends past Reg.full
def Code.late(+y: Rt.Layout) -> Nt.Ins:
  +top = Rt.Reg(Nt.Reg.top())
  +full = Rt.Reg(Nt.Reg.full())
  Rt.Lt(Rt.Plus(top, Rt.N(Rt.Layout.old(y))), Rt.Plus(full, Rt.Span(Rt.A(0n), full)),
    Nt.Ins.call{Rt.Rt.ensure(), [Rt.Plus(Rt.Plus(top, Rt.Span(Rt.A(Rt.Layout.old(y)), top)), Nt.Exp.op{Nt.Op.add{}, Nt.Exp.op{Nt.Op.add{}, Rt.L(2n), Rt.L(2n)}, Rt.N(Rt.Layout.again(y))})],
      Rt.If1(Nt.Test.none{}, Rt.L(4n), Go.major(), Go.room())},
    Go.major())

def Code.after(+y: Rt.Layout) -> Nt.Ins:
  Nt.Ins.set{Nt.Reg.hp(), Rt.A(Rt.Layout.start(y)), Rt.Lt(Rt.Reg(Nt.Reg.top()), Rt.Reg(Nt.Reg.full()), Go.room(), Code.late(y))}

# the registers after the scan, and with an empty nursery
def Regs.after(+y: Rt.Layout, +hp: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd) -> Sp.Regs:
  Sp.Regs{hp, Rt.Layout.lim(y), Nt.Wd.adr{Rt.Layout.start(y)}, Nt.Wd.adr{hp}, top, full, end, next}

def Rest.after(+y: Rt.Layout, +hp: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd) -> Rm.Rest:
  Rm.Rest{Nt.Wd.adr{Rt.Layout.start(y)}, Nt.Wd.adr{hp}, top, full, end, next}

def Ls(+r: Nat, +n: Nat, +a: Nat) -> List<&2, Nt.Wd>:
  [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}, Nt.Wd.num{0n}]

# the collection of the old space can not need more: the roots were put at r, when the
# nursery had used words
def Both(+used: Nat, +r: Nat, +old: Nat, +end: Nat) -> Data:
  Sp.Le(Nat.add(Nat.add(Nat.add(used, Nat.add(24n, r)), Nat.add(used, Nat.add(24n, r))), 24n), Nat.add(old, end))

# the old space and its room ended at r, as today; or the memory up to end is there
def Rooted(+y: Rt.Layout, lq: Sp.Lim, +used: Nat, +r: Nat, +full: Nat, +end: Nat) -> Data:
  match lq:
    case Sp.Lim.none{}:
      Unit
    case Sp.Lim.most{_, +a0}:
      Sp.Alt(Sp.Le(r, Nat.add(Rt.Layout.spare(y), Nat.add(a0, full))), Both(used, r, Rt.Layout.old(y), end))

def both.later(+used: Nat, +r: Nat, +old: Nat, +end: Nat, +end2: Nat, +h: Both(used, r, old, end), +up: Sp.Le(end, end2)) -> Both(used, r, old, end2):
  +t = {L.P{L.V{0n}, L.P{L.C{24n}, L.V{1n}}} : L.E}
  L.lin([used, r, old, end, end2], L.P{L.P{t, t}, L.C{24n}}, L.P{L.V{2n}, L.V{4n}}, [L.F{L.P{L.P{t, t}, L.C{24n}}, L.P{L.V{2n}, L.V{3n}}}, L.F{L.V{3n}, L.V{4n}}], (h, (up, Unit{})), {==})

def rooted.later(+y: Rt.Layout, lq: Sp.Lim, +used: Nat, +r: Nat, +full: Nat, +end: Nat, +end2: Nat, h: Rooted(y, lq, used, r, full, end), +up: Sp.Le(end, end2)) -> Rooted(y, lq, used, r, full, end2):
  match lq h:
    case Sp.Lim.none{} _:
      Unit{}
    case Sp.Lim.most{_, _} Inl{a}:
      Inl{a}
    case Sp.Lim.most{_, _} Inr{b}:
      Inr{both.later(used, r, Rt.Layout.old(y), end, end2, b, up)}

# what Rt.major asks for is there then
def both.major(+used: Nat, +r: Nat, +old: Nat, +end: Nat, +n: Nat, +t: Nat, +d: Nat, +h: Both(used, r, old, end), +few: Sp.Le(n, 24n), +ft: Sp.Le(t, Nat.add(used, Nat.add(n, r))), +fd: Sp.Le(Nat.add(old, d), t)) -> Sp.Le(Nat.add(d, Nat.add(n, t)), end):
  +x = {L.P{L.V{0n}, L.P{L.C{24n}, L.V{1n}}} : L.E}
  +fn = {L.F{L.V{4n}, L.C{24n}} : L.F}
  +tt = {L.F{L.V{5n}, L.P{L.V{0n}, L.P{L.V{4n}, L.V{1n}}}} : L.F}
  L.lin([used, r, old, end, n, t, d], L.P{L.V{6n}, L.P{L.V{4n}, L.V{5n}}}, L.V{3n}, [L.F{L.P{L.P{x, x}, L.C{24n}}, L.P{L.V{2n}, L.V{3n}}}, fn, fn, fn, tt, tt, L.F{L.P{L.V{2n}, L.V{6n}}, L.V{5n}}],
    (h, (few, (few, (few, (ft, (ft, (fd, Unit{}))))))), {==})

def asks.room(+y: Rt.Layout, lq: Sp.Lim, +xs: Sp.Tree, +a: Nat, +top: Nat, +full: Nat, +end: Nat, k: Sp.Lim.asks(lq, xs, a), lt: Sp.Le(1n+top, full)) -> Rm.Asks(y, lq, a, top, full, end):
  match lq k:
    case Sp.Lim.none{} _:
      Unit{}
    case Sp.Lim.most{_, _} Tuple{_, ha}:
      Inl{(ha, K.le.trans(top, 1n+top, full, K.le.succ(top, top, K.le.refl(top)), lt))}

def roomy.major(+y: Rt.Layout, lq: Sp.Lim, +g: Hp.Eng, +n: Nat, +r: Nat, +used: Nat, +top: Nat, +full: Nat, +end: Nat, pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, b: Re.Bound(y, lq, g, full), k: Rooted(y, lq, used, r, full, end),
  +few: Sp.Le(n, 24n), +fu: Sp.Le(used, Rt.Layout.nursery(y)), +ft: Sp.Le(top, Nat.add(used, Nat.add(n, r))), +ot: Sp.Le(Rt.Layout.old(y), top)) -> Re.Roomy(y, lq, g, Mj.Major.arg(y, n, top)):
  match lq pg b k:
    case Sp.Lim.none{} _ _ _:
      Unit{}
    case Sp.Lim.most{+l, +a0} _ Tuple{e, f} Inl{fr}:
      Inr{(e, Nd.need.major(l, a0, Rt.Layout.old(y), Rt.Layout.spare(y), Rt.Layout.slack(y), Rt.Layout.nursery(y), Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), Nt.Nat.half(Nat.add(24n, l)), Nat.mul(Hp.Eng.max(g), Nt.Page.words()), full, f, r, used, n, top,
        Nat.sub(top, Rt.Layout.old(y)), fr, fu, few, ft, L.le.eq(Nat.add(Rt.Layout.old(y), Nat.sub(top, Rt.Layout.old(y))), top, K.le.sub(Rt.Layout.old(y), top, ot))))}
    case Sp.Lim.most{_, _} p _ Inr{h}:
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

def late.exp(+y: Rt.Layout, +a: Nat, +top: Nat, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +ask: Sp.Le(a, U32.to_nat(Sp.Ask.most())), +again: Sp.Le(Rt.Layout.again(y), U32.to_nat(Sp.Again.most())), +te: Sp.Le(top, end), +ot: Sp.Le(Rt.Layout.old(y), top)) ->
  {Nt.Wds.cons(Nt.Exp.op.run(Nt.Op.plus{}, Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{top}}, Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{top}, Nt.Wd.adr{Rt.Layout.old(y)})), Nt.Exp.op.run(Nt.Op.add{}, Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{a}, Nt.Wd.num{a}), Some{Nt.Wd.num{Rt.Layout.again(y)}})),
    Some{Nil{}}) == Some{[Nt.Wd.adr{Late.arg(y, a, top)}]} : Maybe<&2, List<&2, Nt.Wd>>}:
  +old = Rt.Layout.old(y)
  +d = Nat.sub(top, old)
  +ag = Rt.Layout.again(y)
  +x = Nat.add(ag, Nat.add(a, a))
  +de = K.le.trans(d, top, end, Sl.sub.le(top, old, ot), te)
  +hx = Ft.wide.twice(ag, a, again, ask)
  +p1 = Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{top}, Nt.Wd.adr{old})
  +p2 = Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{top}}, p1)
  +p3 = Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{a}, Nt.Wd.num{a})
  +p4 = Nt.Exp.op.run(Nt.Op.add{}, p3, Some{Nt.Wd.num{ag}})
  Ps.one(Nt.Exp.op.run(Nt.Op.plus{}, p2, p4), Nt.Wd.adr{Late.arg(y, a, top)}, Sl.both(Nt.Op.plus{}, p2, p4, Nt.Wd.adr{Nat.add(d, top)}, Nt.Wd.num{x}, Some{Nt.Wd.adr{Late.arg(y, a, top)}},
    Mv.with.at(Nt.Op.plus{}, p1, Nt.Wd.adr{top}, Nt.Wd.num{d}, Some{Nt.Wd.adr{Nat.add(d, top)}}, O.span(top, old, ot, Ft.below(d, end, c, de)), O.plus(top, d, Ft.near(Nat.add(d, top), end, c, Mj.low.two(d, top, end, U32.to_nat(Sp.Ask.most()), de, te)))),
    Mv.with(Nt.Op.add{}, p3, Nt.Wd.num{Nat.add(a, a)}, Nt.Wd.num{ag}, Some{Nt.Wd.num{x}},
      O.add(a, a, Ft.wide(Nat.add(a, a), end, c, late.twice(ag, Nat.add(a, a), end, U32.to_nat(Ft.Wide.most()), hx))), O.add(Nat.add(a, a), ag, Ft.wide(x, end, c, late.one(x, end, U32.to_nat(Ft.Wide.most()), hx)))),
    O.plus(Nat.add(d, top), x, Ft.wide(Nat.add(x, Nat.add(d, top)), end, c, late.sum(x, d, top, end, U32.to_nat(Ft.Wide.most()), hx, de, te)))))

# the two words of the test whether the old space has less than twice its size
def test.left(+y: Rt.Layout, +top: Nat, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +te: Sp.Le(top, end), +ot: Sp.Le(Rt.Layout.old(y), top)) ->
  {Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{top}, Nt.Wd.num{Rt.Layout.old(y)}) == Some{Nt.Wd.adr{Nat.add(Rt.Layout.old(y), top)}} : Maybe<&2, Nt.Wd>}:
  O.plus(top, Rt.Layout.old(y), Ft.near(Nat.add(Rt.Layout.old(y), top), end, c, Mj.low.two(Rt.Layout.old(y), top, end, U32.to_nat(Sp.Ask.most()), K.le.trans(Rt.Layout.old(y), top, end, ot, te), te)))

def Twice.arg(+full: Nat) -> Nat:
  Nat.add(Nat.sub(full, 0n), full)

def test.right(+full: Nat, +end: Nat, +c: Ft.Cap(Sp.Pages.most(), end), +fe: Sp.Le(full, end)) ->
  {Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{full}}, Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{full}, Nt.Wd.adr{0n})) == Some{Nt.Wd.adr{Twice.arg(full)}} : Maybe<&2, Nt.Wd>}:
  +d = Nat.sub(full, 0n)
  +de = K.le.trans(d, full, end, Sl.sub.le(full, 0n, K.le.add(0n, full)), fe)
  Mv.with.at(Nt.Op.plus{}, Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{full}, Nt.Wd.adr{0n}), Nt.Wd.adr{full}, Nt.Wd.num{d}, Some{Nt.Wd.adr{Twice.arg(full)}}, O.span(full, 0n, K.le.add(0n, full), Ft.below(d, end, c, de)),
    O.plus(full, d, Ft.near(Nat.add(d, full), end, c, Mj.low.two(d, full, end, U32.to_nat(Sp.Ask.most()), de, fe))))

def test.both(-o: Nt.Test, -a: Maybe<&2, Nt.Wd>, -b: Maybe<&2, Nt.Wd>, -x: Nt.Wd, -y: Nt.Wd, -r: Maybe<&2, Bool>, e: {a == Some{x} : Maybe<&2, Nt.Wd>}, g: {b == Some{y} : Maybe<&2, Nt.Wd>}, h: {Nt.Test.run(o, x, y) == r : Maybe<&2, Bool>}) ->
  {Nt.Exp.test.run(o, a, b) == r : Maybe<&2, Bool>}:
  %Equal.sym(Maybe<&2, Nt.Wd>, a, Some{x}, e) : {Nt.Exp.test.run(o, _, b) == r : Maybe<&2, Bool>}
  %Equal.sym(Maybe<&2, Nt.Wd>, b, Some{y}, g) : {Nt.Exp.test.run(o, Some{x}, _) == r : Maybe<&2, Bool>}
  h

# the test gives b
def Test.is(+y: Rt.Layout, +top: Nat, +full: Nat, +b: Bool) -> Data:
  {Nt.Exp.test.run(Nt.Test.lt{}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{top}, Nt.Wd.num{Rt.Layout.old(y)}), Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{full}}, Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{full}, Nt.Wd.adr{0n}))) == Some{b} : Maybe<&2, Bool>}

def test.is(+y: Rt.Layout, +top: Nat, +full: Nat, +end: Nat, +b: Bool, +c: Ft.Cap(Sp.Pages.most(), end), +te: Sp.Le(top, end), +ot: Sp.Le(Rt.Layout.old(y), top), +fe: Sp.Le(full, end),
  h: {Nt.Test.run(Nt.Test.lt{}, Nt.Wd.adr{Nat.add(Rt.Layout.old(y), top)}, Nt.Wd.adr{Twice.arg(full)}) == Some{b} : Maybe<&2, Bool>}) -> Test.is(y, top, full, b):
  test.both(Nt.Test.lt{}, Nt.Op.run(Nt.Op.plus{}, Nt.Wd.adr{top}, Nt.Wd.num{Rt.Layout.old(y)}), Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{full}}, Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{full}, Nt.Wd.adr{0n})),
    Nt.Wd.adr{Nat.add(Rt.Layout.old(y), top)}, Nt.Wd.adr{Twice.arg(full)}, Some{b}, test.left(y, top, end, c, te, ot), test.right(full, end, c, fe), h)

# The branches
# ------------

# the old space is small enough
def after.room(+q: Nat, +y: Rt.Layout, +lq: Sp.Lim, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +fs: List<&2, Nt.Fun>, +r: Nat, +n: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +lt: Sp.Le(1n+top, full),
  rm: Rm.Roomed(y, lq, q, r, a, m, Rest.after(y, hp, top, full, end, next), g, xs, fs)) -> Mj.Ends(y, lq, g, xs, a, Code.after(y), q, Ls(r, n, a), Hp.State.of(m, Regs.after(y, hp, top, full, end, next), g), fs):
  (+e, (run, got)) = rm
  (e, ((Nt.Wd.adr{Rt.Layout.start(y)}, ({==}, Inl{(O.lt.yes(top, full, lt), ([Nt.Wd.adr{r}, Nt.Wd.num{a}], ({==}, run)))})), got))

# it is not
def after.late(+q: Nat, +y: Rt.Layout, +lq: Sp.Lim, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +fs: List<&2, Nt.Fun>, +r: Nat, +n: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +le: Sp.Le(full, top),
  h: Mj.Ends(y, lq, g, xs, a, Code.late(y), q, Ls(r, n, a), Hp.State.of(m, Rm.Rest.regs(y, Rest.after(y, hp, top, full, end, next)), g), fs)) -> Mj.Ends(y, lq, g, xs, a, Code.after(y), q, Ls(r, n, a), Hp.State.of(m, Regs.after(y, hp, top, full, end, next), g), fs):
  (+e, (run, got)) = h
  (e, ((Nt.Wd.adr{Rt.Layout.start(y)}, ({==}, Inr{(O.lt.no(top, full, le), run)})), got))

# it has twice its size
def late.no(+q: Nat, +y: Rt.Layout, +lq: Sp.Lim, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +fs: List<&2, Nt.Fun>, +r: Nat, +n: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, test: Test.is(y, top, full, False{}),
  mj: Mj.Majored(y, lq, q, r, n, a, m, Rm.Rest.regs(y, Rest.after(y, hp, top, full, end, next)), g, xs, fs)) -> Mj.Ends(y, lq, g, xs, a, Code.late(y), q, Ls(r, n, a), Hp.State.of(m, Rm.Rest.regs(y, Rest.after(y, hp, top, full, end, next)), g), fs):
  (+e, (run, got)) = mj
  (e, (Inr{(test, ([Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}], ({==}, run)))}, got))

# the words of the call of Rt.ensure
def Late.exp(+y: Rt.Layout, +a: Nat, +top: Nat) -> Data:
  {Nt.Wds.cons(Nt.Exp.op.run(Nt.Op.plus{}, Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{top}}, Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{top}, Nt.Wd.adr{Rt.Layout.old(y)})), Nt.Exp.op.run(Nt.Op.add{}, Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{a}, Nt.Wd.num{a}), Some{Nt.Wd.num{Rt.Layout.again(y)}})),
    Some{Nil{}}) == Some{[Nt.Wd.adr{Late.arg(y, a, top)}]} : Maybe<&2, List<&2, Nt.Wd>>}

# the memory is there now: the old space may get longer
def late.room(+q: Nat, +y: Rt.Layout, +lq: Sp.Lim, +g: Hp.Eng, +h: Hp.Eng, +xs: Sp.Tree, +a: Nat, +fs: List<&2, Nt.Fun>, +r: Nat, +n: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +top: Nat, +full: Nat, +end: Nat, +end1: Nat, +next: Nt.Wd,
  test: Test.is(y, top, full, True{}), exp: Late.exp(y, a, top), run: {En.Ensure(q, Late.arg(y, a, top), m, Rm.Rest.regs(y, Rest.after(y, hp, top, full, end, next)), g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(m, Rm.Rest.regs(y, Rest.after(y, hp, top, full, end1, next)), h)} : Nt.Res},
  +gr: En.Grown(g, h), rm: Rm.Roomed(y, lq, q, r, a, m, Rest.after(y, hp, top, full, end1, next), h, xs, fs)) -> Mj.Ends(y, lq, g, xs, a, Code.late(y), q, Ls(r, n, a), Hp.State.of(m, Rm.Rest.regs(y, Rest.after(y, hp, top, full, end, next)), g), fs):
  (+e, (go, got)) = rm
  (e, (Inl{(test, ([Nt.Wd.adr{Late.arg(y, a, top)}], (Nt.Wd.num{0n}, (Hp.State.of(m, Rm.Rest.regs(y, Rest.after(y, hp, top, full, end1, next)), h), (exp, (run, Inr{({==}, ([Nt.Wd.adr{r}, Nt.Wd.num{a}], ({==}, go)))}))))))},
    Rm.got.back(y, lq, g, h, xs, a, e, gr, got)))

# there is less memory: the old space is collected now, as if there was no such wish
def late.major(+q: Nat, +y: Rt.Layout, +lq: Sp.Lim, +g: Hp.Eng, +h: Hp.Eng, +xs: Sp.Tree, +a: Nat, +fs: List<&2, Nt.Fun>, +r: Nat, +n: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +top: Nat, +full: Nat, +end: Nat, +end1: Nat, +next: Nt.Wd,
  test: Test.is(y, top, full, True{}), exp: Late.exp(y, a, top), run: {En.Ensure(q, Late.arg(y, a, top), m, Rm.Rest.regs(y, Rest.after(y, hp, top, full, end, next)), g, fs) == Nt.Res.ret{Nt.Wd.none{}, Hp.State.of(m, Rm.Rest.regs(y, Rest.after(y, hp, top, full, end1, next)), h)} : Nt.Res},
  +gr: En.Grown(g, h), mj: Mj.Majored(y, lq, q, r, n, a, m, Rm.Rest.regs(y, Rest.after(y, hp, top, full, end1, next)), h, xs, fs)) -> Mj.Ends(y, lq, g, xs, a, Code.late(y), q, Ls(r, n, a), Hp.State.of(m, Rm.Rest.regs(y, Rest.after(y, hp, top, full, end, next)), g), fs):
  (+e, (go, got)) = mj
  (e, (Inl{(test, ([Nt.Wd.adr{Late.arg(y, a, top)}], (Nt.Wd.none{}, (Hp.State.of(m, Rm.Rest.regs(y, Rest.after(y, hp, top, full, end1, next)), h), (exp, (run, Inl{({==}, ([Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}], ({==}, go)))}))))))},
    Rm.got.back(y, lq, g, h, xs, a, e, gr, got)))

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

# Rt.ensure was asked for the memory: the engine is h after it, and its memory ends at end1
def late.of(+q: Nat, +y: Rt.Layout, +lq: Sp.Lim, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat, +good: Mj.Good(y, lq, fs, xs, a), +r: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +cs: List<&2, Sp.Spot>,
  +ok: En.Engine(g), +enough: Rm.Enough(g, q), +fit: Sp.Spots.fit(cs, Rt.Layout.old(y), top), +te: Sp.Le(top, end), +hx: Sp.Holds.list(xs, m, Nil{}, cs, r), +rn: Sp.Le(Nat.add(Sp.Tree.count(xs), r), top), +b: Re.Bound(y, lq, g, full), +used: Nat, +rt: Rooted(y, lq, used, r, full, end),
  +fu: Sp.Le(used, Rt.Layout.nursery(y)), +ft: Sp.Le(top, Nat.add(used, Nat.add(Sp.Tree.count(xs), r))), +test: Test.is(y, top, full, True{}), +exp: Late.exp(y, a, top), s: En.Ensured(y, 2n+q, Late.arg(y, a, top), m, Rm.Rest.regs(y, Rest.after(y, hp, top, full, end, next)), g, fs)) ->
  Mj.Ends(y, lq, g, xs, a, Code.late(y), 2n+q, Ls(r, Sp.Tree.count(xs), a), Hp.State.of(m, Rm.Rest.regs(y, Rest.after(y, hp, top, full, end, next)), g), fs):
  (fine, (linked, (few, (asks, ask)))) = good
  (+h, (+end1, (+ok1, (run, (+pg1, (+gr, (+up, alt))))))) = s
  match alt:
    case Inl{(o, le)}:
      +rg = Rm.Rest.regs(y, Rest.after(y, hp, top, full, end, next))
      +e1 = Re.engine.later(g, h, gr, ok)
      +arg = Late.arg(y, a, top)
      +w = Hp.State.of(m, Rm.Rest.regs(y, Rest.after(y, hp, top, full, end1, next)), h)
      late.room(2n+q, y, lq, g, h, xs, a, fs, r, Sp.Tree.count(xs), m, hp, top, full, end, end1, next, test, exp,
        (%o : {En.Ensure(2n+q, arg, m, rg, g, fs) == Nt.Res.ret{Bool.pick(Nt.Wd, _, Nt.Wd.num{0n}, Nt.Wd.none{}), w} : Nt.Res}; run : {En.Ensure(2n+q, arg, m, rg, g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, w} : Nt.Res}), gr,
        Rm.room.run(1n+q, y, fine, lq, fs, Fu.room(y, fs, linked), Fu.ensure(y, fs, linked), Mj.fine.grow(y, fine), r, a, ask, m, Rest.after(y, hp, top, full, end1, next), h, cs, xs, hx,
          (pg1, (En.cap.of(h, end1, e1, pg1), (e1, (fit, (K.le.trans(top, end, end1, te, up), (rn, (Re.bound.later(y, lq, g, h, full, gr, b), asks.late(y, lq, a, top, full, end1, late.ready(y, a, top, end1, le, Wr.fit.le(cs, Rt.Layout.old(y), top, fit)))))))))),
          Mj.fine.spare(y, fine), K.le.succ(2n+Hp.Eng.max(h), q, Mj.steps.max(h, q, Mj.enough.later(g, h, q, gr, enough))), M.le.or(a, Nat.sub(Rt.Layout.nursery(y), Rt.Layout.spare(y)))))
    case Inr{(o, _)}:
      +rg = Rm.Rest.regs(y, Rest.after(y, hp, top, full, end, next))
      +e1 = Re.engine.later(g, h, gr, ok)
      +b1 = Re.bound.later(y, lq, g, h, full, gr, b)
      +arg = Late.arg(y, a, top)
      +w = Hp.State.of(m, Rm.Rest.regs(y, Rest.after(y, hp, top, full, end1, next)), h)
      late.major(2n+q, y, lq, g, h, xs, a, fs, r, Sp.Tree.count(xs), m, hp, top, full, end, end1, next, test, exp,
        (%o : {En.Ensure(2n+q, arg, m, rg, g, fs) == Nt.Res.ret{Bool.pick(Nt.Wd, _, Nt.Wd.num{0n}, Nt.Wd.none{}), w} : Nt.Res}; run : {En.Ensure(2n+q, arg, m, rg, g, fs) == Nt.Res.ret{Nt.Wd.none{}, w} : Nt.Res}), gr,
        Mj.major.run(q, y, lq, fs, xs, a, (fine, (linked, (few, (asks, ask)))), r, m, Nt.Wd.adr{Rt.Layout.start(y)}, Nt.Wd.adr{hp}, top, full, end1, next, h, cs, pg1, e1, En.cap.of(h, end1, e1, pg1), Mj.enough.later(g, h, q, gr, enough), fit, K.le.trans(top, end, end1, te, up), hx, rn, b1,
          roomy.major(y, lq, h, Sp.Tree.count(xs), r, used, top, full, end1, pg1, b1, rooted.later(y, lq, used, r, full, end, end1, rt, up), few, fu, ft, Wr.fit.le(cs, Rt.Layout.old(y), top, fit))))

# the old space ends past Reg.full
def late(+q: Nat, +y: Rt.Layout, +lq: Sp.Lim, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat, +good: Mj.Good(y, lq, fs, xs, a), +r: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +cs: List<&2, Sp.Spot>,
  +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +ok: En.Engine(g), +c: Ft.Cap(Sp.Pages.most(), end), +enough: Rm.Enough(g, q), +fit: Sp.Spots.fit(cs, Rt.Layout.old(y), top), +te: Sp.Le(top, end), +hx: Sp.Holds.list(xs, m, Nil{}, cs, r),
  +rn: Sp.Le(Nat.add(Sp.Tree.count(xs), r), top), +b: Re.Bound(y, lq, g, full), +used: Nat, +rt: Rooted(y, lq, used, r, full, end), +fu: Sp.Le(used, Rt.Layout.nursery(y)), +ft: Sp.Le(top, Nat.add(used, Nat.add(Sp.Tree.count(xs), r))), +le: Sp.Le(full, top),
  o: Sp.Alt(Sp.Le(Twice.arg(full), Nat.add(Rt.Layout.old(y), top)), Sp.Le(1n+Nat.add(Rt.Layout.old(y), top), Twice.arg(full)))) ->
  Mj.Ends(y, lq, g, xs, a, Code.late(y), 2n+q, Ls(r, Sp.Tree.count(xs), a), Hp.State.of(m, Rm.Rest.regs(y, Rest.after(y, hp, top, full, end, next)), g), fs):
  match good o:
    case Tuple{fine, Tuple{linked, Tuple{few, Tuple{asks, ask}}}} Inl{no}:
      +ot = Wr.fit.le(cs, Rt.Layout.old(y), top, fit)
      late.no(2n+q, y, lq, g, xs, a, fs, r, Sp.Tree.count(xs), m, hp, top, full, end, next, test.is(y, top, full, end, False{}, c, te, ot, K.le.trans(full, top, end, le, te), O.lt.no(Nat.add(Rt.Layout.old(y), top), Twice.arg(full), no)),
        Mj.major.run(q, y, lq, fs, xs, a, (fine, (linked, (few, (asks, ask)))), r, m, Nt.Wd.adr{Rt.Layout.start(y)}, Nt.Wd.adr{hp}, top, full, end, next, g, cs, pg, ok, c, enough, fit, te, hx, rn, b, roomy.major(y, lq, g, Sp.Tree.count(xs), r, used, top, full, end, pg, b, rt, few, fu, ft, ot)))
    case Tuple{fine, Tuple{linked, Tuple{few, Tuple{asks, ask}}}} Inr{yes}:
      +ot = Wr.fit.le(cs, Rt.Layout.old(y), top, fit)
      late.of(q, y, lq, fs, xs, a, (fine, (linked, (few, (asks, ask)))), r, m, hp, top, full, end, next, g, cs, ok, enough, fit, te, hx, rn, b, used, rt, fu, ft,
        test.is(y, top, full, end, True{}, c, te, ot, K.le.trans(full, top, end, le, te), O.lt.yes(Nat.add(Rt.Layout.old(y), top), Twice.arg(full), yes)), late.exp(y, a, top, end, c, ask, fine.again(y, fine), te, ot),
        Re.ensured.eng(2n+q, y, fs, Fu.ensure(y, fs, linked), Mj.fine.grow(y, fine), Late.arg(y, a, top), m, Rm.Rest.regs(y, Rest.after(y, hp, top, full, end, next)), g, pg, ok, K.le.trans(2n+Hp.Eng.max(g), q, 2n+q, Mj.steps.max(g, q, enough), L.le.up(2n, q))))

def after(+q: Nat, +y: Rt.Layout, +lq: Sp.Lim, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat, +good: Mj.Good(y, lq, fs, xs, a), +r: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +cs: List<&2, Sp.Spot>,
  +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +ok: En.Engine(g), +c: Ft.Cap(Sp.Pages.most(), end), +enough: Rm.Enough(g, q), +fit: Sp.Spots.fit(cs, Rt.Layout.old(y), top), +te: Sp.Le(top, end), +hx: Sp.Holds.list(xs, m, Nil{}, cs, r),
  +rn: Sp.Le(Nat.add(Sp.Tree.count(xs), r), top), +b: Re.Bound(y, lq, g, full), +used: Nat, +rt: Rooted(y, lq, used, r, full, end), +fu: Sp.Le(used, Rt.Layout.nursery(y)), +ft: Sp.Le(top, Nat.add(used, Nat.add(Sp.Tree.count(xs), r))),
  o: Sp.Alt(Sp.Le(full, top), Sp.Le(1n+top, full))) -> Mj.Ends(y, lq, g, xs, a, Code.after(y), 2n+q, Ls(r, Sp.Tree.count(xs), a), Hp.State.of(m, Regs.after(y, hp, top, full, end, next), g), fs):
  match good o:
    case Tuple{fine, Tuple{linked, rest}} Inl{+le}:
      after.late(2n+q, y, lq, g, xs, a, fs, r, Sp.Tree.count(xs), m, hp, top, full, end, next, le,
        late(q, y, lq, fs, xs, a, (fine, (linked, rest)), r, m, hp, top, full, end, next, g, cs, pg, ok, c, enough, fit, te, hx, rn, b, used, rt, fu, ft, le, M.le.or(Twice.arg(full), Nat.add(Rt.Layout.old(y), top))))
    case Tuple{fine, Tuple{linked, Tuple{few, Tuple{asks, ask}}}} Inr{+lt}:
      after.room(2n+q, y, lq, g, xs, a, fs, r, Sp.Tree.count(xs), m, hp, top, full, end, next, lt, Rm.room.run(1n+q, y, fine, lq, fs, Fu.room(y, fs, linked), Fu.ensure(y, fs, linked), Mj.fine.grow(y, fine), r, a, ask, m,
        Rest.after(y, hp, top, full, end, next), g, cs, xs, hx, (pg, (c, (ok, (fit, (te, (rn, (b, asks.room(y, lq, xs, a, top, full, end, asks, lt)))))))), Mj.fine.spare(y, fine),
        K.le.succ(2n+Hp.Eng.max(g), q, Mj.steps.max(g, q, enough)), M.le.or(a, Nat.sub(Rt.Layout.nursery(y), Rt.Layout.spare(y)))))

# The scan
# --------

# the address that the memory reaches: the roots at r, and a copy of the nursery
def Gather.arg(+y: Rt.Layout, +hp: Nat, +n: Nat, +r: Nat) -> Nat:
  Nat.add(Nat.sub(hp, Rt.Layout.start(y)), Nat.add(n, r))

def used.le(+y: Rt.Layout, +hp: Nat, +le: Sp.Le(hp, Rt.Layout.old(y)), +st: Sp.Le(Rt.Layout.start(y), hp)) -> Sp.Le(Nat.sub(hp, Rt.Layout.start(y)), Rt.Layout.nursery(y)):
  L.le.less(Rt.Layout.start(y), Nat.sub(hp, Rt.Layout.start(y)), Rt.Layout.nursery(y), (%Equal.sym(Nat, Nat.add(Rt.Layout.start(y), Nat.sub(hp, Rt.Layout.start(y))), hp, K.le.sub(Rt.Layout.start(y), hp, st)) : Sp.Le(_, Nat.add(Rt.Layout.start(y), Rt.Layout.nursery(y))); le
    : Sp.Le(Nat.add(Rt.Layout.start(y), Nat.sub(hp, Rt.Layout.start(y))), Nat.add(Rt.Layout.start(y), Rt.Layout.nursery(y)))))

def after.of(+q: Nat, +y: Rt.Layout, +lq: Sp.Lim, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat, +good: Mj.Good(y, lq, fs, xs, a), +r: Nat, +hp: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>,
  +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +ok: En.Engine(g), +c: Ft.Cap(Sp.Pages.most(), end), +enough: Rm.Enough(g, q), +fo: Sp.Spots.fit(old, Rt.Layout.old(y), r), +ho: Sp.Le(hp, Rt.Layout.old(y)), +st: Sp.Le(Rt.Layout.start(y), hp),
  +ee: Sp.Le(Gather.arg(y, hp, Sp.Tree.count(xs), r), end), +b: Re.Bound(y, lq, g, full), +rt: Rooted(y, lq, Nat.sub(hp, Rt.Layout.start(y)), r, full, end), +m2: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +zs: Sp.Tree,
  +hn: Dn.Heap.new(In.Zone{Rt.Layout.start(y), hp, r, Nat.add(Sp.Tree.count(xs), r), Gather.arg(y, hp, Sp.Tree.count(xs), r), new, old, xs}, m2, top, ns, zs)) ->
  Mj.Ends(y, lq, g, xs, a, Code.after(y), 2n+q, [Nt.Wd.adr{r}, Nt.Wd.num{Sp.Tree.count(xs)}, Nt.Wd.num{a}, Nt.Wd.num{0n}], Hp.State.of(m2, Regs.after(y, hp, top, full, end, next), g), fs):
  (hx, (_, (_, (fit, (_, tens))))) = hn
  +n = Sp.Tree.count(xs)
  after(q, y, lq, fs, xs, a, good, r, m2, hp, top, full, end, next, g, Kp.app(ns, old), pg, ok, c, enough, Dn.fit.app(ns, old, Rt.Layout.old(y), r, Nat.add(n, r), top, fit, fo, L.le.up(n, r)), K.le.trans(top, Gather.arg(y, hp, n, r), end, tens, ee), hx,
    Wr.fit.le(ns, Nat.add(n, r), top, fit), b, Nat.sub(hp, Rt.Layout.start(y)), rt, used.le(y, hp, ho, st), tens, M.le.or(full, top))

# Rt.gather with the roots at r, past the old space
def Gathered(+y: Rt.Layout, +lq: Sp.Lim, +k: Nat, +r: Nat, +n: Nat, +a: Nat, +m: List<&2, Nt.Wd>, +rg: Sp.Regs, +g: Hp.Eng, +xs: Sp.Tree, +fs: List<&2, Nt.Fun>) -> Data:
  Hp.Ex(Rm.Got, e => Sp.And({Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.gather()}, [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}], Hp.State.of(m, rg, g), fs) == Rm.Got.res(e) : Nt.Res}, Rm.Got.is(y, lq, g, xs, a, e)))

def gathered(+q: Nat, +y: Rt.Layout, +lq: Sp.Lim, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat, +r: Nat, +n: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng,
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.gather()}) == Some{Rt.Fun.gather(y)} : Maybe<&2, Nt.Fun>}, +m2: List<&2, Nt.Wd>, +top2: Nat,
  +run: {Ps.Scan(q, r, m, Regs.after(y, hp, top, full, end, next), g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(m2, Regs.after(y, hp, top2, full, end, next), g)} : Nt.Res},
  h: Mj.Ends(y, lq, g, xs, a, Code.after(y), q, [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}, Nt.Wd.num{0n}], Hp.State.of(m2, Regs.after(y, hp, top2, full, end, next), g), fs)) ->
  Gathered(y, lq, 1n+q, r, n, a, m, Sp.Regs{hp, Rt.Layout.lim(y), from, to, top, full, end, next}, g, xs, fs):
  (+e, (rest, got)) = h
  (e, (D.fun.run(Rt.Fun.gather(y), q, [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}], Hp.State.of(m, Sp.Regs{hp, Rt.Layout.lim(y), from, to, top, full, end, next}, g), fs, Rm.Got.res(e), found, {==},
    (Nt.Wd.adr{Rt.Layout.start(y)}, ({==}, (Nt.Wd.adr{hp}, ({==}, ([Nt.Wd.adr{r}], (Nt.Wd.num{0n}, (Hp.State.of(m2, Regs.after(y, hp, top2, full, end, next), g), ({==}, (run, rest)))))))))), got))

def gather.of(+q: Nat, +y: Rt.Layout, +lq: Sp.Lim, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat, +good: Mj.Good(y, lq, fs, xs, a), +r: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +from: Nt.Wd, +to: Nt.Wd, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>,
  +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +ok: En.Engine(g), +c: Ft.Cap(Sp.Pages.most(), end), +enough: Rm.Enough(g, q), +fo: Sp.Spots.fit(old, Rt.Layout.old(y), r), +ho: Sp.Le(hp, Rt.Layout.old(y)), +st: Sp.Le(Rt.Layout.start(y), hp),
  +ee: Sp.Le(Gather.arg(y, hp, Sp.Tree.count(xs), r), end), +b: Re.Bound(y, lq, g, full), +rt: Rooted(y, lq, Nat.sub(hp, Rt.Layout.start(y)), r, full, end),
  +all: Al.All(Sc.Env{hp, Rt.Layout.lim(y), full, end, next, g, fs, end}, In.Zone{Rt.Layout.start(y), hp, r, Nat.add(Sp.Tree.count(xs), r), Gather.arg(y, hp, Sp.Tree.count(xs), r), new, old, xs}, 2n+q, m)) ->
  Gathered(y, lq, 3n+q, r, Sp.Tree.count(xs), a, m, Sp.Regs{hp, Rt.Layout.lim(y), from, to, Nat.add(Sp.Tree.count(xs), r), full, end, next}, g, xs, fs):
  match good all:
    case Tuple{fine, Tuple{linked, rest}} Tuple{+m2, Tuple{+top, Tuple{+ns, Tuple{+zs, Tuple{run, Tuple{hn, _}}}}}}:
      +n = Sp.Tree.count(xs)
      gathered(2n+q, y, lq, fs, xs, a, r, n, m, hp, from, to, Nat.add(n, r), full, end, next, g, Fu.gather(y, fs, linked), m2, top, run, after.of(q, y, lq, fs, xs, a, (fine, (linked, rest)), r, hp, full, end, next, g, new, old, pg, ok, c, enough, fo, ho, st, ee, b, rt, m2, top, ns, zs, hn))

def gather.run(+q: Nat, +y: Rt.Layout, +lq: Sp.Lim, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat, +good: Mj.Good(y, lq, fs, xs, a), +r: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +from: Nt.Wd, +to: Nt.Wd, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>,
  +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +ok: En.Engine(g), +enough: Rm.Enough(g, q), +fn: Sp.Spots.fit(new, Rt.Layout.start(y), hp), +fo: Sp.Spots.fit(old, Rt.Layout.old(y), r), +ho: Sp.Le(hp, Rt.Layout.old(y)),
  +ee: Sp.Le(Gather.arg(y, hp, Sp.Tree.count(xs), r), end), +b: Re.Bound(y, lq, g, full), +rt: Rooted(y, lq, Nat.sub(hp, Rt.Layout.start(y)), r, full, end), +hx: Sp.Holds.list(xs, m, new, old, r)) ->
  Gathered(y, lq, 3n+q, r, Sp.Tree.count(xs), a, m, Sp.Regs{hp, Rt.Layout.lim(y), from, to, Nat.add(Sp.Tree.count(xs), r), full, end, next}, g, xs, fs):
  (fine, (linked, rest)) = good
  +n = Sp.Tree.count(xs)
  +st = Wr.fit.le(new, Rt.Layout.start(y), hp, fn)
  +e1 = Gather.arg(y, hp, n, r)
  +c = En.cap.of(g, end, ok, pg)
  +or = Wr.fit.le(old, Rt.Layout.old(y), r, fo)
  +se = Rm.enough.end(q, end, Nat.mul(Hp.Eng.max(g), Nt.Page.words()), enough, Rm.end.most(g, end, ok, pg))
  +fuel = L.lin([hp, e1, q, r, end, Rt.Layout.old(y)], L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.P{L.C{2n}, L.V{2n}}, L.V{3n}}, [L.F{L.V{1n}, L.V{4n}}, L.F{L.P{L.C{4n}, L.V{4n}}, L.V{2n}}, L.F{L.V{0n}, L.V{5n}}, L.F{L.V{5n}, L.V{3n}}], (ee, (se, (ho, (or, Unit{})))), {==})
  gather.of(q, y, lq, fs, xs, a, good, r, m, hp, from, to, full, end, next, g, new, old, pg, ok, c, enough, fo, ho, st, ee, b, rt,
    Al.scan.all(2n+q, Sc.Env{hp, Rt.Layout.lim(y), full, end, next, g, fs, end}, In.Zone{Rt.Layout.start(y), hp, r, Nat.add(n, r), e1, new, old, xs}, m, (pg, (c, (Fu.scan(y, fs, linked), (Fu.move(y, fs, linked), Fu.copy(y, fs, linked))))),
      (Mj.fine.start(y, fine), (fn, (Lw.fit.down(old, hp, Rt.Layout.old(y), r, ho, fo), L.le.up(n, r)))), ({==}, (hx, K.le.refl(e1))), (ee, fuel)))
