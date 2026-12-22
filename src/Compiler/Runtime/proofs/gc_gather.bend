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

def Code.after(+y: Rt.Layout) -> Nt.Ins:
  Nt.Ins.set{Nt.Reg.hp(), Rt.A(Rt.Layout.start(y)), Rt.Lt(Rt.Reg(Nt.Reg.top()), Rt.Reg(Nt.Reg.full()), Rt.Go(Rt.Rt.room(), [Rt.L(0n), Rt.L(2n)]), Rt.Go(Rt.Rt.major(), [Rt.L(0n), Rt.L(1n), Rt.L(2n)]))}

# the registers after the scan
def Regs.after(+y: Rt.Layout, +hp: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd) -> Sp.Regs:
  Sp.Regs{hp, Rt.Layout.lim(y), Nt.Wd.adr{Rt.Layout.start(y)}, Nt.Wd.adr{hp}, top, full, end, next}

# where the roots were put: the old space and its room ended there
def Rooted(+y: Rt.Layout, lq: Sp.Lim, +r: Nat, +full: Nat) -> Data:
  match lq:
    case Sp.Lim.none{}:
      Unit
    case Sp.Lim.most{_, +a0}:
      Sp.Le(r, Nat.add(Rt.Layout.spare(y), Nat.add(a0, full)))

# the old space is small enough
def after.room(+q: Nat, +y: Rt.Layout, +lq: Sp.Lim, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +fs: List<&2, Nt.Fun>, +r: Nat, +n: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +lt: Sp.Le(1n+top, full),
  rm: Rm.Roomed(y, lq, q, r, a, m, Rm.Rest{Nt.Wd.adr{Rt.Layout.start(y)}, Nt.Wd.adr{hp}, top, full, end, next}, g, xs, fs)) ->
  Mj.Ends(y, lq, g, xs, a, Code.after(y), q, [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}, Nt.Wd.num{0n}], Hp.State.of(m, Regs.after(y, hp, top, full, end, next), g), fs):
  (+e, (run, got)) = rm
  (e, ((Nt.Wd.adr{Rt.Layout.start(y)}, ({==}, Inl{(O.lt.yes(top, full, lt), ([Nt.Wd.adr{r}, Nt.Wd.num{a}], ({==}, run)))})), got))

# it is not
def after.major(+q: Nat, +y: Rt.Layout, +lq: Sp.Lim, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +fs: List<&2, Nt.Fun>, +r: Nat, +n: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +le: Sp.Le(full, top),
  mj: Mj.Majored(y, lq, q, r, n, a, m, Mj.Regs.rest(y, Nt.Wd.adr{Rt.Layout.start(y)}, Nt.Wd.adr{hp}, top, full, end, next), g, xs, fs)) ->
  Mj.Ends(y, lq, g, xs, a, Code.after(y), q, [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}, Nt.Wd.num{0n}], Hp.State.of(m, Regs.after(y, hp, top, full, end, next), g), fs):
  (+e, (run, got)) = mj
  (e, ((Nt.Wd.adr{Rt.Layout.start(y)}, ({==}, Inr{(O.lt.no(top, full, le), ([Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}], ({==}, run)))})), got))

def asks.room(lq: Sp.Lim, +xs: Sp.Tree, +a: Nat, +top: Nat, +full: Nat, k: Sp.Lim.asks(lq, xs, a), lt: Sp.Le(1n+top, full)) -> Rm.Asks(lq, a, top, full):
  match lq k:
    case Sp.Lim.none{} _:
      Unit{}
    case Sp.Lim.most{_, _} Tuple{_, ha}:
      (ha, K.le.trans(top, 1n+top, full, K.le.succ(top, top, K.le.refl(top)), lt))

def roomy.major(+y: Rt.Layout, lq: Sp.Lim, +g: Hp.Eng, +n: Nat, +r: Nat, +used: Nat, +top: Nat, +full: Nat, b: Re.Bound(y, lq, g, full), k: Rooted(y, lq, r, full), +few: Sp.Le(n, 24n), +fu: Sp.Le(used, Rt.Layout.nursery(y)),
  +ft: Sp.Le(top, Nat.add(used, Nat.add(n, r))), +ot: Sp.Le(Rt.Layout.old(y), top)) -> Re.Roomy(y, lq, g, Mj.Major.arg(y, n, top)):
  match lq b k:
    case Sp.Lim.none{} _ _:
      Unit{}
    case Sp.Lim.most{+l, +a0} Tuple{e, f} fr:
      (e, Nd.need.major(l, a0, Rt.Layout.old(y), Rt.Layout.spare(y), Rt.Layout.slack(y), Rt.Layout.nursery(y), Nat.mul(Rt.Layout.grow(y), Nt.Page.words()), Nt.Nat.half(Nat.add(24n, l)), Nat.mul(Hp.Eng.max(g), Nt.Page.words()), full, f, r, used, n, top,
        Nat.sub(top, Rt.Layout.old(y)), fr, fu, few, ft, L.le.eq(Nat.add(Rt.Layout.old(y), Nat.sub(top, Rt.Layout.old(y))), top, K.le.sub(Rt.Layout.old(y), top, ot))))

def after(+q: Nat, +y: Rt.Layout, +lq: Sp.Lim, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat, +good: Mj.Good(y, lq, fs, xs, a), +r: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +cs: List<&2, Sp.Spot>,
  +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +ok: En.Engine(g), +c: Ft.Cap(Sp.Pages.most(), end), +enough: Rm.Enough(g, q), +fit: Sp.Spots.fit(cs, Rt.Layout.old(y), top), +te: Sp.Le(top, end), +hx: Sp.Holds.list(xs, m, Nil{}, cs, r),
  +rn: Sp.Le(Nat.add(Sp.Tree.count(xs), r), top), +b: Re.Bound(y, lq, g, full), +rt: Rooted(y, lq, r, full), +used: Nat, +fu: Sp.Le(used, Rt.Layout.nursery(y)), +ft: Sp.Le(top, Nat.add(used, Nat.add(Sp.Tree.count(xs), r))),
  o: Sp.Alt(Sp.Le(full, top), Sp.Le(1n+top, full))) ->
  Mj.Ends(y, lq, g, xs, a, Code.after(y), 2n+q, [Nt.Wd.adr{r}, Nt.Wd.num{Sp.Tree.count(xs)}, Nt.Wd.num{a}, Nt.Wd.num{0n}], Hp.State.of(m, Regs.after(y, hp, top, full, end, next), g), fs):
  match good o:
    case Tuple{fine, Tuple{linked, Tuple{few, Tuple{asks, ask}}}} Inl{+le}:
      after.major(2n+q, y, lq, g, xs, a, fs, r, Sp.Tree.count(xs), m, hp, top, full, end, next, le, Mj.major.run(q, y, lq, fs, xs, a, (fine, (linked, (few, (asks, ask)))), r, m, Nt.Wd.adr{Rt.Layout.start(y)}, Nt.Wd.adr{hp}, top, full, end, next, g, cs, pg, ok, c, enough, fit, te, hx, rn, b,
        roomy.major(y, lq, g, Sp.Tree.count(xs), r, used, top, full, b, rt, few, fu, ft, Wr.fit.le(cs, Rt.Layout.old(y), top, fit))))
    case Tuple{fine, Tuple{linked, Tuple{few, Tuple{asks, ask}}}} Inr{+lt}:
      after.room(2n+q, y, lq, g, xs, a, fs, r, Sp.Tree.count(xs), m, hp, top, full, end, next, lt, Rm.room.run(1n+q, y, fine, lq, fs, Fu.room(y, fs, linked), Fu.ensure(y, fs, linked), Mj.fine.grow(y, fine), r, a, ask, m,
        Rm.Rest{Nt.Wd.adr{Rt.Layout.start(y)}, Nt.Wd.adr{hp}, top, full, end, next}, g, cs, xs, hx, (pg, (c, (ok, (fit, (te, (rn, (b, asks.room(lq, xs, a, top, full, asks, lt)))))))), Mj.fine.spare(y, fine),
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
  +ee: Sp.Le(Gather.arg(y, hp, Sp.Tree.count(xs), r), end), +b: Re.Bound(y, lq, g, full), +rt: Rooted(y, lq, r, full), +m2: List<&2, Nt.Wd>, +top: Nat, +ns: List<&2, Sp.Spot>, +zs: Sp.Tree,
  +hn: Dn.Heap.new(In.Zone{Rt.Layout.start(y), hp, r, Nat.add(Sp.Tree.count(xs), r), Gather.arg(y, hp, Sp.Tree.count(xs), r), new, old, xs}, m2, top, ns, zs)) ->
  Mj.Ends(y, lq, g, xs, a, Code.after(y), 2n+q, [Nt.Wd.adr{r}, Nt.Wd.num{Sp.Tree.count(xs)}, Nt.Wd.num{a}, Nt.Wd.num{0n}], Hp.State.of(m2, Regs.after(y, hp, top, full, end, next), g), fs):
  (hx, (_, (_, (fit, (_, tens))))) = hn
  +n = Sp.Tree.count(xs)
  after(q, y, lq, fs, xs, a, good, r, m2, hp, top, full, end, next, g, Kp.app(ns, old), pg, ok, c, enough, Dn.fit.app(ns, old, Rt.Layout.old(y), r, Nat.add(n, r), top, fit, fo, L.le.up(n, r)), K.le.trans(top, Gather.arg(y, hp, n, r), end, tens, ee), hx,
    Wr.fit.le(ns, Nat.add(n, r), top, fit), b, rt, Nat.sub(hp, Rt.Layout.start(y)), used.le(y, hp, ho, st), tens, M.le.or(full, top))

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
  +ee: Sp.Le(Gather.arg(y, hp, Sp.Tree.count(xs), r), end), +b: Re.Bound(y, lq, g, full), +rt: Rooted(y, lq, r, full),
  +all: Al.All(Sc.Env{hp, Rt.Layout.lim(y), full, end, next, g, fs, end}, In.Zone{Rt.Layout.start(y), hp, r, Nat.add(Sp.Tree.count(xs), r), Gather.arg(y, hp, Sp.Tree.count(xs), r), new, old, xs}, 2n+q, m)) ->
  Gathered(y, lq, 3n+q, r, Sp.Tree.count(xs), a, m, Sp.Regs{hp, Rt.Layout.lim(y), from, to, Nat.add(Sp.Tree.count(xs), r), full, end, next}, g, xs, fs):
  match good all:
    case Tuple{fine, Tuple{linked, rest}} Tuple{+m2, Tuple{+top, Tuple{+ns, Tuple{+zs, Tuple{run, Tuple{hn, _}}}}}}:
      +n = Sp.Tree.count(xs)
      gathered(2n+q, y, lq, fs, xs, a, r, n, m, hp, from, to, Nat.add(n, r), full, end, next, g, Fu.gather(y, fs, linked), m2, top, run, after.of(q, y, lq, fs, xs, a, (fine, (linked, rest)), r, hp, full, end, next, g, new, old, pg, ok, c, enough, fo, ho, st, ee, b, rt, m2, top, ns, zs, hn))

def gather.run(+q: Nat, +y: Rt.Layout, +lq: Sp.Lim, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat, +good: Mj.Good(y, lq, fs, xs, a), +r: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +from: Nt.Wd, +to: Nt.Wd, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>,
  +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +ok: En.Engine(g), +enough: Rm.Enough(g, q), +fn: Sp.Spots.fit(new, Rt.Layout.start(y), hp), +fo: Sp.Spots.fit(old, Rt.Layout.old(y), r), +ho: Sp.Le(hp, Rt.Layout.old(y)),
  +ee: Sp.Le(Gather.arg(y, hp, Sp.Tree.count(xs), r), end), +b: Re.Bound(y, lq, g, full), +rt: Rooted(y, lq, r, full), +hx: Sp.Holds.list(xs, m, new, old, r)) ->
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
