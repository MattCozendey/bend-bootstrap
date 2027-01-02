# collector: Rt.gather
# ====================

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
import ./gc_move.bend as Mv
import ./gc_inv.bend as In
import ./gc_pass.bend as Ps
import ./gc_look.bend as Lk
import ./gc_done.bend as Dn
import ./gc_all.bend as Al
import ./gc_slide.bend as Sl
import ./gc_ensure.bend as En
import ./gc_need.bend as Nd
import ./gc_reach.bend as Re
import ./gc_room.bend as Rm
import ./gc_funs.bend as Fu
import ./gc_major.bend as Mj
import ./gc_marks.bend as Mk
import ./gc_young.bend as Yo
import ./gc_free.bend as Fe
import ../../../Shared/proofs/split.bend as By
import ./terms.bend as Te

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
  Sp.Le(Nat.add(Nat.add(Nat.add(used, Nat.add(40n, r)), Nat.add(used, Nat.add(40n, r))), 40n), Nat.add(old, end))

# the old space and its room ended at r, as today; or the memory up to end is there
def Rooted(+y: Rt.Layout, lq: Sp.Lim, +used: Nat, +r: Nat, +full: Nat, +end: Nat) -> Data:
  match lq:
    case Sp.Lim.none{}:
      Unit
    case Sp.Lim.most{_, +a0}:
      Sp.Alt(Sp.Le(r, Nat.add(Rt.Layout.spare(y), Nat.add(a0, full))), Both(used, r, Rt.Layout.old(y), end))

def rooted.later(+y: Rt.Layout, lq: Sp.Lim, +used: Nat, +r: Nat, +full: Nat, +end: Nat, +end2: Nat, h: Rooted(y, lq, used, r, full, end), +up: Sp.Le(end, end2)) -> Rooted(y, lq, used, r, full, end2):
  match lq h:
    case Sp.Lim.none{} _:
      Unit{}
    case Sp.Lim.most{_, _} Inl{_}:
      h
    case Sp.Lim.most{_, _} Inr{b}:
      Inr{(+t = {L.P{L.V{0n}, L.P{L.C{40n}, L.V{1n}}} : L.E}; L.le([used, r, Rt.Layout.old(y), end, end2], [L.F{L.P{L.P{t, t}, L.C{40n}}, L.P{L.V{2n}, L.V{3n}}}, L.F{L.V{3n}, L.V{4n}}], L.P{L.P{t, t}, L.C{40n}}, L.P{L.V{2n}, L.V{4n}}, (b, (up, {==}))))}

def roomy.major(+y: Rt.Layout, lq: Sp.Lim, +g: Hp.Eng, +n: Nat, +r: Nat, +used: Nat, +top: Nat, +full: Nat, +end: Nat, pg: {end == Hp.mul.words(g) : Nat}, b: Re.Bound(y, lq, g, full), k: Rooted(y, lq, used, r, full, end),
  +few: Sp.Le(n, 40n), +fu: Sp.Le(used, Rt.Layout.nursery(y)), +ft: Sp.Le(top, Nat.add(used, Nat.add(n, r))), +ot: Sp.Le(Rt.Layout.old(y), top)) -> Re.Roomy(y, lq, g, Mj.Major.arg(n, top, Rt.Layout.old(y))):
  match lq pg b k:
    case Sp.Lim.none{} _ _ _:
      Unit{}
    case Sp.Lim.most{+l, +a0} _ Tuple{e, f} Inl{fr}:
      Inr{(e, Nd.need.major(l, a0, Rt.Layout.old(y), Rt.Layout.spare(y), Rt.Layout.slack(y), Rt.Layout.nursery(y), Te.mul.words(y), Nt.Nat.half(Nat.add(40n, l)), Hp.mul.words2(g), full, f, r, used, n, top,
        Nat.sub(top, Rt.Layout.old(y)), fr, fu, few, ft, L.eq.le(Nat.add(Rt.Layout.old(y), Nat.sub(top, Rt.Layout.old(y))), top, K.le.sub(Rt.Layout.old(y), top, ot))))}
    case Sp.Lim.most{_, _} p _ Inr{h}:
      +d = Nat.sub(top, Rt.Layout.old(y))
      Inl{(%p : Sp.Le(Nat.add(d, Nat.add(n, top)), _); (+x = {L.P{L.V{0n}, L.P{L.C{40n}, L.V{1n}}} : L.E}; +fn = {L.F{L.V{4n}, L.C{40n}} : L.Hy}; +tt = {L.F{L.V{5n}, L.P{L.V{0n}, L.P{L.V{4n}, L.V{1n}}}} : L.Hy}; L.le([used, r, Rt.Layout.old(y), end, n, top, d], [L.F{L.P{L.P{x, x}, L.C{40n}}, L.P{L.V{2n}, L.V{3n}}}, fn, fn, fn, tt, tt, L.F{L.P{L.V{2n}, L.V{6n}}, L.V{5n}}], L.P{L.V{6n}, L.P{L.V{4n}, L.V{5n}}}, L.V{3n}, (h, (few, (few, (few, (ft, (ft, (L.eq.le(Nat.add(Rt.Layout.old(y), d), top, K.le.sub(Rt.Layout.old(y), top, ot)), {==})))))))))
        : Sp.Le(Nat.add(d, Nat.add(n, top)), Hp.mul.words(g)))}

# The words of the code
# ---------------------

# the address up to which the memory is wanted: room for a words, and for the next
# collection of the old space
def Late.arg(+y: Rt.Layout, +a: Nat, +top: Nat) -> Nat:
  Nat.add(Nat.add(Rt.Layout.again(y), Nat.add(a, a)), Nat.add(Nat.sub(top, Rt.Layout.old(y)), top))

def late.one(+x: Nat, +end: Nat, +w: Nat, +hx: Sp.Le(x, w)) -> Sp.Le(x, Nat.add(w, Nat.add(end, end))):
  K.le.trans(x, w, Nat.add(w, Nat.add(end, end)), hx, K.le.add(w, Nat.add(end, end)))

# the words of the call of Rt.ensure
def Late.exp(+y: Rt.Layout, +a: Nat, +top: Nat) -> Data:
  {Nt.Wds.cons(Nt.Exp.op.run(Nt.Op.plus{}, Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{top}}, Nt.Op.run(Nt.Op.span{}, Nt.Wd.adr{top}, Nt.Wd.adr{Rt.Layout.old(y)})), Nt.Exp.op.run(Nt.Op.add{}, Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{a}, Nt.Wd.num{a}), Some{Nt.Wd.num{Rt.Layout.again(y)}})),
    Some{Nil{}}) == Some{[Nt.Wd.adr{Late.arg(y, a, top)}]} : Maybe<&2, List<&2, Nt.Wd>>}

def late.ready(+y: Rt.Layout, +a: Nat, +top: Nat, +end: Nat, +h: Sp.Le(Late.arg(y, a, top), end), +ot: Sp.Le(Rt.Layout.old(y), top)) -> Sp.Regs.ready(y, Nat.add(a, top), end):
  +t = {L.P{L.V{1n}, L.V{2n}} : L.E}
  L.le([Rt.Layout.again(y), a, top, Rt.Layout.old(y), Nat.sub(top, Rt.Layout.old(y)), end], [L.F{L.P{L.P{L.V{0n}, L.P{L.V{1n}, L.V{1n}}}, L.P{L.V{4n}, L.V{2n}}}, L.V{5n}}, L.F{L.V{2n}, L.P{L.V{3n}, L.V{4n}}}], L.P{L.P{t, t}, L.V{0n}}, L.P{L.V{3n}, L.V{5n}}, (h, (L.le.rev(top, Nat.add(Rt.Layout.old(y), Nat.sub(top, Rt.Layout.old(y))), K.le.sub(Rt.Layout.old(y), top, ot)), {==})))

def fine.again(+y: Rt.Layout, fine: Sp.Layout.fine(y)) -> Sp.Le(Rt.Layout.again(y), U32.to_nat(Sp.Again.most())):
  (_, (_, (_, (_, (_, (_, (_, (_, (_, h))))))))) = fine
  h

# when dn is True, all cells of the old space are collected: the limits say so
def Whole(dn: Bool, +y: Rt.Layout, +v: Nat, +b: Nat, +c: Nat) -> Data:
  match dn:
    case True{}:
      Sp.And({v == 0n : Nat}, Sp.And({b == Rt.Layout.old(y) : Nat}, {c == Rt.Layout.old(y) : Nat}))
    case False{}:
      Unit

# Rt.ensure was asked for the memory: the engine is h after it, and its memory ends at end1
def check.there(+q: Nat, +y: Rt.Layout, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat, +good: Mj.Good(y, lq, fs, xs, a), +r: Nat, +m: List<&2, Nt.Wd>, +v: Nat, +b: Nat, +c: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +cs: List<&2, Sp.Spot>,
  +ag: Mj.Aged(y, cs, Sp.Tree.count(xs), top, b), +hx: Sp.Holds.list(xs, m, Nil{}, cs, r), +wf: {Nt.Mem.get(m, Nt.Flat.at()) == fl : Nt.Wd}, +al: Whole(dn, y, v, b, c), +rn: Sp.Le(Nat.add(Sp.Tree.count(xs), r), top), +exp: Late.exp(y, a, top), +h: Hp.Eng, +end1: Nat, +ok1: En.Engine(h), +enough: Rm.Enough(h, q), +pg1: {end1 == Hp.mul.words(h) : Nat},
  +te: Sp.Le(top, end1), +b1: Re.Bound(y, lq, h, full), +gr: En.Grown(g, h), +le: Sp.Le(Late.arg(y, a, top), end1),
  +run: {En.Ensure(2n+q, Late.arg(y, a, top), m, Rm.Rest.regs(y, Rest.after(b, c, top, full, end, next)), g, fs) == Nt.Res.ret{Nt.Wd.num{0n}, St(y, m, b, c, top, full, end1, next, h)} : Nt.Res}, o: Sp.Alt(Sp.Le(c, top), Sp.Le(1n+top, c))) ->
  Mj.Ends(y, lq, fl, dn, g, xs, a, Code.check(y), 2n+q, Ls(r, Sp.Tree.count(xs), a, v, b, c), St(y, m, b, c, top, full, end, next, g), fs):
  match good ag o:
    case Tuple{fine, Tuple{linked, Tuple{few, Tuple{asks, ask}}}} Tuple{ages, sz} Inl{far}:
      +fr = Wr.aged.from(cs, Rt.Layout.old(y), top, b, ages)
      +lb = K.p2.fst(Sp.Le(Rt.Layout.old(y), b), Sp.Le(b, top), fr)
      +bt = K.p2.snd(Sp.Le(Rt.Layout.old(y), b), Sp.Le(b, top), fr)
      +t1 = K.le.trans(Rt.Layout.old(y), b, top, lb, bt)
      {\{Tuple: +e2 => \{Tuple: go2 => got2 => (e2, (([Nt.Wd.adr{Late.arg(y, a, top)}], (Nt.Wd.num{0n}, (St(y, m, b, c, top, full, end1, next, h), (exp, (run, Inr{({==}, Inr{(O.lt.no(top, c, far), ([Nt.Wd.adr{r}, Nt.Wd.num{Sp.Tree.count(xs)}, Nt.Wd.num{a}], ({==}, go2)))})}))))), Rm.got.back(y, lq, fl, dn, g, h, xs, a, e2, gr, got2))); \{}}; \{}} : @mj2: Mj.Majored(y, lq, fl, dn, 2n+q, r, Sp.Tree.count(xs), a, m, Rm.Rest.regs(y, Rest.after(b, c, top, full, end1, next)), h, xs, fs) -> Mj.Ends(y, lq, fl, dn, g, xs, a, Code.check(y), 2n+q, Ls(r, Sp.Tree.count(xs), a, v, b, c), St(y, m, b, c, top, full, end, next, g), fs)}(Mj.major.run(q, y, lq, fl, dn, fs, xs, a, (fine, (linked, (few, (asks, ask)))), r, m, b, Nt.Wd.adr{c}, top, full, end1, next, h, cs, pg1, ok1, En.cap.of(h, end1, ok1, pg1), enough, (ages, sz), te, hx, wf, {\{True: \{Tuple: _ => \{Tuple: e3 => _ => e3; \{}}; \{}}; \{False: _ => Unit{}; \{}}} : @dn2: Bool -> @al2: Whole(dn2, y, v, b, c) -> Mj.Fresh(dn2, y, b)}(dn, al), rn, b1, {\{Sp.Lim.none: Unit{}; \{Sp.Lim.most: _ => _ => Inr{late.ready(y, a, top, end1, le, t1)}; \{}}} : @lq3: Sp.Lim -> Mj.Later(y, lq3, b, a, top, end1)}(lq), {\{Sp.Lim.none: Unit{}; \{Sp.Lim.most: _ => _ => Inl{(%pg1 : Sp.Le(Mj.Major.arg(Sp.Tree.count(xs), top, b), _); L.le([Rt.Layout.nursery(y), Rt.Layout.spare(y), a, Nat.sub(top, Rt.Layout.old(y)), top, Nat.sub(top, b), Sp.Tree.count(xs), end1], [L.F{L.P{L.P{Fe.Again.sum(0n, 1n), L.P{L.V{2n}, L.V{2n}}}, L.P{L.V{3n}, L.V{4n}}}, L.V{7n}}, L.F{L.V{6n}, L.C{40n}}, L.F{L.V{5n}, L.V{3n}}], L.P{L.V{5n}, L.P{L.V{6n}, L.V{4n}}}, L.V{7n}, (le, (few, ((+d = Nat.sub(top, b); L.le.cancel(Rt.Layout.old(y), d, Nat.sub(top, Rt.Layout.old(y)), (%Equal.sym(Nat, Nat.add(Rt.Layout.old(y), Nat.sub(top, Rt.Layout.old(y))), top, K.le.sub(Rt.Layout.old(y), top, t1)) : Sp.Le(Nat.add(Rt.Layout.old(y), d), _); %K.le.sub(b, top, bt) : Sp.Le(Nat.add(Rt.Layout.old(y), d), _); L.le.right(Rt.Layout.old(y), b, d, lb) : Sp.Le(Nat.add(Rt.Layout.old(y), d), Nat.add(Rt.Layout.old(y), Nat.sub(top, Rt.Layout.old(y))))))), {==})))) : Sp.Le(Mj.Major.arg(Sp.Tree.count(xs), top, b), Hp.mul.words(h)))}; \{}}} : @lq4: Sp.Lim -> Re.Roomy(y, lq4, h, Mj.Major.arg(Sp.Tree.count(xs), top, b))}(lq)))
    case Tuple{fine, Tuple{linked, Tuple{_, Tuple{asks, ask}}}} Tuple{ages, _} Inr{+lt}:
      {\{Tuple: +e => \{Tuple: go => got => (e, (([Nt.Wd.adr{Late.arg(y, a, top)}], (Nt.Wd.num{0n}, (St(y, m, b, c, top, full, end1, next, h), (exp, (run, Inr{({==}, Inl{(O.lt.yes(top, c, lt), ([Nt.Wd.adr{r}, Nt.Wd.num{a}], ({==}, go)))})}))))), Rm.got.back(y, lq, fl, dn, g, h, xs, a, e, gr, got))); \{}}; \{}} : @rm2: Rm.Roomed(y, lq, fl, dn, 2n+q, r, a, m, Rest.after(b, c, top, full, end1, next), h, xs, fs) -> Mj.Ends(y, lq, fl, dn, g, xs, a, Code.check(y), 2n+q, Ls(r, Sp.Tree.count(xs), a, v, b, c), St(y, m, b, c, top, full, end, next, g), fs)}(Rm.room.run(1n+q, y, fine, lq, fl, dn, fs, Fu.room(y, fs, linked), Fu.ensure(y, fs, linked), Mj.fine.grow(y, fine), r, a, ask, m, Rest.after(b, c, top, full, end1, next), h, cs, xs, hx, wf, {\{True: \{Tuple: _ => \{Tuple: _ => e4 => K.ff(Rm.Dense(True{}, y, m, cs, top, Sp.Tree.count(xs), r, xs), L.le([top], [L.F{L.P{L.C{1n}, L.V{0n}}, L.V{0n}}], L.C{1n}, L.C{0n}, (K.le.trans(1n+top, Rt.Layout.old(y), top, (%e4 : Sp.Le(1n+top, _); lt), Wr.aged.le(cs, Rt.Layout.old(y), top, b, ages)), {==}))); \{}}; \{}}; \{False: _ => Unit{}; \{}}} : @dn3: Bool -> @al3: Whole(dn3, y, v, b, c) -> Rm.Dense(dn3, y, m, cs, top, Sp.Tree.count(xs), r, xs)}(dn, al), (pg1, (En.cap.of(h, end1, ok1, pg1), (ok1, (({==}, ({==}, ages)), (te, (rn, (b1, {\{Sp.Lim.none: Unit{}; \{Sp.Lim.most: _ => _ => Inr{late.ready(y, a, top, end1, le, Wr.aged.le(cs, Rt.Layout.old(y), top, b, ages))}; \{}}} : @lq2: Sp.Lim -> Rm.Asks(y, lq2, a, top, full, end1)}(lq)))))))), Mj.fine.spare(y, fine), K.le.succ(2n+Hp.Eng.max(h), q, Mj.steps.max(h, q, enough)), M.le.or(a, Te.sub.spare(y))))

def aged.ages(+y: Rt.Layout, +cs: List<&2, Sp.Spot>, +n: Nat, +t: Nat, +b: Nat, ag: Mj.Aged(y, cs, n, t, b)) -> Sp.Spots.aged(cs, Rt.Layout.old(y), t, b):
  (ages, _) = ag
  ages

def check.of(+q: Nat, +y: Rt.Layout, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat, +good: Mj.Good(y, lq, fs, xs, a), +r: Nat, +m: List<&2, Nt.Wd>, +v: Nat, +b: Nat, +c: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +cs: List<&2, Sp.Spot>,
  +ok: En.Engine(g), +enough: Rm.Enough(g, q), +ag: Mj.Aged(y, cs, Sp.Tree.count(xs), top, b), +te: Sp.Le(top, end), +hx: Sp.Holds.list(xs, m, Nil{}, cs, r), +wf: {Nt.Mem.get(m, Nt.Flat.at()) == fl : Nt.Wd}, +al: Whole(dn, y, v, b, c), +rn: Sp.Le(Nat.add(Sp.Tree.count(xs), r), top), +bd: Re.Bound(y, lq, g, full), +used: Nat, +rt: Rooted(y, lq, used, r, full, end),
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
      -t2 = Nat.add(Sp.Tree.count(xs), Rt.Layout.old(y))
      +t1 = Sp.Spots.past(cs)
      +rg = Rm.Rest.regs(y, Rest.after(b, c, top, full, end, next))
      +e1 = Re.engine.later(g, h, gr, ok)
      +b1 = Re.bound.later(y, lq, g, h, full, gr, bd)
      +arg = Late.arg(y, a, top)
      +w = St(y, m, b, c, top, full, end1, next, h)
      +old = Rt.Layout.old(y)
      +ps = Yo.Plain(cs)
      +ap = {\{Tuple: ages => sz => (Yo.fit.aged(Yo.Plain(cs), Rt.Layout.old(y), top, Yo.plain.fit(cs, Rt.Layout.old(y), top, b, ages)), (%Equal.sym(List<&2, Sp.Spot>, Yo.Young(Yo.Plain(cs)), Yo.Plain(cs), Yo.young.all(Yo.Plain(cs), Rt.Layout.old(y), top, Yo.plain.fit(cs, Rt.Layout.old(y), top, b, ages))) : Sp.Le(Nat.add(Mk.Size(_), t2), top); %Equal.sym(Nat, Mk.Size(Yo.Plain(cs)), Nat.add(Mk.Size(Yo.Young(cs)), Mk.Size(t1)), Yo.size.app(Yo.Young(cs), t1)) : Sp.Le(Nat.add(_, t2), top); L.le([Mk.Size(Yo.Young(cs)), Mk.Size(t1), Sp.Tree.count(xs), Rt.Layout.old(y), b, top], [L.F{L.P{L.V{0n}, L.P{L.V{2n}, L.V{4n}}}, L.V{5n}}, L.F{L.P{L.V{1n}, L.V{3n}}, L.V{4n}}], L.p.P11(), L.V{5n}, (sz, (Mk.size.le(t1, Rt.Layout.old(y), b, Yo.past.fit(cs, Rt.Layout.old(y), top, b, ages)), {==}))))); \{}} : @+ag2: Mj.Aged(y, cs, Sp.Tree.count(xs), top, b) -> Mj.Aged(y, Yo.Plain(cs), Sp.Tree.count(xs), top, Rt.Layout.old(y))}(ag)
      +fp = Yo.plain.fit(cs, old, top, b, aged.ages(y, cs, Sp.Tree.count(xs), top, b, ag))
      {\{Tuple: +e => \{Tuple: go => got => (e, (([Nt.Wd.adr{Late.arg(y, a, top)}], (Nt.Wd.none{}, (St(y, m, b, c, top, full, end1, next, h), (exp, ((%o : {En.Ensure(2n+q, arg, m, rg, g, fs) == Nt.Res.ret{Bool.pick(Nt.Wd, _, Nt.Wd.num{0n}, Nt.Wd.none{}), w} : Nt.Res}; run : {En.Ensure(2n+q, arg, m, rg, g, fs) == Nt.Res.ret{Nt.Wd.none{}, w} : Nt.Res}), Inl{({==}, (Nt.Wd.adr{Rt.Layout.old(y)}, ({==}, ([Nt.Wd.adr{r}, Nt.Wd.num{Sp.Tree.count(xs)}, Nt.Wd.num{a}], ({==}, go)))))}))))), Rm.got.back(y, lq, fl, dn, g, h, xs, a, e, gr, got))); \{}}; \{}} : @mj2: Mj.Majored(y, lq, fl, dn, 2n+q, r, Sp.Tree.count(xs), a, m, Rm.Rest.regs(y, Rest.after(Rt.Layout.old(y), c, top, full, end1, next)), h, xs, fs) -> Mj.Ends(y, lq, fl, dn, g, xs, a, Code.check(y), 2n+q, Ls(r, Sp.Tree.count(xs), a, v, b, c), St(y, m, b, c, top, full, end, next, g), fs)}(Mj.major.run(q, y, lq, fl, dn, fs, xs, a, (fine, (linked, (few, (asks, ask)))), r, m, old, Nt.Wd.adr{c}, top, full, end1, next, h, ps, pg1, e1, En.cap.of(h, end1, e1, pg1), Mj.enough.later(g, h, q, gr, enough), ap, K.le.trans(top, end, end1, te, up), Yo.plain(xs, m, Nil{}, cs, old, top, fp, Sp.At.list{r}, hx), wf, By.bool(dn, dn2 => Mj.Fresh(dn2, y, Rt.Layout.old(y)), {==}, Unit{}), rn, b1, {\{Sp.Lim.none: Unit{}; \{Sp.Lim.most: _ => _ => Inl{{==}}; \{}}} : @lq2: Sp.Lim -> Mj.Later(y, lq2, old, a, top, end1)}(lq), roomy.major(y, lq, h, Sp.Tree.count(xs), r, used, top, full, end1, pg1, b1, rooted.later(y, lq, used, r, full, end, end1, rt, up), few, fu, ft, Wr.fit.le(ps, old, top, fp))))

def after(+q: Nat, +y: Rt.Layout, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat, +good: Mj.Good(y, lq, fs, xs, a), +r: Nat, +m: List<&2, Nt.Wd>, +v: Nat, +b: Nat, +c: Nat, +hp: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +cs: List<&2, Sp.Spot>,
  +pg: {end == Hp.mul.words(g) : Nat}, +ok: En.Engine(g), +cap: Ft.Cap(Sp.Pages.most(), end), +enough: Rm.Enough(g, q), +ag: Mj.Aged(y, cs, Sp.Tree.count(xs), top, b), +te: Sp.Le(top, end), +hx: Sp.Holds.list(xs, m, Nil{}, cs, r), +wf: {Nt.Mem.get(m, Nt.Flat.at()) == fl : Nt.Wd}, +al: Whole(dn, y, v, b, c),
  +rn: Sp.Le(Nat.add(Sp.Tree.count(xs), r), top), +bd: Re.Bound(y, lq, g, full), +used: Nat, +rt: Rooted(y, lq, used, r, full, end), +fu: Sp.Le(used, Rt.Layout.nursery(y)), +ft: Sp.Le(top, Nat.add(used, Nat.add(Sp.Tree.count(xs), r))), +vf: Sp.Le(v, full),
  o: Sp.Alt(Sp.Le(v, top), Sp.Le(1n+top, v))) -> Mj.Ends(y, lq, fl, dn, g, xs, a, Code.after(y), 2n+q, Ls(r, Sp.Tree.count(xs), a, v, b, c), Hp.State.of(m, Regs.after(y, hp, top, full, end, next), g), fs):
  match good o:
    case Tuple{fine, Tuple{linked, rest}} Inl{le}:
      +t2 = Wr.aged.le(cs, Rt.Layout.old(y), top, b, aged.ages(y, cs, Sp.Tree.count(xs), top, b, ag))
      -t1 = Mj.Ends(y, lq, fl, dn, g, xs, a, Code.check(y), 2n+q, Ls(r, Sp.Tree.count(xs), a, v, b, c), St(y, m, b, c, top, full, end, next, g), fs)
      {\{Tuple: e2 => \{Tuple: run2 => got2 => (e2, ((Nt.Wd.adr{Rt.Layout.start(y)}, ({==}, (Nt.Wd.adr{b}, ({==}, (Nt.Wd.adr{c}, ({==}, Inr{(O.lt.no(top, v, le), run2)})))))), got2)); \{}}; \{}} : @h2: t1 -> Mj.Ends(y, lq, fl, dn, g, xs, a, Code.after(y), 2n+q, Ls(r, Sp.Tree.count(xs), a, v, b, c), Hp.State.of(m, Regs.after(y, hp, top, full, end, next), g), fs)}({\{Tuple: fine2 => \{Tuple: linked2 => \{Tuple: few => \{Tuple: asks2 => ask2 => check.of(q, y, lq, fl, dn, fs, xs, a, (fine2, (linked2, (few, (asks2, ask2)))), r, m, v, b, c, top, full, end, next, g, cs, ok, enough, ag, te, hx, wf, al, rn, bd, used, rt, fu, ft, (+old = Rt.Layout.old(y); +d = Nat.sub(top, old); +ag2 = Rt.Layout.again(y); +x = Nat.add(ag2, Nat.add(a, a)); +de = K.le.trans(d, top, end, Sl.sub.le(top, old, t2), te); +hx2 = Ft.wide.twice(ag2, a, fine.again(y, fine2), ask2); +p1 = Te.run.span(top, old); +p2 = Nt.Exp.op.run(Nt.Op.plus{}, Some{Nt.Wd.adr{top}}, p1); +p3 = Nt.Op.run(Nt.Op.add{}, Nt.Wd.num{a}, Nt.Wd.num{a}); +p4 = Nt.Exp.op.run(Nt.Op.add{}, p3, Some{Nt.Wd.num{ag2}}); Ps.one(Nt.Exp.op.run(Nt.Op.plus{}, p2, p4), Nt.Wd.adr{Late.arg(y, a, top)}, Sl.both(Nt.Op.plus{}, p2, p4, Nt.Wd.adr{Nat.add(d, top)}, Nt.Wd.num{x}, Some{Nt.Wd.adr{Late.arg(y, a, top)}}, Mv.with.at(Nt.Op.plus{}, p1, Nt.Wd.adr{top}, Nt.Wd.num{d}, Some{Nt.Wd.adr{Nat.add(d, top)}}, O.span(top, old, t2, Ft.below(d, end, cap, de)), O.plus(top, d, Ft.near(Nat.add(d, top), end, cap, Mj.low.two(d, top, end, U32.to_nat(Sp.Ask.most()), de, te)))), Mv.with(Nt.Op.add{}, p3, Nt.Wd.num{Nat.add(a, a)}, Nt.Wd.num{ag2}, Some{Nt.Wd.num{x}}, O.add(a, a, Ft.wide(Nat.add(a, a), end, cap, late.one(Nat.add(a, a), end, U32.to_nat(Ft.Wide.most()), K.le.trans(Nat.add(a, a), Nat.add(ag2, Nat.add(a, a)), U32.to_nat(Ft.Wide.most()), L.le.up(ag2, Nat.add(a, a)), hx2)))), O.add(Nat.add(a, a), ag2, Ft.wide(x, end, cap, late.one(x, end, U32.to_nat(Ft.Wide.most()), hx2)))), O.plus(Nat.add(d, top), x, Ft.wide(Nat.add(x, Nat.add(d, top)), end, cap, L.le.sum(x, U32.to_nat(Ft.Wide.most()), Nat.add(d, top), Nat.add(end, end), hx2, L.le.sum(d, end, top, end, de, te))))))), Re.ensured.eng(2n+q, y, fs, Fu.ensure(y, fs, linked2), Mj.fine.grow(y, fine2), Late.arg(y, a, top), m, Rm.Rest.regs(y, Rest.after(b, c, top, full, end, next)), g, pg, ok, K.le.trans(2n+Hp.Eng.max(g), q, 2n+q, Mj.steps.max(g, q, enough), L.le.up(2n, q)))); \{}}; \{}}; \{}}; \{}} : @+good2: Mj.Good(y, lq, fs, xs, a) -> t1}((fine, (linked, rest))))
    case Tuple{fine, Tuple{linked, Tuple{_, Tuple{asks, ask}}}} Inr{+lt}:
      {\{Tuple: e => \{Tuple: run => got => (e, ((Nt.Wd.adr{Rt.Layout.start(y)}, ({==}, (Nt.Wd.adr{b}, ({==}, (Nt.Wd.adr{c}, ({==}, Inl{(O.lt.yes(top, v, lt), ([Nt.Wd.adr{r}, Nt.Wd.num{a}], ({==}, run)))})))))), got)); \{}}; \{}} : @rm2: Rm.Roomed(y, lq, fl, dn, 2n+q, r, a, m, Rest.after(b, c, top, full, end, next), g, xs, fs) -> Mj.Ends(y, lq, fl, dn, g, xs, a, Code.after(y), 2n+q, Ls(r, Sp.Tree.count(xs), a, v, b, c), Hp.State.of(m, Regs.after(y, hp, top, full, end, next), g), fs)}(Rm.room.run(1n+q, y, fine, lq, fl, dn, fs, Fu.room(y, fs, linked), Fu.ensure(y, fs, linked), Mj.fine.grow(y, fine), r, a, ask, m, Rest.after(b, c, top, full, end, next), g, cs, xs, hx, wf, {\{True: \{Tuple: e3 => _ => K.ff(Rm.Dense(True{}, y, m, cs, top, Sp.Tree.count(xs), r, xs), (%e3 : Sp.Le(1n+top, _); lt)); \{}}; \{False: _ => Unit{}; \{}}} : @dn2: Bool -> @al2: Whole(dn2, y, v, b, c) -> Rm.Dense(dn2, y, m, cs, top, Sp.Tree.count(xs), r, xs)}(dn, al), (pg, (cap, (ok, (({==}, ({==}, aged.ages(y, cs, Sp.Tree.count(xs), top, b, ag))), (te, (rn, (bd, {\{Sp.Lim.none: _ => Unit{}; \{Sp.Lim.most: _ => _ => \{Tuple: _ => ha => Inl{(ha, K.le.trans(top, 1n+top, full, K.succ.refl2(top), K.le.trans(1n+top, v, full, lt, vf)))}; \{}}; \{}}} : @lq2: Sp.Lim -> @k2: Sp.Lim.asks(lq2, xs, a) -> Rm.Asks(y, lq2, a, top, full, end)}(lq, asks)))))))), Mj.fine.spare(y, fine), K.le.succ(2n+Hp.Eng.max(g), q, Mj.steps.max(g, q, enough)), M.le.or(a, Te.sub.spare(y))))

# The scan
# --------

# the address that the memory reaches: the roots at r, and a copy of the nursery
def Gather.arg(+y: Rt.Layout, +hp: Nat, +n: Nat, +r: Nat) -> Nat:
  Nat.add(Nat.sub(hp, Rt.Layout.start(y)), Nat.add(n, r))

def used.le(+y: Rt.Layout, +hp: Nat, +le: Sp.Le(hp, Rt.Layout.old(y)), +st: Sp.Le(Rt.Layout.start(y), hp)) -> Sp.Le(Nat.sub(hp, Rt.Layout.start(y)), Rt.Layout.nursery(y)):
  L.le.cancel(Rt.Layout.start(y), Nat.sub(hp, Rt.Layout.start(y)), Rt.Layout.nursery(y), (%Equal.sym(Nat, Nat.add(Rt.Layout.start(y), Nat.sub(hp, Rt.Layout.start(y))), hp, K.le.sub(Rt.Layout.start(y), hp, st)) : Sp.Le(_, Nat.add(Rt.Layout.start(y), Rt.Layout.nursery(y))); le
    : Sp.Le(Nat.add(Rt.Layout.start(y), Nat.sub(hp, Rt.Layout.start(y))), Nat.add(Rt.Layout.start(y), Rt.Layout.nursery(y)))))

# the words that it is called with: the roots, their number, the words of room, the limit
def Gather.words(+r: Nat, +n: Nat, +a: Nat, +v: Nat) -> List<&2, Nt.Wd>:
  [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}, Nt.Wd.adr{v}]

# Rt.gather with the roots at r, past the old space
def Gathered(+y: Rt.Layout, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +k: Nat, +r: Nat, +n: Nat, +a: Nat, +v: Nat, +m: List<&2, Nt.Wd>, +rg: Sp.Regs, +g: Hp.Eng, +xs: Sp.Tree, +fs: List<&2, Nt.Fun>) -> Data:
  Hp.Ex(Rm.Got, e => Sp.And({Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.gather()}, Gather.words(r, n, a, v), Hp.State.of(m, rg, g), fs) == Rm.Got.res(e) : Nt.Res}, Rm.Got.is(y, lq, fl, dn, g, xs, a, e)))

def gather.run(+q: Nat, +y: Rt.Layout, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat, +good: Mj.Good(y, lq, fs, xs, a), +r: Nat, +m: List<&2, Nt.Wd>, +v: Nat, +b: Nat, +c: Nat, +hp: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>,
  +pg: {end == Hp.mul.words(g) : Nat}, +ok: En.Engine(g), +enough: Rm.Enough(g, q), +fn: Sp.Spots.fit(new, Rt.Layout.start(y), hp), +fo: Sp.Spots.aged(old, Rt.Layout.old(y), r, b), +ho: Sp.Le(hp, Rt.Layout.old(y)),
  +ee: Sp.Le(Gather.arg(y, hp, Sp.Tree.count(xs), r), end), +bd: Re.Bound(y, lq, g, full), +rt: Rooted(y, lq, Nat.sub(hp, Rt.Layout.start(y)), r, full, end), +vf: Sp.Le(v, full), +hx: Sp.Holds.list(xs, m, new, old, r), +wf: {Nt.Mem.get(m, Nt.Flat.at()) == fl : Nt.Wd}, +al: Whole(dn, y, v, b, c)) ->
  Gathered(y, lq, fl, dn, 3n+q, r, Sp.Tree.count(xs), a, v, m, Sp.Regs{hp, Rt.Layout.lim(y), Nt.Wd.adr{b}, Nt.Wd.adr{c}, Nat.add(Sp.Tree.count(xs), r), full, end, next}, g, xs, fs):
  (fine, (linked, rest)) = good
  +t4: Lk.Env = Lk.Env{hp, Rt.Layout.lim(y), full, end, next, g, fs, end}
  -t2: In.Zone = In.Zone{Rt.Layout.start(y), hp, r, Nat.add(Sp.Tree.count(xs), r), Gather.arg(y, hp, Sp.Tree.count(xs), r), new, old, xs, fl}
  +n = Sp.Tree.count(xs)
  +lo = Rt.Layout.start(y)
  +st = Wr.fit.le(new, lo, hp, fn)
  +e1 = Gather.arg(y, hp, n, r)
  +cap = En.cap.of(g, end, ok, pg)
  +or = Wr.aged.le(old, Rt.Layout.old(y), r, b, fo)
  +se = Rm.enough.end(q, end, Hp.mul.words2(g), enough, Rm.end.most(g, end, ok, pg))
  +fuel = L.le([hp, e1, q, r, end, Rt.Layout.old(y)], [L.F{L.V{1n}, L.V{4n}}, L.F{L.P{L.C{4n}, L.V{4n}}, L.V{2n}}, L.F{L.V{0n}, L.V{5n}}, L.F{L.V{5n}, L.V{3n}}], L.p.C2(), L.P{L.P{L.C{2n}, L.V{2n}}, L.V{3n}}, (ee, (se, (ho, (or, {==})))))
  {\{Tuple: fine2 => \{Tuple: linked2 => rest3 => \{Tuple: +m2 => \{Tuple: +top => (+t1 = Hp.State.of(m2, Regs.after(y, hp, top, full, end, next), g); \{Tuple: +ns => \{Tuple: zs => \{Tuple: run => \{Tuple: hn => _ => (+n3 = Sp.Tree.count(xs); +t3: Sp.Regs = Sp.Regs{hp, Rt.Layout.lim(y), Nt.Wd.adr{b}, Nt.Wd.adr{c}, Nat.add(n3, r), full, end, next}; {\{Tuple: +e => \{Tuple: rest2 => got => (e, (D.fun.run(Rt.Fun.gather(y), 2n+q, Gather.words(r, n3, a, v), Hp.State.of(m, t3, g), fs, Rm.Got.res(e), Fu.find(Rt.Runtime.funs.of(y), 15n, Rt.Fun.gather(y), fs, linked2, {==}), {==}, (Nt.Wd.adr{b}, ({==}, (Nt.Wd.adr{c}, ({==}, (Nt.Wd.adr{Rt.Layout.start(y)}, ({==}, (Nt.Wd.adr{hp}, ({==}, ([Nt.Wd.adr{r}], (Nt.Wd.num{0n}, (t1, ({==}, (run, rest2)))))))))))))), got)); \{}}; \{}} : @h2: Mj.Ends(y, lq, fl, dn, g, xs, a, Code.after(y), 2n+q, Ls(r, n3, a, v, b, c), t1, fs) -> Gathered(y, lq, fl, dn, 1n+(2n+q), r, n3, a, v, m, t3, g, xs, fs)}({\{Tuple: wf2 => \{Tuple: hx2 => \{Tuple: _ => \{Tuple: fit => \{Tuple: _ => \{Tuple: tens => _ => (+n2 = Sp.Tree.count(xs); +lo2 = Rt.Layout.old(y); after(q, y, lq, fl, dn, fs, xs, a, (fine2, (linked2, rest3)), r, m2, v, b, c, hp, top, full, end, next, g, Kp.app(ns, old), pg, ok, cap, enough, (Wr.aged.app(ns, old, lo2, r, Nat.add(n2, r), top, b, fit, fo, L.le.up(n2, r)), (%Equal.sym(List<&2, Sp.Spot>, Yo.Young(Kp.app(ns, old)), Kp.app(ns, Yo.Young(old)), Yo.young.app(ns, old, Nat.add(n2, r), top, fit)) : Sp.Le(Nat.add(Mk.Size(_), Nat.add(n2, b)), top); %Equal.sym(Nat, Mk.Size(Kp.app(ns, Yo.Young(old))), Nat.add(Mk.Size(ns), Mk.Size(Yo.Young(old))), Yo.size.app(ns, Yo.Young(old))) : Sp.Le(Nat.add(_, Nat.add(n2, b)), top); L.le([Mk.Size(ns), Mk.Size(Yo.Young(old)), n2, r, b, top], [L.F{L.P{L.V{0n}, L.P{L.V{2n}, L.V{3n}}}, L.V{5n}}, L.F{L.P{L.V{1n}, L.V{4n}}, L.V{3n}}], L.P{L.P{L.V{0n}, L.V{1n}}, L.P{L.V{2n}, L.V{4n}}}, L.V{5n}, (Mk.size.le(ns, Nat.add(n2, r), top, fit), (Mk.size.le(Yo.Young(old), b, r, Yo.parts.young(old, lo2, r, b, fo)), {==}))))), K.le.trans(top, Gather.arg(y, hp, n2, r), end, tens, ee), hx2, wf2, al, Wr.fit.le(ns, Nat.add(n2, r), top, fit), bd, Nat.sub(hp, Rt.Layout.start(y)), rt, used.le(y, hp, ho, st), tens, vf, M.le.or(v, top))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @+hn2: Dn.Heap.new(t2, m2, top, ns, zs) -> Mj.Ends(y, lq, fl, dn, g, xs, a, Code.after(y), 2n+q, Ls(r, Sp.Tree.count(xs), a, v, b, c), t1, fs)}(hn))); \{}}; \{}}; \{}}; \{}}); \{}}; \{}}; \{}}; \{}} : @+good2: Mj.Good(y, lq, fs, xs, a) -> @+all2: Al.All(t4, t2, 2n+q, m) -> Gathered(y, lq, fl, dn, 3n+q, r, Sp.Tree.count(xs), a, v, m, Sp.Regs{hp, Rt.Layout.lim(y), Nt.Wd.adr{b}, Nt.Wd.adr{c}, Nat.add(Sp.Tree.count(xs), r), full, end, next}, g, xs, fs)}(good, Al.scan.all(2n+q, t4, In.Zone{lo, hp, r, Nat.add(n, r), e1, new, old, xs, fl}, m, (pg, (cap, (Fu.scan(y, fs, linked), (Fu.move(y, fs, linked), (Fu.copy(y, fs, linked), Fu.follow(y, fs, linked)))))), (Mj.fine.start(y, fine), (fn, ((K.le.trans(hp, Rt.Layout.old(y), r, ho, or), Yo.aged.over(old, Rt.Layout.old(y), r, b, fo, lo, hp, r, ho, K.le.refl(r))), L.le.up(n, r)))), (wf, ({==}, (hx, K.le.trans(Nat.add(Mk.Size(new), Nat.add(n, r)), Nat.add(Nat.sub(hp, lo), Nat.add(n, r)), e1, L.le.right(Mk.Size(new), Nat.sub(hp, lo), Nat.add(n, r), L.le.cancel(lo, Mk.Size(new), Nat.sub(hp, lo), (%Equal.sym(Nat, Nat.add(lo, Nat.sub(hp, lo)), hp, K.le.sub(lo, hp, K.le.trans(lo, Nat.add(Mk.Size(new), lo), hp, L.le.up(Mk.Size(new), lo), Mk.size.le(new, lo, hp, fn)))) : Sp.Le(Nat.add(lo, Mk.Size(new)), _); %K.add.comm(Mk.Size(new), lo) : Sp.Le(_, hp); Mk.size.le(new, lo, hp, fn) : Sp.Le(Nat.add(lo, Mk.Size(new)), Nat.add(lo, Nat.sub(hp, lo)))))), K.le.refl(e1))))), (ee, fuel)))
