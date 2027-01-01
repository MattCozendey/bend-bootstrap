# lane_major.bend, for an engine that may refuse. Made by handover/inside/told.py

import Base
import ./told_lane_room.bend as Lm0
import ../gc_does.bend as D
import ../gc_heap.bend as Hp
import ../lane_room.bend as Lm
import ../../../Native/impl.bend as Nt
import ../lane_regs.bend as R
import ../gc_room.bend as Rm
import ../../impl.bend as Rt
import ../gc_spec.bend as Sp
import ../lane_major.bend as Me0
import ../gc_fits.bend as Ft
import ../../../../Shared/proofs/kit.bend as K
import ../gc_lin.bend as L
import ../gc_major.bend as Mj
import ../gc_ops.bend as O
import ../gc_slide.bend as Sl
import ./told_gc_reach.bend as Re0
import ./told_gc_major.bend as Mj0
import ../gc_need.bend as Nd
import ../../../../Shared/proofs/nums.bend as Nu
import ../gc_marks.bend as Mk
import ../gc_ensure.bend as En
import ../lane_shown.bend as Sh
import ../gc_young.bend as Yo
import ../gc_done.bend as Dn
import ../gc_went.bend as Gw
import ../gc_keep.bend as Kp
import ../gc_low.bend as Lw
import ../gc_write.bend as Wr

def Ends(+f: Bool, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: List<&2, Sp.Spot>, +was: Lm.Was, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +vs: List<&2, Nt.Wd>, +c: Nt.Ins, +k: Nat, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>) -> Data:
  Hp.Ex(Rm.Got, e => Sp.And(D.Does(c, k, ls, s, fs, R.Res.wide(Rm.Got.res(e), vs)), Sp.And(Lm0.Got.is(y, q, lq, fl, dn, ks, was, g, xs, a, e), Lm.Fell(e, f))))

def ends.map(+f: Bool, +h: Bool, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: List<&2, Sp.Spot>, +was: Lm.Was, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +vs: List<&2, Nt.Wd>, +c: Nt.Ins, +k: Nat, +ls: List<&2, Nt.Wd>, +s: Nt.State, +fs: List<&2, Nt.Fun>, to: {f == True{} : Bool} -> {h == True{} : Bool}, x: Ends(f, y, q, lq, fl, dn, ks, was, g, xs, a, vs, c, k, ls, s, fs)) ->
  Ends(h, y, q, lq, fl, dn, ks, was, g, xs, a, vs, c, k, ls, s, fs):
  (+e, (run, (got, fell))) = x
  (e, (run, (got, Lm.fell.map(e, f, h, to, fell))))

def major.low(+k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: List<&2, Sp.Spot>, +was: Lm.Was, +fs: List<&2, Nt.Fun>, +r: Nat, +n: Nat, +a: Nat, +t: Nat, +b: Nat, +w5: Nt.Wd, +w6: Nt.Wd, +w7: Nt.Wd, +w8: Nt.Wd, +m: List<&2, Nt.Wd>, +top: Nat,
  +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +us: List<&2, Nt.Wd>, +xs: Sp.Tree, +c: Ft.Cap(Sp.Pages.most(), end), +slack: Sp.Le(Rt.Layout.slack(y), U32.to_nat(Sp.Ask.most())), +tt: Sp.Le(t, top), +te: Sp.Le(top, end), +ue: Sp.Le(Nat.add(Nat.sub(top, t), Me0.Dest(z, b, o)), end),
  +od: Sp.Le(Me0.Olds(z, b, o), Me0.Dest(z, b, o)), eo: {Nt.Wds.get(us, 5n) == Some{Nt.Wd.adr{o}} : Me0.May()}, +ez: Me0.Slides(us, z),
  rm: Lm0.Roomed(y, R.Places{start, lim, Me0.Olds(z, b, o)}, lq, fl, dn, ks, was, k, Me0.Dest(z, b, o), a, m, Me0.Low.rest(y, z, b, o, Nat.sub(top, t), full, end, next), g, Me0.With.old(us, Me0.Olds(z, b, o)), xs, fs)) ->
  Ends(Lm.Short(y, R.Places{start, lim, Me0.Olds(z, b, o)}, a, Me0.Low.rest(y, z, b, o, Nat.sub(top, t), full, end, next)), y, R.Places{start, lim, Me0.Olds(z, b, o)}, lq, fl, dn, ks, was, g, xs, a, Me0.With.old(us, Me0.Olds(z, b, o)), Me0.Code.low(y), k, [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}, Nt.Wd.adr{t}, Nt.Wd.adr{b}, w5, w6, w7, w8], Lm.St(m, Me0.Regs.major(start, lim, b, t, top, full, end, next), g, us), fs):
  (+e, (run, got)) = rm
  +u = Nat.sub(top, t)
  +d = Me0.Dest(z, b, o)
  +uu = K.le.trans(u, top, end, Sl.sub.le(top, t, tt), te)
  +eo1 = {eo : {Nt.Wds.get(us, 5n) == Some{Nt.Wd.adr{o}} : Me0.May()}}
  +ed = {Me0.dest.exp(us, z, b, o, eo1, ez) : {Me0.Dest.exp(us, b) == Some{Nt.Wd.adr{d}} : Me0.May()}}
  (e, ((Nt.Wd.num{u}, (O.span(top, t, tt, Ft.below(u, end, c, uu)), (Nt.Wd.adr{Nat.add(u, d)}, (Me0.top.exp(us, b, d, u, end, c, ue, ed), (Nt.Wd.adr{d}, (ed, (Nt.Wd.adr{Me0.Full.of(y, b, o, d, u, full)}, (Me0.full.exp(y, us, b, o, d, u, full, eo1, Mj.far.exp(y, d, u, end, c, slack, uu, ue)),
    (Nt.Wd.adr{Me0.Olds(z, b, o)}, (Me0.olds.exp(us, z, b, o, eo1), (Nt.Wd.adr{Me0.Wide(y, Me0.Olds(z, b, o), d, u)}, (Me0.wide.exp(y, Me0.With.old(us, Me0.Olds(z, b, o)), Me0.Olds(z, b, o), d, u, end, c, slack, uu, ue, K.le.trans(Me0.Olds(z, b, o), d, Nat.add(u, d), od, L.le.up(u, d)), Me0.get.set(us, 5n, Nt.Wd.adr{Me0.Olds(z, b, o)})),
      ([Nt.Wd.adr{d}, Nt.Wd.num{a}], ({==}, run)))))))))))))), got))

def bound.full(+y: Rt.Layout, +l: Nat, +a0: Nat, +g: Hp.Eng, +full: Nat, +z: Nat, +n: Nat, +a: Nat, +t: Nat, +top: Nat, +b: Nat, +u: Nat, bd: Re0.Bound(y, Sp.Lim.most{l, a0}, g, full), +hw: Sp.Le(z, l), +ha: Sp.Le(a, a0), eb: {b == Rt.Layout.old(y) : Nat}, +e: Sp.Le(Nat.add(t, u), top),
  +le: Sp.Le(top, Nat.add(z, Nat.add(n, t))), +few: Sp.Le(n, Nu.n40()), +end: Nat) -> Mj0.Low.bound(y, Sp.Lim.most{l, a0}, g, a, b, u, Mj.Far(y, b, u), end):
  (o, (_, r)) = bd
  %Equal.sym(Nat, b, Rt.Layout.old(y), eb) : Mj0.Low.bound(y, Sp.Lim.most{l, a0}, g, a, _, u, Mj.Far(y, _, u), end)
  ((o, (Nd.need.full(l, Rt.Layout.old(y), Rt.Layout.slack(y), u, Mj.kept.sum(u, t, top, z, n, l, e, le, hw, few)), r)),
    Inl{(ha, K.le.trans(Nat.add(u, Rt.Layout.old(y)), Nat.add(Nt.Nat.half(u), Nat.add(u, Rt.Layout.old(y))), Mj.Far(y, Rt.Layout.old(y), u), L.le.up(Nt.Nat.half(u), Nat.add(u, Rt.Layout.old(y))), L.le.up(Rt.Layout.slack(y), Nat.add(Nt.Nat.half(u), Nat.add(u, Rt.Layout.old(y))))))})

def bound.low(eq: Bool, +y: Rt.Layout, +l: Nat, +a0: Nat, +g: Hp.Eng, +full: Nat, +z: Nat, +n: Nat, +a: Nat, +t: Nat, +top: Nat, +b: Nat, +u: Nat, +end: Nat, bd: Re0.Bound(y, Sp.Lim.most{l, a0}, g, full), +hw: Sp.Le(z, l), +ha: Sp.Le(a, a0), lt: Mj.Later(y, Sp.Lim.most{l, a0}, b, a, t, end),
  +same: {Nat.is_eq(b, Rt.Layout.old(y)) == eq : Bool}, +e: Sp.Le(Nat.add(t, u), top), +le: Sp.Le(top, Nat.add(z, Nat.add(n, t))), +few: Sp.Le(n, Nu.n40()), +ub: Sp.Le(Nat.add(u, b), t)) -> Mj0.Low.bound(y, Sp.Lim.most{l, a0}, g, a, b, u, Bool.pick(Nat, eq, Mj.Far(y, b, u), full), end):
  match eq:
    case True{}:
      bound.full(y, l, a0, g, full, z, n, a, t, top, b, u, bd, hw, ha, K.eq.nat(b, Rt.Layout.old(y), same), e, le, few, end)
    case False{}:
      Mj0.bound.later(y, Sp.Lim.most{l, a0}, g, full, a, t, b, u, end, bd, lt, same, ub)

def bound.of(+y: Rt.Layout, lq: Sp.Lim, +g: Hp.Eng, +full: Nat, +xs: Sp.Tree, +ys: Me0.Spots(), +a: Nat, +t: Nat, +top: Nat, +b: Nat, +o: Nat, +z: Nat, +end: Nat, co: Me0.Counted(lq, y, ys, Sp.Tree.count(xs), b, o, z, t), bd: Re0.Bound(y, lq, g, full), k: Lm.Asked(lq, a), lt: Mj.Later(y, lq, b, a, t, end),
  fw: Lm.Few(lq, Sp.Tree.count(xs)), +tt: Sp.Le(t, top), +tens: Sp.Le(top, Nat.add(Mk.Size(ys), Nat.add(Sp.Tree.count(xs), t)))) ->
  Mj0.Low.bound(y, lq, g, a, Me0.Dest(z, b, o), Nat.sub(top, t), Me0.Full.of(y, b, o, Me0.Dest(z, b, o), Nat.sub(top, t), full), end):
  match lq co bd k lt fw:
    case Sp.Lim.none{} _ _ _ _ _:
      (Unit{}, Unit{})
    case Sp.Lim.most{+l, +a0} Tuple{+ed, Tuple{+eo, Tuple{+sz, +sl}}} +bd0 +k0 +lt0 +few:
      +u = Nat.sub(top, t)
      +q = {Sp.Lim.most{l, a0} : Sp.Lim}
      +tu = K.le.sub(t, top, tt)
      +ub = Mj.under.le(u, t, top, Mk.Size(ys), Sp.Tree.count(xs), b, L.le.eq(Nat.add(u, t), top, Equal.trans(Nat, Nat.add(u, t), Nat.add(t, u), top, K.add.comm(u, t), tu)), tens, sz)
      %Equal.sym(Nat, Me0.Dest(z, b, o), b, ed) : Mj0.Low.bound(y, q, g, a, _, u, Me0.Full.of(y, b, o, _, u, full), end)
      %Equal.sym(Nat, o, Rt.Layout.old(y), eo) : Mj0.Low.bound(y, q, g, a, b, u, Me0.Full.of(y, b, _, b, u, full), end)
      bound.low(Nat.is_eq(b, Rt.Layout.old(y)), y, l, a0, g, full, Mk.Size(ys), Sp.Tree.count(xs), a, t, top, b, u, end, bd0, sl, k0, lt0, {==}, L.le.eq(Nat.add(t, u), top, tu), tens, few, ub)

def Moving(+y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +lq: Sp.Lim, +dn: Bool, +ks: Me0.Spots(), +was: Lm.Was, +m1: List<&2, Nt.Wd>, +us: List<&2, Nt.Wd>, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +b: Nat, +t: Nat, +full: Nat, +end: Nat, +ys: Me0.Spots(), +rest: Me0.Spots(), +js: Me0.Spots()) -> Data:
  Sp.And(R.Placed(us, R.Places{start, lim, o}), Sp.And(Lm.Alone(lq, y, R.Places{start, lim, Me0.Olds(z, b, o)}), Sp.And(Lm.Places.fine(y, R.Places{start, lim, Me0.Olds(z, b, o)}, end), Sp.And({end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Sp.And(En.Engine(g),
    Sp.And(Sp.And(Sp.Le(4n, Me0.Olds(z, b, o)), Sp.Le(Me0.Dest(z, b, o), t)), Sp.And(Yo.Shut(rest, Me0.Olds(z, b, o), Me0.Dest(z, b, o)), Sp.And(Sp.And(Sh.Cells(js), Sp.And(Sh.Closed(js, js, m1), Sh.Sub(js, ks))), Sp.And(Sp.And(Sh.High(ks), Lm.Since(0n, ks, was, xs, m1, t)),
      Sp.And(Me0.Fresh(dn, Me0.Olds(z, b, o), Me0.Dest(z, b, o)), Sp.And(Sp.Le(Nat.add(Mk.Size(ys), Nat.add(Sp.Tree.count(xs), t)), end), Sp.And(Me0.Counted(lq, y, ys, Sp.Tree.count(xs), b, o, z, t), Sp.And(Re0.Bound(y, lq, g, full), Mj.Later(y, lq, b, a, t, end))))))))))))))

def after.slide(+y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +was: Lm.Was, +m1: List<&2, Nt.Wd>, +us: List<&2, Nt.Wd>, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +asks: Lm.Asked(lq, a), +few: Lm.Few(lq, Sp.Tree.count(xs)), +b: Nat, +t: Nat, +full: Nat, +end: Nat, +next: Nt.Wd,
  +ys: Me0.Spots(), +rest: Me0.Spots(), +js: Me0.Spots(), mv: Moving(y, start, lim, o, z, lq, dn, ks, was, m1, us, g, xs, a, b, t, full, end, ys, rest, js), +m2: List<&2, Nt.Wd>, +top: Nat, +ns: Me0.Spots(), +zs: Sp.Tree, new: Dn.Heap.new(Me0.Zone.of(b, t, ys, Kp.app(rest, js), xs, fl, m1), m2, top, ns, zs), +sm: Sh.Stays(ks, m1, m2),
  +m3: List<&2, Nt.Wd>, sl: Me0.Slid.is(z, o, b, t, ns, rest, js, ks, xs, zs, fl, m2, m3)) ->
  Lm0.Before(y, R.Places{start, lim, Me0.Olds(z, b, o)}, lq, fl, dn, ks, was, Me0.Dest(z, b, o), a, m3, Me0.Low.rest(y, z, b, o, Nat.sub(top, t), full, end, next), g, Me0.With.old(us, Me0.Olds(z, b, o)), Me0.Own(z, o, b, t, ns, rest), xs):
  (placed, (al, (pf, (+pg, (+ok, ((+four, +dt), (+shut, ((+cj, (+cl, +sj)), ((+hk, st), (+fr, (+he, (co, (bd, lt))))))))))))) = mv
  (_, (_, (_, (+fit, (+sum, (+tens, (+pz, (_, +w1)))))))) = new
  (+f3, (hx, (hz, (s3, +w2)))) = sl
  +n = Sp.Tree.count(xs)
  +d = Me0.Dest(z, b, o)
  +o2 = Me0.Olds(z, b, o)
  +x = Nat.sub(t, d)
  +u = Nat.sub(top, t)
  +cz = Sp.Tree.count(zs)
  +qs = Lw.Shift.spots(x, ns)
  +own = Kp.app(qs, rest)
  +c = En.cap.of(g, end, ok, pg)
  +te = K.le.trans(top, Nat.add(Mk.Size(ys), Nat.add(n, t)), end, tens, he)
  +ntop = Wr.fit.le(ns, Nat.add(n, t), top, fit)
  +tt = K.le.trans(t, Nat.add(n, t), top, L.le.up(n, t), ntop)
  +tu = K.le.sub(t, top, tt)
  +eu = Equal.trans(Nat, Nat.add(u, t), Nat.add(t, u), top, K.add.comm(u, t), tu)
  +ex = Equal.trans(Nat, Nat.add(x, d), Nat.add(d, x), t, K.add.comm(x, d), K.le.sub(d, t, dt))
  +fq = Mj.cells.low(ns, x, n, d, t, top, u, ex, eu, fit)
  +ages = Yo.join(qs, rest, o2, d, Nat.add(n, d), Nat.add(u, d), fq, shut, L.le.up(n, d))
  +od = L.fst(Sp.Le(o2, d), Sp.Le(d, Nat.add(u, d)), Wr.aged.from(own, o2, Nat.add(u, d), d, ages))
  +ho = Me0.high.app(qs, rest, Me0.high.fit(qs, Nat.add(n, d), Nat.add(u, d), K.le.trans(4n, d, Nat.add(n, d), K.le.trans(4n, o2, d, four, od), L.le.up(n, d)), fq), Me0.high.shut(rest, o2, d, four, shut))
  +s3b = {s3 : Sh.Stays(ks, m2, m3)}
  +s1 = Lm.stays.trans(ks, m1, m2, m3, sm, s3b)
  +s0 = Lm.since.next(0n, o2, ks, was, xs, m1, t, m3, d, st, od, s1, Gw.trans(xs, m1, t, m2, t, m3, d, w1, w2))
  +eq = {K.app.assoc(Sp.Spot, qs, rest, js) : {Kp.app(Kp.app(qs, rest), js) == Kp.app(qs, Kp.app(rest, js)) : Me0.Spots()}}
  +seex = Me0.sees.of(xs, m1, m3, own, js, ks, d, cj, cl, sj, hk, ho, s1, (%Equal.sym(Me0.Spots(), Kp.app(own, js), Kp.app(qs, Kp.app(rest, js)), eq) : Sp.Holds.list(xs, m3, Nil{}, _, d); hx))
  +seez = Me0.sees.of(zs, m1, m3, own, js, ks, d, cj, cl, sj, hk, ho, s1, (%Equal.sym(Me0.Spots(), Kp.app(own, js), Kp.app(qs, Kp.app(rest, js)), eq) : Sp.Holds.list(zs, m3, Nil{}, _, d); hz))
  +euz = Lw.sub.of(t, cz, top, Equal.trans(Nat, Nat.add(t, cz), Nat.add(cz, t), top, K.add.comm(t, cz), sum))
  +nz = L.le.less(t, n, cz, L.lin([t, n, cz, top], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{0n}, L.V{2n}}, [L.F{L.P{L.V{1n}, L.V{0n}}, L.V{3n}}, L.F{L.V{3n}, L.P{L.V{2n}, L.V{0n}}}], (ntop, (L.eq.le(top, Nat.add(cz, t), sum), Unit{})), {==}))
  +ud = K.le.trans(Nat.add(u, d), top, end, (%eu : Sp.Le(Nat.add(u, d), _); K.le.mono(u, d, t, dt)), te)
  (Me0.placed.old(us, start, lim, o, o2, placed), (al, (pf, (seex, (f3, (s0, (Me0.dense.low(dn, start, lim, o2, d, m3, own, ks, zs, u, fr, seez, euz, n, nz, xs, pz),
    (pg, (c, (ok, (({==}, ({==}, ages)), (ud, (Wr.fit.le(qs, Nat.add(n, d), Nat.add(u, d), fq), bound.of(y, lq, g, full, xs, ys, a, t, top, b, o, z, end, co, bd, asks, lt, few, tt, tens))))))))))))))
