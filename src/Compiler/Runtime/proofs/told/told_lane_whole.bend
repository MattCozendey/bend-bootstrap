# lane_whole.bend, for an engine that may refuse. Made by handover/inside/told.py

import Base
import ../lane_whole.bend as Me0
import ./told_lane_major.bend as M0
import ../gc_fits.bend as Ft
import ../gc_heap.bend as Hp
import ../lane_room.bend as Lm
import ../lane_major.bend as M
import ../../../Native/impl.bend as Nt
import ../gc_ops.bend as O
import ../lane_regs.bend as R
import ../../impl.bend as Rt
import ../gc_spec.bend as Sp
import ./told_gc_reach.bend as Re0
import ../gc_ensure.bend as En
import ../gc_major.bend as Mj
import ../gc_marks.bend as Mk
import ../gc_room.bend as Rm
import ../lane_shown.bend as Sh
import ../gc_young.bend as Yo
import ./told_lane_room.bend as Lm0
import ../gc_done.bend as Dn
import ../gc_funs.bend as Fu
import ../../../../Shared/proofs/kit.bend as K
import ../gc_keep.bend as Kp
import ../gc_lin.bend as L
import ../gc_mem.bend as Mm
import ../gc_write.bend as Wr
import ../gc_lows.bend as Lws

def scan.wrap(+f: Bool, +k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +r: Nat, +n: Nat, +a: Nat, +t: Nat, +b: Nat, +w5: Nt.Wd, +w6: Nt.Wd, +m1: Me0.Words(), +start: Nat, +lim: Nat, +d: Nat, +to: Nt.Wd, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +us: Me0.Words(), +vs: Me0.Words(), +xs: Sp.Tree,
  +c: Ft.Cap(Sp.Pages.most(), end), +nt: Sp.Le(Nat.add(n, t), end), +m2: Me0.Words(), +top: Nat, +m3: Me0.Words(),
  +run1: {Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.scan()}, [Nt.Wd.adr{t}], Lm.St(m1, M.Regs.major(start, lim, b, t, Nat.add(n, t), full, end, next), g, M.With.gaps(us)), fs) == Nt.Res.ret{Nt.Wd.num{0n}, Lm.St(m2, M.Regs.major(start, lim, b, t, top, full, end, next), g, M.With.gaps(us))} : Nt.Res},
  +ed: {M.Dest.exp(M.With.gaps(us), b) == Some{Nt.Wd.adr{d}} : Maybe<&2, Nt.Wd>}, +run2: {Sp.Fn.run(k, Nt.Fn.rt{Rt.Rt.slide()}, [Nt.Wd.adr{t}, Nt.Wd.adr{d}], Lm.St(m2, M.Regs.major(start, lim, b, t, top, full, end, next), g, M.With.gaps(us)), fs) == Nt.Res.ret{Nt.Wd.num{0n}, Lm.St(m3, M.Regs.major(start, lim, b, t, top, full, end, next), g, M.With.gaps(us))} : Nt.Res},
  low: M0.Ends(f, y, q, lq, fl, dn, ks, was, g, xs, a, vs, M.Code.low(y), k, [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}, Nt.Wd.adr{t}, Nt.Wd.adr{b}, w5, w6, Nt.Wd.num{0n}, Nt.Wd.num{0n}], Lm.St(m3, M.Regs.major(start, lim, b, t, top, full, end, next), g, M.With.gaps(us)), fs)) ->
  M0.Ends(f, y, q, lq, fl, dn, ks, was, g, xs, a, vs, M.Code.scan(y), k, [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}, Nt.Wd.adr{t}, Nt.Wd.adr{b}, w5, w6], Lm.St(m1, Sp.Regs{start, lim, Nt.Wd.adr{b}, to, t, full, end, next}, g, us), fs):
  (+e, (rest, got)) = low
  (e, ((Nt.Wd.adr{Nat.add(n, t)}, (O.plus(t, n, Ft.below(Nat.add(n, t), end, c, nt)), (Nt.Wd.adr{t}, ({==}, (Nt.Wd.num{0n}, ({==},
    ([Nt.Wd.adr{t}], (Nt.Wd.num{0n}, (Lm.St(m2, M.Regs.major(start, lim, b, t, top, full, end, next), g, M.With.gaps(us)), ({==}, (run1,
      ([Nt.Wd.adr{t}, Nt.Wd.adr{d}], (Nt.Wd.num{0n}, (Lm.St(m3, M.Regs.major(start, lim, b, t, top, full, end, next), g, M.With.gaps(us)), (Me0.slide.args(M.With.gaps(us), b, d, t, ed), (run2, rest)))))))))))))))), got))

def Here(+k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +lq: Sp.Lim, +dn: Bool, +ks: Me0.Spots(), +us: Me0.Words(), +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +b: Nat, +t: Nat, +full: Nat, +end: Nat, +hi: Nat, +ys: Me0.Spots(), +rest: Me0.Spots()) -> Data:
  +q2 = {R.Places{start, lim, M.Olds(z, b, o)} : R.Places}
  Sp.And(R.Placed(us, R.Places{start, lim, o}), Sp.And(Sp.And(Lm.Alone(lq, y, q2), M.Slides(us, z)), Sp.And(Lm.Places.fine(y, q2, end), Sp.And({end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Sp.And(En.Engine(g), Sp.And(Rm.Enough(g, k),
    Sp.And(Sp.And(Sp.And(Sp.Le(4n, o), Sp.Le(4n, M.Olds(z, b, o))), Sp.And(Sp.Le(o, M.Dest(z, b, o)), Sp.Le(M.Dest(z, b, o), t))), Sp.And(Sp.And(Sp.Le(o, b), Sp.Le(b, t)), Sp.And(Sp.And(Yo.Shut(rest, o, b), Yo.Shut(rest, M.Olds(z, b, o), M.Dest(z, b, o))),
      Sp.And(Sp.Spots.fit(ys, b, t), Sp.And(M.Fresh(dn, M.Olds(z, b, o), M.Dest(z, b, o)), Sp.And(Sp.Le(Nat.add(Mk.Size(ys), Nat.add(Sp.Tree.count(xs), t)), end),
        Sp.And(Sp.And(M.Counted(lq, y, ys, Sp.Tree.count(xs), b, o, z, t), Sp.And(Re0.Bound(y, lq, g, full), Mj.Later(y, lq, b, a, t, end))), Sp.And(Sp.And(Me0.Outside(ks, o, hi), Sp.Le(end, hi)), Sp.And(Sh.Cells(ks), Sh.High(ks))))))))))))))))

def go.slid(+k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +was: Lm.Was, +f0: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat, +fx: Me0.Fixed(y, lq, f0, fs, xs, a), +us: Me0.Words(), +g: Hp.Eng, +b: Nat, +t: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +hi: Nat, +ys: Me0.Spots(), +rest: Me0.Spots(), +here: Here(k, y, start, lim, o, z, lq, dn, ks, us, g, xs, a, b, t, full, end, hi, ys, rest), +r: Nat, +to: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +sp: Sp.Le(Rt.Layout.pages(y), Hp.Eng.pages(g)), +m1: Me0.Words(), +js: Me0.Spots(), +ro: Me0.Roots(ks, was, m1, xs, t, fl, ys, rest, js), +m2: Me0.Words(), +top: Nat, +ns: Me0.Spots(), +zs: Sp.Tree,
  +run1: {Sp.Fn.run(1n+k, Nt.Fn.rt{Rt.Rt.scan()}, [Nt.Wd.adr{t}], Lm.St(m1, M.Regs.major(start, lim, b, t, Nat.add(Sp.Tree.count(xs), t), full, end, next), g, M.With.gaps(us)), fs) == Nt.Res.ret{Nt.Wd.num{0n}, Lm.St(m2, M.Regs.major(start, lim, b, t, top, full, end, next), g, M.With.gaps(us))} : Nt.Res},
  +new: Dn.Heap.new(M.Zone.of(b, t, ys, Kp.app(rest, js), xs, fl, m1), m2, top, ns, zs), +sm: Sh.Stays(ks, m1, m2),
  sl: Me0.Slid(1n+k, start, lim, o, z, b, t, top, full, end, next, g, M.With.gaps(us), fs, ns, rest, js, ks, xs, zs, fl, m2)) ->
  M0.Ends(M.Near(y, a, t, M.Dest(z, b, o)), y, R.Places{start, lim, M.Olds(z, b, o)}, lq, fl, dn, ks, was, g, xs, a, M.With.old(M.With.gaps(us), M.Olds(z, b, o)), M.Code.scan(y), 1n+k, [Nt.Wd.adr{r}, Nt.Wd.num{Sp.Tree.count(xs)}, Nt.Wd.num{a}, Nt.Wd.adr{t}, Nt.Wd.adr{b}, w5, w6],
    Lm.St(m1, Sp.Regs{start, lim, Nt.Wd.adr{b}, to, t, full, end, next}, g, us), fs):
  (+fine, ((+old, +new0), (+few, (+asks, +ask)))) = fx
  (+placed, ((+al, +ez), (+pf, (+pg, (+ok, (+enough, (((+fo, +fo2), (+od, +dt)), ((+ob, +bt), ((+shut, +shut2), (+fy, (+fr, (+he, ((+co, (+bd, +lt)), ((+out, +eh), (+ck, +hk))))))))))))))) = here
  (jj, (+st, (_, _))) = ro
  (_, (_, (_, (+fit, (_, (+tens, _)))))) = new
  (+m3, (+run2, +si)) = sl
  +n = Sp.Tree.count(xs)
  +d = M.Dest(z, b, o)
  +o2 = M.Olds(z, b, o)
  +q2 = {R.Places{start, lim, o2} : R.Places}
  +u1 = M.With.gaps(us)
  +vs = M.With.old(u1, o2)
  +c = En.cap.of(g, end, ok, pg)
  +pl1 = M.placed.gaps(us, R.Places{start, lim, o}, placed)
  +ez1 = {M.slides.gaps(us, z, ez) : M.Slides(u1, z)}
  +ntop = Wr.fit.le(ns, Nat.add(n, t), top, fit)
  +te = K.le.trans(top, Nat.add(Mk.Size(ys), Nat.add(n, t)), end, tens, he)
  +tt = K.le.trans(t, Nat.add(n, t), top, L.le.up(n, t), ntop)
  +tu = K.le.sub(t, top, tt)
  +u = Nat.sub(top, t)
  +eu = Equal.trans(Nat, Nat.add(u, t), Nat.add(t, u), top, K.add.comm(u, t), tu)
  +ud = K.le.trans(Nat.add(u, d), top, end, (%eu : Sp.Le(Nat.add(u, d), _); K.le.mono(u, d, t, dt)), te)
  +od2 = L.fst(Sp.Le(o2, d), Sp.Le(d, d), Wr.aged.from(rest, o2, d, d, Yo.shut.aged(rest, o2, d, shut2)))
  +bf = M0.after.slide(y, start, lim, o, z, lq, fl, dn, ks, was, m1, u1, g, xs, a, asks, few, b, t, full, end, next, ys, rest, js, (pl1, (al, (pf, (pg, (ok, ((fo2, dt), (shut2, (jj, ((hk, st), (fr, (he, (co, (bd, lt))))))))))))), m2, top, ns, zs, new, sm, m3, si)
  +placed2 = {M.placed.old(u1, start, lim, o, o2, pl1) : R.Placed(vs, q2)}
  +rs = M.Low.rest(y, z, b, o, u, full, end, next)
  +rm = Lm0.room.run(k, y, fine, q2, lq, fl, dn, ks, was, fs, Me0.found.room(y, fs, new0), d, a, ask, m3, rs, g, vs, M.Own(z, o, b, t, ns, rest), xs, bf, Me0.spare.end(y, fine, end, g, pg, sp), Mj.steps.max(g, k, enough),
    Lm0.ensures.of(y, lq, k, vs, f0, fs, Fu.ensure(y, f0, old), Mj.fine.grow(y, fine), +e => +mm => +rr => +gg => Me0.lane.run(8n, k, [Nt.Wd.adr{e}], mm, rr, gg, vs, q2, placed2, y, f0, fs, (old, new0), {==})), Mm.le.or(Nat.add(a, start), lim))
  scan.wrap(M.Near(y, a, t, M.Dest(z, b, o)), 1n+k, y, q2, lq, fl, dn, ks, was, fs, r, n, a, t, b, w5, w6, m1, start, lim, d, to, full, end, next, g, us, vs, xs, c, K.le.trans(Nat.add(n, t), top, end, ntop, te), m2, top, m3, run1, M.dest.exp(u1, z, b, o, Me0.old.get(u1, start, lim, o, pl1), ez1), run2,
    M0.ends.map(Lm.Short(y, q2, a, rs), M.Near(y, a, t, M.Dest(z, b, o)), y, q2, lq, fl, dn, ks, was, g, xs, a, vs, M.Code.low(y), 1n+k, [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}, Nt.Wd.adr{t}, Nt.Wd.adr{b}, w5, w6, Nt.Wd.num{0n}, Nt.Wd.num{0n}], Lm.St(m3, M.Regs.major(start, lim, b, t, top, full, end, next), g, u1), fs, x => M.near.of(y, a, t, d, u, end, (%Equal.sym(Nat, Nat.add(u, t), top, eu) : Sp.Le(_, end); te), x),
      M0.major.low(1n+k, y, start, lim, o, z, lq, fl, dn, ks, was, fs, r, n, a, t, b, w5, w6, Nt.Wd.num{0n}, Nt.Wd.num{0n}, m3, top, full, end, next, g, u1, xs, c, Mj.fine.slack(y, fine), tt, te, ud, od2, Me0.old.get(u1, start, lim, o, pl1), ez1, rm)))

def go.scanned(+k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +was: Lm.Was, +f0: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat, +fx: Me0.Fixed(y, lq, f0, fs, xs, a), +us: Me0.Words(), +g: Hp.Eng, +b: Nat, +t: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +hi: Nat, +ys: Me0.Spots(), +rest: Me0.Spots(), +here: Here(k, y, start, lim, o, z, lq, dn, ks, us, g, xs, a, b, t, full, end, hi, ys, rest), +r: Nat, +to: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +sp: Sp.Le(Rt.Layout.pages(y), Hp.Eng.pages(g)), +m1: Me0.Words(), +js: Me0.Spots(), +ro: Me0.Roots(ks, was, m1, xs, t, fl, ys, rest, js),
  sc: Me0.Scanned(1n+k, start, lim, b, t, full, end, next, g, M.With.gaps(us), fs, ys, Kp.app(rest, js), ks, xs, fl, m1)) ->
  M0.Ends(M.Near(y, a, t, M.Dest(z, b, o)), y, R.Places{start, lim, M.Olds(z, b, o)}, lq, fl, dn, ks, was, g, xs, a, M.With.old(M.With.gaps(us), M.Olds(z, b, o)), M.Code.scan(y), 1n+k, [Nt.Wd.adr{r}, Nt.Wd.num{Sp.Tree.count(xs)}, Nt.Wd.num{a}, Nt.Wd.adr{t}, Nt.Wd.adr{b}, w5, w6],
    Lm.St(m1, Sp.Regs{start, lim, Nt.Wd.adr{b}, to, t, full, end, next}, g, us), fs):
  (+fine, ((+old, +new0), (+few, (+asks, +ask)))) = fx
  (+placed, ((+al, +ez), (+pf, (+pg, (+ok, (+enough, (((+fo, +fo2), (+od, +dt)), ((+ob, +bt), ((+shut, +shut2), (+fy, (+fr, (+he, ((+co, (+bd, +lt)), ((+out, +eh), (+ck, +hk))))))))))))))) = here
  ((+cj, (+cl, +sj)), (_, (+f1, _))) = ro
  (+m2, (+top, (+ns, (+zs, (+run1, ((+f2, (+hx, (+hz, (+fit, (+sum, (+tens, +more)))))), (+sm, +le))))))) = sc
  +n = Sp.Tree.count(xs)
  +base = Nat.add(n, t)
  +cz = Sp.Tree.count(zs)
  +c = En.cap.of(g, end, ok, pg)
  +te = K.le.trans(top, Nat.add(Mk.Size(ys), base), end, tens, he)
  +ntop = Wr.fit.le(ns, base, top, fit)
  +nz = L.le.less(t, n, cz, L.lin([t, n, cz, top], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{0n}, L.V{2n}}, [L.F{L.P{L.V{1n}, L.V{0n}}, L.V{3n}}, L.F{L.V{3n}, L.P{L.V{2n}, L.V{0n}}}], (ntop, (L.eq.le(top, Nat.add(cz, t), sum), Unit{})), {==}))
  +cze = K.le.trans(cz, top, end, (%sum : Sp.Le(cz, _); K.le.add(cz, t) : Sp.Le(cz, top)), te)
  +tb = L.le.up(n, t)
  +bb = K.le.trans(b, t, base, bt, tb)
  +bx = Me0.before.slide(xs, m1, m2, ns, rest, js, ks, o, b, t, base, top, fo, ob, bb, fit, shut, cj, cl, sj, hk, sm, hx)
  +bz = Me0.before.slide(zs, m1, m2, ns, rest, js, ks, o, b, t, base, top, fo, ob, bb, fit, shut, cj, cl, sj, hk, sm, hz)
  go.slid(k, y, start, lim, o, z, lq, fl, dn, ks, was, f0, fs, xs, a, fx, us, g, b, t, full, end, next, hi, ys, rest, here, r, to, w5, w6, sp, m1, js, ro, m2, top, ns, zs, run1, (f2, (hx, (hz, (fit, (sum, (tens, more)))))), sm,
    Me0.slid(1n+k, y, start, lim, o, z, b, t, top, full, end, next, g, M.With.gaps(us), fs, ns, rest, js, ks, xs, zs, fl, m2, R.Places{start, lim, o}, M.placed.gaps(us, R.Places{start, lim, o}, placed), Me0.found.slide(y, fs, new0), pg, c, M.Olds(z, b, o), hi, K.le.trans(4n, o, M.Dest(z, b, o), fo, od), od, dt, te, eh,
      base, tb, fit, shut2, out, sj, bx, bz, sum, nz, Equal.trans(Nt.Wd, Nt.Mem.get(m2, Nt.Flat.at()), Nt.Mem.get(m1, Nt.Flat.at()), fl, Lws.flat(m2, Lws.Low{m1, 2n}, f2), f1), Me0.enough.words(g, k, cz, end, ok, pg, enough, cze)))

def go.roots(+k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +was: Lm.Was, +f0: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat, +fx: Me0.Fixed(y, lq, f0, fs, xs, a), +us: Me0.Words(), +g: Hp.Eng, +b: Nat, +t: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +hi: Nat, +ys: Me0.Spots(), +rest: Me0.Spots(), +here: Here(k, y, start, lim, o, z, lq, dn, ks, us, g, xs, a, b, t, full, end, hi, ys, rest), +r: Nat, +to: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +sp: Sp.Le(Rt.Layout.pages(y), Hp.Eng.pages(g)), +m1: Me0.Words(), +js: Me0.Spots(), +ro: Me0.Roots(ks, was, m1, xs, t, fl, ys, rest, js)) ->
  M0.Ends(M.Near(y, a, t, M.Dest(z, b, o)), y, R.Places{start, lim, M.Olds(z, b, o)}, lq, fl, dn, ks, was, g, xs, a, M.With.old(M.With.gaps(us), M.Olds(z, b, o)), M.Code.scan(y), 1n+k, [Nt.Wd.adr{r}, Nt.Wd.num{Sp.Tree.count(xs)}, Nt.Wd.num{a}, Nt.Wd.adr{t}, Nt.Wd.adr{b}, w5, w6],
    Lm.St(m1, Sp.Regs{start, lim, Nt.Wd.adr{b}, to, t, full, end, next}, g, us), fs):
  (+fine, ((+old, +new0), (+few, (+asks, +ask)))) = fx
  (+placed, ((+al, +ez), (+pf, (+pg, (+ok, (+enough, (((+fo, +fo2), (+od, +dt)), ((+ob, +bt), ((+shut, +shut2), (+fy, (+fr, (+he, ((+co, (+bd, +lt)), ((+out, +eh), (+ck, +hk))))))))))))))) = here
  ((+cj, (+cl, +sj)), (_, (+f1, +see))) = ro
  +n = Sp.Tree.count(xs)
  +c = En.cap.of(g, end, ok, pg)
  +ens = Nat.add(Mk.Size(ys), Nat.add(n, t))
  +se = Rm.enough.end(1n+k, end, Nat.mul(Hp.Eng.max(g), Nt.Page.words()), Mj.steps.up(g, k, enough), Rm.end.most(g, end, ok, pg))
  +fuel = L.lin([t, ens, k, end], L.P{L.C{2n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.P{L.C{1n}, L.V{2n}}, L.V{0n}}, [L.F{L.V{1n}, L.V{3n}}, L.F{L.P{L.C{4n}, L.V{3n}}, L.P{L.C{1n}, L.V{2n}}}], (he, (se, Unit{})), {==})
  +u1 = M.With.gaps(us)
  go.scanned(k, y, start, lim, o, z, lq, fl, dn, ks, was, f0, fs, xs, a, fx, us, g, b, t, full, end, next, hi, ys, rest, here, r, to, w5, w6, sp, m1, js, ro,
    Me0.two.scans(1n+k, start, lim, b, t, full, end, next, g, u1, fs, f0, ys, rest, Kp.app(rest, js), ks, xs, fl, m1,
      Me0.one.scan(1n+k, y, start, lim, b, t, full, end, next, g, f0, old, ys, rest, js, xs, fl, m1, pg, c, o, hi, fo, ob, bt, eh, fy, shut, Me0.outside.sub(js, ks, o, hi, out, sj), cj, see, f1, he, fuel),
      Me0.one.scan(1n+k, y, start, lim, b, t, full, end, next, g, f0, old, ys, rest, ks, xs, fl, m1, pg, c, o, hi, fo, ob, bt, eh, fy, shut, out, ck, Sh.widen(xs, m1, ys, rest, js, ks, sj, Sp.At.list{t}, see), f1, he, fuel),
      Me0.lane.run(11n, 1n+k, [Nt.Wd.adr{t}], m1, M.Regs.major(start, lim, b, t, Nat.add(n, t), full, end, next), g, u1, R.Places{start, lim, o}, M.placed.gaps(us, R.Places{start, lim, o}, placed), y, f0, fs, (old, new0), {==})))
