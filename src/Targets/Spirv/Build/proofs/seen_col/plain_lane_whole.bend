# lane_whole.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/low_seen.bend). Made by handover/inside/seen_col.py

import Base
import ../../../../../Compiler/Runtime/proofs/lane_whole.bend as Me0
import ./plain_gc_spec.bend as Sp0
import ./plain_lane_regs.bend as R0
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/lane_base.bend as Lb
import ../../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../../Compiler/Runtime/proofs/lane_major.bend as M
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/low_seen.bend as Gv9
import ../../../../../Compiler/Runtime/proofs/gc_done.bend as Dn
import ../../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh
import ./plain_gc_all.bend as Al0
import ../../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../../Compiler/Runtime/proofs/gc_look.bend as Lk
import ../../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../../Compiler/Runtime/proofs/gc_funs.bend as Fu
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/gc_lows.bend as Lws
import ../../../../../Compiler/Runtime/proofs/gc_marks.bend as Mk
import ../../../../../Compiler/Runtime/proofs/gc_sim.bend as Sm
import ../../../../../Compiler/Runtime/proofs/gc_young.bend as Yo
import ./plain_lane_slide.bend as Ls0
import ../../../../../Compiler/Runtime/proofs/lane_down.bend as Dl
import ../../../../../Compiler/Runtime/proofs/lane_slide.bend as Ls
import ../../../../../Compiler/Runtime/proofs/gc_low.bend as Lw
import ../../../../../Compiler/Runtime/proofs/gc_slide.bend as Sl
import ../../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ./plain_lane_major.bend as M0
import ../../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../../Compiler/Runtime/proofs/gc_major.bend as Mj
import ../../../../../Compiler/Runtime/proofs/gc_reach.bend as Re
import ../../../../../Compiler/Runtime/proofs/gc_room.bend as Rm
import ./plain_lane_room.bend as Lm0
import ../../../../../Compiler/Runtime/proofs/gc_mem.bend as Mm

def lane.run(+own9: Gv9.Low, +u: Nat, +k: Nat, +ws: Me0.Words(), +m: Me0.Words(), +rg: Sp.Regs, +g: Hp.Eng, +us: Me0.Words(), +q: R.Places, +placed: R.Placed(us, q), +y: Rt.Layout, +f0: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, +linked: Me0.Linked(y, f0, fs), in: {R.Nats.has(Lb.Base.funs(), u) == True{} : Bool}) ->
  {Sp0.Fn.run(own9, k, Nt.Fn.rt{u}, ws, Lm.St(m, rg, g, us), fs) == R.Res.wide(Sp0.Fn.run(own9, k, Nt.Fn.rt{u}, ws, Hp.State.of(m, rg, g), f0), us) : Nt.Res}:
  (+old, +new) = linked
  R0.same(own9, u, k, ws, Hp.State.of(m, rg, g), Me0.eight(m, rg, g), y, q, us, placed, Lb.Base.funs(), f0, fs, Lb.base(y, q, f0, fs, Lm.Room.fun(y), M.Major.fun(y), old, new), in)

def lane.ret(+own9: Gv9.Low, +u: Nat, +k: Nat, +ws: Me0.Words(), +m: Me0.Words(), +rg: Sp.Regs, +g: Hp.Eng, +us: Me0.Words(), +q: R.Places, +placed: R.Placed(us, q), +y: Rt.Layout, +f0: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, +linked: Me0.Linked(y, f0, fs), in: {R.Nats.has(Lb.Base.funs(), u) == True{} : Bool},
  +r: Nt.Res, e: {Sp0.Fn.run(own9, k, Nt.Fn.rt{u}, ws, Hp.State.of(m, rg, g), f0) == r : Nt.Res}) -> {Sp0.Fn.run(own9, k, Nt.Fn.rt{u}, ws, Lm.St(m, rg, g, us), fs) == R.Res.wide(r, us) : Nt.Res}:
  %e : {Sp0.Fn.run(own9, k, Nt.Fn.rt{u}, ws, Lm.St(m, rg, g, us), fs) == R.Res.wide(_, us) : Nt.Res}
  lane.run(own9, u, k, ws, m, rg, g, us, q, placed, y, f0, fs, linked, in)

def Scanned(+own9: Gv9.Low, +k: Nat, +start: Nat, +lim: Nat, +b: Nat, +t: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +ys: Me0.Spots(), +old: Me0.Spots(), +ks: Me0.Spots(), +xs: Sp.Tree, +fl: Nt.Wd, +m1: Me0.Words()) -> Data:
  +base = Nat.add(Sp.Tree.count(xs), t)
  Hp.Ex(Me0.Words(), m2 => Hp.Ex(Nat, top => Hp.Ex(Me0.Spots(), ns => Hp.Ex(Sp.Tree, zs =>
    Sp.And({Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.scan()}, [Nt.Wd.adr{t}], Lm.St(m1, M.Regs.major(start, lim, b, t, base, full, end, next), g, us), fs) == Nt.Res.ret{Nt.Wd.num{0n}, Lm.St(m2, M.Regs.major(start, lim, b, t, top, full, end, next), g, us)} : Nt.Res},
      Sp.And(Dn.Heap.new(M.Zone.of(b, t, ys, old, xs, fl, m1), m2, top, ns, zs), Sp.And(Sh.Stays(ks, m1, m2), Sp.Le(top, Nat.add(Sp.Tree.words(xs), base)))))))))

def two.scans(+own9: Gv9.Low, +k: Nat, +start: Nat, +lim: Nat, +b: Nat, +t: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +f0: List<&2, Nt.Fun>, +ys: Me0.Spots(), +rest: Me0.Spots(), +old: Me0.Spots(), +ks: Me0.Spots(), +xs: Sp.Tree, +fl: Nt.Wd, +m1: Me0.Words(),
  one: Al0.All(own9, Lk.Env{start, lim, full, end, next, g, f0, end}, M.Zone.of(b, t, ys, old, xs, fl, m1), k, m1), two: Al0.All(own9, Lk.Env{start, lim, full, end, next, g, f0, end}, M.Zone.of(b, t, ys, Kp.app(rest, ks), xs, fl, m1), k, m1),
  wide: {Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.scan()}, [Nt.Wd.adr{t}], Lm.St(m1, M.Regs.major(start, lim, b, t, Nat.add(Sp.Tree.count(xs), t), full, end, next), g, us), fs) ==
    R.Res.wide(Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.scan()}, [Nt.Wd.adr{t}], Hp.State.of(m1, M.Regs.major(start, lim, b, t, Nat.add(Sp.Tree.count(xs), t), full, end, next), g), f0), us) : Nt.Res}) ->
  Scanned(own9, k, start, lim, b, t, full, end, next, g, us, fs, ys, old, ks, xs, fl, m1):
  (+m2, (+top, (+ns, (+zs, (+run1, (new, le)))))) = one
  (+m3, (+top3, (_, (_, (+run2, (new2, _)))))) = two
  (_, (_, (_, (_, (_, (_, (_, (keep, _)))))))) = new2
  +n = Sp.Tree.count(xs)
  +s0 = Hp.State.of(m1, M.Regs.major(start, lim, b, t, Nat.add(n, t), full, end, next), g)
  +r0 = {Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.scan()}, [Nt.Wd.adr{t}], s0, f0) : Nt.Res}
  +r2 = {Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(m2, M.Regs.major(start, lim, b, t, top, full, end, next), g)} : Nt.Res}
  +r3 = {Nt.Res.ret{Nt.Wd.num{0n}, Hp.State.of(m3, M.Regs.major(start, lim, b, t, top3, full, end, next), g)} : Nt.Res}
  +em = {Equal.cong(Nt.Res, Me0.Words(), r => Me0.Res.mem(r), r3, r2, Equal.trans(Nt.Res, r3, r0, r2, Equal.sym(Nt.Res, r0, r3, run2), run1)) : {m3 == m2 : Me0.Words()}}
  (m2, (top, (ns, (zs, (Equal.trans(Nt.Res, Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.scan()}, [Nt.Wd.adr{t}], Lm.St(m1, M.Regs.major(start, lim, b, t, Nat.add(n, t), full, end, next), g, us), fs), R.Res.wide(r0, us), R.Res.wide(r2, us), wide, Equal.cong(Nt.Res, Nt.Res, r => R.Res.wide(r, us), r0, r2, run1)),
    (new, ((%em : Sh.Stays(ks, m1, _); Me0.keeps.last(rest, ks, m1, m3, keep)), le)))))))

def one.scan(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +b: Nat, +t: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +f0: List<&2, Nt.Fun>, +old: Sp.Funs.in(Rt.Runtime.funs.of(y), f0), +ys: Me0.Spots(), +rest: Me0.Spots(), +ps: Me0.Spots(), +xs: Sp.Tree, +fl: Nt.Wd, +m1: Me0.Words(),
  +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +o: Nat, +hi: Nat, +fo: Sp.Le(Gv9.Lo(own9), o), +ob: Sp.Le(o, b), +bt: Sp.Le(b, t), +eh: Sp.Le(end, hi), +fy: Sp.Spots.fit(ys, b, t), +shut: Yo.Shut(rest, o, b), +out: Me0.Outside(ps, o, hi), +cp: Sh.Cells(ps),
  +see: Sh.Sees.list(xs, m1, ys, rest, ps, t), +f1: {Nt.Mem.get(m1, Nt.Flat.at()) == fl : Nt.Wd}, +he: Sp.Le(Nat.add(Mk.Size(ys), Nat.add(Sp.Tree.count(xs), t)), end), +fuel: Sp.Le(2n+Nat.add(t, Nat.add(Mk.Size(ys), Nat.add(Sp.Tree.count(xs), t))), Nat.add(k, t)), +of9: Me0.Outside(Gv9.Low.shut(own9), o, hi)) ->
  Al0.All(own9, Lk.Env{start, lim, full, end, next, g, f0, end}, M.Zone.of(b, t, ys, Kp.app(rest, ps), xs, fl, m1), k, m1):
  +n = Sp.Tree.count(xs)
  +ens = Nat.add(Mk.Size(ys), Nat.add(n, t))
  +te = K.le.trans(t, ens, end, K.le.trans(t, Nat.add(n, t), ens, L.le.up(n, t), L.le.up(Mk.Size(ys), Nat.add(n, t))), he)
  +fr = Me0.far.app(rest, ps, b, t, t, ens, Sm.far.of(rest, b, t, t, ens, Yo.shut.out(rest, o, b, b, t, t, shut, K.le.refl(b), bt)), Me0.outside.far(ps, o, hi, b, t, t, ens, out, ob, K.le.trans(o, b, t, ob, bt), K.le.trans(t, end, hi, te, eh), K.le.trans(ens, end, hi, he, eh)))
  Al0.scan.all(own9, k, Lk.Env{start, lim, full, end, next, g, f0, end}, M.Zone.of(b, t, ys, Kp.app(rest, ps), xs, fl, m1), m1, (pg, (c, (Fu.scan(y, f0, old), (Fu.move(y, f0, old), (Fu.copy(y, f0, old), Fu.follow(y, f0, old)))))),
    ((K.le.trans(Gv9.Lo(own9), o, b, fo, ob), Gv9.two(own9, b, K.le.trans(Gv9.Lo(own9), o, b, fo, ob))), (fy, ((K.le.refl(t), fr), L.le.up(n, t)))), ((Lws.refl(m1, 2n, {==}), {==}), ({==}, (Sh.sees.gc(xs, m1, ys, rest, ps, cp, Sp.At.list{t}, see), K.le.refl(ens)))), (he, fuel), Me0.outside.far(Gv9.Low.shut(own9), o, hi, b, t, t, ens, of9, ob, K.le.trans(o, b, t, ob, bt), K.le.trans(t, end, hi, te, eh), K.le.trans(ens, end, hi, he, eh)))

def Slid(+own9: Gv9.Low, +k: Nat, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +b: Nat, +t: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +ns: Me0.Spots(), +rest: Me0.Spots(), +js: Me0.Spots(), +ks: Me0.Spots(), +xs: Sp.Tree, +zs: Sp.Tree, +fl: Nt.Wd, +m2: Me0.Words()) -> Data:
  Hp.Ex(Me0.Words(), m3 => Sp.And({Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.slide()}, [Nt.Wd.adr{t}, Nt.Wd.adr{M.Dest(z, b, o)}], Lm.St(m2, M.Regs.major(start, lim, b, t, top, full, end, next), g, us), fs) ==
    Nt.Res.ret{Nt.Wd.num{0n}, Lm.St(m3, M.Regs.major(start, lim, b, t, top, full, end, next), g, us)} : Nt.Res}, M.Slid.is(z, o, b, t, ns, rest, js, ks, xs, zs, fl, m2, m3)))

def slid(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +b: Nat, +t: Nat, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +ns: Me0.Spots(), +rest: Me0.Spots(), +js: Me0.Spots(), +ks: Me0.Spots(), +xs: Sp.Tree, +zs: Sp.Tree, +fl: Nt.Wd, +m2: Me0.Words(), +q: R.Places, +placed: R.Placed(us, q),
  +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.slide()}) == Some{Ls.Slide.fun()} : Maybe<&2, Nt.Fun>}, +pg: {end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +c: Ft.Cap(Sp.Pages.most(), end), +o2: Nat, +hi: Nat, +fd: Sp.Le(Gv9.Lo(own9), M.Dest(z, b, o)), +od: Sp.Le(o, M.Dest(z, b, o)), +dt: Sp.Le(M.Dest(z, b, o), t), +te: Sp.Le(top, end), +eh: Sp.Le(end, hi),
  +base: Nat, +tb: Sp.Le(t, base), +fit: Sp.Spots.fit(ns, base, top), +shut: Yo.Shut(rest, o2, M.Dest(z, b, o)), +out: Me0.Outside(ks, o, hi), +sj: Sh.Sub(js, ks), +hx: Sp.Holds.list(xs, m2, ns, Kp.app(rest, js), t), +hz: Sp.Holds.list(zs, m2, ns, Kp.app(rest, js), t), +sum: {Nat.add(Sp.Tree.count(zs), t) == top : Nat}, +nz: Sp.Le(Sp.Tree.count(xs), Sp.Tree.count(zs)),
  +f2: {Nt.Mem.get(m2, Nt.Flat.at()) == fl : Nt.Wd}, +fuel: Sp.Le(1n+Sp.Tree.count(zs), k), +sk9: Gv9.Kin(Gv9.Low.shut(own9), ks, 0n, 0n, 0n, o)) -> Slid(own9, k, start, lim, o, z, b, t, top, full, end, next, g, us, fs, ns, rest, js, ks, xs, zs, fl, m2):
  +d = M.Dest(z, b, o)
  +x = Nat.sub(t, d)
  +cz = Sp.Tree.count(zs)
  +m3 = Dl.Slid(cz, x, d, t, top, m2)
  +tt = K.le.trans(t, base, top, tb, Wr.fit.le(ns, base, top, fit))
  +ft = Lw.fit.down(ns, t, base, top, tb, fit)
  +fk = Me0.outside.far(ks, o, hi, d, top, d, top, out, od, od, K.le.trans(top, end, hi, te, eh), K.le.trans(top, end, hi, te, eh))
  +fj = Me0.outside.far(js, o, hi, d, top, d, top, Me0.outside.sub(js, ks, o, hi, out, sj), od, od, K.le.trans(top, end, hi, te, eh), K.le.trans(top, end, hi, te, eh))
  +fr = Me0.far.app(rest, js, d, top, d, top, Sm.far.of(rest, d, top, d, top, Yo.shut.out(rest, o2, d, d, top, d, shut, K.le.refl(d), K.le.refl(d))), fj)
  +ex = Equal.trans(Nat, Nat.add(x, d), Nat.add(d, x), t, K.add.comm(x, d), K.le.sub(d, t, dt))
  (m3, (Ls0.slide.lane(own9, k, cz, x, t, d, m2, start, lim, Nt.Wd.adr{b}, t, top, full, end, next, g, y, q, us, placed, fs, found, end, pg, c, fd, te, dt, {==}, Sl.sub.le(t, d, dt), K.le.trans(t, top, end, tt, te), tt, sum, fuel,
      Dl.slides.of(zs, x, d, t, top, m2, ns, Kp.app(rest, js), Gv9.four(own9, d, fd), dt, ft, fr, hz), K.le.trans(1n, d, t, K.le.trans(1n, 2n, d, {==}, Gv9.two(own9, d, fd)), dt),
      Gv9.lane.out(own9, ks, 0n, 0n, 0n, o, hi, d, Nat.sub(top, d), out, sk9, od, (%Equal.sym(Nat, Nat.add(Nat.sub(top, d), d), top, Al0.span(d, top, K.le.trans(d, t, top, dt, tt))) : Sp.Le(_, hi); K.le.trans(top, end, hi, te, eh)))),
    (M.flat.low(m2, Ls.Shift.words(x, t, top, Hp.Mem.words(cz, m2, t)), d, fl, Gv9.two(own9, d, fd), f2),
      (Dl.slid.list(xs, zs, x, d, t, top, m2, ns, Kp.app(rest, js), Gv9.four(own9, d, fd), ex, ft, fr, hz, sum, hx, nz), (Dl.slid.list(zs, zs, x, d, t, top, m2, ns, Kp.app(rest, js), Gv9.four(own9, d, fd), ex, ft, fr, hz, sum, hz, K.le.refl(cz)),
        (Me0.keeps.all(ks, m2, m3, Dl.slid.keeps(cz, x, d, t, top, m2, ks, Gv9.four(own9, d, fd), dt, sum, fk)), Dl.slid.went(xs, zs, x, d, t, top, m2, ns, Kp.app(rest, js), Gv9.four(own9, d, fd), ex, ft, fr, hz, sum, hx, nz)))))))

def scan.wrap(+own9: Gv9.Low, +f: Bool, +k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +was: Lm.Was, +fs: List<&2, Nt.Fun>, +r: Nat, +n: Nat, +a: Nat, +t: Nat, +b: Nat, +w5: Nt.Wd, +w6: Nt.Wd, +m1: Me0.Words(), +start: Nat, +lim: Nat, +d: Nat, +to: Nt.Wd, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +us: Me0.Words(), +vs: Me0.Words(), +xs: Sp.Tree,
  +c: Ft.Cap(Sp.Pages.most(), end), +nt: Sp.Le(Nat.add(n, t), end), +m2: Me0.Words(), +top: Nat, +m3: Me0.Words(),
  +run1: {Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.scan()}, [Nt.Wd.adr{t}], Lm.St(m1, M.Regs.major(start, lim, b, t, Nat.add(n, t), full, end, next), g, M.With.gaps(us)), fs) == Nt.Res.ret{Nt.Wd.num{0n}, Lm.St(m2, M.Regs.major(start, lim, b, t, top, full, end, next), g, M.With.gaps(us))} : Nt.Res},
  +ed: {M.Dest.exp(M.With.gaps(us), b) == Some{Nt.Wd.adr{d}} : Maybe<&2, Nt.Wd>}, +run2: {Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.slide()}, [Nt.Wd.adr{t}, Nt.Wd.adr{d}], Lm.St(m2, M.Regs.major(start, lim, b, t, top, full, end, next), g, M.With.gaps(us)), fs) == Nt.Res.ret{Nt.Wd.num{0n}, Lm.St(m3, M.Regs.major(start, lim, b, t, top, full, end, next), g, M.With.gaps(us))} : Nt.Res},
  low: M0.Ends(own9, f, y, q, lq, fl, dn, ks, was, g, xs, a, vs, M.Code.low(y), k, [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}, Nt.Wd.adr{t}, Nt.Wd.adr{b}, w5, w6, Nt.Wd.num{0n}, Nt.Wd.num{0n}], Lm.St(m3, M.Regs.major(start, lim, b, t, top, full, end, next), g, M.With.gaps(us)), fs)) ->
  M0.Ends(own9, f, y, q, lq, fl, dn, ks, was, g, xs, a, vs, M.Code.scan(y), k, [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}, Nt.Wd.adr{t}, Nt.Wd.adr{b}, w5, w6], Lm.St(m1, Sp.Regs{start, lim, Nt.Wd.adr{b}, to, t, full, end, next}, g, us), fs):
  (+e, (rest, got)) = low
  (e, ((Nt.Wd.adr{Nat.add(n, t)}, (O.plus(t, n, Ft.below(Nat.add(n, t), end, c, nt)), (Nt.Wd.adr{t}, ({==}, (Nt.Wd.num{0n}, ({==},
    ([Nt.Wd.adr{t}], (Nt.Wd.num{0n}, (Lm.St(m2, M.Regs.major(start, lim, b, t, top, full, end, next), g, M.With.gaps(us)), ({==}, (run1,
      ([Nt.Wd.adr{t}, Nt.Wd.adr{d}], (Nt.Wd.num{0n}, (Lm.St(m3, M.Regs.major(start, lim, b, t, top, full, end, next), g, M.With.gaps(us)), (Me0.slide.args(M.With.gaps(us), b, d, t, ed), (run2, rest)))))))))))))))), got))

def Here(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +lq: Sp.Lim, +dn: Bool, +ks: Me0.Spots(), +us: Me0.Words(), +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +b: Nat, +t: Nat, +full: Nat, +end: Nat, +hi: Nat, +ys: Me0.Spots(), +rest: Me0.Spots()) -> Data:
  +q2 = {R.Places{start, lim, M.Olds(z, b, o)} : R.Places}
  Sp.And(R.Placed(us, R.Places{start, lim, o}), Sp.And(Sp.And(Lm.Alone(lq, y, q2), M.Slides(us, z)), Sp.And(Lm.Places.fine(y, q2, end), Sp.And({end == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Sp.And(En.Engine(g), Sp.And(Rm.Enough(g, k),
    Sp.And(Sp.And(Sp.And(Sp.Le(Gv9.Lo(own9), o), Sp.Le(Gv9.Lo(own9), M.Olds(z, b, o))), Sp.And(Sp.Le(o, M.Dest(z, b, o)), Sp.Le(M.Dest(z, b, o), t))), Sp.And(Sp.And(Sp.Le(o, b), Sp.Le(b, t)), Sp.And(Sp.And(Yo.Shut(rest, o, b), Yo.Shut(rest, M.Olds(z, b, o), M.Dest(z, b, o))),
      Sp.And(Sp.Spots.fit(ys, b, t), Sp.And(M.Fresh(dn, M.Olds(z, b, o), M.Dest(z, b, o)), Sp.And(Sp.Le(Nat.add(Mk.Size(ys), Nat.add(Sp.Tree.count(xs), t)), end),
        Sp.And(Sp.And(M.Counted(lq, y, ys, Sp.Tree.count(xs), b, o, z, t), Sp.And(Re.Bound(y, lq, g, full), Mj.Later(y, lq, b, a, t, end))), Sp.And(Sp.And(Me0.Outside(ks, o, hi), Sp.Le(end, hi)), Sp.And(Sh.Cells(ks), Sh.High(ks))))))))))))))))

def go.slid(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +was: Lm.Was, +f0: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat, +fx: Me0.Fixed(y, lq, f0, fs, xs, a), +us: Me0.Words(), +g: Hp.Eng, +b: Nat, +t: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +hi: Nat, +ys: Me0.Spots(), +rest: Me0.Spots(), +here: Here(own9, k, y, start, lim, o, z, lq, dn, ks, us, g, xs, a, b, t, full, end, hi, ys, rest), +r: Nat, +to: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +sp: Sp.Le(Rt.Layout.pages(y), Hp.Eng.pages(g)), +m1: Me0.Words(), +js: Me0.Spots(), +ro: Me0.Roots(ks, was, m1, xs, t, fl, ys, rest, js), +m2: Me0.Words(), +top: Nat, +ns: Me0.Spots(), +zs: Sp.Tree,
  +run1: {Sp0.Fn.run(own9, 1n+k, Nt.Fn.rt{Rt.Rt.scan()}, [Nt.Wd.adr{t}], Lm.St(m1, M.Regs.major(start, lim, b, t, Nat.add(Sp.Tree.count(xs), t), full, end, next), g, M.With.gaps(us)), fs) == Nt.Res.ret{Nt.Wd.num{0n}, Lm.St(m2, M.Regs.major(start, lim, b, t, top, full, end, next), g, M.With.gaps(us))} : Nt.Res},
  +new: Dn.Heap.new(M.Zone.of(b, t, ys, Kp.app(rest, js), xs, fl, m1), m2, top, ns, zs), +sm: Sh.Stays(ks, m1, m2),
  sl: Slid(own9, 1n+k, start, lim, o, z, b, t, top, full, end, next, g, M.With.gaps(us), fs, ns, rest, js, ks, xs, zs, fl, m2)) ->
  M0.Ends(own9, M.Near(y, a, t, M.Dest(z, b, o)), y, R.Places{start, lim, M.Olds(z, b, o)}, lq, fl, dn, ks, was, g, xs, a, M.With.old(M.With.gaps(us), M.Olds(z, b, o)), M.Code.scan(y), 1n+k, [Nt.Wd.adr{r}, Nt.Wd.num{Sp.Tree.count(xs)}, Nt.Wd.num{a}, Nt.Wd.adr{t}, Nt.Wd.adr{b}, w5, w6],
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
  +bf = M0.after.slide(own9, y, start, lim, o, z, lq, fl, dn, ks, was, m1, u1, g, xs, a, asks, few, b, t, full, end, next, ys, rest, js, (pl1, (al, (pf, (pg, (ok, ((fo2, dt), (shut2, (jj, ((hk, st), (fr, (he, (co, (bd, lt))))))))))))), m2, top, ns, zs, new, sm, m3, si)
  +placed2 = {M.placed.old(u1, start, lim, o, o2, pl1) : R.Placed(vs, q2)}
  +rs = M.Low.rest(y, z, b, o, u, full, end, next)
  +rm = Lm0.room.run(own9, k, y, fine, q2, lq, fl, dn, ks, was, fs, Me0.found.room(y, fs, new0), d, a, ask, m3, rs, g, vs, M.Own(z, o, b, t, ns, rest), xs, bf, Me0.spare.end(y, fine, end, g, pg, sp), Mj.steps.max(g, k, enough),
    Lm0.ensures.of(own9, y, lq, k, vs, f0, fs, Fu.ensure(y, f0, old), Mj.fine.grow(y, fine), +e => +mm => +rr => +gg => lane.run(own9, 8n, k, [Nt.Wd.adr{e}], mm, rr, gg, vs, q2, placed2, y, f0, fs, (old, new0), {==})), Mm.le.or(Nat.add(a, start), lim))
  scan.wrap(own9, M.Near(y, a, t, M.Dest(z, b, o)), 1n+k, y, q2, lq, fl, dn, ks, was, fs, r, n, a, t, b, w5, w6, m1, start, lim, d, to, full, end, next, g, us, vs, xs, c, K.le.trans(Nat.add(n, t), top, end, ntop, te), m2, top, m3, run1, M.dest.exp(u1, z, b, o, Me0.old.get(u1, start, lim, o, pl1), ez1), run2,
    M0.ends.map(own9, Lm.Short(y, q2, a, rs), M.Near(y, a, t, M.Dest(z, b, o)), y, q2, lq, fl, dn, ks, was, g, xs, a, vs, M.Code.low(y), 1n+k, [Nt.Wd.adr{r}, Nt.Wd.num{n}, Nt.Wd.num{a}, Nt.Wd.adr{t}, Nt.Wd.adr{b}, w5, w6, Nt.Wd.num{0n}, Nt.Wd.num{0n}], Lm.St(m3, M.Regs.major(start, lim, b, t, top, full, end, next), g, u1), fs, x => M.near.of(y, a, t, d, u, end, (%Equal.sym(Nat, Nat.add(u, t), top, eu) : Sp.Le(_, end); te), x),
      M0.major.low(own9, 1n+k, y, start, lim, o, z, lq, fl, dn, ks, was, fs, r, n, a, t, b, w5, w6, Nt.Wd.num{0n}, Nt.Wd.num{0n}, m3, top, full, end, next, g, u1, xs, c, Mj.fine.slack(y, fine), tt, te, ud, od2, Me0.old.get(u1, start, lim, o, pl1), ez1, rm)))

def go.scanned(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +was: Lm.Was, +f0: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat, +fx: Me0.Fixed(y, lq, f0, fs, xs, a), +us: Me0.Words(), +g: Hp.Eng, +b: Nat, +t: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +hi: Nat, +ys: Me0.Spots(), +rest: Me0.Spots(), +here: Here(own9, k, y, start, lim, o, z, lq, dn, ks, us, g, xs, a, b, t, full, end, hi, ys, rest), +r: Nat, +to: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +sp: Sp.Le(Rt.Layout.pages(y), Hp.Eng.pages(g)), +m1: Me0.Words(), +js: Me0.Spots(), +ro: Me0.Roots(ks, was, m1, xs, t, fl, ys, rest, js),
  sc: Scanned(own9, 1n+k, start, lim, b, t, full, end, next, g, M.With.gaps(us), fs, ys, Kp.app(rest, js), ks, xs, fl, m1), +sk9: Gv9.Kin(Gv9.Low.shut(own9), ks, 0n, 0n, 0n, o)) ->
  M0.Ends(own9, M.Near(y, a, t, M.Dest(z, b, o)), y, R.Places{start, lim, M.Olds(z, b, o)}, lq, fl, dn, ks, was, g, xs, a, M.With.old(M.With.gaps(us), M.Olds(z, b, o)), M.Code.scan(y), 1n+k, [Nt.Wd.adr{r}, Nt.Wd.num{Sp.Tree.count(xs)}, Nt.Wd.num{a}, Nt.Wd.adr{t}, Nt.Wd.adr{b}, w5, w6],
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
  +bx = Me0.before.slide(xs, m1, m2, ns, rest, js, ks, o, b, t, base, top, Gv9.four(own9, o, fo), ob, bb, fit, shut, cj, cl, sj, hk, sm, hx)
  +bz = Me0.before.slide(zs, m1, m2, ns, rest, js, ks, o, b, t, base, top, Gv9.four(own9, o, fo), ob, bb, fit, shut, cj, cl, sj, hk, sm, hz)
  go.slid(own9, k, y, start, lim, o, z, lq, fl, dn, ks, was, f0, fs, xs, a, fx, us, g, b, t, full, end, next, hi, ys, rest, here, r, to, w5, w6, sp, m1, js, ro, m2, top, ns, zs, run1, (f2, (hx, (hz, (fit, (sum, (tens, more)))))), sm,
    slid(own9, 1n+k, y, start, lim, o, z, b, t, top, full, end, next, g, M.With.gaps(us), fs, ns, rest, js, ks, xs, zs, fl, m2, R.Places{start, lim, o}, M.placed.gaps(us, R.Places{start, lim, o}, placed), Me0.found.slide(y, fs, new0), pg, c, M.Olds(z, b, o), hi, K.le.trans(Gv9.Lo(own9), o, M.Dest(z, b, o), fo, od), od, dt, te, eh,
      base, tb, fit, shut2, out, sj, bx, bz, sum, nz, Equal.trans(Nt.Wd, Nt.Mem.get(m2, Nt.Flat.at()), Nt.Mem.get(m1, Nt.Flat.at()), fl, Lws.flat(m2, Lws.Low{m1, 2n}, f2), f1), Me0.enough.words(g, k, cz, end, ok, pg, enough, cze), sk9))

def go.roots(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +start: Nat, +lim: Nat, +o: Nat, +z: Nat, +lq: Sp.Lim, +fl: Nt.Wd, +dn: Bool, +ks: Me0.Spots(), +was: Lm.Was, +f0: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, +xs: Sp.Tree, +a: Nat, +fx: Me0.Fixed(y, lq, f0, fs, xs, a), +us: Me0.Words(), +g: Hp.Eng, +b: Nat, +t: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +hi: Nat, +ys: Me0.Spots(), +rest: Me0.Spots(), +here: Here(own9, k, y, start, lim, o, z, lq, dn, ks, us, g, xs, a, b, t, full, end, hi, ys, rest), +r: Nat, +to: Nt.Wd, +w5: Nt.Wd, +w6: Nt.Wd, +sp: Sp.Le(Rt.Layout.pages(y), Hp.Eng.pages(g)), +m1: Me0.Words(), +js: Me0.Spots(), +ro: Me0.Roots(ks, was, m1, xs, t, fl, ys, rest, js), +sk9: Gv9.Kin(Gv9.Low.shut(own9), ks, 0n, 0n, 0n, o)) ->
  M0.Ends(own9, M.Near(y, a, t, M.Dest(z, b, o)), y, R.Places{start, lim, M.Olds(z, b, o)}, lq, fl, dn, ks, was, g, xs, a, M.With.old(M.With.gaps(us), M.Olds(z, b, o)), M.Code.scan(y), 1n+k, [Nt.Wd.adr{r}, Nt.Wd.num{Sp.Tree.count(xs)}, Nt.Wd.num{a}, Nt.Wd.adr{t}, Nt.Wd.adr{b}, w5, w6],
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
  go.scanned(own9, k, y, start, lim, o, z, lq, fl, dn, ks, was, f0, fs, xs, a, fx, us, g, b, t, full, end, next, hi, ys, rest, here, r, to, w5, w6, sp, m1, js, ro,
    two.scans(own9, 1n+k, start, lim, b, t, full, end, next, g, u1, fs, f0, ys, rest, Kp.app(rest, js), ks, xs, fl, m1,
      one.scan(own9, 1n+k, y, start, lim, b, t, full, end, next, g, f0, old, ys, rest, js, xs, fl, m1, pg, c, o, hi, fo, ob, bt, eh, fy, shut, Me0.outside.sub(js, ks, o, hi, out, sj), cj, see, f1, he, fuel, Gv9.outside.kin(Gv9.Low.shut(own9), ks, 0n, 0n, 0n, o, o, hi, K.le.refl(o), out, sk9)),
      one.scan(own9, 1n+k, y, start, lim, b, t, full, end, next, g, f0, old, ys, rest, ks, xs, fl, m1, pg, c, o, hi, fo, ob, bt, eh, fy, shut, out, ck, Sh.widen(xs, m1, ys, rest, js, ks, sj, Sp.At.list{t}, see), f1, he, fuel, Gv9.outside.kin(Gv9.Low.shut(own9), ks, 0n, 0n, 0n, o, o, hi, K.le.refl(o), out, sk9)),
      lane.run(own9, 11n, 1n+k, [Nt.Wd.adr{t}], m1, M.Regs.major(start, lim, b, t, Nat.add(n, t), full, end, next), g, u1, R.Places{start, lim, o}, M.placed.gaps(us, R.Places{start, lim, o}, placed), y, f0, fs, (old, new0), {==})), sk9)
