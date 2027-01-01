# lane_collected.bend, for an engine that may refuse. Made by handover/inside/told.py

import Base
import ../lane_collected.bend as Me0
import ./told_lane_collect.bend as C0
import ../arr_spec.bend as A
import ../lane_collect.bend as C
import ../lane_gather.bend as G
import ../gc_heap.bend as Hp
import ../lane_room.bend as Lm
import ../../../Native/impl.bend as Nt
import ../lane_regs.bend as R
import ../../impl.bend as Rt
import ../gc_spec.bend as Sp
import ../gc_tidy.bend as Ti
import ../gc_marks.bend as Mk
import ./told_lane_reserve.bend as Rv0
import ./told_gc_collect.bend as Cl0
import ../lane_reserve.bend as Rv
import ../lane_sweep.bend as Sw
import ../../../../Shared/proofs/kit.bend as K
import ../gc_reach.bend as Re
import ../gc_room.bend as Rm
import ../gc_reserve.bend as Rs
import ../gc_sim.bend as Sm
import ../gc_write.bend as Wr
import ../lane_hold.bend as H
import ../gc_lin.bend as L
import ../lane_code.bend as Lc
import ../../../Native/proofs/view.bend as Nv
import ../../lanes.bend as Rl
import ../lane_rooted.bend as Ro
import ./told_lane_gather.bend as G0
import ./told_gc_reach.bend as Re0
import ../gc_gather.bend as Ga
import ../gc_major.bend as Mj
import ../lane_major.bend as Mr
import ./told_lane_room.bend as Lm0
import ../gc_kept.bend as Ke
import ./told_lane_tidied.bend as Td0
import ../gc_collect.bend as Cl
import ../gc_ensure.bend as En
import ../gc_steps.bend as St
import ../gc_copy.bend as Cp
import ../gc_fits.bend as Ft
import ../lane_back.bend as Ba
import ../gc_back.bend as Bk
import ./told_lane_back.bend as Ba0
import ../lane_shown.bend as Sh
import ../gc_keep.bend as Kp

def Given(+k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +vs: Me0.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words()) -> Data:
  Sp.And(C.Asks(y, lq, fs, Sp.Tree.count(xs), x, a, zs), Sp.And(Me0.Lane(y, q, q2, lq, ks, us, vs, w, G.Most(g)), Sp.And(C0.State(y, lq, ks, w, x, m, r, g, new, old, ws, xs, zs), Sp.And(C.Arrays(m, g, xs, zs, ds), Ti.Much(g, k)))))

def Side(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words()) -> Data:
  Sp.And(C.Asks(y, lq, fs, Sp.Tree.count(xs), x, a, zs), Sp.And(C.Place(y, q, lq, ks, us, w, G.Most(g)), Sp.And(C0.Space(y, q, lq, ks, w, x, m, r, g, new, old, ws, xs, zs), Sp.And(Lm.Within(lq, Nat.add(Mk.Size(new), Mk.Size(old))), Sp.And(C.Arrays(m, g, xs, zs, ds), Ti.Much(g, k))))))

def reserve.of(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +side: Side(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws)) -> Rv0.Reserved(y, q, lq, 2n+k, Me0.Count(x, xs, zs), Me0.Told(m, w, x, xs, zs), r, g, us, new, old, fs):
  ((+fine, (+wide, ((+lnew, +found), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, _), (+al, ((_, (_, (+bo, _))), _))),
    ((+fit, (+pg, (+ok, (_, ((+grants, +bounds), _))))), (_, (_, +much))))) = side
  +n = Me0.Count(x, xs, zs)
  +m1 = Me0.Told(m, w, x, xs, zs)
  Rv0.reserved(k, y, fine, q, lq, al, us, placed, Rt.Runtime.funs.of(y), fs, (Sw.funs.self(y), lnew), n, Me0.few.le(lq, n, C.Kept.most(zs, x), few, Me0.count.kept(x, xs, zs, hn, hx)), m1, r, g, new, old, pg, ok, Ti.enough.much(g, k, much), Cl0.bound.of(y, lq, m, r, g, (grants, bounds)), bo,
    Me0.pre.fits(1n+k, y, fine, q, lq, al, us, placed, fs, Rv.found.reserve(y, fs, lnew, wide), n, m1, r, g, new, old, fit, bounds))

def placed.all(+k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +vs: Me0.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +given: Given(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +up: Me0.Given.up(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1), +or: Me0.Order(q, hp, top)) -> Me0.Placed.all(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h):
  ((+fine, (+wide, ((+lnew, +found), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, (+placed2, +e11)), (+al, ((+four, (+base, (+bo1, +bo2))), ((+ck, +hk), (+ak, +far))))),
    ((+pg, (+ok, (+sp, ((+grants, +bounds), (+marks, (+seez, +seex)))))), ((+flat, (+vx, +vz)), +much)))) = given
  ((+fn, (+ho, (+fo, (+te, +rt)))), (+pg1, (+gr, (+ee, +le)))) = up
  (+sh, +oa) = or
  ((four, ((base, bo1), (sh, (oa, (Me0.small.keep(x, xs, zs, hn, hx), K.le.trans(Nat.add(Sp.Tree.count(C.Keep(x, xs, zs)), Nat.add(Sp.Tree.count(xs), top)), end1, G.Most(h), Me0.roots.end(Nat.sub(hp, Lm.Start(q)), Sp.Tree.count(C.Keep(x, xs, zs)), Sp.Tree.count(xs), top, end1, le), Rm.end.most(h, end1, Re.engine.later(g, h, gr, ok), pg1))))))),
    (fn, (Wr.old.aged(Rs.Regs.from(r), Rs.Regs.to(r), old, Lm.Old(q), top, fo), (ak, (%Equal.sym(Nat, G.Most(h), G.Most(g), Me0.most.eq(g, h, gr)) : Hp.Ex(Nat, e => Sm.Spots.far(ks, Lm.Start(q), e, Lm.Old(q), _)); far)))))

def rooted.all(+k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +vs: Me0.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +given: Given(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +hp: Nat, +top: Nat, +h: Hp.Eng, +all: Me0.Placed.all(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h)) -> Me0.Rooted.all(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top):
  ((+fine, (+wide, ((+lnew, +found), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, (+placed2, +e11)), (+al, ((+four, (+base, (+bo1, +bo2))), ((+ck, +hk), (+ak, +far))))),
    ((+pg, (+ok, (+sp, ((+grants, +bounds), (+marks, (+seez, +seex)))))), ((+flat, (+vx, +vz)), +much)))) = given
  (+nums, +cells) = all
  (_, (_, ((+sa, _), (_, (+js, _))))) = nums
  +n = Sp.Tree.count(xs)
  +j = Sp.Tree.count(C.Keep(x, xs, zs))
  +len = {Ro.all.count(xs, m, new, old, ks, ws, seex) : {Nv.Wds.length(ws) == n : Nat}}
  +m2 = Me0.Filled(m, w, x, xs, zs, ws, top)
  +bt = {K.le.trans(Nat.add(Rl.Watch.back(), w), Lm.Start(q), top, base, sa) : Sp.Le(Nat.add(Rl.Watch.back(), w), top)}
  +wt = {K.le.trans(w, Nat.add(Rl.Watch.back(), w), top, L.le.up(Rl.Watch.back(), w), bt) : Sp.Le(w, top)}
  +je = {K.le.trans(Nat.add(j, 1n+w), Nat.add(959n, w), top, Ro.watch.end(w, j, Lm.Start(q), js, base), K.le.trans(Nat.add(959n, w), Nat.add(Rl.Watch.back(), w), top, L.le.up(1n, Nat.add(959n, w)), bt)) : Sp.Le(Nat.add(j, 1n+w), top)}
  +same = {Ro.rooted.same(new, old, ks, ws, n, len, m, w, j, top, Lm.Start(q), hp, Lm.Old(q), Sp.Wd.place(Rs.Regs.from(r)), G.Most(h), nums, cells) : H.Same(new, old, ks, m, m2)}
  +e1 = {Ro.rooted.ws(ws, n, len, m, w, j, top) : {Hp.Mem.words(n, m2, top) == ws : Me0.Words()}}
  +e2 = {Ro.rooted.zs(ws, n, m, w, j, top, je) : {Hp.Mem.words(j, m2, Nat.add(n, top)) == Hp.Mem.words(j, m, 1n+w) : Me0.Words()}}
  +two = {K.le.trans(2n, 4n, w, {==}, four) : Sp.Le(2n, w)}
  (same, (Ro.rooted.marks(ws, n, m, w, Sp.Tree.count(zs), x, j, top, bt, marks), ((e1, e2), (Ro.rooted.sees(new, old, ks, ws, m, m2, w, top, xs, C.Keep(x, xs, zs), same, e1, e2, seex, Ro.take.sees(Lc.Keep(x, n, Sp.Tree.count(zs)), zs, m, new, old, ks, 1n+w, seez)),
    Me0.filled.flat(m, w, ws, n, j, top, K.le.trans(2n, w, top, two, wt), two)))))

def before.of(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +side: Side(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +up: Me0.Given.up(k, y, q, q, lq, ks, us, us, Lm.Nothing(), fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1), +ap: Me0.Apart.order(q, hp), +ro: Me0.Rooted.all(k, y, q, q, lq, ks, us, us, Lm.Nothing(), fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top), +c: Nat) ->
  G0.Before(k, y, q, lq, Nt.Mem.get(m, Nt.Flat.at()), False{}, C.Marked(ks, w), Me0.Roots(x, xs, zs), top, Me0.Filled(m, w, x, xs, zs, ws, top), Rs.Regs.full(r), Sp.Wd.place(Rs.Regs.from(r)), c, hp, Rs.Regs.full(r), end1, h, new, old):
  ((+fine, _), ((_, (_, ((+four, (+base, (+bo, _))), (_, (_, +far))))), ((_, (_, (+ok, (_, ((+grants, +bounds), _))))), (+within, (_, +much))))) = side
  ((+fn, (+ho, (+fo, (+te, +rt)))), (+pg1, (+gr, (+ee, +le)))) = up
  (+so, +hpo) = ap
  (_, (_, (_, (+sees, +fl)))) = ro
  +st = Lm.Start(q)
  +o = Lm.Old(q)
  +full = Rs.Regs.full(r)
  +end = Sp.Regs.end(r)
  +sl = Nat.add(Rt.Layout.spare(y), Lm.Lim(q))
  +sh = {Wr.fit.le(new, st, hp, fn) : Sp.Le(st, hp)}
  +oa = {Wr.old.le(Rs.Regs.from(r), Rs.Regs.to(r), old, o, top, fo) : Sp.Le(o, top)}
  +oe = {K.le.trans(o, top, end1, oa, K.le.trans(top, end, end1, te, ee)) : Sp.Le(o, end1)}
  +used = Nat.sub(hp, st)
  +max = {Me0.most.eq(g, h, gr) : {G.Most(h) == G.Most(g) : Nat}}
  ((pg1, (Re.engine.later(g, h, gr, ok), (Mj.enough.later(g, h, k, gr, Ti.enough.much(g, k, much)), ((K.le.trans(st, hp, sl, sh, ho), K.le.trans(st, o, end1, so, oe)), (K.le.trans(Rt.Layout.spare(y), sl, end1, K.le.add(Rt.Layout.spare(y), Lm.Lim(q)), K.le.trans(sl, o, end1, bo, oe)),
      Re0.bound.later(y, lq, g, h, full, gr, Cl0.bound.of(y, lq, m, r, g, (grants, bounds)))))))),
    ((K.le.trans(4n, w, st, four, K.le.trans(w, Nat.add(Rl.Watch.back(), w), st, L.le.up(Rl.Watch.back(), w), base)), (fn, (Wr.old.aged(Rs.Regs.from(r), Rs.Regs.to(r), old, o, top, fo), hpo))),
      (Me0.before.end(used, Sp.Tree.count(Me0.Roots(x, xs, zs)), Me0.Count(x, xs, zs), top, end1, Me0.roots.count(x, xs, zs), le), ((Ga.rooted.later(y, lq, used, top, full, end, end1, rt, ee), within), (K.le.refl(full), (sees, (fl, (Unit{},
        (%Equal.sym(Nat, G.Most(h), G.Most(g), max) : Sm.Spots.far(C.Marked(ks, w), st, hp, o, _); Me0.marked.far(ks, w, st, hp, o, G.Most(g), so, Me0.base.marks(w, st, base), Me0.far.hi(ks, st, sl, hp, o, G.Most(g), ho, far)))))))))))

def known.of(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +side: Side(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws)) -> G.Known(y, q, lq, fs, Mr.Major.fun(y), us, C.Marked(ks, w), Me0.Roots(x, xs, zs), a):
  ((+fine, (_, ((+lnew, _), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, (+e6, (_, +ez))), (+al, ((+four, _), ((+ck, +hk), _)))), _)) = side
  +n = Sp.Tree.count(Me0.Roots(x, xs, zs))
  (fine, (lnew, ((Me0.few.le(lq, n, C.Kept.most(zs, x), few, (%Equal.sym(Nat, n, Me0.Count(x, xs, zs), Me0.roots.count(x, xs, zs)) : Sp.Le(_, C.Kept.most(zs, x)); Me0.count.kept(x, xs, zs, hn, hx))), (asked, ask)), (placed, (e6, ((al, ez), (ck, (four, (K.le.trans(4n, w, Nat.add(959n, w), four, L.le.up(959n, w)), hk)))))))))

def Tidied(+y: Rt.Layout, +q2: R.Places, +lq: Sp.Lim, +max: Nat, +ds: List<&2, A.Blk>, +ks: Me0.Spots(), +us: Me0.Words(), +vs: Me0.Words(), +ex: Lm.Aim, +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +m: Me0.Words(), +r: Nat, +res: Nt.Res) -> Data:
  Hp.Ex(Rm.Got, e => Hp.Ex(Me0.Words(), hs => Hp.Ex(Nt.Wd, f => Hp.Ex(Sp.Tree, ys => Sp.And({res == R.Res.wide(Rm.Got.res(e), hs) : Nt.Res}, Sp.And(Lm0.Got.is(y, q2, lq, f, False{}, ks, Lm.Was{m, r, 0n}, g, ys, a, e), Sp.And(Ke.Flat.kept(f, max, ds, xs, ys), Me0.Then(ex, Lm.Was{m, r, 0n}, e, us, vs, hs))))))))

def tidied.kept(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +max: Nat, +ds: List<&2, A.Blk>, +ks: Me0.Spots(), +us: Me0.Words(), +g: Hp.Eng, +xs: Sp.Tree, +a: Nat, +m: Me0.Words(), +r: Nat, +res: Nt.Res, h: Td0.Kept(y, q, lq, max, ds, ks, us, g, xs, a, m, r, res)) -> Tidied(y, q, lq, max, ds, ks, us, us, Lm.Nothing(), g, xs, a, m, r, res):
  (+e, (+f, (+ys, (run, (got, kept))))) = h
  (e, (us, (f, (ys, (run, (got, (kept, Me0.then.refl(Lm.Was{m, r, 0n}, e, us))))))))

def Tidied.up(+k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +vs: Me0.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat) -> Data:
  +r1 = Me0.Regs.up(q, hp, top, Me0.Count(x, xs, zs), r, end1)
  +m2 = Me0.Filled(m, w, x, xs, zs, ws, top)
  Sp.And(Sp.And(Hp.Spots.same(Lm.Aim.ps(ex), m, m2), Lm.Off(ex, w, Rl.Watch.back())), Tidied(y, q2, lq, Hp.Eng.max(h), ds, C.Marked(ks, w), us, vs, ex, h, Me0.Roots(x, xs, zs), a, m2, top, Sp.Fn.run(4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Lc.Tidy.words(top, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), a, Rs.Regs.full(r1)), Lm.St(m2, r1, h, us), fs)))

def tidied.as(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +hp0: Nat, +lim0: Nat, +from: Nt.Wd, +to: Nt.Wd, +top0: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +fo: Sp.Regs.aged(from, to, old, Lm.Old(q), top),
  h1: Td0.Tidied(4n+k, y, q, lq, ds, C.Marked(ks, w), fs, us, Me0.Roots(x, xs, zs), a, top, full, Me0.Filled(m, w, x, xs, zs, ws, top), G.Gather.regs(q, Sp.Wd.place(from), Sp.Wd.place(to), hp, Nat.add(Sp.Tree.count(Me0.Roots(x, xs, zs)), top), full, end1, next), h)) ->
  Tidied.up(k, y, q, q, lq, ks, us, us, Lm.Nothing(), fs, w, x, xs, zs, a, ds, m, Sp.Regs{hp0, lim0, from, to, top0, full, end, next}, g, new, old, ws, hp, top, h, end1):
  (+e1, (+e2, _)) = fo
  +n = Me0.Count(x, xs, zs)
  +m2 = Me0.Filled(m, w, x, xs, zs, ws, top)
  %Equal.sym(Nt.Wd, from, Nt.Wd.adr{Sp.Wd.place(from)}, e1) : Sp.And(Sp.And(Unit, Unit), Tidied(y, q, lq, Hp.Eng.max(h), ds, C.Marked(ks, w), us, us, Lm.Nothing(), h, Me0.Roots(x, xs, zs), a, m2, top, Sp.Fn.run(4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Ti.Words(top, n, a, full), Lm.St(m2, Sp.Regs{hp, Lm.Lim(q), _, to, Nat.add(n, top), full, end1, next}, h, us), fs)))
  %Equal.sym(Nt.Wd, to, Nt.Wd.adr{Sp.Wd.place(to)}, e2) : Sp.And(Sp.And(Unit, Unit), Tidied(y, q, lq, Hp.Eng.max(h), ds, C.Marked(ks, w), us, us, Lm.Nothing(), h, Me0.Roots(x, xs, zs), a, m2, top, Sp.Fn.run(4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Ti.Words(top, n, a, full), Lm.St(m2, Sp.Regs{hp, Lm.Lim(q), Nt.Wd.adr{Sp.Wd.place(from)}, _, Nat.add(n, top), full, end1, next}, h, us), fs)))
  %Me0.roots.count(x, xs, zs) : Sp.And(Sp.And(Unit, Unit), Tidied(y, q, lq, Hp.Eng.max(h), ds, C.Marked(ks, w), us, us, Lm.Nothing(), h, Me0.Roots(x, xs, zs), a, m2, top, Sp.Fn.run(4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Ti.Words(top, _, a, full), Lm.St(m2, Sp.Regs{hp, Lm.Lim(q), Nt.Wd.adr{Sp.Wd.place(from)}, Nt.Wd.adr{Sp.Wd.place(to)}, Nat.add(_, top), full, end1, next}, h, us), fs)))
  ((Unit{}, Unit{}), tidied.kept(y, q, lq, Hp.Eng.max(h), ds, C.Marked(ks, w), us, h, Me0.Roots(x, xs, zs), a, m2, top, Sp.Fn.run(4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Ti.Words(top, Sp.Tree.count(Me0.Roots(x, xs, zs)), a, full), Lm.St(m2, Sp.Regs{hp, Lm.Lim(q), Nt.Wd.adr{Sp.Wd.place(from)}, Nt.Wd.adr{Sp.Wd.place(to)}, Nat.add(Sp.Tree.count(Me0.Roots(x, xs, zs)), top), full, end1, next}, h, us), fs), h1))

def tidied.with(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +side: Side(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +up: Me0.Given.up(k, y, q, q, lq, ks, us, us, Lm.Nothing(), fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1), +sp1: Sp.Le(Rt.Layout.pages(y), Hp.Eng.pages(h)), +so1: Sp.Le(1n+Rt.Layout.start(y), Lm.Old(q)), +before: G0.Before(k, y, q, lq, Nt.Mem.get(m, Nt.Flat.at()), False{}, C.Marked(ks, w), Me0.Roots(x, xs, zs), top, Me0.Filled(m, w, x, xs, zs, ws, top), Rs.Regs.full(r), Sp.Wd.place(Rs.Regs.from(r)), Sp.Wd.place(Rs.Regs.to(r)), hp, Rs.Regs.full(r), end1, h, new, old),
  +much: Ti.Much(h, k), +vd: Ke.Valid(Me0.Roots(x, xs, zs), ds), +flat: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, Hp.Eng.max(h)), +fo: Sp.Regs.aged(Rs.Regs.from(r), Rs.Regs.to(r), old, Lm.Old(q), top)) -> Tidied.up(k, y, q, q, lq, ks, us, us, Lm.Nothing(), fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1):
  match r side up before fo:
    case Sp.Regs{+hp0, +lim0, +from, +to, +top0, +full, +end, +next} +gv _ +bf +fo0:
      tidied.as(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp, top, h, end1, hp0, lim0, from, to, top0, full, end, next, fo0, Td0.tidy.lane(k, y, q, lq, Nt.Mem.get(m, Nt.Flat.at()), ds, C.Marked(ks, w), fs, us, Me0.Roots(x, xs, zs), a, known.of(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, Sp.Regs{hp0, lim0, from, to, top0, full, end, next}, g, new, old, ws, gv), top, Me0.Filled(m, w, x, xs, zs, ws, top), full, Sp.Wd.place(from), Sp.Wd.place(to), hp, full, end1, next, h, new, old,
        sp1, so1, bf, much, flat, vd))

def tidied.of(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +side: Side(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +up: Me0.Given.up(k, y, q, q, lq, ks, us, us, Lm.Nothing(), fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1), +ap: Me0.Apart.order(q, hp), +ro: Me0.Rooted.all(k, y, q, q, lq, ks, us, us, Lm.Nothing(), fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top)) -> Tidied.up(k, y, q, q, lq, ks, us, us, Lm.Nothing(), fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1):
  ((_, (_, (_, ((+hn, _), _)))), ((_, (_, ((_, (_, (_, +so1))), _))), ((_, (_, (_, (+sp, (_, (_, (_, +seex))))))), (_, ((+flat, (+vx, +vz)), +much))))) = side
  ((_, (_, (+fo, _))), (_, (+gr, _))) = up
  (_, (+pp, _)) = gr
  +before = {before.of(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, side, hp, top, h, end1, up, ap, ro, Sp.Wd.place(Rs.Regs.to(r))) : G0.Before(k, y, q, lq, Nt.Mem.get(m, Nt.Flat.at()), False{}, C.Marked(ks, w), Me0.Roots(x, xs, zs), top, Me0.Filled(m, w, x, xs, zs, ws, top), Rs.Regs.full(r), Sp.Wd.place(Rs.Regs.from(r)), Sp.Wd.place(Rs.Regs.to(r)), hp, Rs.Regs.full(r), end1, h, new, old)}
  tidied.with(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, side, hp, top, h, end1, up, K.le.trans(Rt.Layout.pages(y), Hp.Eng.pages(g), Hp.Eng.pages(h), sp, pp), so1, before, Cl.much.later(g, h, k, gr, much), H.valid.app(xs, C.Keep(x, xs, zs), ds, Ro.all.lists(xs, m, new, old, ks, ws, seex), vx, Me0.take.valid(Lc.Keep(x, Sp.Tree.count(xs), Sp.Tree.count(zs)), zs, ds, vz)), (%Equal.sym(Nat, Hp.Eng.max(h), Hp.Eng.max(g), Re.max.later(g, h, gr)) : A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, _); flat), fo)

def run.of(+k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +vs: Me0.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +given: Given(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +f: Nt.Fn, +be: Sp.Le(Nat.add(Rl.Watch.back(), w), Sp.Regs.end(r)), +v: Nt.Wd, +t: Nt.State, +run: {Rv.Reserve(2n+k, Me0.Count(x, xs, zs), Me0.Told(m, w, x, xs, zs), r, g, us, fs) == Nt.Res.ret{v, t} : Nt.Res}, +res: Nt.Res, +p: Nat,
  next: Lc.Ends(p, 4n+k, Lc.Code.saved(Sp.Tree.count(xs)), Me0.Locals.of(f, w, x, xs, zs, a, ws, [v]), t, fs, res)) -> St.Later(p, 4n+k, C.Collect(1n+p, Sp.Tree.count(xs), ws, a, f, m, r, g, us, fs), res):
  ((+fine, (+wide, ((+lnew, +found), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, (+placed2, +e11)), (+al, ((+four, (+base, (+bo1, +bo2))), ((+ck, +hk), (+ak, +far))))),
    ((+pg, (+ok, (+sp, ((+grants, +bounds), (+marks, (+seez, +seex)))))), ((+flat, (+vx, +vz)), +much)))) = given
  +n = Sp.Tree.count(xs)
  +c = Me0.Count(x, xs, zs)
  +end = Sp.Regs.end(r)
  +cap = En.cap.of(g, end, ok, pg)
  +len = {Ro.all.count(xs, m, new, old, ks, ws, seex) : {Nv.Wds.length(ws) == n : Nat}}
  +s = Lm.St(m, r, g, us)
  Lc.ends.eq(p, 4n+k, C.Collect(1n+p, n, ws, a, f, m, r, g, us, fs), Nt.Ins.run(1n+p, Lc.Code.all(n), Lc.Ls(ws, a, f, Nil{}), s, fs), res, Me0.code.of(n, ws, len, a, f, s, fs, found, 1n+p),
    Lc.ends.all(p, 4n+k, n, ws, len, a, f, w, Sp.Tree.count(zs), x, m, r, g, us, fs, end, pg, cap, be, K.le.trans(2n, 4n, w, {==}, four), e11, marks, Me0.x.le(x, hx), Me0.room.sub(n, x, hn, hx), Sp.Tree.count(C.Keep(x, xs, zs)), Me0.keep.count(x, xs, zs), Me0.count.fits(c, w, end, Me0.count.small(x, xs, zs, hn, hx), be, cap),
      v, t, res, Lc.later.up(p, 2n+k, 4n+k, Rv.Reserve(p, c, Me0.Told(m, w, x, xs, zs), r, g, us, fs), Nt.Res.ret{v, t}, L.le.up(2n, 2n+k), St.later(p, 2n+k, Nt.Fn.rt{Rt.Rt.reserve()}, [Nt.Wd.num{c}], Lm.St(Me0.Told(m, w, x, xs, zs), r, g, us), fs, v, t, run)), next))

def saved.of(+k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +vs: Me0.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +given: Given(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +f: Nt.Fn, +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +up: Me0.Given.up(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1), +or: Me0.Order(q, hp, top), +v2: Nt.Wd, +t2: Nt.State,
  +run: {Sp.Fn.run(4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Lc.Tidy.words(top, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), a, Rs.Regs.full(Me0.Regs.up(q, hp, top, Me0.Count(x, xs, zs), r, end1))), Lm.St(Me0.Filled(m, w, x, xs, zs, ws, top), Me0.Regs.up(q, hp, top, Me0.Count(x, xs, zs), r, end1), h, us), fs) == Nt.Res.ret{v2, t2} : Nt.Res}, +res: Nt.Res, +p: Nat,
  next: Lc.Ends(p, 4n+k, Lc.Code.tidied(Sp.Tree.count(xs)), Me0.Locals.of(f, w, x, xs, zs, a, ws, [Nt.Wd.adr{top}, Nt.Wd.num{0n}, v2]), t2, fs, res)) ->
  Lc.Ends(p, 4n+k, Lc.Code.saved(Sp.Tree.count(xs)), Me0.Locals.of(f, w, x, xs, zs, a, ws, [Nt.Wd.adr{top}]), Lm.St(Me0.Told(m, w, x, xs, zs), Me0.Regs.up(q, hp, top, Me0.Count(x, xs, zs), r, end1), h, us), fs, res):
  ((+fine, (+wide, ((+lnew, +found), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, (+placed2, +e11)), (+al, ((+four, (+base, (+bo1, +bo2))), ((+ck, +hk), (+ak, +far))))),
    ((+pg, (+ok, (+sp, ((+grants, +bounds), (+marks, (+seez, +seex)))))), ((+flat, (+vx, +vz)), +much)))) = given
  (_, (+pg1, (+gr, (_, +le)))) = up
  ((+sa, _), _) = or
  +n = Sp.Tree.count(xs)
  +j = Sp.Tree.count(C.Keep(x, xs, zs))
  +r1 = Me0.Regs.up(q, hp, top, Me0.Count(x, xs, zs), r, end1)
  +m1 = Me0.Told(m, w, x, xs, zs)
  +mp = Nt.Mem.put(ws, m1, top)
  +ok1 = {Re.engine.later(g, h, gr, ok) : En.Engine(h)}
  +cap = {En.cap.of(h, end1, ok1, pg1) : Ft.Cap(Sp.Pages.most(), end1)}
  +all = {Me0.roots.end(Nat.sub(hp, Lm.Start(q)), j, n, top, end1, le) : Sp.Le(Nat.add(j, Nat.add(n, top)), end1)}
  +two = {Me0.sum.end(j, n, top, end1, all) : Sp.And(Sp.Le(j, end1), Sp.Le(Nat.add(n, top), end1))}
  +je = {L.fst(Sp.Le(j, end1), Sp.Le(Nat.add(n, top), end1), two) : Sp.Le(j, end1)}
  +nt = {L.snd(Sp.Le(j, end1), Sp.Le(Nat.add(n, top), end1), two) : Sp.Le(Nat.add(n, top), end1)}
  +wt = {K.le.trans(w, Nat.add(Rl.Watch.back(), w), top, L.le.up(Rl.Watch.back(), w), K.le.trans(Nat.add(Rl.Watch.back(), w), Lm.Start(q), top, base, sa)) : Sp.Le(w, top)}
  +tt = {K.le.trans(2n, w, top, K.le.trans(2n, 4n, w, {==}, four), wt) : Sp.Le(2n, top)}
  +cj = {K.le.trans(Me0.Count(x, xs, zs), Nat.add(Nat.sub(hp, Lm.Start(q)), Nat.add(Me0.Count(x, xs, zs), top)), end1, K.le.trans(Me0.Count(x, xs, zs), Nat.add(Me0.Count(x, xs, zs), top), Nat.add(Nat.sub(hp, Lm.Start(q)), Nat.add(Me0.Count(x, xs, zs), top)), K.le.add(Me0.Count(x, xs, zs), top), L.le.up(Nat.sub(hp, Lm.Start(q)), Nat.add(Me0.Count(x, xs, zs), top))), le) : Sp.Le(Me0.Count(x, xs, zs), end1)}
  Lc.ends.saved(p, 4n+k, n, ws, Ro.all.count(xs, m, new, old, ks, ws, seex), a, f, w, j, top, m1, r1, h, us, fs, end1, pg1, nt, tt, Ft.below(Nat.add(n, top), end1, cap, nt), Ft.below(Me0.Count(x, xs, zs), end1, cap, cj),
    Me0.copy.lane(p, 4n+k, y, q, us, placed, fs, lnew, j, mp, r1, h, 1n+w, Nat.add(n, top), Cp.copy.run(4n+k, j, mp, r1, h, Rt.Runtime.funs.of(y), Me0.copy.found(y), 1n+w, Nat.add(n, top), end1, pg1, cap, (Me0.frames.below(w, j, Lm.Start(q), top, n, Me0.small.keep(x, xs, zs, hn, hx), base, sa), all), K.le.trans(2n, top, Nat.add(n, top), tt, L.le.up(n, top)),
      Me0.steps.for(h, k, j, end1, ok1, pg1, Cl.much.later(g, h, k, gr, much), je))), v2, t2, res, St.later(p, 4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Lc.Tidy.words(top, n, j, a, Rs.Regs.full(r1)), Lm.St(Me0.Filled(m, w, x, xs, zs, ws, top), r1, h, us), fs, v2, t2, run), next)

def back.of(+k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +vs: Me0.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +given: Given(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +f: Nt.Fn, +top: Nat, +b: Nat, +m3: Me0.Words(), +rg: Sp.Regs, +h2: Hp.Eng, +ok2: En.Engine(h2), +pg2: {Sp.Regs.end(rg) == Nat.mul(Hp.Eng.pages(h2), Nt.Page.words()) : Nat}, +gr2: En.Grown(g, h2), +sb: Sp.Le(Lm.Old(q2), b), +all: Sp.Le(Nat.add(Sp.Tree.count(C.Keep(x, xs, zs)), Nat.add(Sp.Tree.count(xs), b)), Sp.Regs.end(rg)), +p: Nat) ->
  Lc.Ends(p, 4n+k, Lc.Code.tidied(Sp.Tree.count(xs)), Me0.Locals.of(f, w, x, xs, zs, a, ws, [Nt.Wd.adr{top}, Nt.Wd.num{0n}, Nt.Wd.adr{b}]), Lm.St(m3, rg, h2, vs), fs, Lc.Goes(p, Sp.Tree.count(xs), f, b, Lm.St(Ba.Mem(m3, w, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), b), rg, h2, vs), Ba.Mem(m3, w, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), b), fs)):
  ((+fine, (+wide, ((+lnew, +found), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, (+placed2, +e11)), (+al, ((+four, (+base, (+bo1, +bo2))), ((+ck, +hk), (+ak, +far))))),
    ((+pg, (+ok, (+sp, ((+grants, +bounds), (+marks, (+seez, +seex)))))), ((+flat, (+vx, +vz)), +much)))) = given
  +n = Sp.Tree.count(xs)
  +j = Sp.Tree.count(C.Keep(x, xs, zs))
  +end = Sp.Regs.end(rg)
  +cap = {En.cap.of(h2, end, ok2, pg2) : Ft.Cap(Sp.Pages.most(), end)}
  +two = {Me0.sum.end(j, n, b, end, all) : Sp.And(Sp.Le(j, end), Sp.Le(Nat.add(n, b), end))}
  +je = {L.fst(Sp.Le(j, end), Sp.Le(Nat.add(n, b), end), two) : Sp.Le(j, end)}
  +nb = {L.snd(Sp.Le(j, end), Sp.Le(Nat.add(n, b), end), two) : Sp.Le(Nat.add(n, b), end)}
  Lc.ends.back(p, 4n+k, n, ws, Ro.all.count(xs, m, new, old, ks, ws, seex), a, f, w, j, top, b, m3, rg, h2, vs, fs, end, pg2, nb, Ft.below(Nat.add(n, b), end, cap, nb), Ba.Mem(m3, w, n, j, b),
    Me0.copy.lane(p, 4n+k, y, q2, vs, placed2, fs, lnew, j, m3, rg, h2, Nat.add(n, b), 1n+w, Bk.back.run(4n+k, j, m3, rg, h2, Rt.Runtime.funs.of(y), Me0.copy.found(y), Nat.add(n, b), 1n+w, end, pg2, cap, (Me0.frames.below(w, j, Lm.Old(q2), b, n, Me0.small.keep(x, xs, zs, hn, hx), bo2, sb), all),
      K.le.trans(2n, w, 1n+w, K.le.trans(2n, 4n, w, {==}, four), L.le.up(1n, w)), Me0.steps.for(h2, k, j, end, ok2, pg2, Cl.much.later(g, h2, k, gr2, much), je))))

def Out.is(+y: Rt.Layout, +q2: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +vs: Me0.Words(), +ex: Lm.Aim, +w: Nat, +x: Nat, +m0: Me0.Words(), +g0: Hp.Eng, +ws: Me0.Words(), +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, e: Me0.Out) -> Data:
  match e:
    case Me0.Out.goes{+m, +r, +g, +cs, +vs1, +ys, +fs}:
      Sp.And(Ba0.Landed(y, q2, lq, ks, w, x, m0, g0, ws, xs, C.Keep(x, xs, zs), a, ds, m, r, g, cs, vs1, ys, fs), Lm.Stay(ex, m0, m))
    case Me0.Out.full{+m, _, +g, +hs}:
      Sp.And(Sp.And(En.Grown(g0, g), Sp.And(Re0.Gave(y, lq, g), Sp.And(En.Stopped(y, g0, g), Sh.Stays(ks, m0, m)))), Sp.And(Lm.Ways(ex, Lm.Was{m0, 0n, 0n}, us, vs, hs, m), Lm.Stay(ex, m0, m)))

def Finished(+y: Rt.Layout, +q2: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +vs: Me0.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +ws: Me0.Words(), +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +f: Nt.Fn, +ds: List<&2, A.Blk>) -> Type:
  Sigma<&1, &1, Me0.Out, e => Sigma<&1, &1, Out.is(y, q2, lq, ks, us, vs, ex, w, x, m, g, ws, xs, zs, a, ds, e), u =>
    (@+p: Nat -> Sp.Runs(p, Hp.Eng.max(g), C.Collect(1n+p, Sp.Tree.count(xs), ws, a, f, m, r, g, us, fs), Me0.Out.res(e, vs, p, f, fs)))>>

def Done(+k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +vs: Me0.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +f: Nt.Fn) -> Type:
  Finished(y, q2, lq, ks, us, vs, ex, fs, w, x, m, r, g, ws, xs, zs, a, f, ds)

def from.of(+k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +vs: Me0.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +given: Given(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +up: Me0.Given.up(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1), +ro: Me0.Rooted.all(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top)) ->
  Ba0.From(y, q2, lq, ks, w, x, m, Me0.Filled(m, w, x, xs, zs, ws, top), top, g, h, ws, xs, C.Keep(x, xs, zs), new, old):
  ((+fine, (+wide, ((+lnew, +found), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, (+placed2, +e11)), (+al, ((+four, (+base, (+bo1, +bo2))), ((+ck, +hk), (+ak, +far))))),
    ((+pg, (+ok, (+sp, ((+grants, +bounds), (+marks, (+seez, +seex)))))), ((+flat, (+vx, +vz)), +much)))) = given
  (_, (_, (+gr, _))) = up
  (+same, (+mk, (+es, _))) = ro
  ((four, (bo2, Me0.small.keep(x, xs, zs, hn, hx))), ((ck, ak), (same, (mk, (es, ((seex, Ro.take.sees(Lc.Keep(x, Sp.Tree.count(xs), Sp.Tree.count(zs)), zs, m, new, old, ks, 1n+w, seez)), (sp, (gr, grants))))))))

def goes.pack(+k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +vs: Me0.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +b: Nat, +m3: Me0.Words(), +rg: Sp.Regs, +h2: Hp.Eng, +cs: Me0.Spots(), lands: Ba0.Lands(y, q2, lq, ks, w, x, m, g, ws, xs, C.Keep(x, xs, zs), a, ds, b, m3, rg, h2, cs), +sy: Lm.Stay(ex, m, Ba.Mem(m3, w, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), b)),
  runs: @+p: Nat -> St.Later(p, 4n+k, C.Collect(1n+p, Sp.Tree.count(xs), ws, a, f, m, r, g, us, fs), Lc.Goes(p, Sp.Tree.count(xs), f, b, Lm.St(Ba.Mem(m3, w, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), b), rg, h2, vs), Ba.Mem(m3, w, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), b), fs))) -> Done(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  (+y1, (+y2, +fact)) = lands
  +m4 = Ba.Mem(m3, w, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), b)
  (Me0.Out.goes{m4, rg, h2, cs, Hp.Mem.words(Sp.Tree.count(xs), m4, b), y1, y2}, ((fact, sy), +p => Cl.runs(p, 4n+k, Hp.Eng.max(g), C.Collect(1n+p, Sp.Tree.count(xs), ws, a, f, m, r, g, us, fs), Lc.Goes(p, Sp.Tree.count(xs), f, b, Lm.St(m4, rg, h2, vs), m4, fs), steps, runs(p))))

def full.pack(+k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +vs: Me0.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +m3: Me0.Words(), +rg: Sp.Regs, +h2: Hp.Eng, +hs: Me0.Words(), +fact: Sp.And(En.Grown(g, h2), Sp.And(Re0.Gave(y, lq, h2), Sp.And(En.Stopped(y, g, h2), Sh.Stays(ks, m, m3)))), +eh: Sp.And(Lm.Ways(ex, Lm.Was{m, 0n, 0n}, us, vs, hs, m3), Lm.Stay(ex, m, m3)),
  runs: @+p: Nat -> St.Later(p, 4n+k, C.Collect(1n+p, Sp.Tree.count(xs), ws, a, f, m, r, g, us, fs), Nt.Res.ret{Nt.Status.memory(), Lm.St(m3, rg, h2, hs)})) -> Done(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  (Me0.Out.full{m3, rg, h2, hs}, ((fact, eh), +p => Cl.runs(p, 4n+k, Hp.Eng.max(g), C.Collect(1n+p, Sp.Tree.count(xs), ws, a, f, m, r, g, us, fs), Nt.Res.ret{Nt.Status.memory(), Lm.St(m3, rg, h2, hs)}, steps, runs(p))))

def stay.back(ex: Lm.Aim, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +vs: Me0.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +k: Nat, +r: Sp.Regs, given: Given(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +m2: Me0.Words(), +m3: Me0.Words(), +rg: Sp.Regs, +cs: Me0.Spots(), +tp: Lm.Topped(q2, rg, cs), +b: Nat,
  sf: Hp.Spots.same(Lm.Aim.ps(ex), m, m2), af: Lm.Off(ex, w, Rl.Watch.back()), s3: Lm.Stay(ex, m2, m3)) -> Lm.Stay(ex, m, Ba.Mem(m3, w, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), b)):
  match ex given sf af s3:
    case Lm.Aim{_, _, False{}} _ _ _ _:
      Unit{}
    case Lm.Aim{_, +ps, True{}} Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{+hn, Tuple{+hx, _}}, _}}}}, Tuple{Tuple{_, Tuple{_, Tuple{Tuple{+four, Tuple{_, Tuple{_, +bo2}}}, _}}}, _}} s1 +ap s2:
      +n = Sp.Tree.count(xs)
      +j = Sp.Tree.count(C.Keep(x, xs, zs))
      +m4 = Ba.Mem(m3, w, n, j, b)
      Kp.same.trans(ps, m, m3, m4, Kp.same.trans(ps, m, m2, m3, s1, s2), Me0.same.third(ps, cs, m3, m4, Ba.back.same(cs, ps, m3, w, n, j, b, Lm.Old(q2), Rm.Top(rg), Ba.topped.aged(q2, rg, cs, tp), four, bo2, Me0.small.keep(x, xs, zs, hn, hx), ap)))

def goes.of(+k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +vs: Me0.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +given: Given(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +up: Me0.Given.up(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1), +or: Me0.Order(q, hp, top), +ro: Me0.Rooted.all(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top), +be: Sp.Le(Nat.add(Rl.Watch.back(), w), Sp.Regs.end(r)),
  +rs: {Rv.Reserve(2n+k, Me0.Count(x, xs, zs), Me0.Told(m, w, x, xs, zs), r, g, us, fs) == Nt.Res.ret{Nt.Wd.adr{top}, Lm.St(Me0.Told(m, w, x, xs, zs), Me0.Regs.up(q, hp, top, Me0.Count(x, xs, zs), r, end1), h, us)} : Nt.Res}, +fl: Nt.Wd, +ys: Sp.Tree, +kept: Ke.Flat.kept(fl, Hp.Eng.max(h), ds, Me0.Roots(x, xs, zs), ys), +gr: En.Grown(g, h), +li: H.Lists(xs),
  +b: Nat, +m3: Me0.Words(), +rg: Sp.Regs, +h2: Hp.Eng, +cs: Me0.Spots(), +run: {Sp.Fn.run(4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Lc.Tidy.words(top, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), a, Rs.Regs.full(Me0.Regs.up(q, hp, top, Me0.Count(x, xs, zs), r, end1))), Lm.St(Me0.Filled(m, w, x, xs, zs, ws, top), Me0.Regs.up(q, hp, top, Me0.Count(x, xs, zs), r, end1), h, us), fs) == Nt.Res.ret{Nt.Wd.adr{b}, Lm.St(m3, rg, h2, vs)} : Nt.Res},
  +got: Lm0.Got.is(y, q2, lq, fl, False{}, C.Marked(ks, w), Lm.Was{Me0.Filled(m, w, x, xs, zs, ws, top), top, 0n}, h, ys, a, Rm.Got.goes{b, m3, rg, h2, cs}), +sf: Hp.Spots.same(Lm.Aim.ps(ex), m, Me0.Filled(m, w, x, xs, zs, ws, top)), +af: Lm.Off(ex, w, Rl.Watch.back()), +s3: Lm.Stay(ex, Me0.Filled(m, w, x, xs, zs, ws, top), m3)) -> Done(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  (_, ((+ob, _), (_, (+pg2, (+ok2, (+gr2, (_, (_, (_, (+low, (+topped2, (+te2, _)))))))))))) = got
  +le2 = K.le.trans(Nat.add(Sp.Tree.count(ys), b), Rm.Top(rg), Sp.Regs.end(rg), low, te2)
  +m2 = Me0.Filled(m, w, x, xs, zs, ws, top)
  +ec = {Equal.trans(Nat, Sp.Tree.count(ys), Sp.Tree.count(Me0.Roots(x, xs, zs)), Me0.Count(x, xs, zs), Cl.kept.count(fl, Hp.Eng.max(h), ds, Me0.Roots(x, xs, zs), ys, kept), Me0.roots.count(x, xs, zs)) : {Sp.Tree.count(ys) == Me0.Count(x, xs, zs) : Nat}}
  +all = {Me0.goes.end(Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), Sp.Tree.count(ys), b, Sp.Regs.end(rg), ec, le2) : Sp.Le(Nat.add(Sp.Tree.count(C.Keep(x, xs, zs)), Nat.add(Sp.Tree.count(xs), b)), Sp.Regs.end(rg))}
  +m4 = Ba.Mem(m3, w, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), b)
  goes.pack(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f, steps, b, m3, rg, h2, cs, Ba0.landed(y, q2, lq, ks, w, x, m, m2, top, g, h, ws, xs, C.Keep(x, xs, zs), new, old, from.of(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, hp, top, h, end1, up, ro), a, ds, fl, ys, b, m3, rg, h2, cs, got, li, kept),
    stay.back(ex, y, q, q2, lq, ks, us, vs, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, k, r, given, m2, m3, rg, cs, topped2, b, sf, af, s3),
    +p => run.of(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, f, be, Nt.Wd.adr{top}, Lm.St(Me0.Told(m, w, x, xs, zs), Me0.Regs.up(q, hp, top, Me0.Count(x, xs, zs), r, end1), h, us), rs, Lc.Goes(p, Sp.Tree.count(xs), f, b, Lm.St(m4, rg, h2, vs), m4, fs), p,
      saved.of(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, f, hp, top, h, end1, up, or, Nt.Wd.adr{b}, Lm.St(m3, rg, h2, vs), run, Lc.Goes(p, Sp.Tree.count(xs), f, b, Lm.St(m4, rg, h2, vs), m4, fs), p, back.of(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, f, top, b, m3, rg, h2, ok2, pg2, Re.grown.join(g, h, h2, gr, gr2), ob, all, p))))

def told.full(+y: Rt.Layout, +lq: Sp.Lim, +ks: Me0.Spots(), +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +m: Me0.Words(), +g: Hp.Eng, +h: Hp.Eng, +four: Sp.Le(4n, w), +ak: Hp.Spots.apart(ks, w, Rl.Watch.back()), fact: Sp.And(En.Grown(g, h), Sp.And(Re0.Gave(y, lq, h), En.Stopped(y, g, h)))) ->
  Sp.And(En.Grown(g, h), Sp.And(Re0.Gave(y, lq, h), Sp.And(En.Stopped(y, g, h), Sh.Stays(ks, m, Me0.Told(m, w, x, xs, zs))))):
  (gr, (no, why)) = fact
  (gr, (no, (why, Ba.stays.of(Nil{}, Nil{}, ks, m, Me0.Told(m, w, x, xs, zs), Ro.same.put(m, Nil{}, Nil{}, ks, [Nt.Wd.num{Sp.Tree.count(C.Keep(x, xs, zs))}], w, four, Unit{}, Unit{}, Ro.apart.part(ks, w, Rl.Watch.back(), w, 1n, ak, K.le.refl(w), L.le.right(1n, Rl.Watch.back(), w, {==})))))))

def tidied.end(+k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +vs: Me0.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +given: Given(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +up: Me0.Given.up(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1), +or: Me0.Order(q, hp, top), +ro: Me0.Rooted.all(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top), +be: Sp.Le(Nat.add(Rl.Watch.back(), w), Sp.Regs.end(r)),
  +rs: {Rv.Reserve(2n+k, Me0.Count(x, xs, zs), Me0.Told(m, w, x, xs, zs), r, g, us, fs) == Nt.Res.ret{Nt.Wd.adr{top}, Lm.St(Me0.Told(m, w, x, xs, zs), Me0.Regs.up(q, hp, top, Me0.Count(x, xs, zs), r, end1), h, us)} : Nt.Res}, +fl: Nt.Wd, +ys: Sp.Tree, +kept: Ke.Flat.kept(fl, Hp.Eng.max(h), ds, Me0.Roots(x, xs, zs), ys), +ok1: En.Engine(h), +gr: En.Grown(g, h), +li: H.Lists(xs), +len: {Nv.Wds.length(ws) == Sp.Tree.count(xs) : Nat},
  +hs: Me0.Words(), e: Rm.Got, +run: {Sp.Fn.run(4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Lc.Tidy.words(top, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), a, Rs.Regs.full(Me0.Regs.up(q, hp, top, Me0.Count(x, xs, zs), r, end1))), Lm.St(Me0.Filled(m, w, x, xs, zs, ws, top), Me0.Regs.up(q, hp, top, Me0.Count(x, xs, zs), r, end1), h, us), fs) == R.Res.wide(Rm.Got.res(e), hs) : Nt.Res},
  +got: Lm0.Got.is(y, q2, lq, fl, False{}, C.Marked(ks, w), Lm.Was{Me0.Filled(m, w, x, xs, zs, ws, top), top, 0n}, h, ys, a, e), +af: Lm.Off(ex, w, Rl.Watch.back()), +th: Me0.Then(ex, Lm.Was{Me0.Filled(m, w, x, xs, zs, ws, top), top, 0n}, e, us, vs, hs), sf: Hp.Spots.same(Lm.Aim.ps(ex), m, Me0.Filled(m, w, x, xs, zs, ws, top))) -> Done(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  match e run got th sf:
    case Rm.Got.goes{+b, +m3, +rg, +h2, +cs} +run2 +fact Tuple{+eh, +s3} +sf0:
      goes.of(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, f, steps, hp, top, h, end1, up, or, ro, be, rs, fl, ys, kept, gr, li, b, m3, rg, h2, cs, (%eh : {Sp.Fn.run(4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Lc.Tidy.words(top, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), a, Rs.Regs.full(Me0.Regs.up(q, hp, top, Me0.Count(x, xs, zs), r, end1))), Lm.St(Me0.Filled(m, w, x, xs, zs, ws, top), Me0.Regs.up(q, hp, top, Me0.Count(x, xs, zs), r, end1), h, us), fs) == Nt.Res.ret{Nt.Wd.adr{b}, Lm.St(m3, rg, h2, _)} : Nt.Res}; run2), fact, sf0, af, s3)
    case Rm.Got.full{+m3, +rg, +h2} +run2 Tuple{gr2, Tuple{no, Tuple{why, st}}} Tuple{eh, s3} +sf0:
      +t = Lm.St(m3, rg, h2, hs)
      +gg = {gr2 : En.Grown(h, h2)}
      full.pack(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f, steps, m3, rg, h2, hs, (Re.grown.join(g, h, h2, gr, gg), (no, (Re.stopped.join(y, g, h, h2, gr, why), Me0.full.stays(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top, m3, ro, st)))), (Lm.ways.before(ex, m, Me0.Filled(m, w, x, xs, zs, ws, top), top, us, vs, hs, m3, sf0, eh), Me0.stay.join(ex, m, Me0.Filled(m, w, x, xs, zs, ws, top), m3, sf0, s3)), +p => run.of(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, f, be, Nt.Wd.adr{top}, Lm.St(Me0.Told(m, w, x, xs, zs), Me0.Regs.up(q, hp, top, Me0.Count(x, xs, zs), r, end1), h, us), rs, Nt.Res.ret{Nt.Status.memory(), t}, p,
        saved.of(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, f, hp, top, h, end1, up, or, Nt.Wd.none{}, t, run2, Nt.Res.ret{Nt.Status.memory(), t}, p, Lc.ends.none(p, 4n+k, Sp.Tree.count(xs), ws, len, a, f, w, Sp.Tree.count(C.Keep(x, xs, zs)), top, t, fs))))

def tidied.open(+k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +vs: Me0.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +given: Given(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +up: Me0.Given.up(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1), +or: Me0.Order(q, hp, top), +ro: Me0.Rooted.all(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top),
  +rs: {Rv.Reserve(2n+k, Me0.Count(x, xs, zs), Me0.Told(m, w, x, xs, zs), r, g, us, fs) == Nt.Res.ret{Nt.Wd.adr{top}, Lm.St(Me0.Told(m, w, x, xs, zs), Me0.Regs.up(q, hp, top, Me0.Count(x, xs, zs), r, end1), h, us)} : Nt.Res}, ti: Tidied.up(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1)) -> Done(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  ((+fine, (+wide, ((+lnew, +found), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, (+placed2, +e11)), (+al, ((+four, (+base, (+bo1, +bo2))), ((+ck, +hk), (+ak, +far))))),
    ((+pg, (+ok, (+sp, ((+grants, +bounds), (+marks, (+seez, +seex)))))), ((+flat, (+vx, +vz)), +much)))) = given
  ((_, (_, (_, (+te, _)))), (_, (+gr, _))) = up
  ((+sf, +af), (+e, (+hs, (+fl, (+ys, (+run, (+got, (+kept, +th)))))))) = ti
  tidied.end(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, f, steps, hp, top, h, end1, up, or, ro, Me0.base.end(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, or, te, base), rs, fl, ys, kept, Re.engine.later(g, h, gr, ok), gr, Ro.all.lists(xs, m, new, old, ks, ws, seex), Ro.all.count(xs, m, new, old, ks, ws, seex), hs, e, run, got, af, th, sf)

def reserved.goes(+k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +vs: Me0.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +given: Given(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +up: Me0.Given.up(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1),
  +rs: {Rv.Reserve(2n+k, Me0.Count(x, xs, zs), Me0.Told(m, w, x, xs, zs), r, g, us, fs) == Nt.Res.ret{Nt.Wd.adr{top}, Lm.St(Me0.Told(m, w, x, xs, zs), Me0.Regs.up(q, hp, top, Me0.Count(x, xs, zs), r, end1), h, us)} : Nt.Res}, +or: Me0.Order(q, hp, top), ti: @+up1: Me0.Given.up(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1) -> @+ro1: Me0.Rooted.all(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top) -> Tidied.up(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1)) -> Done(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  +ro = {rooted.all(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, hp, top, h, placed.all(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, hp, top, h, end1, up, or)) : Me0.Rooted.all(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top)}
  tidied.open(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, f, steps, hp, top, h, end1, up, or, ro, rs, ti(up)(ro))

def reserved.full(+k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +vs: Me0.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +given: Given(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +be: Sp.Le(Nat.add(Rl.Watch.back(), w), Sp.Regs.end(r)), +h: Hp.Eng, +rg: Sp.Regs,
  +rs: {Rv.Reserve(2n+k, Me0.Count(x, xs, zs), Me0.Told(m, w, x, xs, zs), r, g, us, fs) == Nt.Res.ret{Nt.Wd.none{}, Lm.St(Me0.Told(m, w, x, xs, zs), rg, h, us)} : Nt.Res}, +fact: Sp.And(En.Grown(g, h), Sp.And(Re0.Gave(y, lq, h), En.Stopped(y, g, h))), +tl: Hp.Spots.same(Lm.Aim.ps(ex), m, Me0.Told(m, w, x, xs, zs))) -> Done(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  ((+fine, (+wide, ((+lnew, +found), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, (+placed2, +e11)), (+al, ((+four, (+base, (+bo1, +bo2))), ((+ck, +hk), (+ak, +far))))),
    ((+pg, (+ok, (+sp, ((+grants, +bounds), (+marks, (+seez, +seex)))))), ((+flat, (+vx, +vz)), +much)))) = given
  +t = Lm.St(Me0.Told(m, w, x, xs, zs), rg, h, us)
  +len = {Ro.all.count(xs, m, new, old, ks, ws, seex) : {Nv.Wds.length(ws) == Sp.Tree.count(xs) : Nat}}
  full.pack(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f, steps, Me0.Told(m, w, x, xs, zs), rg, h, us, told.full(y, lq, ks, w, x, xs, zs, m, g, h, four, ak, fact), (Lm.ways.none(ex, m, us, vs, Me0.Told(m, w, x, xs, zs), tl), Me0.stay.of(ex, m, Me0.Told(m, w, x, xs, zs), tl)), +p => run.of(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, f, be, Nt.Wd.none{}, t, rs, Nt.Res.ret{Nt.Status.memory(), t}, p, Lc.ends.short(p, 4n+k, Sp.Tree.count(xs), ws, len, a, f, w, Sp.Tree.count(C.Keep(x, xs, zs)), t, fs)))

def Tidies(+k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +vs: Me0.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +hp: Nat, +top: Nat) -> Type:
  @+h: Hp.Eng -> @+end1: Nat -> @+up: Me0.Given.up(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1) -> @+ro: Me0.Rooted.all(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top) -> Tidied.up(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1)

def base.of(+k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +vs: Me0.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +given: Given(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +hp: Nat, +top: Nat, +te: Sp.Le(top, Sp.Regs.end(r)), +or: Me0.Order(q, hp, top)) -> Sp.Le(Nat.add(Rl.Watch.back(), w), Sp.Regs.end(r)):
  ((+fine, (+wide, ((+lnew, +found), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, (+placed2, +e11)), (+al, ((+four, (+base, (+bo1, +bo2))), ((+ck, +hk), (+ak, +far))))),
    ((+pg, (+ok, (+sp, ((+grants, +bounds), (+marks, (+seez, +seex)))))), ((+flat, (+vx, +vz)), +much)))) = given
  Me0.base.end(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, or, te, base)

def reserved.end(+k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +vs: Me0.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +given: Given(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), p: Rs.Pre, +pre: Rv.Pre.is(y, q, lq, new, old, Rs.Regs.from(r), Rs.Regs.to(r), Rs.Regs.full(r), Sp.Regs.end(r), p),
  kept: Rv0.Kept(y, q, lq, p, Me0.Count(x, xs, zs), Me0.Told(m, w, x, xs, zs), r, g, us, Rv.Reserve(2n+k, Me0.Count(x, xs, zs), Me0.Told(m, w, x, xs, zs), r, g, us, fs)), ord: Me0.Order(q, Rs.Pre.hp(p), Rs.Pre.top(p)), ti: Tidies(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, Rs.Pre.hp(p), Rs.Pre.top(p)), +tl: Hp.Spots.same(Lm.Aim.ps(ex), m, Me0.Told(m, w, x, xs, zs))) -> Done(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  match p pre kept ord ti:
    case Rs.Pre{+hp, +top} +pr Inl{Tuple{+h, Tuple{+end1, Tuple{+run, Tuple{pg1, Tuple{gr, Tuple{ee, le}}}}}}} or0 ti0:
      reserved.goes(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, f, steps, hp, top, h, end1, (pr, (pg1, (gr, (ee, le)))), run, or0, ti0(h)(end1))
    case Rs.Pre{+hp, +top} +pr Inr{Tuple{+h, Tuple{+rg, Tuple{+run, +fact}}}} or0 _:
      reserved.full(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, f, steps, base.of(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, hp, top, Me0.pre.end(y, q, lq, new, old, r, hp, top, pr), or0), h, rg, run, fact, tl)

def finished.with(+k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +vs: Me0.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +given: Given(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), p: Rs.Pre, +pre: Rv.Pre.is(y, q, lq, new, old, Rs.Regs.from(r), Rs.Regs.to(r), Rs.Regs.full(r), Sp.Regs.end(r), p),
  kept: Rv0.Kept(y, q, lq, p, Me0.Count(x, xs, zs), Me0.Told(m, w, x, xs, zs), r, g, us, Rv.Reserve(2n+k, Me0.Count(x, xs, zs), Me0.Told(m, w, x, xs, zs), r, g, us, fs)), ord: Me0.Orders(y, q, lq, new, old, r), ti: @+hp: Nat -> @+top: Nat -> Tidies(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top), +tl: Hp.Spots.same(Lm.Aim.ps(ex), m, Me0.Told(m, w, x, xs, zs))) -> Done(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  match p pre kept:
    case Rs.Pre{+hp, +top} +pr +kp:
      reserved.end(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, f, steps, Rs.Pre{hp, top}, pr, kp, ord(hp)(top)(pr), ti(hp)(top), tl)

def finished(+k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +vs: Me0.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +given: Given(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), re: Rv0.Reserved(y, q, lq, 2n+k, Me0.Count(x, xs, zs), Me0.Told(m, w, x, xs, zs), r, g, us, new, old, fs), ord: Me0.Orders(y, q, lq, new, old, r), ti: @+hp: Nat -> @+top: Nat -> Tidies(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top), +tl: Hp.Spots.same(Lm.Aim.ps(ex), m, Me0.Told(m, w, x, xs, zs))) -> Done(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  (+p, (+pre, kept)) = re
  finished.with(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, f, steps, p, pre, kept, ord, ti, tl)

def space.fits(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +w: Nat, +x: Nat, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +xs: Sp.Tree, +zs: Sp.Tree, h: C0.Space(y, q, lq, ks, w, x, m, r, g, new, old, ws, xs, zs)) -> C.Fits(y, q, r, new, old):
  (fit, _) = h
  fit

def tidied.side(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +side: Side(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +bo: Rv.Before(y, q), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +up: Me0.Given.up(k, y, q, q, lq, ks, us, us, Lm.Nothing(), fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1), +ro: Me0.Rooted.all(k, y, q, q, lq, ks, us, us, Lm.Nothing(), fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top)) -> Tidied.up(k, y, q, q, lq, ks, us, us, Lm.Nothing(), fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1):
  (+pre, _) = up
  tidied.of(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, side, hp, top, h, end1, up, Me0.order.apart(y, q, lq, new, old, r, bo, hp, top, pre), ro)

def given.of(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), side: Side(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws)) -> Given(k, y, q, q, lq, ks, us, us, Lm.Nothing(), fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws):
  (asks, (((+placed, (_, (e11, _))), (al, ((four, (+base, (+bo, +so1))), (cells, (ak, far))))), ((+fit, state), (_, (arrays, much))))) = side
  +bs = {Me0.base.old(y, q, r, new, old, Nat.add(Rl.Watch.back(), w), bo, base, fit) : Sp.Le(Nat.add(Rl.Watch.back(), w), Lm.Old(q))}
  (asks, (((placed, (placed, e11)), (al, ((four, (base, (bs, bs))), (cells, (ak, (Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), far)))))), (state, (arrays, much))))

def end.of(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +ws: Me0.Words(), +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +f: Nt.Fn, +ds: List<&2, A.Blk>, +so: Sp.Le(Lm.Start(q), Lm.Old(q)), e: Me0.Out, ok: Out.is(y, q, lq, ks, us, us, Lm.Nothing(), w, x, m, g, ws, xs, zs, a, ds, e),
  runs: @+p: Nat -> Sp.Runs(p, Hp.Eng.max(g), C.Collect(1n+p, Sp.Tree.count(xs), ws, a, f, m, r, g, us, fs), Me0.Out.res(e, us, p, f, fs))) -> C0.Collected(y, q, lq, ks, us, fs, w, x, m, r, g, ws, xs, zs, a, f, ds):
  match e ok:
    case Me0.Out.goes{+m1, +r1, +g1, +cs, +vs1, +ys, +fs1} Tuple{Tuple{Tuple{Tuple{fit, topped}, state}, Tuple{_, rest}}, _}:
      (C.End.goes{m1, r1, g1, cs, vs1, ys, fs1}, (((Ba.fits.of(y, q, r1, cs, so, topped, fit), state), rest), runs))
    case Me0.Out.full{+m1, +r1, +g1, +hs} Tuple{fact, Tuple{Inl{Tuple{+eh, _}}, _}}:
      (C.End.full{m1, r1, g1}, (fact, (%eh : (@+p: Nat -> Sp.Runs(p, Hp.Eng.max(g), C.Collect(1n+p, Sp.Tree.count(xs), ws, a, f, m, r, g, us, fs), Nt.Res.ret{Nt.Status.memory(), Lm.St(m1, r1, g1, _)})); runs)))
    case Me0.Out.full{+m1, +r1, +g1, +hs} Tuple{fact, Tuple{Inr{Tuple{+eh, _}}, _}}:
      (C.End.full{m1, r1, g1}, (fact, (%eh : (@+p: Nat -> Sp.Runs(p, Hp.Eng.max(g), C.Collect(1n+p, Sp.Tree.count(xs), ws, a, f, m, r, g, us, fs), Nt.Res.ret{Nt.Status.memory(), Lm.St(m1, r1, g1, _)})); runs)))

def outside(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +ws: Me0.Words(), +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +f: Nt.Fn, +ds: List<&2, A.Blk>, +so: Sp.Le(Lm.Start(q), Lm.Old(q)), h: Finished(y, q, lq, ks, us, us, Lm.Nothing(), fs, w, x, m, r, g, ws, xs, zs, a, f, ds)) ->
  C0.Collected(y, q, lq, ks, us, fs, w, x, m, r, g, ws, xs, zs, a, f, ds):
  match h:
    case Tuple{+e, Tuple{ok, runs}}:
      end.of(y, q, lq, ks, us, fs, w, x, m, r, g, ws, xs, zs, a, f, ds, so, e, ok, runs)

def collect.of(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +side: Side(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +bo: Rv.Before(y, q), +fit: C.Fits(y, q, r, new, old), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g)))) -> C0.Collected(y, q, lq, ks, us, fs, w, x, m, r, g, ws, xs, zs, a, f, ds):
  outside(y, q, lq, ks, us, fs, w, x, m, r, g, ws, xs, zs, a, f, ds, Me0.start.old(y, q, r, new, old, bo, fit), finished(k, y, q, q, lq, ks, us, us, Lm.Nothing(), fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given.of(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, side), f, steps, reserve.of(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, side),
    +hp => +top => +pre => Me0.order.of(y, q, lq, new, old, r, hp, top, pre, Me0.order.apart(y, q, lq, new, old, r, bo, hp, top, pre)),
    +hp => +top => +h => +end1 => +up => +ro => tidied.side(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, side, bo, hp, top, h, end1, up, ro), Unit{}))

def collect.with(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +f: Nt.Fn, +ds: List<&2, A.Blk>) -> C0.Collects(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, f, ds):
  +m => +r => +g => +new => +old => +ws => +asks => +place => +space => +within => +arrays => +much => +steps =>
    collect.of(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, (asks, (place, (space, (within, (arrays, much))))), Me0.place.before(y, q, lq, ks, us, w, G.Most(g), place), space.fits(y, q, lq, ks, w, x, m, r, g, new, old, ws, xs, zs, space), f, steps)

def collect.lane(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +f: Nt.Fn, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(),
  +asks: C.Asks(y, lq, fs, Sp.Tree.count(xs), x, a, zs), +place: C.Place(y, q, lq, ks, us, w, G.Most(g)), +space: C0.Space(y, q, lq, ks, w, x, m, r, g, new, old, ws, xs, zs), +within: Lm.Within(lq, Nat.add(Mk.Size(new), Mk.Size(old))), +arrays: C.Arrays(m, g, xs, zs, ds)) -> C0.Collected(y, q, lq, ks, us, fs, w, x, m, r, g, ws, xs, zs, a, f, ds):
  collect.with(Cl.Steps.of(g), y, q, lq, ks, us, fs, w, x, xs, zs, a, f, ds, m, r, g, new, old, ws, asks, place, space, within, arrays, Cl.much.of(g), Cl.steps.of(g))
