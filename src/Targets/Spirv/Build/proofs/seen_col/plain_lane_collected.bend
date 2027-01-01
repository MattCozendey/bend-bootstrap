# lane_collected.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/low_seen.bend). Made by handover/inside/seen_col.py

import Base
import ../../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../../Compiler/Runtime/proofs/lane_collected.bend as Me0
import ./plain_lane_reserve.bend as Rv0
import ../../../../../Compiler/Runtime/proofs/lane_collect.bend as C
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../../Compiler/Runtime/proofs/gc_reserve.bend as Rs
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/lane_reserve.bend as Rv
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/low_seen.bend as Gv9
import ../../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh
import ../../../../../Compiler/Runtime/proofs/gc_sim.bend as Sm
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Compiler/Runtime/proofs/lane_gather.bend as G
import ../../../../../Compiler/Runtime/proofs/gc_tidy.bend as Ti
import ./plain_lane_collect.bend as C0
import ../../../../../Compiler/Runtime/proofs/gc_marks.bend as Mk
import ../../../../../Compiler/Runtime/proofs/gc_collect.bend as Cl
import ../../../../../Compiler/Runtime/proofs/lane_sweep.bend as Sw
import ./plain_lane_rooted.bend as Ro0
import ../../../../../Compiler/Runtime/proofs/lane_rooted.bend as Ro
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_reach.bend as Re
import ../../../../../Compiler/Runtime/proofs/gc_room.bend as Rm
import ../../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../../Compiler/Runtime/proofs/lane_hold.bend as H
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/lane_code.bend as Lc
import ../../../../../Compiler/Native/proofs/view.bend as Nv
import ./plain_lane_gather.bend as G0
import ../../../../../Compiler/Runtime/proofs/gc_gather.bend as Ga
import ../../../../../Compiler/Runtime/proofs/gc_major.bend as Mj
import ../../../../../Compiler/Runtime/proofs/lane_major.bend as Mr
import ../../../../../Compiler/Runtime/proofs/gc_kept.bend as Ke
import ./plain_gc_spec.bend as Sp0
import ./plain_lane_tidied.bend as Td0
import ./plain_gc_steps.bend as St0
import ../../../../../Compiler/Runtime/proofs/gc_locals.bend as Lo
import ../../../../../Compiler/Select/impl.bend as Sel
import ./plain_lane_code.bend as Lc0
import ../../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../../Compiler/Runtime/proofs/gc_steps.bend as St
import ./plain_lane_whole.bend as W0
import ../../../../../Compiler/Runtime/proofs/gc_copy.bend as Cp
import ../../../../../Compiler/Runtime/proofs/lane_whole.bend as W
import ./plain_gc_copy.bend as Cp0
import ../../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ./plain_gc_back.bend as Bk0
import ../../../../../Compiler/Runtime/proofs/lane_back.bend as Ba
import ../../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp

def pre.fits(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: R.Places, +lq: Sp.Lim, +al: Lm.Alone(lq, y, q), +us: Me0.Words(), +placed: R.Placed(us, q), +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Rt.Rt.reserve()}) == Some{Rv.Reserve.fun()} : Maybe<&2, Nt.Fun>}, +n: Nat, +m: Me0.Words(),
  r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), fit: C.Fits(y, q, r, new, old), +b: Sp.Lim.bounds(y, lq, r)) ->
  Hp.Ex(Rs.Pre, p => Sp.And(Rv.Pre.is(y, q, lq, new, old, Rs.Regs.from(r), Rs.Regs.to(r), Rs.Regs.full(r), Sp.Regs.end(r), p), {Rv0.Reserve(own9, 1n+k, n, m, r, g, us, fs) == Rv0.From(own9, k, n, m, Rv.Pre.regs(q, p, r), g, us, fs) : Nt.Res})):
  match r fit:
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next} Inl{Tuple{e, Tuple{fn, Tuple{ho, Tuple{fo, te}}}}}:
      Rv0.pre.nursery(own9, k, y, fine, q, lq, al, us, placed, fs, found, n, m, hp, lim, from, to, top, full, end, next, g, new, old, e, fn, ho, fo, te, b)
    case Sp.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next} Inr{Tuple{ne, Tuple{hs, Tuple{_, Tuple{en, Tuple{fo, Tuple{x, Tuple{te, _}}}}}}}}:
      Rv0.pre.room(own9, k, y, fine, q, lq, al, us, placed, fs, found, n, m, hp, lim, from, to, top, full, end, next, g, new, old, ne, hs, en, fo, x, te, b)

def Lane(+own9: Gv9.Low, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +vs: Me0.Words(), +w: Nat, +most: Nat) -> Data:
  +base = Nat.add(Rl.Watch.back(), w)
  Sp.And(Sp.And(R.Placed(us, q), Sp.And(R.Placed(vs, q2), {Nt.Wds.get(us, 11n) == Some{Nt.Wd.adr{base}} : Maybe<&2, Nt.Wd>})), Sp.And(Lm.Alone(lq, y, q), Sp.And(Sp.And(Sp.Le(Gv9.Lo(own9), w), Sp.And(Sp.Le(base, Lm.Start(q)), Sp.And(Sp.Le(base, Lm.Old(q)), Sp.And(Sp.Le(base, Lm.Old(q2)), Sp.Le(Lm.Old(q), Lm.Old(q2)))))),
    Sp.And(Sp.And(Sh.Cells(ks), Sh.High(ks)), Sp.And(Hp.Spots.apart(ks, w, Rl.Watch.back()), Hp.Ex(Nat, e => Sm.Spots.far(ks, Lm.Start(q), e, Lm.Old(q), most)))))))

def Given(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +vs: Me0.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words()) -> Data:
  Sp.And(C.Asks(y, lq, fs, Sp.Tree.count(xs), x, a, zs), Sp.And(Lane(own9, y, q, q2, lq, ks, us, vs, w, G.Most(g)), Sp.And(C.State(y, lq, ks, w, x, m, r, g, new, old, ws, xs, zs), Sp.And(C.Arrays(m, g, xs, zs, ds), Ti.Much(g, k)))))

def Side(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words()) -> Data:
  Sp.And(C.Asks(y, lq, fs, Sp.Tree.count(xs), x, a, zs), Sp.And(C0.Place(own9, y, q, lq, ks, us, w, G.Most(g)), Sp.And(C.Space(y, q, lq, ks, w, x, m, r, g, new, old, ws, xs, zs), Sp.And(Lm.Within(lq, Nat.add(Mk.Size(new), Mk.Size(old))), Sp.And(C.Arrays(m, g, xs, zs, ds), Ti.Much(g, k))))))

def reserve.of(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +side: Side(own9, k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws)) -> Rv0.Reserved(own9, y, q, lq, 2n+k, Me0.Count(x, xs, zs), Me0.Told(m, w, x, xs, zs), r, g, us, new, old, fs):
  ((+fine, (+wide, ((+lnew, +found), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, _), (+al, ((_, (_, (+bo, _))), _))),
    ((+fit, (+pg, (+ok, (_, ((+grants, +bounds), _))))), (_, (_, +much))))) = side
  +n = Me0.Count(x, xs, zs)
  +m1 = Me0.Told(m, w, x, xs, zs)
  Rv0.reserved(own9, k, y, fine, q, lq, al, us, placed, Rt.Runtime.funs.of(y), fs, (Sw.funs.self(y), lnew), n, Me0.few.le(lq, n, C.Kept.most(zs, x), few, Me0.count.kept(x, xs, zs, hn, hx)), m1, r, g, new, old, pg, ok, Ti.enough.much(g, k, much), Cl.bound.of(y, lq, m, r, g, (grants, bounds)), bo,
    pre.fits(own9, 1n+k, y, fine, q, lq, al, us, placed, fs, Rv.found.reserve(y, fs, lnew, wide), n, m1, r, g, new, old, fit, bounds))

def Placed.all(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +vs: Me0.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +hp: Nat, +top: Nat, +h: Hp.Eng) -> Data:
  Sp.And(Ro0.Nums(own9, w, Lm.Start(q), hp, Lm.Old(q), top, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), G.Most(h)), Ro.Cells(new, old, ks, w, Lm.Start(q), hp, Lm.Old(q), top, Sp.Wd.place(Rs.Regs.from(r)), G.Most(h)))

def placed.all(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +vs: Me0.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +given: Given(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +up: Me0.Given.up(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1), +or: Me0.Order(q, hp, top)) -> Placed.all(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h):
  ((+fine, (+wide, ((+lnew, +found), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, (+placed2, +e11)), (+al, ((+four, (+base, (+bo1, +bo2))), ((+ck, +hk), (+ak, +far))))),
    ((+pg, (+ok, (+sp, ((+grants, +bounds), (+marks, (+seez, +seex)))))), ((+flat, (+vx, +vz)), +much)))) = given
  ((+fn, (+ho, (+fo, (+te, +rt)))), (+pg1, (+gr, (+ee, +le)))) = up
  (+sh, +oa) = or
  ((four, ((base, bo1), (sh, (oa, (Me0.small.keep(x, xs, zs, hn, hx), K.le.trans(Nat.add(Sp.Tree.count(C.Keep(x, xs, zs)), Nat.add(Sp.Tree.count(xs), top)), end1, G.Most(h), Me0.roots.end(Nat.sub(hp, Lm.Start(q)), Sp.Tree.count(C.Keep(x, xs, zs)), Sp.Tree.count(xs), top, end1, le), Rm.end.most(h, end1, Re.engine.later(g, h, gr, ok), pg1))))))),
    (fn, (Wr.old.aged(Rs.Regs.from(r), Rs.Regs.to(r), old, Lm.Old(q), top, fo), (ak, (%Equal.sym(Nat, G.Most(h), G.Most(g), Me0.most.eq(g, h, gr)) : Hp.Ex(Nat, e => Sm.Spots.far(ks, Lm.Start(q), e, Lm.Old(q), _)); far)))))

def rooted.all(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +vs: Me0.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +given: Given(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +hp: Nat, +top: Nat, +h: Hp.Eng, +all: Placed.all(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h)) -> Me0.Rooted.all(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top):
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
  +same = {Ro0.rooted.same(own9, new, old, ks, ws, n, len, m, w, j, top, Lm.Start(q), hp, Lm.Old(q), Sp.Wd.place(Rs.Regs.from(r)), G.Most(h), nums, cells) : H.Same(new, old, ks, m, m2)}
  +e1 = {Ro.rooted.ws(ws, n, len, m, w, j, top) : {Hp.Mem.words(n, m2, top) == ws : Me0.Words()}}
  +e2 = {Ro.rooted.zs(ws, n, m, w, j, top, je) : {Hp.Mem.words(j, m2, Nat.add(n, top)) == Hp.Mem.words(j, m, 1n+w) : Me0.Words()}}
  +two = {four : Sp.Le(Gv9.Lo(own9), w)}
  (same, (Ro.rooted.marks(ws, n, m, w, Sp.Tree.count(zs), x, j, top, bt, marks), ((e1, e2), (Ro.rooted.sees(new, old, ks, ws, m, m2, w, top, xs, C.Keep(x, xs, zs), same, e1, e2, seex, Ro.take.sees(Lc.Keep(x, n, Sp.Tree.count(zs)), zs, m, new, old, ks, 1n+w, seez)),
    Me0.filled.flat(m, w, ws, n, j, top, Gv9.two(own9, top, K.le.trans(Gv9.Lo(own9), w, top, two, wt)), Gv9.two(own9, w, two))))))

def before.of(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +side: Side(own9, k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +up: Me0.Given.up(k, y, q, q, lq, ks, us, us, Lm.Nothing(), fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1), +ap: Me0.Apart.order(q, hp), +ro: Me0.Rooted.all(k, y, q, q, lq, ks, us, us, Lm.Nothing(), fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top), +c: Nat) ->
  G0.Before(own9, k, y, q, lq, Nt.Mem.get(m, Nt.Flat.at()), False{}, C.Marked(ks, w), Me0.Roots(x, xs, zs), top, Me0.Filled(m, w, x, xs, zs, ws, top), Rs.Regs.full(r), Sp.Wd.place(Rs.Regs.from(r)), c, hp, Rs.Regs.full(r), end1, h, new, old):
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
      Re.bound.later(y, lq, g, h, full, gr, Cl.bound.of(y, lq, m, r, g, (grants, bounds)))))))),
    ((K.le.trans(Gv9.Lo(own9), w, st, four, K.le.trans(w, Nat.add(Rl.Watch.back(), w), st, L.le.up(Rl.Watch.back(), w), base)), (fn, (Wr.old.aged(Rs.Regs.from(r), Rs.Regs.to(r), old, o, top, fo), hpo))),
      (Me0.before.end(used, Sp.Tree.count(Me0.Roots(x, xs, zs)), Me0.Count(x, xs, zs), top, end1, Me0.roots.count(x, xs, zs), le), ((Ga.rooted.later(y, lq, used, top, full, end, end1, rt, ee), within), (K.le.refl(full), (sees, (fl, (Unit{},
        (%Equal.sym(Nat, G.Most(h), G.Most(g), max) : Sm.Spots.far(C.Marked(ks, w), st, hp, o, _); Me0.marked.far(ks, w, st, hp, o, G.Most(g), so, Me0.base.marks(w, st, base), Me0.far.hi(ks, st, sl, hp, o, G.Most(g), ho, far)))))))))))

def known.of(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +side: Side(own9, k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws)) -> G.Known(y, q, lq, fs, Mr.Major.fun(y), us, C.Marked(ks, w), Me0.Roots(x, xs, zs), a):
  ((+fine, (_, ((+lnew, _), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, (+e6, (_, +ez))), (+al, ((+four, _), ((+ck, +hk), _)))), _)) = side
  +n = Sp.Tree.count(Me0.Roots(x, xs, zs))
  (fine, (lnew, ((Me0.few.le(lq, n, C.Kept.most(zs, x), few, (%Equal.sym(Nat, n, Me0.Count(x, xs, zs), Me0.roots.count(x, xs, zs)) : Sp.Le(_, C.Kept.most(zs, x)); Me0.count.kept(x, xs, zs, hn, hx))), (asked, ask)), (placed, (e6, ((al, ez), (ck, (Gv9.four(own9, w, four), (Gv9.four(own9, Nat.add(959n, w), K.le.trans(Gv9.Lo(own9), w, Nat.add(959n, w), four, L.le.up(959n, w))), hk)))))))))

def valid.of(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +vs: Me0.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +given: Given(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws)) -> Ke.Valid(Me0.Roots(x, xs, zs), ds):
  ((+fine, (+wide, ((+lnew, +found), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, (+placed2, +e11)), (+al, ((+four, (+base, (+bo1, +bo2))), ((+ck, +hk), (+ak, +far))))),
    ((+pg, (+ok, (+sp, ((+grants, +bounds), (+marks, (+seez, +seex)))))), ((+flat, (+vx, +vz)), +much)))) = given
  H.valid.app(xs, C.Keep(x, xs, zs), ds, Ro.all.lists(xs, m, new, old, ks, ws, seex), vx, Me0.take.valid(Lc.Keep(x, Sp.Tree.count(xs), Sp.Tree.count(zs)), zs, ds, vz))

def Tidied.up(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +vs: Me0.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat) -> Data:
  +r1 = Me0.Regs.up(q, hp, top, Me0.Count(x, xs, zs), r, end1)
  +m2 = Me0.Filled(m, w, x, xs, zs, ws, top)
  Sp.And(Sp.And(Hp.Spots.same(Lm.Aim.ps(ex), m, m2), Lm.Off(ex, w, Rl.Watch.back())), Me0.Tidied(y, q2, lq, Hp.Eng.max(h), ds, C.Marked(ks, w), us, vs, ex, h, Me0.Roots(x, xs, zs), a, m2, top, Sp0.Fn.run(own9, 4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Lc.Tidy.words(top, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), a, Rs.Regs.full(r1)), Lm.St(m2, r1, h, us), fs)))

def tidied.as(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +hp0: Nat, +lim0: Nat, +from: Nt.Wd, +to: Nt.Wd, +top0: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +fo: Sp.Regs.aged(from, to, old, Lm.Old(q), top),
  h1: Td0.Tidied(own9, 4n+k, y, q, lq, ds, C.Marked(ks, w), fs, us, Me0.Roots(x, xs, zs), a, top, full, Me0.Filled(m, w, x, xs, zs, ws, top), G.Gather.regs(q, Sp.Wd.place(from), Sp.Wd.place(to), hp, Nat.add(Sp.Tree.count(Me0.Roots(x, xs, zs)), top), full, end1, next), h)) ->
  Tidied.up(own9, k, y, q, q, lq, ks, us, us, Lm.Nothing(), fs, w, x, xs, zs, a, ds, m, Sp.Regs{hp0, lim0, from, to, top0, full, end, next}, g, new, old, ws, hp, top, h, end1):
  (+e1, (+e2, _)) = fo
  +n = Me0.Count(x, xs, zs)
  +m2 = Me0.Filled(m, w, x, xs, zs, ws, top)
  %Equal.sym(Nt.Wd, from, Nt.Wd.adr{Sp.Wd.place(from)}, e1) : Sp.And(Sp.And(Unit, Unit), Me0.Tidied(y, q, lq, Hp.Eng.max(h), ds, C.Marked(ks, w), us, us, Lm.Nothing(), h, Me0.Roots(x, xs, zs), a, m2, top, Sp0.Fn.run(own9, 4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Ti.Words(top, n, a, full), Lm.St(m2, Sp.Regs{hp, Lm.Lim(q), _, to, Nat.add(n, top), full, end1, next}, h, us), fs)))
  %Equal.sym(Nt.Wd, to, Nt.Wd.adr{Sp.Wd.place(to)}, e2) : Sp.And(Sp.And(Unit, Unit), Me0.Tidied(y, q, lq, Hp.Eng.max(h), ds, C.Marked(ks, w), us, us, Lm.Nothing(), h, Me0.Roots(x, xs, zs), a, m2, top, Sp0.Fn.run(own9, 4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Ti.Words(top, n, a, full), Lm.St(m2, Sp.Regs{hp, Lm.Lim(q), Nt.Wd.adr{Sp.Wd.place(from)}, _, Nat.add(n, top), full, end1, next}, h, us), fs)))
  %Me0.roots.count(x, xs, zs) : Sp.And(Sp.And(Unit, Unit), Me0.Tidied(y, q, lq, Hp.Eng.max(h), ds, C.Marked(ks, w), us, us, Lm.Nothing(), h, Me0.Roots(x, xs, zs), a, m2, top, Sp0.Fn.run(own9, 4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Ti.Words(top, _, a, full), Lm.St(m2, Sp.Regs{hp, Lm.Lim(q), Nt.Wd.adr{Sp.Wd.place(from)}, Nt.Wd.adr{Sp.Wd.place(to)}, Nat.add(_, top), full, end1, next}, h, us), fs)))
  ((Unit{}, Unit{}), Me0.tidied.kept(y, q, lq, Hp.Eng.max(h), ds, C.Marked(ks, w), us, h, Me0.Roots(x, xs, zs), a, m2, top, Sp0.Fn.run(own9, 4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Ti.Words(top, Sp.Tree.count(Me0.Roots(x, xs, zs)), a, full), Lm.St(m2, Sp.Regs{hp, Lm.Lim(q), Nt.Wd.adr{Sp.Wd.place(from)}, Nt.Wd.adr{Sp.Wd.place(to)}, Nat.add(Sp.Tree.count(Me0.Roots(x, xs, zs)), top), full, end1, next}, h, us), fs), h1))

def tidied.with(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +side: Side(own9, k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +up: Me0.Given.up(k, y, q, q, lq, ks, us, us, Lm.Nothing(), fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1), +sp1: Sp.Le(Rt.Layout.pages(y), Hp.Eng.pages(h)), +so1: Sp.Le(1n+Rt.Layout.start(y), Lm.Old(q)), +before: G0.Before(own9, k, y, q, lq, Nt.Mem.get(m, Nt.Flat.at()), False{}, C.Marked(ks, w), Me0.Roots(x, xs, zs), top, Me0.Filled(m, w, x, xs, zs, ws, top), Rs.Regs.full(r), Sp.Wd.place(Rs.Regs.from(r)), Sp.Wd.place(Rs.Regs.to(r)), hp, Rs.Regs.full(r), end1, h, new, old),
  +much: Ti.Much(h, k), +vd: Ke.Valid(Me0.Roots(x, xs, zs), ds), +flat: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, Hp.Eng.max(h)), +fo: Sp.Regs.aged(Rs.Regs.from(r), Rs.Regs.to(r), old, Lm.Old(q), top), +sk9: Gv9.Kin(Gv9.Low.shut(own9), ks, 0n, Lm.Start(q), hp, Lm.Old(q))) -> Tidied.up(own9, k, y, q, q, lq, ks, us, us, Lm.Nothing(), fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1):
  match r side up before fo:
    case Sp.Regs{+hp0, +lim0, +from, +to, +top0, +full, +end, +next} +gv _ +bf +fo0:
      tidied.as(own9, k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, hp, top, h, end1, hp0, lim0, from, to, top0, full, end, next, fo0, Td0.tidy.lane(own9, k, y, q, lq, Nt.Mem.get(m, Nt.Flat.at()), ds, C.Marked(ks, w), fs, us, Me0.Roots(x, xs, zs), a, known.of(own9, k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, Sp.Regs{hp0, lim0, from, to, top0, full, end, next}, g, new, old, ws, gv), top, Me0.Filled(m, w, x, xs, zs, ws, top), full, Sp.Wd.place(from), Sp.Wd.place(to), hp, full, end1, next, h, new, old,
        sp1, so1, bf, much, flat, vd, Gv9.kin.right(Gv9.Low.shut(own9), [Sp.Spot{w, 1n}, Sp.Spot{Nat.add(959n, w), 1n}], ks, 0n, Lm.Start(q), hp, Lm.Old(q), sk9)))

def tidied.of(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +side: Side(own9, k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +up: Me0.Given.up(k, y, q, q, lq, ks, us, us, Lm.Nothing(), fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1), +ap: Me0.Apart.order(q, hp), +ro: Me0.Rooted.all(k, y, q, q, lq, ks, us, us, Lm.Nothing(), fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top), +sk9: Gv9.Kin(Gv9.Low.shut(own9), ks, Nat.add(Rl.Watch.back(), w), Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q))) -> Tidied.up(own9, k, y, q, q, lq, ks, us, us, Lm.Nothing(), fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1):
  ((_, (_, (_, ((+hn, _), _)))), ((_, (_, ((_, (_, (_, +so1))), _))), ((_, (_, (_, (+sp, (_, (_, (_, +seex))))))), (_, ((+flat, (+vx, +vz)), +much))))) = side
  ((_, (+ho, (+fo, _))), (_, (+gr, _))) = up
  (_, (+pp, _)) = gr
  +before = {before.of(own9, k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, side, hp, top, h, end1, up, ap, ro, Sp.Wd.place(Rs.Regs.to(r))) : G0.Before(own9, k, y, q, lq, Nt.Mem.get(m, Nt.Flat.at()), False{}, C.Marked(ks, w), Me0.Roots(x, xs, zs), top, Me0.Filled(m, w, x, xs, zs, ws, top), Rs.Regs.full(r), Sp.Wd.place(Rs.Regs.from(r)), Sp.Wd.place(Rs.Regs.to(r)), hp, Rs.Regs.full(r), end1, h, new, old)}
  tidied.with(own9, k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, side, hp, top, h, end1, up, K.le.trans(Rt.Layout.pages(y), Hp.Eng.pages(g), Hp.Eng.pages(h), sp, pp), so1, before, Cl.much.later(g, h, k, gr, much), H.valid.app(xs, C.Keep(x, xs, zs), ds, Ro.all.lists(xs, m, new, old, ks, ws, seex), vx, Me0.take.valid(Lc.Keep(x, Sp.Tree.count(xs), Sp.Tree.count(zs)), zs, ds, vz)), (%Equal.sym(Nat, Hp.Eng.max(h), Hp.Eng.max(g), Re.max.later(g, h, gr)) : A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, _); flat), fo, Gv9.kin.less(Gv9.Low.shut(own9), ks, Nat.add(Rl.Watch.back(), w), Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q), 0n, hp, Lm.Old(q), K.le.of_zero(Nat.add(Rl.Watch.back(), w)), ho, K.le.refl(Lm.Old(q)), sk9))

# Rt.collect has no mark
def collect.no(few: Bool, +n: Nat) -> {Ck.Is.bulk(Nt.Fn.rt{Sel.Rt.collect.if(few, n)}) == False{} : Bool}:
  match few:
    case True{}:
      {==}
    case False{}:
      {==}

def code.of(+own9: Gv9.Low, +n: Nat, +ws: Me0.Words(), +len: {Nv.Wds.length(ws) == n : Nat}, +a: Nat, +f: Nt.Fn, +s: Nt.State, +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, Nt.Fn.rt{Sel.Rt.collect(n)}) == Some{Lc.Collect.fun(n)} : Maybe<&2, Nt.Fun>}, +p: Nat) ->
  {Sp0.Fn.run(own9, p, Nt.Fn.rt{Sel.Rt.collect(n)}, Lc.Ls(ws, a, f, Nil{}), s, fs) == Gv9.Ins.run(own9, p, Lc.Code.all(n), Lc.Ls(ws, a, f, Nil{}), s, fs) : Nt.Res}:
  St0.free.code(own9, Lc.Collect.fun(n), p, Lc.Ls(ws, a, f, Nil{}), s, fs, found,
    (%Equal.sym(Nat, Nv.Wds.length(Lc.Ls(ws, a, f, Nil{})), 2n+n, Lo.len.two(ws, n, Nt.Wd.num{a}, Nt.Wd.hdr{0n, f}, len)) : {Nat.is_eq(2n+n, _) == True{} : Bool}; K.eq.refl(n) : {Nat.is_eq(2n+n, Nv.Wds.length(Lc.Ls(ws, a, f, Nil{}))) == True{} : Bool}), collect.no(Nat.is_lt(n, 25n), n))

def run.of(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +vs: Me0.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +given: Given(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +f: Nt.Fn, +be: Sp.Le(Nat.add(Rl.Watch.back(), w), Sp.Regs.end(r)), +v: Nt.Wd, +t: Nt.State, +run: {Rv0.Reserve(own9, 2n+k, Me0.Count(x, xs, zs), Me0.Told(m, w, x, xs, zs), r, g, us, fs) == Nt.Res.ret{v, t} : Nt.Res}, +res: Nt.Res, +p: Nat,
  next: Lc0.Ends(own9, p, 4n+k, Lc.Code.saved(Sp.Tree.count(xs)), Me0.Locals.of(f, w, x, xs, zs, a, ws, [v]), t, fs, res), +sk9: Gv9.Kin(Gv9.Low.shut(own9), ks, Nat.add(Rl.Watch.back(), w), Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q))) -> St.Later(p, 4n+k, C0.Collect(own9, 1n+p, Sp.Tree.count(xs), ws, a, f, m, r, g, us, fs), res):
  ((+fine, (+wide, ((+lnew, +found), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, (+placed2, +e11)), (+al, ((+four, (+base, (+bo1, +bo2))), ((+ck, +hk), (+ak, +far))))),
    ((+pg, (+ok, (+sp, ((+grants, +bounds), (+marks, (+seez, +seex)))))), ((+flat, (+vx, +vz)), +much)))) = given
  +n = Sp.Tree.count(xs)
  +c = Me0.Count(x, xs, zs)
  +end = Sp.Regs.end(r)
  +cap = En.cap.of(g, end, ok, pg)
  +len = {Ro.all.count(xs, m, new, old, ks, ws, seex) : {Nv.Wds.length(ws) == n : Nat}}
  +s = Lm.St(m, r, g, us)
  Lc.ends.eq(p, 4n+k, C0.Collect(own9, 1n+p, n, ws, a, f, m, r, g, us, fs), Gv9.Ins.run(own9, 1n+p, Lc.Code.all(n), Lc.Ls(ws, a, f, Nil{}), s, fs), res, code.of(own9, n, ws, len, a, f, s, fs, found, 1n+p),
    Lc0.ends.all(own9, p, 4n+k, n, ws, len, a, f, w, Sp.Tree.count(zs), x, m, r, g, us, fs, end, pg, cap, be, four, e11, marks, Me0.x.le(x, hx), Me0.room.sub(n, x, hn, hx), Sp.Tree.count(C.Keep(x, xs, zs)), Me0.keep.count(x, xs, zs), Me0.count.fits(c, w, end, Me0.count.small(x, xs, zs, hn, hx), be, cap),
      v, t, res, Lc.later.up(p, 2n+k, 4n+k, Rv0.Reserve(own9, p, c, Me0.Told(m, w, x, xs, zs), r, g, us, fs), Nt.Res.ret{v, t}, L.le.up(2n, 2n+k), St0.later(own9, p, 2n+k, Nt.Fn.rt{Rt.Rt.reserve()}, [Nt.Wd.num{c}], Lm.St(Me0.Told(m, w, x, xs, zs), r, g, us), fs, v, t, run)), next, Gv9.lane.watched(own9, ks, w, Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q), ak, sk9)))

def copy.lane(+own9: Gv9.Low, +p: Nat, +k: Nat, +y: Rt.Layout, +q: R.Places, +us: Me0.Words(), +placed: R.Placed(us, q), +fs: List<&2, Nt.Fun>, +lnew: Sp.Funs.in(W.Funs(y), fs), +n: Nat, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +a: Nat, +b: Nat,
  run: {Sp0.Fn.run(own9, k, Nt.Fn.rt{Rt.Rt.copy()}, [Nt.Wd.adr{a}, Nt.Wd.adr{b}, Nt.Wd.num{n}], Hp.State.of(m, r, g), Rt.Runtime.funs.of(y)) == Cp.Done(n, m, r, g, a, b) : Nt.Res}) ->
  St.Later(p, k, Sp0.Fn.run(own9, p, Nt.Fn.rt{Rt.Rt.copy()}, [Nt.Wd.adr{a}, Nt.Wd.adr{b}, Nt.Wd.num{n}], Lm.St(m, r, g, us), fs), Nt.Res.ret{Nt.Wd.num{0n}, Lm.St(Cp.Copied(n, m, a, b), r, g, us)}):
  +ws = {[Nt.Wd.adr{a}, Nt.Wd.adr{b}, Nt.Wd.num{n}] : Me0.Words()}
  St0.later(own9, p, k, Nt.Fn.rt{Rt.Rt.copy()}, ws, Lm.St(m, r, g, us), fs, Nt.Wd.num{0n}, Lm.St(Cp.Copied(n, m, a, b), r, g, us), W0.lane.ret(own9, 9n, k, ws, m, r, g, us, q, placed, y, Rt.Runtime.funs.of(y), fs, (Sw.funs.self(y), lnew), {==}, Cp.Done(n, m, r, g, a, b), run))

def saved.of(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +vs: Me0.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +given: Given(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +f: Nt.Fn, +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +up: Me0.Given.up(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1), +or: Me0.Order(q, hp, top), +v2: Nt.Wd, +t2: Nt.State,
  +run: {Sp0.Fn.run(own9, 4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Lc.Tidy.words(top, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), a, Rs.Regs.full(Me0.Regs.up(q, hp, top, Me0.Count(x, xs, zs), r, end1))), Lm.St(Me0.Filled(m, w, x, xs, zs, ws, top), Me0.Regs.up(q, hp, top, Me0.Count(x, xs, zs), r, end1), h, us), fs) == Nt.Res.ret{v2, t2} : Nt.Res}, +res: Nt.Res, +p: Nat,
  next: Lc0.Ends(own9, p, 4n+k, Lc.Code.tidied(Sp.Tree.count(xs)), Me0.Locals.of(f, w, x, xs, zs, a, ws, [Nt.Wd.adr{top}, Nt.Wd.num{0n}, v2]), t2, fs, res), +sk9: Gv9.Kin(Gv9.Low.shut(own9), ks, Nat.add(Rl.Watch.back(), w), Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q))) ->
  Lc0.Ends(own9, p, 4n+k, Lc.Code.saved(Sp.Tree.count(xs)), Me0.Locals.of(f, w, x, xs, zs, a, ws, [Nt.Wd.adr{top}]), Lm.St(Me0.Told(m, w, x, xs, zs), Me0.Regs.up(q, hp, top, Me0.Count(x, xs, zs), r, end1), h, us), fs, res):
  ((+fine, (+wide, ((+lnew, +found), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, (+placed2, +e11)), (+al, ((+four, (+base, (+bo1, +bo2))), ((+ck, +hk), (+ak, +far9))))),
    ((+pg, (+ok, (+sp, ((+grants, +bounds), (+marks, (+seez, +seex)))))), ((+flat, (+vx, +vz)), +much)))) = given
  (_, (+pg1, (+gr, (_, +le)))) = up
  ((+sa, _), +od9) = or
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
  +tt = {K.le.trans(Gv9.Lo(own9), w, top, four, wt) : Sp.Le(Gv9.Lo(own9), top)}
  +cj = {K.le.trans(Me0.Count(x, xs, zs), Nat.add(Nat.sub(hp, Lm.Start(q)), Nat.add(Me0.Count(x, xs, zs), top)), end1, K.le.trans(Me0.Count(x, xs, zs), Nat.add(Me0.Count(x, xs, zs), top), Nat.add(Nat.sub(hp, Lm.Start(q)), Nat.add(Me0.Count(x, xs, zs), top)), K.le.add(Me0.Count(x, xs, zs), top), L.le.up(Nat.sub(hp, Lm.Start(q)), Nat.add(Me0.Count(x, xs, zs), top))), le) : Sp.Le(Me0.Count(x, xs, zs), end1)}
  Lc0.ends.saved(own9, p, 4n+k, n, ws, Ro.all.count(xs, m, new, old, ks, ws, seex), a, f, w, j, top, m1, r1, h, us, fs, end1, pg1, nt, tt, Ft.below(Nat.add(n, top), end1, cap, nt), Ft.below(Me0.Count(x, xs, zs), end1, cap, cj),
    copy.lane(own9, p, 4n+k, y, q, us, placed, fs, lnew, j, mp, r1, h, 1n+w, Nat.add(n, top), Cp0.copy.run(own9, 4n+k, j, mp, r1, h, Rt.Runtime.funs.of(y), Me0.copy.found(y), 1n+w, Nat.add(n, top), end1, pg1, cap, (Me0.frames.below(w, j, Lm.Start(q), top, n, Me0.small.keep(x, xs, zs, hn, hx), base, sa), all), K.le.trans(Gv9.Lo(own9), top, Nat.add(n, top), tt, L.le.up(n, top)),
      Me0.steps.for(h, k, j, end1, ok1, pg1, Cl.much.later(g, h, k, gr, much), je), K.le.trans(Gv9.Lo(own9), w, 1n+w, four, L.le.up(1n, w)), Gv9.lane.high(own9, ks, Nat.add(Rl.Watch.back(), w), Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Start(q), Lm.Old(q), Nat.mul(Hp.Eng.max(g), Nt.Page.words()), Nat.add(n, top), j, far9, sk9, K.le.trans(Lm.Old(q), top, Nat.add(n, top), od9, L.le.up(n, top)), K.le.trans(Nat.add(j, Nat.add(n, top)), end1, Nat.mul(Hp.Eng.max(g), Nt.Page.words()), all, Gv9.lane.most(g, h, end1, gr, ok1, pg1))), Gv9.lane.back(own9, ks, w, Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q), j, Lm.Start(q), Me0.small.keep(x, xs, zs, hn, hx), base, ak, sk9))), v2, t2, res, St0.later(own9, p, 4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Lc.Tidy.words(top, n, j, a, Rs.Regs.full(r1)), Lm.St(Me0.Filled(m, w, x, xs, zs, ws, top), r1, h, us), fs, v2, t2, run), next, Gv9.lane.high(own9, ks, Nat.add(Rl.Watch.back(), w), Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Start(q), Lm.Old(q), Nat.mul(Hp.Eng.max(g), Nt.Page.words()), top, n, far9, sk9, od9, K.le.trans(Nat.add(n, top), end1, Nat.mul(Hp.Eng.max(g), Nt.Page.words()), nt, Gv9.lane.most(g, h, end1, gr, ok1, pg1))))

def back.of(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +vs: Me0.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +given: Given(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +f: Nt.Fn, +top: Nat, +b: Nat, +m3: Me0.Words(), +rg: Sp.Regs, +h2: Hp.Eng, +ok2: En.Engine(h2), +pg2: {Sp.Regs.end(rg) == Nat.mul(Hp.Eng.pages(h2), Nt.Page.words()) : Nat}, +gr2: En.Grown(g, h2), +sb: Sp.Le(Lm.Old(q2), b), +all: Sp.Le(Nat.add(Sp.Tree.count(C.Keep(x, xs, zs)), Nat.add(Sp.Tree.count(xs), b)), Sp.Regs.end(rg)), +p: Nat, +sk9: Gv9.Kin(Gv9.Low.shut(own9), ks, Nat.add(Rl.Watch.back(), w), Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q))) ->
  Lc0.Ends(own9, p, 4n+k, Lc.Code.tidied(Sp.Tree.count(xs)), Me0.Locals.of(f, w, x, xs, zs, a, ws, [Nt.Wd.adr{top}, Nt.Wd.num{0n}, Nt.Wd.adr{b}]), Lm.St(m3, rg, h2, vs), fs, Lc0.Goes(own9, p, Sp.Tree.count(xs), f, b, Lm.St(Ba.Mem(m3, w, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), b), rg, h2, vs), Ba.Mem(m3, w, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), b), fs)):
  ((+fine, (+wide, ((+lnew, +found), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, (+placed2, +e11)), (+al, ((+four, (+base, (+bo1, (+bo2, +oq)))), ((+ck, +hk), (+ak, +far))))),
    ((+pg, (+ok, (+sp, ((+grants, +bounds), (+marks, (+seez, +seex)))))), ((+flat, (+vx, +vz)), +much)))) = given
  +n = Sp.Tree.count(xs)
  +j = Sp.Tree.count(C.Keep(x, xs, zs))
  +end = Sp.Regs.end(rg)
  +cap = {En.cap.of(h2, end, ok2, pg2) : Ft.Cap(Sp.Pages.most(), end)}
  +two = {Me0.sum.end(j, n, b, end, all) : Sp.And(Sp.Le(j, end), Sp.Le(Nat.add(n, b), end))}
  +je = {L.fst(Sp.Le(j, end), Sp.Le(Nat.add(n, b), end), two) : Sp.Le(j, end)}
  +nb = {L.snd(Sp.Le(j, end), Sp.Le(Nat.add(n, b), end), two) : Sp.Le(Nat.add(n, b), end)}
  Lc0.ends.back(own9, p, 4n+k, n, ws, Ro.all.count(xs, m, new, old, ks, ws, seex), a, f, w, j, top, b, m3, rg, h2, vs, fs, end, pg2, nb, Ft.below(Nat.add(n, b), end, cap, nb), Ba.Mem(m3, w, n, j, b),
    copy.lane(own9, p, 4n+k, y, q2, vs, placed2, fs, lnew, j, m3, rg, h2, Nat.add(n, b), 1n+w, Bk0.back.run(own9, 4n+k, j, m3, rg, h2, Rt.Runtime.funs.of(y), Me0.copy.found(y), Nat.add(n, b), 1n+w, end, pg2, cap, (Me0.frames.below(w, j, Lm.Old(q2), b, n, Me0.small.keep(x, xs, zs, hn, hx), bo2, sb), all),
      K.le.trans(Gv9.Lo(own9), w, 1n+w, four, L.le.up(1n, w)), Me0.steps.for(h2, k, j, end, ok2, pg2, Cl.much.later(g, h2, k, gr2, much), je), Gv9.lane.back(own9, ks, w, Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q), j, Lm.Start(q), Me0.small.keep(x, xs, zs, hn, hx), base, ak, sk9), Gv9.lane.high(own9, ks, Nat.add(Rl.Watch.back(), w), Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Start(q), Lm.Old(q), Nat.mul(Hp.Eng.max(g), Nt.Page.words()), Nat.add(n, b), j, far, sk9, K.le.trans(Lm.Old(q), b, Nat.add(n, b), K.le.trans(Lm.Old(q), Lm.Old(q2), b, oq, sb), L.le.up(n, b)), K.le.trans(Nat.add(j, Nat.add(n, b)), end, Nat.mul(Hp.Eng.max(g), Nt.Page.words()), all, Gv9.lane.most(g, h2, end, gr2, ok2, pg2))))), K.le.trans(Gv9.Lo(own9), w, b, four, K.le.trans(w, Nat.add(Rl.Watch.back(), w), b, L.le.up(Rl.Watch.back(), w), K.le.trans(Nat.add(Rl.Watch.back(), w), Lm.Old(q2), b, bo2, sb))), Gv9.lane.high(own9, ks, Nat.add(Rl.Watch.back(), w), Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Start(q), Lm.Old(q), Nat.mul(Hp.Eng.max(g), Nt.Page.words()), b, n, far, sk9, K.le.trans(Lm.Old(q), Lm.Old(q2), b, oq, sb), K.le.trans(Nat.add(n, b), end, Nat.mul(Hp.Eng.max(g), Nt.Page.words()), nb, Gv9.lane.most(g, h2, end, gr2, ok2, pg2))))

def Out.res(+own9: Gv9.Low, e: Me0.Out, +vs: Me0.Words(), +p: Nat, +f: Nt.Fn, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  match e:
    case Me0.Out.goes{+m, +r, +g, _, +ws, _, _}:
      Sp0.Wd.run(own9, p, Nt.Wd.hdr{0n, f}, ws, Lm.St(m, r, g, vs), fs)
    case Me0.Out.full{+m, +r, +g, +hs}:
      Nt.Res.ret{Nt.Status.memory(), Lm.St(m, r, g, hs)}

def Finished(+own9: Gv9.Low, +y: Rt.Layout, +q2: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +vs: Me0.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +ws: Me0.Words(), +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +f: Nt.Fn, +ds: List<&2, A.Blk>) -> Type:
  Sigma<&1, &1, Me0.Out, e => Sigma<&1, &1, Me0.Out.is(y, q2, lq, ks, us, vs, ex, w, x, m, g, ws, xs, zs, a, ds, e), u =>
    (@+p: Nat -> Sp.Runs(p, Hp.Eng.max(g), C0.Collect(own9, 1n+p, Sp.Tree.count(xs), ws, a, f, m, r, g, us, fs), Out.res(own9, e, vs, p, f, fs)))>>

def Done(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +vs: Me0.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +f: Nt.Fn) -> Type:
  Finished(own9, y, q2, lq, ks, us, vs, ex, fs, w, x, m, r, g, ws, xs, zs, a, f, ds)

def from.of(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +vs: Me0.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +given: Given(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +up: Me0.Given.up(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1), +ro: Me0.Rooted.all(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top)) ->
  Ba.From(y, q2, lq, ks, w, x, m, Me0.Filled(m, w, x, xs, zs, ws, top), top, g, h, ws, xs, C.Keep(x, xs, zs), new, old):
  ((+fine, (+wide, ((+lnew, +found), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, (+placed2, +e11)), (+al, ((+four, (+base, (+bo1, (+bo2, _)))), ((+ck, +hk), (+ak, +far))))),
    ((+pg, (+ok, (+sp, ((+grants, +bounds), (+marks, (+seez, +seex)))))), ((+flat, (+vx, +vz)), +much)))) = given
  (_, (_, (+gr, _))) = up
  (+same, (+mk, (+es, _))) = ro
  ((Gv9.four(own9, w, four), (bo2, Me0.small.keep(x, xs, zs, hn, hx))), ((ck, ak), (same, (mk, (es, ((seex, Ro.take.sees(Lc.Keep(x, Sp.Tree.count(xs), Sp.Tree.count(zs)), zs, m, new, old, ks, 1n+w, seez)), (sp, (gr, grants))))))))

def goes.pack(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +vs: Me0.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +b: Nat, +m3: Me0.Words(), +rg: Sp.Regs, +h2: Hp.Eng, +cs: Me0.Spots(), lands: Ba.Lands(y, q2, lq, ks, w, x, m, g, ws, xs, C.Keep(x, xs, zs), a, ds, b, m3, rg, h2, cs), +sy: Lm.Stay(ex, m, Ba.Mem(m3, w, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), b)),
  runs: @+p: Nat -> St.Later(p, 4n+k, C0.Collect(own9, 1n+p, Sp.Tree.count(xs), ws, a, f, m, r, g, us, fs), Lc0.Goes(own9, p, Sp.Tree.count(xs), f, b, Lm.St(Ba.Mem(m3, w, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), b), rg, h2, vs), Ba.Mem(m3, w, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), b), fs))) -> Done(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  (+y1, (+y2, +fact)) = lands
  +m4 = Ba.Mem(m3, w, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), b)
  (Me0.Out.goes{m4, rg, h2, cs, Hp.Mem.words(Sp.Tree.count(xs), m4, b), y1, y2}, ((fact, sy), +p => Cl.runs(p, 4n+k, Hp.Eng.max(g), C0.Collect(own9, 1n+p, Sp.Tree.count(xs), ws, a, f, m, r, g, us, fs), Lc0.Goes(own9, p, Sp.Tree.count(xs), f, b, Lm.St(m4, rg, h2, vs), m4, fs), steps, runs(p))))

def full.pack(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +vs: Me0.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +m3: Me0.Words(), +rg: Sp.Regs, +h2: Hp.Eng, +hs: Me0.Words(), +fact: Sp.And(En.Grown(g, h2), Sp.And({Hp.Lim.is_none(lq) == True{} : Bool}, Sp.And(En.Stopped(y, g, h2), Sh.Stays(ks, m, m3)))), +eh: Sp.And(Lm.Ways(ex, Lm.Was{m, 0n, 0n}, us, vs, hs, m3), Lm.Stay(ex, m, m3)),
  runs: @+p: Nat -> St.Later(p, 4n+k, C0.Collect(own9, 1n+p, Sp.Tree.count(xs), ws, a, f, m, r, g, us, fs), Nt.Res.ret{Nt.Status.memory(), Lm.St(m3, rg, h2, hs)})) -> Done(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  (Me0.Out.full{m3, rg, h2, hs}, ((fact, eh), +p => Cl.runs(p, 4n+k, Hp.Eng.max(g), C0.Collect(own9, 1n+p, Sp.Tree.count(xs), ws, a, f, m, r, g, us, fs), Nt.Res.ret{Nt.Status.memory(), Lm.St(m3, rg, h2, hs)}, steps, runs(p))))

def stay.back(+own9: Gv9.Low, ex: Lm.Aim, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +vs: Me0.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +k: Nat, +r: Sp.Regs, given: Given(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +m2: Me0.Words(), +m3: Me0.Words(), +rg: Sp.Regs, +cs: Me0.Spots(), +tp: Lm.Topped(q2, rg, cs), +b: Nat,
  sf: Hp.Spots.same(Lm.Aim.ps(ex), m, m2), af: Lm.Off(ex, w, Rl.Watch.back()), s3: Lm.Stay(ex, m2, m3)) -> Lm.Stay(ex, m, Ba.Mem(m3, w, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), b)):
  match ex given sf af s3:
    case Lm.Aim{_, _, False{}} _ _ _ _:
      Unit{}
    case Lm.Aim{_, +ps, True{}} Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{+hn, Tuple{+hx, _}}, _}}}}, Tuple{Tuple{_, Tuple{_, Tuple{Tuple{+four, Tuple{_, Tuple{_, Tuple{+bo2, _}}}}, _}}}, _}} s1 +ap s2:
      +n = Sp.Tree.count(xs)
      +j = Sp.Tree.count(C.Keep(x, xs, zs))
      +m4 = Ba.Mem(m3, w, n, j, b)
      Kp.same.trans(ps, m, m3, m4, Kp.same.trans(ps, m, m2, m3, s1, s2), Me0.same.third(ps, cs, m3, m4, Ba.back.same(cs, ps, m3, w, n, j, b, Lm.Old(q2), Rm.Top(rg), Ba.topped.aged(q2, rg, cs, tp), Gv9.four(own9, w, four), bo2, Me0.small.keep(x, xs, zs, hn, hx), ap)))

def goes.of(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +vs: Me0.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +given: Given(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +up: Me0.Given.up(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1), +or: Me0.Order(q, hp, top), +ro: Me0.Rooted.all(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top), +be: Sp.Le(Nat.add(Rl.Watch.back(), w), Sp.Regs.end(r)),
  +rs: {Rv0.Reserve(own9, 2n+k, Me0.Count(x, xs, zs), Me0.Told(m, w, x, xs, zs), r, g, us, fs) == Nt.Res.ret{Nt.Wd.adr{top}, Lm.St(Me0.Told(m, w, x, xs, zs), Me0.Regs.up(q, hp, top, Me0.Count(x, xs, zs), r, end1), h, us)} : Nt.Res}, +fl: Nt.Wd, +ys: Sp.Tree, +kept: Ke.Flat.kept(fl, Hp.Eng.max(h), ds, Me0.Roots(x, xs, zs), ys), +gr: En.Grown(g, h), +li: H.Lists(xs),
  +b: Nat, +m3: Me0.Words(), +rg: Sp.Regs, +h2: Hp.Eng, +cs: Me0.Spots(), +run: {Sp0.Fn.run(own9, 4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Lc.Tidy.words(top, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), a, Rs.Regs.full(Me0.Regs.up(q, hp, top, Me0.Count(x, xs, zs), r, end1))), Lm.St(Me0.Filled(m, w, x, xs, zs, ws, top), Me0.Regs.up(q, hp, top, Me0.Count(x, xs, zs), r, end1), h, us), fs) == Nt.Res.ret{Nt.Wd.adr{b}, Lm.St(m3, rg, h2, vs)} : Nt.Res},
  +got: Lm.Got.is(y, q2, lq, fl, False{}, C.Marked(ks, w), Lm.Was{Me0.Filled(m, w, x, xs, zs, ws, top), top, 0n}, h, ys, a, Rm.Got.goes{b, m3, rg, h2, cs}), +sf: Hp.Spots.same(Lm.Aim.ps(ex), m, Me0.Filled(m, w, x, xs, zs, ws, top)), +af: Lm.Off(ex, w, Rl.Watch.back()), +s3: Lm.Stay(ex, Me0.Filled(m, w, x, xs, zs, ws, top), m3), +sk9: Gv9.Kin(Gv9.Low.shut(own9), ks, Nat.add(Rl.Watch.back(), w), Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q))) -> Done(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  (_, ((+ob, _), (_, (+pg2, (+ok2, (+gr2, (_, (_, (_, (+low, (+topped2, (+te2, _)))))))))))) = got
  +le2 = K.le.trans(Nat.add(Sp.Tree.count(ys), b), Rm.Top(rg), Sp.Regs.end(rg), low, te2)
  +m2 = Me0.Filled(m, w, x, xs, zs, ws, top)
  +ec = {Equal.trans(Nat, Sp.Tree.count(ys), Sp.Tree.count(Me0.Roots(x, xs, zs)), Me0.Count(x, xs, zs), Cl.kept.count(fl, Hp.Eng.max(h), ds, Me0.Roots(x, xs, zs), ys, kept), Me0.roots.count(x, xs, zs)) : {Sp.Tree.count(ys) == Me0.Count(x, xs, zs) : Nat}}
  +all = {Me0.goes.end(Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), Sp.Tree.count(ys), b, Sp.Regs.end(rg), ec, le2) : Sp.Le(Nat.add(Sp.Tree.count(C.Keep(x, xs, zs)), Nat.add(Sp.Tree.count(xs), b)), Sp.Regs.end(rg))}
  +m4 = Ba.Mem(m3, w, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), b)
  goes.pack(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f, steps, b, m3, rg, h2, cs, Ba.landed(y, q2, lq, ks, w, x, m, m2, top, g, h, ws, xs, C.Keep(x, xs, zs), new, old, from.of(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, hp, top, h, end1, up, ro), a, ds, fl, ys, b, m3, rg, h2, cs, got, li, kept),
    stay.back(own9, ex, y, q, q2, lq, ks, us, vs, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, k, r, given, m2, m3, rg, cs, topped2, b, sf, af, s3),
    +p => run.of(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, f, be, Nt.Wd.adr{top}, Lm.St(Me0.Told(m, w, x, xs, zs), Me0.Regs.up(q, hp, top, Me0.Count(x, xs, zs), r, end1), h, us), rs, Lc0.Goes(own9, p, Sp.Tree.count(xs), f, b, Lm.St(m4, rg, h2, vs), m4, fs), p,
      saved.of(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, f, hp, top, h, end1, up, or, Nt.Wd.adr{b}, Lm.St(m3, rg, h2, vs), run, Lc0.Goes(own9, p, Sp.Tree.count(xs), f, b, Lm.St(m4, rg, h2, vs), m4, fs), p, back.of(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, f, top, b, m3, rg, h2, ok2, pg2, Re.grown.join(g, h, h2, gr, gr2), ob, all, p, sk9), sk9), sk9))

def tidied.end(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +vs: Me0.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +given: Given(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +up: Me0.Given.up(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1), +or: Me0.Order(q, hp, top), +ro: Me0.Rooted.all(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top), +be: Sp.Le(Nat.add(Rl.Watch.back(), w), Sp.Regs.end(r)),
  +rs: {Rv0.Reserve(own9, 2n+k, Me0.Count(x, xs, zs), Me0.Told(m, w, x, xs, zs), r, g, us, fs) == Nt.Res.ret{Nt.Wd.adr{top}, Lm.St(Me0.Told(m, w, x, xs, zs), Me0.Regs.up(q, hp, top, Me0.Count(x, xs, zs), r, end1), h, us)} : Nt.Res}, +fl: Nt.Wd, +ys: Sp.Tree, +kept: Ke.Flat.kept(fl, Hp.Eng.max(h), ds, Me0.Roots(x, xs, zs), ys), +ok1: En.Engine(h), +gr: En.Grown(g, h), +li: H.Lists(xs), +len: {Nv.Wds.length(ws) == Sp.Tree.count(xs) : Nat},
  +hs: Me0.Words(), e: Rm.Got, +run: {Sp0.Fn.run(own9, 4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Lc.Tidy.words(top, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), a, Rs.Regs.full(Me0.Regs.up(q, hp, top, Me0.Count(x, xs, zs), r, end1))), Lm.St(Me0.Filled(m, w, x, xs, zs, ws, top), Me0.Regs.up(q, hp, top, Me0.Count(x, xs, zs), r, end1), h, us), fs) == R.Res.wide(Rm.Got.res(e), hs) : Nt.Res},
  +got: Lm.Got.is(y, q2, lq, fl, False{}, C.Marked(ks, w), Lm.Was{Me0.Filled(m, w, x, xs, zs, ws, top), top, 0n}, h, ys, a, e), +af: Lm.Off(ex, w, Rl.Watch.back()), +th: Me0.Then(ex, Lm.Was{Me0.Filled(m, w, x, xs, zs, ws, top), top, 0n}, e, us, vs, hs), sf: Hp.Spots.same(Lm.Aim.ps(ex), m, Me0.Filled(m, w, x, xs, zs, ws, top)), +sk9: Gv9.Kin(Gv9.Low.shut(own9), ks, Nat.add(Rl.Watch.back(), w), Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q))) -> Done(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  match e run got th sf:
    case Rm.Got.goes{+b, +m3, +rg, +h2, +cs} +run2 +fact Tuple{+eh, +s3} +sf0:
      goes.of(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, f, steps, hp, top, h, end1, up, or, ro, be, rs, fl, ys, kept, gr, li, b, m3, rg, h2, cs, (%eh : {Sp0.Fn.run(own9, 4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Lc.Tidy.words(top, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), a, Rs.Regs.full(Me0.Regs.up(q, hp, top, Me0.Count(x, xs, zs), r, end1))), Lm.St(Me0.Filled(m, w, x, xs, zs, ws, top), Me0.Regs.up(q, hp, top, Me0.Count(x, xs, zs), r, end1), h, us), fs) == Nt.Res.ret{Nt.Wd.adr{b}, Lm.St(m3, rg, h2, _)} : Nt.Res}; run2), fact, sf0, af, s3, sk9)
    case Rm.Got.full{+m3, +rg, +h2} +run2 Tuple{gr2, Tuple{no, Tuple{why, st}}} Tuple{eh, s3} +sf0:
      +t = Lm.St(m3, rg, h2, hs)
      +gg = {gr2 : En.Grown(h, h2)}
      full.pack(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f, steps, m3, rg, h2, hs, (Re.grown.join(g, h, h2, gr, gg), (no, (Re.stopped.join(y, g, h, h2, gr, why), Me0.full.stays(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top, m3, ro, st)))), (Lm.ways.before(ex, m, Me0.Filled(m, w, x, xs, zs, ws, top), top, us, vs, hs, m3, sf0, eh), Me0.stay.join(ex, m, Me0.Filled(m, w, x, xs, zs, ws, top), m3, sf0, s3)), +p => run.of(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, f, be, Nt.Wd.adr{top}, Lm.St(Me0.Told(m, w, x, xs, zs), Me0.Regs.up(q, hp, top, Me0.Count(x, xs, zs), r, end1), h, us), rs, Nt.Res.ret{Nt.Status.memory(), t}, p,
        saved.of(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, f, hp, top, h, end1, up, or, Nt.Wd.none{}, t, run2, Nt.Res.ret{Nt.Status.memory(), t}, p, Lc0.ends.none(own9, p, 4n+k, Sp.Tree.count(xs), ws, len, a, f, w, Sp.Tree.count(C.Keep(x, xs, zs)), top, t, fs), sk9), sk9))

def tidied.open(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +vs: Me0.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +given: Given(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +up: Me0.Given.up(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1), +or: Me0.Order(q, hp, top), +ro: Me0.Rooted.all(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top),
  +rs: {Rv0.Reserve(own9, 2n+k, Me0.Count(x, xs, zs), Me0.Told(m, w, x, xs, zs), r, g, us, fs) == Nt.Res.ret{Nt.Wd.adr{top}, Lm.St(Me0.Told(m, w, x, xs, zs), Me0.Regs.up(q, hp, top, Me0.Count(x, xs, zs), r, end1), h, us)} : Nt.Res}, ti: Tidied.up(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1), +sk9: Gv9.Kin(Gv9.Low.shut(own9), ks, Nat.add(Rl.Watch.back(), w), Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q))) -> Done(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  ((+fine, (+wide, ((+lnew, +found), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, (+placed2, +e11)), (+al, ((+four, (+base, (+bo1, +bo2))), ((+ck, +hk), (+ak, +far))))),
    ((+pg, (+ok, (+sp, ((+grants, +bounds), (+marks, (+seez, +seex)))))), ((+flat, (+vx, +vz)), +much)))) = given
  ((_, (_, (_, (+te, _)))), (_, (+gr, _))) = up
  ((+sf, +af), (+e, (+hs, (+fl, (+ys, (+run, (+got, (+kept, +th)))))))) = ti
  tidied.end(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, f, steps, hp, top, h, end1, up, or, ro, Me0.base.end(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, or, te, base), rs, fl, ys, kept, Re.engine.later(g, h, gr, ok), gr, Ro.all.lists(xs, m, new, old, ks, ws, seex), Ro.all.count(xs, m, new, old, ks, ws, seex), hs, e, run, got, af, th, sf, sk9)

def reserved.goes(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +vs: Me0.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +given: Given(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +up: Me0.Given.up(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1),
  +rs: {Rv0.Reserve(own9, 2n+k, Me0.Count(x, xs, zs), Me0.Told(m, w, x, xs, zs), r, g, us, fs) == Nt.Res.ret{Nt.Wd.adr{top}, Lm.St(Me0.Told(m, w, x, xs, zs), Me0.Regs.up(q, hp, top, Me0.Count(x, xs, zs), r, end1), h, us)} : Nt.Res}, +or: Me0.Order(q, hp, top), ti: @+up1: Me0.Given.up(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1) -> @+ro1: Me0.Rooted.all(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top) -> Tidied.up(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1), +sk9: Gv9.Kin(Gv9.Low.shut(own9), ks, Nat.add(Rl.Watch.back(), w), Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q))) -> Done(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  +ro = {rooted.all(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, hp, top, h, placed.all(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, hp, top, h, end1, up, or)) : Me0.Rooted.all(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top)}
  tidied.open(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, f, steps, hp, top, h, end1, up, or, ro, rs, ti(up)(ro), sk9)

def reserved.full(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +vs: Me0.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +given: Given(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +be: Sp.Le(Nat.add(Rl.Watch.back(), w), Sp.Regs.end(r)), +h: Hp.Eng, +rg: Sp.Regs,
  +rs: {Rv0.Reserve(own9, 2n+k, Me0.Count(x, xs, zs), Me0.Told(m, w, x, xs, zs), r, g, us, fs) == Nt.Res.ret{Nt.Wd.none{}, Lm.St(Me0.Told(m, w, x, xs, zs), rg, h, us)} : Nt.Res}, +fact: Sp.And(En.Grown(g, h), Sp.And({Hp.Lim.is_none(lq) == True{} : Bool}, En.Stopped(y, g, h))), +tl: Hp.Spots.same(Lm.Aim.ps(ex), m, Me0.Told(m, w, x, xs, zs)), +sk9: Gv9.Kin(Gv9.Low.shut(own9), ks, Nat.add(Rl.Watch.back(), w), Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q))) -> Done(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  ((+fine, (+wide, ((+lnew, +found), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, (+placed2, +e11)), (+al, ((+four, (+base, (+bo1, +bo2))), ((+ck, +hk), (+ak, +far))))),
    ((+pg, (+ok, (+sp, ((+grants, +bounds), (+marks, (+seez, +seex)))))), ((+flat, (+vx, +vz)), +much)))) = given
  +t = Lm.St(Me0.Told(m, w, x, xs, zs), rg, h, us)
  +len = {Ro.all.count(xs, m, new, old, ks, ws, seex) : {Nv.Wds.length(ws) == Sp.Tree.count(xs) : Nat}}
  full.pack(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f, steps, Me0.Told(m, w, x, xs, zs), rg, h, us, Me0.told.full(y, lq, ks, w, x, xs, zs, m, g, h, Gv9.four(own9, w, four), ak, fact), (Lm.ways.none(ex, m, us, vs, Me0.Told(m, w, x, xs, zs), tl), Me0.stay.of(ex, m, Me0.Told(m, w, x, xs, zs), tl)), +p => run.of(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, f, be, Nt.Wd.none{}, t, rs, Nt.Res.ret{Nt.Status.memory(), t}, p, Lc0.ends.short(own9, p, 4n+k, Sp.Tree.count(xs), ws, len, a, f, w, Sp.Tree.count(C.Keep(x, xs, zs)), t, fs), sk9))

def Tidies(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +vs: Me0.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +hp: Nat, +top: Nat) -> Type:
  @+h: Hp.Eng -> @+end1: Nat -> @+up: Me0.Given.up(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1) -> @+ro: Me0.Rooted.all(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top) -> Tidied.up(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1)

def base.of(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +vs: Me0.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +given: Given(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +hp: Nat, +top: Nat, +te: Sp.Le(top, Sp.Regs.end(r)), +or: Me0.Order(q, hp, top)) -> Sp.Le(Nat.add(Rl.Watch.back(), w), Sp.Regs.end(r)):
  ((+fine, (+wide, ((+lnew, +found), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, (+placed2, +e11)), (+al, ((+four, (+base, (+bo1, +bo2))), ((+ck, +hk), (+ak, +far))))),
    ((+pg, (+ok, (+sp, ((+grants, +bounds), (+marks, (+seez, +seex)))))), ((+flat, (+vx, +vz)), +much)))) = given
  Me0.base.end(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, or, te, base)

def reserved.end(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +vs: Me0.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +given: Given(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), p: Rs.Pre, +pre: Rv.Pre.is(y, q, lq, new, old, Rs.Regs.from(r), Rs.Regs.to(r), Rs.Regs.full(r), Sp.Regs.end(r), p),
  kept: Rv.Kept(y, q, lq, p, Me0.Count(x, xs, zs), Me0.Told(m, w, x, xs, zs), r, g, us, Rv0.Reserve(own9, 2n+k, Me0.Count(x, xs, zs), Me0.Told(m, w, x, xs, zs), r, g, us, fs)), ord: Me0.Order(q, Rs.Pre.hp(p), Rs.Pre.top(p)), ti: Tidies(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, Rs.Pre.hp(p), Rs.Pre.top(p)), +tl: Hp.Spots.same(Lm.Aim.ps(ex), m, Me0.Told(m, w, x, xs, zs)), +sk9: Gv9.Kin(Gv9.Low.shut(own9), ks, Nat.add(Rl.Watch.back(), w), Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q))) -> Done(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  match p pre kept ord ti:
    case Rs.Pre{+hp, +top} +pr Inl{Tuple{+h, Tuple{+end1, Tuple{+run, Tuple{pg1, Tuple{gr, Tuple{ee, le}}}}}}} or0 ti0:
      reserved.goes(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, f, steps, hp, top, h, end1, (pr, (pg1, (gr, (ee, le)))), run, or0, ti0(h)(end1), sk9)
    case Rs.Pre{+hp, +top} +pr Inr{Tuple{+h, Tuple{+rg, Tuple{+run, +fact}}}} or0 _:
      reserved.full(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, f, steps, base.of(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, hp, top, Me0.pre.end(y, q, lq, new, old, r, hp, top, pr), or0), h, rg, run, fact, tl, sk9)

def finished.with(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +vs: Me0.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +given: Given(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), p: Rs.Pre, +pre: Rv.Pre.is(y, q, lq, new, old, Rs.Regs.from(r), Rs.Regs.to(r), Rs.Regs.full(r), Sp.Regs.end(r), p),
  kept: Rv.Kept(y, q, lq, p, Me0.Count(x, xs, zs), Me0.Told(m, w, x, xs, zs), r, g, us, Rv0.Reserve(own9, 2n+k, Me0.Count(x, xs, zs), Me0.Told(m, w, x, xs, zs), r, g, us, fs)), ord: Me0.Orders(y, q, lq, new, old, r), ti: @+hp: Nat -> @+top: Nat -> Tidies(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top), +tl: Hp.Spots.same(Lm.Aim.ps(ex), m, Me0.Told(m, w, x, xs, zs)), +sk9: Gv9.Kin(Gv9.Low.shut(own9), ks, Nat.add(Rl.Watch.back(), w), Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q))) -> Done(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  match p pre kept:
    case Rs.Pre{+hp, +top} +pr +kp:
      reserved.end(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, f, steps, Rs.Pre{hp, top}, pr, kp, ord(hp)(top)(pr), ti(hp)(top), tl, sk9)

def finished(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +vs: Me0.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +given: Given(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), re: Rv0.Reserved(own9, y, q, lq, 2n+k, Me0.Count(x, xs, zs), Me0.Told(m, w, x, xs, zs), r, g, us, new, old, fs), ord: Me0.Orders(y, q, lq, new, old, r), ti: @+hp: Nat -> @+top: Nat -> Tidies(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top), +tl: Hp.Spots.same(Lm.Aim.ps(ex), m, Me0.Told(m, w, x, xs, zs)), +sk9: Gv9.Kin(Gv9.Low.shut(own9), ks, Nat.add(Rl.Watch.back(), w), Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q))) -> Done(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  (+p, (+pre, kept)) = re
  finished.with(own9, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, f, steps, p, pre, kept, ord, ti, tl, sk9)

def place.before(+own9: Gv9.Low, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +w: Nat, +most: Nat, h: C0.Place(own9, y, q, lq, ks, us, w, most)) -> Rv.Before(y, q):
  (_, (_, ((_, (_, (bo, _))), _))) = h
  bo

def tidied.side(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +side: Side(own9, k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +bo: Rv.Before(y, q), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +up: Me0.Given.up(k, y, q, q, lq, ks, us, us, Lm.Nothing(), fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1), +ro: Me0.Rooted.all(k, y, q, q, lq, ks, us, us, Lm.Nothing(), fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top), +sk9: Gv9.Kin(Gv9.Low.shut(own9), ks, Nat.add(Rl.Watch.back(), w), Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q))) -> Tidied.up(own9, k, y, q, q, lq, ks, us, us, Lm.Nothing(), fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1):
  (+pre, _) = up
  tidied.of(own9, k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, side, hp, top, h, end1, up, Me0.order.apart(y, q, lq, new, old, r, bo, hp, top, pre), ro, sk9)

def given.of(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), side: Side(own9, k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws)) -> Given(own9, k, y, q, q, lq, ks, us, us, Lm.Nothing(), fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws):
  (asks, (((+placed, (_, (e11, _))), (al, ((four, (+base, (+bo, +so1))), (cells, (ak, far))))), ((+fit, state), (_, (arrays, much))))) = side
  +bs = {Me0.base.old(y, q, r, new, old, Nat.add(Rl.Watch.back(), w), bo, base, fit) : Sp.Le(Nat.add(Rl.Watch.back(), w), Lm.Old(q))}
  (asks, (((placed, (placed, e11)), (al, ((four, (base, (bs, (bs, K.le.refl(Lm.Old(q)))))), (cells, (ak, (Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), far)))))), (state, (arrays, much))))

def end.of(+own9: Gv9.Low, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +ws: Me0.Words(), +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +f: Nt.Fn, +ds: List<&2, A.Blk>, +so: Sp.Le(Lm.Start(q), Lm.Old(q)), e: Me0.Out, ok: Me0.Out.is(y, q, lq, ks, us, us, Lm.Nothing(), w, x, m, g, ws, xs, zs, a, ds, e),
  runs: @+p: Nat -> Sp.Runs(p, Hp.Eng.max(g), C0.Collect(own9, 1n+p, Sp.Tree.count(xs), ws, a, f, m, r, g, us, fs), Out.res(own9, e, us, p, f, fs))) -> C0.Collected(own9, y, q, lq, ks, us, fs, w, x, m, r, g, ws, xs, zs, a, f, ds):
  match e ok:
    case Me0.Out.goes{+m1, +r1, +g1, +cs, +vs1, +ys, +fs1} Tuple{Tuple{Tuple{Tuple{fit, topped}, state}, Tuple{_, rest}}, _}:
      (C.End.goes{m1, r1, g1, cs, vs1, ys, fs1}, (((Ba.fits.of(y, q, r1, cs, so, topped, fit), state), rest), runs))
    case Me0.Out.full{+m1, +r1, +g1, +hs} Tuple{fact, Tuple{Inl{Tuple{+eh, _}}, _}}:
      (C.End.full{m1, r1, g1}, (fact, (%eh : (@+p: Nat -> Sp.Runs(p, Hp.Eng.max(g), C0.Collect(own9, 1n+p, Sp.Tree.count(xs), ws, a, f, m, r, g, us, fs), Nt.Res.ret{Nt.Status.memory(), Lm.St(m1, r1, g1, _)})); runs)))
    case Me0.Out.full{+m1, +r1, +g1, +hs} Tuple{fact, Tuple{Inr{Tuple{+eh, _}}, _}}:
      (C.End.full{m1, r1, g1}, (fact, (%eh : (@+p: Nat -> Sp.Runs(p, Hp.Eng.max(g), C0.Collect(own9, 1n+p, Sp.Tree.count(xs), ws, a, f, m, r, g, us, fs), Nt.Res.ret{Nt.Status.memory(), Lm.St(m1, r1, g1, _)})); runs)))

def outside(+own9: Gv9.Low, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +ws: Me0.Words(), +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +f: Nt.Fn, +ds: List<&2, A.Blk>, +so: Sp.Le(Lm.Start(q), Lm.Old(q)), h: Finished(own9, y, q, lq, ks, us, us, Lm.Nothing(), fs, w, x, m, r, g, ws, xs, zs, a, f, ds)) ->
  C0.Collected(own9, y, q, lq, ks, us, fs, w, x, m, r, g, ws, xs, zs, a, f, ds):
  match h:
    case Tuple{+e, Tuple{ok, runs}}:
      end.of(own9, y, q, lq, ks, us, fs, w, x, m, r, g, ws, xs, zs, a, f, ds, so, e, ok, runs)

def collect.of(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +side: Side(own9, k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +bo: Rv.Before(y, q), +fit: C.Fits(y, q, r, new, old), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +sk9: Gv9.Kin(Gv9.Low.shut(own9), ks, Nat.add(Rl.Watch.back(), w), Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q))) -> C0.Collected(own9, y, q, lq, ks, us, fs, w, x, m, r, g, ws, xs, zs, a, f, ds):
  outside(own9, y, q, lq, ks, us, fs, w, x, m, r, g, ws, xs, zs, a, f, ds, Me0.start.old(y, q, r, new, old, bo, fit), finished(own9, k, y, q, q, lq, ks, us, us, Lm.Nothing(), fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given.of(own9, k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, side), f, steps, reserve.of(own9, k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, side),
    +hp => +top => +pre => Me0.order.of(y, q, lq, new, old, r, hp, top, pre, Me0.order.apart(y, q, lq, new, old, r, bo, hp, top, pre)),
    +hp => +top => +h => +end1 => +up => +ro => tidied.side(own9, k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, side, bo, hp, top, h, end1, up, ro, sk9), Unit{}, sk9))

def collect.with(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +f: Nt.Fn, +ds: List<&2, A.Blk>, +sk9: Gv9.Kin(Gv9.Low.shut(own9), ks, Nat.add(Rl.Watch.back(), w), Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q))) -> C0.Collects(own9, k, y, q, lq, ks, us, fs, w, x, xs, zs, a, f, ds):
  +m => +r => +g => +new => +old => +ws => +asks => +place => +space => +within => +arrays => +much => +steps =>
    collect.of(own9, k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, (asks, (place, (space, (within, (arrays, much))))), place.before(own9, y, q, lq, ks, us, w, G.Most(g), place), Me0.space.fits(y, q, lq, ks, w, x, m, r, g, new, old, ws, xs, zs, space), f, steps, sk9)

def collect.lane(+own9: Gv9.Low, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +f: Nt.Fn, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(),
  +asks: C.Asks(y, lq, fs, Sp.Tree.count(xs), x, a, zs), +place: C0.Place(own9, y, q, lq, ks, us, w, G.Most(g)), +space: C.Space(y, q, lq, ks, w, x, m, r, g, new, old, ws, xs, zs), +within: Lm.Within(lq, Nat.add(Mk.Size(new), Mk.Size(old))), +arrays: C.Arrays(m, g, xs, zs, ds), +sk9: Gv9.Kin(Gv9.Low.shut(own9), ks, Nat.add(Rl.Watch.back(), w), Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q))) -> C0.Collected(own9, y, q, lq, ks, us, fs, w, x, m, r, g, ws, xs, zs, a, f, ds):
  collect.with(own9, Cl.Steps.of(g), y, q, lq, ks, us, fs, w, x, xs, zs, a, f, ds, sk9, m, r, g, new, old, ws, asks, place, space, within, arrays, Cl.much.of(g), Cl.steps.of(g))
