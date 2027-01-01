# lane_back.bend, for an engine that may refuse. Made by handover/inside/told.py

import Base
import ../lane_back.bend as Me0
import ./told_gc_spec.bend as Sp0
import ../lane_collect.bend as C
import ../gc_ensure.bend as En
import ../lane_hold.bend as H
import ../gc_heap.bend as Hp
import ../lane_code.bend as Lc
import ../lane_room.bend as Lm
import ../lane_regs.bend as R
import ../../lanes.bend as Rl
import ../../impl.bend as Rt
import ../lane_shown.bend as Sh
import ../gc_spec.bend as Sp
import ./told_lane_collect.bend as C0
import ../arr_spec.bend as A
import ../gc_went.bend as Gw
import ../gc_kept.bend as Ke
import ../gc_list.bend as Li
import ../../../Native/impl.bend as Nt
import ./told_gc_collect.bend as Cl0
import ../lane_majored.bend as J
import ../../../../Shared/proofs/kit.bend as K
import ../gc_mem.bend as M
import ../gc_olds.bend as Ol
import ../gc_reach.bend as Re
import ../gc_room.bend as Rm
import ../lane_rooted.bend as Ro
import ./told_lane_room.bend as Lm0
import ../gc_lin.bend as L

def From(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +w: Nat, +x: Nat, +m: Me0.Words(), +m2: Me0.Words(), +at: Nat, +g: Hp.Eng, +h: Hp.Eng, +ws: Me0.Words(), +xs: Sp.Tree, +zs: Sp.Tree, +new: Me0.Spots(), +old: Me0.Spots()) -> Data:
  Sp.And(Sp.And(Sp.Le(4n, w), Sp.And(Sp.Le(Nat.add(Rl.Watch.back(), w), Lm.Old(q)), Sp.Le(Sp.Tree.count(zs), 64n))),
    Sp.And(Sp.And(Sh.Cells(ks), Hp.Spots.apart(ks, w, Rl.Watch.back())), Sp.And(H.Same(new, old, ks, m, m2), Sp.And(Lc.Marks(m2, w, Sp.Tree.count(zs), x),
      Sp.And(Sp.And({Hp.Mem.words(Sp.Tree.count(xs), m2, at) == ws : Me0.Words()}, {Hp.Mem.words(Sp.Tree.count(zs), m2, Nat.add(Sp.Tree.count(xs), at)) == Hp.Mem.words(Sp.Tree.count(zs), m, 1n+w) : Me0.Words()}),
        Sp.And(Sp.And(C.Sees.all(xs, m, new, old, ks, ws), Sh.Sees.list(zs, m, new, old, ks, 1n+w)), Sp.And(Sp.Le(Rt.Layout.pages(y), Hp.Eng.pages(g)), Sp.And(En.Grown(g, h), Sp0.Lim.grants(y, lq, Hp.Eng.max(g), Hp.Eng.oks(g))))))))))

def Landed(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +w: Nat, +x: Nat, +m0: Me0.Words(), +g0: Hp.Eng, +ws: Me0.Words(), +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +cs: Me0.Spots(), +vs: Me0.Words(), +ys: Sp.Tree, +fs: Sp.Tree) -> Data:
  Sp.And(Sp.And(Sp.And(Lm.Fit(y, q, r, Nil{}, cs), Lm.Topped(q, r, cs)), C0.State(y, lq, ks, w, x, m, r, g, Nil{}, cs, vs, ys, fs)), Sp.And(Me0.Lies(q, Sp.Tree.count(xs), m, r, vs), Sp.And(Sp.Regs.room(r, a), Sp.And(En.Grown(g0, g), Sp.And(Sh.Stays(ks, m0, m),
    Sp.And(Ke.Flat.kept(Nt.Mem.get(m, Nt.Flat.at()), Hp.Eng.max(g0), ds, Li.Tree.app(xs, zs), Li.Tree.app(ys, fs)),
      Hp.Ex(Gw.Steps(), ss => Sp.And(C.Went.all(xs, ss, m0, ws, m, vs), Gw.Went.at(zs, ss, m0, Sp.At.list{1n+w}, m, Sp.At.list{1n+w})))))))))

def landed.with(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +w: Nat, +x: Nat, +m: Me0.Words(), +m2: Me0.Words(), +at: Nat, +g: Hp.Eng, +h: Hp.Eng, +ws: Me0.Words(), +xs: Sp.Tree, +zs: Sp.Tree, +new: Me0.Spots(), +old: Me0.Spots(), +from: From(y, q, lq, ks, w, x, m, m2, at, g, h, ws, xs, zs, new, old),
  +a: Nat, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +fl: Nt.Wd, +y1: Sp.Tree, +y2: Sp.Tree, +b: Nat, +m3: Me0.Words(), +rg: Sp.Regs, +h2: Hp.Eng, +cs: Me0.Spots(), +ss: Gw.Steps(), +ef: {Nt.Mem.get(m3, Nt.Flat.at()) == fl : Nt.Wd}, +ob: Sp.Le(Lm.Old(q), b), +fit: Lm.Fit(y, q, rg, Nil{}, cs), +pg: {Sp.Regs.end(rg) == Nat.mul(Hp.Eng.pages(h2), Nt.Page.words()) : Nat},
  +ok: En.Engine(h2), +gr2: En.Grown(h, h2), +room: Sp.Regs.room(rg, a), +bounds: Sp.Lim.bounds(y, lq, rg), +low: Sp.Le(Nat.add(Sp.Tree.count(xs), b), Rm.Top(rg)), +topped: Lm.Topped(q, rg, cs), +fis: A.Flat.is(fl, es, Hp.Eng.max(h)), +s1: Ke.Sims(xs, y1, ds, es), +s2: Ke.Sims(zs, y2, ds, es), +sa: Ke.Sims(Li.Tree.app(xs, zs), Li.Tree.app(y1, y2), ds, es),
  now: Sp.And(Lc.Marks(m3, w, Sp.Tree.count(zs), x), Sh.Stays(ks, m2, m3)), see: Sp.And(Sh.Sees.list(y1, m3, Nil{}, cs, ks, b), Sh.Sees.list(y2, m3, Nil{}, cs, ks, Nat.add(Sp.Tree.count(y1), b))),
  went: Sp.And(Gw.Went.at(xs, ss, m2, Sp.At.list{at}, m3, Sp.At.list{b}), Gw.Went.at(zs, ss, m2, Sp.At.list{Nat.add(Sp.Tree.count(xs), at)}, m3, Sp.At.list{Nat.add(Sp.Tree.count(xs), b)}))) ->
  Landed(y, q, lq, ks, w, x, m, g, ws, xs, zs, a, ds, Me0.Mem(m3, w, Sp.Tree.count(xs), Sp.Tree.count(zs), b), rg, h2, cs, Hp.Mem.words(Sp.Tree.count(xs), Me0.Mem(m3, w, Sp.Tree.count(xs), Sp.Tree.count(zs), b), b), y1, y2):
  ((+four, (+wo, +small)), ((+ck, +ak), (+s, (_, ((+e1, +e2), ((+hx, +hz), (+sp, (+gr, +grants)))))))) = from
  (+mk, +st) = now
  (+see1, +see0) = see
  (+w1, +w2) = went
  +n = Sp.Tree.count(xs)
  +j = Sp.Tree.count(zs)
  +m4 = Me0.Mem(m3, w, n, j, b)
  +c1 = {Ol.sims.count(xs, y1, ds, es, s1) : {Sp.Tree.count(y1) == n : Nat}}
  +c2 = {Ol.sims.count(zs, y2, ds, es, s2) : {Sp.Tree.count(y2) == j : Nat}}
  +see2 = {(%c1 : Sh.Sees.list(y2, m3, Nil{}, cs, ks, Nat.add(_, b)); see0) : Sh.Sees.list(y2, m3, Nil{}, cs, ks, Nat.add(n, b))}
  +sb = Me0.back.same(cs, ks, m3, w, n, j, b, Lm.Old(q), Rm.Top(rg), Me0.topped.aged(q, rg, cs, topped), four, wo, small, ak)
  +q9 = Nat.add(959n, w)
  +jb = K.le.trans(Nat.add(j, 1n+w), q9, b, Me0.watch.end(w, j, small), K.le.trans(q9, Nat.add(Rl.Watch.back(), w), b, K.le.succ(q9, q9, K.le.refl(q9)), K.le.trans(Nat.add(Rl.Watch.back(), w), Lm.Old(q), b, wo, ob)))
  +ew = {Me0.back.words(n, m3, w, j, b, jb) : {Hp.Mem.words(n, m4, b) == Hp.Mem.words(n, m3, b) : Me0.Words()}}
  +ez = {(%Equal.sym(Nat, Sp.Tree.count(y2), j, c2) : {Hp.Mem.words(_, m4, 1n+w) == Hp.Mem.words(_, m3, Nat.add(n, b)) : Me0.Words()}; Me0.back.frames(n, m3, w, j, b)) : {Hp.Mem.words(Sp.Tree.count(y2), m4, 1n+w) == Hp.Mem.words(Sp.Tree.count(y2), m3, Nat.add(n, b)) : Me0.Words()}}
  +gr12 = Re.grown.join(g, h, h2, gr, gr2)
  +ey = {(%Equal.sym(Nat, Sp.Tree.count(y1), n, c1) : {Hp.Mem.words(_, m4, b) == Hp.Mem.words(_, m3, b) : Me0.Words()}; ew) : {Hp.Mem.words(Sp.Tree.count(y1), m4, b) == Hp.Mem.words(Sp.Tree.count(y1), m3, b) : Me0.Words()}}
  +vs = Hp.Mem.words(n, m4, b)
  +marks4 = {(%Equal.sym(Nat, Sp.Tree.count(y2), j, c2) : Lc.Marks(m4, w, _, x); Me0.marks.back(m3, w, n, j, b, x, small, mk)) : Lc.Marks(m4, w, Sp.Tree.count(y2), x)}
  +frames4 = {H.hold(y2, m3, m4, Nil{}, cs, ks, sb, Sp.At.list{Nat.add(n, b)}, Sp.At.list{1n+w}, ez, see2) : Sh.Sees.list(y2, m4, Nil{}, cs, ks, 1n+w)}
  +words1 = {Ro.list.all(y1, m4, Nil{}, cs, ks, b, H.hold(y1, m3, m4, Nil{}, cs, ks, sb, Sp.At.list{b}, Sp.At.list{b}, ey, see1)) : C.Sees.all(y1, m4, Nil{}, cs, ks, Hp.Mem.words(Sp.Tree.count(y1), m4, b))}
  +words4 = {(%c1 : C.Sees.all(y1, m4, Nil{}, cs, ks, Hp.Mem.words(_, m4, b)); words1) : C.Sees.all(y1, m4, Nil{}, cs, ks, vs)}
  +space = {((fit, topped), (pg, (ok, (J.pages.up(y, g, h2, sp, gr12), ((Cl0.grants.later(y, lq, g, h2, gr12, grants), bounds), (marks4, (frames4, words4))))))) : Sp.And(Sp.And(Lm.Fit(y, q, rg, Nil{}, cs), Lm.Topped(q, rg, cs)), C0.State(y, lq, ks, w, x, m4, rg, h2, Nil{}, cs, vs, y1, y2))}
  +stays = {Lm.stays.trans(ks, m, m3, m4, Lm.stays.trans(ks, m, m2, m3, Me0.stays.of(new, old, ks, m, m2, s), st), Me0.stays.of(Nil{}, cs, ks, m3, m4, sb)) : Sh.Stays(ks, m, m4)}
  +e0 = {Equal.trans(Nt.Wd, Nt.Mem.get(m4, Nt.Flat.at()), Nt.Mem.get(m3, Nt.Flat.at()), fl, M.get.low(Hp.Mem.words(j, m3, Nat.add(n, b)), m3, 1n+w, Nt.Flat.at(), K.le.trans(2n, 4n, 1n+w, {==}, K.le.trans(4n, w, 1n+w, four, K.le.succ(w, w, K.le.refl(w))))), ef) : {Nt.Mem.get(m4, Nt.Flat.at()) == fl : Nt.Wd}}
  +fisg = {(%Re.max.later(g, h, gr) : A.Flat.is(fl, es, _); fis) : A.Flat.is(fl, es, Hp.Eng.max(g))}
  +flat4 = {(%Equal.sym(Nt.Wd, Nt.Mem.get(m4, Nt.Flat.at()), fl, e0) : A.Flat.is(_, es, Hp.Eng.max(g)); fisg) : A.Flat.is(Nt.Mem.get(m4, Nt.Flat.at()), es, Hp.Eng.max(g))}
  +ww = {Me0.went.words(new, old, ks, cs, ck, m, m2, m3, m4, at, b, ws, xs, y1, ds, es, ss, s, sb, e1, ew, hx, see1, s1, w1) : C.Went.all(xs, Gw.app(ss, Nil{}), m, ws, m4, vs)}
  +wf = {Me0.went.frames(new, old, ks, cs, ck, m, m2, m3, m4, 1n+w, Nat.add(n, at), Nat.add(n, b), zs, y2, ds, es, ss, s, sb, e2, ez, hz, see2, s2, w2) : Gw.Went.at(zs, Gw.app(ss, Nil{}), m, Sp.At.list{1n+w}, m4, Sp.At.list{1n+w})}
  (space, ((b, ({==}, (ob, low))), (room, (gr12, (stays, ((es, (flat4, sa)), (Gw.app(ss, Nil{}), (ww, wf))))))))

def Lands(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +w: Nat, +x: Nat, +m: Me0.Words(), +g: Hp.Eng, +ws: Me0.Words(), +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +b: Nat, +m3: Me0.Words(), +rg: Sp.Regs, +h2: Hp.Eng, +cs: Me0.Spots()) -> Data:
  +m4 = Me0.Mem(m3, w, Sp.Tree.count(xs), Sp.Tree.count(zs), b)
  Hp.Ex(Sp.Tree, y1 => Hp.Ex(Sp.Tree, y2 => Landed(y, q, lq, ks, w, x, m, g, ws, xs, zs, a, ds, m4, rg, h2, cs, Hp.Mem.words(Sp.Tree.count(xs), m4, b), y1, y2)))

def landed.at(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +w: Nat, +x: Nat, +m: Me0.Words(), +m2: Me0.Words(), +at: Nat, +g: Hp.Eng, +h: Hp.Eng, +ws: Me0.Words(), +xs: Sp.Tree, +zs: Sp.Tree, +new: Me0.Spots(), +old: Me0.Spots(), +from: From(y, q, lq, ks, w, x, m, m2, at, g, h, ws, xs, zs, new, old),
  +a: Nat, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +fl: Nt.Wd, +y1: Sp.Tree, +y2: Sp.Tree, +b: Nat, +m3: Me0.Words(), +rg: Sp.Regs, +h2: Hp.Eng, +cs: Me0.Spots(), got: Lm0.Got.is(y, q, lq, fl, False{}, C.Marked(ks, w), Lm.Was{m2, at, 0n}, h, Li.Tree.app(y1, y2), a, Rm.Got.goes{b, m3, rg, h2, cs}),
  +fis: A.Flat.is(fl, es, Hp.Eng.max(h)), +li: H.Lists(xs), +l1: H.Lists(y1), +s1: Ke.Sims(xs, y1, ds, es), +s2: Ke.Sims(zs, y2, ds, es), +sa: Ke.Sims(Li.Tree.app(xs, zs), Li.Tree.app(y1, y2), ds, es)) -> Lands(y, q, lq, ks, w, x, m, g, ws, xs, zs, a, ds, b, m3, rg, h2, cs):
  (_, (_, (_, (+mk, _)))) = from
  (+ef, ((+ob, (+st, (+ss, +wen))), (+fit, (+pg, (+ok, (+gr2, (+see, (+room, (+bounds, (+all, (+topped, _))))))))))) = got
  +n = Sp.Tree.count(xs)
  +j = Sp.Tree.count(zs)
  +now = {Me0.marks.stay(ks, w, j, x, m2, m3, st, mk) : Sp.And(Lc.Marks(m3, w, j, x), Sh.Stays(ks, m2, m3))}
  (y1, (y2, landed.with(y, q, lq, ks, w, x, m, m2, at, g, h, ws, xs, zs, new, old, from, a, ds, es, fl, y1, y2, b, m3, rg, h2, cs, ss, ef, ob, fit, pg, ok, gr2, room, bounds,
    Me0.low.first(y1, y2, n, b, Rm.Top(rg), Ol.sims.count(xs, y1, ds, es, s1), all), topped, fis, s1, s2, sa, now,
    H.sees.split(y1, y2, m3, Nil{}, cs, ks, b, Nat.add(Sp.Tree.count(y1), b), {==}, l1, Me0.marks.less(Li.Tree.app(y1, y2), m3, cs, ks, w, j, x, L.fst(Lc.Marks(m3, w, j, x), Sh.Stays(ks, m2, m3), now), b, see)),
    H.went.split(xs, zs, ss, m2, m3, at, Nat.add(n, at), b, Nat.add(n, b), {==}, {==}, li, H.went.sims(Li.Tree.app(xs, zs), Li.Tree.app(y1, y2), ds, es, ss, m2, Sp.At.list{at}, m3, Sp.At.list{b}, sa, wen)))))

def landed.parts(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +w: Nat, +x: Nat, +m: Me0.Words(), +m2: Me0.Words(), +at: Nat, +g: Hp.Eng, +h: Hp.Eng, +ws: Me0.Words(), +xs: Sp.Tree, +zs: Sp.Tree, +new: Me0.Spots(), +old: Me0.Spots(), +from: From(y, q, lq, ks, w, x, m, m2, at, g, h, ws, xs, zs, new, old),
  +a: Nat, +ds: List<&2, A.Blk>, +es: List<&2, A.Blk>, +fl: Nt.Wd, +ys: Sp.Tree, +b: Nat, +m3: Me0.Words(), +rg: Sp.Regs, +h2: Hp.Eng, +cs: Me0.Spots(), +got: Lm0.Got.is(y, q, lq, fl, False{}, C.Marked(ks, w), Lm.Was{m2, at, 0n}, h, ys, a, Rm.Got.goes{b, m3, rg, h2, cs}),
  +fis: A.Flat.is(fl, es, Hp.Eng.max(h)), +li: H.Lists(xs), +sa: Ke.Sims(Li.Tree.app(xs, zs), ys, ds, es), parts: H.Parts(xs, zs, ys, ds, es)) -> Lands(y, q, lq, ks, w, x, m, g, ws, xs, zs, a, ds, b, m3, rg, h2, cs):
  (+y1, (+y2, (+e, (+l1, (+s1, +s2))))) = parts
  landed.at(y, q, lq, ks, w, x, m, m2, at, g, h, ws, xs, zs, new, old, from, a, ds, es, fl, y1, y2, b, m3, rg, h2, cs, (%e : Lm0.Got.is(y, q, lq, fl, False{}, C.Marked(ks, w), Lm.Was{m2, at, 0n}, h, _, a, Rm.Got.goes{b, m3, rg, h2, cs}); got),
    fis, li, l1, s1, s2, (%e : Ke.Sims(Li.Tree.app(xs, zs), _, ds, es); sa))

def landed(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +w: Nat, +x: Nat, +m: Me0.Words(), +m2: Me0.Words(), +at: Nat, +g: Hp.Eng, +h: Hp.Eng, +ws: Me0.Words(), +xs: Sp.Tree, +zs: Sp.Tree, +new: Me0.Spots(), +old: Me0.Spots(), +from: From(y, q, lq, ks, w, x, m, m2, at, g, h, ws, xs, zs, new, old),
  +a: Nat, +ds: List<&2, A.Blk>, +fl: Nt.Wd, +ys: Sp.Tree, +b: Nat, +m3: Me0.Words(), +rg: Sp.Regs, +h2: Hp.Eng, +cs: Me0.Spots(), +got: Lm0.Got.is(y, q, lq, fl, False{}, C.Marked(ks, w), Lm.Was{m2, at, 0n}, h, ys, a, Rm.Got.goes{b, m3, rg, h2, cs}), +li: H.Lists(xs), kept: Ke.Flat.kept(fl, Hp.Eng.max(h), ds, Li.Tree.app(xs, zs), ys)) ->
  Lands(y, q, lq, ks, w, x, m, g, ws, xs, zs, a, ds, b, m3, rg, h2, cs):
  (+es, (+fis, +sa)) = kept
  landed.parts(y, q, lq, ks, w, x, m, m2, at, g, h, ws, xs, zs, new, old, from, a, ds, es, fl, ys, b, m3, rg, h2, cs, got, fis, li, sa, H.sims.split(xs, zs, ys, ds, es, li, sa))
