# lane_start.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/wide_seen.bend). Made by handover/inside/seen_col.py

import Base
import ../../../../../Compiler/Runtime/proofs/wide_seen.bend as Gv9
import ../lane_start.bend as Me0
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../lane_far.bend as Fa
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/lane_code.bend as Lc
import ../../../../../Compiler/Runtime/proofs/lane_collected.bend as Lcd
import ../../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../seen_col/plain_lane_collected.bend as Lcd0
import ./plain_lane_reserve.bend as Rv0
import ./plain_lane_leg.bend as Ll0
import ./plain_lane_far.bend as Fa0
import ./plain_gc_steps.bend as St0
import ../seen_col/plain_lane_reserve.bend as Rv1
import ../../../../../Compiler/Runtime/proofs/lane_collect.bend as C
import ../../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../../Compiler/Runtime/proofs/lane_rooted.bend as Ro
import ../../../../../Compiler/Runtime/proofs/gc_steps.bend as St
import ./plain_gc_spec.bend as Sp0
import ../seen_col/plain_gc_copy.bend as Cp0
import ../seen_col/plain_gc_spec.bend as Sp1
import ../../../../../Compiler/Runtime/proofs/low_seen.bend as Lw9
import ../../../../../Compiler/Runtime/proofs/gc_collect.bend as Cl
import ../../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../../Compiler/Runtime/proofs/gc_reach.bend as Re
import ../../../../../Compiler/Runtime/proofs/gc_reserve.bend as Rs
import ../seen_col/plain_gc_back.bend as Bk0
import ../../../../../Compiler/Runtime/proofs/lane_back.bend as Ba
import ../lane_leg.bend as Ll
import ../../../../../Compiler/Native/proofs/leg.bend as Leg
import ../../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh
import ../../../../../Compiler/Runtime/proofs/lane_hold.bend as H
import ../../../../../Compiler/Runtime/proofs/gc_kept.bend as Ke
import ../../../../../Compiler/Runtime/proofs/gc_room.bend as Rm
import ../../../../../Compiler/Runtime/proofs/lane_reserve.bend as Rv
import ../seen_col/plain_lane_collect.bend as C0
import ../../../../../Compiler/Runtime/proofs/lane_gather.bend as G
import ../../../../../Compiler/Runtime/proofs/gc_marks.bend as Mk
import ../seen_col/plain_lane_whole.bend as W1
import ../../../../../Compiler/Runtime/proofs/lane_sweep.bend as Sw
import ../../../../../Compiler/Runtime/proofs/lane_whole.bend as W
import ../../../../../Compiler/Runtime/proofs/gc_copy.bend as Cp

def copy.far(+own9: Gv9.Wide, +far: Maybe<&2, Nat>, +p: Nat, +k: Nat, +y: Rt.Layout, +q: R.Places, +us: Lcd.Words(), +placed: R.Placed(us, q), +fs: List<&2, Nt.Fun>, +has: Fa.Has(y, fs), +lnew: Sp.Funs.in(W.Funs(y), fs), +n: Nat, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +ks: Lcd.Spots(), +fo: Fa.Ok(far, g), +ok: En.Engine(g), +sk9: Gv9.Side(own9, ks, g), +a: Nat, +b: Nat,
  run: {Sp1.Fn.run(Gv9.low(own9), k, Nt.Fn.rt{Rt.Rt.copy()}, [Nt.Wd.adr{a}, Nt.Wd.adr{b}, Nt.Wd.num{n}], Hp.State.of(m, r, g), Rt.Runtime.funs.of(y)) == Cp.Done(n, m, r, g, a, b) : Nt.Res}) ->
  St.Later(p, k, Sp0.Fn.run(own9, p, Nt.Fn.rt{Rt.Rt.copy()}, [Nt.Wd.adr{a}, Nt.Wd.adr{b}, Nt.Wd.num{n}], Lm.St(m, r, Fa.Eng(far, g), us), fs), Nt.Res.ret{Nt.Wd.num{0n}, Lm.St(Cp.Copied(n, m, a, b), r, Fa.Eng(far, g), us)}):
  +ws = {[Nt.Wd.adr{a}, Nt.Wd.adr{b}, Nt.Wd.num{n}] : Lcd.Words()}
  St0.later(own9, p, k, Nt.Fn.rt{Rt.Rt.copy()}, ws, Lm.St(m, r, Fa.Eng(far, g), us), fs, Nt.Wd.num{0n}, Lm.St(Cp.Copied(n, m, a, b), r, Fa.Eng(far, g), us),
    Fa0.call.up(own9, far, y, fs, has, k, Rt.Rt.copy(), {==}, ws, m, r, g, us, fo, Nt.Wd.num{0n}, Cp.Copied(n, m, a, b), r, g, us, W1.lane.ret(Gv9.low(own9), 9n, k, ws, m, r, g, us, q, placed, y, Rt.Runtime.funs.of(y), fs, (Sw.funs.self(y), lnew), {==}, Cp.Done(n, m, r, g, a, b), run), ks, ok, sk9))


def Finished(+own9: Gv9.Wide, +far: Maybe<&2, Nat>, +y: Rt.Layout, +q2: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +vs: Lcd.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +ws: Lcd.Words(), +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +f: Nt.Fn, +ds: List<&2, A.Blk>) -> Type:
  Sigma<&1, &1, Lcd.Out, e => Sigma<&1, &1, Lcd.Out.is(y, q2, lq, ks, us, vs, ex, w, x, m, g, ws, xs, zs, a, ds, e), u =>
    (@+p: Nat -> Sp.Runs(p, Hp.Eng.max(g), Gv9.Leg.run(own9, 1n+p, Lc.Code.all(Sp.Tree.count(xs)), Lc.Ls(ws, a, f, Nil{}), Lm.St(m, r, Fa.Eng(far, g), us), fs), Me0.Out.res(far, e, vs, p, f, fs)))>>

def run.of(+own9: Gv9.Wide, +far: Maybe<&2, Nat>, +k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +vs: Lcd.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Lcd.Spots(), +old: Lcd.Spots(), +ws: Lcd.Words(), +given: Lcd0.Given(Gv9.low(own9), k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +has: Fa.Has(y, fs), +fo: Fa.Ok(far, g), +f: Nt.Fn, +be: Sp.Le(Nat.add(Rl.Watch.back(), w), Sp.Regs.end(r)), +v: Nt.Wd, +mt: Lcd.Words(), +rt: Sp.Regs, +ht: Hp.Eng, +run: {Rv1.Reserve(Gv9.low(own9), 2n+k, Lcd.Count(x, xs, zs), Lcd.Told(m, w, x, xs, zs), r, g, us, fs) == Nt.Res.ret{v, Lm.St(mt, rt, ht, us)} : Nt.Res}, +res: Nt.Res, +p: Nat,
  next: Ll0.Ends(own9, p, 4n+k, Lc.Code.saved(Sp.Tree.count(xs)), Lcd.Locals.of(f, w, x, xs, zs, a, ws, [v]), Lm.St(mt, rt, Fa.Eng(far, ht), us), fs, res), +sk9: Gv9.Side(own9, ks, g)) -> St.Later(p, 4n+k, Gv9.Leg.run(own9, 1n+p, Lc.Code.all(Sp.Tree.count(xs)), Lc.Ls(ws, a, f, Nil{}), Lm.St(m, r, Fa.Eng(far, g), us), fs), res):
  ((+fine, (+wide, ((+lnew, +found), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, (+placed2, +e11)), (+al, ((+four, (+base, (+bo1, +bo2))), ((+ck, +hk), (+ak, _))))),
    ((+pg, (+ok, (+sp, ((+grants, +bounds), (+marks, (+seez, +seex)))))), ((+flat, (+vx, +vz)), +much)))) = given
  +n = Sp.Tree.count(xs)
  +c = Lcd.Count(x, xs, zs)
  +end = Sp.Regs.end(r)
  +t = {Lm.St(mt, rt, Fa.Eng(far, ht), us) : Nt.State}
  +end2 = Fa.Top(far, g)
  +cap = {Fa.cap(far, g, ok, fo) : Ft.Cap(Sp.Pages.most(), end2)}
  +be2 = {K.le.trans(Nat.add(Rl.Watch.back(), w), end, end2, be, Fa.end.le(far, g, end, pg, fo)) : Sp.Le(Nat.add(Rl.Watch.back(), w), end2)}
  +run2 = {Fa0.call.up(own9, far, y, fs, has, 2n+k, Rt.Rt.reserve(), {==}, [Nt.Wd.num{c}], Lcd.Told(m, w, x, xs, zs), r, g, us, fo, v, mt, rt, ht, us, run, ks, ok, sk9) : {Rv0.Reserve(own9, 2n+k, c, Lcd.Told(m, w, x, xs, zs), r, Fa.Eng(far, g), us, fs) == Nt.Res.ret{v, t} : Nt.Res}}
  +len = {Ro.all.count(xs, m, new, old, ks, ws, seex) : {Nv.Wds.length(ws) == n : Nat}}
  Ll0.ends.all(own9, p, 4n+k, n, ws, len, a, f, w, Sp.Tree.count(zs), x, m, r, Fa.Eng(far, g), us, fs, end2, {==}, cap, be2, four, e11, marks, Lcd.x.le(x, hx), Lcd.room.sub(n, x, hn, hx), Sp.Tree.count(C.Keep(x, xs, zs)), Lcd.keep.count(x, xs, zs), Lcd.count.fits(c, w, end2, Lcd.count.small(x, xs, zs, hn, hx), be2, cap),
      v, t, res, Lc.later.up(p, 2n+k, 4n+k, Rv0.Reserve(own9, p, c, Lcd.Told(m, w, x, xs, zs), r, Fa.Eng(far, g), us, fs), Nt.Res.ret{v, t}, L.le.up(2n, 2n+k), St0.later(own9, p, 2n+k, Nt.Fn.rt{Rt.Rt.reserve()}, [Nt.Wd.num{c}], Lm.St(Lcd.Told(m, w, x, xs, zs), r, Fa.Eng(far, g), us), fs, v, t, run2)), next, Gv9.lane.count(own9, ks, w, g, ak, sk9, K.le.trans(Nat.add(Rl.Watch.back(), w), end, Gv9.Hi(own9), be, Gv9.side.end(own9, ks, g, end, ok, pg, sk9))), K.le.trans(Nat.add(Rl.Watch.back(), w), end, Gv9.Hi(own9), be, Gv9.side.end(own9, ks, g, end, ok, pg, sk9)))

def saved.of(+own9: Gv9.Wide, +far: Maybe<&2, Nat>, +k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +vs: Lcd.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Lcd.Spots(), +old: Lcd.Spots(), +ws: Lcd.Words(), +given: Lcd0.Given(Gv9.low(own9), k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +has: Fa.Has(y, fs), +fo: Fa.Ok(far, g), +f: Nt.Fn, +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +up: Lcd.Given.up(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1), +or: Lcd.Order(q, hp, top), +v2: Nt.Wd, +mt: Lcd.Words(), +rt: Sp.Regs, +ht: Hp.Eng, +hs: Lcd.Words(),
  +run: {Sp1.Fn.run(Gv9.low(own9), 4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Lc.Tidy.words(top, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), a, Rs.Regs.full(Lcd.Regs.up(q, hp, top, Lcd.Count(x, xs, zs), r, end1))), Lm.St(Lcd.Filled(m, w, x, xs, zs, ws, top), Lcd.Regs.up(q, hp, top, Lcd.Count(x, xs, zs), r, end1), h, us), fs) == Nt.Res.ret{v2, Lm.St(mt, rt, ht, hs)} : Nt.Res}, +res: Nt.Res, +p: Nat,
  next: Ll0.Ends(own9, p, 4n+k, Lc.Code.tidied(Sp.Tree.count(xs)), Lcd.Locals.of(f, w, x, xs, zs, a, ws, [Nt.Wd.adr{top}, Nt.Wd.num{0n}, v2]), Lm.St(mt, rt, Fa.Eng(far, ht), hs), fs, res), +sk9: Gv9.Side(own9, ks, g)) ->
  Ll0.Ends(own9, p, 4n+k, Lc.Code.saved(Sp.Tree.count(xs)), Lcd.Locals.of(f, w, x, xs, zs, a, ws, [Nt.Wd.adr{top}]), Lm.St(Lcd.Told(m, w, x, xs, zs), Lcd.Regs.up(q, hp, top, Lcd.Count(x, xs, zs), r, end1), Fa.Eng(far, h), us), fs, res):
  ((+fine, (+wide, ((+lnew, +found), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, (+placed2, +e11)), (+al, ((+four, (+base, (+bo1, +bo2))), ((+ck, +hk), (+ak, +far9))))),
    ((+pg, (+ok, (+sp, ((+grants, +bounds), (+marks, (+seez, +seex)))))), ((+flat, (+vx, +vz)), +much)))) = given
  (_, (+pg1, (+gr, (_, +le)))) = up
  ((+sa, _), +od9) = or
  +n = Sp.Tree.count(xs)
  +j = Sp.Tree.count(C.Keep(x, xs, zs))
  +r1 = Lcd.Regs.up(q, hp, top, Lcd.Count(x, xs, zs), r, end1)
  +m1 = Lcd.Told(m, w, x, xs, zs)
  +mp = Nt.Mem.put(ws, m1, top)
  +ok1 = {Re.engine.later(g, h, gr, ok) : En.Engine(h)}
  +cap = {En.cap.of(h, end1, ok1, pg1) : Ft.Cap(Sp.Pages.most(), end1)}
  +fo1 = {Fa.ok.later(far, g, h, gr, fo) : Fa.Ok(far, h)}
  +e2 = Fa.Top(far, h)
  +cap2 = {Fa.cap(far, h, ok1, fo1) : Ft.Cap(Sp.Pages.most(), e2)}
  +ee = {Fa.end.le(far, h, end1, pg1, fo1) : Sp.Le(end1, e2)}
  +t2 = {Lm.St(mt, rt, Fa.Eng(far, ht), hs) : Nt.State}
  +tw = Lc.Tidy.words(top, n, j, a, Rs.Regs.full(r1))
  +run2 = {Fa0.call.up(own9, far, y, fs, has, 4n+k, Rt.Rt.tidy(), {==}, tw, Lcd.Filled(m, w, x, xs, zs, ws, top), r1, h, us, fo1, v2, mt, rt, ht, hs, run, ks, ok1, Gv9.side.later(own9, ks, g, h, gr, sk9)) : {Sp0.Fn.run(own9, 4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, tw, Lm.St(Lcd.Filled(m, w, x, xs, zs, ws, top), r1, Fa.Eng(far, h), us), fs) == Nt.Res.ret{v2, t2} : Nt.Res}}
  +all = {Lcd.roots.end(Nat.sub(hp, Lm.Start(q)), j, n, top, end1, le) : Sp.Le(Nat.add(j, Nat.add(n, top)), end1)}
  +two = {Lcd.sum.end(j, n, top, end1, all) : Sp.And(Sp.Le(j, end1), Sp.Le(Nat.add(n, top), end1))}
  +je = {L.fst(Sp.Le(j, end1), Sp.Le(Nat.add(n, top), end1), two) : Sp.Le(j, end1)}
  +nt = {L.snd(Sp.Le(j, end1), Sp.Le(Nat.add(n, top), end1), two) : Sp.Le(Nat.add(n, top), end1)}
  +wt = {K.le.trans(w, Nat.add(Rl.Watch.back(), w), top, L.le.up(Rl.Watch.back(), w), K.le.trans(Nat.add(Rl.Watch.back(), w), Lm.Start(q), top, base, sa)) : Sp.Le(w, top)}
  +tt = {K.le.trans(Gv9.Lo(own9), w, top, four, wt) : Sp.Le(Gv9.Lo(own9), top)}
  +cj = {K.le.trans(Lcd.Count(x, xs, zs), Nat.add(Nat.sub(hp, Lm.Start(q)), Nat.add(Lcd.Count(x, xs, zs), top)), end1, K.le.trans(Lcd.Count(x, xs, zs), Nat.add(Lcd.Count(x, xs, zs), top), Nat.add(Nat.sub(hp, Lm.Start(q)), Nat.add(Lcd.Count(x, xs, zs), top)), K.le.add(Lcd.Count(x, xs, zs), top), L.le.up(Nat.sub(hp, Lm.Start(q)), Nat.add(Lcd.Count(x, xs, zs), top))), le) : Sp.Le(Lcd.Count(x, xs, zs), end1)}
  Ll0.ends.saved(own9, p, 4n+k, n, ws, Ro.all.count(xs, m, new, old, ks, ws, seex), a, f, w, j, top, m1, r1, Fa.Eng(far, h), us, fs, e2, {==}, K.le.trans(Nat.add(n, top), end1, e2, nt, ee), tt, Ft.below(Nat.add(n, top), end1, cap, nt), Ft.below(Lcd.Count(x, xs, zs), end1, cap, cj),
    copy.far(own9, far, p, 4n+k, y, q, us, placed, fs, has, lnew, j, mp, r1, h, ks, fo1, ok1, Gv9.side.later(own9, ks, g, h, gr, sk9), 1n+w, Nat.add(n, top), Cp0.copy.run(Gv9.low(own9), 4n+k, j, mp, r1, h, Rt.Runtime.funs.of(y), Lcd.copy.found(y), 1n+w, Nat.add(n, top), end1, pg1, cap, (Lcd.frames.below(w, j, Lm.Start(q), top, n, Lcd.small.keep(x, xs, zs, hn, hx), base, sa), all), K.le.trans(Gv9.Lo(own9), top, Nat.add(n, top), tt, L.le.up(n, top)), Lcd.steps.for(h, k, j, end1, ok1, pg1, Cl.much.later(g, h, k, gr, much), je), K.le.trans(Gv9.Lo(own9), w, 1n+w, four, L.le.up(1n, w)), Lw9.lane.high(Gv9.low(own9), ks, Lm.Start(q), Lm.Old(q), Nat.mul(Hp.Eng.max(g), Nt.Page.words()), Nat.add(n, top), j, far9, Gv9.side.low(own9, ks, g, sk9), K.le.trans(Lm.Old(q), top, Nat.add(n, top), od9, L.le.up(n, top)), K.le.trans(Nat.add(j, Nat.add(n, top)), end1, Nat.mul(Hp.Eng.max(g), Nt.Page.words()), all, Lw9.lane.most(g, h, end1, gr, ok1, pg1))))), v2, t2, res, St0.later(own9, p, 4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, tw, Lm.St(Lcd.Filled(m, w, x, xs, zs, ws, top), r1, Fa.Eng(far, h), us), fs, v2, t2, run2), next, (Lw9.lane.high(Gv9.low(own9), ks, Lm.Start(q), Lm.Old(q), Nat.mul(Hp.Eng.max(g), Nt.Page.words()), top, n, far9, Gv9.side.low(own9, ks, g, sk9), od9, K.le.trans(Nat.add(n, top), end1, Nat.mul(Hp.Eng.max(g), Nt.Page.words()), nt, Lw9.lane.most(g, h, end1, gr, ok1, pg1))), K.le.trans(Nat.add(n, top), end1, Gv9.Hi(own9), nt, Gv9.side.end(own9, ks, h, end1, ok1, pg1, Gv9.side.later(own9, ks, g, h, gr, sk9)))))

def back.of(+own9: Gv9.Wide, +far: Maybe<&2, Nat>, +k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +vs: Lcd.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Lcd.Spots(), +old: Lcd.Spots(), +ws: Lcd.Words(), +given: Lcd0.Given(Gv9.low(own9), k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +has: Fa.Has(y, fs), +fo: Fa.Ok(far, g), +f: Nt.Fn, +top: Nat, +b: Nat, +m3: Lcd.Words(), +rg: Sp.Regs, +h2: Hp.Eng, +ok2: En.Engine(h2), +pg2: {Sp.Regs.end(rg) == Nat.mul(Hp.Eng.pages(h2), Nt.Page.words()) : Nat}, +gr2: En.Grown(g, h2), +sb: Sp.Le(Lm.Old(q2), b), +all: Sp.Le(Nat.add(Sp.Tree.count(C.Keep(x, xs, zs)), Nat.add(Sp.Tree.count(xs), b)), Sp.Regs.end(rg)), +p: Nat, +sk9: Gv9.Side(own9, ks, g)) ->
  Ll0.Ends(own9, p, 4n+k, Lc.Code.tidied(Sp.Tree.count(xs)), Lcd.Locals.of(f, w, x, xs, zs, a, ws, [Nt.Wd.adr{top}, Nt.Wd.num{0n}, Nt.Wd.adr{b}]), Lm.St(m3, rg, Fa.Eng(far, h2), vs), fs, Ll.Goes(p, Sp.Tree.count(xs), f, b, Lm.St(Ba.Mem(m3, w, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), b), rg, Fa.Eng(far, h2), vs), Ba.Mem(m3, w, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), b), fs)):
  ((+fine, (+wide, ((+lnew, +found), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, (+placed2, +e11)), (+al, ((+four, (+base, (+bo1, +bo2))), ((+ck, +hk), (+ak, _))))),
    ((+pg, (+ok, (+sp, ((+grants, +bounds), (+marks, (+seez, +seex)))))), ((+flat, (+vx, +vz)), +much)))) = given
  +n = Sp.Tree.count(xs)
  +j = Sp.Tree.count(C.Keep(x, xs, zs))
  +end = Sp.Regs.end(rg)
  +cap = {En.cap.of(h2, end, ok2, pg2) : Ft.Cap(Sp.Pages.most(), end)}
  +fo2 = {Fa.ok.later(far, g, h2, gr2, fo) : Fa.Ok(far, h2)}
  +e2 = Fa.Top(far, h2)
  +cap2 = {Fa.cap(far, h2, ok2, fo2) : Ft.Cap(Sp.Pages.most(), e2)}
  +ee = {Fa.end.le(far, h2, end, pg2, fo2) : Sp.Le(end, e2)}
  +two = {Lcd.sum.end(j, n, b, end, all) : Sp.And(Sp.Le(j, end), Sp.Le(Nat.add(n, b), end))}
  +je = {L.fst(Sp.Le(j, end), Sp.Le(Nat.add(n, b), end), two) : Sp.Le(j, end)}
  +nb = {L.snd(Sp.Le(j, end), Sp.Le(Nat.add(n, b), end), two) : Sp.Le(Nat.add(n, b), end)}
  Ll0.ends.back(own9, p, 4n+k, n, ws, Ro.all.count(xs, m, new, old, ks, ws, seex), a, f, w, j, top, b, m3, rg, Fa.Eng(far, h2), vs, fs, e2, {==}, K.le.trans(Nat.add(n, b), end, e2, nb, ee), Ft.below(Nat.add(n, b), end, cap, nb), Ba.Mem(m3, w, n, j, b),
    copy.far(own9, far, p, 4n+k, y, q2, vs, placed2, fs, has, lnew, j, m3, rg, h2, ks, fo2, ok2, Gv9.side.later(own9, ks, g, h2, gr2, sk9), Nat.add(n, b), 1n+w, Bk0.back.run(Gv9.low(own9), 4n+k, j, m3, rg, h2, Rt.Runtime.funs.of(y), Lcd.copy.found(y), Nat.add(n, b), 1n+w, end, pg2, cap, (Lcd.frames.below(w, j, Lm.Old(q2), b, n, Lcd.small.keep(x, xs, zs, hn, hx), bo2, sb), all), K.le.trans(Gv9.Lo(own9), w, 1n+w, four, L.le.up(1n, w)), Lcd.steps.for(h2, k, j, end, ok2, pg2, Cl.much.later(g, h2, k, gr2, much), je), Lw9.lane.back(Gv9.low(own9), ks, w, j, Lm.Start(q), Lcd.small.keep(x, xs, zs, hn, hx), base, ak, Gv9.side.low(own9, ks, g, sk9)))), K.le.trans(Gv9.Lo(own9), w, b, four, K.le.trans(w, Nat.add(Rl.Watch.back(), w), b, L.le.up(Rl.Watch.back(), w), K.le.trans(Nat.add(Rl.Watch.back(), w), Lm.Old(q2), b, bo2, sb))), K.le.trans(Nat.add(n, b), end, Gv9.Hi(own9), nb, Gv9.side.end(own9, ks, h2, end, ok2, pg2, Gv9.side.later(own9, ks, g, h2, gr2, sk9))))

def Done(+own9: Gv9.Wide, +far: Maybe<&2, Nat>, +k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +vs: Lcd.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Lcd.Spots(), +old: Lcd.Spots(), +ws: Lcd.Words(), +f: Nt.Fn) -> Type:
  Finished(own9, far, y, q2, lq, ks, us, vs, ex, fs, w, x, m, r, g, ws, xs, zs, a, f, ds)

def goes.pack(+own9: Gv9.Wide, +far: Maybe<&2, Nat>, +k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +vs: Lcd.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Lcd.Spots(), +old: Lcd.Spots(), +ws: Lcd.Words(), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +b: Nat, +m3: Lcd.Words(), +rg: Sp.Regs, +h2: Hp.Eng, +cs: Lcd.Spots(), lands: Ba.Lands(y, q2, lq, ks, w, x, m, g, ws, xs, C.Keep(x, xs, zs), a, ds, b, m3, rg, h2, cs), +sy: Lm.Stay(ex, m, Ba.Mem(m3, w, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), b)),
  runs: @+p: Nat -> St.Later(p, 4n+k, Gv9.Leg.run(own9, 1n+p, Lc.Code.all(Sp.Tree.count(xs)), Lc.Ls(ws, a, f, Nil{}), Lm.St(m, r, Fa.Eng(far, g), us), fs), Ll.Goes(p, Sp.Tree.count(xs), f, b, Lm.St(Ba.Mem(m3, w, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), b), rg, Fa.Eng(far, h2), vs), Ba.Mem(m3, w, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), b), fs))) -> Done(own9, far, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  (+y1, (+y2, +fact)) = lands
  +m4 = Ba.Mem(m3, w, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), b)
  (Lcd.Out.goes{m4, rg, h2, cs, Hp.Mem.words(Sp.Tree.count(xs), m4, b), y1, y2}, ((fact, sy), +p => Cl.runs(p, 4n+k, Hp.Eng.max(g), Gv9.Leg.run(own9, 1n+p, Lc.Code.all(Sp.Tree.count(xs)), Lc.Ls(ws, a, f, Nil{}), Lm.St(m, r, Fa.Eng(far, g), us), fs), Ll.Goes(p, Sp.Tree.count(xs), f, b, Lm.St(m4, rg, Fa.Eng(far, h2), vs), m4, fs), steps, runs(p))))

def full.pack(+own9: Gv9.Wide, +far: Maybe<&2, Nat>, +k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +vs: Lcd.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Lcd.Spots(), +old: Lcd.Spots(), +ws: Lcd.Words(), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +m3: Lcd.Words(), +rg: Sp.Regs, +h2: Hp.Eng, +hs: Lcd.Words(), +fact: Sp.And(En.Grown(g, h2), Sp.And({Hp.Lim.is_none(lq) == True{} : Bool}, Sp.And(En.Stopped(y, g, h2), Sh.Stays(ks, m, m3)))), +eh: Sp.And(Lm.Ways(ex, Lm.Was{m, 0n, 0n}, us, vs, hs, m3), Lm.Stay(ex, m, m3)),
  runs: @+p: Nat -> St.Later(p, 4n+k, Gv9.Leg.run(own9, 1n+p, Lc.Code.all(Sp.Tree.count(xs)), Lc.Ls(ws, a, f, Nil{}), Lm.St(m, r, Fa.Eng(far, g), us), fs), Leg.done(Nt.Status.memory(), Lm.St(m3, rg, Fa.Eng(far, h2), hs)))) -> Done(own9, far, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  (Lcd.Out.full{m3, rg, h2, hs}, ((fact, eh), +p => Cl.runs(p, 4n+k, Hp.Eng.max(g), Gv9.Leg.run(own9, 1n+p, Lc.Code.all(Sp.Tree.count(xs)), Lc.Ls(ws, a, f, Nil{}), Lm.St(m, r, Fa.Eng(far, g), us), fs), Leg.done(Nt.Status.memory(), Lm.St(m3, rg, Fa.Eng(far, h2), hs)), steps, runs(p))))

def goes.of(+own9: Gv9.Wide, +far: Maybe<&2, Nat>, +k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +vs: Lcd.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Lcd.Spots(), +old: Lcd.Spots(), +ws: Lcd.Words(), +given: Lcd0.Given(Gv9.low(own9), k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +has: Fa.Has(y, fs), +fo: Fa.Ok(far, g), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +up: Lcd.Given.up(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1), +or: Lcd.Order(q, hp, top), +ro: Lcd.Rooted.all(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top), +be: Sp.Le(Nat.add(Rl.Watch.back(), w), Sp.Regs.end(r)),
  +rs: {Rv1.Reserve(Gv9.low(own9), 2n+k, Lcd.Count(x, xs, zs), Lcd.Told(m, w, x, xs, zs), r, g, us, fs) == Nt.Res.ret{Nt.Wd.adr{top}, Lm.St(Lcd.Told(m, w, x, xs, zs), Lcd.Regs.up(q, hp, top, Lcd.Count(x, xs, zs), r, end1), h, us)} : Nt.Res}, +fl: Nt.Wd, +ys: Sp.Tree, +kept: Ke.Flat.kept(fl, Hp.Eng.max(h), ds, Lcd.Roots(x, xs, zs), ys), +gr: En.Grown(g, h), +li: H.Lists(xs),
  +b: Nat, +m3: Lcd.Words(), +rg: Sp.Regs, +h2: Hp.Eng, +cs: Lcd.Spots(), +run: {Sp1.Fn.run(Gv9.low(own9), 4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Lc.Tidy.words(top, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), a, Rs.Regs.full(Lcd.Regs.up(q, hp, top, Lcd.Count(x, xs, zs), r, end1))), Lm.St(Lcd.Filled(m, w, x, xs, zs, ws, top), Lcd.Regs.up(q, hp, top, Lcd.Count(x, xs, zs), r, end1), h, us), fs) == Nt.Res.ret{Nt.Wd.adr{b}, Lm.St(m3, rg, h2, vs)} : Nt.Res},
  +got: Lm.Got.is(y, q2, lq, fl, False{}, C.Marked(ks, w), Lm.Was{Lcd.Filled(m, w, x, xs, zs, ws, top), top, 0n}, h, ys, a, Rm.Got.goes{b, m3, rg, h2, cs}), +sf: Hp.Spots.same(Lm.Aim.ps(ex), m, Lcd.Filled(m, w, x, xs, zs, ws, top)), +af: Lm.Off(ex, w, Rl.Watch.back()), +s3: Lm.Stay(ex, Lcd.Filled(m, w, x, xs, zs, ws, top), m3), +sk9: Gv9.Side(own9, ks, g)) -> Done(own9, far, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  (_, ((+ob, _), (_, (+pg2, (+ok2, (+gr2, (_, (_, (_, (+low, (+topped2, (+te2, _)))))))))))) = got
  +le2 = K.le.trans(Nat.add(Sp.Tree.count(ys), b), Rm.Top(rg), Sp.Regs.end(rg), low, te2)
  +m2 = Lcd.Filled(m, w, x, xs, zs, ws, top)
  +ec = {Equal.trans(Nat, Sp.Tree.count(ys), Sp.Tree.count(Lcd.Roots(x, xs, zs)), Lcd.Count(x, xs, zs), Cl.kept.count(fl, Hp.Eng.max(h), ds, Lcd.Roots(x, xs, zs), ys, kept), Lcd.roots.count(x, xs, zs)) : {Sp.Tree.count(ys) == Lcd.Count(x, xs, zs) : Nat}}
  +all = {Lcd.goes.end(Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), Sp.Tree.count(ys), b, Sp.Regs.end(rg), ec, le2) : Sp.Le(Nat.add(Sp.Tree.count(C.Keep(x, xs, zs)), Nat.add(Sp.Tree.count(xs), b)), Sp.Regs.end(rg))}
  +m4 = Ba.Mem(m3, w, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), b)
  goes.pack(own9, far, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f, steps, b, m3, rg, h2, cs, Ba.landed(y, q2, lq, ks, w, x, m, m2, top, g, h, ws, xs, C.Keep(x, xs, zs), new, old, Lcd0.from.of(Gv9.low(own9), k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, hp, top, h, end1, up, ro), a, ds, fl, ys, b, m3, rg, h2, cs, got, li, kept), Lcd0.stay.back(Gv9.low(own9), ex, y, q, q2, lq, ks, us, vs, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, k, r, given, m2, m3, rg, cs, topped2, b, sf, af, s3),
    +p => run.of(own9, far, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, has, fo, f, be, Nt.Wd.adr{top}, Lcd.Told(m, w, x, xs, zs), Lcd.Regs.up(q, hp, top, Lcd.Count(x, xs, zs), r, end1), h, rs, Ll.Goes(p, Sp.Tree.count(xs), f, b, Lm.St(m4, rg, Fa.Eng(far, h2), vs), m4, fs), p,
      saved.of(own9, far, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, has, fo, f, hp, top, h, end1, up, or, Nt.Wd.adr{b}, m3, rg, h2, vs, run, Ll.Goes(p, Sp.Tree.count(xs), f, b, Lm.St(m4, rg, Fa.Eng(far, h2), vs), m4, fs), p, back.of(own9, far, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, has, fo, f, top, b, m3, rg, h2, ok2, pg2, Re.grown.join(g, h, h2, gr, gr2), ob, all, p, sk9), sk9), sk9))

def tidied.end(+own9: Gv9.Wide, +far: Maybe<&2, Nat>, +k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +vs: Lcd.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Lcd.Spots(), +old: Lcd.Spots(), +ws: Lcd.Words(), +given: Lcd0.Given(Gv9.low(own9), k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +has: Fa.Has(y, fs), +fo: Fa.Ok(far, g), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +up: Lcd.Given.up(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1), +or: Lcd.Order(q, hp, top), +ro: Lcd.Rooted.all(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top), +be: Sp.Le(Nat.add(Rl.Watch.back(), w), Sp.Regs.end(r)),
  +rs: {Rv1.Reserve(Gv9.low(own9), 2n+k, Lcd.Count(x, xs, zs), Lcd.Told(m, w, x, xs, zs), r, g, us, fs) == Nt.Res.ret{Nt.Wd.adr{top}, Lm.St(Lcd.Told(m, w, x, xs, zs), Lcd.Regs.up(q, hp, top, Lcd.Count(x, xs, zs), r, end1), h, us)} : Nt.Res}, +fl: Nt.Wd, +ys: Sp.Tree, +kept: Ke.Flat.kept(fl, Hp.Eng.max(h), ds, Lcd.Roots(x, xs, zs), ys), +ok1: En.Engine(h), +gr: En.Grown(g, h), +li: H.Lists(xs), +len: {Nv.Wds.length(ws) == Sp.Tree.count(xs) : Nat},
  +hs: Lcd.Words(), e: Rm.Got, +run: {Sp1.Fn.run(Gv9.low(own9), 4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Lc.Tidy.words(top, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), a, Rs.Regs.full(Lcd.Regs.up(q, hp, top, Lcd.Count(x, xs, zs), r, end1))), Lm.St(Lcd.Filled(m, w, x, xs, zs, ws, top), Lcd.Regs.up(q, hp, top, Lcd.Count(x, xs, zs), r, end1), h, us), fs) == R.Res.wide(Rm.Got.res(e), hs) : Nt.Res},
  +got: Lm.Got.is(y, q2, lq, fl, False{}, C.Marked(ks, w), Lm.Was{Lcd.Filled(m, w, x, xs, zs, ws, top), top, 0n}, h, ys, a, e), +af: Lm.Off(ex, w, Rl.Watch.back()), +th: Lcd.Then(ex, Lm.Was{Lcd.Filled(m, w, x, xs, zs, ws, top), top, 0n}, e, us, vs, hs), sf: Hp.Spots.same(Lm.Aim.ps(ex), m, Lcd.Filled(m, w, x, xs, zs, ws, top)), +sk9: Gv9.Side(own9, ks, g)) -> Done(own9, far, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  match e run got th sf:
    case Rm.Got.goes{+b, +m3, +rg, +h2, +cs} +run2 +fact Tuple{+eh, +s3} +sf0:
      goes.of(own9, far, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, has, fo, f, steps, hp, top, h, end1, up, or, ro, be, rs, fl, ys, kept, gr, li, b, m3, rg, h2, cs, (%eh : {Sp1.Fn.run(Gv9.low(own9), 4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Lc.Tidy.words(top, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), a, Rs.Regs.full(Lcd.Regs.up(q, hp, top, Lcd.Count(x, xs, zs), r, end1))), Lm.St(Lcd.Filled(m, w, x, xs, zs, ws, top), Lcd.Regs.up(q, hp, top, Lcd.Count(x, xs, zs), r, end1), h, us), fs) == Nt.Res.ret{Nt.Wd.adr{b}, Lm.St(m3, rg, h2, _)} : Nt.Res}; run2), fact, sf0, af, s3, sk9)
    case Rm.Got.full{+m3, +rg, +h2} +run2 Tuple{gr2, Tuple{no, Tuple{why, st}}} Tuple{eh, s3} +sf0:
      +t = Lm.St(m3, rg, Fa.Eng(far, h2), hs)
      +gg = {gr2 : En.Grown(h, h2)}
      full.pack(own9, far, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f, steps, m3, rg, h2, hs, (Re.grown.join(g, h, h2, gr, gg), (no, (Re.stopped.join(y, g, h, h2, gr, why), Lcd.full.stays(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top, m3, ro, st)))), (Lm.ways.before(ex, m, Lcd.Filled(m, w, x, xs, zs, ws, top), top, us, vs, hs, m3, sf0, eh), Lcd.stay.join(ex, m, Lcd.Filled(m, w, x, xs, zs, ws, top), m3, sf0, s3)), +p => run.of(own9, far, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, has, fo, f, be, Nt.Wd.adr{top}, Lcd.Told(m, w, x, xs, zs), Lcd.Regs.up(q, hp, top, Lcd.Count(x, xs, zs), r, end1), h, rs, Leg.done(Nt.Status.memory(), t), p,
        saved.of(own9, far, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, has, fo, f, hp, top, h, end1, up, or, Nt.Wd.none{}, m3, rg, h2, hs, run2, Leg.done(Nt.Status.memory(), t), p, Ll0.ends.none(own9, p, 4n+k, Sp.Tree.count(xs), ws, len, a, f, w, Sp.Tree.count(C.Keep(x, xs, zs)), top, t, fs), sk9), sk9))

def tidied.open(+own9: Gv9.Wide, +far: Maybe<&2, Nat>, +k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +vs: Lcd.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Lcd.Spots(), +old: Lcd.Spots(), +ws: Lcd.Words(), +given: Lcd0.Given(Gv9.low(own9), k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +has: Fa.Has(y, fs), +fo: Fa.Ok(far, g), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +up: Lcd.Given.up(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1), +or: Lcd.Order(q, hp, top), +ro: Lcd.Rooted.all(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top),
  +rs: {Rv1.Reserve(Gv9.low(own9), 2n+k, Lcd.Count(x, xs, zs), Lcd.Told(m, w, x, xs, zs), r, g, us, fs) == Nt.Res.ret{Nt.Wd.adr{top}, Lm.St(Lcd.Told(m, w, x, xs, zs), Lcd.Regs.up(q, hp, top, Lcd.Count(x, xs, zs), r, end1), h, us)} : Nt.Res}, ti: Lcd0.Tidied.up(Gv9.low(own9), k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1), +sk9: Gv9.Side(own9, ks, g)) -> Done(own9, far, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  ((+fine, (+wide, ((+lnew, +found), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, (+placed2, +e11)), (+al, ((+four, (+base, (+bo1, +bo2))), ((+ck, +hk), (+ak, _))))),
    ((+pg, (+ok, (+sp, ((+grants, +bounds), (+marks, (+seez, +seex)))))), ((+flat, (+vx, +vz)), +much)))) = given
  ((_, (_, (_, (+te, _)))), (_, (+gr, _))) = up
  ((+sf, +af), (+e, (+hs, (+fl, (+ys, (+run, (+got, (+kept, +th)))))))) = ti
  tidied.end(own9, far, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, has, fo, f, steps, hp, top, h, end1, up, or, ro, Lcd.base.end(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, or, te, base), rs, fl, ys, kept, Re.engine.later(g, h, gr, ok), gr, Ro.all.lists(xs, m, new, old, ks, ws, seex), Ro.all.count(xs, m, new, old, ks, ws, seex), hs, e, run, got, af, th, sf, sk9)

def reserved.goes(+own9: Gv9.Wide, +far: Maybe<&2, Nat>, +k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +vs: Lcd.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Lcd.Spots(), +old: Lcd.Spots(), +ws: Lcd.Words(), +given: Lcd0.Given(Gv9.low(own9), k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +has: Fa.Has(y, fs), +fo: Fa.Ok(far, g), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +up: Lcd.Given.up(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1),
  +rs: {Rv1.Reserve(Gv9.low(own9), 2n+k, Lcd.Count(x, xs, zs), Lcd.Told(m, w, x, xs, zs), r, g, us, fs) == Nt.Res.ret{Nt.Wd.adr{top}, Lm.St(Lcd.Told(m, w, x, xs, zs), Lcd.Regs.up(q, hp, top, Lcd.Count(x, xs, zs), r, end1), h, us)} : Nt.Res}, +or: Lcd.Order(q, hp, top), ti: @+up1: Lcd.Given.up(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1) -> @+ro1: Lcd.Rooted.all(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top) -> Lcd0.Tidied.up(Gv9.low(own9), k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1), +sk9: Gv9.Side(own9, ks, g)) -> Done(own9, far, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  +ro = {Lcd0.rooted.all(Gv9.low(own9), k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, hp, top, h, Lcd0.placed.all(Gv9.low(own9), k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, hp, top, h, end1, up, or)) : Lcd.Rooted.all(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top)}
  tidied.open(own9, far, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, has, fo, f, steps, hp, top, h, end1, up, or, ro, rs, ti(up)(ro), sk9)

def reserved.full(+own9: Gv9.Wide, +far: Maybe<&2, Nat>, +k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +vs: Lcd.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Lcd.Spots(), +old: Lcd.Spots(), +ws: Lcd.Words(), +given: Lcd0.Given(Gv9.low(own9), k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +has: Fa.Has(y, fs), +fo: Fa.Ok(far, g), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +be: Sp.Le(Nat.add(Rl.Watch.back(), w), Sp.Regs.end(r)), +h: Hp.Eng, +rg: Sp.Regs,
  +rs: {Rv1.Reserve(Gv9.low(own9), 2n+k, Lcd.Count(x, xs, zs), Lcd.Told(m, w, x, xs, zs), r, g, us, fs) == Nt.Res.ret{Nt.Wd.none{}, Lm.St(Lcd.Told(m, w, x, xs, zs), rg, h, us)} : Nt.Res}, +fact: Sp.And(En.Grown(g, h), Sp.And({Hp.Lim.is_none(lq) == True{} : Bool}, En.Stopped(y, g, h))), +tl: Hp.Spots.same(Lm.Aim.ps(ex), m, Lcd.Told(m, w, x, xs, zs)), +sk9: Gv9.Side(own9, ks, g)) -> Done(own9, far, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  ((+fine, (+wide, ((+lnew, +found), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, (+placed2, +e11)), (+al, ((+four, (+base, (+bo1, +bo2))), ((+ck, +hk), (+ak, +far0))))),
    ((+pg, (+ok, (+sp, ((+grants, +bounds), (+marks, (+seez, +seex)))))), ((+flat, (+vx, +vz)), +much)))) = given
  +t = Lm.St(Lcd.Told(m, w, x, xs, zs), rg, Fa.Eng(far, h), us)
  +len = {Ro.all.count(xs, m, new, old, ks, ws, seex) : {Nv.Wds.length(ws) == Sp.Tree.count(xs) : Nat}}
  full.pack(own9, far, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f, steps, Lcd.Told(m, w, x, xs, zs), rg, h, us, Lcd.told.full(y, lq, ks, w, x, xs, zs, m, g, h, Gv9.four(own9, w, four), ak, fact), (Lm.ways.none(ex, m, us, vs, Lcd.Told(m, w, x, xs, zs), tl), Lcd.stay.of(ex, m, Lcd.Told(m, w, x, xs, zs), tl)), +p => run.of(own9, far, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, has, fo, f, be, Nt.Wd.none{}, Lcd.Told(m, w, x, xs, zs), rg, h, rs, Leg.done(Nt.Status.memory(), t), p, Ll0.ends.short(own9, p, 4n+k, Sp.Tree.count(xs), ws, len, a, f, w, Sp.Tree.count(C.Keep(x, xs, zs)), t, fs), sk9))

def reserved.end(+own9: Gv9.Wide, +far: Maybe<&2, Nat>, +k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +vs: Lcd.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Lcd.Spots(), +old: Lcd.Spots(), +ws: Lcd.Words(), +given: Lcd0.Given(Gv9.low(own9), k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +has: Fa.Has(y, fs), +fo: Fa.Ok(far, g), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), p: Rs.Pre, +pre: Rv.Pre.is(y, q, lq, new, old, Rs.Regs.from(r), Rs.Regs.to(r), Rs.Regs.full(r), Sp.Regs.end(r), p),
  kept: Rv.Kept(y, q, lq, p, Lcd.Count(x, xs, zs), Lcd.Told(m, w, x, xs, zs), r, g, us, Rv1.Reserve(Gv9.low(own9), 2n+k, Lcd.Count(x, xs, zs), Lcd.Told(m, w, x, xs, zs), r, g, us, fs)), ord: Lcd.Order(q, Rs.Pre.hp(p), Rs.Pre.top(p)), ti: Lcd0.Tidies(Gv9.low(own9), k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, Rs.Pre.hp(p), Rs.Pre.top(p)), +tl: Hp.Spots.same(Lm.Aim.ps(ex), m, Lcd.Told(m, w, x, xs, zs)), +sk9: Gv9.Side(own9, ks, g)) -> Done(own9, far, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  match p pre kept ord ti:
    case Rs.Pre{+hp, +top} +pr Inl{Tuple{+h, Tuple{+end1, Tuple{+run, Tuple{pg1, Tuple{gr, Tuple{ee, le}}}}}}} or0 ti0:
      reserved.goes(own9, far, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, has, fo, f, steps, hp, top, h, end1, (pr, (pg1, (gr, (ee, le)))), run, or0, ti0(h)(end1), sk9)
    case Rs.Pre{+hp, +top} +pr Inr{Tuple{+h, Tuple{+rg, Tuple{+run, +fact}}}} or0 _:
      reserved.full(own9, far, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, has, fo, f, steps, Lcd0.base.of(Gv9.low(own9), k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, hp, top, Lcd.pre.end(y, q, lq, new, old, r, hp, top, pr), or0), h, rg, run, fact, tl, sk9)

def finished.with(+own9: Gv9.Wide, +far: Maybe<&2, Nat>, +k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +vs: Lcd.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Lcd.Spots(), +old: Lcd.Spots(), +ws: Lcd.Words(), +given: Lcd0.Given(Gv9.low(own9), k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +has: Fa.Has(y, fs), +fo: Fa.Ok(far, g), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), p: Rs.Pre, +pre: Rv.Pre.is(y, q, lq, new, old, Rs.Regs.from(r), Rs.Regs.to(r), Rs.Regs.full(r), Sp.Regs.end(r), p),
  kept: Rv.Kept(y, q, lq, p, Lcd.Count(x, xs, zs), Lcd.Told(m, w, x, xs, zs), r, g, us, Rv1.Reserve(Gv9.low(own9), 2n+k, Lcd.Count(x, xs, zs), Lcd.Told(m, w, x, xs, zs), r, g, us, fs)), ord: Lcd.Orders(y, q, lq, new, old, r), ti: @+hp: Nat -> @+top: Nat -> Lcd0.Tidies(Gv9.low(own9), k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top), +tl: Hp.Spots.same(Lm.Aim.ps(ex), m, Lcd.Told(m, w, x, xs, zs)), +sk9: Gv9.Side(own9, ks, g)) -> Done(own9, far, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  match p pre kept:
    case Rs.Pre{+hp, +top} +pr +kp:
      reserved.end(own9, far, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, has, fo, f, steps, Rs.Pre{hp, top}, pr, kp, ord(hp)(top)(pr), ti(hp)(top), tl, sk9)

def finished(+own9: Gv9.Wide, +far: Maybe<&2, Nat>, +k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +vs: Lcd.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Lcd.Spots(), +old: Lcd.Spots(), +ws: Lcd.Words(), +given: Lcd0.Given(Gv9.low(own9), k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +has: Fa.Has(y, fs), +fo: Fa.Ok(far, g), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), re: Rv1.Reserved(Gv9.low(own9), y, q, lq, 2n+k, Lcd.Count(x, xs, zs), Lcd.Told(m, w, x, xs, zs), r, g, us, new, old, fs), ord: Lcd.Orders(y, q, lq, new, old, r), ti: @+hp: Nat -> @+top: Nat -> Lcd0.Tidies(Gv9.low(own9), k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top), +tl: Hp.Spots.same(Lm.Aim.ps(ex), m, Lcd.Told(m, w, x, xs, zs)), +sk9: Gv9.Side(own9, ks, g)) -> Done(own9, far, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  (+p, (+pre, kept)) = re
  finished.with(own9, far, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, has, fo, f, steps, p, pre, kept, ord, ti, tl, sk9)

def Collected(+own9: Gv9.Wide, +far: Maybe<&2, Nat>, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +ws: Lcd.Words(), +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +f: Nt.Fn, +ds: List<&2, A.Blk>) -> Type:
  Sigma<&1, &1, C.End, e => Sigma<&1, &1, C.End.is(y, q, lq, ks, w, x, m, g, ws, xs, zs, a, ds, e), u =>
    (@+p: Nat -> Sp.Runs(p, Hp.Eng.max(g), Gv9.Leg.run(own9, 1n+p, Lc.Code.all(Sp.Tree.count(xs)), Lc.Ls(ws, a, f, Nil{}), Lm.St(m, r, Fa.Eng(far, g), us), fs), Me0.End.res(far, e, us, p, f)))>>

def end.of(+own9: Gv9.Wide, +far: Maybe<&2, Nat>, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +ws: Lcd.Words(), +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +f: Nt.Fn, +ds: List<&2, A.Blk>, +so: Sp.Le(Lm.Start(q), Lm.Old(q)), e: Lcd.Out, ok: Lcd.Out.is(y, q, lq, ks, us, us, Lm.Nothing(), w, x, m, g, ws, xs, zs, a, ds, e),
  runs: @+p: Nat -> Sp.Runs(p, Hp.Eng.max(g), Gv9.Leg.run(own9, 1n+p, Lc.Code.all(Sp.Tree.count(xs)), Lc.Ls(ws, a, f, Nil{}), Lm.St(m, r, Fa.Eng(far, g), us), fs), Me0.Out.res(far, e, us, p, f, fs))) -> Collected(own9, far, y, q, lq, ks, us, fs, w, x, m, r, g, ws, xs, zs, a, f, ds):
  match e ok:
    case Lcd.Out.goes{+m1, +r1, +g1, +cs, +vs1, +ys, +fs1} Tuple{Tuple{Tuple{Tuple{fit, topped}, state}, Tuple{_, rest}}, _}:
      (C.End.goes{m1, r1, g1, cs, vs1, ys, fs1}, (((Ba.fits.of(y, q, r1, cs, so, topped, fit), state), rest), runs))
    case Lcd.Out.full{+m1, +r1, +g1, +hs} Tuple{fact, Tuple{Inl{Tuple{+eh, _}}, _}}:
      (C.End.full{m1, r1, g1}, (fact, (%eh : (@+p: Nat -> Sp.Runs(p, Hp.Eng.max(g), Gv9.Leg.run(own9, 1n+p, Lc.Code.all(Sp.Tree.count(xs)), Lc.Ls(ws, a, f, Nil{}), Lm.St(m, r, Fa.Eng(far, g), us), fs), Leg.done(Nt.Status.memory(), Lm.St(m1, r1, Fa.Eng(far, g1), _)))); runs)))
    case Lcd.Out.full{+m1, +r1, +g1, +hs} Tuple{fact, Tuple{Inr{Tuple{+eh, _}}, _}}:
      (C.End.full{m1, r1, g1}, (fact, (%eh : (@+p: Nat -> Sp.Runs(p, Hp.Eng.max(g), Gv9.Leg.run(own9, 1n+p, Lc.Code.all(Sp.Tree.count(xs)), Lc.Ls(ws, a, f, Nil{}), Lm.St(m, r, Fa.Eng(far, g), us), fs), Leg.done(Nt.Status.memory(), Lm.St(m1, r1, Fa.Eng(far, g1), _)))); runs)))

def outside(+own9: Gv9.Wide, +far: Maybe<&2, Nat>, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +ws: Lcd.Words(), +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +f: Nt.Fn, +ds: List<&2, A.Blk>, +so: Sp.Le(Lm.Start(q), Lm.Old(q)), h: Finished(own9, far, y, q, lq, ks, us, us, Lm.Nothing(), fs, w, x, m, r, g, ws, xs, zs, a, f, ds)) ->
  Collected(own9, far, y, q, lq, ks, us, fs, w, x, m, r, g, ws, xs, zs, a, f, ds):
  match h:
    case Tuple{+e, Tuple{ok, runs}}:
      end.of(own9, far, y, q, lq, ks, us, fs, w, x, m, r, g, ws, xs, zs, a, f, ds, so, e, ok, runs)

def collect.of(+own9: Gv9.Wide, +far: Maybe<&2, Nat>, +k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Lcd.Spots(), +old: Lcd.Spots(), +ws: Lcd.Words(), +side: Lcd0.Side(Gv9.low(own9), k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +has: Fa.Has(y, fs), +fo: Fa.Ok(far, g), +bo: Rv.Before(y, q), +fit: C.Fits(y, q, r, new, old), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +sk9: Gv9.Side(own9, ks, g)) -> Collected(own9, far, y, q, lq, ks, us, fs, w, x, m, r, g, ws, xs, zs, a, f, ds):
  outside(own9, far, y, q, lq, ks, us, fs, w, x, m, r, g, ws, xs, zs, a, f, ds, Lcd.start.old(y, q, r, new, old, bo, fit), finished(own9, far, k, y, q, q, lq, ks, us, us, Lm.Nothing(), fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, Lcd0.given.of(Gv9.low(own9), k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, side), has, fo, f, steps, Lcd0.reserve.of(Gv9.low(own9), k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, side),
    +hp => +top => +pre => Lcd.order.of(y, q, lq, new, old, r, hp, top, pre, Lcd.order.apart(y, q, lq, new, old, r, bo, hp, top, pre)),
    +hp => +top => +h => +end1 => +up => +ro => Lcd0.tidied.side(Gv9.low(own9), k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, side, bo, hp, top, h, end1, up, ro, Gv9.side.low(own9, ks, g, sk9)), Unit{}, sk9))

def collect.lane(+own9: Gv9.Wide, +far: Maybe<&2, Nat>, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +f: Nt.Fn, +ds: List<&2, A.Blk>, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Lcd.Spots(), +old: Lcd.Spots(), +ws: Lcd.Words(),
  +asks: C.Asks(y, lq, fs, Sp.Tree.count(xs), x, a, zs), +place: C0.Place(Gv9.low(own9), y, q, lq, ks, us, w, G.Most(g)), +space: C.Space(y, q, lq, ks, w, x, m, r, g, new, old, ws, xs, zs), +within: Lm.Within(lq, Nat.add(Mk.Size(new), Mk.Size(old))), +arrays: C.Arrays(m, g, xs, zs, ds), +has: Fa.Has(y, fs), +fo: Fa.Ok(far, g), +sk9: Gv9.Side(own9, ks, g)) -> Collected(own9, far, y, q, lq, ks, us, fs, w, x, m, r, g, ws, xs, zs, a, f, ds):
  +k = Cl.Steps.of(g)
  collect.of(own9, far, k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, (asks, (place, (space, (within, (arrays, Cl.much.of(g)))))), has, fo, Lcd0.place.before(Gv9.low(own9), y, q, lq, ks, us, w, G.Most(g), place), Lcd.space.fits(y, q, lq, ks, w, x, m, r, g, new, old, ws, xs, zs, space), f, Cl.steps.of(g), sk9)
