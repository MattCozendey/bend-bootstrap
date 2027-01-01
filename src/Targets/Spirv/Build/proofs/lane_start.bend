# A collection of a lane that sees more pages than those of its piece
# ===================================================================
#
# The end of ../../../../Compiler/Runtime/proofs/lane_collected.bend again, in a stop and outside of one: the memory has the pages of Fa.Eng (lane_far.bend), and the run is the one up to the jump that goes back to
# the function that called (lane_leg.bend), so that a run can be said to come there.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_marks.bend as Mk
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_copy.bend as Cp
import ../../../../Compiler/Runtime/proofs/gc_back.bend as Bk
import ../../../../Compiler/Runtime/proofs/gc_steps.bend as St
import ../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../Compiler/Runtime/proofs/gc_reach.bend as Re
import ../../../../Compiler/Runtime/proofs/gc_room.bend as Rm
import ../../../../Compiler/Runtime/proofs/gc_reserve.bend as Rs
import ../../../../Compiler/Runtime/proofs/gc_kept.bend as Ke
import ../../../../Compiler/Runtime/proofs/gc_collect.bend as Cl
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh
import ../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../Compiler/Runtime/proofs/lane_gather.bend as G
import ../../../../Compiler/Runtime/proofs/lane_reserve.bend as Rv
import ../../../../Compiler/Runtime/proofs/lane_hold.bend as H
import ../../../../Compiler/Runtime/proofs/lane_code.bend as Lc
import ../../../../Compiler/Runtime/proofs/lane_collect.bend as C
import ../../../../Compiler/Runtime/proofs/lane_rooted.bend as Ro
import ../../../../Compiler/Runtime/proofs/lane_back.bend as Ba
import ../../../../Compiler/Runtime/proofs/lane_collected.bend as Lcd
import ../../../../Compiler/Native/proofs/leg.bend as Leg
import ./lane_far.bend as Fa
import ./lane_leg.bend as Ll

def Out.res(+far: Maybe<&2, Nat>, e: Lcd.Out, +vs: Lcd.Words(), +p: Nat, +f: Nt.Fn, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  match e:
    case Lcd.Out.goes{+m, +r, +g, _, +ws, _, _}:
      Leg.goto(p, Nt.Wd.hdr{0n, f}, ws, Lm.St(m, r, Fa.Eng(far, g), vs))
    case Lcd.Out.full{+m, +r, +g, +hs}:
      Leg.done(Nt.Status.memory(), Lm.St(m, r, Fa.Eng(far, g), hs))

def Finished(+far: Maybe<&2, Nat>, +y: Rt.Layout, +q2: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +vs: Lcd.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +ws: Lcd.Words(), +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +f: Nt.Fn, +ds: List<&2, A.Blk>) -> Type:
  Sigma<&1, &1, Lcd.Out, e => Sigma<&1, &1, Lcd.Out.is(y, q2, lq, ks, us, vs, ex, w, x, m, g, ws, xs, zs, a, ds, e), u =>
    (@+p: Nat -> Sp.Runs(p, Hp.Eng.max(g), Leg.run(1n+p, Lc.Code.all(Sp.Tree.count(xs)), Lc.Ls(ws, a, f, Nil{}), Lm.St(m, r, Fa.Eng(far, g), us), fs), Out.res(far, e, vs, p, f, fs)))>>

def run.of(+far: Maybe<&2, Nat>, +k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +vs: Lcd.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Lcd.Spots(), +old: Lcd.Spots(), +ws: Lcd.Words(), +given: Lcd.Given(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +has: Fa.Has(y, fs), +fo: Fa.Ok(far, g), +f: Nt.Fn, +be: Sp.Le(Nat.add(Rl.Watch.back(), w), Sp.Regs.end(r)), +v: Nt.Wd, +mt: Lcd.Words(), +rt: Sp.Regs, +ht: Hp.Eng, +run: {Rv.Reserve(2n+k, Lcd.Count(x, xs, zs), Lcd.Told(m, w, x, xs, zs), r, g, us, fs) == Nt.Res.ret{v, Lm.St(mt, rt, ht, us)} : Nt.Res}, +res: Nt.Res, +p: Nat,
  next: Ll.Ends(p, 4n+k, Lc.Code.saved(Sp.Tree.count(xs)), Lcd.Locals.of(f, w, x, xs, zs, a, ws, [v]), Lm.St(mt, rt, Fa.Eng(far, ht), us), fs, res)) -> St.Later(p, 4n+k, Leg.run(1n+p, Lc.Code.all(Sp.Tree.count(xs)), Lc.Ls(ws, a, f, Nil{}), Lm.St(m, r, Fa.Eng(far, g), us), fs), res):
  ((+fine, (+wide, ((+lnew, +found), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, (+placed2, +e11)), (+al, ((+four, (+base, (+bo1, +bo2))), ((+ck, +hk), (+ak, _))))),
    ((+pg, (+ok, (+sp, ((+grants, +bounds), (+marks, (+seez, +seex)))))), ((+flat, (+vx, +vz)), +much)))) = given
  +n = Sp.Tree.count(xs)
  +c = Lcd.Count(x, xs, zs)
  +end = Sp.Regs.end(r)
  +t = {Lm.St(mt, rt, Fa.Eng(far, ht), us) : Nt.State}
  +end2 = Fa.Top(far, g)
  +cap = {Fa.cap(far, g, ok, fo) : Ft.Cap(Sp.Pages.most(), end2)}
  +be2 = {K.le.trans(Nat.add(Rl.Watch.back(), w), end, end2, be, Fa.end.le(far, g, end, pg, fo)) : Sp.Le(Nat.add(Rl.Watch.back(), w), end2)}
  +run2 = {Fa.call(far, y, fs, has, 2n+k, Rt.Rt.reserve(), {==}, [Nt.Wd.num{c}], Lcd.Told(m, w, x, xs, zs), r, g, us, fo, v, mt, rt, ht, us, run) : {Rv.Reserve(2n+k, c, Lcd.Told(m, w, x, xs, zs), r, Fa.Eng(far, g), us, fs) == Nt.Res.ret{v, t} : Nt.Res}}
  +len = {Ro.all.count(xs, m, new, old, ks, ws, seex) : {Nv.Wds.length(ws) == n : Nat}}
  Ll.ends.all(p, 4n+k, n, ws, len, a, f, w, Sp.Tree.count(zs), x, m, r, Fa.Eng(far, g), us, fs, end2, {==}, cap, be2, K.le.trans(2n, 4n, w, {==}, four), e11, marks, Lcd.x.le(x, hx), Lcd.room.sub(n, x, hn, hx), Sp.Tree.count(C.Keep(x, xs, zs)), Lcd.keep.count(x, xs, zs), Lcd.count.fits(c, w, end2, Lcd.count.small(x, xs, zs, hn, hx), be2, cap),
      v, t, res, Lc.later.up(p, 2n+k, 4n+k, Rv.Reserve(p, c, Lcd.Told(m, w, x, xs, zs), r, Fa.Eng(far, g), us, fs), Nt.Res.ret{v, t}, L.le.up(2n, 2n+k), St.later(p, 2n+k, Nt.Fn.rt{Rt.Rt.reserve()}, [Nt.Wd.num{c}], Lm.St(Lcd.Told(m, w, x, xs, zs), r, Fa.Eng(far, g), us), fs, v, t, run2)), next)

def saved.of(+far: Maybe<&2, Nat>, +k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +vs: Lcd.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Lcd.Spots(), +old: Lcd.Spots(), +ws: Lcd.Words(), +given: Lcd.Given(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +has: Fa.Has(y, fs), +fo: Fa.Ok(far, g), +f: Nt.Fn, +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +up: Lcd.Given.up(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1), +or: Lcd.Order(q, hp, top), +v2: Nt.Wd, +mt: Lcd.Words(), +rt: Sp.Regs, +ht: Hp.Eng, +hs: Lcd.Words(),
  +run: {Sp.Fn.run(4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Lc.Tidy.words(top, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), a, Rs.Regs.full(Lcd.Regs.up(q, hp, top, Lcd.Count(x, xs, zs), r, end1))), Lm.St(Lcd.Filled(m, w, x, xs, zs, ws, top), Lcd.Regs.up(q, hp, top, Lcd.Count(x, xs, zs), r, end1), h, us), fs) == Nt.Res.ret{v2, Lm.St(mt, rt, ht, hs)} : Nt.Res}, +res: Nt.Res, +p: Nat,
  next: Ll.Ends(p, 4n+k, Lc.Code.tidied(Sp.Tree.count(xs)), Lcd.Locals.of(f, w, x, xs, zs, a, ws, [Nt.Wd.adr{top}, Nt.Wd.num{0n}, v2]), Lm.St(mt, rt, Fa.Eng(far, ht), hs), fs, res)) ->
  Ll.Ends(p, 4n+k, Lc.Code.saved(Sp.Tree.count(xs)), Lcd.Locals.of(f, w, x, xs, zs, a, ws, [Nt.Wd.adr{top}]), Lm.St(Lcd.Told(m, w, x, xs, zs), Lcd.Regs.up(q, hp, top, Lcd.Count(x, xs, zs), r, end1), Fa.Eng(far, h), us), fs, res):
  ((+fine, (+wide, ((+lnew, +found), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, (+placed2, +e11)), (+al, ((+four, (+base, (+bo1, +bo2))), ((+ck, +hk), (+ak, _))))),
    ((+pg, (+ok, (+sp, ((+grants, +bounds), (+marks, (+seez, +seex)))))), ((+flat, (+vx, +vz)), +much)))) = given
  (_, (+pg1, (+gr, (_, +le)))) = up
  ((+sa, _), _) = or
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
  +run2 = {Fa.call(far, y, fs, has, 4n+k, Rt.Rt.tidy(), {==}, tw, Lcd.Filled(m, w, x, xs, zs, ws, top), r1, h, us, fo1, v2, mt, rt, ht, hs, run) : {Sp.Fn.run(4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, tw, Lm.St(Lcd.Filled(m, w, x, xs, zs, ws, top), r1, Fa.Eng(far, h), us), fs) == Nt.Res.ret{v2, t2} : Nt.Res}}
  +all = {Lcd.roots.end(Nat.sub(hp, Lm.Start(q)), j, n, top, end1, le) : Sp.Le(Nat.add(j, Nat.add(n, top)), end1)}
  +two = {Lcd.sum.end(j, n, top, end1, all) : Sp.And(Sp.Le(j, end1), Sp.Le(Nat.add(n, top), end1))}
  +je = {L.fst(Sp.Le(j, end1), Sp.Le(Nat.add(n, top), end1), two) : Sp.Le(j, end1)}
  +nt = {L.snd(Sp.Le(j, end1), Sp.Le(Nat.add(n, top), end1), two) : Sp.Le(Nat.add(n, top), end1)}
  +wt = {K.le.trans(w, Nat.add(Rl.Watch.back(), w), top, L.le.up(Rl.Watch.back(), w), K.le.trans(Nat.add(Rl.Watch.back(), w), Lm.Start(q), top, base, sa)) : Sp.Le(w, top)}
  +tt = {K.le.trans(2n, w, top, K.le.trans(2n, 4n, w, {==}, four), wt) : Sp.Le(2n, top)}
  +cj = {K.le.trans(Lcd.Count(x, xs, zs), Nat.add(Nat.sub(hp, Lm.Start(q)), Nat.add(Lcd.Count(x, xs, zs), top)), end1, K.le.trans(Lcd.Count(x, xs, zs), Nat.add(Lcd.Count(x, xs, zs), top), Nat.add(Nat.sub(hp, Lm.Start(q)), Nat.add(Lcd.Count(x, xs, zs), top)), K.le.add(Lcd.Count(x, xs, zs), top), L.le.up(Nat.sub(hp, Lm.Start(q)), Nat.add(Lcd.Count(x, xs, zs), top))), le) : Sp.Le(Lcd.Count(x, xs, zs), end1)}
  Ll.ends.saved(p, 4n+k, n, ws, Ro.all.count(xs, m, new, old, ks, ws, seex), a, f, w, j, top, m1, r1, Fa.Eng(far, h), us, fs, e2, {==}, K.le.trans(Nat.add(n, top), end1, e2, nt, ee), tt, Ft.below(Nat.add(n, top), end1, cap, nt), Ft.below(Lcd.Count(x, xs, zs), end1, cap, cj),
    Lcd.copy.lane(p, 4n+k, y, q, us, placed, fs, lnew, j, mp, r1, Fa.Eng(far, h), 1n+w, Nat.add(n, top), Cp.copy.run(4n+k, j, mp, r1, Fa.Eng(far, h), Rt.Runtime.funs.of(y), Lcd.copy.found(y), 1n+w, Nat.add(n, top), e2, {==}, cap2, (Lcd.frames.below(w, j, Lm.Start(q), top, n, Lcd.small.keep(x, xs, zs, hn, hx), base, sa), K.le.trans(Nat.add(j, Nat.add(n, top)), end1, e2, all, ee)), K.le.trans(2n, top, Nat.add(n, top), tt, L.le.up(n, top)),
      Lcd.steps.for(h, k, j, end1, ok1, pg1, Cl.much.later(g, h, k, gr, much), je))), v2, t2, res, St.later(p, 4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, tw, Lm.St(Lcd.Filled(m, w, x, xs, zs, ws, top), r1, Fa.Eng(far, h), us), fs, v2, t2, run2), next)

def back.of(+far: Maybe<&2, Nat>, +k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +vs: Lcd.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Lcd.Spots(), +old: Lcd.Spots(), +ws: Lcd.Words(), +given: Lcd.Given(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +has: Fa.Has(y, fs), +fo: Fa.Ok(far, g), +f: Nt.Fn, +top: Nat, +b: Nat, +m3: Lcd.Words(), +rg: Sp.Regs, +h2: Hp.Eng, +ok2: En.Engine(h2), +pg2: {Sp.Regs.end(rg) == Nat.mul(Hp.Eng.pages(h2), Nt.Page.words()) : Nat}, +gr2: En.Grown(g, h2), +sb: Sp.Le(Lm.Old(q2), b), +all: Sp.Le(Nat.add(Sp.Tree.count(C.Keep(x, xs, zs)), Nat.add(Sp.Tree.count(xs), b)), Sp.Regs.end(rg)), +p: Nat) ->
  Ll.Ends(p, 4n+k, Lc.Code.tidied(Sp.Tree.count(xs)), Lcd.Locals.of(f, w, x, xs, zs, a, ws, [Nt.Wd.adr{top}, Nt.Wd.num{0n}, Nt.Wd.adr{b}]), Lm.St(m3, rg, Fa.Eng(far, h2), vs), fs, Ll.Goes(p, Sp.Tree.count(xs), f, b, Lm.St(Ba.Mem(m3, w, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), b), rg, Fa.Eng(far, h2), vs), Ba.Mem(m3, w, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), b), fs)):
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
  Ll.ends.back(p, 4n+k, n, ws, Ro.all.count(xs, m, new, old, ks, ws, seex), a, f, w, j, top, b, m3, rg, Fa.Eng(far, h2), vs, fs, e2, {==}, K.le.trans(Nat.add(n, b), end, e2, nb, ee), Ft.below(Nat.add(n, b), end, cap, nb), Ba.Mem(m3, w, n, j, b),
    Lcd.copy.lane(p, 4n+k, y, q2, vs, placed2, fs, lnew, j, m3, rg, Fa.Eng(far, h2), Nat.add(n, b), 1n+w, Bk.back.run(4n+k, j, m3, rg, Fa.Eng(far, h2), Rt.Runtime.funs.of(y), Lcd.copy.found(y), Nat.add(n, b), 1n+w, e2, {==}, cap2, (Lcd.frames.below(w, j, Lm.Old(q2), b, n, Lcd.small.keep(x, xs, zs, hn, hx), bo2, sb), K.le.trans(Nat.add(j, Nat.add(n, b)), end, e2, all, ee)),
      K.le.trans(2n, w, 1n+w, K.le.trans(2n, 4n, w, {==}, four), L.le.up(1n, w)), Lcd.steps.for(h2, k, j, end, ok2, pg2, Cl.much.later(g, h2, k, gr2, much), je))))

def Done(+far: Maybe<&2, Nat>, +k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +vs: Lcd.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Lcd.Spots(), +old: Lcd.Spots(), +ws: Lcd.Words(), +f: Nt.Fn) -> Type:
  Finished(far, y, q2, lq, ks, us, vs, ex, fs, w, x, m, r, g, ws, xs, zs, a, f, ds)

def goes.pack(+far: Maybe<&2, Nat>, +k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +vs: Lcd.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Lcd.Spots(), +old: Lcd.Spots(), +ws: Lcd.Words(), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +b: Nat, +m3: Lcd.Words(), +rg: Sp.Regs, +h2: Hp.Eng, +cs: Lcd.Spots(), lands: Ba.Lands(y, q2, lq, ks, w, x, m, g, ws, xs, C.Keep(x, xs, zs), a, ds, b, m3, rg, h2, cs), +sy: Lm.Stay(ex, m, Ba.Mem(m3, w, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), b)),
  runs: @+p: Nat -> St.Later(p, 4n+k, Leg.run(1n+p, Lc.Code.all(Sp.Tree.count(xs)), Lc.Ls(ws, a, f, Nil{}), Lm.St(m, r, Fa.Eng(far, g), us), fs), Ll.Goes(p, Sp.Tree.count(xs), f, b, Lm.St(Ba.Mem(m3, w, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), b), rg, Fa.Eng(far, h2), vs), Ba.Mem(m3, w, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), b), fs))) -> Done(far, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  (+y1, (+y2, +fact)) = lands
  +m4 = Ba.Mem(m3, w, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), b)
  (Lcd.Out.goes{m4, rg, h2, cs, Hp.Mem.words(Sp.Tree.count(xs), m4, b), y1, y2}, ((fact, sy), +p => Cl.runs(p, 4n+k, Hp.Eng.max(g), Leg.run(1n+p, Lc.Code.all(Sp.Tree.count(xs)), Lc.Ls(ws, a, f, Nil{}), Lm.St(m, r, Fa.Eng(far, g), us), fs), Ll.Goes(p, Sp.Tree.count(xs), f, b, Lm.St(m4, rg, Fa.Eng(far, h2), vs), m4, fs), steps, runs(p))))

def full.pack(+far: Maybe<&2, Nat>, +k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +vs: Lcd.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Lcd.Spots(), +old: Lcd.Spots(), +ws: Lcd.Words(), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +m3: Lcd.Words(), +rg: Sp.Regs, +h2: Hp.Eng, +hs: Lcd.Words(), +fact: Sp.And(En.Grown(g, h2), Sp.And({Hp.Lim.is_none(lq) == True{} : Bool}, Sp.And(En.Stopped(y, g, h2), Sh.Stays(ks, m, m3)))), +eh: Sp.And(Lm.Ways(ex, Lm.Was{m, 0n, 0n}, us, vs, hs, m3), Lm.Stay(ex, m, m3)),
  runs: @+p: Nat -> St.Later(p, 4n+k, Leg.run(1n+p, Lc.Code.all(Sp.Tree.count(xs)), Lc.Ls(ws, a, f, Nil{}), Lm.St(m, r, Fa.Eng(far, g), us), fs), Leg.done(Nt.Status.memory(), Lm.St(m3, rg, Fa.Eng(far, h2), hs)))) -> Done(far, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  (Lcd.Out.full{m3, rg, h2, hs}, ((fact, eh), +p => Cl.runs(p, 4n+k, Hp.Eng.max(g), Leg.run(1n+p, Lc.Code.all(Sp.Tree.count(xs)), Lc.Ls(ws, a, f, Nil{}), Lm.St(m, r, Fa.Eng(far, g), us), fs), Leg.done(Nt.Status.memory(), Lm.St(m3, rg, Fa.Eng(far, h2), hs)), steps, runs(p))))

def goes.of(+far: Maybe<&2, Nat>, +k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +vs: Lcd.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Lcd.Spots(), +old: Lcd.Spots(), +ws: Lcd.Words(), +given: Lcd.Given(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +has: Fa.Has(y, fs), +fo: Fa.Ok(far, g), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +up: Lcd.Given.up(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1), +or: Lcd.Order(q, hp, top), +ro: Lcd.Rooted.all(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top), +be: Sp.Le(Nat.add(Rl.Watch.back(), w), Sp.Regs.end(r)),
  +rs: {Rv.Reserve(2n+k, Lcd.Count(x, xs, zs), Lcd.Told(m, w, x, xs, zs), r, g, us, fs) == Nt.Res.ret{Nt.Wd.adr{top}, Lm.St(Lcd.Told(m, w, x, xs, zs), Lcd.Regs.up(q, hp, top, Lcd.Count(x, xs, zs), r, end1), h, us)} : Nt.Res}, +fl: Nt.Wd, +ys: Sp.Tree, +kept: Ke.Flat.kept(fl, Hp.Eng.max(h), ds, Lcd.Roots(x, xs, zs), ys), +gr: En.Grown(g, h), +li: H.Lists(xs),
  +b: Nat, +m3: Lcd.Words(), +rg: Sp.Regs, +h2: Hp.Eng, +cs: Lcd.Spots(), +run: {Sp.Fn.run(4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Lc.Tidy.words(top, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), a, Rs.Regs.full(Lcd.Regs.up(q, hp, top, Lcd.Count(x, xs, zs), r, end1))), Lm.St(Lcd.Filled(m, w, x, xs, zs, ws, top), Lcd.Regs.up(q, hp, top, Lcd.Count(x, xs, zs), r, end1), h, us), fs) == Nt.Res.ret{Nt.Wd.adr{b}, Lm.St(m3, rg, h2, vs)} : Nt.Res},
  +got: Lm.Got.is(y, q2, lq, fl, False{}, C.Marked(ks, w), Lm.Was{Lcd.Filled(m, w, x, xs, zs, ws, top), top, 0n}, h, ys, a, Rm.Got.goes{b, m3, rg, h2, cs}), +sf: Hp.Spots.same(Lm.Aim.ps(ex), m, Lcd.Filled(m, w, x, xs, zs, ws, top)), +af: Lm.Off(ex, w, Rl.Watch.back()), +s3: Lm.Stay(ex, Lcd.Filled(m, w, x, xs, zs, ws, top), m3)) -> Done(far, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  (_, ((+ob, _), (_, (+pg2, (+ok2, (+gr2, (_, (_, (_, (+low, (+topped2, (+te2, _)))))))))))) = got
  +le2 = K.le.trans(Nat.add(Sp.Tree.count(ys), b), Rm.Top(rg), Sp.Regs.end(rg), low, te2)
  +m2 = Lcd.Filled(m, w, x, xs, zs, ws, top)
  +ec = {Equal.trans(Nat, Sp.Tree.count(ys), Sp.Tree.count(Lcd.Roots(x, xs, zs)), Lcd.Count(x, xs, zs), Cl.kept.count(fl, Hp.Eng.max(h), ds, Lcd.Roots(x, xs, zs), ys, kept), Lcd.roots.count(x, xs, zs)) : {Sp.Tree.count(ys) == Lcd.Count(x, xs, zs) : Nat}}
  +all = {Lcd.goes.end(Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), Sp.Tree.count(ys), b, Sp.Regs.end(rg), ec, le2) : Sp.Le(Nat.add(Sp.Tree.count(C.Keep(x, xs, zs)), Nat.add(Sp.Tree.count(xs), b)), Sp.Regs.end(rg))}
  +m4 = Ba.Mem(m3, w, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), b)
  goes.pack(far, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f, steps, b, m3, rg, h2, cs, Ba.landed(y, q2, lq, ks, w, x, m, m2, top, g, h, ws, xs, C.Keep(x, xs, zs), new, old, Lcd.from.of(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, hp, top, h, end1, up, ro), a, ds, fl, ys, b, m3, rg, h2, cs, got, li, kept), Lcd.stay.back(ex, y, q, q2, lq, ks, us, vs, fs, w, x, xs, zs, a, ds, m, g, new, old, ws, k, r, given, m2, m3, rg, cs, topped2, b, sf, af, s3),
    +p => run.of(far, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, has, fo, f, be, Nt.Wd.adr{top}, Lcd.Told(m, w, x, xs, zs), Lcd.Regs.up(q, hp, top, Lcd.Count(x, xs, zs), r, end1), h, rs, Ll.Goes(p, Sp.Tree.count(xs), f, b, Lm.St(m4, rg, Fa.Eng(far, h2), vs), m4, fs), p,
      saved.of(far, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, has, fo, f, hp, top, h, end1, up, or, Nt.Wd.adr{b}, m3, rg, h2, vs, run, Ll.Goes(p, Sp.Tree.count(xs), f, b, Lm.St(m4, rg, Fa.Eng(far, h2), vs), m4, fs), p, back.of(far, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, has, fo, f, top, b, m3, rg, h2, ok2, pg2, Re.grown.join(g, h, h2, gr, gr2), ob, all, p))))

def tidied.end(+far: Maybe<&2, Nat>, +k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +vs: Lcd.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Lcd.Spots(), +old: Lcd.Spots(), +ws: Lcd.Words(), +given: Lcd.Given(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +has: Fa.Has(y, fs), +fo: Fa.Ok(far, g), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +up: Lcd.Given.up(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1), +or: Lcd.Order(q, hp, top), +ro: Lcd.Rooted.all(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top), +be: Sp.Le(Nat.add(Rl.Watch.back(), w), Sp.Regs.end(r)),
  +rs: {Rv.Reserve(2n+k, Lcd.Count(x, xs, zs), Lcd.Told(m, w, x, xs, zs), r, g, us, fs) == Nt.Res.ret{Nt.Wd.adr{top}, Lm.St(Lcd.Told(m, w, x, xs, zs), Lcd.Regs.up(q, hp, top, Lcd.Count(x, xs, zs), r, end1), h, us)} : Nt.Res}, +fl: Nt.Wd, +ys: Sp.Tree, +kept: Ke.Flat.kept(fl, Hp.Eng.max(h), ds, Lcd.Roots(x, xs, zs), ys), +ok1: En.Engine(h), +gr: En.Grown(g, h), +li: H.Lists(xs), +len: {Nv.Wds.length(ws) == Sp.Tree.count(xs) : Nat},
  +hs: Lcd.Words(), e: Rm.Got, +run: {Sp.Fn.run(4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Lc.Tidy.words(top, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), a, Rs.Regs.full(Lcd.Regs.up(q, hp, top, Lcd.Count(x, xs, zs), r, end1))), Lm.St(Lcd.Filled(m, w, x, xs, zs, ws, top), Lcd.Regs.up(q, hp, top, Lcd.Count(x, xs, zs), r, end1), h, us), fs) == R.Res.wide(Rm.Got.res(e), hs) : Nt.Res},
  +got: Lm.Got.is(y, q2, lq, fl, False{}, C.Marked(ks, w), Lm.Was{Lcd.Filled(m, w, x, xs, zs, ws, top), top, 0n}, h, ys, a, e), +af: Lm.Off(ex, w, Rl.Watch.back()), +th: Lcd.Then(ex, Lm.Was{Lcd.Filled(m, w, x, xs, zs, ws, top), top, 0n}, e, us, vs, hs), sf: Hp.Spots.same(Lm.Aim.ps(ex), m, Lcd.Filled(m, w, x, xs, zs, ws, top))) -> Done(far, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  match e run got th sf:
    case Rm.Got.goes{+b, +m3, +rg, +h2, +cs} +run2 +fact Tuple{+eh, +s3} +sf0:
      goes.of(far, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, has, fo, f, steps, hp, top, h, end1, up, or, ro, be, rs, fl, ys, kept, gr, li, b, m3, rg, h2, cs, (%eh : {Sp.Fn.run(4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Lc.Tidy.words(top, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), a, Rs.Regs.full(Lcd.Regs.up(q, hp, top, Lcd.Count(x, xs, zs), r, end1))), Lm.St(Lcd.Filled(m, w, x, xs, zs, ws, top), Lcd.Regs.up(q, hp, top, Lcd.Count(x, xs, zs), r, end1), h, us), fs) == Nt.Res.ret{Nt.Wd.adr{b}, Lm.St(m3, rg, h2, _)} : Nt.Res}; run2), fact, sf0, af, s3)
    case Rm.Got.full{+m3, +rg, +h2} +run2 Tuple{gr2, Tuple{no, Tuple{why, st}}} Tuple{eh, s3} +sf0:
      +t = Lm.St(m3, rg, Fa.Eng(far, h2), hs)
      +gg = {gr2 : En.Grown(h, h2)}
      full.pack(far, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f, steps, m3, rg, h2, hs, (Re.grown.join(g, h, h2, gr, gg), (no, (Re.stopped.join(y, g, h, h2, gr, why), Lcd.full.stays(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top, m3, ro, st)))), (Lm.ways.before(ex, m, Lcd.Filled(m, w, x, xs, zs, ws, top), top, us, vs, hs, m3, sf0, eh), Lcd.stay.join(ex, m, Lcd.Filled(m, w, x, xs, zs, ws, top), m3, sf0, s3)), +p => run.of(far, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, has, fo, f, be, Nt.Wd.adr{top}, Lcd.Told(m, w, x, xs, zs), Lcd.Regs.up(q, hp, top, Lcd.Count(x, xs, zs), r, end1), h, rs, Leg.done(Nt.Status.memory(), t), p,
        saved.of(far, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, has, fo, f, hp, top, h, end1, up, or, Nt.Wd.none{}, m3, rg, h2, hs, run2, Leg.done(Nt.Status.memory(), t), p, Ll.ends.none(p, 4n+k, Sp.Tree.count(xs), ws, len, a, f, w, Sp.Tree.count(C.Keep(x, xs, zs)), top, t, fs))))

def tidied.open(+far: Maybe<&2, Nat>, +k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +vs: Lcd.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Lcd.Spots(), +old: Lcd.Spots(), +ws: Lcd.Words(), +given: Lcd.Given(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +has: Fa.Has(y, fs), +fo: Fa.Ok(far, g), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +up: Lcd.Given.up(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1), +or: Lcd.Order(q, hp, top), +ro: Lcd.Rooted.all(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top),
  +rs: {Rv.Reserve(2n+k, Lcd.Count(x, xs, zs), Lcd.Told(m, w, x, xs, zs), r, g, us, fs) == Nt.Res.ret{Nt.Wd.adr{top}, Lm.St(Lcd.Told(m, w, x, xs, zs), Lcd.Regs.up(q, hp, top, Lcd.Count(x, xs, zs), r, end1), h, us)} : Nt.Res}, ti: Lcd.Tidied.up(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1)) -> Done(far, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  ((+fine, (+wide, ((+lnew, +found), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, (+placed2, +e11)), (+al, ((+four, (+base, (+bo1, +bo2))), ((+ck, +hk), (+ak, _))))),
    ((+pg, (+ok, (+sp, ((+grants, +bounds), (+marks, (+seez, +seex)))))), ((+flat, (+vx, +vz)), +much)))) = given
  ((_, (_, (_, (+te, _)))), (_, (+gr, _))) = up
  ((+sf, +af), (+e, (+hs, (+fl, (+ys, (+run, (+got, (+kept, +th)))))))) = ti
  tidied.end(far, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, has, fo, f, steps, hp, top, h, end1, up, or, ro, Lcd.base.end(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, or, te, base), rs, fl, ys, kept, Re.engine.later(g, h, gr, ok), gr, Ro.all.lists(xs, m, new, old, ks, ws, seex), Ro.all.count(xs, m, new, old, ks, ws, seex), hs, e, run, got, af, th, sf)

def reserved.goes(+far: Maybe<&2, Nat>, +k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +vs: Lcd.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Lcd.Spots(), +old: Lcd.Spots(), +ws: Lcd.Words(), +given: Lcd.Given(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +has: Fa.Has(y, fs), +fo: Fa.Ok(far, g), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +up: Lcd.Given.up(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1),
  +rs: {Rv.Reserve(2n+k, Lcd.Count(x, xs, zs), Lcd.Told(m, w, x, xs, zs), r, g, us, fs) == Nt.Res.ret{Nt.Wd.adr{top}, Lm.St(Lcd.Told(m, w, x, xs, zs), Lcd.Regs.up(q, hp, top, Lcd.Count(x, xs, zs), r, end1), h, us)} : Nt.Res}, +or: Lcd.Order(q, hp, top), ti: @+up1: Lcd.Given.up(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1) -> @+ro1: Lcd.Rooted.all(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top) -> Lcd.Tidied.up(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1)) -> Done(far, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  +ro = {Lcd.rooted.all(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, hp, top, h, Lcd.placed.all(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, hp, top, h, end1, up, or)) : Lcd.Rooted.all(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top)}
  tidied.open(far, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, has, fo, f, steps, hp, top, h, end1, up, or, ro, rs, ti(up)(ro))

def reserved.full(+far: Maybe<&2, Nat>, +k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +vs: Lcd.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Lcd.Spots(), +old: Lcd.Spots(), +ws: Lcd.Words(), +given: Lcd.Given(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +has: Fa.Has(y, fs), +fo: Fa.Ok(far, g), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +be: Sp.Le(Nat.add(Rl.Watch.back(), w), Sp.Regs.end(r)), +h: Hp.Eng, +rg: Sp.Regs,
  +rs: {Rv.Reserve(2n+k, Lcd.Count(x, xs, zs), Lcd.Told(m, w, x, xs, zs), r, g, us, fs) == Nt.Res.ret{Nt.Wd.none{}, Lm.St(Lcd.Told(m, w, x, xs, zs), rg, h, us)} : Nt.Res}, +fact: Sp.And(En.Grown(g, h), Sp.And({Hp.Lim.is_none(lq) == True{} : Bool}, En.Stopped(y, g, h))), +tl: Hp.Spots.same(Lm.Aim.ps(ex), m, Lcd.Told(m, w, x, xs, zs))) -> Done(far, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  ((+fine, (+wide, ((+lnew, +found), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, (+placed2, +e11)), (+al, ((+four, (+base, (+bo1, +bo2))), ((+ck, +hk), (+ak, +far0))))),
    ((+pg, (+ok, (+sp, ((+grants, +bounds), (+marks, (+seez, +seex)))))), ((+flat, (+vx, +vz)), +much)))) = given
  +t = Lm.St(Lcd.Told(m, w, x, xs, zs), rg, Fa.Eng(far, h), us)
  +len = {Ro.all.count(xs, m, new, old, ks, ws, seex) : {Nv.Wds.length(ws) == Sp.Tree.count(xs) : Nat}}
  full.pack(far, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f, steps, Lcd.Told(m, w, x, xs, zs), rg, h, us, Lcd.told.full(y, lq, ks, w, x, xs, zs, m, g, h, four, ak, fact), (Lm.ways.none(ex, m, us, vs, Lcd.Told(m, w, x, xs, zs), tl), Lcd.stay.of(ex, m, Lcd.Told(m, w, x, xs, zs), tl)), +p => run.of(far, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, has, fo, f, be, Nt.Wd.none{}, Lcd.Told(m, w, x, xs, zs), rg, h, rs, Leg.done(Nt.Status.memory(), t), p, Ll.ends.short(p, 4n+k, Sp.Tree.count(xs), ws, len, a, f, w, Sp.Tree.count(C.Keep(x, xs, zs)), t, fs)))

def reserved.end(+far: Maybe<&2, Nat>, +k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +vs: Lcd.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Lcd.Spots(), +old: Lcd.Spots(), +ws: Lcd.Words(), +given: Lcd.Given(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +has: Fa.Has(y, fs), +fo: Fa.Ok(far, g), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), p: Rs.Pre, +pre: Rv.Pre.is(y, q, lq, new, old, Rs.Regs.from(r), Rs.Regs.to(r), Rs.Regs.full(r), Sp.Regs.end(r), p),
  kept: Rv.Kept(y, q, lq, p, Lcd.Count(x, xs, zs), Lcd.Told(m, w, x, xs, zs), r, g, us, Rv.Reserve(2n+k, Lcd.Count(x, xs, zs), Lcd.Told(m, w, x, xs, zs), r, g, us, fs)), ord: Lcd.Order(q, Rs.Pre.hp(p), Rs.Pre.top(p)), ti: Lcd.Tidies(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, Rs.Pre.hp(p), Rs.Pre.top(p)), +tl: Hp.Spots.same(Lm.Aim.ps(ex), m, Lcd.Told(m, w, x, xs, zs))) -> Done(far, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  match p pre kept ord ti:
    case Rs.Pre{+hp, +top} +pr Inl{Tuple{+h, Tuple{+end1, Tuple{+run, Tuple{pg1, Tuple{gr, Tuple{ee, le}}}}}}} or0 ti0:
      reserved.goes(far, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, has, fo, f, steps, hp, top, h, end1, (pr, (pg1, (gr, (ee, le)))), run, or0, ti0(h)(end1))
    case Rs.Pre{+hp, +top} +pr Inr{Tuple{+h, Tuple{+rg, Tuple{+run, +fact}}}} or0 _:
      reserved.full(far, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, has, fo, f, steps, Lcd.base.of(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, hp, top, Lcd.pre.end(y, q, lq, new, old, r, hp, top, pr), or0), h, rg, run, fact, tl)

def finished.with(+far: Maybe<&2, Nat>, +k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +vs: Lcd.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Lcd.Spots(), +old: Lcd.Spots(), +ws: Lcd.Words(), +given: Lcd.Given(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +has: Fa.Has(y, fs), +fo: Fa.Ok(far, g), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), p: Rs.Pre, +pre: Rv.Pre.is(y, q, lq, new, old, Rs.Regs.from(r), Rs.Regs.to(r), Rs.Regs.full(r), Sp.Regs.end(r), p),
  kept: Rv.Kept(y, q, lq, p, Lcd.Count(x, xs, zs), Lcd.Told(m, w, x, xs, zs), r, g, us, Rv.Reserve(2n+k, Lcd.Count(x, xs, zs), Lcd.Told(m, w, x, xs, zs), r, g, us, fs)), ord: Lcd.Orders(y, q, lq, new, old, r), ti: @+hp: Nat -> @+top: Nat -> Lcd.Tidies(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top), +tl: Hp.Spots.same(Lm.Aim.ps(ex), m, Lcd.Told(m, w, x, xs, zs))) -> Done(far, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  match p pre kept:
    case Rs.Pre{+hp, +top} +pr +kp:
      reserved.end(far, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, has, fo, f, steps, Rs.Pre{hp, top}, pr, kp, ord(hp)(top)(pr), ti(hp)(top), tl)

def finished(+far: Maybe<&2, Nat>, +k: Nat, +y: Rt.Layout, +q: R.Places, +q2: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +vs: Lcd.Words(), +ex: Lm.Aim, +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Lcd.Spots(), +old: Lcd.Spots(), +ws: Lcd.Words(), +given: Lcd.Given(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +has: Fa.Has(y, fs), +fo: Fa.Ok(far, g), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), re: Rv.Reserved(y, q, lq, 2n+k, Lcd.Count(x, xs, zs), Lcd.Told(m, w, x, xs, zs), r, g, us, new, old, fs), ord: Lcd.Orders(y, q, lq, new, old, r), ti: @+hp: Nat -> @+top: Nat -> Lcd.Tidies(k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top), +tl: Hp.Spots.same(Lm.Aim.ps(ex), m, Lcd.Told(m, w, x, xs, zs))) -> Done(far, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  (+p, (+pre, kept)) = re
  finished.with(far, k, y, q, q2, lq, ks, us, vs, ex, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, has, fo, f, steps, p, pre, kept, ord, ti, tl)

# Outside of a stop
# -----------------

def End.res(+far: Maybe<&2, Nat>, e: C.End, +us: Lcd.Words(), +p: Nat, +f: Nt.Fn) -> Nt.Res:
  match e:
    case C.End.goes{+m, +r, +g, _, +vs, _, _}:
      Leg.goto(p, Nt.Wd.hdr{0n, f}, vs, Lm.St(m, r, Fa.Eng(far, g), us))
    case C.End.full{+m, +r, +g}:
      Leg.done(Nt.Status.memory(), Lm.St(m, r, Fa.Eng(far, g), us))

# as C.Collected
def Collected(+far: Maybe<&2, Nat>, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +ws: Lcd.Words(), +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +f: Nt.Fn, +ds: List<&2, A.Blk>) -> Type:
  Sigma<&1, &1, C.End, e => Sigma<&1, &1, C.End.is(y, q, lq, ks, w, x, m, g, ws, xs, zs, a, ds, e), u =>
    (@+p: Nat -> Sp.Runs(p, Hp.Eng.max(g), Leg.run(1n+p, Lc.Code.all(Sp.Tree.count(xs)), Lc.Ls(ws, a, f, Nil{}), Lm.St(m, r, Fa.Eng(far, g), us), fs), End.res(far, e, us, p, f)))>>

def end.of(+far: Maybe<&2, Nat>, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +ws: Lcd.Words(), +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +f: Nt.Fn, +ds: List<&2, A.Blk>, +so: Sp.Le(Lm.Start(q), Lm.Old(q)), e: Lcd.Out, ok: Lcd.Out.is(y, q, lq, ks, us, us, Lm.Nothing(), w, x, m, g, ws, xs, zs, a, ds, e),
  runs: @+p: Nat -> Sp.Runs(p, Hp.Eng.max(g), Leg.run(1n+p, Lc.Code.all(Sp.Tree.count(xs)), Lc.Ls(ws, a, f, Nil{}), Lm.St(m, r, Fa.Eng(far, g), us), fs), Out.res(far, e, us, p, f, fs))) -> Collected(far, y, q, lq, ks, us, fs, w, x, m, r, g, ws, xs, zs, a, f, ds):
  match e ok:
    case Lcd.Out.goes{+m1, +r1, +g1, +cs, +vs1, +ys, +fs1} Tuple{Tuple{Tuple{Tuple{fit, topped}, state}, Tuple{_, rest}}, _}:
      (C.End.goes{m1, r1, g1, cs, vs1, ys, fs1}, (((Ba.fits.of(y, q, r1, cs, so, topped, fit), state), rest), runs))
    case Lcd.Out.full{+m1, +r1, +g1, +hs} Tuple{fact, Tuple{Inl{Tuple{+eh, _}}, _}}:
      (C.End.full{m1, r1, g1}, (fact, (%eh : (@+p: Nat -> Sp.Runs(p, Hp.Eng.max(g), Leg.run(1n+p, Lc.Code.all(Sp.Tree.count(xs)), Lc.Ls(ws, a, f, Nil{}), Lm.St(m, r, Fa.Eng(far, g), us), fs), Leg.done(Nt.Status.memory(), Lm.St(m1, r1, Fa.Eng(far, g1), _)))); runs)))
    case Lcd.Out.full{+m1, +r1, +g1, +hs} Tuple{fact, Tuple{Inr{Tuple{+eh, _}}, _}}:
      (C.End.full{m1, r1, g1}, (fact, (%eh : (@+p: Nat -> Sp.Runs(p, Hp.Eng.max(g), Leg.run(1n+p, Lc.Code.all(Sp.Tree.count(xs)), Lc.Ls(ws, a, f, Nil{}), Lm.St(m, r, Fa.Eng(far, g), us), fs), Leg.done(Nt.Status.memory(), Lm.St(m1, r1, Fa.Eng(far, g1), _)))); runs)))

def outside(+far: Maybe<&2, Nat>, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +ws: Lcd.Words(), +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +f: Nt.Fn, +ds: List<&2, A.Blk>, +so: Sp.Le(Lm.Start(q), Lm.Old(q)), h: Finished(far, y, q, lq, ks, us, us, Lm.Nothing(), fs, w, x, m, r, g, ws, xs, zs, a, f, ds)) ->
  Collected(far, y, q, lq, ks, us, fs, w, x, m, r, g, ws, xs, zs, a, f, ds):
  match h:
    case Tuple{+e, Tuple{ok, runs}}:
      end.of(far, y, q, lq, ks, us, fs, w, x, m, r, g, ws, xs, zs, a, f, ds, so, e, ok, runs)

def collect.of(+far: Maybe<&2, Nat>, +k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Lcd.Spots(), +old: Lcd.Spots(), +ws: Lcd.Words(), +side: Lcd.Side(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +has: Fa.Has(y, fs), +fo: Fa.Ok(far, g), +bo: Rv.Before(y, q), +fit: C.Fits(y, q, r, new, old), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g)))) -> Collected(far, y, q, lq, ks, us, fs, w, x, m, r, g, ws, xs, zs, a, f, ds):
  outside(far, y, q, lq, ks, us, fs, w, x, m, r, g, ws, xs, zs, a, f, ds, Lcd.start.old(y, q, r, new, old, bo, fit), finished(far, k, y, q, q, lq, ks, us, us, Lm.Nothing(), fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, Lcd.given.of(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, side), has, fo, f, steps, Lcd.reserve.of(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, side),
    +hp => +top => +pre => Lcd.order.of(y, q, lq, new, old, r, hp, top, pre, Lcd.order.apart(y, q, lq, new, old, r, bo, hp, top, pre)),
    +hp => +top => +h => +end1 => +up => +ro => Lcd.tidied.side(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, side, bo, hp, top, h, end1, up, ro), Unit{}))

# LEMMA: a collection of a lane outside of a stop, up to the jump that goes back
def collect.lane(+far: Maybe<&2, Nat>, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +f: Nt.Fn, +ds: List<&2, A.Blk>, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Lcd.Spots(), +old: Lcd.Spots(), +ws: Lcd.Words(),
  +asks: C.Asks(y, lq, fs, Sp.Tree.count(xs), x, a, zs), +place: C.Place(y, q, lq, ks, us, w, G.Most(g)), +space: C.Space(y, q, lq, ks, w, x, m, r, g, new, old, ws, xs, zs), +within: Lm.Within(lq, Nat.add(Mk.Size(new), Mk.Size(old))), +arrays: C.Arrays(m, g, xs, zs, ds), +has: Fa.Has(y, fs), +fo: Fa.Ok(far, g)) -> Collected(far, y, q, lq, ks, us, fs, w, x, m, r, g, ws, xs, zs, a, f, ds):
  +k = Cl.Steps.of(g)
  collect.of(far, k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, (asks, (place, (space, (within, (arrays, Cl.much.of(g)))))), has, fo, Lcd.place.before(y, q, lq, ks, us, w, G.Most(g), place), Lcd.space.fits(y, q, lq, ks, w, x, m, r, g, new, old, ws, xs, zs, space), f, Cl.steps.of(g))
