# The collector of a lane that sees more pages than those of its piece
# ====================================================================
#
# As collect.lane of Compiler/Runtime/proofs/lane_collected.bend, and by the same way: only the engine of the machine is the one of the whole memory (Eng of lane_far.bend).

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
import ../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../Compiler/Runtime/proofs/lane_gather.bend as G
import ../../../../Compiler/Runtime/proofs/lane_reserve.bend as Rv
import ../../../../Compiler/Runtime/proofs/lane_hold.bend as H
import ../../../../Compiler/Runtime/proofs/lane_code.bend as Lc
import ../../../../Compiler/Runtime/proofs/lane_collect.bend as C
import ../../../../Compiler/Runtime/proofs/lane_rooted.bend as Ro
import ../../../../Compiler/Runtime/proofs/lane_back.bend as Ba
import ../../../../Compiler/Runtime/proofs/lane_collected.bend as Lcd
import ./lane_far.bend as Fa

# how it ends, in the whole memory
def End.res(e: C.End, +far: Maybe<&2, Nat>, +us: Lcd.Words(), +p: Nat, +f: Nt.Fn, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  match e:
    case C.End.goes{+m, +r, +g, _, +vs, _, _}:
      Sp.Wd.run(p, Nt.Wd.hdr{0n, f}, vs, Lm.St(m, r, Fa.Eng(far, g), us), fs)
    case C.End.full{+m, +r, +g}:
      Nt.Res.ret{Nt.Status.memory(), Lm.St(m, r, Fa.Eng(far, g), us)}

# as Collected of lane_collect.bend: g is still the engine of the piece
def Collected(+far: Maybe<&2, Nat>, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +ws: Lcd.Words(), +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +f: Nt.Fn, +ds: List<&2, A.Blk>) -> Type:
  Sigma<&1, &1, C.End, e => Sigma<&1, &1, C.End.is(y, q, lq, ks, w, x, m, g, ws, xs, zs, a, ds, e), u =>
    (@+p: Nat -> Sp.Runs(p, Hp.Eng.max(g), C.Collect(1n+p, Sp.Tree.count(xs), ws, a, f, m, r, Fa.Eng(far, g), us, fs), End.res(e, far, us, p, f, fs)))>>

def Done(+far: Maybe<&2, Nat>, +k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Lcd.Spots(), +old: Lcd.Spots(), +ws: Lcd.Words(), +f: Nt.Fn) -> Type:
  Collected(far, y, q, lq, ks, us, fs, w, x, m, r, g, ws, xs, zs, a, f, ds)

def run.of(+far: Maybe<&2, Nat>, +k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Lcd.Spots(), +old: Lcd.Spots(), +ws: Lcd.Words(), +given: Lcd.Given(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +has: Fa.Has(y, fs), +fo: Fa.Ok(far, g), +f: Nt.Fn, +be: Sp.Le(Nat.add(Rl.Watch.back(), w), Sp.Regs.end(r)), +v: Nt.Wd, +mt: Lcd.Words(), +rt: Sp.Regs, +ht: Hp.Eng, +run: {Rv.Reserve(2n+k, Lcd.Count(x, xs, zs), Lcd.Told(m, w, x, xs, zs), r, g, us, fs) == Nt.Res.ret{v, Lm.St(mt, rt, ht, us)} : Nt.Res}, +res: Nt.Res, +p: Nat,
  next: Lc.Ends(p, 4n+k, Lc.Code.saved(Sp.Tree.count(xs)), Lcd.Locals.of(f, w, x, xs, zs, a, ws, [v]), Lm.St(mt, rt, Fa.Eng(far, ht), us), fs, res)) -> St.Later(p, 4n+k, C.Collect(1n+p, Sp.Tree.count(xs), ws, a, f, m, r, Fa.Eng(far, g), us, fs), res):
  ((+fine, (+wide, ((+lnew, +found), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, (+e6, +e11)), (+al, ((+four, (+base, (+bo, +so1))), ((+ck, +hk), (+ak, _))))),
    ((+fit, (+pg, (+ok, (+sp, ((+grants, +bounds), (+marks, (+seez, +seex))))))), (+within, ((+flat, (+vx, +vz)), +much))))) = given
  +n = Sp.Tree.count(xs)
  +c = Lcd.Count(x, xs, zs)
  +end = Sp.Regs.end(r)
  +t = {Lm.St(mt, rt, Fa.Eng(far, ht), us) : Nt.State}
  +end2 = Fa.Top(far, g)
  +cap = {Fa.cap(far, g, ok, fo) : Ft.Cap(Sp.Pages.most(), end2)}
  +be2 = {K.le.trans(Nat.add(Rl.Watch.back(), w), end, end2, be, Fa.end.le(far, g, end, pg, fo)) : Sp.Le(Nat.add(Rl.Watch.back(), w), end2)}
  +run2 = {Fa.call(far, y, fs, has, 2n+k, Rt.Rt.reserve(), {==}, [Nt.Wd.num{c}], Lcd.Told(m, w, x, xs, zs), r, g, us, fo, v, mt, rt, ht, run) : {Rv.Reserve(2n+k, c, Lcd.Told(m, w, x, xs, zs), r, Fa.Eng(far, g), us, fs) == Nt.Res.ret{v, t} : Nt.Res}}
  +len = {Ro.all.count(xs, m, new, old, ks, ws, seex) : {Nv.Wds.length(ws) == n : Nat}}
  +s = Lm.St(m, r, Fa.Eng(far, g), us)
  Lc.ends.eq(p, 4n+k, C.Collect(1n+p, n, ws, a, f, m, r, Fa.Eng(far, g), us, fs), Nt.Ins.run(1n+p, Lc.Code.all(n), Lc.Ls(ws, a, f, Nil{}), s, fs), res, Lcd.code.of(n, ws, len, a, f, s, fs, found, 1n+p),
    Lc.ends.all(p, 4n+k, n, ws, len, a, f, w, Sp.Tree.count(zs), x, m, r, Fa.Eng(far, g), us, fs, end2, {==}, cap, be2, K.le.trans(2n, 4n, w, {==}, four), e11, marks, Lcd.x.le(x, hx), Lcd.room.sub(n, x, hn, hx), Sp.Tree.count(C.Keep(x, xs, zs)), Lcd.keep.count(x, xs, zs), Lcd.count.fits(c, w, end2, Lcd.count.small(x, xs, zs, hn, hx), be2, cap),
      v, t, res, Lc.later.up(p, 2n+k, 4n+k, Rv.Reserve(p, c, Lcd.Told(m, w, x, xs, zs), r, Fa.Eng(far, g), us, fs), Nt.Res.ret{v, t}, L.le.up(2n, 2n+k), St.later(p, 2n+k, Nt.Fn.rt{Rt.Rt.reserve()}, [Nt.Wd.num{c}], Lm.St(Lcd.Told(m, w, x, xs, zs), r, Fa.Eng(far, g), us), fs, v, t, run2)), next))

def saved.of(+far: Maybe<&2, Nat>, +k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Lcd.Spots(), +old: Lcd.Spots(), +ws: Lcd.Words(), +given: Lcd.Given(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +has: Fa.Has(y, fs), +fo: Fa.Ok(far, g), +f: Nt.Fn, +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +up: Lcd.Given.up(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1), +or: Lcd.Order(q, hp, top), +v2: Nt.Wd, +mt: Lcd.Words(), +rt: Sp.Regs, +ht: Hp.Eng,
  +run: {Sp.Fn.run(4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Lc.Tidy.words(top, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), a, Rs.Regs.full(Lcd.Regs.up(q, hp, top, Lcd.Count(x, xs, zs), r, end1))), Lm.St(Lcd.Filled(m, w, x, xs, zs, ws, top), Lcd.Regs.up(q, hp, top, Lcd.Count(x, xs, zs), r, end1), h, us), fs) == Nt.Res.ret{v2, Lm.St(mt, rt, ht, us)} : Nt.Res}, +res: Nt.Res, +p: Nat,
  next: Lc.Ends(p, 4n+k, Lc.Code.tidied(Sp.Tree.count(xs)), Lcd.Locals.of(f, w, x, xs, zs, a, ws, [Nt.Wd.adr{top}, Nt.Wd.num{0n}, v2]), Lm.St(mt, rt, Fa.Eng(far, ht), us), fs, res)) ->
  Lc.Ends(p, 4n+k, Lc.Code.saved(Sp.Tree.count(xs)), Lcd.Locals.of(f, w, x, xs, zs, a, ws, [Nt.Wd.adr{top}]), Lm.St(Lcd.Told(m, w, x, xs, zs), Lcd.Regs.up(q, hp, top, Lcd.Count(x, xs, zs), r, end1), Fa.Eng(far, h), us), fs, res):
  ((+fine, (+wide, ((+lnew, +found), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, (+e6, +e11)), (+al, ((+four, (+base, (+bo, +so1))), ((+ck, +hk), (+ak, _))))),
    ((+fit, (+pg, (+ok, (+sp, ((+grants, +bounds), (+marks, (+seez, +seex))))))), (+within, ((+flat, (+vx, +vz)), +much))))) = given
  (_, (+pg1, (+gr, (_, +le)))) = up
  (+so, (_, +oa)) = or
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
  +t2 = {Lm.St(mt, rt, Fa.Eng(far, ht), us) : Nt.State}
  +tw = Lc.Tidy.words(top, n, j, a, Rs.Regs.full(r1))
  +run2 = {Fa.call(far, y, fs, has, 4n+k, Rt.Rt.tidy(), {==}, tw, Lcd.Filled(m, w, x, xs, zs, ws, top), r1, h, us, fo1, v2, mt, rt, ht, run) : {Sp.Fn.run(4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, tw, Lm.St(Lcd.Filled(m, w, x, xs, zs, ws, top), r1, Fa.Eng(far, h), us), fs) == Nt.Res.ret{v2, t2} : Nt.Res}}
  +all = {Lcd.roots.end(Nat.sub(hp, Lm.Start(q)), j, n, top, end1, le) : Sp.Le(Nat.add(j, Nat.add(n, top)), end1)}
  +two = {Lcd.sum.end(j, n, top, end1, all) : Sp.And(Sp.Le(j, end1), Sp.Le(Nat.add(n, top), end1))}
  +je = {L.fst(Sp.Le(j, end1), Sp.Le(Nat.add(n, top), end1), two) : Sp.Le(j, end1)}
  +nt = {L.snd(Sp.Le(j, end1), Sp.Le(Nat.add(n, top), end1), two) : Sp.Le(Nat.add(n, top), end1)}
  +sa = {K.le.trans(Lm.Start(q), Lm.Old(q), top, so, oa) : Sp.Le(Lm.Start(q), top)}
  +wt = {K.le.trans(w, Nat.add(Rl.Watch.back(), w), top, L.le.up(Rl.Watch.back(), w), K.le.trans(Nat.add(Rl.Watch.back(), w), Lm.Start(q), top, base, sa)) : Sp.Le(w, top)}
  +tt = {K.le.trans(2n, w, top, K.le.trans(2n, 4n, w, {==}, four), wt) : Sp.Le(2n, top)}
  +cj = {K.le.trans(Lcd.Count(x, xs, zs), Nat.add(Nat.sub(hp, Lm.Start(q)), Nat.add(Lcd.Count(x, xs, zs), top)), end1, K.le.trans(Lcd.Count(x, xs, zs), Nat.add(Lcd.Count(x, xs, zs), top), Nat.add(Nat.sub(hp, Lm.Start(q)), Nat.add(Lcd.Count(x, xs, zs), top)), K.le.add(Lcd.Count(x, xs, zs), top), L.le.up(Nat.sub(hp, Lm.Start(q)), Nat.add(Lcd.Count(x, xs, zs), top))), le) : Sp.Le(Lcd.Count(x, xs, zs), end1)}
  Lc.ends.saved(p, 4n+k, n, ws, Ro.all.count(xs, m, new, old, ks, ws, seex), a, f, w, j, top, m1, r1, Fa.Eng(far, h), us, fs, e2, {==}, K.le.trans(Nat.add(n, top), end1, e2, nt, ee), tt, Ft.below(Nat.add(n, top), end1, cap, nt), Ft.below(Lcd.Count(x, xs, zs), end1, cap, cj),
    Lcd.copy.lane(p, 4n+k, y, q, us, placed, fs, lnew, j, mp, r1, Fa.Eng(far, h), 1n+w, Nat.add(n, top), Cp.copy.run(4n+k, j, mp, r1, Fa.Eng(far, h), Rt.Runtime.funs.of(y), Lcd.copy.found(y), 1n+w, Nat.add(n, top), e2, {==}, cap2, (Lcd.frames.below(w, j, Lm.Start(q), top, n, Lcd.small.keep(x, xs, zs, hn, hx), base, sa), K.le.trans(Nat.add(j, Nat.add(n, top)), end1, e2, all, ee)), K.le.trans(2n, top, Nat.add(n, top), tt, L.le.up(n, top)),
      Lcd.steps.for(h, k, j, end1, ok1, pg1, Cl.much.later(g, h, k, gr, much), je))), v2, t2, res, St.later(p, 4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, tw, Lm.St(Lcd.Filled(m, w, x, xs, zs, ws, top), r1, Fa.Eng(far, h), us), fs, v2, t2, run2), next)

def back.of(+far: Maybe<&2, Nat>, +k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Lcd.Spots(), +old: Lcd.Spots(), +ws: Lcd.Words(), +given: Lcd.Given(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +has: Fa.Has(y, fs), +fo: Fa.Ok(far, g), +f: Nt.Fn, +top: Nat, +b: Nat, +m3: Lcd.Words(), +rg: Sp.Regs, +h2: Hp.Eng, +ok2: En.Engine(h2), +pg2: {Sp.Regs.end(rg) == Nat.mul(Hp.Eng.pages(h2), Nt.Page.words()) : Nat}, +gr2: En.Grown(g, h2), +sb: Sp.Le(Lm.Start(q), b), +all: Sp.Le(Nat.add(Sp.Tree.count(C.Keep(x, xs, zs)), Nat.add(Sp.Tree.count(xs), b)), Sp.Regs.end(rg)), +p: Nat) ->
  Lc.Ends(p, 4n+k, Lc.Code.tidied(Sp.Tree.count(xs)), Lcd.Locals.of(f, w, x, xs, zs, a, ws, [Nt.Wd.adr{top}, Nt.Wd.num{0n}, Nt.Wd.adr{b}]), Lm.St(m3, rg, Fa.Eng(far, h2), us), fs, Lc.Goes(p, Sp.Tree.count(xs), f, b, Lm.St(Ba.Mem(m3, w, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), b), rg, Fa.Eng(far, h2), us), Ba.Mem(m3, w, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), b), fs)):
  ((+fine, (+wide, ((+lnew, +found), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, (+e6, +e11)), (+al, ((+four, (+base, (+bo, +so1))), ((+ck, +hk), (+ak, _))))),
    ((+fit, (+pg, (+ok, (+sp, ((+grants, +bounds), (+marks, (+seez, +seex))))))), (+within, ((+flat, (+vx, +vz)), +much))))) = given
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
  Lc.ends.back(p, 4n+k, n, ws, Ro.all.count(xs, m, new, old, ks, ws, seex), a, f, w, j, top, b, m3, rg, Fa.Eng(far, h2), us, fs, e2, {==}, K.le.trans(Nat.add(n, b), end, e2, nb, ee), Ft.below(Nat.add(n, b), end, cap, nb), Ba.Mem(m3, w, n, j, b),
    Lcd.copy.lane(p, 4n+k, y, q, us, placed, fs, lnew, j, m3, rg, Fa.Eng(far, h2), Nat.add(n, b), 1n+w, Bk.back.run(4n+k, j, m3, rg, Fa.Eng(far, h2), Rt.Runtime.funs.of(y), Lcd.copy.found(y), Nat.add(n, b), 1n+w, e2, {==}, cap2, (Lcd.frames.below(w, j, Lm.Start(q), b, n, Lcd.small.keep(x, xs, zs, hn, hx), base, sb), K.le.trans(Nat.add(j, Nat.add(n, b)), end, e2, all, ee)),
      K.le.trans(2n, w, 1n+w, K.le.trans(2n, 4n, w, {==}, four), L.le.up(1n, w)), Lcd.steps.for(h2, k, j, end, ok2, pg2, Cl.much.later(g, h2, k, gr2, much), je))))

def goes.pack(+far: Maybe<&2, Nat>, +k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Lcd.Spots(), +old: Lcd.Spots(), +ws: Lcd.Words(), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +b: Nat, +m3: Lcd.Words(), +rg: Sp.Regs, +h2: Hp.Eng, +cs: Lcd.Spots(), lands: Ba.Lands(y, q, lq, ks, w, x, m, g, ws, xs, C.Keep(x, xs, zs), a, ds, b, m3, rg, h2, cs),
  runs: @+p: Nat -> St.Later(p, 4n+k, C.Collect(1n+p, Sp.Tree.count(xs), ws, a, f, m, r, Fa.Eng(far, g), us, fs), Lc.Goes(p, Sp.Tree.count(xs), f, b, Lm.St(Ba.Mem(m3, w, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), b), rg, Fa.Eng(far, h2), us), Ba.Mem(m3, w, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), b), fs))) -> Done(far, k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  (+y1, (+y2, +fact)) = lands
  +m4 = Ba.Mem(m3, w, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), b)
  (C.End.goes{m4, rg, h2, cs, Hp.Mem.words(Sp.Tree.count(xs), m4, b), y1, y2}, (fact, +p => Cl.runs(p, 4n+k, Hp.Eng.max(g), C.Collect(1n+p, Sp.Tree.count(xs), ws, a, f, m, r, Fa.Eng(far, g), us, fs), Lc.Goes(p, Sp.Tree.count(xs), f, b, Lm.St(m4, rg, Fa.Eng(far, h2), us), m4, fs), steps, runs(p))))

def full.pack(+far: Maybe<&2, Nat>, +k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Lcd.Spots(), +old: Lcd.Spots(), +ws: Lcd.Words(), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +m3: Lcd.Words(), +rg: Sp.Regs, +h2: Hp.Eng, +fact: Sp.And(En.Grown(g, h2), Sp.And({Hp.Lim.is_none(lq) == True{} : Bool}, En.Stopped(y, g, h2))),
  runs: @+p: Nat -> St.Later(p, 4n+k, C.Collect(1n+p, Sp.Tree.count(xs), ws, a, f, m, r, Fa.Eng(far, g), us, fs), Nt.Res.ret{Nt.Status.memory(), Lm.St(m3, rg, Fa.Eng(far, h2), us)})) -> Done(far, k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  (C.End.full{m3, rg, h2}, (fact, +p => Cl.runs(p, 4n+k, Hp.Eng.max(g), C.Collect(1n+p, Sp.Tree.count(xs), ws, a, f, m, r, Fa.Eng(far, g), us, fs), Nt.Res.ret{Nt.Status.memory(), Lm.St(m3, rg, Fa.Eng(far, h2), us)}, steps, runs(p))))

def goes.of(+far: Maybe<&2, Nat>, +k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Lcd.Spots(), +old: Lcd.Spots(), +ws: Lcd.Words(), +given: Lcd.Given(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +has: Fa.Has(y, fs), +fo: Fa.Ok(far, g), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +up: Lcd.Given.up(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1), +or: Lcd.Order(q, hp, top), +ro: Lcd.Rooted.all(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top), +be: Sp.Le(Nat.add(Rl.Watch.back(), w), Sp.Regs.end(r)),
  +rs: {Rv.Reserve(2n+k, Lcd.Count(x, xs, zs), Lcd.Told(m, w, x, xs, zs), r, g, us, fs) == Nt.Res.ret{Nt.Wd.adr{top}, Lm.St(Lcd.Told(m, w, x, xs, zs), Lcd.Regs.up(q, hp, top, Lcd.Count(x, xs, zs), r, end1), h, us)} : Nt.Res}, +fl: Nt.Wd, +ys: Sp.Tree, +kept: Ke.Flat.kept(fl, Hp.Eng.max(h), ds, Lcd.Roots(x, xs, zs), ys), +gr: En.Grown(g, h), +li: H.Lists(xs),
  +b: Nat, +m3: Lcd.Words(), +rg: Sp.Regs, +h2: Hp.Eng, +cs: Lcd.Spots(), +run: {Sp.Fn.run(4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Lc.Tidy.words(top, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), a, Rs.Regs.full(Lcd.Regs.up(q, hp, top, Lcd.Count(x, xs, zs), r, end1))), Lm.St(Lcd.Filled(m, w, x, xs, zs, ws, top), Lcd.Regs.up(q, hp, top, Lcd.Count(x, xs, zs), r, end1), h, us), fs) == Nt.Res.ret{Nt.Wd.adr{b}, Lm.St(m3, rg, h2, us)} : Nt.Res},
  +got: Lm.Got.is(y, q, lq, fl, False{}, C.Marked(ks, w), Lm.Was{Lcd.Filled(m, w, x, xs, zs, ws, top), top, 0n}, h, ys, a, Rm.Got.goes{b, m3, rg, h2, cs})) -> Done(far, k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  (+so, _) = or
  (_, ((+ob, _), (_, (+pg2, (+ok2, (+gr2, (_, (_, (_, (+le2, _)))))))))) = got
  +m2 = Lcd.Filled(m, w, x, xs, zs, ws, top)
  +sb = {K.le.trans(Lm.Start(q), Lm.Old(q), b, so, ob) : Sp.Le(Lm.Start(q), b)}
  +ec = {Equal.trans(Nat, Sp.Tree.count(ys), Sp.Tree.count(Lcd.Roots(x, xs, zs)), Lcd.Count(x, xs, zs), Cl.kept.count(fl, Hp.Eng.max(h), ds, Lcd.Roots(x, xs, zs), ys, kept), Lcd.roots.count(x, xs, zs)) : {Sp.Tree.count(ys) == Lcd.Count(x, xs, zs) : Nat}}
  +all = {Lcd.goes.end(Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), Sp.Tree.count(ys), b, Sp.Regs.end(rg), ec, le2) : Sp.Le(Nat.add(Sp.Tree.count(C.Keep(x, xs, zs)), Nat.add(Sp.Tree.count(xs), b)), Sp.Regs.end(rg))}
  +m4 = Ba.Mem(m3, w, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), b)
  goes.pack(far, k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f, steps, b, m3, rg, h2, cs, Ba.landed(y, q, lq, ks, w, x, m, m2, top, g, h, ws, xs, C.Keep(x, xs, zs), new, old, Lcd.from.of(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, hp, top, h, end1, up, or, ro), a, ds, fl, ys, b, m3, rg, h2, cs, got, li, kept),
    +p => run.of(far, k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, has, fo, f, be, Nt.Wd.adr{top}, Lcd.Told(m, w, x, xs, zs), Lcd.Regs.up(q, hp, top, Lcd.Count(x, xs, zs), r, end1), h, rs, Lc.Goes(p, Sp.Tree.count(xs), f, b, Lm.St(m4, rg, Fa.Eng(far, h2), us), m4, fs), p,
      saved.of(far, k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, has, fo, f, hp, top, h, end1, up, or, Nt.Wd.adr{b}, m3, rg, h2, run, Lc.Goes(p, Sp.Tree.count(xs), f, b, Lm.St(m4, rg, Fa.Eng(far, h2), us), m4, fs), p, back.of(far, k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, has, fo, f, top, b, m3, rg, h2, ok2, pg2, Re.grown.join(g, h, h2, gr, gr2), sb, all, p))))

def tidied.end(+far: Maybe<&2, Nat>, +k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Lcd.Spots(), +old: Lcd.Spots(), +ws: Lcd.Words(), +given: Lcd.Given(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +has: Fa.Has(y, fs), +fo: Fa.Ok(far, g), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +up: Lcd.Given.up(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1), +or: Lcd.Order(q, hp, top), +ro: Lcd.Rooted.all(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top), +be: Sp.Le(Nat.add(Rl.Watch.back(), w), Sp.Regs.end(r)),
  +rs: {Rv.Reserve(2n+k, Lcd.Count(x, xs, zs), Lcd.Told(m, w, x, xs, zs), r, g, us, fs) == Nt.Res.ret{Nt.Wd.adr{top}, Lm.St(Lcd.Told(m, w, x, xs, zs), Lcd.Regs.up(q, hp, top, Lcd.Count(x, xs, zs), r, end1), h, us)} : Nt.Res}, +fl: Nt.Wd, +ys: Sp.Tree, +kept: Ke.Flat.kept(fl, Hp.Eng.max(h), ds, Lcd.Roots(x, xs, zs), ys), +ok1: En.Engine(h), +gr: En.Grown(g, h), +li: H.Lists(xs), +len: {Nv.Wds.length(ws) == Sp.Tree.count(xs) : Nat},
  e: Rm.Got, +run: {Sp.Fn.run(4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Lc.Tidy.words(top, Sp.Tree.count(xs), Sp.Tree.count(C.Keep(x, xs, zs)), a, Rs.Regs.full(Lcd.Regs.up(q, hp, top, Lcd.Count(x, xs, zs), r, end1))), Lm.St(Lcd.Filled(m, w, x, xs, zs, ws, top), Lcd.Regs.up(q, hp, top, Lcd.Count(x, xs, zs), r, end1), h, us), fs) == R.Res.wide(Rm.Got.res(e), us) : Nt.Res},
  +got: Lm.Got.is(y, q, lq, fl, False{}, C.Marked(ks, w), Lm.Was{Lcd.Filled(m, w, x, xs, zs, ws, top), top, 0n}, h, ys, a, e)) -> Done(far, k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  match e run got:
    case Rm.Got.goes{+b, +m3, +rg, +h2, +cs} +run2 +fact:
      goes.of(far, k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, has, fo, f, steps, hp, top, h, end1, up, or, ro, be, rs, fl, ys, kept, gr, li, b, m3, rg, h2, cs, run2, fact)
    case Rm.Got.full{+m3, +rg, +h2} +run2 Tuple{gr2, Tuple{no, why}}:
      +t = Lm.St(m3, rg, Fa.Eng(far, h2), us)
      +gg = {gr2 : En.Grown(h, h2)}
      full.pack(far, k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f, steps, m3, rg, h2, (Re.grown.join(g, h, h2, gr, gg), (no, Re.stopped.join(y, g, h, h2, gr, why))), +p => run.of(far, k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, has, fo, f, be, Nt.Wd.adr{top}, Lcd.Told(m, w, x, xs, zs), Lcd.Regs.up(q, hp, top, Lcd.Count(x, xs, zs), r, end1), h, rs, Nt.Res.ret{Nt.Status.memory(), t}, p,
        saved.of(far, k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, has, fo, f, hp, top, h, end1, up, or, Nt.Wd.none{}, m3, rg, h2, run2, Nt.Res.ret{Nt.Status.memory(), t}, p, Lc.ends.none(p, 4n+k, Sp.Tree.count(xs), ws, len, a, f, w, Sp.Tree.count(C.Keep(x, xs, zs)), top, t, fs))))

def tidied.open(+far: Maybe<&2, Nat>, +k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Lcd.Spots(), +old: Lcd.Spots(), +ws: Lcd.Words(), +given: Lcd.Given(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +has: Fa.Has(y, fs), +fo: Fa.Ok(far, g), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +up: Lcd.Given.up(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1), +or: Lcd.Order(q, hp, top), +ro: Lcd.Rooted.all(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top),
  +rs: {Rv.Reserve(2n+k, Lcd.Count(x, xs, zs), Lcd.Told(m, w, x, xs, zs), r, g, us, fs) == Nt.Res.ret{Nt.Wd.adr{top}, Lm.St(Lcd.Told(m, w, x, xs, zs), Lcd.Regs.up(q, hp, top, Lcd.Count(x, xs, zs), r, end1), h, us)} : Nt.Res}, ti: Lcd.Tidied.up(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1)) -> Done(far, k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  ((+fine, (+wide, ((+lnew, +found), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, (+e6, +e11)), (+al, ((+four, (+base, (+bo, +so1))), ((+ck, +hk), (+ak, _))))),
    ((+fit, (+pg, (+ok, (+sp, ((+grants, +bounds), (+marks, (+seez, +seex))))))), (+within, ((+flat, (+vx, +vz)), +much))))) = given
  ((_, (_, (_, (+te, _)))), (_, (+gr, _))) = up
  (+e, (+fl, (+ys, (+run, (+got, +kept))))) = ti
  tidied.end(far, k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, has, fo, f, steps, hp, top, h, end1, up, or, ro, Lcd.base.end(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, or, te, base), rs, fl, ys, kept, Re.engine.later(g, h, gr, ok), gr, Ro.all.lists(xs, m, new, old, ks, ws, seex), Ro.all.count(xs, m, new, old, ks, ws, seex), e, run, got)

def reserved.goes(+far: Maybe<&2, Nat>, +k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Lcd.Spots(), +old: Lcd.Spots(), +ws: Lcd.Words(), +given: Lcd.Given(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +has: Fa.Has(y, fs), +fo: Fa.Ok(far, g), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +hp: Nat, +top: Nat, +h: Hp.Eng, +end1: Nat, +up: Lcd.Given.up(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, hp, top, h, end1),
  +rs: {Rv.Reserve(2n+k, Lcd.Count(x, xs, zs), Lcd.Told(m, w, x, xs, zs), r, g, us, fs) == Nt.Res.ret{Nt.Wd.adr{top}, Lm.St(Lcd.Told(m, w, x, xs, zs), Lcd.Regs.up(q, hp, top, Lcd.Count(x, xs, zs), r, end1), h, us)} : Nt.Res}) -> Done(far, k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  +or = {Lcd.order.of(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, hp, top, h, end1, up) : Lcd.Order(q, hp, top)}
  +ro = {Lcd.rooted.all(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, hp, top, h, Lcd.placed.all(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, hp, top, h, end1, up, or)) : Lcd.Rooted.all(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, top)}
  tidied.open(far, k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, has, fo, f, steps, hp, top, h, end1, up, or, ro, rs, Lcd.tidied.of(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, hp, top, h, end1, up, or, ro))

def reserved.full(+far: Maybe<&2, Nat>, +k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Lcd.Spots(), +old: Lcd.Spots(), +ws: Lcd.Words(), +given: Lcd.Given(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +has: Fa.Has(y, fs), +fo: Fa.Ok(far, g), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +be: Sp.Le(Nat.add(Rl.Watch.back(), w), Sp.Regs.end(r)), +h: Hp.Eng, +rg: Sp.Regs,
  +rs: {Rv.Reserve(2n+k, Lcd.Count(x, xs, zs), Lcd.Told(m, w, x, xs, zs), r, g, us, fs) == Nt.Res.ret{Nt.Wd.none{}, Lm.St(Lcd.Told(m, w, x, xs, zs), rg, h, us)} : Nt.Res}, +fact: Sp.And(En.Grown(g, h), Sp.And({Hp.Lim.is_none(lq) == True{} : Bool}, En.Stopped(y, g, h)))) -> Done(far, k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  ((+fine, (+wide, ((+lnew, +found), ((+hn, (+hx, +few)), (+asked, +ask))))), (((+placed, (+e6, +e11)), (+al, ((+four, (+base, (+bo, +so1))), ((+ck, +hk), (+ak, _))))),
    ((+fit, (+pg, (+ok, (+sp, ((+grants, +bounds), (+marks, (+seez, +seex))))))), (+within, ((+flat, (+vx, +vz)), +much))))) = given
  +t = Lm.St(Lcd.Told(m, w, x, xs, zs), rg, Fa.Eng(far, h), us)
  +len = {Ro.all.count(xs, m, new, old, ks, ws, seex) : {Nv.Wds.length(ws) == Sp.Tree.count(xs) : Nat}}
  full.pack(far, k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f, steps, Lcd.Told(m, w, x, xs, zs), rg, h, fact, +p => run.of(far, k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, has, fo, f, be, Nt.Wd.none{}, Lcd.Told(m, w, x, xs, zs), rg, h, rs, Nt.Res.ret{Nt.Status.memory(), t}, p, Lc.ends.short(p, 4n+k, Sp.Tree.count(xs), ws, len, a, f, w, Sp.Tree.count(C.Keep(x, xs, zs)), t, fs)))

def reserved.end(+far: Maybe<&2, Nat>, +k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Lcd.Spots(), +old: Lcd.Spots(), +ws: Lcd.Words(), +given: Lcd.Given(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +has: Fa.Has(y, fs), +fo: Fa.Ok(far, g), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), p: Rs.Pre, +pre: Rv.Pre.is(y, q, lq, new, old, Rs.Regs.from(r), Rs.Regs.to(r), Rs.Regs.full(r), Sp.Regs.end(r), p),
  kept: Rv.Kept(y, q, lq, p, Lcd.Count(x, xs, zs), Lcd.Told(m, w, x, xs, zs), r, g, us, Rv.Reserve(2n+k, Lcd.Count(x, xs, zs), Lcd.Told(m, w, x, xs, zs), r, g, us, fs))) -> Done(far, k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  match p pre kept:
    case Rs.Pre{+hp, +top} +pr Inl{Tuple{+h, Tuple{+end1, Tuple{+run, Tuple{pg1, Tuple{gr, Tuple{ee, le}}}}}}}:
      reserved.goes(far, k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, has, fo, f, steps, hp, top, h, end1, (pr, (pg1, (gr, (ee, le)))), run)
    case Rs.Pre{+hp, +top} +pr Inr{Tuple{+h, Tuple{+rg, Tuple{+run, +fact}}}}:
      reserved.full(far, k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, has, fo, f, steps, Lcd.base.of(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, hp, top, pr), h, rg, run, fact)

def reserved.open(+far: Maybe<&2, Nat>, +k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Lcd.Spots(), +old: Lcd.Spots(), +ws: Lcd.Words(), +given: Lcd.Given(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +has: Fa.Has(y, fs), +fo: Fa.Ok(far, g), +f: Nt.Fn, +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), re: Rv.Reserved(y, q, lq, 2n+k, Lcd.Count(x, xs, zs), Lcd.Told(m, w, x, xs, zs), r, g, us, new, old, fs)) -> Done(far, k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, f):
  (+p, (+pre, kept)) = re
  reserved.end(far, k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, has, fo, f, steps, p, pre, kept)

def collect.with(+far: Maybe<&2, Nat>, +k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +f: Nt.Fn, +ds: List<&2, A.Blk>, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Lcd.Spots(), +old: Lcd.Spots(), +ws: Lcd.Words(),
  +given: Lcd.Given(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws), +has: Fa.Has(y, fs), +fo: Fa.Ok(far, g), +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g)))) -> Collected(far, y, q, lq, ks, us, fs, w, x, m, r, g, ws, xs, zs, a, f, ds):
  reserved.open(far, k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given, has, fo, f, steps, Lcd.reserve.of(k, y, q, lq, ks, us, fs, w, x, xs, zs, a, ds, m, r, g, new, old, ws, given))

def collect.lane(+far: Maybe<&2, Nat>, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Lcd.Spots(), +us: Lcd.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +f: Nt.Fn, +ds: List<&2, A.Blk>, +m: Lcd.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Lcd.Spots(), +old: Lcd.Spots(), +ws: Lcd.Words(),
  +asks: C.Asks(y, lq, fs, Sp.Tree.count(xs), x, a), +place: C.Place(y, q, lq, ks, us, w, G.Most(g)), +space: C.Space(y, q, lq, ks, w, x, m, r, g, new, old, ws, xs, zs), +within: Lm.Within(lq, Nat.add(Mk.Size(new), Mk.Size(old))), +arrays: C.Arrays(m, g, xs, zs, ds), +has: Fa.Has(y, fs), +fo: Fa.Ok(far, g)) -> Collected(far, y, q, lq, ks, us, fs, w, x, m, r, g, ws, xs, zs, a, f, ds):
  collect.with(far, Cl.Steps.of(g), y, q, lq, ks, us, fs, w, x, xs, zs, a, f, ds, m, r, g, new, old, ws, (asks, (place, (space, (within, (arrays, Cl.much.of(g)))))), has, fo, Cl.steps.of(g))
