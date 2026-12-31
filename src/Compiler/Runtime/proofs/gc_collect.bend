# collector: the law collect
# ==========================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Native/proofs/view.bend as Nv
import ../../Select/impl.bend as Sl
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ./gc_lin.bend as L
import ./gc_mem.bend as M
import ./gc_keep.bend as Kp
import ./gc_write.bend as Wr
import ./gc_free.bend as Fe
import ./gc_fits.bend as Ft
import ./gc_ensure.bend as En
import ./gc_need.bend as Nd
import ./gc_reach.bend as Re
import ./gc_room.bend as Rm
import ./gc_major.bend as Mj
import ./gc_gather.bend as Ga
import ./gc_reserve.bend as Rs
import ./gc_steps.bend as St
import ./gc_code.bend as Co
import ./arr_spec.bend as A
import ./gc_kept.bend as Ke
import ./gc_tidy.bend as Ti
import ./gc_olds.bend as Gw
import ./gc_core.bend as Cr
import ./gc_lows.bend as Lws
import ../../../Shared/proofs/nums.bend as Nu

# Steps
# -----

# the runs of a law, from those with a large number of steps
def runs(+p: Nat, +k: Nat, +max: Nat, +r: Nt.Res, +e: Nt.Res, +le: Sp.Le(k, Sp.Steps(max)), h: St.Later(p, k, r, e)) -> Sp.Runs(p, max, r, e):
  match h:
    case Inl{x}:
      Inl{x}
    case Inr{(x, lt)}:
      Inr{(x, K.lt.le.lt(p, k, Sp.Steps(max), lt, le))}

# Bounds
# ------

def bound.of(+y: Rt.Layout, lq: Sp.Lim, +m: List<&2, Nt.Wd>, r: Sp.Regs, +g: Hp.Eng, fits: Sp.Lim.fits(y, lq, Hp.State.of(m, r, g), r)) -> Re.Bound(y, lq, g, Rs.Regs.full(r)):
  match lq r fits:
    case Sp.Lim.none{} _ _:
      Unit{}
    case Sp.Lim.most{+l, +a0} Sp.Regs{_, _, _, _, _, _, _, _} Tuple{Tuple{e, need}, Tuple{f, _}}:
      (e, (f, (Fe.half.le(Nat.add(Nu.n40(), l)), need)))

def bounds.of(+y: Rt.Layout, +lq: Sp.Lim, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, fits: Sp.Lim.fits(y, lq, Hp.State.of(m, r, g), r)) -> Sp.Lim.bounds(y, lq, r):
  (_, b) = fits
  b

def grants.of(+y: Rt.Layout, +lq: Sp.Lim, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, fits: Sp.Lim.fits(y, lq, Hp.State.of(m, r, g), r)) -> Sp.Lim.grants(y, lq, Hp.Eng.max(g), Hp.Eng.oks(g)):
  (b, _) = fits
  b

# after some grows the engine still is one of lq
def grants.later(+y: Rt.Layout, lq: Sp.Lim, +g: Hp.Eng, +h: Hp.Eng, +gr: En.Grown(g, h), a: Sp.Lim.grants(y, lq, Hp.Eng.max(g), Hp.Eng.oks(g))) -> Sp.Lim.grants(y, lq, Hp.Eng.max(h), Hp.Eng.oks(h)):
  match lq a:
    case Sp.Lim.none{} _:
      Unit{}
    case Sp.Lim.most{+l, +a0} Tuple{e, need}:
      (Re.oks.later(g, h, gr, e), (%Equal.sym(Nat, Hp.Eng.max(h), Hp.Eng.max(g), Re.max.later(g, h, gr)) : Sp.Le(Sp.Need.words(y, l, a0), Nat.mul(_, Nt.Page.words())); need : Sp.Le(Sp.Need.words(y, l, a0), Nat.mul(Hp.Eng.max(h), Nt.Page.words()))))

def stop.of(+y: Rt.Layout, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +pages2: Nat, +max2: Nat, +oks2: List<&2, Bool>, +h: Hp.Eng, +e: {Hp.Eng{pages2, max2, oks2} == h : Hp.Eng}, gr: En.Grown(Hp.Eng{pages, max, oks}, h),
  x: Sp.Le(1n+max, Nat.add(Rt.Layout.grow(y), Hp.Eng.pages(h)))) -> Sp.Le(1n+max2, Nat.add(Rt.Layout.grow(y), pages2)):
  +m = Equal.trans(Nat, max2, Hp.Eng.max(h), max, Equal.cong(Hp.Eng, Nat, g => Hp.Eng.max(g), Hp.Eng{pages2, max2, oks2}, h, e), Re.max.later(Hp.Eng{pages, max, oks}, h, gr))
  %Equal.sym(Nat, max2, max, m) : Sp.Le(1n+_, Nat.add(Rt.Layout.grow(y), pages2))
  %Equal.sym(Nat, pages2, Hp.Eng.pages(h), Equal.cong(Hp.Eng, Nat, g => Hp.Eng.pages(g), Hp.Eng{pages2, max2, oks2}, h, e)) : Sp.Le(1n+max, Nat.add(Rt.Layout.grow(y), _))
  x

# there is no more memory: only for want of it
def passed(+y: Rt.Layout, lq: Sp.Lim, +m: List<&2, Nt.Wd>, +r: Sp.Regs, g: Hp.Eng, t: Nt.State, +h: Hp.Eng, e: {Rs.State.eng(t) == h : Hp.Eng}, gr: En.Grown(g, h), no: {Hp.Lim.is_none(lq) == True{} : Bool}, why: En.Stopped(y, g, h)) -> Sp.Lim.passed(y, lq, Hp.State.of(m, r, g), t):
  match lq g t e gr no why:
    case Sp.Lim.most{+l, +a0} Hp.Eng{+pages, +max, +oks} Nt.State{+m2, +gs, +pages2, +max2, +oks2} _ _ no0 _:
      K.ff(Empty, no0)
    case Sp.Lim.none{} Hp.Eng{+pages, +max, +oks} Nt.State{_, _, +pages2, +max2, +oks2} e0 gr0 _ Inl{x}:
      Inl{x}
    case Sp.Lim.none{} Hp.Eng{+pages, +max, +oks} Nt.State{_, _, +pages2, +max2, +oks2} +e0 gr0 _ Inr{x}:
      Inr{K.le.lt(max2, Nat.add(Rt.Layout.grow(y), pages2), stop.of(y, pages, max, oks, pages2, max2, oks2, h, e0, gr0, x))}

# Each number of steps
# --------------------

# a run c that starts with a call: what the call does decides how c goes on
def one.of(+p: Nat, +k: Nat, +run: Nt.Res, +c: Nt.Res, +call: Nt.Res, +end: Nt.Res, +res: Nt.Res, +e: {run == c : Nt.Res}, h: St.Later(p, k, call, end), goes: {call == end : Nt.Res} -> {c == res : Nt.Res},
  more: {call == Nt.Res.more{} : Nt.Res} -> {c == Nt.Res.more{} : Nt.Res}) -> St.Later(p, k, run, res):
  match h:
    case Inl{x}:
      Inl{Equal.trans(Nt.Res, run, c, res, e, goes(x))}
    case Inr{(x, lt)}:
      Inr{(Equal.trans(Nt.Res, run, c, Nt.Res.more{}, e, more(x)), lt)}

# the first call finds no more memory
def one.call(+p: Nat, +k: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs), +n: Nat, +few: Sp.Le(n, Nu.n40()), +ws: List<&2, Nt.Wd>, +len: {Nv.Wds.length(ws) == n : Nat}, +a: Nat, +f: Nt.Fn, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng,
  +t: Nt.State, h: St.Later(p, k, Rs.Reserve(p, n, m, r, g, fs), Nt.Res.ret{Nt.Wd.none{}, t})) -> St.Later(p, k, Co.Collect(1n+p, n, ws, a, f, Hp.State.of(m, r, g), fs), Nt.Res.ret{Nt.Status.memory(), t}):
  +s = Hp.State.of(m, r, g)
  +c = Nt.Ins.run(1n+p, Co.Code.all(n), Co.Ls(ws, a, f, []), s, fs)
  +e0 = Co.collect.code(1n+p, y, fs, linked, n, few, ws, len, a, f, s)
  one.of(p, k, Co.Collect(1n+p, n, ws, a, f, s, fs), c, Rs.Reserve(p, n, m, r, g, fs), Nt.Res.ret{Nt.Wd.none{}, t}, Nt.Res.ret{Nt.Status.memory(), t}, e0, h, x => Co.first.none(p, n, ws, len, a, f, m, r, g, fs, t, x), x => Co.first.more(p, n, ws, a, f, m, r, g, fs, x))

# both calls end; res is what comes then
def two.calls(+p: Nat, +k1: Nat, +k2: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs), +n: Nat, +few: Sp.Le(n, Nu.n40()), +ws: List<&2, Nt.Wd>, +len: {Nv.Wds.length(ws) == n : Nat}, +a: Nat, +f: Nt.Fn, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng,
  +le: Sp.Le(k1, k2), +at: Nat, +r1: Sp.Regs, +h: Hp.Eng, +end: Nat, +pg: {end == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, +fit: Sp.Le(Nat.add(n, at), end), +two: Sp.Le(2n, at), +w: Nt.Wd, +t: Nt.State, +res: Nt.Res,
  hr: St.Later(p, k1, Rs.Reserve(p, n, m, r, g, fs), Nt.Res.ret{Nt.Wd.adr{at}, Hp.State.of(m, r1, h)}), hg: St.Later(p, k2, Co.Gather(p, at, n, a, Nt.Mem.put(ws, m, at), r1, h, fs), Nt.Res.ret{w, t}),
  next: {Co.Gather(p, at, n, a, Nt.Mem.put(ws, m, at), r1, h, fs) == Nt.Res.ret{w, t} : Nt.Res} -> {Nt.Ins.run(1n+p, Co.Code.gather(n), Co.Ls(ws, a, f, [Nt.Wd.adr{at}]), Hp.State.of(Nt.Mem.put(ws, m, at), r1, h), fs) == res : Nt.Res}) ->
  St.Later(p, k2, Co.Collect(1n+p, n, ws, a, f, Hp.State.of(m, r, g), fs), res):
  match hr:
    case Inr{(e, lt)}:
      +s = Hp.State.of(m, r, g)
      Inr{(Equal.trans(Nt.Res, Co.Collect(1n+p, n, ws, a, f, s, fs), Nt.Ins.run(1n+p, Co.Code.all(n), Co.Ls(ws, a, f, []), s, fs), Nt.Res.more{}, Co.collect.code(1n+p, y, fs, linked, n, few, ws, len, a, f, s), Co.first.more(p, n, ws, a, f, m, r, g, fs, e)), K.lt.le.lt(p, k1, k2, lt, le))}
    case Inl{e}:
      +s = Hp.State.of(m, r, g)
      +c = Nt.Ins.run(1n+p, Co.Code.gather(n), Co.Ls(ws, a, f, [Nt.Wd.adr{at}]), Hp.State.of(Nt.Mem.put(ws, m, at), r1, h), fs)
      +e0 = Equal.trans(Nt.Res, Co.Collect(1n+p, n, ws, a, f, s, fs), Nt.Ins.run(1n+p, Co.Code.all(n), Co.Ls(ws, a, f, []), s, fs), c, Co.collect.code(1n+p, y, fs, linked, n, few, ws, len, a, f, s), Co.first.goes(p, n, ws, len, a, f, m, r, g, fs, at, r1, h, end, pg, fit, two, e))
      one.of(p, k2, Co.Collect(1n+p, n, ws, a, f, s, fs), c, Co.Gather(p, at, n, a, Nt.Mem.put(ws, m, at), r1, h, fs), Nt.Res.ret{w, t}, res, e0, hg, next, x => Co.second.more(p, n, ws, len, a, f, at, Nt.Mem.put(ws, m, at), r1, h, fs, x))

# The law
# -------

# what the law says, for a state given by its parts and as many words as trees
def Ended(+y: Rt.Layout, +lq: Sp.Lim, +fs: List<&2, Nt.Fun>, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +ws: List<&2, Nt.Wd>, +xs: Sp.Tree, +a: Nat, +f: Nt.Fn, +ds: List<&2, A.Blk>) -> Type:
  Sigma<&1, &1, Sp.End, e => Sigma<&1, &1, Ke.End.is(y, e, xs, a, lq, Hp.State.of(m, r, g), ds), u =>
    (@+p: Nat -> Sp.Runs(p, Hp.Eng.max(g), Co.Collect(1n+p, Sp.Tree.count(xs), ws, a, f, Hp.State.of(m, r, g), fs), Sp.End.collected(e, p, f, fs)))>>

# what both calls need, and how the first one ended: at the address at
def First(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, +ws: List<&2, Nt.Wd>, +xs: Sp.Tree, +a: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +k: Nat, +at: Nat, +r1: Sp.Regs, +h: Hp.Eng, +end: Nat) -> Data:
  Sp.And(Sp.Funs.in(Rt.Runtime.funs.of(y), fs), Sp.And(Sp.Le(Sp.Tree.count(xs), Nu.n40()), Sp.And({Nv.Wds.length(ws) == Sp.Tree.count(xs) : Nat}, Sp.And({end == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat},
    Sp.And(Sp.Le(Nat.add(Sp.Tree.count(xs), at), end), Sp.And(Sp.Le(2n, at), Sp.And({Rs.Reserve(2n+k, Sp.Tree.count(xs), m, r, g, fs) == Nt.Res.ret{Nt.Wd.adr{at}, Hp.State.of(m, r1, h)} : Nt.Res}, Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))))))))))

# the collection ends with new words, or for want of memory
def ended.of(+y: Rt.Layout, +lq: Sp.Lim, +fs: List<&2, Nt.Fun>, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +ws: List<&2, Nt.Wd>, +xs: Sp.Tree, +a: Nat, +f: Nt.Fn, +k: Nat, +at: Nat, +r1: Sp.Regs, +h: Hp.Eng, +end: Nat, +first: First(y, fs, ws, xs, a, m, r, g, k, at, r1, h, end),
  +grants: Sp.Lim.grants(y, lq, Hp.Eng.max(g), Hp.Eng.oks(g)), +ds: List<&2, A.Blk>, +fl: Lws.Low, +ys: Sp.Tree, +ec: {Sp.Tree.count(ys) == Sp.Tree.count(xs) : Nat}, e: Rm.Got, +run: {Co.Gather(4n+k, at, Sp.Tree.count(xs), a, Nt.Mem.put(ws, m, at), r1, h, fs) == Rm.Got.res(e) : Nt.Res}, +got: Rm.Got.is(y, lq, fl, False{}, g, ys, a, e), +kp: Ke.Flat.kept(Lws.Low.flat(fl), Hp.Eng.max(g), ds, xs, ys)) -> Ended(y, lq, fs, m, r, g, ws, xs, a, f, ds):
  (linked, (few, (len, (pg, (fit, (two, (res1, steps))))))) = first
  match e run got:
    case Rm.Got.goes{+b, +m2, +rg, +h2, +cs} +run2 Tuple{Tuple{Tuple{Tuple{lw, _}, _}, _}, Tuple{f1, Tuple{f2, Tuple{f3, Tuple{f4, Tuple{f5, Tuple{f6, Tuple{f7, Tuple{+f8, Tuple{_, Tuple{+te, _}}}}}}}}}}}:
      +n = Sp.Tree.count(xs)
      +vs = Hp.Mem.words(n, m2, b)
      +t = Hp.State.of(m2, rg, h2)
      (Sp.End.goes{vs, t, rg, Nil{}, cs}, ((ys, (({==}, (f1, (f2, En.engine.heap(h2, f3)))), ((%ec : Sp.Holds.all(ys, m2, Nil{}, cs, Hp.Mem.words(_, m2, b)); Hp.words.hold(ys, m2, Nil{}, cs, b, f5)), (f6, (Re.max.later(g, h2, f4), ((%Equal.sym(Nt.Wd, Nt.Mem.get(m2, Nt.Flat.at()), Lws.Low.flat(fl), Lws.flat(m2, fl, lw)) : Ke.Flat.kept(_, Hp.Eng.max(g), ds, xs, ys); kp), (grants.later(y, lq, g, h2, f4, grants), f7))))))),
        +p => runs(p, 4n+k, Hp.Eng.max(g), Co.Collect(1n+p, n, ws, a, f, Hp.State.of(m, r, g), fs), Sp.Wd.run(p, Nt.Wd.hdr{0n, f}, vs, t, fs), steps,
          two.calls(p, 2n+k, 4n+k, y, fs, linked, n, few, ws, len, a, f, m, r, g, L.le.up(2n, 2n+k), at, r1, h, end, pg, fit, two, Nt.Wd.adr{b}, t, Sp.Wd.run(p, Nt.Wd.hdr{0n, f}, vs, t, fs),
            St.later(p, 2n+k, Nt.Fn.rt{Rt.Rt.reserve()}, [Nt.Wd.num{n}], Hp.State.of(m, r, g), fs, Nt.Wd.adr{at}, Hp.State.of(m, r1, h), res1),
            St.later(p, 4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Co.Gather.words(at, n, a, Rs.Regs.full(r1)), Hp.State.of(Nt.Mem.put(ws, m, at), r1, h), fs, Nt.Wd.adr{b}, t, run2),
            x => Co.second.goes(p, n, ws, len, a, f, at, Nt.Mem.put(ws, m, at), r1, h, fs, b, m2, rg, h2, Sp.Regs.end(rg), f2, (%ec : Sp.Le(Nat.add(_, b), Sp.Regs.end(rg)); K.le.trans(Nat.add(Sp.Tree.count(ys), b), Rm.Top(rg), Sp.Regs.end(rg), f8, te)), x)))))
    case Rm.Got.full{+m2, +rg, +h2} +run2 Tuple{gr, Tuple{no, why}}:
      +n = Sp.Tree.count(xs)
      +t = Hp.State.of(m2, rg, h2)
      (Sp.End.full{t}, (passed(y, lq, m, r, g, t, h2, Rs.eng.of(m2, rg, h2), gr, no, why),
        +p => runs(p, 4n+k, Hp.Eng.max(g), Co.Collect(1n+p, n, ws, a, f, Hp.State.of(m, r, g), fs), Nt.Res.ret{Nt.Status.memory(), t}, steps,
          two.calls(p, 2n+k, 4n+k, y, fs, linked, n, few, ws, len, a, f, m, r, g, L.le.up(2n, 2n+k), at, r1, h, end, pg, fit, two, Nt.Wd.none{}, t, Nt.Res.ret{Nt.Status.memory(), t},
            St.later(p, 2n+k, Nt.Fn.rt{Rt.Rt.reserve()}, [Nt.Wd.num{n}], Hp.State.of(m, r, g), fs, Nt.Wd.adr{at}, Hp.State.of(m, r1, h), res1),
            St.later(p, 4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Co.Gather.words(at, n, a, Rs.Regs.full(r1)), Hp.State.of(Nt.Mem.put(ws, m, at), r1, h), fs, Nt.Wd.none{}, t, run2),
            x => Co.second.none(p, n, ws, len, a, f, at, Nt.Mem.put(ws, m, at), r1, h, fs, t, x)))))

def kept.count(-f: Nt.Wd, -max: Nat, +ds: List<&2, A.Blk>, +xs: Sp.Tree, +ys: Sp.Tree, h: Ke.Flat.kept(f, max, ds, xs, ys)) -> {Sp.Tree.count(ys) == Sp.Tree.count(xs) : Nat}:
  (+es, (_, s)) = h
  Gw.sims.count(xs, ys, ds, es, s)

def from.gathered(+y: Rt.Layout, +lq: Sp.Lim, +fs: List<&2, Nt.Fun>, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +ws: List<&2, Nt.Wd>, +xs: Sp.Tree, +a: Nat, +f: Nt.Fn, +k: Nat, +at: Nat, +r1: Sp.Regs, +h: Hp.Eng, +end: Nat, +first: First(y, fs, ws, xs, a, m, r, g, k, at, r1, h, end),
  +grants: Sp.Lim.grants(y, lq, Hp.Eng.max(g), Hp.Eng.oks(g)), +gr: En.Grown(g, h), +ds: List<&2, A.Blk>, ga: Ti.Tidied(y, 4n+k, lq, ds, h, xs, a, at, Rs.Regs.full(r1), Nt.Mem.put(ws, m, at), r1, fs)) -> Ended(y, lq, fs, m, r, g, ws, xs, a, f, ds):
  (+e, (+fl, (+ys, (run, (got, (_, kp)))))) = ga
  +kp0 = {kp : Ke.Flat.kept(Lws.Low.flat(fl), Hp.Eng.max(h), ds, xs, ys)}
  ended.of(y, lq, fs, m, r, g, ws, xs, a, f, k, at, r1, h, end, first, grants, ds, fl, ys, kept.count(Lws.Low.flat(fl), Hp.Eng.max(h), ds, xs, ys, kp0), e, run, Rm.got.back(y, lq, fl, False{}, g, h, ys, a, e, gr, got), (%Re.max.later(g, h, gr) : Ke.Flat.kept(Lws.Low.flat(fl), _, ds, xs, ys); kp0))

# the roots hold their trees where Rt.collect puts them
def roots.at(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +ws: List<&2, Nt.Wd>, +xs: Sp.Tree, +holds: Sp.Holds.all(xs, m, new, old, ws), +hp: Nat, +top: Nat,
  +fn: Sp.Spots.fit(new, Rt.Layout.start(y), hp), +ho: Sp.Le(hp, Rt.Layout.old(y)), +from: Nt.Wd, +to: Nt.Wd, +fo: Sp.Regs.aged(from, to, old, Rt.Layout.old(y), top)) -> Sp.Holds.list(xs, Nt.Mem.put(ws, m, top), new, old, top):
  +ot = Wr.old.le(from, to, old, Rt.Layout.old(y), top, fo)
  +four = K.le.trans(4n, Rt.Layout.start(y), top, Mj.fine.start(y, fine), K.le.trans(Rt.Layout.start(y), Rt.Layout.old(y), top, K.le.add(Rt.Layout.start(y), Rt.Layout.nursery(y)), ot))
  +n = Nv.Wds.length(ws)
  +m1 = Nt.Mem.put(ws, m, top)
  +keeps = Hp.put(m, new, old, ws, top, four, Hp.apart.above(new, Rt.Layout.start(y), hp, fn, top, n, K.le.trans(hp, Rt.Layout.old(y), top, ho, ot)), Wr.old.above(from, to, old, Rt.Layout.old(y), top, fo, top, n, K.le.refl(top)))
  Hp.holds.words(xs, m1, new, old, top, (%Hp.holds.count(xs, m, new, old, ws, holds) : Sp.Holds.all(xs, m1, new, old, Hp.Mem.words(_, m1, top));
    %Equal.sym(List<&2, Nt.Wd>, Hp.Mem.words(n, m1, top), ws, Hp.put.words(ws, m, top)) : Sp.Holds.all(xs, m1, new, old, _);
    Hp.keep.all(xs, m, new, old, m1, new, old, keeps, ws, holds) : Sp.Holds.all(xs, m1, new, old, Hp.Mem.words(Sp.Tree.count(xs), m1, top))))

# and they are past the memory of arrays
def roots.two(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +old: List<&2, Sp.Spot>, +top: Nat, +from: Nt.Wd, +to: Nt.Wd, fo: Sp.Regs.aged(from, to, old, Rt.Layout.old(y), top)) -> Sp.Le(2n, top):
  K.le.trans(2n, 4n, top, {==}, K.le.trans(4n, Rt.Layout.start(y), top, Mj.fine.start(y, fine),
    K.le.trans(Rt.Layout.start(y), Rt.Layout.old(y), top, K.le.add(Rt.Layout.start(y), Rt.Layout.nursery(y)), Wr.old.le(from, to, old, Rt.Layout.old(y), top, fo))))

def roots.flat(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +m: List<&2, Nt.Wd>, +ws: List<&2, Nt.Wd>, +old: List<&2, Sp.Spot>, +top: Nat, +from: Nt.Wd, +to: Nt.Wd, fo: Sp.Regs.aged(from, to, old, Rt.Layout.old(y), top)) ->
  {Nt.Mem.get(Nt.Mem.put(ws, m, top), Nt.Flat.at()) == Nt.Mem.get(m, Nt.Flat.at()) : Nt.Wd}:
  M.get.low(ws, m, top, Nt.Flat.at(), roots.two(y, fine, old, top, from, to, fo))

# the registers Reg.from and Reg.to hold addresses
def gathered.regs(+y: Rt.Layout, +lq: Sp.Lim, +k: Nat, +ds: List<&2, A.Blk>, +at: Nat, +u: Nat, +a: Nat, +m: List<&2, Nt.Wd>, +hp: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +h: Hp.Eng, +xs: Sp.Tree, +fs: List<&2, Nt.Fun>, +old: List<&2, Sp.Spot>, +hi: Nat, fo: Sp.Regs.aged(from, to, old, Rt.Layout.old(y), hi),
  g: Ti.Tidied(y, k, lq, ds, h, xs, a, at, u, m, Sp.Regs{hp, Rt.Layout.lim(y), Nt.Wd.adr{Sp.Wd.place(from)}, Nt.Wd.adr{Sp.Wd.place(to)}, top, full, end, next}, fs)) -> Ti.Tidied(y, k, lq, ds, h, xs, a, at, u, m, Sp.Regs{hp, Rt.Layout.lim(y), from, to, top, full, end, next}, fs):
  (e1, (e2, _)) = fo
  %Equal.sym(Nt.Wd, from, Nt.Wd.adr{Sp.Wd.place(from)}, e1) : Ti.Tidied(y, k, lq, ds, h, xs, a, at, u, m, Sp.Regs{hp, Rt.Layout.lim(y), _, to, top, full, end, next}, fs)
  %Equal.sym(Nt.Wd, to, Nt.Wd.adr{Sp.Wd.place(to)}, e2) : Ti.Tidied(y, k, lq, ds, h, xs, a, at, u, m, Sp.Regs{hp, Rt.Layout.lim(y), Nt.Wd.adr{Sp.Wd.place(from)}, _, top, full, end, next}, fs)
  g

def much.later(+g: Hp.Eng, +h: Hp.Eng, +k: Nat, +gr: En.Grown(g, h), +much: Ti.Much(g, k)) -> Ti.Much(h, k):
  %Equal.sym(Nat, Hp.Eng.max(h), Hp.Eng.max(g), Re.max.later(g, h, gr)) : Sp.Le(8n+Nat.double(Nat.double(Nat.mul(_, Nt.Page.words()))), k)
  much

def steps.most(+d: Nat) -> Sp.Le(12n+d, Nat.add(Nu.n64(), d)):
  L.lin([d], L.P{L.C{12n}, L.V{0n}}, L.P{L.C{Nu.n64()}, L.V{0n}}, Nil{}, Unit{}, {==})

def from.reserved(+y: Rt.Layout, +lq: Sp.Lim, +fs: List<&2, Nt.Fun>, +m: List<&2, Nt.Wd>, r: Sp.Regs, +g: Hp.Eng, +ws: List<&2, Nt.Wd>, +xs: Sp.Tree, +a: Nat, +f: Nt.Fn, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +ds: List<&2, A.Blk>, +flat: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, Hp.Eng.max(g)), +good: Mj.Good(y, lq, fs, xs, a), +linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs), +few: Sp.Le(Sp.Tree.count(xs), Nu.n40()),
  +holds: Sp.Holds.all(xs, m, new, old, ws), +valid: Ke.Valid(xs, ds), +k: Nat, +ok: En.Engine(g), +much: Ti.Much(g, k), +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +b: Re.Bound(y, lq, g, Rs.Regs.full(r)), +grants: Sp.Lim.grants(y, lq, Hp.Eng.max(g), Hp.Eng.oks(g)),
  p: Rs.Pre, +pre: Rs.Pre.is(y, lq, new, old, Rs.Regs.from(r), Rs.Regs.to(r), Rs.Regs.full(r), Sp.Regs.end(r), p), +kept: Rs.Kept(y, lq, p, Sp.Tree.count(xs), m, r, g, Rs.Reserve(2n+k, Sp.Tree.count(xs), m, r, g, fs))) -> Ended(y, lq, fs, m, r, g, ws, xs, a, f, ds):
  match r good p pre kept:
    case Sp.Regs{+hp0, +lim0, +from, +to, +top0, +full, +end, +next} Tuple{fine, Tuple{core, rest}} Rs.Pre{+hp, +top} Tuple{fn, Tuple{ho, Tuple{fo, Tuple{te, rt}}}} Inl{Tuple{h, Tuple{end1, Tuple{run, Tuple{pg1, Tuple{gr, Tuple{up, le}}}}}}}:
      +n = Sp.Tree.count(xs)
      +r0 = {Sp.Regs{hp0, lim0, from, to, top0, full, end, next} : Sp.Regs}
      +r1 = {Sp.Regs{hp, Rt.Layout.lim(y), from, to, Nat.add(n, top), full, end1, next} : Sp.Regs}
      +nt = K.le.trans(Nat.add(n, top), Ga.Gather.arg(y, hp, n, top), end1, L.le.up(Nat.sub(hp, Rt.Layout.start(y)), Nat.add(n, top)), le)
      from.gathered(y, lq, fs, m, r0, g, ws, xs, a, f, k, top, r1, h, end1, (linked, (few, (Hp.holds.count(xs, m, new, old, ws, holds), (pg1, (nt, (roots.two(y, fine, old, top, from, to, fo), (run, steps))))))), grants, gr, ds,
        gathered.regs(y, lq, 4n+k, ds, top, full, a, Nt.Mem.put(ws, m, top), hp, from, to, Nat.add(n, top), full, end1, next, h, xs, fs, old, top, fo,
          Ti.tidy.run(k, y, lq, Nt.Mem.get(m, Nt.Flat.at()), ds, fs, xs, a, (fine, (core, rest)), top, full, Nt.Mem.put(ws, m, top), Sp.Wd.place(from), Sp.Wd.place(to), hp, full, end1, next, h, new, old, pg1, Re.engine.later(g, h, gr, ok), much.later(g, h, k, gr, much), fn,
            Wr.old.aged(from, to, old, Rt.Layout.old(y), top, fo), ho, le, Re.bound.later(y, lq, g, h, full, gr, b), Ga.rooted.later(y, lq, Nat.sub(hp, Rt.Layout.start(y)), top, full, end, end1, rt, up),
            roots.at(y, fine, m, new, old, ws, xs, holds, hp, top, fn, ho, from, to, fo),
            roots.flat(y, fine, m, ws, old, top, from, to, fo), (%Equal.sym(Nat, Hp.Eng.max(h), Hp.Eng.max(g), Re.max.later(g, h, gr)) : A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, _); flat), valid, K.le.refl(full))))
    case +r0 _ _ _ Inr{Tuple{h, Tuple{t, Tuple{run, Tuple{e, Tuple{gr, Tuple{no, why}}}}}}}:
      +n = Sp.Tree.count(xs)
      (Sp.End.full{t}, (passed(y, lq, m, r0, g, t, h, e, gr, no, why),
        +q => runs(q, 2n+k, Hp.Eng.max(g), Co.Collect(1n+q, n, ws, a, f, Hp.State.of(m, r0, g), fs), Nt.Res.ret{Nt.Status.memory(), t}, K.le.trans(2n+k, 4n+k, Sp.Steps(Hp.Eng.max(g)), L.le.up(2n, 2n+k), steps),
          one.call(q, 2n+k, y, fs, linked, n, few, ws, Hp.holds.count(xs, m, new, old, ws, holds), a, f, m, r0, g, t, St.later(q, 2n+k, Nt.Fn.rt{Rt.Rt.reserve()}, [Nt.Wd.num{n}], Hp.State.of(m, r0, g), fs, Nt.Wd.none{}, t, run)))))

# with a step for each word of the largest memory, and some more, a collection ends
def Steps.of(+g: Hp.Eng) -> Nat:
  8n+Nat.double(Nat.double(Nat.mul(Hp.Eng.max(g), Nt.Page.words())))

def steps.of(+g: Hp.Eng) -> Sp.Le(4n+Steps.of(g), Sp.Steps(Hp.Eng.max(g))):
  steps.most(Nat.double(Nat.double(Nat.mul(Hp.Eng.max(g), Nt.Page.words()))))

def much.of(+g: Hp.Eng) -> Ti.Much(g, Steps.of(g)):
  K.le.refl(Steps.of(g))

def ended(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +lq: Sp.Lim, +fs: List<&2, Nt.Fun>, +linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs), +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +ws: List<&2, Nt.Wd>, +xs: Sp.Tree, +a: Nat, +f: Nt.Fn, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +ds: List<&2, A.Blk>, +flat: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, Hp.Eng.max(g)),
  +few: Sp.Le(Sp.Tree.count(xs), Nu.n40()), +asks: Sp.Lim.asks(lq, xs, a), +small: Sp.Le(a, U32.to_nat(Sp.Ask.most())), +holds: Sp.Holds.all(xs, m, new, old, ws), +valid: Ke.Valid(xs, ds), +k: Nat, +ok: En.Engine(g), +much: Ti.Much(g, k), +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +fits: Sp.Lim.fits(y, lq, Hp.State.of(m, r, g), r), re: Rs.Reserved(y, lq, 2n+k, Sp.Tree.count(xs), m, r, g, new, old, fs)) -> Ended(y, lq, fs, m, r, g, ws, xs, a, f, ds):
  (+p, (+pre, +kept)) = re
  from.reserved(y, lq, fs, m, r, g, ws, xs, a, f, new, old, ds, flat, Mj.good.of(y, lq, fs, xs, a, fine, Cr.core(y, fs, linked), Cr.few.of(lq, Sp.Tree.count(xs), few), asks, Ft.wide.up(a, small)), linked, few, holds, valid, k, ok, much, steps, bound.of(y, lq, m, r, g, fits), grants.of(y, lq, m, r, g, fits), p, pre, kept)

# k is a variable here: Bend would count its words
def ended.any(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +lq: Sp.Lim, +fs: List<&2, Nt.Fun>, +linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs), +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +ws: List<&2, Nt.Wd>, +xs: Sp.Tree, +a: Nat, +f: Nt.Fn, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +ds: List<&2, A.Blk>, +flat: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, Hp.Eng.max(g)),
  +few: Sp.Le(Sp.Tree.count(xs), Nu.n40()), +asks: Sp.Lim.asks(lq, xs, a), +small: Sp.Le(a, U32.to_nat(Sp.Ask.most())), +holds: Sp.Holds.all(xs, m, new, old, ws), +valid: Ke.Valid(xs, ds), +ok: En.Engine(g),
  +pg: {Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +fit: Sp.Regs.fit(y, r, new, old), +fits: Sp.Lim.fits(y, lq, Hp.State.of(m, r, g), r),
  +k: Nat, +much: Ti.Much(g, k), +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g)))) -> Ended(y, lq, fs, m, r, g, ws, xs, a, f, ds):
  ended(y, fine, lq, fs, linked, m, r, g, ws, xs, a, f, new, old, ds, flat, few, asks, small, holds, valid, k, ok, much, steps, fits,
    Rs.reserve.run(k, y, fine, lq, fs, Cr.core(y, fs, linked), Sp.Tree.count(xs), Cr.few.of(lq, Sp.Tree.count(xs), few), m, r, g, new, old, pg, ok, Ti.enough.much(g, k, much), bound.of(y, lq, m, r, g, fits), fit, bounds.of(y, lq, m, r, g, fits)))

def ended.all(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +lq: Sp.Lim, +fs: List<&2, Nt.Fun>, +linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs), +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +ws: List<&2, Nt.Wd>, +xs: Sp.Tree, +a: Nat, +f: Nt.Fn, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +ds: List<&2, A.Blk>, +flat: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, Hp.Eng.max(g)),
  +few: Sp.Le(Sp.Tree.count(xs), Nu.n40()), +asks: Sp.Lim.asks(lq, xs, a), +small: Sp.Le(a, U32.to_nat(Sp.Ask.most())), +holds: Sp.Holds.all(xs, m, new, old, ws), +valid: Ke.Valid(xs, ds), +ok: En.Engine(g),
  +pg: {Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, +fit: Sp.Regs.fit(y, r, new, old), +fits: Sp.Lim.fits(y, lq, Hp.State.of(m, r, g), r)) -> Ended(y, lq, fs, m, r, g, ws, xs, a, f, ds):
  ended.any(y, fine, lq, fs, linked, m, r, g, ws, xs, a, f, new, old, ds, flat, few, asks, small, holds, valid, ok, pg, fit, fits, Steps.of(g), much.of(g), steps.of(g))

# the law, for registers gs and n words
def Law(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +n: Nat, +ws: List<&2, Nt.Wd>, +xs: Sp.Tree, +a: Nat, +f: Nt.Fn, +q: Sp.Lim, +ds: List<&2, A.Blk>) -> Type:
  Sigma<&1, &1, Sp.End, e => Sigma<&1, &1, Ke.End.is(y, e, xs, a, q, Nt.State{m, gs, pages, max, oks}, ds), u =>
    (@+p: Nat -> Sp.Runs(p, max, Co.Collect(1n+p, n, ws, a, f, Nt.State{m, gs, pages, max, oks}, fs), Sp.End.collected(e, p, f, fs)))>>

def law.of(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +fs: List<&2, Nt.Fun>, +linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs), +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +r: Sp.Regs, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>,
  heap: Sp.Heap(y, Nt.State{m, gs, pages, max, oks}, r, new, old), +ds: List<&2, A.Blk>, +flat: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, max), +n: Nat, +few: Sp.Le(n, Sp.Roots.most()), +ws: List<&2, Nt.Wd>, +len: {Nv.Wds.length(ws) == n : Nat}, +xs: Sp.Tree, +holds: Sp.Holds.all(xs, m, new, old, ws), +valid: Ke.Valid(xs, ds), +a: Nat, +small: Sp.Le(a, U32.to_nat(Sp.Ask.most())),
  +f: Nt.Fn, +q: Sp.Lim, +fits: Sp.Lim.fits(y, q, Nt.State{m, gs, pages, max, oks}, r), +asks: Sp.Lim.asks(q, xs, a)) -> Law(y, fs, m, gs, pages, max, oks, n, ws, xs, a, f, q, ds):
  (+e, (+fit, (+pg, (+le, most)))) = heap
  +g = {Hp.Eng{pages, max, oks} : Hp.Eng}
  +ec = Equal.trans(Nat, n, Nv.Wds.length(ws), Sp.Tree.count(xs), Equal.sym(Nat, Nv.Wds.length(ws), n, len), Hp.holds.count(xs, m, new, old, ws, holds))
  %Equal.sym(List<&2, Nt.Wd>, gs, Sp.Regs.words(r), e) : Law(y, fs, m, _, pages, max, oks, n, ws, xs, a, f, q, ds)
  %Equal.sym(Nat, n, Sp.Tree.count(xs), ec) : Law(y, fs, m, Sp.Regs.words(r), pages, max, oks, _, ws, xs, a, f, q, ds)
  ended.all(y, fine, q, fs, linked, m, r, g, ws, xs, a, f, new, old, ds, flat, (%ec : Sp.Le(_, Nu.n40()); few : Sp.Le(Sp.Tree.count(xs), Nu.n40())), asks, small, holds, valid, (le, Ft.upto.le(max, Sp.Pages.most(), most)), pg, fit, fits)

def Ke.collect(y, fine, fs, linked, s, r, new, old, heap, ds, flat, n, few, ws, all, xs, holds, valid, a, small, f, q, fits, asks):
  match s heap flat holds fits:
    case Nt.State{+m, +gs, +pages, +max, +oks} +h +fl +hs +ft:
      law.of(y, fine, fs, linked, m, gs, pages, max, oks, r, new, old, h, ds, fl, n, few, ws, all, xs, hs, valid, a, small, f, q, ft, asks)
