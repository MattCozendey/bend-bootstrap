# collector: the law collect
# ==========================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Select/impl.bend as Sl
import ../impl.bend as Rt
import ./gc_spec.bend as Sp
import ./gc_heap.bend as Hp
import ../../../Shared/proofs/lin.bend as L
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

# Steps
# -----

# the runs of a law, from those with a large number of steps
def runs(+p: Nat, +k: Nat, +max: Nat, +r: Nt.Res, +e: Nt.Res, +le: Sp.Le(k, Sp.Steps(max)), h: St.Later(p, k, r, e)) -> Sp.Runs(p, max, r, e):
  match h:
    case Inl{_}:
      h
    case Inr{(x, lt)}:
      Inr{(x, K.lt.le.lt(p, k, Sp.Steps(max), lt, le))}

# Bounds
# ------

def bound.of(+y: Rt.Layout, lq: Sp.Lim, +m: List<&2, Nt.Wd>, r: Sp.Regs, +g: Hp.Eng, fits: Sp.Lim.fits(y, lq, Hp.State.of(m, r, g), r)) -> Re.Bound(y, lq, g, Rs.Regs.full(r)):
  match lq r fits:
    case Sp.Lim.none{} _ _:
      Unit{}
    case Sp.Lim.most{+l, _} Sp.Regs{_, _, _, _, _, _, _, _} Tuple{Tuple{e, need}, Tuple{f, _}}:
      (e, (f, (Fe.half.le(Nat.add(40n, l)), need)))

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

# there is no more memory: only for want of it
def passed(+y: Rt.Layout, lq: Sp.Lim, +m: List<&2, Nt.Wd>, +r: Sp.Regs, g: Hp.Eng, t: Nt.State, +h: Hp.Eng, e: {Rs.State.eng(t) == h : Hp.Eng}, gr: En.Grown(g, h), no: {Hp.Lim.is_none(lq) == True{} : Bool}, why: En.Stopped(y, g, h)) -> Sp.Lim.passed(y, lq, Hp.State.of(m, r, g), t):
  match lq g t e gr no why:
    case Sp.Lim.most{_, _} Hp.Eng{_, _, _} Nt.State{_, _, _, _, _} _ _ no0 _:
      K.ff(Empty, no0)
    case Sp.Lim.none{} Hp.Eng{_, _, _} Nt.State{_, _, _, _, _} e0 gr0 _ Inl{_}:
      why
    case Sp.Lim.none{} Hp.Eng{+pages, +max, +oks} Nt.State{_, _, +pages2, +max2, +oks2} +e0 gr0 _ Inr{x}:
      Inr{K.le.lt(max2, Nat.add(Rt.Layout.grow(y), pages2), (+m2 = Equal.trans(Nat, max2, Hp.Eng.max(h), max, Equal.cong(Hp.Eng, Nat, g2 => Hp.Eng.max(g2), Hp.Eng{pages2, max2, oks2}, h, e0), Re.max.later(Hp.Eng{pages, max, oks}, h, gr0)); %Equal.sym(Nat, max2, max, m2) : Sp.Le(1n+_, Nat.add(Rt.Layout.grow(y), pages2)); %Equal.sym(Nat, pages2, Hp.Eng.pages(h), Equal.cong(Hp.Eng, Nat, g2 => Hp.Eng.pages(g2), Hp.Eng{pages2, max2, oks2}, h, e0)) : Sp.Le(1n+max, Nat.add(Rt.Layout.grow(y), _)); x))}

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

# both calls end; res is what comes then
def two.calls(+p: Nat, +k1: Nat, +k2: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs), +n: Nat, +few: Sp.Le(n, 40n), +ws: List<&2, Nt.Wd>, +len: {List.length(&2, Nt.Wd, ws) == n : Nat}, +a: Nat, +f: Nt.Fn, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng,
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
  Sp.And(Sp.Funs.in(Rt.Runtime.funs.of(y), fs), Sp.And(Sp.Le(Sp.Tree.count(xs), 40n), Sp.And({List.length(&2, Nt.Wd, ws) == Sp.Tree.count(xs) : Nat}, Sp.And({end == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat},
    Sp.And(Sp.Le(Nat.add(Sp.Tree.count(xs), at), end), Sp.And(Sp.Le(2n, at), Sp.And({Rs.Reserve(2n+k, Sp.Tree.count(xs), m, r, g, fs) == Nt.Res.ret{Nt.Wd.adr{at}, Hp.State.of(m, r1, h)} : Nt.Res}, Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))))))))))

def kept.count(-f: Nt.Wd, -max: Nat, +ds: List<&2, A.Blk>, +xs: Sp.Tree, +ys: Sp.Tree, h: Ke.Flat.kept(f, max, ds, xs, ys)) -> {Sp.Tree.count(ys) == Sp.Tree.count(xs) : Nat}:
  (+es, (_, s)) = h
  Gw.sims.count(xs, ys, ds, es, s)

# the roots hold their trees where Rt.collect puts them
def roots.at(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +m: List<&2, Nt.Wd>, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +ws: List<&2, Nt.Wd>, +xs: Sp.Tree, +holds: Sp.Holds.all(xs, m, new, old, ws), +hp: Nat, +top: Nat,
  +fn: Sp.Spots.fit(new, Rt.Layout.start(y), hp), +ho: Sp.Le(hp, Rt.Layout.old(y)), +from: Nt.Wd, +to: Nt.Wd, +fo: Sp.Regs.aged(from, to, old, Rt.Layout.old(y), top)) -> Sp.Holds.list(xs, Nt.Mem.put(ws, m, top), new, old, top):
  +ot = Wr.old.le(from, to, old, Rt.Layout.old(y), top, fo)
  +four = K.le.trans(4n, Rt.Layout.start(y), top, Mj.fine.start(y, fine), K.le.trans(Rt.Layout.start(y), Rt.Layout.old(y), top, K.le.add(Rt.Layout.start(y), Rt.Layout.nursery(y)), ot))
  +n = List.length(&2, Nt.Wd, ws)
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

def much.later(+g: Hp.Eng, +h: Hp.Eng, +k: Nat, +gr: En.Grown(g, h), +much: Ti.Much(g, k)) -> Ti.Much(h, k):
  %Equal.sym(Nat, Hp.Eng.max(h), Hp.Eng.max(g), Re.max.later(g, h, gr)) : Sp.Le(8n+Nat.double(Nat.double(Nat.mul(_, Nt.Page.words()))), k)
  much

def from.reserved(+y: Rt.Layout, +lq: Sp.Lim, +fs: List<&2, Nt.Fun>, +m: List<&2, Nt.Wd>, r: Sp.Regs, +g: Hp.Eng, +ws: List<&2, Nt.Wd>, +xs: Sp.Tree, +a: Nat, +f: Nt.Fn, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +ds: List<&2, A.Blk>, +flat: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, Hp.Eng.max(g)), +good: Mj.Good(y, lq, fs, xs, a),
  +holds: Sp.Holds.all(xs, m, new, old, ws), +valid: Ke.Valid(xs, ds), +k: Nat, +ok: En.Engine(g), +much: Ti.Much(g, k), +steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))), +b: Re.Bound(y, lq, g, Rs.Regs.full(r)), +grants: Sp.Lim.grants(y, lq, Hp.Eng.max(g), Hp.Eng.oks(g)),
  p: Rs.Pre, +pre: Rs.Pre.is(y, lq, new, old, Rs.Regs.from(r), Rs.Regs.to(r), Rs.Regs.full(r), Sp.Regs.end(r), p), +kept: Rs.Kept(y, lq, p, Sp.Tree.count(xs), m, r, g, Rs.Reserve(2n+k, Sp.Tree.count(xs), m, r, g, fs))) -> Ended(y, lq, fs, m, r, g, ws, xs, a, f, ds):
  match r good p pre kept:
    case Sp.Regs{+hp0, +lim0, +from, +to, +top0, +full, +end, +next} Tuple{fine, Tuple{linked, Tuple{few, rest}}} Rs.Pre{+hp, +top} Tuple{fn, Tuple{ho, Tuple{fo, Tuple{_, rt}}}} Inl{Tuple{+h, Tuple{+end1, Tuple{run, Tuple{pg1, Tuple{+gr, Tuple{up, le}}}}}}}:
      +n = Sp.Tree.count(xs)
      +r0 = {r : Sp.Regs}
      +r1 = {Sp.Regs{hp, Rt.Layout.lim(y), from, to, Nat.add(n, top), full, end1, next} : Sp.Regs}
      +nt = K.le.trans(Nat.add(n, top), Ga.Gather.arg(y, hp, n, top), end1, L.le.up(Nat.sub(hp, Rt.Layout.start(y)), Nat.add(n, top)), le)
      {\{Tuple: +e3 => \{Tuple: +fl => \{Tuple: +ys => \{Tuple: run4 => \{Tuple: got => kp => (+kp0 = {kp : Ke.Flat.kept(fl, Hp.Eng.max(h), ds, xs, ys)}; {\{Tuple: linked2 => \{Tuple: few2 => \{Tuple: len => \{Tuple: pg => \{Tuple: fit => \{Tuple: two => \{Tuple: res1 => steps2 => \{Rm.Got.goes: +b2 => +m2 => +rg => +h2 => +cs => +run2 => \{Tuple: fm => \{Tuple: f1 => \{Tuple: f2 => \{Tuple: f3 => \{Tuple: f4 => \{Tuple: f5 => \{Tuple: f6 => \{Tuple: f7 => \{Tuple: +f8 => _ => (+n2 = Sp.Tree.count(xs); +vs = Hp.Mem.words(n2, m2, b2); +t2 = Hp.State.of(m2, rg, h2); (Sp.End.goes{vs, t2, rg, Nil{}, cs}, ((ys, (({==}, (f1, (f2, En.engine.heap(h2, f3)))), ((%kept.count(fl, Hp.Eng.max(h), ds, xs, ys, kp0) : Sp.Holds.all(ys, m2, Nil{}, cs, Hp.Mem.words(_, m2, b2)); Hp.words.hold(ys, m2, Nil{}, cs, b2, f5)), (f6, (Re.max.later(g, h2, f4), ((%Equal.sym(Nt.Wd, Nt.Mem.get(m2, Nt.Flat.at()), fl, fm) : Ke.Flat.kept(_, Hp.Eng.max(g), ds, xs, ys); (%Re.max.later(g, h, gr) : Ke.Flat.kept(fl, _, ds, xs, ys); kp0)), (grants.later(y, lq, g, h2, f4, grants), f7))))))), +p2 => runs(p2, 4n+k, Hp.Eng.max(g), Co.Collect(1n+p2, n2, ws, a, f, Hp.State.of(m, r0, g), fs), Sp.Wd.run(p2, Nt.Wd.hdr{0n, f}, vs, t2, fs), steps2, two.calls(p2, 2n+k, 4n+k, y, fs, linked2, n2, few2, ws, len, a, f, m, r0, g, L.le.up(2n, 2n+k), top, r1, h, end1, pg, fit, two, Nt.Wd.adr{b2}, t2, Sp.Wd.run(p2, Nt.Wd.hdr{0n, f}, vs, t2, fs), St.later(p2, 2n+k, Nt.Fn.rt{Rt.Rt.reserve()}, [Nt.Wd.num{n2}], Hp.State.of(m, r0, g), fs, Nt.Wd.adr{top}, Hp.State.of(m, r1, h), res1), St.later(p2, 4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Co.Gather.words(top, n2, a, Rs.Regs.full(r1)), Hp.State.of(Nt.Mem.put(ws, m, top), r1, h), fs, Nt.Wd.adr{b2}, t2, run2), x2 => Co.second.goes(p2, n2, ws, len, a, f, top, Nt.Mem.put(ws, m, top), r1, h, fs, b2, m2, rg, h2, Sp.Regs.end(rg), f2, (%kept.count(fl, Hp.Eng.max(h), ds, xs, ys, kp0) : Sp.Le(Nat.add(_, b2), Sp.Regs.end(rg)); f8), x2)))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{Rm.Got.full: +m2 => +rg => +h2 => +run2 => \{Tuple: gr2 => \{Tuple: no2 => why2 => (+n2 = Sp.Tree.count(xs); +t2 = Hp.State.of(m2, rg, h2); (Sp.End.full{t2}, (passed(y, lq, m, r0, g, t2, h2, Rs.eng.of(m2, rg, h2), gr2, no2, why2), +p2 => runs(p2, 4n+k, Hp.Eng.max(g), Co.Collect(1n+p2, n2, ws, a, f, Hp.State.of(m, r0, g), fs), Nt.Res.ret{Nt.Status.memory(), t2}, steps2, two.calls(p2, 2n+k, 4n+k, y, fs, linked2, n2, few2, ws, len, a, f, m, r0, g, L.le.up(2n, 2n+k), top, r1, h, end1, pg, fit, two, Nt.Wd.none{}, t2, Nt.Res.ret{Nt.Status.memory(), t2}, St.later(p2, 2n+k, Nt.Fn.rt{Rt.Rt.reserve()}, [Nt.Wd.num{n2}], Hp.State.of(m, r0, g), fs, Nt.Wd.adr{top}, Hp.State.of(m, r1, h), res1), St.later(p2, 4n+k, Nt.Fn.rt{Rt.Rt.tidy()}, Co.Gather.words(top, n2, a, Rs.Regs.full(r1)), Hp.State.of(Nt.Mem.put(ws, m, top), r1, h), fs, Nt.Wd.none{}, t2, run2), x2 => Co.second.none(p2, n2, ws, len, a, f, top, Nt.Mem.put(ws, m, top), r1, h, fs, t2, x2)))))); \{}}; \{}}; \{}}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @+first2: First(y, fs, ws, xs, a, m, r0, g, k, top, r1, h, end1) -> @e2: Rm.Got -> @+run3: {Co.Gather(4n+k, top, Sp.Tree.count(xs), a, Nt.Mem.put(ws, m, top), r1, h, fs) == Rm.Got.res(e2) : Nt.Res} -> @+got2: Rm.Got.is(y, lq, fl, False{}, g, ys, a, e2) -> Ended(y, lq, fs, m, r0, g, ws, xs, a, f, ds)}((linked, (few, (Hp.holds.count(xs, m, new, old, ws, holds), (pg1, (nt, (roots.two(y, fine, old, top, from, to, fo), (run, steps))))))), e3, run4, Rm.got.back(y, lq, fl, False{}, g, h, ys, a, e3, gr, got))); \{}}; \{}}; \{}}; \{}}; \{}} : @ga2: Ti.Tidied(y, 4n+k, lq, ds, h, xs, a, top, Rs.Regs.full(r1), Nt.Mem.put(ws, m, top), r1, fs) -> Ended(y, lq, fs, m, r0, g, ws, xs, a, f, ds)}({\{Tuple: e1 => \{Tuple: e22 => _ => (%Equal.sym(Nt.Wd, from, Nt.Wd.adr{Sp.Wd.place(from)}, e1) : Ti.Tidied(y, 4n+k, lq, ds, h, xs, a, top, full, Nt.Mem.put(ws, m, top), Sp.Regs{hp, Rt.Layout.lim(y), _, to, Nat.add(n, top), full, end1, next}, fs); %Equal.sym(Nt.Wd, to, Nt.Wd.adr{Sp.Wd.place(to)}, e22) : Ti.Tidied(y, 4n+k, lq, ds, h, xs, a, top, full, Nt.Mem.put(ws, m, top), Sp.Regs{hp, Rt.Layout.lim(y), Nt.Wd.adr{Sp.Wd.place(from)}, _, Nat.add(n, top), full, end1, next}, fs); Ti.tidy.run(k, y, lq, Nt.Mem.get(m, Nt.Flat.at()), ds, fs, xs, a, (fine, (linked, (few, rest))), top, full, Nt.Mem.put(ws, m, top), Sp.Wd.place(from), Sp.Wd.place(to), hp, full, end1, next, h, new, old, pg1, Re.engine.later(g, h, gr, ok), much.later(g, h, k, gr, much), fn, Wr.old.aged(from, to, old, Rt.Layout.old(y), top, fo), ho, le, Re.bound.later(y, lq, g, h, full, gr, b), Ga.rooted.later(y, lq, Nat.sub(hp, Rt.Layout.start(y)), top, full, end, end1, rt, up), roots.at(y, fine, m, new, old, ws, xs, holds, hp, top, fn, ho, from, to, fo), roots.flat(y, fine, m, ws, old, top, from, to, fo), (%Equal.sym(Nat, Hp.Eng.max(h), Hp.Eng.max(g), Re.max.later(g, h, gr)) : A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, _); flat), valid, K.le.refl(full))); \{}}; \{}} : @fo2: Sp.Regs.aged(from, to, old, Rt.Layout.old(y), top) -> Ti.Tidied(y, 4n+k, lq, ds, h, xs, a, top, full, Nt.Mem.put(ws, m, top), Sp.Regs{hp, Rt.Layout.lim(y), from, to, Nat.add(n, top), full, end1, next}, fs)}(fo))
    case +r0 Tuple{_, Tuple{linked, Tuple{few, _}}} _ _ Inr{Tuple{h, Tuple{+t, Tuple{run, Tuple{e, Tuple{gr, Tuple{no, why}}}}}}}:
      +n = Sp.Tree.count(xs)
      (Sp.End.full{t}, (passed(y, lq, m, r0, g, t, h, e, gr, no, why),
        +q => runs(q, 2n+k, Hp.Eng.max(g), Co.Collect(1n+q, n, ws, a, f, Hp.State.of(m, r0, g), fs), Nt.Res.ret{Nt.Status.memory(), t}, K.le.trans(2n+k, 4n+k, Sp.Steps(Hp.Eng.max(g)), L.le.up(2n, 2n+k), steps),
          (+s = Hp.State.of(m, r0, g); +c = Nt.Ins.run(1n+q, Co.Code.all(n), Co.Ls(ws, a, f, []), s, fs); +e0 = Co.collect.code(1n+q, y, fs, linked, n, few, ws, Hp.holds.count(xs, m, new, old, ws, holds), a, f, s); one.of(q, 2n+k, Co.Collect(1n+q, n, ws, a, f, s, fs), c, Rs.Reserve(q, n, m, r0, g, fs), Nt.Res.ret{Nt.Wd.none{}, t}, Nt.Res.ret{Nt.Status.memory(), t}, e0, St.later(q, 2n+k, Nt.Fn.rt{Rt.Rt.reserve()}, [Nt.Wd.num{n}], Hp.State.of(m, r0, g), fs, Nt.Wd.none{}, t, run), x => Co.first.none(q, n, ws, Hp.holds.count(xs, m, new, old, ws, holds), a, f, m, r0, g, fs, t, x), x => Co.first.more(q, n, ws, a, f, m, r0, g, fs, x))))))

# with a step for each word of the largest memory, and some more, a collection ends
def Steps.of(+g: Hp.Eng) -> Nat:
  8n+Nat.double(Nat.double(Nat.mul(Hp.Eng.max(g), Nt.Page.words())))

def steps.of(+g: Hp.Eng) -> Sp.Le(4n+Steps.of(g), Sp.Steps(Hp.Eng.max(g))):
  L.le([Nat.double(Nat.double(Nat.mul(Hp.Eng.max(g), Nt.Page.words())))], Nil{}, L.P{L.C{12n}, L.V{0n}}, L.P{L.C{64n}, L.V{0n}}, {==})

def much.of(+g: Hp.Eng) -> Ti.Much(g, Steps.of(g)):
  K.le.refl(Steps.of(g))

# the law, for registers gs and n words
def Law(+y: Rt.Layout, +fs: List<&2, Nt.Fun>, +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +n: Nat, +ws: List<&2, Nt.Wd>, +xs: Sp.Tree, +a: Nat, +f: Nt.Fn, +q: Sp.Lim, +ds: List<&2, A.Blk>) -> Type:
  Sigma<&1, &1, Sp.End, e => Sigma<&1, &1, Ke.End.is(y, e, xs, a, q, Nt.State{m, gs, pages, max, oks}, ds), u =>
    (@+p: Nat -> Sp.Runs(p, max, Co.Collect(1n+p, n, ws, a, f, Nt.State{m, gs, pages, max, oks}, fs), Sp.End.collected(e, p, f, fs)))>>

def law.of(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +fs: List<&2, Nt.Fun>, +linked: Sp.Funs.in(Rt.Runtime.funs.of(y), fs), +m: List<&2, Nt.Wd>, +gs: List<&2, Nt.Wd>, +pages: Nat, +max: Nat, +oks: List<&2, Bool>, +r: Sp.Regs, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>,
  heap: Sp.Heap(y, Nt.State{m, gs, pages, max, oks}, r, new, old), +ds: List<&2, A.Blk>, +flat: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, max), +n: Nat, +few: Sp.Le(n, Sp.Roots.most()), +ws: List<&2, Nt.Wd>, +len: {List.length(&2, Nt.Wd, ws) == n : Nat}, +xs: Sp.Tree, +holds: Sp.Holds.all(xs, m, new, old, ws), +valid: Ke.Valid(xs, ds), +a: Nat, +small: Sp.Le(a, U32.to_nat(Sp.Ask.most())),
  +f: Nt.Fn, +q: Sp.Lim, +fits: Sp.Lim.fits(y, q, Nt.State{m, gs, pages, max, oks}, r), +asks: Sp.Lim.asks(q, xs, a)) -> Law(y, fs, m, gs, pages, max, oks, n, ws, xs, a, f, q, ds):
  (+e, (+fit, (+pg, (+le, +most)))) = heap
  +g = {Hp.Eng{pages, max, oks} : Hp.Eng}
  +ec = Equal.trans(Nat, n, List.length(&2, Nt.Wd, ws), Sp.Tree.count(xs), Equal.sym(Nat, List.length(&2, Nt.Wd, ws), n, len), Hp.holds.count(xs, m, new, old, ws, holds))
  %Equal.sym(List<&2, Nt.Wd>, gs, Sp.Regs.words(r), e) : Law(y, fs, m, _, pages, max, oks, n, ws, xs, a, f, q, ds)
  %Equal.sym(Nat, n, Sp.Tree.count(xs), ec) : Law(y, fs, m, Sp.Regs.words(r), pages, max, oks, _, ws, xs, a, f, q, ds)
  {\{Tuple: +p => \{Tuple: +pre => +kept => from.reserved(y, q, fs, m, r, g, ws, xs, a, f, new, old, ds, flat, Mj.good.of(y, q, fs, xs, a, fine, linked, (%ec : Sp.Le(_, 40n); few : Sp.Le(Sp.Tree.count(xs), 40n)), asks, small), holds, valid, Steps.of(g), (le, Ft.upto.le(max, Sp.Pages.most(), most)), much.of(g), steps.of(g), bound.of(y, q, m, r, g, fits), grants.of(y, q, m, r, g, fits), p, pre, kept); \{}}; \{}} : @re2: Rs.Reserved(y, q, 2n+Steps.of(g), Sp.Tree.count(xs), m, r, g, new, old, fs) -> Ended(y, q, fs, m, r, g, ws, xs, a, f, ds)}(Rs.reserve.run(Steps.of(g), y, fine, q, fs, linked, Sp.Tree.count(xs), (%ec : Sp.Le(_, 40n); few : Sp.Le(Sp.Tree.count(xs), 40n)), m, r, g, new, old, pg, (le, Ft.upto.le(max, Sp.Pages.most(), most)), Ti.enough.much(g, Steps.of(g), much.of(g)), bound.of(y, q, m, r, g, fits), fit, bounds.of(y, q, m, r, g, fits)))

def Ke.collect(y, fine, fs, linked, s, r, new, old, heap, ds, flat, n, few, ws, all, xs, holds, valid, a, small, f, q, fits, asks):
  match s heap flat holds fits:
    case Nt.State{+m, +gs, +pages, +max, +oks} +h +fl +hs +ft:
      law.of(y, fine, fs, linked, m, gs, pages, max, oks, r, new, old, h, ds, fl, n, few, ws, all, xs, hs, valid, a, small, f, q, ft, asks)
