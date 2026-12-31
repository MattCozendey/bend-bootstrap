# Rt.alloc in a lane whose memory may grow
# ========================================
#
# LEMMA allocs: after it and the bytes of the host the lane is as law begins of own_turn_spec.bend asks (Input.is of deep.bend), and the lane stays a lane of last.bend; or there is no more memory. From alloc of
# ../../../Runtime/proofs/lane_alloc.bend, whose run has the registers us of the lane behind the first eight.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../Native/impl.bend as Nt
import ../../../Runtime/impl.bend as Rt
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Runtime/proofs/gc_lin.bend as L
import ../../../Runtime/proofs/gc_ensure.bend as En
import ../../../Runtime/proofs/gc_reach.bend as Re
import ../../../Runtime/proofs/gc_kept.bend as Ke
import ../../../Runtime/proofs/gc_sim.bend as Sm
import ../../../Runtime/proofs/arr_spec.bend as A
import ../../../Runtime/proofs/arr_hold.bend as Ah
import ../../../Runtime/proofs/arr_kept.bend as Ak
import ../../../Runtime/proofs/lane_regs.bend as R
import ../../../Runtime/proofs/lane_shown.bend as Shw
import ../../../Runtime/proofs/lane_room.bend as Lm
import ../../../Runtime/proofs/lane_reserve.bend as Rv
import ../../../Runtime/proofs/lane_whole.bend as W
import ../../../Runtime/proofs/lane_gather.bend as G
import ../../../Runtime/proofs/lane_collect.bend as Lc
import ../../../Runtime/proofs/lane_heap.bend as Lh
import ../../../Runtime/proofs/lane_bytes.bend as Lb
import ../../../Runtime/proofs/lane_alloc.bend as La
import ../../../Runtime/proofs/own_heap.bend as Ow
import ./deep.bend as Dp
import ./last.bend as Ls
import ../../../Runtime/proofs/gc_collect.bend as Gl
import ../../../Runtime/proofs/lane_own.bend as Lo
import ./frame.bend as Fm
import ../turn_free.bend as Fr
import ../turn_spec.bend as Ts
import ../../../Runtime/proofs/lane_marked_own.bend as Mw

def Words() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

def Turned(+a: Nat, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +old: Spots()) -> Hp.Turned:
  Hp.Turned.goes{[Nt.Wd.adr{a}], m, r, g, Nil{}, old}

def Goes(+lq: Gc.Lim, +l: Ls.Lane(), +y: Rt.Layout, +max: Nat, +us: Words(), +g0: Hp.Eng, +x: Gc.Tree, +bs: List<&2, Word(8n)>, +a: Nat, +t: Nt.State, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +old: Spots()) -> Data:
  Gc.And({Nt.State.write(t, a, bs) == Some{Lm.St(m, r, g, us)} : Maybe<&2, Nt.State>}, Gc.And(Dp.Input.is(Ls.at(l, r, Hp.Eng.pages(g)), y, lq, max, x, bs, a, Turned(a, m, r, g, old)), Gc.And(Ls.Live(l, y, lq, max, r, g, Nil{}, old), Gc.And(En.Grown(g0, g), Gc.Lim.bounds(y, lq, r)))))

def End.is(+lq: Gc.Lim, +l: Ls.Lane(), +y: Rt.Layout, +max: Nat, +us: Words(), +g0: Hp.Eng, +x: Gc.Tree, +bs: List<&2, Word(8n)>, e: La.End) -> Data:
  match e:
    case La.End.goes{+a, +t, +m, +r, +g, +old}:
      Goes(lq, l, y, max, us, g0, x, bs, a, t, m, r, g, old)
    case La.End.full{_}:
      {Hp.Lim.is_none(lq) == True{} : Bool}

def Allocs(+lq: Gc.Lim, +l: Ls.Lane(), +y: Rt.Layout, +max: Nat, +us: Words(), +fs: List<&2, Nt.Fun>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +x: Gc.Tree, +bs: List<&2, Word(8n)>) -> Type:
  Sigma<&1, &1, La.End, e => Sigma<&1, &1, End.is(lq, l, y, max, us, g, x, bs, e), u => (@+p: Nat -> Gc.Runs(p, max, Lb.Alloc(1n+p, La.Len(bs), Lm.St(m, r, g, us), fs), La.End.res(e)))>>

# The end
# -------

def far.less(vs: Spots(), +lo: Nat, +hi: Nat, +at: Nat, +ens: Nat, +end: Nat, +le: Gc.Le(end, ens), h: Sm.Spots.far(vs, lo, hi, at, ens)) -> Sm.Spots.far(vs, lo, hi, at, end):
  match vs h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +k}, rest} Tuple{o, Tuple{Inl{e}, t}}:
      (o, (Inl{e}, far.less(rest, lo, hi, at, ens, end, le, t)))
    case Con{Gc.Spot{+a, +k}, rest} Tuple{o, Tuple{Inr{Tuple{s, Tuple{e, f}}}, t}}:
      (o, (Inr{(s, (K.le.trans(end, ens, a, le, e), f))}, far.less(rest, lo, hi, at, ens, end, le, t)))

def apart.less(+y: Rt.Layout, +q: R.Places, +vs: Spots(), +ens: Nat, +end: Nat, +le: Gc.Le(end, ens), h: Gc.And(Lh.Apart(y, q, vs, ens), Shw.High(vs))) -> Gc.And(Lh.Apart(y, q, vs, end), Shw.High(vs)):
  ((a, (b, (c, f))), i) = h
  ((a, (b, (c, far.less(vs, Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q), ens, end, le, f)))), i)

def at.self(r: Gc.Regs) -> {r == Hp.Regs.at(r, Gc.Regs.hp(r)) : Gc.Regs}:
  match r:
    case Gc.Regs{_, _, _, _, _, _, _, _}:
      {==}

# LEMMA: a lane with other registers and other cells, whose memory may have grown, is still a lane
def live.later(+lq: Gc.Lim, +l: Ls.Lane(), +y: Rt.Layout, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +live: Ls.Live(l, y, lq, max, r, g, new, old), +r2: Gc.Regs, +h: Hp.Eng, +new2: Spots(), +old2: Spots(), +fit: Lc.Fits(y, Ls.q(l), r2, new2, old2), +pg: {Gc.Regs.end(r2) == Nat.mul(Hp.Eng.pages(h), Nt.Page.words()) : Nat}, +en: En.Engine(h), +gr: En.Grown(g, h), +bn: Gc.Lim.bounds(y, lq, r2)) ->
  Ls.Live(l, y, lq, max, r2, h, new2, old2):
  +mx = {Equal.trans(Nat, Hp.Eng.max(h), Hp.Eng.max(g), max, Ls.grown.max(g, h, gr), Ow.max.eq(Ls.at(l, r, Hp.Eng.pages(g)), y, lq, max, r, g, new, old, Ls.block(l, y, lq, max, r, g, new, old, live))) : {Hp.Eng.max(h) == max : Nat}}
  +wi = {Ls.within(l, y, lq, max, r, g, new, old, live) : Gc.Le(Nat.mul(max, Nt.Page.words()), Ls.ens(l))}
  ((fit,
    (((Ls.lane.apart(l, y, lq, max, r, g, new, old, live), ((%Equal.sym(Nat, Gc.Regs.end(r2), Nat.mul(Hp.Eng.pages(h), Nt.Page.words()), pg) : Gc.Le(_, Ls.ens(l)); K.le.trans(Nat.mul(Hp.Eng.pages(h), Nt.Page.words()), Nat.mul(max, Nt.Page.words()), Ls.ens(l), Ls.end.top(y, lq, max, h, mx, en), wi)),
        (%Equal.sym(Nat, Gc.Regs.end(r2), Nat.mul(Hp.Eng.pages(h), Nt.Page.words()), pg) : Gc.Le(_, Ow.Top(h)); K.le.refl(Ow.Top(h))))),
      (Ls.shown.up(l, g, h, Ls.grown.pages(g, h, gr), Ls.lane.shown(l, y, lq, max, r, g, new, old, live)), (Ow.reach.of(h, en), (at.self(r2), mx)))), (Ls.lane.other(l, y, lq, max, r, g, new, old, live), {==}))),
    (pg, (en, (wi, (Gl.grants.later(y, lq, g, h, gr, Ls.granted(l, y, lq, max, r, g, new, old, live)), (K.le.trans(Rt.Layout.pages(y), Hp.Eng.pages(g), Hp.Eng.pages(h), Ls.firsts(l, y, lq, max, r, g, new, old, live), Ls.grown.pages(g, h, gr)), bn))))))

def stays(-l: Ls.Lane(), -m: Words(), -max: Nat, h: Ow.Flats(Ls.own(l), m, max)) -> Gc.And(Shw.Stays(Ls.ks(l), Ls.Rec.m0(Ls.rec(l)), m), Shw.Stays(Ls.ts(l), Ls.Rec.m0(Ls.rec(l)), m)):
  (_, s) = h
  s

def join(+l: Ls.Lane(), +m: Words(), +n: Words(), +max: Nat, f: Ah.Flats(n, max), a: Gc.And(Shw.Stays(Ls.ks(l), Ls.Rec.m0(Ls.rec(l)), m), Shw.Stays(Ls.ts(l), Ls.Rec.m0(Ls.rec(l)), m)), b: Gc.And(Shw.Stays(Ls.ks(l), m, n), Shw.Stays(Ls.ts(l), m, n))) -> Ow.Flats(Ls.own(l), n, max):
  (a1, a2) = a
  (b1, b2) = b
  (f, (Lm.stays.trans(Ls.ks(l), Ls.Rec.m0(Ls.rec(l)), m, n, a1, b1), Lm.stays.trans(Ls.ts(l), Ls.Rec.m0(Ls.rec(l)), m, n, a2, b2)))

# the tree x of Reg.next, which has the arrays of the memory in it
def holds.of(+max: Nat, +most: Gc.Le(max, U32.to_nat(Gc.Pages.most())), +f: Nt.Wd, +ds: List<&2, A.Blk>, +x: Gc.Tree, +y: Gc.Tree, +z: Gc.Tree, +pure: Ak.Pure(x), +flat: A.Flat.is(f, ds, max), +rep: A.Rep(ds, x, y), +ks: Spots(), +m: Words(), +old: Spots(), +w: Nt.Wd, s: Shw.Sees.at(z, m, Nil{}, old, ks, Gc.At.word{w}),
  h: Ke.Flat.kept(Nt.Mem.get(m, Nt.Flat.at()), max, ds, y, z)) -> Gc.And(Gc.Alt(Shw.Sees.at(x, m, Nil{}, old, ks, Gc.At.word{w}), Hp.Ex(List<&2, A.Blk>, es => Gc.And(Ah.Dir.of(m, es), Hp.Ex(Gc.Tree, y2 => Gc.And(A.Rep(es, x, y2), Shw.Sees.at(y2, m, Nil{}, old, ks, Gc.At.word{w})))))), Ah.Flats(m, max)):
  (+es, (+fl, sims)) = h
  (Inr{(es, (Ah.dir.in(m, es, max, most, fl), (z, (Ah.kept.rep(max, most, f, ds, es, x, y, z, pure, flat, rep, sims), s))))}, (es, fl))

def goes.of(+lq: Gc.Lim, +l: Ls.Lane(), +y: Rt.Layout, +max: Nat, +us: Words(), +m0: Words(), +r0: Gc.Regs, +g0: Hp.Eng, +new0: Spots(), +old0: Spots(), +live: Ls.Live(l, y, lq, max, r0, g0, new0, old0), +em: {Hp.Eng.max(g0) == max : Nat}, +most: Gc.Le(max, U32.to_nat(Gc.Pages.most())), +flats: Ow.Flats(Ls.own(l), m0, max), +ds: List<&2, A.Blk>, +flat: A.Flat.is(Nt.Mem.get(m0, Nt.Flat.at()), ds, max),
  +x: Gc.Tree, +z: Gc.Tree, +pure: Ak.Pure(x), +no: Fr.Free(x), +rep: A.Rep(ds, x, z), +bs: List<&2, Word(8n)>, +a: Nat, +t: Nt.State, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +old: Spots(), h: La.Goes(lq, y, Ls.q(l), Ls.ks(l), Ls.ts(l), us, m0, g0, z, ds, bs, a, t, m, r, g, old)) -> Goes(lq, l, y, max, us, g0, x, bs, a, t, m, r, g, old):
  (wr, ((+fit, (+pg, (+en, (+gr, +bn)))), ((+z2, (sees, +kept)), ((words, (room, (low, four))), st)))) = h
  +k2 = {(%em : Ke.Flat.kept(Nt.Mem.get(m, Nt.Flat.at()), _, ds, z, z2); kept) : Ke.Flat.kept(Nt.Mem.get(m, Nt.Flat.at()), max, ds, z, z2)}
  +ho = {holds.of(max, most, Nt.Mem.get(m0, Nt.Flat.at()), ds, x, z, z2, pure, flat, rep, Ls.ks(l), m, old, Gc.Regs.next(r), sees, k2) : Gc.And(Lo.Holds(x, m, Nil{}, old, Ls.ks(l), Gc.Regs.next(r)), Ah.Flats(m, max))}
  +lv = {live.later(lq, l, y, max, r0, g0, new0, old0, live, r, g, Nil{}, old, fit, pg, en, gr, bn) : Ls.Live(l, y, lq, max, r, g, Nil{}, old)}
  (wr, ((Ls.block(l, y, lq, max, r, g, Nil{}, old, lv), (Fm.marked(x, m, Nil{}, old, Ls.ks(l), 0n, Ts.Turn.frame(), Gc.Regs.next(r), no, L.fst(Lo.Holds(x, m, Nil{}, old, Ls.ks(l), Gc.Regs.next(r)), Ah.Flats(m, max), ho)), ({==}, (words, (room, (low, (join(l, m0, m, max, L.snd(Lo.Holds(x, m, Nil{}, old, Ls.ks(l), Gc.Regs.next(r)), Ah.Flats(m, max), ho), stays(l, m0, max, flats), st), four))))))), (lv, (gr, bn))))

# The lemma
# ---------

# the program fs is that of a lane, whose places are those of the registers us; w is the place of the number of the watched frames
def Given(+lq: Gc.Lim, +l: Ls.Lane(), +y: Rt.Layout, +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +g: Hp.Eng) -> Data:
  Gc.And(Gc.Layout.fine(y), Gc.And(Rv.Wide(y), Gc.And(Gc.Funs.in(W.Funs(y), fs), Gc.And(Lc.Place(y, Ls.q(l), lq, Ls.ks(l), us, w, G.Most(g)), Gc.Le(Rt.Layout.pages(y), Hp.Eng.pages(g))))))

def ends(+lq: Gc.Lim, +l: Ls.Lane(), +y: Rt.Layout, +max: Nat, +us: Words(), +fs: List<&2, Nt.Fun>, +m0: Words(), +r0: Gc.Regs, +g0: Hp.Eng, +x: Gc.Tree, +z: Gc.Tree, +ds: List<&2, A.Blk>, +bs: List<&2, Word(8n)>, +em: {Hp.Eng.max(g0) == max : Nat},
  f: @+a: Nat -> @+t: Nt.State -> @+m: Words() -> @+r: Gc.Regs -> @+g: Hp.Eng -> @+old: Spots() -> La.Goes(lq, y, Ls.q(l), Ls.ks(l), Ls.ts(l), us, m0, g0, z, ds, bs, a, t, m, r, g, old) -> Goes(lq, l, y, max, us, g0, x, bs, a, t, m, r, g, old),
  e: La.End, h: La.End.is(lq, y, Ls.q(l), Ls.ks(l), Ls.ts(l), us, m0, g0, z, ds, bs, e), run: @+p: Nat -> Gc.Runs(p, Hp.Eng.max(g0), Lb.Alloc(1n+p, La.Len(bs), Lm.St(m0, r0, g0, us), fs), La.End.res(e))) -> Allocs(lq, l, y, max, us, fs, m0, r0, g0, x, bs):
  match e h:
    case La.End.goes{+a, +t, +m, +r, +g, +old} h0:
      (La.End.goes{a, t, m, r, g, old}, (f(a)(t)(m)(r)(g)(old)(h0), +p => (%em : Gc.Runs(p, _, Lb.Alloc(1n+p, La.Len(bs), Lm.St(m0, r0, g0, us), fs), Nt.Res.ret{Nt.Wd.adr{a}, t}); run(p))))
    case La.End.full{+t} +no:
      (La.End.full{t}, (no, +p => (%em : Gc.Runs(p, _, Lb.Alloc(1n+p, La.Len(bs), Lm.St(m0, r0, g0, us), fs), Nt.Res.ret{Nt.Wd.none{}, t}); run(p))))

def opened(+lq: Gc.Lim, +l: Ls.Lane(), +y: Rt.Layout, +max: Nat, +us: Words(), +fs: List<&2, Nt.Fun>, +m0: Words(), +r0: Gc.Regs, +g0: Hp.Eng, +x: Gc.Tree, +z: Gc.Tree, +ds: List<&2, A.Blk>, +bs: List<&2, Word(8n)>, +em: {Hp.Eng.max(g0) == max : Nat},
  f: @+a: Nat -> @+t: Nt.State -> @+m: Words() -> @+r: Gc.Regs -> @+g: Hp.Eng -> @+old: Spots() -> La.Goes(lq, y, Ls.q(l), Ls.ks(l), Ls.ts(l), us, m0, g0, z, ds, bs, a, t, m, r, g, old) -> Goes(lq, l, y, max, us, g0, x, bs, a, t, m, r, g, old),
  h: La.Allocs(lq, y, Ls.q(l), Ls.ks(l), Ls.ts(l), us, fs, m0, r0, g0, z, ds, bs)) -> Allocs(lq, l, y, max, us, fs, m0, r0, g0, x, bs):
  (+e, (i, run)) = h
  ends(lq, l, y, max, us, fs, m0, r0, g0, x, z, ds, bs, em, f, e, i, run)

def with.tree(+lq: Gc.Lim, +l: Ls.Lane(), +y: Rt.Layout, +max: Nat, +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), given: Given(lq, l, y, us, fs, w, g), +live: Ls.Live(l, y, lq, max, r, g, new, old), +em: {Hp.Eng.max(g) == max : Nat}, +most: Gc.Le(max, U32.to_nat(Gc.Pages.most())), +flats: Ow.Flats(Ls.own(l), m, max),
  +ds: List<&2, A.Blk>, +flat: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, max), +x: Gc.Tree, +z: Gc.Tree, +pure: Ak.Pure(x), +no: Fr.Free(x), +rep: A.Rep(ds, x, z), +sees: Shw.Sees.at(z, m, new, old, Ls.ks(l), Gc.At.word{Gc.Regs.next(r)}), +bs: List<&2, Word(8n)>, +ct: La.Counts(lq, y, r, g, new, old, Gc.Alloc.words(La.Len(bs)))) -> Allocs(lq, l, y, max, us, fs, m, r, g, x, bs):
  (fine, (wide, (linked, (place, sp)))) = given
  +ens = {(%Equal.sym(Nat, Hp.Eng.max(g), max, em) : Gc.Le(Nat.mul(_, Nt.Page.words()), Ls.ens(l)); Ls.within(l, y, lq, max, r, g, new, old, live)) : Gc.Le(G.Most(g), Ls.ens(l))}
  opened(lq, l, y, max, us, fs, m, r, g, x, z, ds, bs, em, +a => +t => +m2 => +r2 => +g2 => +old2 => h => goes.of(lq, l, y, max, us, m, r, g, new, old, live, em, most, flats, ds, flat, x, z, pure, no, rep, bs, a, t, m2, r2, g2, old2, h),
    La.alloc(lq, y, Ls.q(l), Ls.ks(l), Ls.ts(l), us, fs, w, m, r, g, new, old, z, ds, bs, (fine, (wide, (linked, (place, apart.less(y, Ls.q(l), Ls.ts(l), Ls.ens(l), G.Most(g), ens, Ls.lane.other(l, y, lq, max, r, g, new, old, live)))))),
    (Ls.lane.fits(l, y, lq, max, r, g, new, old, live), ((Ls.end.eq(l, y, lq, max, r, g, new, old, live), (Ls.engine(l, y, lq, max, r, g, new, old, live), sp)), (sees, ((%Equal.sym(Nat, Hp.Eng.max(g), max, em) : A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, _); flat), Ak.rep.valid(ds, x, z, pure, rep))))), ct))

def by.tree(+lq: Gc.Lim, +l: Ls.Lane(), +y: Rt.Layout, +max: Nat, +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +given: Given(lq, l, y, us, fs, w, g), +live: Ls.Live(l, y, lq, max, r, g, new, old), +em: {Hp.Eng.max(g) == max : Nat}, +most: Gc.Le(max, U32.to_nat(Gc.Pages.most())), +flats: Ow.Flats(Ls.own(l), m, max),
  fl: Ah.Flats(m, max), +x: Gc.Tree, +pure: Ak.Pure(x), +no: Fr.Free(x), h: Lo.Holds(x, m, new, old, Ls.ks(l), Gc.Regs.next(r)), +bs: List<&2, Word(8n)>, +ct: La.Counts(lq, y, r, g, new, old, Gc.Alloc.words(La.Len(bs)))) -> Allocs(lq, l, y, max, us, fs, m, r, g, x, bs):
  (+ds, +flat) = fl
  match h:
    case Inl{+p}:
      with.tree(lq, l, y, max, us, fs, w, m, r, g, new, old, given, live, em, most, flats, ds, flat, x, x, pure, no, Ah.rep.refl(ds, x), p, bs, ct)
    case Inr{Tuple{+es, Tuple{dir, Tuple{+z, Tuple{+rep, +p}}}}}:
      with.tree(lq, l, y, max, us, fs, w, m, r, g, new, old, given, live, em, most, flats, es, Ah.arrays.same(m, max, most, ds, es, flat, dir), x, z, pure, no, rep, p, bs, ct)

# LEMMA allocs
def allocs(+lq: Gc.Lim, +l: Ls.Lane(), +y: Rt.Layout, +max: Nat, +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +given: Given(lq, l, y, us, fs, w, g), +live: Ls.Live(l, y, lq, max, r, g, new, old), +flats: Ow.Flats(Ls.own(l), m, max),
  +x: Gc.Tree, +pure: Ak.Pure(x), +no: Fr.Free(x), h: Ow.Holds(Ls.own(l), x, m, new, old, Gc.Regs.next(r)), +bs: List<&2, Word(8n)>, +ct: La.Counts(lq, y, r, g, new, old, Gc.Alloc.words(La.Len(bs)))) -> Allocs(lq, l, y, max, us, fs, m, r, g, x, bs):
  +em = {Ow.max.eq(Ls.at(l, r, Hp.Eng.pages(g)), y, lq, max, r, g, new, old, Ls.block(l, y, lq, max, r, g, new, old, live)) : {Hp.Eng.max(g) == max : Nat}}
  +most = {(%em : Gc.Le(_, U32.to_nat(Gc.Pages.most())); L.snd(Gc.Le(Hp.Eng.pages(g), Hp.Eng.max(g)), Gc.Le(Hp.Eng.max(g), U32.to_nat(Gc.Pages.most())), Ls.eng.most(g, Ls.engine(l, y, lq, max, r, g, new, old, live)))) : Gc.Le(max, U32.to_nat(Gc.Pages.most()))}
  by.tree(lq, l, y, max, us, fs, w, m, r, g, new, old, given, live, em, most, flats, Ow.flats.arr(Ls.own(l), m, max, flats), x, pure, no, Mw.plain(x, m, new, old, Ls.ks(l), 0n, Ts.Turn.frame(), Gc.Regs.next(r), h), bs, ct)
