# The start of a function of a lane
# =================================
#
# FACT enter: a function that asks for m0 words comes to its own code c0 in a lane that has the room for them (Ready), at once or after a collection; or it has too few steps, or memory ends. The run passes there
# (../../../../Compiler/Native/proofs/passes.bend), so what comes after c0 comes after the call.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Native/proofs/leg.bend as Leg
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_went.bend as Gw
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../Compiler/Runtime/proofs/gc_room.bend as Rm
import ../../../../Compiler/Runtime/proofs/gc_slide.bend as Sd
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Runtime/proofs/gc_ensure.bend as En
import ../../../../Compiler/Runtime/proofs/gc_kept.bend as Ke
import ../../../../Compiler/Runtime/proofs/gc_list.bend as Li
import ../../../../Compiler/Runtime/proofs/lane_hold.bend as H
import ../../../../Compiler/Runtime/proofs/gc_core.bend as Cr
import ../../../../Compiler/Runtime/proofs/gc_ops.bend as O
import ../../../../Compiler/Runtime/proofs/gc_does.bend as D
import ../../../../Compiler/Runtime/proofs/gc_enter.bend as Ge
import ../../../../Compiler/Runtime/proofs/gc_locals.bend as Lx
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/arr_kept.bend as Ak
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh
import ../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../Compiler/Runtime/proofs/lane_gather.bend as Lg
import ../../../../Compiler/Runtime/proofs/lane_reserve.bend as Rv
import ../../../../Compiler/Runtime/proofs/lane_rooted.bend as Ro
import ../../../../Compiler/Runtime/proofs/lane_code.bend as Lq
import ../../../../Compiler/Runtime/proofs/lane_collect.bend as Lc
import ../../../../Compiler/Runtime/proofs/lane_collected.bend as Lcd
import ../../../../Compiler/Runtime/proofs/lane_found.bend as Lf
import ../../../../Compiler/Runtime/proofs/lane_whole.bend as Lw
import ../../../../Compiler/Runtime/proofs/lane_own.bend as Lo
import ../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../Compiler/Select/impl.bend as Sl
import ../../../../Compiler/Select/proofs/sim_begin.bend as B
import ../../../../Compiler/Select/proofs/sim_steps.bend as Sb
import ../../../../Compiler/Select/proofs/sim_run.bend as Sr
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ./lanes_apart.bend as Ap
import ./lane_far.bend as Fa
import ./lane_leg.bend as Ll
import ./lane_start.bend as Ls
import ../../../../Compiler/Runtime/proofs/lane_asked.bend as Aq
import ../../../../Compiler/Runtime/proofs/lane_reached.bend as Rh
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Runtime/proofs/gc_marks.bend as Mk
import ./alone_here.bend as He
import ./lane_roots.bend as Rs
import ./lane_room_test.bend as Rx
import ./lane_comes.bend as Co
import ./lane_ruled.bend as Ru
import ./lane_quiets.bend as Qu
import ./lanes_last.bend as La
import ../../../../Compiler/Native/proofs/checked_passes.bend as Pc
import ./lane_twice.bend as Tw
import ./lane_twice_ask.bend as Tk

def Words() -> Data:
  List<&2, Nt.Wd>

def Spots() -> Data:
  List<&2, Gc.Spot>

def Blks() -> Data:
  List<&2, A.Blk>

# The lane at the code of the function
# ------------------------------------

# how many frames are left: all, or those that a collection keeps. As Kept of lanes_block.bend
def Kept(+x: Nat, +xs: Gc.Tree, +zs: Gc.Tree, +i: Nat) -> Data:
  Gc.Alt({i == Gc.Tree.count(zs) : Nat}, {i == Lq.Keep(x, Gc.Tree.count(xs), Gc.Tree.count(zs)) : Nat})

# where the pointers of the words went: nowhere, or as the steps ss of the collector say, for the trees ys and vs that the words had
def Gone(+m: Words(), +ws: Words(), +m2: Words(), +ws2: Words(), +w: Nat, +xs: Gc.Tree, +zs: Gc.Tree, +i: Nat) -> Data:
  Gc.Alt(Gc.And({m2 == m : Words()}, {ws2 == ws : Words()}), Hp.Ex(Gw.Steps(), ss => Hp.Ex(Blks(), ds => Hp.Ex(Gc.Tree, ys => Hp.Ex(Gc.Tree, vs => Gc.And(Gc.And(A.Rep(ds, xs, ys), A.Rep(ds, zs, vs)),
    Gc.And(Lc.Went.all(ys, ss, m, ws, m2, ws2), Gw.Went.at(Lc.take(i, vs), ss, m, Gc.At.list{1n+w}, m2, Gc.At.list{1n+w}))))))))

# after a collection with p steps left, of n: l is the lane, ws2 are the words of the function, and i of the watched frames are left
def Ready(+lq: Gc.Lim, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +xs: Gc.Tree, +m0: Nat, +n: Nat, +p: Nat, +i: Nat, l: Ss.Here, +ws2: Words(), +ws: Words()) -> Data:
  match l:
    case Ss.Here{+m2, +r2, +g2, +new2, +old2}:
      Gc.And(Gc.And(Gc.Le(p, n), Gc.Le(n, 2n+p)), Gc.And(He.Side(lq, y, max, q, us, ks, w, x, far, m2, r2, g2, new2, old2, Lc.take(i, zs)), Gc.And(Gc.Regs.room(r2, m0),
        Gc.And(Lo.Holds.all(xs, m2, new2, old2, ks, ws2), Gc.And({Nv.Wds.length(ws2) == Gc.Tree.count(xs) : Nat}, Gc.And(Sh.Stays(ks, m, m2), Gc.And(Kept(x, xs, zs, i), Gone(m, ws, m2, ws2, w, xs, zs, i))))))))

def State(+us: Words(), +far: Maybe<&2, Nat>, l: Ss.Here) -> Nt.State:
  match l:
    case Ss.Here{+m2, +r2, +g2, _, _}:
      Lm.St(m2, r2, Fa.Eng(far, g2), us)

# The roots
# ---------

def Roots(+ks: Spots(), +w: Nat, +x: Nat, +m: Words(), +new: Spots(), +old: Spots(), +max: Nat, +zs: Gc.Tree, +xs: Gc.Tree, +ws: Words()) -> Data:
  Hp.Ex(Blks(), ds => Gc.And(A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, max), Gc.And(Rs.Stood(v => Lc.Sees.all(v, m, new, old, ks, ws), ds, xs), Rs.Stood(z => He.Seen(ks, w, x, m, new, old, z), ds, zs))))

def most.of(+lq: Gc.Lim, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, side: He.Side(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs)) -> Gc.Le(max, U32.to_nat(Gc.Pages.most())):
  (_, (_, (_, ((_, (+eng, _)), (_, (+em, _)))))) = side
  %em : Gc.Le(_, U32.to_nat(Gc.Pages.most()))
  Ow.max.most(g, Ow.reach.of(g, eng))

def roots(+lq: Gc.Lim, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +xs: Gc.Tree, +ws: Words(), +side: He.Side(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs), holds: Lo.Holds.all(xs, m, new, old, ks, ws)) -> Roots(ks, w, x, m, new, old, max, zs, xs, ws):
  (_, (+seen, (_, (_, (_, (_, ((+ds, +fl), _))))))) = side
  +dir = {Ah.dir.in(m, ds, max, most.of(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, side), fl) : Ah.Dir.of(m, ds)}
  (ds, (fl, (Rs.stood(v => Lc.Sees.all(v, m, new, old, ks, ws), m, ds, xs, dir, Lo.all.each(xs, m, new, old, ks, ws, holds)), Rs.stood(z => He.Seen(ks, w, x, m, new, old, z), m, ds, zs, dir, seen))))

# The numbers
# -----------

def old.end(+y: Rt.Layout, +q: R.Places, r: Gc.Regs, +new: Spots(), +old: Spots(), f: Lc.Fits(y, q, r, new, old)) -> Gc.Le(Lm.Old(q), Gc.Regs.end(r)):
  match r f:
    case Gc.Regs{+hp, +lim, +from, +to, +top, _, +end, _} Inl{Tuple{_, Tuple{_, Tuple{_, Tuple{+fo, +te}}}}}:
      K.le.trans(Lm.Old(q), top, end, Wr.old.le(from, to, old, Lm.Old(q), top, fo), te)
    case Gc.Regs{+hp, +lim, +from, +to, _, _, +end, _} Inr{Tuple{_, Tuple{_, Tuple{+ol, Tuple{_, Tuple{_, Tuple{_, Tuple{+te, _}}}}}}}}:
      K.le.trans(Lm.Old(q), lim, end, ol, K.le.trans(lim, Nat.add(Rt.Layout.spare(y), lim), end, L.le.up(Rt.Layout.spare(y), lim), te))

def base.end(+lq: Gc.Lim, +y: Rt.Layout, +q: R.Places, +r: Gc.Regs, +new: Spots(), +old: Spots(), +ks: Spots(), +us: Words(), +w: Nat, +most: Nat, +place: Lc.Place(y, q, lq, ks, us, w, most), +f: Lc.Fits(y, q, r, new, old)) -> Gc.Le(Nat.add(Rl.Watch.back(), w), Gc.Regs.end(r)):
  (_, (_, ((_, (+base, (+bo, _))), _))) = place
  K.le.trans(Nat.add(Rl.Watch.back(), w), Lm.Start(q), Gc.Regs.end(r), base, K.le.trans(Lm.Start(q), Lm.Old(q), Gc.Regs.end(r), Lcd.start.old(y, q, r, new, old, bo, f), old.end(y, q, r, new, old, f)))

# the sum that the first instruction compares
def ask.fits(+lq: Gc.Lim, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +fine: Gc.Layout.fine(y), +side: He.Side(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs), +a: Nat, +small: Gc.Le(a, U32.to_nat(Gc.Ask.most()))) -> {Nt.Nat.fits(Nat.add(a, Gc.Regs.hp(r))) == True{} : Bool}:
  (_, (_, (+fit, ((_, (+eng, _)), ((+fo, _), _))))) = side
  +lv0 = He.into(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, 0n, Nt.Wd.none{}, side)
  +e = Fa.Eng(far, g)
  +top = Fa.Top(far, g)
  +tt = Ow.top.of(He.Own(q, us, ks, w, m, r, Lg.Most(g), He.Pages(far, g), 0n, Nt.Wd.none{}), y, fine, lq, max, r, e, new, old, L.fst(Ow.Live(He.Own(q, us, ks, w, m, r, Lg.Most(g), He.Pages(far, g), 0n, Nt.Wd.none{}), y, lq, max, r, e, new, old), Ow.Flats(He.Own(q, us, ks, w, m, r, Lg.Most(g), He.Pages(far, g), 0n, Nt.Wd.none{}), m, max), lv0))
  +hm = {K.le.trans(Gc.Regs.hp(r), Hp.Regs.most(y, r), top, Ow.lane.most(y, q, r, new, old, fit), L.snd(Gc.Le(4n, top), Gc.Le(Hp.Regs.most(y, r), top), tt)) : Gc.Le(Gc.Regs.hp(r), top)}
  Ft.near(Nat.add(a, Gc.Regs.hp(r)), top, Fa.cap(far, g, eng, fo), Rm.room.two(a, Gc.Regs.hp(r), top, U32.to_nat(Gc.Ask.most()), small, hm))

# where memory is counted: the words of the call are those that a run may have, and the machine watches no frame
def Counted(lq: Gc.Lim, +x: Nat, +xs: Gc.Tree, +zs: Gc.Tree, +a: Nat) -> Data:
  match lq:
    case Gc.Lim.none{}:
      Unit
    case Gc.Lim.most{+l, +m}:
      Gc.And(Gc.Lim.asks(Gc.Lim.most{l, m}, xs, a), {zs == Gc.Tree.nil{} : Gc.Tree})

def few.none(lq: Gc.Lim, +x: Nat, +xs: Gc.Tree, +zs: Gc.Tree, +a: Nat, +hx: Gc.Le(x, 24n), h: Counted(lq, x, xs, zs, a)) -> Lm.Few(lq, Lc.Kept.most(zs, x)):
  match lq h:
    case Gc.Lim.none{} _:
      K.le.trans(Lc.Kept.most(zs, x), 64n, U32.to_nat(Cr.Many()), Lcd.kept.most(zs, x, hx), Ft.upto.le(64n, Cr.Many(), ({==}, {==})))
    case Gc.Lim.most{+l, +m} Tuple{_, e}:
      %Equal.sym(Gc.Tree, zs, Gc.Tree.nil{}, e) : Gc.Le(Lc.Kept.most(_, x), Nu.n40())
      {==}

def asked.of(lq: Gc.Lim, +x: Nat, +xs: Gc.Tree, +zs: Gc.Tree, +a: Nat, h: Counted(lq, x, xs, zs, a)) -> Gc.Lim.asks(lq, xs, a):
  match lq h:
    case Gc.Lim.none{} _:
      Unit{}
    case Gc.Lim.most{+l, +m} Tuple{g, _}:
      g

# LEMMA: a collection of the first lane alone, as collect.among of ../../../../Compiler/Runtime/proofs/lane_asked.bend, for the lemma of ./lane_start.bend: the cells that count are those which the words of the call reach
def collect.few(+far: Maybe<&2, Nat>, +y: Rt.Layout, +q: R.Places, +lq: Gc.Lim, +ks: Spots(), +us: Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Gc.Tree, +zs: Gc.Tree, +a: Nat, +f: Nt.Fn, +ds: Blks(), +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +ws: Words(),
  +asks: Lc.Asks(y, lq, fs, Gc.Tree.count(xs), x, a, zs), +place: Lc.Place(y, q, lq, ks, us, w, Lg.Most(g)), +space: Lc.Space(y, q, lq, ks, w, x, m, r, g, new, old, ws, xs, zs), +arrays: Lc.Arrays(m, g, xs, zs, ds), +has: Fa.Has(y, fs), +fo: Fa.Ok(far, g), h: Aq.Enough(lq, w, m, ws, xs, zs)) -> Ls.Collected(far, y, q, lq, ks, us, fs, w, x, m, r, g, ws, xs, zs, a, f, ds):
  (_, (_, ((_, (_, (+bo, _))), _))) = place
  (+fit, (+s2, (+s3, (+s4, (+s5, (+s6, (+seez, +seex))))))) = space
  (+hs, (+me, (+mz, +few))) = h
  Ls.collect.lane(far, y, q, lq, ks, us, fs, w, x, xs, zs, a, f, ds, m, r, g, Rh.Picked(new, hs), Rh.Picked(old, hs), ws, asks, place, (Aq.fits.picked(y, q, r, new, old, hs, fit), (s2, (s3, (s4, (s5, (s6, (Rh.picked.sees(zs, m, new, old, ks, hs, Gc.At.list{1n+w}, mz, seez), Aq.all.picked(xs, m, new, old, ks, hs, ws, me, seex)))))))),
    Lm.within.le(lq, Nat.add(Mk.Size(Rh.Picked(new, hs)), Mk.Size(Rh.Picked(old, hs))), Mk.Size(hs), few, Aq.fits.size(y, q, r, new, old, hs, bo, fit)), arrays, has, fo)

def nil.only(ds: Blks(), vs: Gc.Tree, h: A.Rep(ds, Gc.Tree.nil{}, vs)) -> {vs == Gc.Tree.nil{} : Gc.Tree}:
  match vs h:
    case Gc.Tree.nil{} _:
      {==}
    case Gc.Tree.con{+a, +b} g:
      Empty.absurd({Gc.Tree.con{a, b} == Gc.Tree.nil{} : Gc.Tree}, g)
    case Gc.Tree.leaf{+a} g:
      Empty.absurd({Gc.Tree.leaf{a} == Gc.Tree.nil{} : Gc.Tree}, g)
    case Gc.Tree.cell{+a, +b, +c} g:
      Empty.absurd({Gc.Tree.cell{a, b, c} == Gc.Tree.nil{} : Gc.Tree}, g)

def nil.rep(+ds: Blks(), +zs: Gc.Tree, +vs: Gc.Tree, e: {zs == Gc.Tree.nil{} : Gc.Tree}, h: A.Rep(ds, zs, vs)) -> {vs == Gc.Tree.nil{} : Gc.Tree}:
  nil.only(ds, vs, (%e : A.Rep(ds, _, vs); h))

def words.less(+l: Nat, +m: Nat, +xs: Gc.Tree, +ys: Gc.Tree, +a: Nat, h: Gc.Lim.asks(Gc.Lim.most{l, m}, ys, a)) -> Gc.Le(Gc.Tree.words(ys), l):
  (e, _) = h
  e

# the same for the trees that the memory has
def few.kept(lq: Gc.Lim, +x: Nat, +xs: Gc.Tree, +zs: Gc.Tree, +a: Nat, +ds: Blks(), +vs: Gc.Tree, +hx: Gc.Le(x, 24n), +rz: A.Rep(ds, zs, vs), h: Counted(lq, x, xs, zs, a)) -> Lm.Few(lq, Lc.Kept.most(vs, x)):
  match lq h:
    case Gc.Lim.none{} _:
      few.none(Gc.Lim.none{}, x, xs, vs, a, hx, Unit{})
    case Gc.Lim.most{+l, +m} Tuple{+g, +e}:
      few.none(Gc.Lim.most{l, m}, x, xs, vs, a, hx, (g, nil.rep(ds, zs, vs, e, rz)))

def enough.of(lq: Gc.Lim, +x: Nat, +w: Nat, +m: Words(), +ws: Words(), +xs: Gc.Tree, +zs: Gc.Tree, +a: Nat, +ds: Blks(), +ys: Gc.Tree, +vs: Gc.Tree, +rx: A.Rep(ds, xs, ys), +rz: A.Rep(ds, zs, vs), h: Counted(lq, x, xs, zs, a)) -> Aq.Enough(lq, w, m, ws, ys, vs):
  match lq h:
    case Gc.Lim.none{} _:
      +ps = Rh.Hits.all(ys, m, ws)
      +qs = Rh.Hits(vs, m, Gc.At.list{1n+w})
      (Kp.app(ps, qs), (Aq.met.before(ps, qs, ps, Rh.met.refl(ps)), (Aq.met.past(qs, ps, qs, Rh.met.refl(qs)), Unit{})))
    case Gc.Lim.most{+l, +mm} Tuple{+g, +e}:
      +ps = Rh.Hits.all(ys, m, ws)
      +le = {words.less(l, mm, xs, ys, a, Ah.asks.less(Gc.Lim.most{l, mm}, xs, ys, a, Ah.rep.less(ds, xs, ys, rx), g)) : Gc.Le(Gc.Tree.words(ys), l)}
      (ps, (Rh.met.refl(ps), ((%Equal.sym(Gc.Tree, vs, Gc.Tree.nil{}, nil.rep(ds, zs, vs, e, rz)) : Rh.Met(Rh.Hits(_, m, Gc.At.list{1n+w}), ps); Unit{}), K.le.trans(Mk.Size(ps), Gc.Tree.words(ys), l, Rh.hits.all.size(ys, m, ws), le))))

# The collection
# --------------

def seen.lists(+ks: Spots(), +w: Nat, +x: Nat, +m: Words(), +new: Spots(), +old: Spots(), +y: Gc.Tree, h: He.Seen(ks, w, x, m, new, old, y)) -> H.Lists(y):
  (_, (_, s)) = h
  Rs.list.lists(y, m, new, old, ks, 1n+w, s)

def room.none(r: Gc.Regs, +a: Nat, h: Gc.Regs.room(r, a)) -> Gc.Regs.room(r, 0n):
  match r h:
    case Gc.Regs{+hp, +lim, _, _, _, _, _, _} e:
      K.le.trans(hp, Nat.add(a, hp), lim, L.le.up(a, hp), e)

def pages.grown(far: Maybe<&2, Nat>, +g: Hp.Eng, +h: Hp.Eng, le: Gc.Le(Hp.Eng.pages(g), Hp.Eng.pages(h))) -> Gc.Le(He.Pages(far, g), He.Pages(far, h)):
  match far:
    case None{}:
      le
    case Some{+n}:
      K.le.refl(n)

# what a collection did to the trees: xs and zs are those of Flow, ys and vs those of the words before it, and ys1 and vs1 those after it
def Moved(+lq: Gc.Lim, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +ds: Blks(), +xs: Gc.Tree, +ys: Gc.Tree, +vs: Gc.Tree, +m2: Words(), +new2: Spots(), +old2: Spots(), +ws2: Words(), +i: Nat) -> Data:
  Gc.And(Lo.Holds.all(xs, m2, new2, old2, ks, ws2), Gc.And(Ah.Stand(z => He.Seen(ks, w, x, m2, new2, old2, z), m2, Lc.take(i, zs)), Ah.Flats(m2, max)))

def moved.of(+lq: Gc.Lim, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +ds: Blks(), +xs: Gc.Tree, +ys: Gc.Tree, +vs: Gc.Tree, +m2: Words(), +new2: Spots(), +old2: Spots(), +ws2: Words(), +i: Nat, +es: Blks(), +ys1: Gc.Tree, +vs1: Gc.Tree, +dir: Ah.Dir.of(m2, es), +fl: A.Flat.is(Nt.Mem.get(m2, Nt.Flat.at()), es, max),
  ax: A.Rep(es, xs, ys1), az: A.Rep(es, Lc.take(i, zs), vs1), sx: Lc.Sees.all(ys1, m2, new2, old2, ks, ws2), sz: He.Seen(ks, w, x, m2, new2, old2, vs1)) -> Moved(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, ds, xs, ys, vs, m2, new2, old2, ws2, i):
  (Lo.each.all(xs, m2, new2, old2, ks, ws2, Inr{(es, (dir, (ys1, (ax, sx))))}), (Inr{(es, (dir, (vs1, (az, sz))))}, (es, fl)))

def moved(+lq: Gc.Lim, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +ds: Blks(), +xs: Gc.Tree, +ys: Gc.Tree, +vs: Gc.Tree, +ws: Words(), +m2: Words(), +new2: Spots(), +old2: Spots(), +ws2: Words(), +ys1: Gc.Tree, +vs1: Gc.Tree, +mm: Gc.Le(max, U32.to_nat(Gc.Pages.most())), +pure: Ak.Pure(xs), +pz: Ak.Pure(zs),
  +fl: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, max), +rx: A.Rep(ds, xs, ys), +rz: A.Rep(ds, zs, vs), +sx: Lc.Sees.all(ys, m, new, old, ks, ws), +sz: He.Seen(ks, w, x, m, new, old, vs), +kept: Ke.Flat.kept(Nt.Mem.get(m2, Nt.Flat.at()), max, ds, Li.Tree.app(ys, Lc.Keep(x, ys, vs)), Li.Tree.app(ys1, vs1)), +cy: {Gc.Tree.count(ys1) == Gc.Tree.count(ys) : Nat},
  +sx1: Lc.Sees.all(ys1, m2, new2, old2, ks, ws2), +mk: Lq.Marks(m2, w, Gc.Tree.count(vs1), x), +sv: Sh.Sees.list(vs1, m2, new2, old2, ks, 1n+w)) -> Moved(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, ds, xs, ys, vs, m2, new2, old2, ws2, Lq.Keep(x, Gc.Tree.count(ys), Gc.Tree.count(vs))):
  (+few, _) = sz
  (+es, (+fl2, +sims)) = kept
  +i = Lq.Keep(x, Gc.Tree.count(ys), Gc.Tree.count(vs))
  +lv = {Rs.lists.take(i, vs, seen.lists(ks, w, x, m, new, old, vs, sz)) : H.Lists(Lc.take(i, vs))}
  +two = {Rs.split(ys, ys1, Lc.take(i, vs), vs1, ds, es, Ro.all.lists(ys, m, new, old, ks, ws, sx), Ro.all.lists(ys1, m2, new2, old2, ks, ws2, sx1), cy, sims) : Gc.And(Ke.Sims(ys, ys1, ds, es), Ke.Sims(Lc.take(i, vs), vs1, ds, es))}
  +s1 = {L.fst(Ke.Sims(ys, ys1, ds, es), Ke.Sims(Lc.take(i, vs), vs1, ds, es), two) : Ke.Sims(ys, ys1, ds, es)}
  +s2 = {L.snd(Ke.Sims(ys, ys1, ds, es), Ke.Sims(Lc.take(i, vs), vs1, ds, es), two) : Ke.Sims(Lc.take(i, vs), vs1, ds, es)}
  +cv = {Rs.sims.count(Lc.take(i, vs), vs1, ds, es, lv, s2) : {Gc.Tree.count(vs1) == Gc.Tree.count(Lc.take(i, vs)) : Nat}}
  moved.of(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, ds, xs, ys, vs, m2, new2, old2, ws2, i, es, ys1, vs1, Ah.dir.in(m2, es, max, mm, fl2), fl2, Ah.kept.rep(max, mm, Nt.Mem.get(m, Nt.Flat.at()), ds, es, xs, ys, ys1, pure, fl, rx, s1),
    Ah.kept.rep(max, mm, Nt.Mem.get(m, Nt.Flat.at()), ds, es, Lc.take(i, zs), Lc.take(i, vs), vs1, Rs.pure.take(i, zs, pz), fl, Rs.rep.take(i, zs, vs, ds, rz), s2), sx1,
    ((%Equal.sym(Nat, Gc.Tree.count(vs1), Gc.Tree.count(Lc.take(i, vs)), cv) : Gc.Le(_, 958n); Rs.count.take(i, vs, 958n, few)), (mk, sv)))

def kept.is(+x: Nat, +xs: Gc.Tree, +ys: Gc.Tree, +zs: Gc.Tree, +vs: Gc.Tree, +ds: Blks(), rx: A.Rep(ds, xs, ys), rz: A.Rep(ds, zs, vs)) -> Kept(x, xs, zs, Lq.Keep(x, Gc.Tree.count(ys), Gc.Tree.count(vs))):
  %Rs.rep.count(ds, xs, ys, rx) : Kept(x, xs, zs, Lq.Keep(x, _, Gc.Tree.count(vs)))
  %Rs.rep.count(ds, zs, vs, rz) : Kept(x, xs, zs, Lq.Keep(x, Gc.Tree.count(xs), _))
  Inr{{==}}

# the lane after it
def land(+lq: Gc.Lim, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +xs: Gc.Tree, +ds: Blks(), +ys: Gc.Tree, +vs: Gc.Tree, +ws: Words(), +a: Nat, +n: Nat, +p: Nat, +fuel: Gc.And(Gc.Le(p, n), Gc.Le(n, 2n+p)), +lx: {Nv.Wds.length(ws) == Gc.Tree.count(xs) : Nat}, +side: He.Side(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs), +pure: Ak.Pure(xs), +pz: Ak.Pure(zs), +fl: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, max),
  +rx: A.Rep(ds, xs, ys), +rz: A.Rep(ds, zs, vs), +sx: Lc.Sees.all(ys, m, new, old, ks, ws), +sz: He.Seen(ks, w, x, m, new, old, vs), +m2: Words(), +r2: Gc.Regs, +g2: Hp.Eng, +cs: Spots(), +ws2: Words(), +ys1: Gc.Tree, +vs1: Gc.Tree,
  +fin: Lc.End.is(y, q, lq, ks, w, x, m, g, ws, ys, vs, a, ds, Lc.End.goes{m2, r2, g2, cs, ws2, ys1, vs1})) -> Ready(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, xs, a, n, p, Lq.Keep(x, Gc.Tree.count(ys), Gc.Tree.count(vs)), Ss.Here{m2, r2, g2, Nil{}, cs}, ws2, ws):
  (+place, (_, (_, ((_, (+eng, +least)), ((+fo, +wi), (+em, _)))))) = side
  ((+fit2, (+end2, (+eng2, (+least2, (+li2, (+mk, (+sv, +sx1))))))), (+room2, ((+gm, (+gp, +grest)), (+st2, (+kept, (+ss, (+wentx, +wentz))))))) = fin
  +gr = {(gm, (gp, grest)) : En.Grown(g, g2)}
  +i = Lq.Keep(x, Gc.Tree.count(ys), Gc.Tree.count(vs))
  +m2x = {Equal.trans(Nat, Hp.Eng.max(g2), Hp.Eng.max(g), max, gm, em) : {Hp.Eng.max(g2) == max : Nat}}
  +len = {Equal.trans(Nat, Nv.Wds.length(ws2), Nv.Wds.length(ws), Gc.Tree.count(xs), Rs.went.length(ys, ss, m, ws, m2, ws2, wentx), lx) : {Nv.Wds.length(ws2) == Gc.Tree.count(xs) : Nat}}
  +cy = {Equal.trans(Nat, Gc.Tree.count(ys1), Nv.Wds.length(ws2), Gc.Tree.count(ys), Equal.sym(Nat, Nv.Wds.length(ws2), Gc.Tree.count(ys1), Ro.all.count(ys1, m2, Nil{}, cs, ks, ws2, sx1)), Equal.trans(Nat, Nv.Wds.length(ws2), Nv.Wds.length(ws), Gc.Tree.count(ys), Rs.went.length(ys, ss, m, ws, m2, ws2, wentx), Ro.all.count(ys, m, new, old, ks, ws, sx))) : {Gc.Tree.count(ys1) == Gc.Tree.count(ys) : Nat}}
  +kt = {(%em : Ke.Flat.kept(Nt.Mem.get(m2, Nt.Flat.at()), _, ds, Li.Tree.app(ys, Lc.Keep(x, ys, vs)), Li.Tree.app(ys1, vs1)); kept) : Ke.Flat.kept(Nt.Mem.get(m2, Nt.Flat.at()), max, ds, Li.Tree.app(ys, Lc.Keep(x, ys, vs)), Li.Tree.app(ys1, vs1))}
  +mv = {moved(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, ds, xs, ys, vs, ws, m2, Nil{}, cs, ws2, ys1, vs1, most.of(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, side), pure, pz, fl, rx, rz, sx, sz, kt, cy, sx1, mk, sv) : Moved(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, ds, xs, ys, vs, m2, Nil{}, cs, ws2, i)}
  +tl = {L.snd(Lo.Holds.all(xs, m2, Nil{}, cs, ks, ws2), Gc.And(Ah.Stand(z => He.Seen(ks, w, x, m2, Nil{}, cs, z), m2, Lc.take(i, zs)), Ah.Flats(m2, max)), mv) : Gc.And(Ah.Stand(z => He.Seen(ks, w, x, m2, Nil{}, cs, z), m2, Lc.take(i, zs)), Ah.Flats(m2, max))}
  +wd = {Fa.mul.le(He.Pages(far, g), He.Pages(far, g2), Nt.Page.words(), pages.grown(far, g, g2, gp)) : Gc.Le(Nat.mul(He.Pages(far, g), Nt.Page.words()), Nat.mul(He.Pages(far, g2), Nt.Page.words()))}
  (fuel, (((%Equal.sym(Nat, Hp.Eng.max(g2), Hp.Eng.max(g), gm) : Lc.Place(y, q, lq, ks, us, w, Nat.mul(_, Nt.Page.words())); place),
      (L.fst(Ah.Stand(z => He.Seen(ks, w, x, m2, Nil{}, cs, z), m2, Lc.take(i, zs)), Ah.Flats(m2, max), tl), (fit2, ((end2, (eng2, least2)), ((Fa.ok.later(far, g, g2, gr, fo), Ap.within.up(ks, 32n, Nat.mul(He.Pages(far, g), Nt.Page.words()), Nat.mul(He.Pages(far, g2), Nt.Page.words()), wd, wi)), (m2x, (L.snd(Ah.Stand(z => He.Seen(ks, w, x, m2, Nil{}, cs, z), m2, Lc.take(i, zs)), Ah.Flats(m2, max), tl), (room.none(r2, a, room2), li2)))))))),
    (room2, (L.fst(Lo.Holds.all(xs, m2, Nil{}, cs, ks, ws2), Gc.And(Ah.Stand(z => He.Seen(ks, w, x, m2, Nil{}, cs, z), m2, Lc.take(i, zs)), Ah.Flats(m2, max)), mv), (len, (st2, (kept.is(x, xs, ys, zs, vs, ds, rx, rz), Inr{(ss, (ds, (ys, (vs, ((rx, rz), (wentx, wentz))))))})))))))

# The run
# -------

# a function with the code c for n words has it for the words ws
def code.is(+f: Nt.Fn, +n: Nat, +c: Nt.Ins, +ws: Words(), +fs: List<&2, Nt.Fun>, +found: {Nt.Fun.find(fs, f) == Some{Nt.Fun{f, n, c}} : Maybe<&2, Nt.Fun>}, +len: {Nv.Wds.length(ws) == n : Nat}) -> {Nt.Fun.code(Nt.Fun.find(fs, f), List.length(&2, Nt.Wd, ws)) == Some{c} : Maybe<&2, Nt.Ins>}:
  %Equal.sym(Maybe<&2, Nt.Fun>, Nt.Fun.find(fs, f), Some{Nt.Fun{f, n, c}}, found) : {Nt.Fun.code(_, List.length(&2, Nt.Wd, ws)) == Some{c} : Maybe<&2, Nt.Ins>}
  B.code.if(Nat.is_eq(n, Nv.Wds.length(ws)), c, B.takes(n, ws, len))

def some.words(+o: Ow.Own, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +us: Words(), +n0: Nat, +a: Nat, +f: Nt.Fn, +c0: Nt.Ins, +ws: Words(), +fs: List<&2, Nt.Fun>, +eu: {Ow.us(o) == us : Words()}, +len: {Nv.Wds.length(ws) == n0 : Nat}) -> {Nt.State.exps(Lm.St(m, r, g, us), Sl.Exp.locs(n0, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+a}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}]), ws) == Some{Lq.Ls(ws, 1n+a, f, Nil{})} : Maybe<&2, Words()>}:
  %eu : {Nt.State.exps(Lm.St(m, r, g, _), Sl.Exp.locs(n0, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+a}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}]), ws) == Some{Lq.Ls(ws, 1n+a, f, Nil{})} : Maybe<&2, Words()>}
  Rx.ask.exps(o, m, r, g, n0, a, f, ws, len)

# it asks: the collector runs with one step less
def ask.run(+m: Words(), +r: Gc.Regs, +g: Hp.Eng, +us: Words(), +n0: Nat, +a: Nat, +f: Nt.Fn, +c0: Nt.Ins, +ws: Words(), +fs: List<&2, Nt.Fun>, +fits: {Nt.Nat.fits(Nat.add(1n+a, Gc.Regs.hp(r))) == True{} : Bool}, +yes: {Nat.is_lt(Hp.Regs.lim(r), Nat.add(1n+a, Gc.Regs.hp(r))) == True{} : Bool}, +ew: {Nt.State.exps(Lm.St(m, r, g, us), Sl.Exp.locs(n0, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+a}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}]), ws) == Some{Lq.Ls(ws, 1n+a, f, Nil{})} : Maybe<&2, Words()>}, +len: {Nv.Wds.length(ws) == n0 : Nat}, +fc: {Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.collect(n0)}) == Some{Lq.Collect.fun(n0)} : Maybe<&2, Nt.Fun>}, +p: Nat) -> {Nt.Ins.run(1n+p, B.Head.ins(a, f, n0, c0), ws, Lm.St(m, r, g, us), fs) == Nt.Ins.run(p, Lq.Code.all(n0), Lq.Ls(ws, 1n+a, f, Nil{}), Lm.St(m, r, g, us), fs) : Nt.Res}:
  +s = Lm.St(m, r, g, us)
  Equal.trans(Nt.Res, Nt.Ins.run(1n+p, B.Head.ins(a, f, n0, c0), ws, s, fs), Nt.Ins.run(1n+p, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.collect(n0)}, Sl.Exp.locs(n0, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+a}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}])}, ws, s, fs), Nt.Ins.run(p, Lq.Code.all(n0), Lq.Ls(ws, 1n+a, f, Nil{}), s, fs),
    Sr.run.if(1n+p, True{}, Nt.Test.lt{}, Nt.Exp.reg{Nt.Reg.lim()}, Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.reg{Nt.Reg.hp()}, Nt.Exp.imm{Nt.Wd.num{1n+a}}}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.collect(n0)}, Sl.Exp.locs(n0, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+a}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}])}, c0, ws, s, fs, Rx.room.test(m, r, g, us, a, ws, True{}, fits, yes)),
    Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.collect(n0)}, Sl.Exp.locs(n0, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+a}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}])}, ws, s, fs), Gc.Fn.run(p, Nt.Fn.rt{Sl.Rt.collect(n0)}, Lq.Ls(ws, 1n+a, f, Nil{}), s, fs), Nt.Ins.run(p, Lq.Code.all(n0), Lq.Ls(ws, 1n+a, f, Nil{}), s, fs),
      Sr.run.jump(p, Nt.Fn.rt{Sl.Rt.collect(n0)}, Sl.Exp.locs(n0, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+a}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}]), ws, s, fs, Lq.Ls(ws, 1n+a, f, Nil{}), ew), Lcd.code.of(n0, ws, len, 1n+a, f, s, fs, fc, p)))

def ask.pass(+m: Words(), +r: Gc.Regs, +g: Hp.Eng, +us: Words(), +n0: Nat, +a: Nat, +f: Nt.Fn, +c0: Nt.Ins, +ws: Words(), +fs: List<&2, Nt.Fun>, +fits: {Nt.Nat.fits(Nat.add(1n+a, Gc.Regs.hp(r))) == True{} : Bool}, +yes: {Nat.is_lt(Hp.Regs.lim(r), Nat.add(1n+a, Gc.Regs.hp(r))) == True{} : Bool}, +ew: {Nt.State.exps(Lm.St(m, r, g, us), Sl.Exp.locs(n0, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+a}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}]), ws) == Some{Lq.Ls(ws, 1n+a, f, Nil{})} : Maybe<&2, Words()>}, +len: {Nv.Wds.length(ws) == n0 : Nat}, +fc: {Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.collect(n0)}) == Some{Lq.Collect.fun(n0)} : Maybe<&2, Nt.Fun>}, +p: Nat, +h: P.Stop, k: P.Passes(p, Lq.Code.all(n0), Lq.Ls(ws, 1n+a, f, Nil{}), Lm.St(m, r, g, us), fs, h)) -> P.Passes(1n+p, B.Head.ins(a, f, n0, c0), ws, Lm.St(m, r, g, us), fs, h):
  Rx.pass.if(1n+p, True{}, Nt.Test.lt{}, Nt.Exp.reg{Nt.Reg.lim()}, Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.reg{Nt.Reg.hp()}, Nt.Exp.imm{Nt.Wd.num{1n+a}}}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.collect(n0)}, Sl.Exp.locs(n0, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+a}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}])}, c0, ws, Lm.St(m, r, g, us), fs, h, Rx.room.test(m, r, g, us, a, ws, True{}, fits, yes),
    Rx.pass.jump(p, Nt.Fn.rt{Sl.Rt.collect(n0)}, Sl.Exp.locs(n0, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+a}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}]), ws, Lm.St(m, r, g, us), fs, h, Lq.Ls(ws, 1n+a, f, Nil{}), Lq.Code.all(n0), ew, code.is(Nt.Fn.rt{Sl.Rt.collect(n0)}, 2n+n0, Lq.Code.all(n0), Lq.Ls(ws, 1n+a, f, Nil{}), fs, fc, Lx.len.two(ws, n0, Nt.Wd.num{1n+a}, Nt.Wd.hdr{0n, f}, len)), k))

# it has the room
def no.lt(+m: Words(), +r: Gc.Regs, +g: Hp.Eng, +us: Words(), +n0: Nat, +a: Nat, +f: Nt.Fn, +c0: Nt.Ins, +ws: Words(), +fs: List<&2, Nt.Fun>, +room: Gc.Regs.room(r, 1n+a)) -> {Nat.is_lt(Hp.Regs.lim(r), Nat.add(1n+a, Gc.Regs.hp(r))) == False{} : Bool}:
  O.not.lt(Hp.Regs.lim(r), Nat.add(1n+a, Gc.Regs.hp(r)), Ge.room.to(r, 1n+a, room))

def has.run(+m: Words(), +r: Gc.Regs, +g: Hp.Eng, +us: Words(), +n0: Nat, +a: Nat, +f: Nt.Fn, +c0: Nt.Ins, +ws: Words(), +fs: List<&2, Nt.Fun>, +fits: {Nt.Nat.fits(Nat.add(1n+a, Gc.Regs.hp(r))) == True{} : Bool}, +room: Gc.Regs.room(r, 1n+a), +n: Nat) -> {Nt.Ins.run(n, B.Head.ins(a, f, n0, c0), ws, Lm.St(m, r, g, us), fs) == Nt.Ins.run(n, c0, ws, Lm.St(m, r, g, us), fs) : Nt.Res}:
  Sr.run.if(n, False{}, Nt.Test.lt{}, Nt.Exp.reg{Nt.Reg.lim()}, Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.reg{Nt.Reg.hp()}, Nt.Exp.imm{Nt.Wd.num{1n+a}}}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.collect(n0)}, Sl.Exp.locs(n0, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+a}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}])}, c0, ws, Lm.St(m, r, g, us), fs, Rx.room.test(m, r, g, us, a, ws, False{}, fits, no.lt(m, r, g, us, n0, a, f, c0, ws, fs, room)))

def has.pass(+m: Words(), +r: Gc.Regs, +g: Hp.Eng, +us: Words(), +n0: Nat, +a: Nat, +f: Nt.Fn, +c0: Nt.Ins, +ws: Words(), +fs: List<&2, Nt.Fun>, +fits: {Nt.Nat.fits(Nat.add(1n+a, Gc.Regs.hp(r))) == True{} : Bool}, +room: Gc.Regs.room(r, 1n+a), +n: Nat, +h: P.Stop, k: P.Passes(n, c0, ws, Lm.St(m, r, g, us), fs, h)) -> P.Passes(n, B.Head.ins(a, f, n0, c0), ws, Lm.St(m, r, g, us), fs, h):
  Rx.pass.if(n, False{}, Nt.Test.lt{}, Nt.Exp.reg{Nt.Reg.lim()}, Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.reg{Nt.Reg.hp()}, Nt.Exp.imm{Nt.Wd.num{1n+a}}}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.collect(n0)}, Sl.Exp.locs(n0, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+a}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}])}, c0, ws, Lm.St(m, r, g, us), fs, h, Rx.room.test(m, r, g, us, a, ws, False{}, fits, no.lt(m, r, g, us, n0, a, f, c0, ws, fs, room)), k)

# the collector goes back to the function
def goes.run(+m: Words(), +r: Gc.Regs, +g: Hp.Eng, +us: Words(), +n0: Nat, +a: Nat, +f: Nt.Fn, +c0: Nt.Ins, +ws: Words(), +fs: List<&2, Nt.Fun>, +fits: {Nt.Nat.fits(Nat.add(1n+a, Gc.Regs.hp(r))) == True{} : Bool}, +room: Gc.Regs.room(r, 1n+a), +len: {Nv.Wds.length(ws) == n0 : Nat}, +found: {Nt.Fun.find(fs, f) == Some{Sl.Fun.of(1n+a, f, n0, c0)} : Maybe<&2, Nt.Fun>}, +p: Nat) -> {Leg.Last(Leg.goto(p, Nt.Wd.hdr{0n, f}, ws, Lm.St(m, r, g, us)), fs) == Nt.Ins.run(p, c0, ws, Lm.St(m, r, g, us), fs) : Nt.Res}:
  Equal.trans(Nt.Res, Gc.Wd.run(p, Nt.Wd.hdr{0n, f}, ws, Lm.St(m, r, g, us), fs), Nt.Ins.run(p, B.Head.ins(a, f, n0, c0), ws, Lm.St(m, r, g, us), fs), Nt.Ins.run(p, c0, ws, Lm.St(m, r, g, us), fs),
    B.wd.run(p, Nt.Wd.hdr{0n, f}, f, {==}, n0, B.Head.ins(a, f, n0, c0), ws, Lm.St(m, r, g, us), fs, found, len), has.run(m, r, g, us, n0, a, f, c0, ws, fs, fits, room, p))

def goes.hits(+m: Words(), +r: Gc.Regs, +g: Hp.Eng, +us: Words(), +n0: Nat, +a: Nat, +f: Nt.Fn, +c0: Nt.Ins, +ws: Words(), +fs: List<&2, Nt.Fun>, +fits: {Nt.Nat.fits(Nat.add(1n+a, Gc.Regs.hp(r))) == True{} : Bool}, +room: Gc.Regs.room(r, 1n+a), +len: {Nv.Wds.length(ws) == n0 : Nat}, +found: {Nt.Fun.find(fs, f) == Some{Sl.Fun.of(1n+a, f, n0, c0)} : Maybe<&2, Nt.Fun>}, +p: Nat, +h: P.Stop, k: P.Passes(p, c0, ws, Lm.St(m, r, g, us), fs, h)) -> Leg.Hits(Leg.goto(p, Nt.Wd.hdr{0n, f}, ws, Lm.St(m, r, g, us)), fs, h):
  (f, ({==}, (B.Head.ins(a, f, n0, c0), (code.is(f, n0, B.Head.ins(a, f, n0, c0), ws, fs, found, len), (False{}, has.pass(m, r, g, us, n0, a, f, c0, ws, fs, fits, room, p, h, k))))))

# The theorem
# -----------

def Given(+lq: Gc.Lim, +m0: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +x: Nat, +xs: Gc.Tree, +zs: Gc.Tree) -> Data:
  Gc.And(Gc.And(Gc.Layout.fine(y), Gc.And(Rv.Wide(y), Gc.And(Gc.Funs.in(Lw.Funs(y), fs), Fa.Has(y, fs)))), Gc.And(Gc.And(Gc.Le(Gc.Tree.count(xs), Nu.n40()), Gc.Le(x, 24n)), Gc.And(Ak.Pure(xs), Gc.And(Ak.Pure(zs), Gc.And(Ru.Stills(Qu.Collectors(), fs), Counted(lq, x, xs, zs, m0))))))

def given.pure(+lq: Gc.Lim, +m0: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +x: Nat, +xs: Gc.Tree, +zs: Gc.Tree, g: Given(lq, m0, y, fs, x, xs, zs)) -> Ak.Pure(xs):
  (_, (_, (p, _))) = g
  p

def given.watch(+lq: Gc.Lim, +m0: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +x: Nat, +xs: Gc.Tree, +zs: Gc.Tree, g: Given(lq, m0, y, fs, x, xs, zs)) -> Ak.Pure(zs):
  (_, (_, (_, (p, _)))) = g
  p

def given.still(+lq: Gc.Lim, +m0: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +x: Nat, +xs: Gc.Tree, +zs: Gc.Tree, g: Given(lq, m0, y, fs, x, xs, zs)) -> Ru.Stills(Qu.Collectors(), fs):
  (_, (_, (_, (_, (p, _))))) = g
  p

def given.counted(+lq: Gc.Lim, +m0: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +x: Nat, +xs: Gc.Tree, +zs: Gc.Tree, g: Given(lq, m0, y, fs, x, xs, zs)) -> Counted(lq, x, xs, zs, m0):
  (_, (_, (_, (_, (_, p))))) = g
  p

def given.fine(+lq: Gc.Lim, +m0: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +x: Nat, +xs: Gc.Tree, +zs: Gc.Tree, g: Given(lq, m0, y, fs, x, xs, zs)) -> Gc.Layout.fine(y):
  ((p, _), _) = g
  p

def side.room(+lq: Gc.Lim, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, side: He.Side(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs)) -> Gc.Regs.room(r, 0n):
  (_, (_, (_, (_, (_, (_, (_, (p, _)))))))) = side
  p

# the function f with the code c comes to the lane l, from h, at once or by the collector, and there it goes on as c0. No frame is made
def Came(+fs: List<&2, Nt.Fun>, +us: Words(), +far: Maybe<&2, Nat>, +n: Nat, +f: Nt.Fn, +c: Nt.Ins, +c0: Nt.Ins, +ws: Words(), +h: Ss.Here, +p: Nat, +ws2: Words(), +l: Ss.Here) -> Data:
  Gc.And(Gc.Alt(Gc.And({n == p : Nat}, Gc.And({ws == ws2 : Words()}, {h == l : Ss.Here})), Gc.And(Pc.Passes(La.Frames.only(Nil{}), n, c, ws, State(us, far, h), fs, P.Stop{p, f, ws2, State(us, far, l)}), Tw.Twice(fs, n, f, c, ws, State(us, far, h), p, f, ws2, State(us, far, l)))), Co.Tested(c, c0, ws2, State(us, far, l)))

# from the lane l on, p steps are left: the run is that of c0, and what this passes, the function passes
def Goes(+lq: Gc.Lim, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +xs: Gc.Tree, +fs: List<&2, Nt.Fun>, +ws: Words(), +n: Nat, +m0: Nat, +f: Nt.Fn, +c: Nt.Ins, +c0: Nt.Ins, -G: Data) -> Type:
  @+p: Nat -> @+i: Nat -> @+l: Ss.Here -> @+ws2: Words() -> Ready(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, xs, m0, n, p, i, l, ws2, ws) -> {Nt.Ins.run(n, c, ws, Lm.St(m, r, Fa.Eng(far, g), us), fs) == Nt.Ins.run(p, c0, ws2, State(us, far, l), fs) : Nt.Res} -> Came(fs, us, far, n, f, c, c0, ws, Ss.Here{m, r, g, new, old}, p, ws2, l) -> (@+h: P.Stop -> P.Passes(p, c0, ws2, State(us, far, l), fs, h) -> P.Passes(n, c, ws, Lm.St(m, r, Fa.Eng(far, g), us), fs, h)) -> G

def zs.lists(+lq: Gc.Lim, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +xs: Gc.Tree, +ws: Words(), ro: Roots(ks, w, x, m, new, old, max, zs, xs, ws)) -> H.Lists(zs):
  (+ds, (_, (_, (+vs, (+rz, +sz))))) = ro
  Rs.rep.lists(zs, vs, ds, rz, seen.lists(ks, w, x, m, new, old, vs, sz))

# with the room at once
def now(+lq: Gc.Lim, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +xs: Gc.Tree, +ws: Words(), +m0: Nat, +n: Nat, +side: He.Side(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs), +holds: Lo.Holds.all(xs, m, new, old, ks, ws), +len: {Nv.Wds.length(ws) == Gc.Tree.count(xs) : Nat}, +room: Gc.Regs.room(r, m0)) -> Ready(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, xs, m0, n, n, Gc.Tree.count(zs), Ss.Here{m, r, g, new, old}, ws, ws):
  ((K.le.refl(n), L.le.up(2n, n)), ((%Equal.sym(Gc.Tree, Lc.take(Gc.Tree.count(zs), zs), zs, Rs.take.all(zs, zs.lists(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, xs, ws, roots(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, xs, ws, side, holds)))) : He.Side(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, _); side), (room, (holds, (len, (He.stays.refl(ks, m), (Inl{{==}}, Inl{({==}, {==})})))))))

# the run of the function, by that of the collector up to its jump
def leg.eq(+lq: Gc.Lim, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +xs: Gc.Tree, +fs: List<&2, Nt.Fun>, +f: Nt.Fn, +n0: Nat, +a: Nat, +c0: Nt.Ins, +ws: Words(), +side: He.Side(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs), +given: Given(lq, 1n+a, y, fs, x, xs, zs), +holds: Lo.Holds.all(xs, m, new, old, ks, ws), +en: {Gc.Tree.count(xs) == n0 : Nat}, +len: {Nv.Wds.length(ws) == n0 : Nat}, +small: Gc.Le(1n+a, U32.to_nat(Gc.Ask.most())), +found: {Nt.Fun.find(fs, f) == Some{Sl.Fun.of(1n+a, f, n0, c0)} : Maybe<&2, Nt.Fun>}, +p: Nat, +fc: {Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.collect(n0)}) == Some{Lq.Collect.fun(n0)} : Maybe<&2, Nt.Fun>}, +yes: {Nat.is_lt(Hp.Regs.lim(r), Nat.add(1n+a, Gc.Regs.hp(r))) == True{} : Bool}, +fits: {Nt.Nat.fits(Nat.add(1n+a, Gc.Regs.hp(r))) == True{} : Bool}, +res: Nt.Res, eq: {Leg.run(1n+p, Lq.Code.all(n0), Lq.Ls(ws, 1n+a, f, Nil{}), Lm.St(m, r, Fa.Eng(far, g), us), fs) == res : Nt.Res}) -> {Nt.Ins.run(2n+p, B.Head.ins(a, f, n0, c0), ws, Lm.St(m, r, Fa.Eng(far, g), us), fs) == Leg.Last(res, fs) : Nt.Res}:
  %eq : {Nt.Ins.run(2n+p, B.Head.ins(a, f, n0, c0), ws, Lm.St(m, r, Fa.Eng(far, g), us), fs) == Leg.Last(_, fs) : Nt.Res}
  Equal.trans(Nt.Res, Nt.Ins.run(2n+p, B.Head.ins(a, f, n0, c0), ws, Lm.St(m, r, Fa.Eng(far, g), us), fs), Nt.Ins.run(1n+p, Lq.Code.all(n0), Lq.Ls(ws, 1n+a, f, Nil{}), Lm.St(m, r, Fa.Eng(far, g), us), fs), Leg.Last(Leg.run(1n+p, Lq.Code.all(n0), Lq.Ls(ws, 1n+a, f, Nil{}), Lm.St(m, r, Fa.Eng(far, g), us), fs), fs),
    ask.run(m, r, Fa.Eng(far, g), us, n0, a, f, c0, ws, fs, fits, yes, some.words(He.Own(q, us, ks, w, m, r, Lg.Most(g), He.Pages(far, g), 0n, Nt.Wd.none{}), m, r, Fa.Eng(far, g), us, n0, a, f, c0, ws, fs, {==}, len), len, fc, 1n+p), Leg.last(1n+p, Lq.Code.all(n0), Lq.Ls(ws, 1n+a, f, Nil{}), Lm.St(m, r, Fa.Eng(far, g), us), fs))

def steps.few(+lq: Gc.Lim, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, side: He.Side(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs), +p: Nat, +lt: Gc.Lt(p, Gc.Steps(Hp.Eng.max(g)))) -> Gc.Lt(2n+p, Nat.add(3n, Gc.Steps(max))):
  (_, (_, (_, (_, (_, (+em, _)))))) = side
  %em : Gc.Lt(2n+p, Nat.add(3n, Gc.Steps(_)))
  Sb.lt.shift(2n, p, Gc.Steps(Hp.Eng.max(g)), {==}, lt)

def goes.eq(+lq: Gc.Lim, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +xs: Gc.Tree, +fs: List<&2, Nt.Fun>, +f: Nt.Fn, +n0: Nat, +a: Nat, +c0: Nt.Ins, +ws: Words(), +side: He.Side(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs), +given: Given(lq, 1n+a, y, fs, x, xs, zs), +holds: Lo.Holds.all(xs, m, new, old, ks, ws), +en: {Gc.Tree.count(xs) == n0 : Nat}, +len: {Nv.Wds.length(ws) == n0 : Nat}, +small: Gc.Le(1n+a, U32.to_nat(Gc.Ask.most())), +found: {Nt.Fun.find(fs, f) == Some{Sl.Fun.of(1n+a, f, n0, c0)} : Maybe<&2, Nt.Fun>}, +p: Nat, +ys: Gc.Tree, +vs: Gc.Tree, +m2: Words(), +r2: Gc.Regs, +g2: Hp.Eng, +cs: Spots(), +ws2: Words(), +fc: {Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.collect(n0)}) == Some{Lq.Collect.fun(n0)} : Maybe<&2, Nt.Fun>}, +yes: {Nat.is_lt(Hp.Regs.lim(r), Nat.add(1n+a, Gc.Regs.hp(r))) == True{} : Bool}, +fits: {Nt.Nat.fits(Nat.add(1n+a, Gc.Regs.hp(r))) == True{} : Bool}, +rd: Ready(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, xs, 1n+a, 2n+p, p, Lq.Keep(x, Gc.Tree.count(ys), Gc.Tree.count(vs)), Ss.Here{m2, r2, g2, Nil{}, cs}, ws2, ws), +eq: {Leg.run(1n+p, Lq.Code.all(n0), Lq.Ls(ws, 1n+a, f, Nil{}), Lm.St(m, r, Fa.Eng(far, g), us), fs) == Leg.goto(p, Nt.Wd.hdr{0n, f}, ws2, Lm.St(m2, r2, Fa.Eng(far, g2), us)) : Nt.Res}) -> {Nt.Ins.run(2n+p, B.Head.ins(a, f, n0, c0), ws, Lm.St(m, r, Fa.Eng(far, g), us), fs) == Nt.Ins.run(p, c0, ws2, Lm.St(m2, r2, Fa.Eng(far, g2), us), fs) : Nt.Res}:
  ((+fine, _), _) = given
  (_, (+side2, (+room2, (_, (+len2, _))))) = rd
  +l2 = {Equal.trans(Nat, Nv.Wds.length(ws2), Gc.Tree.count(xs), n0, len2, en) : {Nv.Wds.length(ws2) == n0 : Nat}}
  Equal.trans(Nt.Res, Nt.Ins.run(2n+p, B.Head.ins(a, f, n0, c0), ws, Lm.St(m, r, Fa.Eng(far, g), us), fs), Leg.Last(Leg.goto(p, Nt.Wd.hdr{0n, f}, ws2, Lm.St(m2, r2, Fa.Eng(far, g2), us)), fs), Nt.Ins.run(p, c0, ws2, Lm.St(m2, r2, Fa.Eng(far, g2), us), fs), leg.eq(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, xs, fs, f, n0, a, c0, ws, side, given, holds, en, len, small, found, p, fc, yes, fits, Leg.goto(p, Nt.Wd.hdr{0n, f}, ws2, Lm.St(m2, r2, Fa.Eng(far, g2), us)), eq),
    goes.run(m2, r2, Fa.Eng(far, g2), us, n0, a, f, c0, ws2, fs, ask.fits(lq, y, max, q, us, ks, w, x, far, m2, r2, g2, Nil{}, cs, Lc.take(Lq.Keep(x, Gc.Tree.count(ys), Gc.Tree.count(vs)), zs), st, ps, fine, side2, 1n+a, small), room2, l2, found, p))

def goes.pass(+lq: Gc.Lim, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +xs: Gc.Tree, +fs: List<&2, Nt.Fun>, +f: Nt.Fn, +n0: Nat, +a: Nat, +c0: Nt.Ins, +ws: Words(), +side: He.Side(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs), +given: Given(lq, 1n+a, y, fs, x, xs, zs), +holds: Lo.Holds.all(xs, m, new, old, ks, ws), +en: {Gc.Tree.count(xs) == n0 : Nat}, +len: {Nv.Wds.length(ws) == n0 : Nat}, +small: Gc.Le(1n+a, U32.to_nat(Gc.Ask.most())), +found: {Nt.Fun.find(fs, f) == Some{Sl.Fun.of(1n+a, f, n0, c0)} : Maybe<&2, Nt.Fun>}, +p: Nat, +ys: Gc.Tree, +vs: Gc.Tree, +m2: Words(), +r2: Gc.Regs, +g2: Hp.Eng, +cs: Spots(), +ws2: Words(), +fc: {Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.collect(n0)}) == Some{Lq.Collect.fun(n0)} : Maybe<&2, Nt.Fun>}, +yes: {Nat.is_lt(Hp.Regs.lim(r), Nat.add(1n+a, Gc.Regs.hp(r))) == True{} : Bool}, +fits: {Nt.Nat.fits(Nat.add(1n+a, Gc.Regs.hp(r))) == True{} : Bool}, +rd: Ready(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, xs, 1n+a, 2n+p, p, Lq.Keep(x, Gc.Tree.count(ys), Gc.Tree.count(vs)), Ss.Here{m2, r2, g2, Nil{}, cs}, ws2, ws), +eq: {Leg.run(1n+p, Lq.Code.all(n0), Lq.Ls(ws, 1n+a, f, Nil{}), Lm.St(m, r, Fa.Eng(far, g), us), fs) == Leg.goto(p, Nt.Wd.hdr{0n, f}, ws2, Lm.St(m2, r2, Fa.Eng(far, g2), us)) : Nt.Res}, +h: P.Stop, k: P.Passes(p, c0, ws2, Lm.St(m2, r2, Fa.Eng(far, g2), us), fs, h)) -> P.Passes(2n+p, B.Head.ins(a, f, n0, c0), ws, Lm.St(m, r, Fa.Eng(far, g), us), fs, h):
  ((+fine, _), _) = given
  (_, (+side2, (+room2, (_, (+len2, _))))) = rd
  +l2 = {Equal.trans(Nat, Nv.Wds.length(ws2), Gc.Tree.count(xs), n0, len2, en) : {Nv.Wds.length(ws2) == n0 : Nat}}
  ask.pass(m, r, Fa.Eng(far, g), us, n0, a, f, c0, ws, fs, fits, yes, some.words(He.Own(q, us, ks, w, m, r, Lg.Most(g), He.Pages(far, g), 0n, Nt.Wd.none{}), m, r, Fa.Eng(far, g), us, n0, a, f, c0, ws, fs, {==}, len), len, fc, 1n+p, h, Leg.passes(1n+p, Lq.Code.all(n0), Lq.Ls(ws, 1n+a, f, Nil{}), Lm.St(m, r, Fa.Eng(far, g), us), fs, h,
    (%Equal.sym(Nt.Res, Leg.run(1n+p, Lq.Code.all(n0), Lq.Ls(ws, 1n+a, f, Nil{}), Lm.St(m, r, Fa.Eng(far, g), us), fs), Leg.goto(p, Nt.Wd.hdr{0n, f}, ws2, Lm.St(m2, r2, Fa.Eng(far, g2), us)), eq) : Leg.Hits(_, fs, h); goes.hits(m2, r2, Fa.Eng(far, g2), us, n0, a, f, c0, ws2, fs, ask.fits(lq, y, max, q, us, ks, w, x, far, m2, r2, g2, Nil{}, cs, Lc.take(Lq.Keep(x, Gc.Tree.count(ys), Gc.Tree.count(vs)), zs), st, ps, fine, side2, 1n+a, small), room2, l2, found, p, h, k))))

# the test of the room at the lane, which has it
def tested(+m: Words(), +r: Gc.Regs, +g: Hp.Eng, +us: Words(), +n0: Nat, +a: Nat, +f: Nt.Fn, +c0: Nt.Ins, +ws: Words(), +fs: List<&2, Nt.Fun>, +fits: {Nt.Nat.fits(Nat.add(1n+a, Gc.Regs.hp(r))) == True{} : Bool}, +room: Gc.Regs.room(r, 1n+a)) -> Co.Tested(B.Head.ins(a, f, n0, c0), c0, ws, Lm.St(m, r, g, us)):
  Inr{(Nt.Test.lt{}, (Nt.Exp.reg{Nt.Reg.lim()}, (Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.reg{Nt.Reg.hp()}, Nt.Exp.imm{Nt.Wd.num{1n+a}}}, (Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.collect(n0)}, Sl.Exp.locs(n0, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+a}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}])}, ({==}, Rx.room.test(m, r, g, us, a, ws, False{}, fits, no.lt(m, r, g, us, n0, a, f, c0, ws, fs, room)))))))}

def few.words(+lq: Gc.Lim, +m0: Nat, +y: Rt.Layout, +fs: List<&2, Nt.Fun>, +x: Nat, +xs: Gc.Tree, +zs: Gc.Tree, +n0: Nat, +en: {Gc.Tree.count(xs) == n0 : Nat}, given: Given(lq, m0, y, fs, x, xs, zs)) -> Gc.Le(n0, Nu.n40()):
  (_, ((h, _), _)) = given
  %en : Gc.Le(_, Nu.n40())
  h

def goes.came(+lq: Gc.Lim, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +xs: Gc.Tree, +fs: List<&2, Nt.Fun>, +f: Nt.Fn, +n0: Nat, +a: Nat, +c0: Nt.Ins, +ws: Words(), +side: He.Side(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs), +given: Given(lq, 1n+a, y, fs, x, xs, zs), +holds: Lo.Holds.all(xs, m, new, old, ks, ws), +en: {Gc.Tree.count(xs) == n0 : Nat}, +len: {Nv.Wds.length(ws) == n0 : Nat}, +small: Gc.Le(1n+a, U32.to_nat(Gc.Ask.most())), +found: {Nt.Fun.find(fs, f) == Some{Sl.Fun.of(1n+a, f, n0, c0)} : Maybe<&2, Nt.Fun>}, +p: Nat, +ys: Gc.Tree, +vs: Gc.Tree, +m2: Words(), +r2: Gc.Regs, +g2: Hp.Eng, +cs: Spots(), +ws2: Words(), +fc: {Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.collect(n0)}) == Some{Lq.Collect.fun(n0)} : Maybe<&2, Nt.Fun>}, +yes: {Nat.is_lt(Hp.Regs.lim(r), Nat.add(1n+a, Gc.Regs.hp(r))) == True{} : Bool}, +fits: {Nt.Nat.fits(Nat.add(1n+a, Gc.Regs.hp(r))) == True{} : Bool}, +rd: Ready(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, xs, 1n+a, 2n+p, p, Lq.Keep(x, Gc.Tree.count(ys), Gc.Tree.count(vs)), Ss.Here{m2, r2, g2, Nil{}, cs}, ws2, ws), +eq: {Leg.run(1n+p, Lq.Code.all(n0), Lq.Ls(ws, 1n+a, f, Nil{}), Lm.St(m, r, Fa.Eng(far, g), us), fs) == Leg.goto(p, Nt.Wd.hdr{0n, f}, ws2, Lm.St(m2, r2, Fa.Eng(far, g2), us)) : Nt.Res}) -> Came(fs, us, far, 2n+p, f, B.Head.ins(a, f, n0, c0), c0, ws, Ss.Here{m, r, g, new, old}, p, ws2, Ss.Here{m2, r2, g2, Nil{}, cs}):
  ((+fine, _), _) = given
  (_, (+side2, (+room2, (_, (+len2, _))))) = rd
  +l2 = {Equal.trans(Nat, Nv.Wds.length(ws2), Gc.Tree.count(xs), n0, len2, en) : {Nv.Wds.length(ws2) == n0 : Nat}}
  (Inr{(Co.asks(1n+p, Nt.Test.lt{}, Nt.Exp.reg{Nt.Reg.lim()}, Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.reg{Nt.Reg.hp()}, Nt.Exp.imm{Nt.Wd.num{1n+a}}}, Nt.Fn.rt{Sl.Rt.collect(n0)}, Sl.Exp.locs(n0, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+a}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}]), c0, ws, Lm.St(m, r, Fa.Eng(far, g), us), fs, P.Stop{p, f, ws2, Lm.St(m2, r2, Fa.Eng(far, g2), us)}, Lq.Ls(ws, 1n+a, f, Nil{}), Rx.room.test(m, r, Fa.Eng(far, g), us, a, ws, True{}, fits, yes), some.words(He.Own(q, us, ks, w, m, r, Lg.Most(g), He.Pages(far, g), 0n, Nt.Wd.none{}), m, r, Fa.Eng(far, g), us, n0, a, f, c0, ws, fs, {==}, len),
    (Lq.Code.all(n0), (code.is(Nt.Fn.rt{Sl.Rt.collect(n0)}, 2n+n0, Lq.Code.all(n0), Lq.Ls(ws, 1n+a, f, Nil{}), fs, fc, Lx.len.two(ws, n0, Nt.Wd.num{1n+a}, Nt.Wd.hdr{0n, f}, len)), (False{}, Co.collects(1n+p, n0, Lq.Ls(ws, 1n+a, f, Nil{}), Lm.St(m, r, Fa.Eng(far, g), us), fs, given.still(lq, 1n+a, y, fs, x, xs, zs, given), p, f, ws2, Lm.St(m2, r2, Fa.Eng(far, g2), us), B.Head.ins(a, f, n0, c0), eq, code.is(f, n0, B.Head.ins(a, f, n0, c0), ws2, fs, found, l2)))))), Tk.twice(p, n0, a, f, c0, ws, Lm.St(m, r, Fa.Eng(far, g), us), fs, len, few.words(lq, 1n+a, y, fs, x, xs, zs, n0, en, given), Rx.room.test(m, r, Fa.Eng(far, g), us, a, ws, True{}, fits, yes), some.words(He.Own(q, us, ks, w, m, r, Lg.Most(g), He.Pages(far, g), 0n, Nt.Wd.none{}), m, r, Fa.Eng(far, g), us, n0, a, f, c0, ws, fs, {==}, len), code.is(Nt.Fn.rt{Sl.Rt.collect(n0)}, 2n+n0, Lq.Code.all(n0), Lq.Ls(ws, 1n+a, f, Nil{}), fs, fc, Lx.len.two(ws, n0, Nt.Wd.num{1n+a}, Nt.Wd.hdr{0n, f}, len)), ws2, Lm.St(m2, r2, Fa.Eng(far, g2), us), B.Head.ins(a, f, n0, c0), eq, code.is(f, n0, B.Head.ins(a, f, n0, c0), ws2, fs, found, l2)))},
    tested(m2, r2, Fa.Eng(far, g2), us, n0, a, f, c0, ws2, fs, ask.fits(lq, y, max, q, us, ks, w, x, far, m2, r2, g2, Nil{}, cs, Lc.take(Lq.Keep(x, Gc.Tree.count(ys), Gc.Tree.count(vs)), zs), st, ps, fine, side2, 1n+a, small), room2))

def full.stop(+lq: Gc.Lim, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +xs: Gc.Tree, +fs: List<&2, Nt.Fun>, +f: Nt.Fn, +n0: Nat, +a: Nat, +c0: Nt.Ins, +ws: Words(), +side: He.Side(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs), +given: Given(lq, 1n+a, y, fs, x, xs, zs), +holds: Lo.Holds.all(xs, m, new, old, ks, ws), +en: {Gc.Tree.count(xs) == n0 : Nat}, +len: {Nv.Wds.length(ws) == n0 : Nat}, +small: Gc.Le(1n+a, U32.to_nat(Gc.Ask.most())), +found: {Nt.Fun.find(fs, f) == Some{Sl.Fun.of(1n+a, f, n0, c0)} : Maybe<&2, Nt.Fun>}, +p: Nat, +ys: Gc.Tree, +vs: Gc.Tree, +m2: Words(), +r2: Gc.Regs, +g2: Hp.Eng, +fc: {Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.collect(n0)}) == Some{Lq.Collect.fun(n0)} : Maybe<&2, Nt.Fun>}, +yes: {Nat.is_lt(Hp.Regs.lim(r), Nat.add(1n+a, Gc.Regs.hp(r))) == True{} : Bool}, +fits: {Nt.Nat.fits(Nat.add(1n+a, Gc.Regs.hp(r))) == True{} : Bool}, +eq: {Leg.run(1n+p, Lq.Code.all(n0), Lq.Ls(ws, 1n+a, f, Nil{}), Lm.St(m, r, Fa.Eng(far, g), us), fs) == Leg.done(Nt.Status.memory(), Lm.St(m2, r2, Fa.Eng(far, g2), us)) : Nt.Res}) -> Co.Stopped(fs, 2n+p, B.Head.ins(a, f, n0, c0), ws, Lm.St(m, r, Fa.Eng(far, g), us), Lm.St(m2, r2, Fa.Eng(far, g2), us)):
  (1n+p, (Nt.Fn.rt{Sl.Rt.collect(n0)}, (Lq.Ls(ws, 1n+a, f, Nil{}), (Lq.Code.all(n0), ((Co.asks(1n+p, Nt.Test.lt{}, Nt.Exp.reg{Nt.Reg.lim()}, Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.reg{Nt.Reg.hp()}, Nt.Exp.imm{Nt.Wd.num{1n+a}}}, Nt.Fn.rt{Sl.Rt.collect(n0)}, Sl.Exp.locs(n0, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+a}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}]), c0, ws, Lm.St(m, r, Fa.Eng(far, g), us), fs, P.Stop{1n+p, Nt.Fn.rt{Sl.Rt.collect(n0)}, Lq.Ls(ws, 1n+a, f, Nil{}), Lm.St(m, r, Fa.Eng(far, g), us)}, Lq.Ls(ws, 1n+a, f, Nil{}), Rx.room.test(m, r, Fa.Eng(far, g), us, a, ws, True{}, fits, yes), some.words(He.Own(q, us, ks, w, m, r, Lg.Most(g), He.Pages(far, g), 0n, Nt.Wd.none{}), m, r, Fa.Eng(far, g), us, n0, a, f, c0, ws, fs, {==}, len), (Lq.Code.all(n0), (code.is(Nt.Fn.rt{Sl.Rt.collect(n0)}, 2n+n0, Lq.Code.all(n0), Lq.Ls(ws, 1n+a, f, Nil{}), fs, fc, Lx.len.two(ws, n0, Nt.Wd.num{1n+a}, Nt.Wd.hdr{0n, f}, len)), (True{}, {==})))), Tk.once(1n+p, n0, a, f, c0, ws, Lm.St(m, r, Fa.Eng(far, g), us), fs, len, few.words(lq, 1n+a, y, fs, x, xs, zs, n0, en, given), Rx.room.test(m, r, Fa.Eng(far, g), us, a, ws, True{}, fits, yes), some.words(He.Own(q, us, ks, w, m, r, Lg.Most(g), He.Pages(far, g), 0n, Nt.Wd.none{}), m, r, Fa.Eng(far, g), us, n0, a, f, c0, ws, fs, {==}, len), code.is(Nt.Fn.rt{Sl.Rt.collect(n0)}, 2n+n0, Lq.Code.all(n0), Lq.Ls(ws, 1n+a, f, Nil{}), fs, fc, Lx.len.two(ws, n0, Nt.Wd.num{1n+a}, Nt.Wd.hdr{0n, f}, len)))), (code.is(Nt.Fn.rt{Sl.Rt.collect(n0)}, 2n+n0, Lq.Code.all(n0), Lq.Ls(ws, 1n+a, f, Nil{}), fs, fc, Lx.len.two(ws, n0, Nt.Wd.num{1n+a}, Nt.Wd.hdr{0n, f}, len)), Co.ends(1n+p, Lq.Code.all(n0), Lq.Ls(ws, 1n+a, f, Nil{}), Lm.St(m, r, Fa.Eng(far, g), us), fs, Nt.Status.memory(), Lm.St(m2, r2, Fa.Eng(far, g2), us), eq)))))))

# after the collection: e is its end
def after(e: Lc.End, +lq: Gc.Lim, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +xs: Gc.Tree, +fs: List<&2, Nt.Fun>, +f: Nt.Fn, +n0: Nat, +a: Nat, +c0: Nt.Ins, +ws: Words(), +side: He.Side(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs), +given: Given(lq, 1n+a, y, fs, x, xs, zs), +holds: Lo.Holds.all(xs, m, new, old, ks, ws), +en: {Gc.Tree.count(xs) == n0 : Nat}, +len: {Nv.Wds.length(ws) == n0 : Nat}, +small: Gc.Le(1n+a, U32.to_nat(Gc.Ask.most())), +found: {Nt.Fun.find(fs, f) == Some{Sl.Fun.of(1n+a, f, n0, c0)} : Maybe<&2, Nt.Fun>}, -G: Data, +p: Nat, +ds: Blks(), +ys: Gc.Tree, +vs: Gc.Tree, +fl: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, max), +rx: A.Rep(ds, xs, ys), +rz: A.Rep(ds, zs, vs), +sx: Lc.Sees.all(ys, m, new, old, ks, ws), +sz: He.Seen(ks, w, x, m, new, old, vs), +ey: {Gc.Tree.count(ys) == n0 : Nat},
  +fc: {Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.collect(n0)}) == Some{Lq.Collect.fun(n0)} : Maybe<&2, Nt.Fun>}, +yes: {Nat.is_lt(Hp.Regs.lim(r), Nat.add(1n+a, Gc.Regs.hp(r))) == True{} : Bool}, +fits: {Nt.Nat.fits(Nat.add(1n+a, Gc.Regs.hp(r))) == True{} : Bool}, +fin: Lc.End.is(y, q, lq, ks, w, x, m, g, ws, ys, vs, 1n+a, ds, e),
  rn: Gc.Runs(p, Hp.Eng.max(g), Leg.run(1n+p, Lq.Code.all(n0), Lq.Ls(ws, 1n+a, f, Nil{}), Lm.St(m, r, Fa.Eng(far, g), us), fs), Ls.End.res(far, e, us, p, f)), few: ({Nt.Ins.run(2n+p, B.Head.ins(a, f, n0, c0), ws, Lm.St(m, r, Fa.Eng(far, g), us), fs) == Nt.Res.more{} : Nt.Res} -> Gc.Lt(2n+p, Nat.add(3n, Gc.Steps(max))) -> G), full: (@+s: Nt.State -> {Nt.Ins.run(2n+p, B.Head.ins(a, f, n0, c0), ws, Lm.St(m, r, Fa.Eng(far, g), us), fs) == Nt.Res.ret{Nt.Status.memory(), s} : Nt.Res} -> {Hp.Lim.is_none(lq) == True{} : Bool} -> Co.Stopped(fs, 2n+p, B.Head.ins(a, f, n0, c0), ws, Lm.St(m, r, Fa.Eng(far, g), us), s) -> G), go: Goes(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, xs, fs, ws, 2n+p, 1n+a, f, B.Head.ins(a, f, n0, c0), c0, G)) -> G:
  match e fin rn:
    case Lc.End.goes{+m2, +r2, +g2, +cs, +ws2, +ys1, +vs1} +fin1 Inl{+eq}:
      +l2 = {Ss.Here{m2, r2, g2, Nil{}, cs} : Ss.Here}
      +lx = {Equal.trans(Nat, Nv.Wds.length(ws), n0, Gc.Tree.count(xs), len, Equal.sym(Nat, Gc.Tree.count(xs), n0, en)) : {Nv.Wds.length(ws) == Gc.Tree.count(xs) : Nat}}
      +rd = {land(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, xs, ds, ys, vs, ws, 1n+a, 2n+p, p, (L.le.up(2n, p), K.le.refl(2n+p)), lx, side, given.pure(lq, 1n+a, y, fs, x, xs, zs, given), given.watch(lq, 1n+a, y, fs, x, xs, zs, given), fl, rx, rz, sx, sz, m2, r2, g2, cs, ws2, ys1, vs1, fin1) : Ready(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, xs, 1n+a, 2n+p, p, Lq.Keep(x, Gc.Tree.count(ys), Gc.Tree.count(vs)), l2, ws2, ws)}
      go(p)(Lq.Keep(x, Gc.Tree.count(ys), Gc.Tree.count(vs)))(l2)(ws2)(rd)(goes.eq(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, xs, fs, f, n0, a, c0, ws, side, given, holds, en, len, small, found, p, ys, vs, m2, r2, g2, cs, ws2, fc, yes, fits, rd, eq))(goes.came(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, xs, fs, f, n0, a, c0, ws, side, given, holds, en, len, small, found, p, ys, vs, m2, r2, g2, cs, ws2, fc, yes, fits, rd, eq))(+h => k => goes.pass(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, xs, fs, f, n0, a, c0, ws, side, given, holds, en, len, small, found, p, ys, vs, m2, r2, g2, cs, ws2, fc, yes, fits, rd, eq, h, k))
    case Lc.End.full{+m2, +r2, +g2} Tuple{_, Tuple{+no9, _}} Inl{+eq}:
      full(Lm.St(m2, r2, Fa.Eng(far, g2), us))(leg.eq(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, xs, fs, f, n0, a, c0, ws, side, given, holds, en, len, small, found, p, fc, yes, fits, Leg.done(Nt.Status.memory(), Lm.St(m2, r2, Fa.Eng(far, g2), us)), eq))(no9)(full.stop(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, xs, fs, f, n0, a, c0, ws, side, given, holds, en, len, small, found, p, ys, vs, m2, r2, g2, fc, yes, fits, eq))
    case +e0 _ Inr{Tuple{+more, +lt}}:
      few(leg.eq(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, xs, fs, f, n0, a, c0, ws, side, given, holds, en, len, small, found, p, fc, yes, fits, Nt.Res.more{}, more))(steps.few(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, side, p, lt))

def ys.count(+m: Words(), +new: Spots(), +old: Spots(), +ks: Spots(), +ws: Words(), +ys: Gc.Tree, +n0: Nat, +len: {Nv.Wds.length(ws) == n0 : Nat}, sx: Lc.Sees.all(ys, m, new, old, ks, ws)) -> {Gc.Tree.count(ys) == n0 : Nat}:
  Equal.trans(Nat, Gc.Tree.count(ys), Nv.Wds.length(ws), n0, Equal.sym(Nat, Nv.Wds.length(ws), Gc.Tree.count(ys), Ro.all.count(ys, m, new, old, ks, ws, sx)), len)

def collector(+lq: Gc.Lim, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +xs: Gc.Tree, +fs: List<&2, Nt.Fun>, +f: Nt.Fn, +n0: Nat, +a: Nat, +c0: Nt.Ins, +ws: Words(), +side: He.Side(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs), +given: Given(lq, 1n+a, y, fs, x, xs, zs), +holds: Lo.Holds.all(xs, m, new, old, ks, ws), +en: {Gc.Tree.count(xs) == n0 : Nat}, +len: {Nv.Wds.length(ws) == n0 : Nat}, +small: Gc.Le(1n+a, U32.to_nat(Gc.Ask.most())), +found: {Nt.Fun.find(fs, f) == Some{Sl.Fun.of(1n+a, f, n0, c0)} : Maybe<&2, Nt.Fun>}) -> {Nt.Fun.find(fs, Nt.Fn.rt{Sl.Rt.collect(n0)}) == Some{Lq.Collect.fun(n0)} : Maybe<&2, Nt.Fun>}:
  ((_, (_, (+lin, _))), _) = given
  Lf.found(y, fs, lin, n0, few.words(lq, 1n+a, y, fs, x, xs, zs, n0, en, given))

# the collection
def collect(+lq: Gc.Lim, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +xs: Gc.Tree, +fs: List<&2, Nt.Fun>, +f: Nt.Fn, +n0: Nat, +a: Nat, +c0: Nt.Ins, +ws: Words(), +side: He.Side(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs), +given: Given(lq, 1n+a, y, fs, x, xs, zs), +holds: Lo.Holds.all(xs, m, new, old, ks, ws), +en: {Gc.Tree.count(xs) == n0 : Nat}, +len: {Nv.Wds.length(ws) == n0 : Nat}, +small: Gc.Le(1n+a, U32.to_nat(Gc.Ask.most())), +found: {Nt.Fun.find(fs, f) == Some{Sl.Fun.of(1n+a, f, n0, c0)} : Maybe<&2, Nt.Fun>}, +ds: Blks(), +ys: Gc.Tree, +vs: Gc.Tree, +fl: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, max), +rx: A.Rep(ds, xs, ys), +rz: A.Rep(ds, zs, vs), +sx: Lc.Sees.all(ys, m, new, old, ks, ws), +sz: He.Seen(ks, w, x, m, new, old, vs)) -> Ls.Collected(far, y, q, lq, ks, us, fs, w, x, m, r, g, ws, ys, vs, 1n+a, f, ds):
  (+place, (_, (+fit, ((+end, (+eng, +least)), ((+fo, _), (+em, (_, (_, +li)))))))) = side
  ((+fine, (+wide, (+lin, +has))), ((_, +hx), (+pure, (+pz, (_, +ct))))) = given
  (_, (+mk, +sv)) = sz
  +ey = {ys.count(m, new, old, ks, ws, ys, n0, len, sx) : {Gc.Tree.count(ys) == n0 : Nat}}
  +hn = {(%Equal.sym(Nat, Gc.Tree.count(ys), n0, ey) : Gc.Le(_, Nu.n40()); few.words(lq, 1n+a, y, fs, x, xs, zs, n0, en, given)) : Gc.Le(Gc.Tree.count(ys), Nu.n40())}
  collect.few(far, y, q, lq, ks, us, fs, w, x, ys, vs, 1n+a, f, ds, m, r, g, new, old, ws, (fine, (wide, ((lin, Lf.found(y, fs, lin, Gc.Tree.count(ys), hn)), ((hn, (hx, few.kept(lq, x, xs, zs, 1n+a, ds, vs, hx, rz, ct))), (Lm.asked.of(lq, xs, 1n+a, asked.of(lq, x, xs, zs, 1n+a, ct)), small))))), place,
    (fit, (end, (eng, (least, (li, (mk, (sv, sx))))))), ((%Equal.sym(Nat, Hp.Eng.max(g), max, em) : A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, _); fl), (Ak.rep.valid(ds, xs, ys, pure, rx), Ak.rep.valid(ds, zs, vs, pz, rz))), has, fo, enough.of(lq, x, w, m, ws, xs, zs, 1n+a, ds, ys, vs, rx, rz, ct))

def runs.at(+lq: Gc.Lim, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +xs: Gc.Tree, +fs: List<&2, Nt.Fun>, +f: Nt.Fn, +n0: Nat, +a: Nat, +c0: Nt.Ins, +ws: Words(), +side: He.Side(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs), +given: Given(lq, 1n+a, y, fs, x, xs, zs), +holds: Lo.Holds.all(xs, m, new, old, ks, ws), +en: {Gc.Tree.count(xs) == n0 : Nat}, +len: {Nv.Wds.length(ws) == n0 : Nat}, +small: Gc.Le(1n+a, U32.to_nat(Gc.Ask.most())), +found: {Nt.Fun.find(fs, f) == Some{Sl.Fun.of(1n+a, f, n0, c0)} : Maybe<&2, Nt.Fun>}, +p: Nat, +ys: Gc.Tree, +ey: {Gc.Tree.count(ys) == n0 : Nat}, +res: Nt.Res, h: Gc.Runs(p, Hp.Eng.max(g), Leg.run(1n+p, Lq.Code.all(Gc.Tree.count(ys)), Lq.Ls(ws, 1n+a, f, Nil{}), Lm.St(m, r, Fa.Eng(far, g), us), fs), res)) -> Gc.Runs(p, Hp.Eng.max(g), Leg.run(1n+p, Lq.Code.all(n0), Lq.Ls(ws, 1n+a, f, Nil{}), Lm.St(m, r, Fa.Eng(far, g), us), fs), res):
  %ey : Gc.Runs(p, Hp.Eng.max(g), Leg.run(1n+p, Lq.Code.all(_), Lq.Ls(ws, 1n+a, f, Nil{}), Lm.St(m, r, Fa.Eng(far, g), us), fs), res)
  h

def ask.col(+lq: Gc.Lim, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +xs: Gc.Tree, +fs: List<&2, Nt.Fun>, +f: Nt.Fn, +n0: Nat, +a: Nat, +c0: Nt.Ins, +ws: Words(), +side: He.Side(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs), +given: Given(lq, 1n+a, y, fs, x, xs, zs), +holds: Lo.Holds.all(xs, m, new, old, ks, ws), +en: {Gc.Tree.count(xs) == n0 : Nat}, +len: {Nv.Wds.length(ws) == n0 : Nat}, +small: Gc.Le(1n+a, U32.to_nat(Gc.Ask.most())), +found: {Nt.Fun.find(fs, f) == Some{Sl.Fun.of(1n+a, f, n0, c0)} : Maybe<&2, Nt.Fun>}, -G: Data, +p: Nat, +ds: Blks(), +ys: Gc.Tree, +vs: Gc.Tree, +fl: A.Flat.is(Nt.Mem.get(m, Nt.Flat.at()), ds, max), +rx: A.Rep(ds, xs, ys), +rz: A.Rep(ds, zs, vs), +sx: Lc.Sees.all(ys, m, new, old, ks, ws), +sz: He.Seen(ks, w, x, m, new, old, vs), +yes: {Nat.is_lt(Hp.Regs.lim(r), Nat.add(1n+a, Gc.Regs.hp(r))) == True{} : Bool}, col: Ls.Collected(far, y, q, lq, ks, us, fs, w, x, m, r, g, ws, ys, vs, 1n+a, f, ds), few: ({Nt.Ins.run(2n+p, B.Head.ins(a, f, n0, c0), ws, Lm.St(m, r, Fa.Eng(far, g), us), fs) == Nt.Res.more{} : Nt.Res} -> Gc.Lt(2n+p, Nat.add(3n, Gc.Steps(max))) -> G), full: (@+s: Nt.State -> {Nt.Ins.run(2n+p, B.Head.ins(a, f, n0, c0), ws, Lm.St(m, r, Fa.Eng(far, g), us), fs) == Nt.Res.ret{Nt.Status.memory(), s} : Nt.Res} -> {Hp.Lim.is_none(lq) == True{} : Bool} -> Co.Stopped(fs, 2n+p, B.Head.ins(a, f, n0, c0), ws, Lm.St(m, r, Fa.Eng(far, g), us), s) -> G), go: Goes(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, xs, fs, ws, 2n+p, 1n+a, f, B.Head.ins(a, f, n0, c0), c0, G)) -> G:
  match col:
    case Tuple{+e, Tuple{+fin, runs}}:
      +ey = {ys.count(m, new, old, ks, ws, ys, n0, len, sx) : {Gc.Tree.count(ys) == n0 : Nat}}
      after(e, lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, xs, fs, f, n0, a, c0, ws, side, given, holds, en, len, small, found, G, p, ds, ys, vs, fl, rx, rz, sx, sz, ey, collector(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, xs, fs, f, n0, a, c0, ws, side, given, holds, en, len, small, found), yes, ask.fits(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, given.fine(lq, 1n+a, y, fs, x, xs, zs, given), side, 1n+a, small), fin, runs.at(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, xs, fs, f, n0, a, c0, ws, side, given, holds, en, len, small, found, p, ys, ey, Ls.End.res(far, e, us, p, f), runs(p)), few, full, go)

def ask.two(+lq: Gc.Lim, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +xs: Gc.Tree, +fs: List<&2, Nt.Fun>, +f: Nt.Fn, +n0: Nat, +a: Nat, +c0: Nt.Ins, +ws: Words(), +side: He.Side(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs), +given: Given(lq, 1n+a, y, fs, x, xs, zs), +holds: Lo.Holds.all(xs, m, new, old, ks, ws), +en: {Gc.Tree.count(xs) == n0 : Nat}, +len: {Nv.Wds.length(ws) == n0 : Nat}, +small: Gc.Le(1n+a, U32.to_nat(Gc.Ask.most())), +found: {Nt.Fun.find(fs, f) == Some{Sl.Fun.of(1n+a, f, n0, c0)} : Maybe<&2, Nt.Fun>}, -G: Data, +p: Nat, ro: Roots(ks, w, x, m, new, old, max, zs, xs, ws), +yes: {Nat.is_lt(Hp.Regs.lim(r), Nat.add(1n+a, Gc.Regs.hp(r))) == True{} : Bool}, few: ({Nt.Ins.run(2n+p, B.Head.ins(a, f, n0, c0), ws, Lm.St(m, r, Fa.Eng(far, g), us), fs) == Nt.Res.more{} : Nt.Res} -> Gc.Lt(2n+p, Nat.add(3n, Gc.Steps(max))) -> G), full: (@+s: Nt.State -> {Nt.Ins.run(2n+p, B.Head.ins(a, f, n0, c0), ws, Lm.St(m, r, Fa.Eng(far, g), us), fs) == Nt.Res.ret{Nt.Status.memory(), s} : Nt.Res} -> {Hp.Lim.is_none(lq) == True{} : Bool} -> Co.Stopped(fs, 2n+p, B.Head.ins(a, f, n0, c0), ws, Lm.St(m, r, Fa.Eng(far, g), us), s) -> G), go: Goes(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, xs, fs, ws, 2n+p, 1n+a, f, B.Head.ins(a, f, n0, c0), c0, G)) -> G:
  match ro:
    case Tuple{+ds, Tuple{+fl, Tuple{Tuple{+ys, Tuple{+rx, +sx}}, Tuple{+vs, Tuple{+rz, +sz}}}}}:
      ask.col(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, xs, fs, f, n0, a, c0, ws, side, given, holds, en, len, small, found, G, p, ds, ys, vs, fl, rx, rz, sx, sz, yes, collect(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, xs, fs, f, n0, a, c0, ws, side, given, holds, en, len, small, found, ds, ys, vs, fl, rx, rz, sx, sz), few, full, go)

def place.base(+lq: Gc.Lim, +y: Rt.Layout, +q: R.Places, +ks: Spots(), +us: Words(), +w: Nat, +most: Nat, place: Lc.Place(y, q, lq, ks, us, w, most)) -> {Nt.Wds.get(us, 11n) == Some{Nt.Wd.adr{Nat.add(Rl.Watch.back(), w)}} : Maybe<&2, Nt.Wd>}:
  ((_, (_, (e, _))), _) = place
  e

def place.four(+lq: Gc.Lim, +y: Rt.Layout, +q: R.Places, +ks: Spots(), +us: Words(), +w: Nat, +most: Nat, place: Lc.Place(y, q, lq, ks, us, w, most)) -> Gc.Le(4n, w):
  (_, (_, ((e, _), _))) = place
  e

# with one step the collector does not start
def ask.one(+lq: Gc.Lim, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +xs: Gc.Tree, +fs: List<&2, Nt.Fun>, +f: Nt.Fn, +n0: Nat, +a: Nat, +c0: Nt.Ins, +ws: Words(), +side: He.Side(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs), +given: Given(lq, 1n+a, y, fs, x, xs, zs), +holds: Lo.Holds.all(xs, m, new, old, ks, ws), +en: {Gc.Tree.count(xs) == n0 : Nat}, +len: {Nv.Wds.length(ws) == n0 : Nat}, +small: Gc.Le(1n+a, U32.to_nat(Gc.Ask.most())), +found: {Nt.Fun.find(fs, f) == Some{Sl.Fun.of(1n+a, f, n0, c0)} : Maybe<&2, Nt.Fun>}, +yes: {Nat.is_lt(Hp.Regs.lim(r), Nat.add(1n+a, Gc.Regs.hp(r))) == True{} : Bool}, ro: Roots(ks, w, x, m, new, old, max, zs, xs, ws)) -> {Nt.Ins.run(1n, B.Head.ins(a, f, n0, c0), ws, Lm.St(m, r, Fa.Eng(far, g), us), fs) == Nt.Res.more{} : Nt.Res}:
  (+place, (_, (+fit, ((+end, (+eng, _)), ((+fo, _), _))))) = side
  ((+fine, _), ((_, +hx), _)) = given
  (_, (_, (_, (+vs, (_, (_, (+mk, _))))))) = ro
  +e11 = place.base(lq, y, q, ks, us, w, Lg.Most(g), place)
  +four = place.four(lq, y, q, ks, us, w, Lg.Most(g), place)
  +be = {K.le.trans(Nat.add(Rl.Watch.back(), w), Gc.Regs.end(r), Fa.Top(far, g), base.end(lq, y, q, r, new, old, ks, us, w, Lg.Most(g), place, fit), Fa.end.le(far, g, Gc.Regs.end(r), end, fo)) : Gc.Le(Nat.add(Rl.Watch.back(), w), Fa.Top(far, g))}
  Equal.trans(Nt.Res, Nt.Ins.run(1n, B.Head.ins(a, f, n0, c0), ws, Lm.St(m, r, Fa.Eng(far, g), us), fs), Nt.Ins.run(0n, Lq.Code.all(n0), Lq.Ls(ws, 1n+a, f, Nil{}), Lm.St(m, r, Fa.Eng(far, g), us), fs), Nt.Res.more{}, ask.run(m, r, Fa.Eng(far, g), us, n0, a, f, c0, ws, fs, ask.fits(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, fine, side, 1n+a, small), yes, some.words(He.Own(q, us, ks, w, m, r, Lg.Most(g), He.Pages(far, g), 0n, Nt.Wd.none{}), m, r, Fa.Eng(far, g), us, n0, a, f, c0, ws, fs, {==}, len), len, collector(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, xs, fs, f, n0, a, c0, ws, side, given, holds, en, len, small, found), 0n),
    Ll.zero(n0, ws, len, 1n+a, f, w, Gc.Tree.count(vs), x, m, r, Fa.Eng(far, g), us, fs, Fa.Top(far, g), {==}, Fa.cap(far, g, eng, fo), be, K.le.trans(2n, 4n, w, {==}, four), e11, mk, Lcd.x.le(x, hx), Lcd.room.sub(n0, x, few.words(lq, 1n+a, y, fs, x, xs, zs, n0, en, given), hx)))

def ask.at(n: Nat, +lq: Gc.Lim, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +xs: Gc.Tree, +fs: List<&2, Nt.Fun>, +f: Nt.Fn, +n0: Nat, +a: Nat, +c0: Nt.Ins, +ws: Words(), +side: He.Side(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs), +given: Given(lq, 1n+a, y, fs, x, xs, zs), +holds: Lo.Holds.all(xs, m, new, old, ks, ws), +en: {Gc.Tree.count(xs) == n0 : Nat}, +len: {Nv.Wds.length(ws) == n0 : Nat}, +small: Gc.Le(1n+a, U32.to_nat(Gc.Ask.most())), +found: {Nt.Fun.find(fs, f) == Some{Sl.Fun.of(1n+a, f, n0, c0)} : Maybe<&2, Nt.Fun>}, -G: Data, +yes: {Nat.is_lt(Hp.Regs.lim(r), Nat.add(1n+a, Gc.Regs.hp(r))) == True{} : Bool}, few: ({Nt.Ins.run(n, B.Head.ins(a, f, n0, c0), ws, Lm.St(m, r, Fa.Eng(far, g), us), fs) == Nt.Res.more{} : Nt.Res} -> Gc.Lt(n, Nat.add(3n, Gc.Steps(max))) -> G), full: (@+s: Nt.State -> {Nt.Ins.run(n, B.Head.ins(a, f, n0, c0), ws, Lm.St(m, r, Fa.Eng(far, g), us), fs) == Nt.Res.ret{Nt.Status.memory(), s} : Nt.Res} -> {Hp.Lim.is_none(lq) == True{} : Bool} -> Co.Stopped(fs, n, B.Head.ins(a, f, n0, c0), ws, Lm.St(m, r, Fa.Eng(far, g), us), s) -> G), go: Goes(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, xs, fs, ws, n, 1n+a, f, B.Head.ins(a, f, n0, c0), c0, G)) -> G:
  match n few full go:
    case 0n few0 _ _:
      few0(Sr.run.if(0n, True{}, Nt.Test.lt{}, Nt.Exp.reg{Nt.Reg.lim()}, Nt.Exp.op{Nt.Op.plus{}, Nt.Exp.reg{Nt.Reg.hp()}, Nt.Exp.imm{Nt.Wd.num{1n+a}}}, Nt.Ins.jump{Nt.Fn.rt{Sl.Rt.collect(n0)}, Sl.Exp.locs(n0, 0n, [Nt.Exp.imm{Nt.Wd.num{1n+a}}, Nt.Exp.imm{Nt.Wd.hdr{0n, f}}])}, c0, ws, Lm.St(m, r, Fa.Eng(far, g), us), fs, Rx.room.test(m, r, Fa.Eng(far, g), us, a, ws, True{}, ask.fits(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, given.fine(lq, 1n+a, y, fs, x, xs, zs, given), side, 1n+a, small), yes)))({==})
    case 1n few0 _ _:
      few0(ask.one(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, xs, fs, f, n0, a, c0, ws, side, given, holds, en, len, small, found, yes, roots(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, xs, ws, side, holds)))({==})
    case 2n+(+p) few0 full0 go0:
      ask.two(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, xs, fs, f, n0, a, c0, ws, side, given, holds, en, len, small, found, G, p, roots(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, xs, ws, side, holds), yes, few0, full0, go0)

def ask.if(b: Bool, +lq: Gc.Lim, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +xs: Gc.Tree, +fs: List<&2, Nt.Fun>, +f: Nt.Fn, +n0: Nat, +a: Nat, +c0: Nt.Ins, +ws: Words(), +side: He.Side(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs), +given: Given(lq, 1n+a, y, fs, x, xs, zs), +holds: Lo.Holds.all(xs, m, new, old, ks, ws), +en: {Gc.Tree.count(xs) == n0 : Nat}, +len: {Nv.Wds.length(ws) == n0 : Nat}, +small: Gc.Le(1n+a, U32.to_nat(Gc.Ask.most())), +found: {Nt.Fun.find(fs, f) == Some{Sl.Fun.of(1n+a, f, n0, c0)} : Maybe<&2, Nt.Fun>}, -G: Data, +n: Nat, +e: {Nat.is_lt(Hp.Regs.lim(r), Nat.add(1n+a, Gc.Regs.hp(r))) == b : Bool}, few: ({Nt.Ins.run(n, B.Head.ins(a, f, n0, c0), ws, Lm.St(m, r, Fa.Eng(far, g), us), fs) == Nt.Res.more{} : Nt.Res} -> Gc.Lt(n, Nat.add(3n, Gc.Steps(max))) -> G), full: (@+s: Nt.State -> {Nt.Ins.run(n, B.Head.ins(a, f, n0, c0), ws, Lm.St(m, r, Fa.Eng(far, g), us), fs) == Nt.Res.ret{Nt.Status.memory(), s} : Nt.Res} -> {Hp.Lim.is_none(lq) == True{} : Bool} -> Co.Stopped(fs, n, B.Head.ins(a, f, n0, c0), ws, Lm.St(m, r, Fa.Eng(far, g), us), s) -> G), go: Goes(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, xs, fs, ws, n, 1n+a, f, B.Head.ins(a, f, n0, c0), c0, G)) -> G:
  match b:
    case True{}:
      ask.at(n, lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, xs, fs, f, n0, a, c0, ws, side, given, holds, en, len, small, found, G, e, few, full, go)
    case False{}:
      +room = {Ge.room.of(r, 1n+a, K.lt.not(Hp.Regs.lim(r), Nat.add(1n+a, Gc.Regs.hp(r)), e)) : Gc.Regs.room(r, 1n+a)}
      +fits = {ask.fits(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, given.fine(lq, 1n+a, y, fs, x, xs, zs, given), side, 1n+a, small) : {Nt.Nat.fits(Nat.add(1n+a, Gc.Regs.hp(r))) == True{} : Bool}}
      go(n)(Gc.Tree.count(zs))(Ss.Here{m, r, g, new, old})(ws)(now(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, xs, ws, 1n+a, n, side, holds, Equal.trans(Nat, Nv.Wds.length(ws), n0, Gc.Tree.count(xs), len, Equal.sym(Nat, Gc.Tree.count(xs), n0, en)), room))(has.run(m, r, Fa.Eng(far, g), us, n0, a, f, c0, ws, fs, fits, room, n))((Inl{({==}, ({==}, {==}))}, tested(m, r, Fa.Eng(far, g), us, n0, a, f, c0, ws, fs, fits, room)))(+h => k => has.pass(m, r, Fa.Eng(far, g), us, n0, a, f, c0, ws, fs, fits, room, n, h, k))

# FACT
def enter(m0: Nat, +lq: Gc.Lim, +y: Rt.Layout, +max: Nat, +q: R.Places, +us: Words(), +ks: Spots(), +w: Nat, +x: Nat, +far: Maybe<&2, Nat>, +m: Words(), +r: Gc.Regs, +g: Hp.Eng, +new: Spots(), +old: Spots(), +zs: Gc.Tree, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +xs: Gc.Tree, +fs: List<&2, Nt.Fun>, +f: Nt.Fn, +n0: Nat, +c0: Nt.Ins, +ws: Words(), +side: He.Side(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs), +given: Given(lq, m0, y, fs, x, xs, zs), +holds: Lo.Holds.all(xs, m, new, old, ks, ws), +en: {Gc.Tree.count(xs) == n0 : Nat}, +len: {Nv.Wds.length(ws) == n0 : Nat},
  +small: Gc.Le(m0, U32.to_nat(Gc.Ask.most())), +found: {Nt.Fun.find(fs, f) == Some{Sl.Fun.of(m0, f, n0, c0)} : Maybe<&2, Nt.Fun>}, -G: Data, +n: Nat, few: ({Nt.Ins.run(n, D.Fun.body(Sl.Fun.of(m0, f, n0, c0)), ws, Lm.St(m, r, Fa.Eng(far, g), us), fs) == Nt.Res.more{} : Nt.Res} -> Gc.Lt(n, Nat.add(3n, Gc.Steps(max))) -> G), full: (@+s: Nt.State -> {Nt.Ins.run(n, D.Fun.body(Sl.Fun.of(m0, f, n0, c0)), ws, Lm.St(m, r, Fa.Eng(far, g), us), fs) == Nt.Res.ret{Nt.Status.memory(), s} : Nt.Res} -> {Hp.Lim.is_none(lq) == True{} : Bool} -> Co.Stopped(fs, n, D.Fun.body(Sl.Fun.of(m0, f, n0, c0)), ws, Lm.St(m, r, Fa.Eng(far, g), us), s) -> G),
  go: Goes(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, xs, fs, ws, n, m0, f, D.Fun.body(Sl.Fun.of(m0, f, n0, c0)), c0, G)) -> G:
  match m0 given small found few full go:
    case 0n _ _ _ _ _ go0:
      go0(n)(Gc.Tree.count(zs))(Ss.Here{m, r, g, new, old})(ws)(now(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, xs, ws, 0n, n, side, holds, Equal.trans(Nat, Nv.Wds.length(ws), n0, Gc.Tree.count(xs), len, Equal.sym(Nat, Gc.Tree.count(xs), n0, en)), side.room(lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, side)))({==})((Inl{({==}, ({==}, {==}))}, Inl{{==}}))(+h => k => k)
    case 1n+(+a) +given0 +small0 +found0 few0 full0 go0:
      ask.if(Nat.is_lt(Hp.Regs.lim(r), Nat.add(1n+a, Gc.Regs.hp(r))), lq, y, max, q, us, ks, w, x, far, m, r, g, new, old, zs, st, ps, xs, fs, f, n0, a, c0, ws, side, given0, holds, en, len, small0, found0, G, n, {==}, few0, full0, go0)
