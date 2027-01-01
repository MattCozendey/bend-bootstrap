# lane_asked.bend, for an engine that may refuse. Made by handover/inside/told.py

import Base
import ../lane_asked.bend as Me0
import ./told_lane_collect.bend as C0
import ./told_lane_collected.bend as Cd0
import ../arr_spec.bend as A
import ../lane_collect.bend as C
import ../lane_gather.bend as G
import ../gc_heap.bend as Hp
import ../lane_room.bend as Lm
import ../gc_marks.bend as Mk
import ../../../Native/impl.bend as Nt
import ../lane_regs.bend as R
import ../lane_reached.bend as Rh
import ../../impl.bend as Rt
import ../gc_spec.bend as Sp

def collect.among(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +f: Nt.Fn, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(),
  +asks: C.Asks(y, lq, fs, Sp.Tree.count(xs), x, a, zs), +place: C.Place(y, q, lq, ks, us, w, G.Most(g)), +space: C0.Space(y, q, lq, ks, w, x, m, r, g, new, old, ws, xs, zs), +arrays: C.Arrays(m, g, xs, zs, ds), +hs: Me0.Spots(),
  +me: Rh.Met(Rh.Hits.all(xs, m, ws), hs), +mz: Rh.Met(Rh.Hits(zs, m, Sp.At.list{1n+w}), hs), +few: Lm.Within(lq, Mk.Size(hs))) -> C0.Collected(y, q, lq, ks, us, fs, w, x, m, r, g, ws, xs, zs, a, f, ds):
  (+p1, (+p2, ((+f4, (+ba, (+bo, +so))), +p3))) = place
  (+fit, (+s2, (+s3, (+s4, (+s5, (+s6, (+seez, +seex))))))) = space
  Cd0.collect.lane(y, q, lq, ks, us, fs, w, x, xs, zs, a, f, ds, m, r, g, Rh.Picked(new, hs), Rh.Picked(old, hs), ws, asks, place, (Me0.fits.picked(y, q, r, new, old, hs, fit), (s2, (s3, (s4, (s5, (s6, (Rh.picked.sees(zs, m, new, old, ks, hs, Sp.At.list{1n+w}, mz, seez), Me0.all.picked(xs, m, new, old, ks, hs, ws, me, seex)))))))),
    Lm.within.le(lq, Nat.add(Mk.Size(Rh.Picked(new, hs)), Mk.Size(Rh.Picked(old, hs))), Mk.Size(hs), few, Me0.fits.size(y, q, r, new, old, hs, bo, fit)), arrays)

def asks.enough(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +f: Nt.Fn, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(),
  +asks: C.Asks(y, lq, fs, Sp.Tree.count(xs), x, a, zs), +place: C.Place(y, q, lq, ks, us, w, G.Most(g)), +space: C0.Space(y, q, lq, ks, w, x, m, r, g, new, old, ws, xs, zs), +arrays: C.Arrays(m, g, xs, zs, ds), h: Me0.Enough(lq, w, m, ws, xs, zs)) -> C0.Collected(y, q, lq, ks, us, fs, w, x, m, r, g, ws, xs, zs, a, f, ds):
  (+hs, (+me, (+mz, +few))) = h
  collect.among(y, q, lq, ks, us, fs, w, x, xs, zs, a, f, ds, m, r, g, new, old, ws, asks, place, space, arrays, hs, me, mz, few)

def collect.asks(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +f: Nt.Fn, +ds: List<&2, A.Blk>, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(),
  +asks: C.Asks(y, lq, fs, Sp.Tree.count(xs), x, a, zs), +place: C.Place(y, q, lq, ks, us, w, G.Most(g)), +space: C0.Space(y, q, lq, ks, w, x, m, r, g, new, old, ws, xs, zs), +arrays: C.Arrays(m, g, xs, zs, ds), +most: Sp.Lim.asks(lq, xs, a), +watches: Me0.Watches(lq, w, m, ws, xs, zs)) -> C0.Collected(y, q, lq, ks, us, fs, w, x, m, r, g, ws, xs, zs, a, f, ds):
  (_, (_, (_, (_, (_, (_, (_, +see))))))) = space
  asks.enough(y, q, lq, ks, us, fs, w, x, xs, zs, a, f, ds, m, r, g, new, old, ws, asks, place, space, arrays, Me0.enough.of(lq, ks, w, m, ws, xs, zs, a, new, old, see, most, watches))
