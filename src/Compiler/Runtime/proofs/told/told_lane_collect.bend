# lane_collect.bend, for an engine that may refuse. Made by handover/inside/told.py

import Base
import ../lane_collect.bend as Me0
import ./told_gc_spec.bend as Sp0
import ../gc_ensure.bend as En
import ../gc_heap.bend as Hp
import ../lane_code.bend as Lc
import ../lane_room.bend as Lm
import ../../../Native/impl.bend as Nt
import ../../impl.bend as Rt
import ../lane_shown.bend as Sh
import ../gc_spec.bend as Sp
import ../lane_regs.bend as R
import ../arr_spec.bend as A
import ../gc_went.bend as Gw
import ../gc_kept.bend as Ke
import ../gc_list.bend as Li
import ./told_gc_reach.bend as Re0
import ../lane_gather.bend as G
import ../gc_marks.bend as Mk

def State(+y: Rt.Layout, +lq: Sp.Lim, +ks: Me0.Spots(), +w: Nat, +x: Nat, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +xs: Sp.Tree, +zs: Sp.Tree) -> Data:
  Sp.And({Sp.Regs.end(r) == Nat.mul(Hp.Eng.pages(g), Nt.Page.words()) : Nat}, Sp.And(En.Engine(g), Sp.And(Sp.Le(Rt.Layout.pages(y), Hp.Eng.pages(g)), Sp.And(Sp0.Lim.fits(y, lq, Lm.St(m, r, g, Nil{}), r),
    Sp.And(Lc.Marks(m, w, Sp.Tree.count(zs), x), Sp.And(Sh.Sees.list(zs, m, new, old, ks, 1n+w), Me0.Sees.all(xs, m, new, old, ks, ws)))))))

def Space(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +w: Nat, +x: Nat, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +new: Me0.Spots(), +old: Me0.Spots(), +ws: Me0.Words(), +xs: Sp.Tree, +zs: Sp.Tree) -> Data:
  Sp.And(Me0.Fits(y, q, r, new, old), State(y, lq, ks, w, x, m, r, g, new, old, ws, xs, zs))

def End.is(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +w: Nat, +x: Nat, +m0: Me0.Words(), +g0: Hp.Eng, +ws: Me0.Words(), +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +ds: List<&2, A.Blk>, e: Me0.End) -> Data:
  match e:
    case Me0.End.goes{+m, +r, +g, +cs, +vs, +ys, +fs}:
      Sp.And(Space(y, q, lq, ks, w, x, m, r, g, Nil{}, cs, vs, ys, fs), Sp.And(Sp.Regs.room(r, a), Sp.And(En.Grown(g0, g), Sp.And(Sh.Stays(ks, m0, m),
        Sp.And(Ke.Flat.kept(Nt.Mem.get(m, Nt.Flat.at()), Hp.Eng.max(g0), ds, Li.Tree.app(xs, Me0.Keep(x, xs, zs)), Li.Tree.app(ys, fs)),
          Hp.Ex(Gw.Steps(), ss => Sp.And(Me0.Went.all(xs, ss, m0, ws, m, vs), Gw.Went.at(Me0.Keep(x, xs, zs), ss, m0, Sp.At.list{1n+w}, m, Sp.At.list{1n+w}))))))))
    case Me0.End.full{+m, _, +g}:
      Sp.And(En.Grown(g0, g), Sp.And(Re0.Gave(y, lq, g), Sp.And(En.Stopped(y, g0, g), Sh.Stays(ks, m0, m))))

def Collected(+y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +ws: Me0.Words(), +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +f: Nt.Fn, +ds: List<&2, A.Blk>) -> Type:
  Sigma<&1, &1, Me0.End, e => Sigma<&1, &1, End.is(y, q, lq, ks, w, x, m, g, ws, xs, zs, a, ds, e), u =>
    (@+p: Nat -> Sp.Runs(p, Hp.Eng.max(g), Me0.Collect(1n+p, Sp.Tree.count(xs), ws, a, f, m, r, g, us, fs), Me0.End.res(e, us, p, f, fs)))>>

def Collects(+k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +f: Nt.Fn, +ds: List<&2, A.Blk>) -> Type:
  @+m: Me0.Words() -> @+r: Sp.Regs -> @+g: Hp.Eng -> @+new: Me0.Spots() -> @+old: Me0.Spots() -> @+ws: Me0.Words() -> @+asks: Me0.Asks(y, lq, fs, Sp.Tree.count(xs), x, a, zs) -> @+place: Me0.Place(y, q, lq, ks, us, w, G.Most(g)) ->
    @+space: Space(y, q, lq, ks, w, x, m, r, g, new, old, ws, xs, zs) -> @+within: Lm.Within(lq, Nat.add(Mk.Size(new), Mk.Size(old))) -> @+arrays: Me0.Arrays(m, g, xs, zs, ds) ->
      @+much: Sp.Le(8n+Nat.double(Nat.double(G.Most(g))), k) -> @+steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))) ->
        Collected(y, q, lq, ks, us, fs, w, x, m, r, g, ws, xs, zs, a, f, ds)
