# lane_collect.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/low_seen.bend). Made by handover/inside/seen_col.py

import Base
import ../../../../../Compiler/Runtime/proofs/lane_collect.bend as Me0
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../../Compiler/Runtime/lanes.bend as Rl
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/lane_reserve.bend as Rv
import ../../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh
import ../../../../../Compiler/Runtime/proofs/gc_sim.bend as Sm
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/low_seen.bend as Gv9
import ./plain_gc_spec.bend as Sp0
import ../../../../../Compiler/Runtime/proofs/lane_code.bend as Lc
import ../../../../../Compiler/Select/impl.bend as Sel
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Compiler/Runtime/proofs/lane_gather.bend as G
import ../../../../../Compiler/Runtime/proofs/gc_marks.bend as Mk

def Place(+own9: Gv9.Low, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +w: Nat, +most: Nat) -> Data:
  Sp.And(Sp.And(R.Placed(us, q), Sp.And({Nt.Wds.get(us, 6n) == Some{Nt.Wd.num{0n}} : Maybe<&2, Nt.Wd>}, Sp.And({Nt.Wds.get(us, 11n) == Some{Nt.Wd.adr{Nat.add(Rl.Watch.back(), w)}} : Maybe<&2, Nt.Wd>}, {Nt.Wds.get(us, 12n) == Some{Nt.Wd.adr{Lm.Old(q)}} : Maybe<&2, Nt.Wd>}))),
    Sp.And(Lm.Alone(lq, y, q), Sp.And(Sp.And(Sp.Le(Gv9.Lo(own9), w), Sp.And(Sp.Le(Nat.add(Rl.Watch.back(), w), Lm.Start(q)), Sp.And(Rv.Before(y, q), Sp.Le(1n+Rt.Layout.start(y), Lm.Old(q))))),
      Sp.And(Sp.And(Sh.Cells(ks), Sh.High(ks)), Sp.And(Hp.Spots.apart(ks, w, Rl.Watch.back()), Sm.Spots.far(ks, Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), Lm.Old(q), most))))))

def End.res(+own9: Gv9.Low, e: Me0.End, +us: Me0.Words(), +p: Nat, +f: Nt.Fn, +fs: List<&2, Nt.Fun>) -> Nt.Res:
  match e:
    case Me0.End.goes{+m, +r, +g, _, +vs, _, _}:
      Sp0.Wd.run(own9, p, Nt.Wd.hdr{0n, f}, vs, Lm.St(m, r, g, us), fs)
    case Me0.End.full{+m, +r, +g}:
      Nt.Res.ret{Nt.Status.memory(), Lm.St(m, r, g, us)}

def Collect(+own9: Gv9.Low, +k: Nat, +n: Nat, +ws: Me0.Words(), +a: Nat, +f: Nt.Fn, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +us: Me0.Words(), +fs: List<&2, Nt.Fun>) -> Nt.Res:
  Sp0.Fn.run(own9, k, Nt.Fn.rt{Sel.Rt.collect(n)}, Lc.Ls(ws, a, f, Nil{}), Lm.St(m, r, g, us), fs)

def Collected(+own9: Gv9.Low, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +m: Me0.Words(), +r: Sp.Regs, +g: Hp.Eng, +ws: Me0.Words(), +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +f: Nt.Fn, +ds: List<&2, A.Blk>) -> Type:
  Sigma<&1, &1, Me0.End, e => Sigma<&1, &1, Me0.End.is(y, q, lq, ks, w, x, m, g, ws, xs, zs, a, ds, e), u =>
    (@+p: Nat -> Sp.Runs(p, Hp.Eng.max(g), Collect(own9, 1n+p, Sp.Tree.count(xs), ws, a, f, m, r, g, us, fs), End.res(own9, e, us, p, f, fs)))>>

def Collects(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +q: R.Places, +lq: Sp.Lim, +ks: Me0.Spots(), +us: Me0.Words(), +fs: List<&2, Nt.Fun>, +w: Nat, +x: Nat, +xs: Sp.Tree, +zs: Sp.Tree, +a: Nat, +f: Nt.Fn, +ds: List<&2, A.Blk>) -> Type:
  @+m: Me0.Words() -> @+r: Sp.Regs -> @+g: Hp.Eng -> @+new: Me0.Spots() -> @+old: Me0.Spots() -> @+ws: Me0.Words() -> @+asks: Me0.Asks(y, lq, fs, Sp.Tree.count(xs), x, a, zs) -> @+place: Place(own9, y, q, lq, ks, us, w, G.Most(g)) ->
    @+space: Me0.Space(y, q, lq, ks, w, x, m, r, g, new, old, ws, xs, zs) -> @+within: Lm.Within(lq, Nat.add(Mk.Size(new), Mk.Size(old))) -> @+arrays: Me0.Arrays(m, g, xs, zs, ds) ->
      @+much: Sp.Le(8n+Nat.double(Nat.double(G.Most(g))), k) -> @+steps: Sp.Le(4n+k, Sp.Steps(Hp.Eng.max(g))) ->
        Collected(own9, y, q, lq, ks, us, fs, w, x, m, r, g, ws, xs, zs, a, f, ds)
