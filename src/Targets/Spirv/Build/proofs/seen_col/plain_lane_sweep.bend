# lane_sweep.bend, for runs that touch only words from a place on (Compiler/Runtime/proofs/low_seen.bend). Made by handover/inside/seen_col.py

import Base
import ../../../../../Compiler/Runtime/proofs/lane_sweep.bend as Me0
import ./plain_arr_sweep.bend as Sw0
import ./plain_lane_regs.bend as Lr0
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Compiler/Runtime/proofs/gc_core.bend as Cr
import ../../../../../Compiler/Runtime/proofs/lane_base.bend as Lb
import ../../../../../Compiler/Runtime/proofs/lane_regs.bend as Lr
import ../../../../../Shared/proofs/num.bend as N
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Shared/proofs/nums.bend as Nu
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/arr_sweep.bend as Sw
import ../../../../../Compiler/Runtime/proofs/gc_tidy.bend as Ti
import ../../../../../Compiler/Runtime/proofs/low_seen.bend as Gv9

def sweep.lane(+own9: Gv9.Low, +k: Nat, +y: Rt.Layout, +fine: Sp.Layout.fine(y), +ps: Lr.Places, +fit: {N.fits(Nu.n32(), Me0.Old(ps)) == True{} : Bool}, +xs: List<&2, Nt.Wd>, +placed: Lr.Placed(xs, ps), +gs: List<&2, Nt.Fun>, +room: Nt.Fun, +major: Nt.Fun, +new: Sp.Funs.in(Lb.Lane.funs(y, room, major), gs),
  +o: Nat, +tp: Nat, +pages: Nat, +max: Nat, +ds: List<&2, A.Blk>, +vs: List<&2, Nt.Wd>, +s: Nt.State, +eight: Lr.Eight(s), +ws: List<&2, Nt.Wd>, +pg: Nat, +sure: Sw.Sure(Me0.Layout.at(y, Me0.Old(ps)), Rt.Sweep.pages(), k, o, tp, pages, max, ds, vs, s, ws, pg), +low9: Sp.Le(Gv9.Lo(own9), 2n+o), +fr9: Gv9.Till(own9, 2n+o, tp)) ->
  Me0.Swept(ds, vs, o, tp, max, s, xs, Sw0.Sweep.run(own9, 1n+k, Lr.State.wide(s, xs), gs)):
  +y2 = Me0.Layout.at(y, Me0.Old(ps))
  +fs = Rt.Runtime.funs.of(y2)
  +self = Me0.funs.self(y2)
  Me0.swept.of(ds, vs, o, tp, max, s, xs, Sw0.Sweep.run(own9, 1n+k, Lr.State.wide(s, xs), gs), Sw0.Sweep.run(own9, 1n+k, s, fs), Lr0.same(own9, Nu.n93(), 1n+k, Nil{}, s, eight, y, ps, xs, placed, Me0.Sweep.funs(), fs, gs, Me0.entries(y, fine, ps, fit, fs, gs, room, major, self, new), {==}),
    Sw0.sweep.run(own9, y2, Rt.Sweep.pages(), k, o, tp, pages, max, ds, vs, s, ws, pg, fs, Ti.sweep.found(y2, Rt.Sweep.pages(), fs, Cr.core(y2, fs, self), Cr.core.of(y2, fs, Rt.Sweep.pages(), self, self)), sure, low9, fr9))
