# The pass that shows, from its three runs
# ========================================
#
# pass: the run of Due (Record, Show), then Top, then the last part of the pass as it was without Show, give the run of the lane up to its save.

import Base
import ./lanes_shows_again.bend as Ag
import ./lanes_shows_ends.bend as Ed
import ../../Machine/group.bend as G
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_jumps.bend as J
import ./lanes_known_on.bend as Ko
import ./lanes_shows_late.bend as La
import ./lanes_lane_call.bend as Lc
import ../../Machine/proofs/lets.bend as Lt
import ../../Machine/proofs/leaves.bend as Lv
import ../../Model/shared/memory.bend as Mm
import ./lanes_more_runs.bend as Mr
import ./lanes_more_vars.bend as Mv
import ./lanes_state.bend as S
import ./lanes_saves_on.bend as So
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/slot_view.bend as Swx
import ./lanes_shows_swap.bend as Sx
import ./lanes_shows_tail.bend as Tax
import ../../Machine/proofs/top_twice.bend as Tw
import ./lanes_on_view.bend as V

def Vs() -> Data:
  List<&2, U32>

def Bs() -> Data:
  Mm.Buffers

# LEMMA. zs: the variables before the last part, without Show; sh, hs: what Show sets and writes; us, ts: of Top
def pass(+l: Nat, +two: Nat, +vs: Vs(), +v: Bs(), +ws: Vs(), +t: U32, +i: Nat, +p: La.Two, +gg: Tax.Gave, +zs: Vs(), +bs: Bs(), +sh: Lt.Sets(), +hs: St.Stores(), +ts: St.Stores(), +us: Lt.Sets(), +se: V.Sees(vs, v, bs, Ko.Start(l, two), Ko.Size(two)), +sm: Swx.Small(two), +sz: So.Sized(two, v), +rv: Lt.Room(vs), +qt: So.Quiet(two, ws, Ed.Last(p, gg, t, i, v), 0), +s0: S.Control.is(v, 0, 0), +lo: Gc.Le(64n, i), +wi: Tax.Within(gg, i, Ed.Lk(two)),
  +tg: St.There(Tax.Gives(gg, Gr.U(i)), v), +la: La.Sets(La.Late.vars(), vs, zs), +dr: Lv.Ran(Lc.Due.code(), 0, vs, v, Lt.Puts(sh, vs), St.After(hs, v)), +os: Mv.Of(sh), +ag: Tw.Is(Ag.cleared(Lt.Puts(sh, vs)), G.Again(), 1), +th: St.There(hs, v), +nh: {St.Not(hs, 0, 0) == True{} : Bool},
  +tr: J.Runs(G.Top(), Ag.none(Lt.Puts(sh, vs)), St.After(hs, v), Mv.Topped(vs, us, sh), St.After(ts, St.After(hs, v))), +tt: St.There(ts, v), +nt: {St.Not(ts, 0, 0) == True{} : Bool}, +ok: Lt.Yes(Lt.Sets.ok(us)), +of: Lt.Yes(Lt.Sets.of(us, J.Top.vars())), f: Tax.Goes(Tax.End.code(), zs, ws, gg, Gr.U(i))) ->
  Hp.Ex(Bs(), ds => Hp.Ex(Bs(), es => Hp.Ex(Bs(), xs => Mr.Made(l, two, vs, v, bs, Lt.Puts(sh, vs), St.After(hs, v), Mv.End(vs, ws, us, sh), Mr.Last(gg, i, ts, hs, v), ds, es, xs)))):
  ((+rw, _), ((+fw, +hr), _)) = qt
  +a = {Mv.all.of(us, sh, ok, of, os) : Mv.Of(Mv.All(us, sh))}
  +t2 = {Sx.there.after(ts, hs, v, th, tt) : St.There(ts, St.After(hs, v))}
  +t3 = {Sx.there.after(Tax.Gives(gg, Gr.U(i)), ts, St.After(hs, v), t2, Sx.there.after(Tax.Gives(gg, Gr.U(i)), hs, v, th, tg)) : St.There(Tax.Gives(gg, Gr.U(i)), St.After(ts, St.After(hs, v)))}
  Mr.made(l, two, vs, v, bs, Lt.Puts(sh, vs), St.After(hs, v), Mv.End(vs, ws, us, sh), Mr.Last(gg, i, ts, hs, v), se, dr, Mv.quiet(vs, zs, ws, us, sh, St.After(hs, v), St.After(ts, St.After(hs, v)), Mr.Last(gg, i, ts, hs, v), rv, la, a, ag, tr, f(St.After(ts, St.After(hs, v)))(t3)),
    Mr.last.quiet(two, vs, ws, us, sh, gg, i, ts, hs, v, sm, sz, rw, fw, hr, a, lo, wi, s0, th, tt, tg, nh, nt))
