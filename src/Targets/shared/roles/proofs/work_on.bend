# roles: the call that a step ended at runs again
# ===============================================
#
# Fun.resume with what the helper keeps: the first call of a step, as Work.runs says it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Flow/spec.bend as Fs
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/rt_kit.bend as Rk
import ../../../Pair/partner.bend as Pa
import ../../../Pair/role.bend as Ro
import ../cut.bend as Cu
import ../slots.bend as Sl2
import ../worker.bend as Wo
import ./slots_table.bend as T
import ./slots_run.bend as R
import ./talk_held.bend as Th
import ./state.bend as St
import ./main_goes.bend as Mg
import ./main_rests.bend as Mr
import ./work_counts.bend as Wk
import ./work_start.bend as Ws
import ./work_resume.bend as Wr

def Resumed(+r: St.Role, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +i: Nat, +d: Ss.Call, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +h: Ss.Here, +u: Nat, +z: Nt.Res) -> Data:
  Hp.Ex(Ss.Go, g => Hp.Ex(T.Mem(), ws => Gc.And({z == Ws.Runs.res(r, u, g, ws, h) : Nt.Res}, St.Work.runs(r, t, us, k, o, i, d, ds, vs, qs, g, ws, h))))

def resumed.of(+x: Ss.Fix, +gs: R.Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +i: Nat, +d: Ss.Call, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +h: Ss.Here, +u: Nat, +z: Nt.Res, +w: Ws.Work.holds(St.Role{x, gs, b, s, cs, pg}, t, us, k, o, ds, vs, qs, h),
  +job: St.Jobs.at(cs, Ss.Fix.bs(x), us, k, i, d), a: Wr.At(x, gs, d, h, u, z)) -> Resumed(St.Role{x, gs, b, s, cs, pg}, t, us, k, o, i, d, ds, vs, qs, h, u, z):
  match a:
    case Tuple{+go, Tuple{+ws, Tuple{e, +at}}}: (go, (ws, (e, Ws.runs.of(x, gs, b, s, cs, pg, t, us, k, o, ds, vs, qs, h, w, i, d, go, ws, job, at))))

def job.good(+cs: List<&2, Cu.Cut>, +bs: List<&2, Fl.Block>, +us: Ro.Table(Pa.Offer), +k: U32, +i: Nat, +d: Ss.Call, h: St.Jobs.at(cs, bs, us, k, i, d)) -> Ss.T(Ss.Call.is_good(d)):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{g, _}}}}: g

def holds.tight(+x: Ss.Fix, +gs: R.Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +h: Ss.Here, w: Ws.Work.holds(St.Role{x, gs, b, s, cs, pg}, t, us, k, o, ds, vs, qs, h)) -> Ss.Here.tight(x, h):
  match w:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}: a

# FACT c, for the relation: w has the call d that the last step ended at (Stop.tree). u: the steps left
def resumed(+x: Ss.Fix, +fine: Ss.Fix.fine(x), +gs: R.Funs(), +b: Nat, +s: Sl2.Slots, +cs: List<&2, Cu.Cut>, +pg: Fs.Prog, +t: Ro.Talk, +us: Ro.Table(Pa.Offer), +k: U32, +o: Pa.Offer, +i: Nat, +d: Ss.Call, +ds: List<&2, Th.Call>, +vs: List<&2, Maybe<&2, Fl.Val>>, +qs: Th.Nexts(), +h: Ss.Here, +u: Nat, +w: Nt.Wd,
  +found: Mg.Name(gs, Wo.Fun.resume(b, Gc.Tree.count(Ss.Call.trees(d)))), +wh: Ws.Work.holds(St.Role{x, gs, b, s, cs, pg}, t, us, k, o, ds, vs, qs, h), +job: St.Jobs.at(cs, Ss.Fix.bs(x), us, k, i, d), +holds: Ss.Here.holds(h, St.Stop.tree(b, St.Stop.at{d}), w)) ->
  Resumed(St.Role{x, gs, b, s, cs, pg}, t, us, k, o, i, d, ds, vs, qs, h, u, Gc.Fn.run(1n+u, Nt.Fn.rt{Wo.Code.resume(b, Gc.Tree.count(Ss.Call.trees(d)))}, [w], Ss.Here.state(h), gs)):
  resumed.of(x, gs, b, s, cs, pg, t, us, k, o, i, d, ds, vs, qs, h, u, Gc.Fn.run(1n+u, Nt.Fn.rt{Wo.Code.resume(b, Gc.Tree.count(Ss.Call.trees(d)))}, [w], Ss.Here.state(h), gs), wh, job,
    Wr.resume(x, fine, gs, b, d, w, h, u, found, holds.tight(x, gs, b, s, cs, pg, t, us, k, o, ds, vs, qs, h, wh), job.good(cs, Ss.Fix.bs(x), us, k, i, d, job), holds))
