# since.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_own_walk_runs.bend as RnQTz
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ./told_own_sim_spec.bend as SsQTz
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../shared/roles/proofs/any/fine.bend as Hv
import ../../../../../Compiler/Native/impl.bend as Nt

def next(+own9: Ow.Own, -x: Ss.Fix, -h: Ss.Here, -k: Ss.Here, a: RnQTz.Next(own9, x, h, k)) -> SsQ.Here.after(own9, 0n, h, k):
  (_, b) = a
  b

def helper(+own9: Ow.Own, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +n: Nat, +u: Nat, +has: Cl.T(Cl.has(Hv.Runs(), u)), +ws: List<&2, Nt.Wd>, +w: Nt.Wd, +i: Ss.Here,
  +e: {Gc.Fn.run(n, Nt.Fn.rt{u}, ws, SsQ.Here.state(own9, h), gs) == Nt.Res.ret{w, SsQ.Here.state(own9, i)} : Nt.Res}) -> Unit:
  Unit{}

def cell(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +w: Nt.Wd, +i: Ss.Here, +e: {Nt.State.cell(SsQ.Here.state(own9, h), t, ws) == Nt.Made{w, SsQ.Here.state(own9, i)} : Nt.Made}) -> Unit:
  Unit{}
