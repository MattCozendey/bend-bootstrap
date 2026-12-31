# since.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ./plain_gc_spec.bend as Gc0
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../shared/roles/proofs/any/fine.bend as Hv
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9

def helper(+own9: Ow.Own, +gs: Cl.Funs(), +ag: Hv.Fine(gs), +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +n: Nat, +u: Nat, +has: Cl.T(Cl.has(Hv.Runs(), u)), +ws: List<&2, Nt.Wd>, +w: Nt.Wd, +i: Ss.Here,
  +e: {Gc0.Fn.run(own9, n, Nt.Fn.rt{u}, ws, SsQ.Here.state(own9, h), gs) == Nt.Res.ret{w, SsQ.Here.state(own9, i)} : Nt.Res}) -> Unit:
  Unit{}

def cell(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +w: Nt.Wd, +i: Ss.Here, +e: {Gv9.State.cell(own9, SsQ.Here.state(own9, h), t, ws) == Nt.Made{w, SsQ.Here.state(own9, i)} : Nt.Made}) -> Unit:
  Unit{}
