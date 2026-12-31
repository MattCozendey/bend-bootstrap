# fine.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ./own_sim_spec.bend as SsQ0
import ./plain_gc_spec.bend as Gc0
import ./plain_closed.bend as Cl0
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../shared/roles/proofs/any/fine.bend as Me9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ

def helper(+own9: Ow.Own, +gs: Cl.Funs(), +ag: Me9.Fine(gs), +x: Ss.Fix, +n: Nat, +u: Nat, +ws: List<&2, Nt.Wd>, +h: Ss.Here, +i: Cl.T(Cl.has(Me9.Us(), u))) -> {SsQ0.Helper.run(own9, x, n, u, ws, h) == Gc0.Fn.run(own9, n, Nt.Fn.rt{u}, ws, SsQ.Here.state(own9, h), gs) : Nt.Res}:
  Equal.trans(Nt.Res, SsQ0.Helper.run(own9, x, n, u, ws, h), Gc0.Fn.run(own9, n, Nt.Fn.rt{u}, ws, SsQ.Here.state(own9, h), Me9.Some.funs()), Gc0.Fn.run(own9, n, Nt.Fn.rt{u}, ws, SsQ.Here.state(own9, h), gs),
    Equal.sym(Nt.Res, Gc0.Fn.run(own9, n, Nt.Fn.rt{u}, ws, SsQ.Here.state(own9, h), Me9.Some.funs()), SsQ0.Helper.run(own9, x, n, u, ws, h), Cl0.helper(own9, n, u, Me9.Us(), Me9.Some.funs(), Ss.Fix.fs(x), Me9.same(Ss.Fix.fs(x), Me9.fix(x)), ws, SsQ.Here.state(own9, h), i)),
    Cl0.helper(own9, n, u, Me9.Us(), Me9.Some.funs(), gs, Me9.same(gs, ag), ws, SsQ.Here.state(own9, h), i))
