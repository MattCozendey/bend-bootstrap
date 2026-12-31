# fine.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ../../../../shared/roles/proofs/any/fine.bend as Me9
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow

def helper(+own9: Ow.Own, +gs: Cl.Funs(), +ag: Me9.Fine(gs), +x: Ss.Fix, +n: Nat, +u: Nat, +ws: List<&2, Nt.Wd>, +h: Ss.Here, +i: Cl.T(Cl.has(Me9.Us(), u))) -> {SsQ.Helper.run(own9, x, n, u, ws, h) == Gc.Fn.run(n, Nt.Fn.rt{u}, ws, SsQ.Here.state(own9, h), gs) : Nt.Res}:
  Equal.trans(Nt.Res, SsQ.Helper.run(own9, x, n, u, ws, h), Gc.Fn.run(n, Nt.Fn.rt{u}, ws, SsQ.Here.state(own9, h), Me9.Some.funs()), Gc.Fn.run(n, Nt.Fn.rt{u}, ws, SsQ.Here.state(own9, h), gs),
    Equal.sym(Nt.Res, Gc.Fn.run(n, Nt.Fn.rt{u}, ws, SsQ.Here.state(own9, h), Me9.Some.funs()), SsQ.Helper.run(own9, x, n, u, ws, h), Cl.helper(n, u, Me9.Us(), Me9.Some.funs(), Ss.Fix.fs(x), Me9.same(Ss.Fix.fs(x), Me9.fix(x)), ws, SsQ.Here.state(own9, h), i)),
    Cl.helper(n, u, Me9.Us(), Me9.Some.funs(), gs, Me9.same(gs, ag), ws, SsQ.Here.state(own9, h), i))
