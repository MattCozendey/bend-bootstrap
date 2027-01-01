# The functions that the end of a turn uses, in another list
# ==========================================================
#
# The laws on Rt.strict, Rt.byte and Rt.ensure speak of the functions of a program (Ss.Fix.fs). A role has these functions too, so they do the
# same there (closed.bend).

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./closed.bend as Cl
import ./main_end_spec.bend as Es

def Same(+x: Ss.Fix, +gs: Cl.Funs()) -> Data:
  Cl.Agree(Es.Us(), Es.Us(), Ss.Fix.fs(x), gs)

# the code e on the locals ls, in gs
def Runs(+gs: Cl.Funs(), +x: Ss.Fix, +n: Nat, +e: Nt.Ins, +ls: List<&2, Nt.Wd>, +c: Ss.Here) -> Nt.Res:
  Nt.Ins.run(n, e, ls, Ss.Here.state(c), gs)

# the function u of the runtime there
def Fun(+gs: Cl.Funs(), x: Ss.Fix, +n: Nat, u: Nat, +ws: List<&2, Nt.Wd>, h: Ss.Here) -> Nt.Res:
  Gc.Fn.run(n, Nt.Fn.rt{u}, ws, Ss.Here.state(h), gs)

# FACT
def same(+gs: Cl.Funs(), +x: Ss.Fix, +ag: Same(x, gs), +n: Nat, +u: Nat, +ws: List<&2, Nt.Wd>, +s: Nt.State, +i: Cl.T(Cl.has(Es.Us(), u))) -> {Gc.Fn.run(n, Nt.Fn.rt{u}, ws, s, gs) == Gc.Fn.run(n, Nt.Fn.rt{u}, ws, s, Ss.Fix.fs(x)) : Nt.Res}:
  Equal.sym(Nt.Res, Gc.Fn.run(n, Nt.Fn.rt{u}, ws, s, Ss.Fix.fs(x)), Gc.Fn.run(n, Nt.Fn.rt{u}, ws, s, gs), Cl.helper(n, u, Es.Us(), Ss.Fix.fs(x), gs, ag, ws, s, i))
