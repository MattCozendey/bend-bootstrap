# selection: the module that only says a status, its runs
# ========================================================
#
# The first turn gives the input to the program (law input), Rt.run gets to the code of
# Rt.turn (law begins), and this calls the one function of the program, which says the status.
# The proof is for any layout of the memory.

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../impl.bend as Sl
import ../../Runtime/impl.bend as Rt
import ../../Link/spec.bend as Ls
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_start.bend as Gs
import ../../Runtime/proofs/gc_layout.bend as Gy
import ../../Runtime/proofs/gc_heap.bend as Hp
import ../../Runtime/proofs/gc_input.bend as In
import ../../Runtime/proofs/gc_lin.bend as L
import ../../Runtime/proofs/gc_fits.bend as Ft
import ./spec.bend as Sp
import ./source.bend as So
import ./find.bend as F
import ./sim_spec.bend as Ss
import ./sim_run.bend as Sr
import ./sim_linked.bend as Ln
import ./rt_kit.bend as Rk
import ./turn_spec.bend as Ts
import ./turn_begin.bend as Tb
import ./status_valid.bend as Sv

# The program
# -----------

# the program with the layout y of the memory
def Status.program(+y: Rt.Layout, +none: Bool) -> Nt.Program:
  Nt.Program{[Nt.Part{Nt.Home.rt{}, List.append(&2, Nt.Fun, Rt.Runtime.funs.of(y), [Sv.Status.fun(none)])}], Rt.Rt.alloc(), Rt.Rt.run(), Gc.Regs.words(Gc.Start.regs(y)), Rt.Layout.pages(y)}

def most.eq() -> {U32.to_nat(Gc.Pages.most()) == 65536n : Nat}:
  {==}
