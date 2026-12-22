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
import ./start.bend as St

# The program
# -----------

# the program with the layout y of the memory
def Status.program(+y: Rt.Layout, +none: Bool) -> Nt.Program:
  Nt.Program{[Nt.Part{Nt.Home.rt{}, List.append(&2, Nt.Fun, Rt.Runtime.funs.of(y), [Sv.Status.fun(none)])}], Rt.Rt.alloc(), Rt.Rt.run(), Gc.Regs.words(Gc.Start.regs(y)), Rt.Layout.pages(y)}

# two programs that differ in the names of their parts only
def program.same(-as: List<&2, Nt.Fun>, -bs: List<&2, Nt.Fun>, -a: Nat, -b: Nat, -gs: List<&2, Nt.Wd>, -hs: List<&2, Nt.Wd>, -k: Nat, e: {gs == hs : List<&2, Nt.Wd>}) ->
  {Nt.Program{[Nt.Part{Nt.Home.rt{}, List.append(&2, Nt.Fun, as, bs)}], a, b, gs, k} == Nt.Program{[Nt.Part{Nt.Home.rt{}, List.append(&2, Nt.Fun, as, bs)}], a, b, hs, k} : Nt.Program}:
  %e : {Nt.Program{[Nt.Part{Nt.Home.rt{}, List.append(&2, Nt.Fun, as, bs)}], a, b, gs, k} == Nt.Program{[Nt.Part{Nt.Home.rt{}, List.append(&2, Nt.Fun, as, bs)}], a, b, _, k} : Nt.Program}
  {==}

# the program of the module has the layout of a module
def program.main(+none: Bool) -> {Ls.Source.program(Sp.Status.source(none)) == Status.program(Rt.Layout.main(), none) : Nt.Program}:
  %Equal.sym(Ls.Source, Sp.Status.source(none), Ls.Source{Rt.Runtime.funs.of(Rt.Layout.main()), [Sv.Status.fun(none)], Nil{}}, Sv.status.eq(none)) : {Ls.Source.program(_) == Status.program(Rt.Layout.main(), none) : Nt.Program}
  program.same(Rt.Runtime.funs.of(Rt.Layout.main()), [Sv.Status.fun(none)], Rt.Rt.alloc(), Rt.Rt.run(), Ls.Start.regs(), Gc.Regs.words(Gc.Start.regs(Rt.Layout.main())), Rt.Start.pages(), St.regs.main())
