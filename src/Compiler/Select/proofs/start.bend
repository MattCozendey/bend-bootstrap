# selection: the registers of a module at its start
# =================================================
#
# The proofs are for any layout of the memory; a module has Rt.Layout.main(). Its numbers have
# names of their own in Link (Start.regs), and Bend counts them up to compare them. That takes
# 20 seconds, so it is done once, here.

import Base
import ../../Native/impl.bend as Nt
import ../../Runtime/impl.bend as Rt
import ../../Link/spec.bend as Ls
import ../../Runtime/proofs/gc_spec.bend as Gc

# LAW: they are the registers at the start of the layout of a module
def regs.main() -> {Ls.Start.regs() == Gc.Regs.words(Gc.Start.regs(Rt.Layout.main())) : List<&2, Nt.Wd>}:
  {==}
