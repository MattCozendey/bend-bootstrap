# roles: the names and the end of the memory in the row of a helper
# =================================================================
#
# In the words of help_state.bend.

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../Compiler/Runtime/proofs/gc_cells.bend as Ce
import ../../../Pair/body.bend as B
import ./names_spec.bend as Ns
import ./help_state.bend as Cs

def Regs(+x: Cs.Env, +h: Nat) -> Gc.Regs:
  Hp.Regs.at(Cs.E.r(x), h)

def Names(+x: Cs.Env) -> B.Names:
  Ns.Names.of(Cs.E.ns(x), Cs.E.us(x))

# the most that Reg.hp can be is in the memory
def ends(+x: Cs.Env, +fine: Cs.Env.fine(x), +h: Nat, +new: Cs.Spots(), +old: Cs.Spots(), +live: Cs.Live(x, h, new, old)) -> Gc.Le(Hp.Regs.most(Cs.E.y(x), Cs.E.r(x)), Gc.Regs.end(Regs(x, h))):
  %Cs.most.at(Cs.E.y(x), Cs.E.r(x), h) : Gc.Le(_, Gc.Regs.end(Regs(x, h)))
  L.snd(Gc.Le(4n, Gc.Regs.end(Regs(x, h))), Gc.Le(Hp.Regs.most(Cs.E.y(x), Regs(x, h)), Gc.Regs.end(Regs(x, h))), Ce.end.of(Cs.E.y(x), Cs.fine.layout(x, fine), Regs(x, h), new, old, Wr.live.fit(Cs.E.y(x), Cs.E.l(x), Cs.E.max(x), Regs(x, h), Cs.E.g(x), new, old, live)))
