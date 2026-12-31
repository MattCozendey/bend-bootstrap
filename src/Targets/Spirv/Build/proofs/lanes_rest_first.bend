# What stays of the state: the first lane, the proofs
# ===================================================
#
# The laws of ./lanes_rest_root.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re
import ./lanes_rest_root.bend as Ro
import ./lanes_rest_word.bend as Wo

# LAW: Word.law
def word() -> Ro.Word.law():
  +g => +l => +rs => +ls => +gone => +cs => +cs2 => +u => +w => +st => +i => +x => +t => h => Wo.first(g, l, rs, ls, gone, cs, cs2, u, w, st, i, x, t, h)
