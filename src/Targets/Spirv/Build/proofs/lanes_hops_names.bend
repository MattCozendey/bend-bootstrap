# Two functions with one key
# ==========================
#
# The machine knows a function by its key (Fn.key of ../../Link/impl.bend), which has 24 bits of its number. So a list fns with the function 16777221 has the key of the function 5, and when the run comes to this one, the lane is at the start of one of fns (Enters), which Native
# does not say. FACT apart, FACT enters. For this Want.alone of ./lanes_ways.bend asks that the program has each of fns, and that no other function of it has the same place.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Link/impl.bend as Lk
import ../../Link/proofs/rel.bend as Lr
import ../../../shared/place.bend as Pl
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_ways.bend as Wy

def Far() -> Nt.Fn:
  Nt.Fn.rt{U32.to_nat(16777221)}

def Near() -> Nt.Fn:
  Nt.Fn.rt{5n}

# FACT: for Alone.run they are two
def apart() -> {Wy.Fns.has([Far()], Near()) == False{} : Bool}:
  {==}

def key() -> {Lk.Fn.key(Far()) == Lk.Fn.key(Near()) : List<&2, Word(8n)>}:
  {==}

# FACT: for the machine they are one
def enters(+n: Lr.Nums, +d: S.Cpu, h: {Wy.Enters(n, [Near()], d) == True{} : Bool}) -> {Wy.Enters(n, [Far()], d) == True{} : Bool}:
  match n d:
    case Lr.Nums{+ps, _, _} S.Cpu{+pc, _, _, +sp, _}:
      %Equal.sym(List<&2, Word(8n)>, Lk.Fn.key(Far()), Lk.Fn.key(Near()), key()) : {(U32.is_eq(sp, 1) && (N.Place.is(Pl.Places.get(ps, _, 5), pc) || False{})) == True{} : Bool}
      h
