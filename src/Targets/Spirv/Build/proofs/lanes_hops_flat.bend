# The arrays of a helper on the way
# =================================
#
# Flat is the clause of a way for a helper that comes to the next call: it has the arrays of the start, or a turn of the way writes in them, and there a helper gives up. Arrays of ./lanes_hops_more.bend says it of the steps of the model. The first lane has nothing of it: with a host the arrays get pages.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/passes.bend as P
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Link/proofs/ins.bend as I
import ../../Link/proofs/ins_walk.bend as Wk
import ../../Model/shared/memory.bend as Mm
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr
import ./lanes_turns.bend as Tu

# a turn of the way writes the arrays, or finds none there (Gives.out is not 0)
def Writes(bs: Tr.Acts(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers) -> Data:
  match bs:
    case Nil{}:
      Empty
    case Con{+a, rest}:
      Hp.Ex(S.Cpu, d1 => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), gs => Gc.And(Tr.Step(a, two, d, v, d1, u, gs), Gc.Alt(Gc.And({a == Tr.Act.turn{} : Tr.Act}, Tu.Gives.up(two, d, v)), Writes(rest, two, d1, u))))))

def Flat(l: Nat, a: Wk.Aim, +st: I.St, +bs: Tr.Acts(), +two: Nat, +z: S.Cpu, +v: Mm.Buffers) -> Data:
  match l a:
    case 1n+_ Wk.Aim.stop{P.Stop{_, _, _, Nt.State{+m, _, _, _, _}}}:
      Gc.Alt({Nt.Mem.get(m, Nt.Flat.at()) == Nt.Mem.get(I.St.ws(st), Nt.Flat.at()) : Nt.Wd}, Writes(bs, two, z, v))
    case _ _:
      Unit
