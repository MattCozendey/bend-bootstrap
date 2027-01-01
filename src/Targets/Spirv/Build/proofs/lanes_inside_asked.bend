# What package 11 asks of the shared texts
# ========================================
#
# The clauses of handover/gaps/INSIDE.txt as they can stand in the texts. Nothing uses this file: it shows that they are well said.

import Base
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ./lanes_block.bend as Bl
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_turns.bend as Tu
import ./lanes_says.bend as Sy
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/may_memory.bend as Mo
import ./lanes_walk_reads.bend as Wr
import ../../Machine/proofs/ks.bend as Ks

# G1. Halts.body of ./lanes_now.bend: in place of Scan.none(u, Prog.two(g))
def Halts.calls(+g: N.Prog, +u: Mm.Buffers) -> Data:
  N.Calls.in(u, N.Prog.two(g))

# G2. Halted.at of ./lanes_now.bend: one clause more
def Halted.calm(x: S.Cpu, +v: Mm.Buffers) -> Data:
  match x:
    case S.Cpu{_, _, _, _, +acc}:
      Gc.And({acc == 4294967295 : U32}, N.Calm(v))

# G3. Nx.Bulk of ./lanes_next_turn.bend: one clause more
def Bulk.cells(+g: N.Prog, +zh: S.Cpu, +vh: Mm.Buffers) -> Data:
  Sy.Step.cells(N.Prog.two(g), zh, vh)

# G4. Nx.Gave of ./lanes_next_turn.bend: one clause more, with q and last of There
def Gave.head(+q: Ck.Rule, +last: Bool, +g: N.Prog, +zh: S.Cpu, +vh: Mm.Buffers) -> Data:
  +ts = T.Code.touches(Ks.Turn.head(), 0, 0, 0, S.Cpu.vars(zh, Gr.U(N.Prog.two(g))), vh)
  Gc.And(Tu.Gives.up(N.Prog.two(g), zh, vh), Gc.And(Mo.Yes(Mo.Touches.may(q, ts)), {Wr.Reads.own(ts, N.Prog.two(g), last) == True{} : Bool}))

# G5. Cells.moved of ./lanes_meets.bend: one clause more, of the words of the watched frames behind the hop. When d goes on with a new frame, that frame is none of the watched ones
def Apart(w: Nt.Wd, x: Nt.Wd) -> Data:
  match w x:
    case Nt.Wd.ptr{_, _, +a, _} Nt.Wd.ptr{_, _, +b, _}:
      {Nat.is_eq(a, b) == False{} : Bool}
    case _ _:
      Unit

def Lacks(xs: List<&2, Nt.Wd>, +w: Nt.Wd) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{x, rest}:
      Gc.And(Apart(w, x), Lacks(rest, w))

def Frames.new(+ws0: Nat, +i: Nat, +c: Ss.Call, +d: Ss.Call, +w2: Nt.Wd, +n: List<&2, Nt.Wd>) -> Data:
  Gc.Alt(Gc.Le(Bl.Len(S.Call.frames(d)), Bl.Len(Bl.Call.below(c))), Lacks(Hp.Mem.words(i, n, 1n+ws0), w2))
