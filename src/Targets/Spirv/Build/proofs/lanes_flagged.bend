# The flags of the frame that a jump goes on with
# ===============================================
#
# A lane looks at the flags of a frame before it jumps there (Marked of ../../Machine/group.bend), at each depth. A turn of ../../Machine/impl.bend does not, so its run does not say that the word is in the memory. Frames says it, for the variables xs behind the operands and the operation with the number k.
# Frames of ./lanes_inside_more.bend says more: also that a rule lets the lane load the word. The first halves of it are this one.

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group_turn.bend as Gt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J

def Vs() -> Data:
  List<&2, U32>

def Worth(+e: Sh.Exp, +xs: Vs(), +v: Mm.Buffers) -> Data:
  Hp.Ex(U32, z => R.Is(e, xs, v, z))

def Framed(+il: U32, +ih: U32, +xs: Vs(), +v: Mm.Buffers) -> Data:
  Hp.Ex(U32, h => Gc.And(S.Vars.has(xs, ih, h), Gt.Only(J.Jump.is_frame(h), Worth(G.Flags(Ma.V(il)), xs, v))))

def Frames(+k: U32, +xs: Vs(), +v: Mm.Buffers) -> Data:
  Gc.And(Gt.Only(U32.is_eq(k, Ma.Op.number(Ma.Op.jump_one{})), Framed(Ma.XL(), Ma.XHi(), xs, v)),
    Gc.And(Gt.Only(U32.is_eq(k, Ma.Op.number(Ma.Op.jump_two{})), Framed(Ma.YL(), Ma.YHi(), xs, v)), Gt.Only(U32.is_eq(k, Ma.Op.number(Ma.Op.goto_one{})), Framed(Ma.YL(), Ma.YHi(), xs, v))))

# A new frame
# -----------

# THE WORD IS IN THE MEMORY. k: the number of the operation, xs and v: behind the turn. A new pointer that is a frame has the word of its flags (Pushed of ../../Machine/group.bend reads it, and the turn does not)
def Made(+k: U32, +xs: Vs(), +v: Mm.Buffers) -> Data:
  Gt.Only(U32.is_eq(k, Ma.Op.number(Ma.Op.new{})), Framed(Ma.RL(), Ma.RH(), xs, v))

def Zeroed(+il: U32, +ih: U32, +xs: Vs(), +v: Mm.Buffers) -> Data:
  Hp.Ex(U32, h => Gc.And(S.Vars.has(xs, ih, h), Gt.Only(J.Jump.is_frame(h), Hp.Ex(U32, z => Gc.And(R.Is(G.Flags(Ma.V(il)), xs, v, z), {U32.and(z, 1) == 0 : U32})))))

# and its flags say that it is no fork
def Plain(+k: U32, +xs: Vs(), +v: Mm.Buffers) -> Data:
  Gt.Only(U32.is_eq(k, Ma.Op.number(Ma.Op.new{})), Zeroed(Ma.RL(), Ma.RH(), xs, v))
