# Which words the next turn of a lane touches: the statement
# ==========================================================
#
# Statements only, no proof. `turn` of lanes_own_notes.bend goes from the walk of the plain machine to what the lane sees, for a turn that touches only words that are the same on both sides (Fine there).
# Touch.law says that a turn of a lane l > 0 does. It is not a fact of the shader alone: the words depend on the function that runs and on the place in it. Its three parts have three sources:
#   notes    Rt.collect of ../../../../Compiler/Runtime/lanes.bend reads and writes the list of watched frames. So this part holds since a function asks for room, and may collect, before it notes a frame: a lane that
#            has noted one since its call collects no more in this call. Where no collection runs, no load or store goes to the list.
#   arrays   what is left of them for a helper is flat_get of the first words, which reads nothing on the lane. The other operations on them are GiveUp. So here the machine's turn is one of any other operation.
#   control  a register or a word of a frame. This needs the place of the machine: how deep it is, and where the frame is (../../Link/proofs/ins_turns.bend follows Native and the machine side by side).
#
# NOT RIGHT YET. N.Walk does not say that the machine is still in the call c. A walk may go on past the next call of the program, into a function that collects, while ys is not empty: then this law is false. The lane
# itself does not get there, as it looks at each jump and starts from the new call. So There, and N.Lane.goes with it, has to say that no call of the program came since c. Found by reading, not on a written-out state.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/group_turn.bend as Gt
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_walk_more.bend as W
import ./lanes_own_notes.bend as On

# the lane 1 + l is j turns after the start of its call c, at d on the buffers w, and noted ys since then, behind n others: the part of N.Lane.goes that says where the machine is
def There(g: N.Prog, +l: Nat, +c: Ss.Call, +cs: S.Cells, +s: S.Space, +j: Nat, +d: S.Cpu, +w: Mm.Buffers, +ys: N.Halfs(), +n: Nat) -> Data:
  match g:
    case N.Prog{_, +ns, +y, +top, +two, +ms}:
      Hp.Ex(S.Cpu, x => Hp.Ex(Mm.Buffers, u => Hp.Ex(List<&2, Nt.Wd>, m => Hp.Ex(N.Halfs(), hs => Hp.Ex(Nt.Wd, k =>
        Gc.And(N.Call.at(y, ns, ms, top, 1n+l, c, k, x, u, S.Cells.with(cs, m), s), Gc.And(N.Walk(j, two, x, u, d, w, hs), Gc.And(N.Halves.start(ys, hs), N.Room.now(m, s, n)))))))))

# the operation is none of the arrays
def Not.arrays(+k: U32) -> Data:
  Gc.And({U32.is_eq(k, Ma.Op.number(Ma.Op.flat_get{})) == False{} : Bool}, {U32.is_eq(k, Ma.Op.number(Ma.Op.flat_set{})) == False{} : Bool})

# LAW, open, and false until There says that the call is still c. vs: any variables with the machine at d. The turn has an end, and its operation is k
def Touch.law() -> Type:
  @+g: N.Prog -> @+l: Nat -> @+c: Ss.Call -> @+cs: S.Cells -> @+s: S.Space -> @+j: Nat -> @+d: S.Cpu -> @+w: Mm.Buffers -> @+ys: N.Halfs() -> @+n: Nat -> There(g, l, c, cs, s, j, d, w, ys, n) ->
    @+vs: W.Vars() -> Gt.Full(vs) -> S.Vars.cpu(vs, d) -> W.Two.is(vs, Gr.U(N.Prog.two(g))) -> @+ws: W.Vars() -> @+w2: Mm.Buffers -> W.Turns.to(vs, w, ws, w2) ->
      @+k: U32 -> {Me.Exp.eval(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), 0, ws, w2) == Some{k} : Maybe<&2, U32>} -> Not.arrays(k) -> On.Fine(N.Prog.two(g), ys, n, s, T.Code.touches(Ma.Turn(), 0, 0, 0, vs, w))
