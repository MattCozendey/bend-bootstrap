# A call at the depth 0 is no step of a way
# =========================================
#
# Step.says of ./lanes_says.bend asks each turn of a way for the rule of ../../Machine/proofs/may_loose.bend, which lets no turn write the words 64 and 65 of control. A call at the depth 0 writes there where it comes back to (Frames of ../../Link/proofs/frames.bend).
# LEMMA never: so no way goes through such a call, but when that word had this place before. Turn.out calls Rt.alloc and Rt.run at the depth 0.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/rel.bend as Lr
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/may_loose.bend as Ls
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/turn_same.bend as Ts
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_now.bend as N
import ./lanes_says.bend as Sy
import ./lanes_solo_turn.bend as Sts
import ./lanes_state.bend as S
import ./lanes_track.bend as Tr
import ./lanes_walk_more.bend as Wm

def Mu() -> Data:
  Maybe<&2, U32>

def same.at(+two: Nat, +us: Tr.Vs(), +v: Mm.Buffers, +ws: Tr.Vs(), +u: Mm.Buffers, +l: {Ls.Touches.may(Gr.U(two), T.Code.touches(Ma.Turn(), 0, 0, 0, us, v)) == True{} : Bool}, h: Ts.Same(Tr.More(), R.Run(Ma.Turn(), 0, 0, us, v), Me.St{ws, u})) -> {Me.Read(u, 0, 64) == Me.Read(v, 0, 64) : Mu()}:
  match h:
    case Tuple{+ys, Tuple{+r, _}}:
      Sts.kept(Gr.U(two), us, v, ys, u, r, l, 64, {==})

# LEMMA
def keeps(+old: Bool, +more: Bool, +waits: Bool, +q: Ck.Rule, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), s: Tr.Step(Tr.Act.turn{}, two, d, v, d1, u, gs), h: Sy.Step.says(Tr.Act.turn{}, old, more, waits, q, two, d, v, d1, u)) -> {Me.Read(u, 0, 64) == Me.Read(v, 0, 64) : Mu()}:
  match s h:
    case Tuple{+vs, Tuple{+ws, Tuple{Tuple{+a1, Tuple{+c1, +t1}}, Tuple{Tuple{_, +r1}, _}}}} Tuple{_, Tuple{+us, Tuple{Tuple{+a2, Tuple{+c2, +t2}}, Tuple{+l, _}}}}:
      same.at(two, us, v, ws, u, l, Tr.turn.all(vs, us, v, Me.St{ws, u}, Wm.agree(vs, us, d, Gr.U(two), a1, a2, c1, c2, t1, t2), a1, a2, r1))

def saved(+n: Lr.Nums, +top: Nat, +pc: U32, +bank: Bool, +vs: List<&2, Nt.Wd>, +u: Mm.Buffers, c: Fr.Calls([Fr.Saved{pc, bank, vs}], n, top, u)) -> {Me.Read(u, 0, 64) == Some{pc} : Mu()}:
  ((_, ((+r, _), _)), _) = c
  r

# LEMMA
def never(+old: Bool, +more: Bool, +waits: Bool, +q: Ck.Rule, +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d1: S.Cpu, +u: Mm.Buffers, +gs: N.Halfs(), +n: Lr.Nums, +top: Nat, +pc: U32, +bank: Bool, +vs: List<&2, Nt.Wd>, +s: Tr.Step(Tr.Act.turn{}, two, d, v, d1, u, gs), +c: Fr.Calls([Fr.Saved{pc, bank, vs}], n, top, u),
  no: {Me.Read(v, 0, 64) == Some{pc} : Mu()} -> Empty, h: Sy.Step.says(Tr.Act.turn{}, old, more, waits, q, two, d, v, d1, u)) -> Empty:
  no(Equal.trans(Mu(), Me.Read(v, 0, 64), Me.Read(u, 0, 64), Some{pc}, Equal.sym(Mu(), Me.Read(u, 0, 64), Me.Read(v, 0, 64), keeps(old, more, waits, q, two, d, v, d1, u, gs, s, h)), saved(n, top, pc, bank, vs, u, c)))
