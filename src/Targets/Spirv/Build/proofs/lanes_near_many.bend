# The first lane may have more than 8 entries
# ===========================================
#
# Why May of ./lanes_near_law.bend has Ents and not Low of the number of entries (T20 of handover/law-changes.txt). The text with Low said that the first lane, when it works, has at most 8 entries. But 8 is the number of entries that it may offer (Entries of ../../Machine/group.bend); it watches up to
# 24 frames (Entries.most there, and Few of ./lanes_lane_call.bend). LEMMA more: in the mode none, which offers nothing, a lane with 8 entries notes one fork more, and has 9 behind the turn. LEMMA not.low: then Low is not so.
#
# These are the words that the code reads, not a whole state. That the state lets such a lane be is by reading: a task counts its frames up to 24, and no clause says less for the first lane.

import Base
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Tr
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/shader.bend as Sr
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/lets.bend as L
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/u32_group.bend as Gr
import ./lanes_jumps_real.bend as Jr
import ./lanes_near_law.bend as Nl

# the frame at 4000 is a fork, and the lane has its first page at 32768
def Bs() -> Mm.Buffers:
  Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers{Tr.Tree.none{}}, 1, Mm.Buffer{16384, Jr.Words([Jr.Spot{1001, 1}]), Tr.Tree.none{}}), 0, Mm.Buffer{512, Jr.Words([Jr.Spot{G.Reg.base(), 32768}]), Tr.Tree.none{}})

def Vs() -> List<&2, U32>:
  L.Puts([L.Known{G.Ent(), 8}, L.Known{G.KL(), 4000}, L.Known{G.On(), 1}, L.Known{G.Mode(), G.Mode.none()}, L.Known{Ma.Run(), 1}], Sr.Zeros(90n))

# how many entries the lane has behind the note, and the end of its turn
def Count(m: Maybe<&2, Me.St>) -> Maybe<&2, U32>:
  match m:
    case None{}:
      None{}
    case Some{+x}:
      Me.At(U32, C.St.vs(x), G.Ent(), 0)

# LEMMA
def more() -> {Count(Me.Code.run(G.Seq(G.Note(), G.Top.late()), 0, 0, 0, Vs(), Bs())) == Some{9} : Maybe<&2, U32>}:
  {==}

# LEMMA
def not.low(+vs: List<&2, U32>, +e: {Me.At(U32, vs, G.Ent(), 0) == Some{9} : Maybe<&2, U32>}, h: Nl.Low(vs, G.Ent())) -> Empty:
  (+x, (+a, +le)) = h
  +q = {K.some.inj(U32, x, 9, Equal.trans(Maybe<&2, U32>, Some{x}, Me.At(U32, vs, G.Ent(), 0), Some{9}, Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, G.Ent(), 0), Some{x}, a), e)) : {x == 9 : U32}}
  K.ff(Empty, (%q : Gc.Le(U32.to_nat(_), 8n); le))
