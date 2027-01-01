# The instruction that the lane fetched
# =====================================
#
# LEMMA sliced: the head of the turn has no word of the lane in it, so it runs alike as code of the lane and as code of the machine.

import Base
import ../../Machine/group.bend as G
import ../../Machine/proofs/ks.bend as Ks
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_lane.bend as L

def Vs() -> Data:
  List<&2, U32>

def coded() -> {G.Group.slice(L.Fetch.code()) == Ks.Turn.head() : Sh.Code}:
  {==}

def sliced(+n: U32, +vs: Vs(), +bs: Mm.Buffers) -> {Me.Code.run(Ks.Turn.head(), n, 0, 0, vs, bs) == Me.Code.run(Ks.Turn.head(), 0, 0, 0, vs, bs) : Maybe<&2, Me.St>}:
  {==}
