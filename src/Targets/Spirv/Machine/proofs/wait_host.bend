import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../Model/shared/memory.bend as Mm
import ../../Model/impl.bend as Sp
import ../../Shader/proofs/meaning.bend as Me
import ../group.bend as G
import ./writes.bend as W
import ./slice.bend as Sc
import ./wait.bend as Wa

# The host after a dispatch of the first module
# =============================================
#
# The machine goes on with the status 0. Wait.shader may ask then, and the host answers in the word 4 and dispatches again. So both make the same
# dispatches, and the next one starts as wait.bend needs it.

# r is the answer, t the turns of the next dispatch
def Host.next(+m: Mm.Buffers, t: U32) -> Mm.Buffers:
  Sp.Spirv.with_control(Sp.Spirv.with_control(m, 0, 0), 2, t)

# LEMMA: after a question and its answer, the next dispatch starts as that of the machine does
def answered(+w: Mm.Buffers, +m: Mm.Buffers, +size: Nat, +r: U32, +t: U32, +fits: Sc.Yes(N.fits(Nu.n30(), size)), +room: {Nat.is_le(64n, size) == True{} : Bool}, asked: Wa.Asked(w, m, size)) ->
  Wa.Start(Host.next(Sp.Spirv.with_control(w, 4, r), t), Host.next(m, t), size, True{}):
  ?TODO
