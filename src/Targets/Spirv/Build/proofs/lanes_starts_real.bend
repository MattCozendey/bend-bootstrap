import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ../../Shader/impl.bend as Sh
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/still.bend as St
import ../../Machine/proofs/cells.bend as C
import ../../Machine/proofs/areas_then.bend as T
import ./lanes_boards.bend as Bo
import ./lanes_links.bend as Ln
import ../../Machine/proofs/owner_start_text.bend as Y
import ../../Machine/proofs/owner_start.bend as Os
import ../../Machine/proofs/ones.bend as On
import ./lanes_epoch.bend as Le
import ./lanes_now.bend as N
import ./lanes_main.bend as Mn
import ../../Shader/proofs/shader.bend as Sr
import ./lanes_real_offer.bend as Re
import ./lanes_starts.bend as Lt

# The first lane starts, on the real state with an offer
# ======================================================
#
# The memory of ./lanes_real_offer.bend: 4 lanes go on, and the board said 12 pages, 3 of full pieces, and that the lanes 2 and 3 are free.

def Vs() -> List<&2, U32>:
  L.Puts([L.Known{G.Rel(), 384}, L.Known{G.Mode(), 4}, L.Known{G.T2(), 12}, L.Known{G.U0(), 3}, L.Known{G.FL(), 12}], L.Puts([L.Known{G.Vars(), 4}], Sr.Zeros(90n)))

def opens() -> Sigma<Mm.Buffers, cs => {Me.Code.run(G.Group.slice(G.Owner.start()), 0, 0, 0, Vs(), Re.Bs()) == T.Code(Y.Last(), 0, Vs(), cs) : Maybe<&2, Me.St>} & Lt.Opened(8n, Re.Bs(), cs, 4, 12, 3, 12, 0) & Lt.Others(8n, Re.Bs(), cs)>:
  Lt.opens()(Vs())(Re.Bs())(8n)(0)(Re.V(0n))(4)(12)(3)(12)(0)(4)(({==}, {==}))({==})(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))(Re.view(0n, {==}))(Re.reads(433, 4, {==}))({==})((0, (Re.reads(507, 0, {==}), {==})))(Re.answered())
