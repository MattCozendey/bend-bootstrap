import Base
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/shader.bend as Sr
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/pieces_text.bend as Pt
import ./lanes_state.bend as S
import ./lanes_real_offer.bend as Re
import ./lanes_owner_done.bend as Do

# The first lane decides, on the real state with an offer
# =======================================================
#
# All premises of ./lanes_owner_done.bend hold together: the memory of ./lanes_real_offer.bend, with 4 lanes. The one entry of the first lane is an offer that the lane 1 works on. The board said 12 pages, 3 of full pieces, and that the lanes 2
# and 3 are free; the board of the first lane has no new offer.

def Vs() -> List<&2, U32>:
  L.Puts([L.Known{G.Rel(), 384}, L.Known{Ma.Two(), 8}, L.Known{G.On(), 1}, L.Known{G.Stage(), 9}, L.Known{Ma.Run(), 1}, L.Known{G.Mode(), 4}, L.Known{G.Piece(), Pt.Piece.of(3)}, L.Known{G.Ent(), 1}, L.Known{G.Fc(), 1}, L.Known{G.Ripe(), 1}, L.Known{G.T2(), 12}, L.Known{G.U0(), 3}, L.Known{G.FL(), 12}, L.Known{G.Vars(), 4}], Sr.Zeros(90n))

def premises() -> Do.Premises(Vs(), Re.Bs(), Re.V(0n), 8n, 4, 3, 12, 3, 12, 0, 4, False{}, 1n, 1n, 0, 0, S.Bytes(Re.Id()), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, Nil{}, 65536, 64n, Re.Lo(Re.Count()), Re.Lo(Re.Kept()), Ar.Num{Re.Lo(Re.Frame())}, Ar.Num{1}, 1114112, 0, 0):
  ((({==}, (({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))), (Re.reads(491, 0, {==}), ((Re.reads(448, S.Bytes(Re.Id()), {==}), {==}), ((Re.reads(449, 1, {==}), {==}), ((Re.reads(450, 0, {==}), {==}), ((Re.reads(451, 0, {==}), {==}), ((Re.reads(452, 0, {==}), {==}), ((Re.reads(453, 0, {==}), {==}), ((Re.reads(454, 0, {==}), {==}), ((Re.reads(455, 0, {==}), {==}), ((Re.reads(456, 0, {==}), {==}), ((Re.reads(457, 0, {==}), {==}), ((Re.reads(458, 0, {==}), {==}), ((Re.reads(459, 0, {==}), {==}), ((Re.reads(460, 0, {==}), {==}), ((Re.reads(461, 0, {==}), {==}), ((Re.reads(462, 0, {==}), {==}), ((Re.reads(463, 0, {==}), {==}), Unit{}))))))))))))))))))), ((Inr{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, (Inl{{==}}, Inl{{==}}))))))), (({==}, {==}), ({==}, (({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))), (Re.view(0n, {==}), (Re.reads(433, 4, {==}), (Re.reads(484, 3, {==}), (Inl{{==}}, ((0, (Re.reads(507, 0, {==}), {==})), Re.answered())))))))))), (({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))), ((Re.reads(431, 1, {==}), Inl{(Re.reads(493, 65536, {==}), Inl{{==}})}), (({==}, ({==}, {==})), (((({==}, {==}), (({==}, ({==}, Unit{})), (({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))))), ((Re.reads(54, 8192, {==}), {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), ((Re.reads(449, 1, {==}), {==}), Unit{})))))), (Re.reads(40, 1114112, {==}), ({==}, {==})))))))

def decides() -> Do.Goal(Vs(), Re.Bs(), Re.V(0n), 8n, 4, 3, 12, 3, 12, 0, 4, False{}, 1n, 1n, 0, 0, S.Bytes(Re.Id()), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, Nil{}, 65536, 64n, Re.Lo(Re.Count()), Re.Lo(Re.Kept()), Ar.Num{Re.Lo(Re.Frame())}, Ar.Num{1}, 1114112, 0, 0):
  Do.done()(Vs())(Re.Bs())(Re.V(0n))(8n)(4)(3)(12)(3)(12)(0)(4)(False{})(1n)(1n)(0)(0)(S.Bytes(Re.Id()))(1)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(1)(0)(1)(Nil{})(65536)(64n)(Re.Lo(Re.Count()))(Re.Lo(Re.Kept()))(Ar.Num{Re.Lo(Re.Frame())})(Ar.Num{1})(1114112)(0)(0)(premises())
