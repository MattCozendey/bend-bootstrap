import Base
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/shader.bend as Sr
import ../impl.bend as Ma
import ../group.bend as G
import ./group.bend as Sl
import ./board_case.bend as Ca
import ./banks_case.bend as Bc
import ./lets.bend as L
import ./cells.bend as C
import ./owner_text.bend as Tx
import ./owner.bend as Ow

# The end of the first lane in a dispatch of four
# ===============================================
#
# It has pieces, two entries now and one at its start, and needs memory to show cells: it asks the host for it.

def Memory() -> Mm.Buffers:
  Mm.Buffers{Tr.Tree.set(Mm.Buffer, Tr.Tree.none{}, 0, Mm.Buffer{65536, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Bc.Puts([Ca.Put{0n, 47n, 7}, Ca.Put{0n, 50n, 6}, Ca.Put{0n, 51n, 7}, Ca.Put{0n, 107n, 0}, Ca.Put{0n, 108n, 0}, Ca.Put{0n, 82n, 1}, Ca.Put{0n, 83n, 4}, Ca.Put{0n, 52n, 0}, Ca.Put{0n, 53n, 0}, Ca.Put{0n, 106n, 3}, Ca.Put{0n, 54n, 40}, Ca.Put{0n, 55n, 3}, Ca.Put{0n, 57n, 0}, Ca.Put{0n, 100n, 1}, Ca.Put{0n, 89n, 1}, Ca.Put{0n, 90n, 0}, Ca.Put{0n, 91n, 0}, Ca.Put{0n, 92n, 1}, Ca.Put{0n, 93n, 1}, Ca.Put{0n, 94n, 1}, Ca.Put{0n, 95n, 1}], Tr.Tree.none{}), 15, Me.Word.of(0)), 14, Me.Word.of(0)), 13, Me.Word.of(100)), 5, Me.Word.of(64)), 4, Me.Word.of(9)), 3, Me.Word.of(0)), 0, Me.Word.of(0)), Tr.Tree.none{}})}

def Known() -> L.Sets():
  Tx.Facts(1n, True{}, 2, 2n, 512, 12, 1, 2)

# the number of lanes is behind the variables of the shader
def Vs() -> List<&2, U32>:
  Me.With(U32, L.Puts([L.Known{G.Rel(), Gr.U(Sl.Slice.links(1n))}, L.Known{G.Bank(), 1}, L.Known{G.Mode(), 2}, L.Known{Ma.Two(), 1}, L.Known{G.Turns(), 512}, L.Known{Ma.Left(), 12}, L.Known{G.Aged(), 1}, L.Known{G.Ent(), 2}], Sr.Zeros(90n)), G.Vars(), 0, 4)

def State() -> C.State:
  C.State{Tx.Told(True{}), Tx.Ended(True{}, 1n, True{}, 2, 2n, 512, 12, 1, 2, 0, 0, 9, 64, 100, 0, 0, 7, 6, 7, 0, 0, 1, 4, 0, 0, 3, 40, 3, 0, 1, 1, 0, 0, 1, 1, 1, 1)}

# the word 495, the epoch of the lane 1, stays
def end() -> C.Ends(Me.Code.run(G.Group.slice(G.Owner.end()), 0, 0, 0, Vs(), Memory()), State(), Vs(), Known(), Memory(), 0, Sl.Slice.links(1n), 0, 495):
  Ow.ends()(Vs())(Memory())(1n)(True{})(2)(2n)(512)(12)(1)(2)(0)(0)(9)(64)(100)(0)(0)(7)(6)(7)(0)(0)(1)(4)(0)(0)(3)(40)(3)(0)(1)(1)(0)(0)(1)(1)(1)(1)(0)(495)({==})(({==}, {==}))({==})(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))))))))))))))))))))))(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))))))

# the host reads a request for 64 pages, no lanes, and 500 more turns. All others read the epoch 7, four lanes, and three pieces of 32 pages from the page 40 on
def Got(+f: Bool, +i: U32) -> Maybe<&2, U32>:
  C.Find(C.State.ps(State()), f, i)

def says() -> {Got(False{}, 0) == Some{4} : Maybe<&2, U32>} & {Got(False{}, 3) == Some{1} : Maybe<&2, U32>} & {Got(False{}, 4) == Some{64} : Maybe<&2, U32>} & {Got(False{}, 5) == Some{0} : Maybe<&2, U32>} & {Got(False{}, 13) == Some{600} : Maybe<&2, U32>} & {Got(True{}, 50) == Some{7} : Maybe<&2, U32>} & {Got(True{}, 82) == Some{4} : Maybe<&2, U32>} & {Got(True{}, 52) == Some{16973864} : Maybe<&2, U32>} & {Got(True{}, 90) == Some{0} : Maybe<&2, U32>} & {Got(True{}, 91) == Some{0} : Maybe<&2, U32>} & {Got(True{}, 92) == Some{0} : Maybe<&2, U32>} & {Got(True{}, 93) == Some{0} : Maybe<&2, U32>}:
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))))))))
