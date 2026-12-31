import Base
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./lets.bend as L
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R

import ../../Model/shared/shared/tree.bend as Tr
import ../../Shader/proofs/shader.bend as Sr
import ./areas_then.bend as T
import ./adopt_text.bend as X
import ./leave_text.bend as Y
import ./leave.bend as Le

# A lane leaves, on words that are written down here
# ==================================================
#
# It has two entries: its own work with the record at 9000, and the offer that it waits for with the record at 8240. Its free memory starts at 8480.

def Vs() -> List<&2, U32>:
  L.Puts([L.Known{G.Rel(), 384}, L.Known{G.Bank(), 1}, L.Known{G.GL(), 8800}, L.Known{G.GH(), 77}, L.Known{G.Ent(), 2}], Sr.Zeros(90n))

# x: where the nursery ends
def Memory(+x: U32) -> Mm.Buffers:
  Mm.Buffers{Tr.Tree.set(Mm.Buffer, Tr.Tree.set(Mm.Buffer, Tr.Tree.none{}, 0, Mm.Buffer{1024, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.none{}, 16, Me.Word.of(8480)), 18, Me.Word.of(x)), 54, Me.Word.of(16384)), 448, Me.Word.of(9000)), 449, Me.Word.of(3)), 450, Me.Word.of(8240)), 451, Me.Word.of(1)), Tr.Tree.none{}}), 1, Mm.Buffer{4096, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.none{}, 2178, Me.Word.of(8880)), 2179, Me.Word.of(21)), 2180, Me.Word.of(8896)), 2181, Me.Word.of(22)), Tr.Tree.none{}})}

def Es() -> X.Ents():
  [X.Ent{A.Num{8880}, A.Num{21}, A.Num{9000}, A.Num{3}}]

def Os() -> X.Ents():
  [X.Ent{A.Num{0}, A.Num{0}, A.Num{0}, A.Num{0}}]

def Rs() -> A.Areas():
  Y.Areas(192n, 1030n, 1060n, 1088n)

def fine() -> A.Areas.fine(Rs()):
  (({==}, {==}), (({==}, ({==}, ({==}, ({==}, Unit{})))), (({==}, {==}), (({==}, ({==}, ({==}, Unit{}))), (({==}, {==}), (({==}, ({==}, Unit{})), (({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{}))))))))))

def After(+x: U32) -> R.State:
  Y.After(Y.Is.full(x, 1060n), True{}, A.Num{8800}, A.Num{77}, x, A.Num{0}, 0, 0, A.Num{8896}, A.Num{22}, A.Num{1}, Es(), Os(), A.Num{0}, A.Num{0}, A.Num{0})

# there is room: the lane writes its place
def leaves() -> T.Until(Me.Code.run(G.Group.slice(G.Leave()), 0, 0, 0, Vs(), Memory(8192)), Y.Rest(), After(8192), 0, Vs(), Y.Facts(0, True{}, A.Num{8800}, A.Num{77}, Es()), Memory(8192), Rs(), 0, 1, 2075):
  Le.leaves()(Vs())(Memory(8192))(192n)(1030n)(1060n)(1088n)(0)(0)(True{})(A.Num{8800})(A.Num{77})(8192)(A.Num{0})(0)(0)(A.Num{8896})(A.Num{22})(A.Num{1})(Es())(Os())(A.Num{0})(A.Num{0})(A.Num{0})(1)(2075)({==})({==})(fine())({==})(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))))))))))))))))))))))(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))

# there is none
def stays() -> T.Until(Me.Code.run(G.Group.slice(G.Leave()), 0, 0, 0, Vs(), Memory(8000)), G.GiveUp(), After(8000), 0, Vs(), Y.Facts(0, True{}, A.Num{8800}, A.Num{77}, Es()), Memory(8000), Rs(), 0, 1, 2075):
  Le.leaves()(Vs())(Memory(8000))(192n)(1030n)(1060n)(1088n)(0)(0)(True{})(A.Num{8800})(A.Num{77})(8000)(A.Num{0})(0)(0)(A.Num{8896})(A.Num{22})(A.Num{1})(Es())(Os())(A.Num{0})(A.Num{0})(A.Num{0})(1)(2075)({==})({==})(fine())({==})(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))))))))))))))))))))))(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))

# the record names the place, and from the next dispatch on it says that the lane left; the last entry waits. In the place are one entry and the frame 8800 below the call
def says() -> {V.Find(R.State.ps(After(8192)), 2n, 8) == Some{A.Ptr{3n, 0}} : Maybe<&2, A.Val>} & {V.Find(R.State.ps(After(8192)), 2n, 6) == Some{A.Num{1}} : Maybe<&2, A.Val>} & {V.Find(R.State.ps(After(8192)), 2n, 7) == Some{A.Num{0}} : Maybe<&2, A.Val>} &
    {V.Find(R.State.ps(After(8192)), 1n, 67) == Some{A.Num{5}} : Maybe<&2, A.Val>} & {V.Find(R.State.ps(After(8192)), 3n, 0) == Some{A.Num{1}} : Maybe<&2, A.Val>} & {V.Find(R.State.ps(After(8192)), 3n, 2) == Some{A.Num{8800}} : Maybe<&2, A.Val>} &
    {V.Find(R.State.ps(After(8192)), 3n, 6) == Some{A.Num{9000}} : Maybe<&2, A.Val>}:
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))))
