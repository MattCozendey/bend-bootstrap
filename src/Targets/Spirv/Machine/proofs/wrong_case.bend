import Base
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./lets.bend as L
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R

import ../../Model/shared/shared/tree.bend as Tr
import ../../Shader/proofs/shader.bend as Sr
import ./wrong_text.bend as X
import ./wrong.bend as Wr

# Wrong on words that are written down here
# =========================================

def Vs(+me: U32) -> List<&2, U32>:
  L.Puts([L.Known{G.Me(), me}], Sr.Zeros(90n))

def Mem(+end: U32) -> Mm.Buffers:
  Mm.Buffers{Tr.Tree.set(Mm.Buffer, Tr.Tree.set(Mm.Buffer, Tr.Tree.none{}, 0, Mm.Buffer{1024, Tr.Tree.set(Word(32n), Tr.Tree.none{}, 0, Me.Word.of(end)), Tr.Tree.none{}}), 1, Mm.Buffer{4096, Tr.Tree.none{}, Tr.Tree.none{}})}

# the lane 3 came to a wrong jump
def fails() -> R.Ends(Me.Code.run(G.Group.slice(G.Wrong()), 3, 0, 0, Vs(3), Mem(6)), R.State{[V.Fact{G.Fail(), A.Num{1}}], X.Words(0)}, Vs(3), X.Facts(0, 3, 0), Mem(6), X.Areas(), 0, 1, 100):
  Wr.wrongs()(Vs(3))(Mem(6))(0)(3)(3)(0)(6)(1)(100)({==})({==})(({==}, ({==}, ({==}, Unit{}))))((({==}, {==}), Unit{}))(({==}, Unit{}))

# the first lane did, in its own work: the program ends with 6
def ends() -> {Me.Code.run(G.Group.slice(G.Wrong()), 0, 0, 0, Vs(0), Mem(6)) == Some{Me.St{Vs(0), Mem(6)}} : Maybe<&2, Me.St>}:
  Wr.rights()(Vs(0))(Mem(6))(0)(0)(0)(0)(6)({==})({==})(({==}, ({==}, ({==}, Unit{}))))((({==}, {==}), Unit{}))
