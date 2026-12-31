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
import ./owner_start_text.bend as Y
import ./owner_start.bend as Os

# The first lane starts, on words that are written down here
# ==========================================================
#
# The lane had asked for more memory to show its cells. The host said 48, and the memory had 40. There are 8 lanes and 8 pieces; 3 lanes are free.

def Vs() -> List<&2, U32>:
  L.Puts([L.Known{G.Rel(), 384}, L.Known{G.Mode(), 2}, L.Known{G.T2(), 12}, L.Known{G.U0(), 3}, L.Known{G.FL(), 7}], L.Puts([L.Known{G.Vars(), 8}], Sr.Zeros(90n)))

def Memory() -> Mm.Buffers:
  Mm.Buffers{Tr.Tree.set(Mm.Buffer, Tr.Tree.none{}, 0, Mm.Buffer{1024, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.none{}, 4, Me.Word.of(48)), 34, Me.Word.of(40)), 38, Me.Word.of(2)), 507, Me.Word.of(0)), 439, Me.Word.of(8)), 464, Me.Word.of(9)), 465, Me.Word.of(1)), 490, Me.Word.of(0)), 468, Me.Word.of(0)), 473, Me.Word.of(2)), Tr.Tree.none{}})}

def After() -> V.Cells():
  Y.Known(True{}, True{}, True{}, True{}, Y.Ask.none{}, 48, 40, 2, 8, 9, 1, 0, 0, 2, 2, 12, 3, 7, 0, 8)

def starts() -> T.Until(Me.Code.run(G.Group.slice(G.Owner.start()), 0, 0, 0, Vs(), Memory()), Y.Last(), R.State{Nil{}, After()}, 0, Vs(), Y.Facts(2, 12, 3, 7, 0, 8), Memory(), Y.Areas(192n), 0, 0, 5):
  Os.starts()(Vs())(Memory())(192n)(0)(Y.Ask.none{})(48)(40)(2)(8)(9)(1)(0)(0)(2)(2)(12)(3)(7)(0)(8)(0)(5)({==})(((({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))), ({==}, (({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))), ((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))

# the memory has 48 pages, and nothing is asked for. What the lanes said is kept, each lane has a piece of its own, and the lane can ask again
def says() -> {After() == Y.Words(Y.Ask.none{}, 48, 48, 2, 8, 12, 3, 3, 1, 0) : V.Cells()}:
  {==}
