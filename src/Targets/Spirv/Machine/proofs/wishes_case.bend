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
import ./wishes_text.bend as Y
import ./wishes.bend as Wi

# Wishes, on words that are written down here
# ===========================================

def Vs() -> List<&2, U32>:
  L.Puts([L.Known{G.Rel(), 192}, L.Known{G.Piece(), 16}], L.Puts([L.Known{G.Vars(), 4}], Sr.Zeros(90n)))

def Memory() -> Mm.Buffers:
  Mm.Buffers{Tr.Tree.set(Mm.Buffer, Tr.Tree.none{}, 0, Mm.Buffer{1024, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.none{}, 24, Me.Word.of(8388608)), 246, Me.Word.of(40)), 247, Me.Word.of(2)), 272, Me.Word.of(5)), 318, Me.Word.of(1000)), 239, Me.Word.of(4)), Tr.Tree.none{}})}

def wants() -> Sigma<&2, &2, U32, x => Sigma<&2, &2, Bool, q => {Me.Code.run(G.Group.slice(G.Wishes()), 0, 0, 0, Vs(), Memory()) == T.Code(G.Early(), 0, L.Puts([L.Known{G.Wish(), Me.Bit(q)}, L.Known{G.T2(), 1000}, L.Known{G.T(), x}], Vs()), Memory()) : Maybe<&2, Me.St>}>>:
  Wi.wants()(Vs())(Memory())(96n)(0)(0)(0)(16)(4)(8388608)(40)(2)(5)(0)(0)(1000)(0)(0)(4)((({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))))({==})(({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))))
