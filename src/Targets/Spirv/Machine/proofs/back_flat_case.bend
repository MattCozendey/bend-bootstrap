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
import ./back_text.bend as Y
import ./back_flat_text.bend as F
import ./back_flat.bend as Ba

# Back.go with flat arrays, on words that are written down here
# ==============================================================
#
# The function of the checkpoint has the number 50 in the code. The table of the places is at 60, and the place of this function is 200. The words 0 to 13 of the arrays are 100 to 113.

def Vs() -> List<&2, U32>:
  L.Puts([L.Known{G.Rel(), 384}, L.Known{Ma.Two(), 8}, L.Known{G.Ent(), 3}, L.Known{G.Flat(), 1}], Sr.Zeros(90n))

def Memory() -> Mm.Buffers:
  Mm.Buffers{Tr.Tree.set(Mm.Buffer, Tr.Tree.set(Mm.Buffer, Tr.Tree.set(Mm.Buffer, Tr.Tree.none{}, 0, Mm.Buffer{1024, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.none{}, 511, Me.Word.of(3)), 503, Me.Word.of(4)), 506, Me.Word.of(5)), 401, Me.Word.of(6)), 431, Me.Word.of(4)), 433, Me.Word.of(2)), 508, Me.Word.of(9)), 509, Me.Word.of(10)), 488, Me.Word.of(11)), 464, Me.Word.of(12)), 465, Me.Word.of(13)), 468, Me.Word.of(14)), 442, Me.Word.of(15)), 443, Me.Word.of(50)), 444, Me.Word.of(17)), 445, Me.Word.of(18)), 446, Me.Word.of(19)), 447, Me.Word.of(20)), 12, Me.Word.of(21)), 40, Me.Word.of(22)), 50, Me.Word.of(23)), 16, Me.Word.of(24)), 18, Me.Word.of(25)), 56, Me.Word.of(26)), 42, Me.Word.of(27)), 44, Me.Word.of(28)), 20, Me.Word.of(29)), 22, Me.Word.of(30)), 24, Me.Word.of(31)), 26, Me.Word.of(32)), 144, Me.Word.of(33)), 145, Me.Word.of(34)), 146, Me.Word.of(35)), 147, Me.Word.of(36)), Tr.Tree.none{}}), 2, Mm.Buffer{1024, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.none{}, 0, Me.Word.of(100)), 1, Me.Word.of(101)), 2, Me.Word.of(102)), 3, Me.Word.of(103)), 4, Me.Word.of(104)), 5, Me.Word.of(105)), 6, Me.Word.of(106)), 7, Me.Word.of(107)), 8, Me.Word.of(108)), 9, Me.Word.of(109)), 10, Me.Word.of(110)), 11, Me.Word.of(111)), 12, Me.Word.of(112)), 13, Me.Word.of(113)), Tr.Tree.none{}}), 3, Mm.Buffer{256, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.none{}, 1, Me.Word.of(60)), 50, Me.Word.of(3)), 105, Me.Word.of(200)), Tr.Tree.none{}})}

def After() -> R.State:
  F.Back(8n, 200, 0, 3, 4, 5, 6, 4, 2, 9, 10, 11, 12, 13, 14, 15, 50, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 0, 31, 32, 0, 33, 34, 35, 36)

def backs() -> F.Ends(Me.Code.run(G.Group.slice(G.Back.go()), 0, 0, 0, Vs(), Memory()), After(), Vs(), F.Facts(0, 8n), Memory(), Y.Areas(192n, 8n), 0, 0, 5):
  Ba.backs()(Vs())(Memory())(192n)(8n)(0)(0)(60)(3)(200)(0)(3)(4)(5)(6)(4)(2)(9)(10)(11)(12)(13)(14)(15)(50)(17)(18)(19)(20)(21)(22)(23)(24)(25)(26)(27)(28)(29)(30)(0)(31)(32)(0)(33)(34)(35)(36)(0)(5)(1024)({==})({==})({==})({==})({==})({==})((({==}, {==}), (({==}, ({==}, Unit{})), (({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))))))({==})(({==}, ({==}, ({==}, ({==}, Unit{})))))((({==}, {==}), ((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))))))))))))))))))))))))))))))))(({==}, (({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))))))))))))))))

# it goes on at the word 201 of the code, with the function 50 and its frame, and without entries
def says() -> {V.Known(R.State.us(After()), Ma.Next()) == Some{A.Num{201}} : Maybe<&2, A.Val>} & {V.Known(R.State.us(After()), G.Ent()) == Some{A.Num{0}} : Maybe<&2, A.Val>} & {V.Find(R.State.ps(After()), 2n, 2) == Some{A.Num{50}} : Maybe<&2, A.Val>} & {V.Find(R.State.ps(After()), 1n, G.At.mode()) == Some{A.Num{G.Mode.off()}} : Maybe<&2, A.Val>}:
  ({==}, ({==}, ({==}, {==})))
