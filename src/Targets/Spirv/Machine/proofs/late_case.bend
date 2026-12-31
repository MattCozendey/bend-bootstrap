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
import ./late_text.bend as X
import ./late.bend as La

# Late on words that are written down here
# =========================================
#
# There are 3 entries: the own work, and two offers whose calls the lane runs itself. When both have a result, it takes the first of them, the entry 1.

def Memory() -> Mm.Buffers:
  Mm.Buffers{Tr.Tree.set(Mm.Buffer, Tr.Tree.set(Mm.Buffer, Tr.Tree.none{}, 0, Mm.Buffer{1024, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.none{}, 54, Me.Word.of(8192)), 449, Me.Word.of(3)), 450, Me.Word.of(8240)), 451, Me.Word.of(2)), 453, Me.Word.of(2)), Tr.Tree.none{}}), 1, Mm.Buffer{4096, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.none{}, 132, Me.Word.of(8800)), 133, Me.Word.of(77)), 2064, Me.Word.of(5)), 2065, Me.Word.of(3)), 2200, Me.Word.of(500)), Tr.Tree.none{}})}

def Es() -> X.Ents():
  [X.Ent{A.Num{0}, A.Num{0}, A.Num{0}, 3}, X.Ent{A.Ptr{5n, 0}, A.Num{77}, A.Ptr{2n, 0}, 2}, X.Ent{A.Num{0}, A.Num{0}, A.Num{0}, 2}, X.Ent{A.Num{0}, A.Num{0}, A.Num{0}, 0}, X.Ent{A.Num{0}, A.Num{0}, A.Num{0}, 0}, X.Ent{A.Num{0}, A.Num{0}, A.Num{0}, 0}, X.Ent{A.Num{0}, A.Num{0}, A.Num{0}, 0}, X.Ent{A.Num{0}, A.Num{0}, A.Num{0}, 0}]

def Rs() -> A.Areas():
  X.Areas(192n, 1030n, 64n, 72n, 1100n)

def Vs() -> List<&2, U32>:
  L.Puts([L.Known{G.Rel(), 384}, L.Known{Ma.Fp(), 72}, L.Known{G.Fc(), 3}, L.Known{G.Ready(), 6}, L.Known{G.Phase(), 2}], Sr.Zeros(90n))

def fine() -> A.Areas.fine(Rs()):
  (({==}, {==}), (({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))), (({==}, {==}), (({==}, ({==}, ({==}, ({==}, Unit{})))), (({==}, {==}), (({==}, ({==}, ({==}, Unit{}))), (({==}, {==}), (({==}, ({==}, Unit{})), (({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{}))))))))))))

def State() -> R.State:
  R.State{X.Sets(1, A.Num{5}, A.Num{3}, A.Num{77}, 500), X.Words(Es(), A.Num{5}, A.Num{3}, 500, A.Num{5}, A.Num{3}, A.Ptr{5n, 0}, A.Num{77})}

# the word 100 of the cells stays
def end() -> R.Ends(Me.Code.run(G.Group.slice(G.Late()), 0, 0, 0, Vs(), Memory()), State(), Vs(), X.Facts(0, 3, 6, 2), Memory(), Rs(), 0, 1, 100):
  La.lates()(Vs())(Memory())(Rs())(0)(0)(192n)(1030n)(64n)(72n)(1100n)(Es())(1n)(3)(6)(2)(A.Num{77})(500)(A.Num{5})(A.Num{3})(A.Num{0})(A.Num{0})(A.Num{0})(A.Num{0})(1)(100)({==})({==})(({==}, Unit{}))({==})({==})(fine())({==})(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))))))))))))))))))))))))))))))))))(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))))))))))))))))))

# the lane has one entry now, its own work, and goes on at the word 501 of the code with the value 5
def says() -> {V.Known(R.State.us(State()), G.Ent()) == Some{A.Num{1}} : Maybe<&2, A.Val>} & {V.Known(R.State.us(State()), Ma.Next()) == Some{A.Num{501}} : Maybe<&2, A.Val>} & {V.Find(R.State.ps(State()), 4n, 0) == Some{A.Num{5}} : Maybe<&2, A.Val>}:
  ({==}, ({==}, {==}))

# when only the entry 2 had a result, and the lane had dropped it, nothing is late
def Ws() -> List<&2, U32>:
  L.Puts([L.Known{G.Rel(), 384}, L.Known{G.Fc(), 2}, L.Known{G.Ready(), 4}], Sr.Zeros(90n))

def Fs() -> X.Ents():
  [X.Ent{A.Num{0}, A.Num{0}, A.Num{0}, 3}, X.Ent{A.Num{0}, A.Num{0}, A.Num{8240}, 2}, X.Ent{A.Num{0}, A.Num{0}, A.Num{0}, 2}, X.Ent{A.Num{0}, A.Num{0}, A.Num{0}, 0}, X.Ent{A.Num{0}, A.Num{0}, A.Num{0}, 0}, X.Ent{A.Num{0}, A.Num{0}, A.Num{0}, 0}, X.Ent{A.Num{0}, A.Num{0}, A.Num{0}, 0}, X.Ent{A.Num{0}, A.Num{0}, A.Num{0}, 0}]

def stays() -> R.Ends(Me.Code.run(G.Group.slice(G.Late()), 0, 0, 0, Ws(), Memory()), R.State{X.Start(), X.Links(Fs(), 0)}, Ws(), X.Facts.none(0, 2, 4), Memory(), X.Areas.none(192n), 0, 1, 100):
  La.nones()(Ws())(Memory())(192n)(0)(0)(Fs())(2)(4)(1)(100)({==})(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))((({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))))({==})(({==}, ({==}, ({==}, ({==}, Unit{})))))((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))))))))))(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))
