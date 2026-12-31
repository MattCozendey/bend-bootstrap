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
import ./adopt_text.bend as X
import ./adopt.bend as Ad

# A lane goes on in place of another one, on words that are written down here
# ============================================================================
#
# The lane that left had one offer: its own work with the record at 9000, and the offer with the record at 9048.

def Memory() -> Mm.Buffers:
  Mm.Buffers{Tr.Tree.set(Mm.Buffer, Tr.Tree.set(Mm.Buffer, Tr.Tree.none{}, 0, Mm.Buffer{1024, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.none{}, 54, Me.Word.of(8192)), 486, Me.Word.of(8240)), Tr.Tree.none{}}), 1, Mm.Buffer{4096, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.none{}, 2068, Me.Word.of(8320)), 2080, Me.Word.of(2)), 2082, Me.Word.of(8800)), 2083, Me.Word.of(77)), 2200, Me.Word.of(500)), 2084, Me.Word.of(8880)), 2085, Me.Word.of(21)), 2086, Me.Word.of(9000)), 2087, Me.Word.of(3)), 2088, Me.Word.of(8896)), 2089, Me.Word.of(22)), 2090, Me.Word.of(9048)), 2091, Me.Word.of(1)), Tr.Tree.none{}})}

def Es() -> X.Ents():
  [X.Ent{A.Num{8880}, A.Num{21}, A.Num{9000}, A.Num{3}}, X.Ent{A.Num{8896}, A.Num{22}, A.Num{9048}, A.Num{1}}]

def Os() -> X.Ents():
  [X.Ent{A.Num{0}, A.Num{0}, A.Num{0}, A.Num{0}}, X.Ent{A.Num{0}, A.Num{0}, A.Num{0}, A.Num{0}}, X.Ent{A.Num{0}, A.Num{0}, A.Num{0}, A.Num{0}}, X.Ent{A.Num{0}, A.Num{0}, A.Num{0}, A.Num{0}}, X.Ent{A.Num{0}, A.Num{0}, A.Num{0}, A.Num{0}}, X.Ent{A.Num{0}, A.Num{0}, A.Num{0}, A.Num{0}}, X.Ent{A.Num{0}, A.Num{0}, A.Num{0}, A.Num{0}}, X.Ent{A.Num{0}, A.Num{0}, A.Num{0}, A.Num{0}}]

def Rs() -> A.Areas():
  X.Areas(192n, 1030n, 1040n, 64n, 72n, 1100n, Es())

# the lane is the first one, and the value is 5
def Vs() -> List<&2, U32>:
  L.Puts([L.Known{G.Rel(), 384}, L.Known{Ma.Fp(), 72}, L.Known{G.KL(), 5}, L.Known{G.KH(), 3}], Sr.Zeros(90n))

def fine() -> A.Areas.fine(Rs()):
  (({==}, {==}), (({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))), (({==}, {==}), (({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))), (({==}, {==}), (({==}, ({==}, ({==}, ({==}, Unit{})))), (({==}, {==}), (({==}, ({==}, ({==}, Unit{}))), (({==}, {==}), (({==}, ({==}, Unit{})), (({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{}))))))))))))))

def State() -> R.State:
  R.State{X.Sets(Es(), A.Num{77}, 500), X.Words(A.Num{9000}, Es(), X.Over(Es(), Os()), A.Num{77}, 500, A.Num{5}, A.Num{3}, A.Ptr{6n, 0}, A.Num{77})}

# the word 100 of the cells, among the frames that are watched, stays
def end() -> R.Ends(Me.Code.run(G.Group.slice(G.Adopt()), 0, 0, 0, Vs(), Memory()), State(), Vs(), X.Facts(0, A.Num{5}, A.Num{3}), Memory(), Rs(), 0, 1, 200):
  Ad.adopts()(Vs())(Memory())(Rs())(0)(0)(192n)(1030n)(1040n)(64n)(72n)(1100n)(Es())(Os())(A.Num{77})(500)(A.Num{5})(A.Num{3})(A.Num{0})(A.Num{0})(A.Num{0})(A.Num{0})(1)(200)({==})({==})({==})({==})(fine())({==})(({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))))))))))))))))))))))))))))))))))))))))))))))))))))(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))))))))))))))))))

# it works for the record at 9000 now, has two entries, and goes on at the word 501 of the code
def says() -> {V.Find(R.State.ps(State()), 1n, G.At.own()) == Some{A.Num{9000}} : Maybe<&2, A.Val>} & {V.Find(R.State.ps(State()), 1n, 66) == Some{A.Num{9048}} : Maybe<&2, A.Val>} & {V.Known(R.State.us(State()), G.Ent()) == Some{A.Num{2}} : Maybe<&2, A.Val>} &
    {V.Known(R.State.us(State()), Ma.Next()) == Some{A.Num{501}} : Maybe<&2, A.Val>}:
  ({==}, ({==}, ({==}, {==})))
