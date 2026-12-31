import Base
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Tr
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/shader.bend as Sr
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/drops.bend as D
import ./lanes_state.bend as S
import ./lanes_fails.bend as F
import ./lanes_gives_back.bend as B

# A lane that fails, on words that are written down here
# ========================================================
#
# The lane 3 has the own work with the record 1030, and one offer with the record 1100 that has no result. The dispatch reads the bank 0. end: the first word of its control; fail: Fail.

def Vs(+me: U32, +fail: U32) -> List<&2, U32>:
  Le.Puts([Le.Known{G.Rel(), 160}, Le.Known{G.Fc(), 2}, Le.Known{G.Me(), me}, Le.Known{G.Fail(), fail}], Sr.Zeros(90n))

def Mem(+end: U32) -> Mm.Buffers:
  Mm.Buffers{Tr.Tree.set(Mm.Buffer, Tr.Tree.set(Mm.Buffer, Tr.Tree.none{}, 0, Mm.Buffer{1024, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.none{}, 0, Me.Word.of(end)), 262, Me.Word.of(8240)), 224, Me.Word.of(8240)), 225, Me.Word.of(3)), 226, Me.Word.of(8800)), 227, Me.Word.of(1)), Tr.Tree.none{}}), 1, Mm.Buffer{4096, Tr.Tree.none{}, Tr.Tree.none{}})}

def Es() -> D.Slots():
  [D.Slot{8240, 3}, D.Slot{8800, 1}, D.Slot{0, 0}, D.Slot{0, 0}, D.Slot{0, 0}, D.Slot{0, 0}, D.Slot{0, 0}, D.Slot{0, 0}]

# a jump had a wrong number of words
def wrong() -> {R.Run(G.Group.end(), 0, 0, Vs(3, 0), Mem(6)) == R.Run(B.Rest(), 0, 0, Le.Puts(F.Vars(), Me.With(U32, Vs(3, 0), G.Fail(), 0, 1)), F.After(Es(), 160, 1030n, 0, 2, 0, B.Mem(True{}, Mem(6)))) : R.End()}:
  B.gives.back()(Vs(3, 0))(Mem(6))(1n)(1030n)(0)(2)(0)(0)(3)(0)(6)(Es())({==})(({==}, {==}))({==})(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))))({==})({==})((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))((Unit{}, ((4096, ({==}, {==})), (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, Unit{})))))))))({==})({==})(((4096, ({==}, {==})), ((1024, ({==}, {==})), ((1024, ({==}, {==})), (1024, ({==}, {==}))))))

# the lane has given up
def gave.up() -> {R.Run(G.Group.end(), 0, 0, Vs(3, 1), Mem(0)) == R.Run(B.Rest(), 0, 0, Le.Puts(F.Vars(), Vs(3, 1)), F.After(Es(), 160, 1030n, 0, 2, 0, Mem(0))) : R.End()}:
  B.gives.back()(Vs(3, 1))(Mem(0))(1n)(1030n)(0)(2)(0)(1)(3)(0)(0)(Es())({==})(({==}, {==}))({==})(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))))({==})({==})((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))((Unit{}, ((4096, ({==}, {==})), (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, (Unit{}, Unit{})))))))))({==})({==})(((4096, ({==}, {==})), ((1024, ({==}, {==})), ((1024, ({==}, {==})), (1024, ({==}, {==}))))))

# nobody needs the record 1100, and the record 1030 never has a result: the next dispatch reads the bank 1
def told() -> S.Note.is(F.After(Es(), 160, 1030n, 0, 2, 0, Mem(0)), 1100n, 10, 1) & S.Note.is(F.After(Es(), 160, 1030n, 0, 2, 0, Mem(0)), 1030n, 3, 3):
  ({==}, {==})

# the first lane comes to a wrong jump in its own work: nothing is given back, and the 6 stays
def first() -> {R.Run(G.Group.end(), 0, 0, Vs(0, 0), Mem(6)) == R.Run(B.Rest(), 0, 0, Vs(0, 0), Mem(6)) : R.End()}:
  B.goes.on()(Vs(0, 0))(Mem(6))(160)(0)(2)(0)(0)(0)(0)(6)({==})({==})(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))))({==})
