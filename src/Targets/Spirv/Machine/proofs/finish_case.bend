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
import ./areas_then.bend as T
import ./finish_text.bend as F
import ./finish.bend as Fi
import ./leave_end_text.bend as X
import ./leave_end.bend as Le

# Finish and Leave.end on words that are written down here
# =========================================================
#
# This dispatch reads the bank 1. The record of the work is at 1030, and its value is 5.

def Vs() -> List<&2, U32>:
  L.Puts([L.Known{G.Rel(), 384}, L.Known{G.Bank(), 1}, L.Known{Ma.Alt(), 76}, L.Known{G.Ent(), 2}], Sr.Zeros(90n))

def Finish.m0() -> Mm.Buffers:
  Mm.Buffers{Tr.Tree.set(Mm.Buffer, Tr.Tree.set(Mm.Buffer, Tr.Tree.none{}, 0, Mm.Buffer{1024, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.none{}, 401, Me.Word.of(1)), 486, Me.Word.of(8240)), 152, Me.Word.of(5)), 153, Me.Word.of(3)), Tr.Tree.none{}}), 1, Mm.Buffer{4096, Tr.Tree.none{}, Tr.Tree.none{}})}

def Finish.m1() -> Mm.Buffers:
  Mm.Buffers{Tr.Tree.set(Mm.Buffer, Tr.Tree.set(Mm.Buffer, Tr.Tree.none{}, 0, Mm.Buffer{1024, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.none{}, 401, Me.Word.of(1)), 486, Me.Word.of(8240)), 152, Me.Word.of(5)), 153, Me.Word.of(3)), Tr.Tree.none{}}), 1, Mm.Buffer{4096, Tr.Tree.set(Word(32n), Tr.Tree.none{}, 2067, Me.Word.of(1)), Tr.Tree.none{}})}

# the lane that offered is there: the record gets the value, and the bank 0 says so. The word 3 of the next record stays
def gives() -> T.Until(Me.Code.run(G.Group.slice(G.Finish()), 0, 0, 0, Vs(), Finish.m0()), F.Rest(), F.Given(0, 0, 0, 0, A.Num{5}, A.Num{3}, True{}), 0, Vs(), F.Facts(0, True{}), Finish.m0(), F.Areas(192n, 1030n, 76n), 0, 1, 2075):
  Fi.gives()(Vs())(Finish.m0())(192n)(1030n)(76n)(0)(0)(True{})(1)(A.Num{0})(0)(0)(0)(A.Num{0})(A.Num{0})(0)(0)(A.Num{5})(A.Num{3})(1)(2075)({==})((({==}, {==}), (({==}, ({==}, ({==}, Unit{}))), (({==}, {==}), (({==}, ({==}, Unit{})), (({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))))))))({==})(({==}, ({==}, ({==}, ({==}, Unit{})))))((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))))))(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))

# it has left: this lane goes on in its place
def takes() -> T.Until(Me.Code.run(G.Group.slice(G.Finish()), 0, 0, 0, Vs(), Finish.m1()), G.Adopt(), R.State{F.Read(A.Num{5}, A.Num{3}), F.Words(1, A.Num{0}, 0, 0, 0, A.Num{0}, A.Num{0}, 0, 1, A.Num{5}, A.Num{3})}, 0, Vs(), F.Facts(0, True{}), Finish.m1(), F.Areas(192n, 1030n, 76n), 0, 1, 2075):
  Fi.takes()(Vs())(Finish.m1())(192n)(1030n)(76n)(0)(0)(True{})(1)(A.Num{0})(0)(0)(0)(A.Num{0})(A.Num{0})(0)(1)(A.Num{5})(A.Num{3})(1)(2075)({==})((({==}, {==}), (({==}, ({==}, ({==}, Unit{}))), (({==}, {==}), (({==}, ({==}, Unit{})), (({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))))))))({==})(({==}, ({==}, ({==}, ({==}, Unit{})))))((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))))))(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))

def says() -> {V.Find(R.State.ps(F.Given(0, 0, 0, 0, A.Num{5}, A.Num{3}, True{})), 2n, 2) == Some{A.Num{2}} : Maybe<&2, A.Val>} & {V.Find(R.State.ps(F.Given(0, 0, 0, 0, A.Num{5}, A.Num{3}, True{})), 2n, 3) == Some{A.Num{0}} : Maybe<&2, A.Val>} &
    {A.Real(A.Ptr{2n, 3}, F.Areas(192n, 1030n, 76n)) == 8252 : U32}:
  ({==}, ({==}, {==}))

# the lane left in the last dispatch. The result is there now, or it is not
def Leave.back() -> Mm.Buffers:
  Mm.Buffers{Tr.Tree.set(Mm.Buffer, Tr.Tree.set(Mm.Buffer, Tr.Tree.none{}, 0, Mm.Buffer{1024, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.none{}, 401, Me.Word.of(4)), 450, Me.Word.of(8240)), Tr.Tree.none{}}), 1, Mm.Buffer{4096, Tr.Tree.set(Word(32n), Tr.Tree.none{}, 2063, Me.Word.of(2)), Tr.Tree.none{}})}

def back() -> R.Ends(Me.Code.run(G.Group.slice(G.Leave.end()), 0, 0, 0, Vs(), Leave.back()), X.After(2n, True{}, X.Heard.value{}, 0, 0, 0), Vs(), X.Facts(0, True{}, 2n), Leave.back(), X.Areas(192n, 1030n), 0, 1, 2075):
  Le.leaves()(Vs())(Leave.back())(192n)(1030n)(0)(0)(2n)(True{})(X.Heard.value{})(4)(0)(0)(0)(1)(2075)({==})({==})((({==}, {==}), (({==}, ({==}, Unit{})), (({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))))))({==})(({==}, ({==}, ({==}, ({==}, Unit{})))))((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))

def Leave.gone() -> Mm.Buffers:
  Mm.Buffers{Tr.Tree.set(Mm.Buffer, Tr.Tree.set(Mm.Buffer, Tr.Tree.none{}, 0, Mm.Buffer{1024, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.none{}, 401, Me.Word.of(4)), 450, Me.Word.of(8240)), Tr.Tree.none{}}), 1, Mm.Buffer{4096, Tr.Tree.none{}, Tr.Tree.none{}})}

def gone() -> R.Ends(Me.Code.run(G.Group.slice(G.Leave.end()), 0, 0, 0, Vs(), Leave.gone()), X.After(2n, True{}, X.Heard.none{}, 0, 0, 0), Vs(), X.Facts(0, True{}, 2n), Leave.gone(), X.Areas(192n, 1030n), 0, 1, 2075):
  Le.leaves()(Vs())(Leave.gone())(192n)(1030n)(0)(0)(2n)(True{})(X.Heard.none{})(4)(0)(0)(0)(1)(2075)({==})({==})((({==}, {==}), (({==}, ({==}, Unit{})), (({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))))))({==})(({==}, ({==}, ({==}, ({==}, Unit{})))))((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))
