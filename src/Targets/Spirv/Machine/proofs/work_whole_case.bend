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
import ./leave_end_text.bend as Y
import ./leave_end.bend as Le
import ./leave_end_case.bend as Ca
import ./work_start_text.bend as W
import ./work_start.bend as Ws
import ./work_over_text.bend as P
import ./work_whole_text.bend as X2
import ./work_whole.bend as Wh

# Work.start as a whole, on words that are written down here
# ==========================================================
#
# The lane 1 of ./leave_end_case.bend: it has two entries, and the record of its own work is at the place 1050.

def Vs() -> List<&2, U32>:
  Ca.Vs()

# the result is there, and somebody needs the own work: it works again
def back.words() -> Mm.Buffers:
  Mm.Buffers{Tr.Tree.set(Mm.Buffer, Tr.Tree.set(Mm.Buffer, Tr.Tree.none{}, 0, Mm.Buffer{1024, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.none{}, 529, Me.Word.of(4)), 578, Me.Word.of(8240)), 275, Me.Word.of(4)), 614, Me.Word.of(8400)), Tr.Tree.none{}}), 1, Mm.Buffer{4096, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.none{}, 2063, Me.Word.of(2)), 2067, Me.Word.of(1)), Tr.Tree.none{}})}

def back() -> T.Until(T.Code(G.Work.start(), 1, Vs(), back.words()), P.Next(X2.Look(X2.Does.left{2n, Y.Heard.value{}, True{}, 0, 0, 0}, 0, 0, 0)), X2.After(X2.Does.left{2n, Y.Heard.value{}, True{}, 0, 0, 0}, True{}, 1, 4), 1, Vs(), X2.Facts(X2.Does.left{2n, Y.Heard.value{}, True{}, 0, 0, 0}, 320, True{}, 1, 0, 0, 0), back.words(), X2.Areas(X2.Does.left{2n, Y.Heard.value{}, True{}, 0, 0, 0}, 96n, 1030n, 1050n), 320, 1, 2075):
  Wh.whole()(Vs())(back.words())(Vs())(back.words())(96n)(1030n)(1050n)(320)(1)(True{})(1)(0)(0)(0)(4)(X2.Does.left{2n, Y.Heard.value{}, True{}, 0, 0, 0})(1)(2075)(Ws.skips()(Vs())(back.words())(1)(0)({==})({==}))({==})(({==}, {==}))({==})((({==}, {==}), (({==}, ({==}, ({==}, Unit{}))), (({==}, {==}), (({==}, ({==}, Unit{})), (({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))))))))({==})(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))

def back.says() -> {V.Find(R.State.ps(X2.After(X2.Does.left{2n, Y.Heard.value{}, True{}, 0, 0, 0}, True{}, 1, 4)), 1n, 17) == Some{A.Num{1}} : Maybe<&2, A.Val>} & {V.Known(R.State.us(X2.After(X2.Does.left{2n, Y.Heard.value{}, True{}, 0, 0, 0}, True{}, 1, 4)), Ma.Run()) == Some{A.Num{1}} : Maybe<&2, A.Val>}:
  ({==}, {==})

# the result is there, but nobody needs the own work any more: it ends it
def over.words() -> Mm.Buffers:
  Mm.Buffers{Tr.Tree.set(Mm.Buffer, Tr.Tree.set(Mm.Buffer, Tr.Tree.none{}, 0, Mm.Buffer{1024, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.none{}, 529, Me.Word.of(4)), 578, Me.Word.of(8240)), 275, Me.Word.of(4)), 614, Me.Word.of(8400)), Tr.Tree.none{}}), 1, Mm.Buffer{4096, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.none{}, 2063, Me.Word.of(2)), 2067, Me.Word.of(1)), 2110, Me.Word.of(1)), Tr.Tree.none{}})}

def over() -> T.Until(T.Code(G.Work.start(), 1, Vs(), over.words()), P.Next(X2.Look(X2.Does.left{2n, Y.Heard.value{}, True{}, 0, 0, 1}, 0, 0, 0)), X2.After(X2.Does.left{2n, Y.Heard.value{}, True{}, 0, 0, 1}, True{}, 1, 4), 1, Vs(), X2.Facts(X2.Does.left{2n, Y.Heard.value{}, True{}, 0, 0, 1}, 320, True{}, 1, 0, 0, 0), over.words(), X2.Areas(X2.Does.left{2n, Y.Heard.value{}, True{}, 0, 0, 1}, 96n, 1030n, 1050n), 320, 1, 2075):
  Wh.whole()(Vs())(over.words())(Vs())(over.words())(96n)(1030n)(1050n)(320)(1)(True{})(1)(0)(0)(0)(4)(X2.Does.left{2n, Y.Heard.value{}, True{}, 0, 0, 1})(1)(2075)(Ws.skips()(Vs())(over.words())(1)(0)({==})({==}))({==})(({==}, {==}))({==})((({==}, {==}), (({==}, ({==}, ({==}, Unit{}))), (({==}, {==}), (({==}, ({==}, Unit{})), (({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))))))))({==})(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))

def over.says() -> {V.Find(R.State.ps(X2.After(X2.Does.left{2n, Y.Heard.value{}, True{}, 0, 0, 1}, True{}, 1, 4)), 1n, 17) == Some{A.Num{5}} : Maybe<&2, A.Val>} & {V.Known(R.State.us(X2.After(X2.Does.left{2n, Y.Heard.value{}, True{}, 0, 0, 1}, True{}, 1, 4)), Ma.Run()) == Some{A.Num{0}} : Maybe<&2, A.Val>}:
  ({==}, {==})

# there is no result: it is free
def gone.words() -> Mm.Buffers:
  Mm.Buffers{Tr.Tree.set(Mm.Buffer, Tr.Tree.set(Mm.Buffer, Tr.Tree.none{}, 0, Mm.Buffer{1024, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.none{}, 529, Me.Word.of(4)), 578, Me.Word.of(8240)), 275, Me.Word.of(4)), 614, Me.Word.of(8400)), Tr.Tree.none{}}), 1, Mm.Buffer{4096, Tr.Tree.set(Word(32n), Tr.Tree.none{}, 2067, Me.Word.of(1)), Tr.Tree.none{}})}

def gone() -> T.Until(T.Code(G.Work.start(), 1, Vs(), gone.words()), P.Next(X2.Look(X2.Does.left{2n, Y.Heard.none{}, True{}, 0, 0, 0}, 0, 0, 0)), X2.After(X2.Does.left{2n, Y.Heard.none{}, True{}, 0, 0, 0}, True{}, 1, 4), 1, Vs(), X2.Facts(X2.Does.left{2n, Y.Heard.none{}, True{}, 0, 0, 0}, 320, True{}, 1, 0, 0, 0), gone.words(), X2.Areas(X2.Does.left{2n, Y.Heard.none{}, True{}, 0, 0, 0}, 96n, 1030n, 1050n), 320, 1, 2075):
  Wh.whole()(Vs())(gone.words())(Vs())(gone.words())(96n)(1030n)(1050n)(320)(1)(True{})(1)(0)(0)(0)(4)(X2.Does.left{2n, Y.Heard.none{}, True{}, 0, 0, 0})(1)(2075)(Ws.skips()(Vs())(gone.words())(1)(0)({==})({==}))({==})(({==}, {==}))({==})((({==}, {==}), (({==}, ({==}, ({==}, Unit{}))), (({==}, {==}), (({==}, ({==}, Unit{})), (({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))))))))({==})(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))

def gone.says() -> {V.Find(R.State.ps(X2.After(X2.Does.left{2n, Y.Heard.none{}, True{}, 0, 0, 0}, True{}, 1, 4)), 1n, 17) == Some{A.Num{0}} : Maybe<&2, A.Val>} & {V.Known(R.State.us(X2.After(X2.Does.left{2n, Y.Heard.none{}, True{}, 0, 0, 0}, True{}, 1, 4)), Ma.Run()) == Some{A.Num{0}} : Maybe<&2, A.Val>}:
  ({==}, {==})

# in all of them the lane is done then
def done() -> {P.Next(X2.Look(X2.Does.left{2n, Y.Heard.value{}, True{}, 0, 0, 0}, 0, 0, 0)) == Ma.End() : Sh.Code}:
  Wh.helper.look()(X2.Does.left{2n, Y.Heard.value{}, True{}, 0, 0, 0})(0)(0)
