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

# The start of the work, on words that are written down here
# ==========================================================
#
# The lane 1 of ./leave_end_case.bend: it left, and the result that it waited for is there.

def Vs() -> List<&2, U32>:
  Ca.Vs()

def lefts() -> T.Until(T.Code(W.Second(), 1, Vs(), Ca.back.words()), W.Part(), Y.After(2n, True{}, Y.Heard.value{}, 1, 4, True{}, 4, 0, 0), 1, Vs(), Y.Facts(320, True{}, 2n, 1), Ca.back.words(), Y.Areas(96n, 1030n), 320, 1, 2075):
  Ws.lefts()(Vs())(Ca.back.words())(96n)(1030n)(320)(1)(2n)(True{})(Y.Heard.value{})(1)(0)(4)(True{})(0)(0)(1)(2075)({==})({==})({==})({==})({==})((({==}, {==}), (({==}, ({==}, Unit{})), (({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))))))({==})(({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))

# a lane that works
def Busy() -> Mm.Buffers:
  Mm.Buffers{Tr.Tree.set(Mm.Buffer, Tr.Tree.none{}, 0, Mm.Buffer{1024, Tr.Tree.set(Word(32n), Tr.Tree.none{}, 529, Me.Word.of(1)), Tr.Tree.none{}})}

def stays() -> {T.Code(W.Second(), 1, Vs(), Busy()) == T.Code(W.Part(), 1, Vs(), Busy()) : Maybe<&2, Me.St>}:
  Ws.stays()(Vs())(Busy())(96n)(320)(1)(1)(0)(1)({==})({==})((({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))))({==})(({==}, ({==}, ({==}, ({==}, Unit{})))))((({==}, {==}), Unit{}))

# its board, the word 192 + 109 of its slice or the one 5 after that, says nothing, so it neither gives nor takes
def skips() -> {T.Code(G.Work.start(), 1, Vs(), Busy()) == T.Code(W.Second(), 1, Vs(), Busy()) : Maybe<&2, Me.St>}:
  Ws.skips()(Vs())(Busy())(1)(0)({==})({==})

# the first lane at its own work
def Owner.vars() -> List<&2, U32>:
  L.Puts([L.Known{G.Rel(), 192}], Sr.Zeros(90n))

def owner() -> {T.Code(W.Second(), 0, Owner.vars(), Busy()) == Some{Me.St{Owner.vars(), Busy()}} : Maybe<&2, Me.St>}:
  Ws.owner()(Owner.vars())(Busy())(96n)(0)(0)(0)(0)(0)({==})((({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))))({==})(({==}, ({==}, ({==}, ({==}, Unit{})))))((({==}, {==}), Unit{}))
