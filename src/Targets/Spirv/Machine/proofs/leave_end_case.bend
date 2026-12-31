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
import ./leave_end_text.bend as X
import ./leave_end.bend as Le

# A lane that left, on words that are written down here
# =====================================================
#
# The lane 1 has its slice at 320 and two entries. It waits for the work with the record at 1030, and this dispatch reads the bank 1.

def Vs() -> List<&2, U32>:
  L.Puts([L.Known{G.Rel(), 192}, L.Known{G.Base(), 320}, L.Known{G.Bank(), 1}, L.Known{G.Me(), 1}, L.Known{G.Ent(), 2}], Sr.Zeros(90n))

# the result is there, so it works again
def back.words() -> Mm.Buffers:
  Mm.Buffers{Tr.Tree.set(Mm.Buffer, Tr.Tree.set(Mm.Buffer, Tr.Tree.none{}, 0, Mm.Buffer{1024, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.none{}, 529, Me.Word.of(4)), 578, Me.Word.of(8240)), 275, Me.Word.of(4)), Tr.Tree.none{}}), 1, Mm.Buffer{4096, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.none{}, 2063, Me.Word.of(2)), 2067, Me.Word.of(1)), Tr.Tree.none{}})}

def back() -> R.Ends(Me.Code.run(G.Group.slice(G.Leave.end()), 1, 0, 0, Vs(), back.words()), X.After(2n, True{}, X.Heard.value{}, 1, 4, True{}, 4, 0, 0), Vs(), X.Facts(320, True{}, 2n, 1), back.words(), X.Areas(96n, 1030n), 320, 1, 2075):
  Le.leaves()(Vs())(back.words())(96n)(1030n)(320)(1)(2n)(True{})(X.Heard.value{})(1)(4)(True{})(4)(0)(0)(1)(2075)({==})({==})({==})((({==}, {==}), (({==}, ({==}, Unit{})), (({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))))))({==})(({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))

def back.says() -> {V.Find(R.State.ps(X.After(2n, True{}, X.Heard.value{}, 1, 4, True{}, 4, 0, 0)), 1n, 17) == Some{A.Num{1}} : Maybe<&2, A.Val>} & {V.Find(R.State.ps(X.After(2n, True{}, X.Heard.value{}, 1, 4, True{}, 4, 0, 0)), 2n, 6) == Some{A.Num{0}} : Maybe<&2, A.Val>}:
  ({==}, {==})

# there is none, and the lane was in the last dispatch: it is free, and says in the other bank too that it left
def gone.words() -> Mm.Buffers:
  Mm.Buffers{Tr.Tree.set(Mm.Buffer, Tr.Tree.set(Mm.Buffer, Tr.Tree.none{}, 0, Mm.Buffer{1024, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.none{}, 529, Me.Word.of(4)), 578, Me.Word.of(8240)), 275, Me.Word.of(4)), Tr.Tree.none{}}), 1, Mm.Buffer{4096, Tr.Tree.set(Word(32n), Tr.Tree.none{}, 2067, Me.Word.of(1)), Tr.Tree.none{}})}

def gone() -> R.Ends(Me.Code.run(G.Group.slice(G.Leave.end()), 1, 0, 0, Vs(), gone.words()), X.After(2n, True{}, X.Heard.none{}, 1, 4, True{}, 4, 0, 0), Vs(), X.Facts(320, True{}, 2n, 1), gone.words(), X.Areas(96n, 1030n), 320, 1, 2075):
  Le.leaves()(Vs())(gone.words())(96n)(1030n)(320)(1)(2n)(True{})(X.Heard.none{})(1)(4)(True{})(4)(0)(0)(1)(2075)({==})({==})({==})((({==}, {==}), (({==}, ({==}, Unit{})), (({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))))))({==})(({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))

def gone.says() -> {V.Find(R.State.ps(X.After(2n, True{}, X.Heard.none{}, 1, 4, True{}, 4, 0, 0)), 1n, 17) == Some{A.Num{0}} : Maybe<&2, A.Val>} & {V.Find(R.State.ps(X.After(2n, True{}, X.Heard.none{}, 1, 4, True{}, 4, 0, 0)), 2n, 6) == Some{A.Num{1}} : Maybe<&2, A.Val>}:
  ({==}, {==})

# it was away, as the last dispatch had one lane: it waits
def away.words() -> Mm.Buffers:
  Mm.Buffers{Tr.Tree.set(Mm.Buffer, Tr.Tree.set(Mm.Buffer, Tr.Tree.none{}, 0, Mm.Buffer{1024, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.none{}, 529, Me.Word.of(4)), 578, Me.Word.of(8240)), 275, Me.Word.of(1)), Tr.Tree.none{}}), 1, Mm.Buffer{4096, Tr.Tree.set(Word(32n), Tr.Tree.none{}, 2067, Me.Word.of(1)), Tr.Tree.none{}})}

def away() -> R.Ends(Me.Code.run(G.Group.slice(G.Leave.end()), 1, 0, 0, Vs(), away.words()), X.After(2n, True{}, X.Heard.none{}, 1, 1, True{}, 4, 0, 0), Vs(), X.Facts(320, True{}, 2n, 1), away.words(), X.Areas(96n, 1030n), 320, 1, 2075):
  Le.leaves()(Vs())(away.words())(96n)(1030n)(320)(1)(2n)(True{})(X.Heard.none{})(1)(1)(True{})(4)(0)(0)(1)(2075)({==})({==})({==})((({==}, {==}), (({==}, ({==}, Unit{})), (({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))))))({==})(({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))

def away.says() -> {V.Find(R.State.ps(X.After(2n, True{}, X.Heard.none{}, 1, 1, True{}, 4, 0, 0)), 1n, 17) == Some{A.Num{4}} : Maybe<&2, A.Val>} & {V.Find(R.State.ps(X.After(2n, True{}, X.Heard.none{}, 1, 1, True{}, 4, 0, 0)), 2n, 6) == Some{A.Num{0}} : Maybe<&2, A.Val>}:
  ({==}, {==})

# the bank does not say yet that it left: it waits
def unsaid.words() -> Mm.Buffers:
  Mm.Buffers{Tr.Tree.set(Mm.Buffer, Tr.Tree.set(Mm.Buffer, Tr.Tree.none{}, 0, Mm.Buffer{1024, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.none{}, 529, Me.Word.of(4)), 578, Me.Word.of(8240)), 275, Me.Word.of(4)), Tr.Tree.none{}}), 1, Mm.Buffer{4096, Tr.Tree.none{}, Tr.Tree.none{}})}

def unsaid() -> R.Ends(Me.Code.run(G.Group.slice(G.Leave.end()), 1, 0, 0, Vs(), unsaid.words()), X.After(2n, True{}, X.Heard.none{}, 1, 4, False{}, 4, 0, 0), Vs(), X.Facts(320, True{}, 2n, 1), unsaid.words(), X.Areas(96n, 1030n), 320, 1, 2075):
  Le.leaves()(Vs())(unsaid.words())(96n)(1030n)(320)(1)(2n)(True{})(X.Heard.none{})(1)(4)(False{})(4)(0)(0)(1)(2075)({==})({==})({==})((({==}, {==}), (({==}, ({==}, Unit{})), (({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))))))({==})(({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))

def unsaid.says() -> {V.Find(R.State.ps(X.After(2n, True{}, X.Heard.none{}, 1, 4, False{}, 4, 0, 0)), 1n, 17) == Some{A.Num{4}} : Maybe<&2, A.Val>} & {V.Find(R.State.ps(X.After(2n, True{}, X.Heard.none{}, 1, 4, False{}, 4, 0, 0)), 2n, 6) == Some{A.Num{0}} : Maybe<&2, A.Val>}:
  ({==}, {==})
