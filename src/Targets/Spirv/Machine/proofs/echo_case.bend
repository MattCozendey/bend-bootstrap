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
import ./echo_text.bend as X
import ./echo.bend as E

# Echo on words that are written down here
# =========================================
#
# This dispatch reads the bank 1. The record is at 1030, that is at the word 2060, and the links at the word 384: At.echo is the word 488.

def Vs() -> List<&2, U32>:
  L.Puts([L.Known{G.Rel(), 384}, L.Known{G.Bank(), 1}], Sr.Zeros(90n))

# ec: At.echo. The lane says 2
def Mem(+ec: U32) -> Mm.Buffers:
  Mm.Buffers{Tr.Tree.set(Mm.Buffer, Tr.Tree.set(Mm.Buffer, Tr.Tree.none{}, 0, Mm.Buffer{1024, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.none{}, 488, Me.Word.of(ec)), 489, Me.Word.of(2)), Tr.Tree.none{}}), 1, Mm.Buffer{4096, Tr.Tree.none{}, Tr.Tree.none{}})}

# the word of the bank 0 is still to be said: 8240 + 8. The record has it after that, and the lane owes nothing. The word 3 of the next record stays
def says() -> R.Ends(Me.Code.run(G.Group.slice(G.Echo()), 0, 0, 0, Vs(), Mem(8248)), X.After(Some{False{}}, True{}, 2, 0, 0), Vs(), X.Facts(0, True{}), Mem(8248), X.Areas(192n, 1030n), 0, 1, 2075):
  E.proven()(Vs())(Mem(8248))(192n)(1030n)(0)(0)(True{})(Some{False{}})(2)(0)(0)(1)(2075)((({==}, {==}), (({==}, ({==}, Unit{})), (({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))))))({==})(({==}, ({==}, ({==}, Unit{}))))((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))(({==}, ({==}, ({==}, ({==}, Unit{})))))

# this dispatch reads the bank of the word: the lane waits
def waits() -> R.Ends(Me.Code.run(G.Group.slice(G.Echo()), 0, 0, 0, Vs(), Mem(8252)), X.After(Some{True{}}, True{}, 2, 0, 0), Vs(), X.Facts(0, True{}), Mem(8252), X.Areas(192n, 1030n), 0, 1, 2075):
  E.proven()(Vs())(Mem(8252))(192n)(1030n)(0)(0)(True{})(Some{True{}})(2)(0)(0)(1)(2075)((({==}, {==}), (({==}, ({==}, Unit{})), (({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))))))({==})(({==}, ({==}, ({==}, Unit{}))))((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))(({==}, ({==}, ({==}, ({==}, Unit{})))))

# what the two say: the word 2 of the record is 2 and At.echo is 0; or 0, and At.echo is as before
def told() -> {V.Find(R.State.ps(X.After(Some{False{}}, True{}, 2, 0, 0)), 2n, 2) == Some{A.Num{2}} : Maybe<&2, A.Val>} & {V.Find(R.State.ps(X.After(Some{False{}}, True{}, 2, 0, 0)), 1n, 104) == Some{A.Num{0}} : Maybe<&2, A.Val>} & {V.Find(R.State.ps(X.After(Some{True{}}, True{}, 2, 0, 0)), 1n, 104) == Some{A.Ptr{2n, 3}} : Maybe<&2, A.Val>}:
  ({==}, ({==}, {==}))

# nothing is to be said
def silent() -> R.Ends(Me.Code.run(G.Group.slice(G.Echo()), 0, 0, 0, Vs(), Mem(0)), R.State{Nil{}, X.Silent.words(2)}, Vs(), X.Facts(0, True{}), Mem(0), X.Silent.areas(192n), 0, 1, 2075):
  E.silent()(Vs())(Mem(0))(192n)(0)(0)(True{})(2)(1)(2075)((({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))))({==})(({==}, ({==}, ({==}, Unit{}))))((({==}, {==}), (({==}, {==}), Unit{})))(({==}, ({==}, Unit{})))
