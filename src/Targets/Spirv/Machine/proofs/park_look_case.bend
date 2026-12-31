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
import ./park_look_text.bend as X
import ./park_look.bend as Pl

# Park.look on words that are written down here
# ==============================================
#
# The lane waits for the record at 8240, and reads the bank 1. x: what the record says there; idle: how often it looked before.

def Vs() -> List<&2, U32>:
  L.Puts([L.Known{G.Rel(), 384}, L.Known{G.Bank(), 1}], Sr.Zeros(90n))

def Mem(+idle: U32, +x: U32) -> Mm.Buffers:
  Mm.Buffers{Tr.Tree.set(Mm.Buffer, Tr.Tree.set(Mm.Buffer, Tr.Tree.none{}, 0, Mm.Buffer{1024, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.none{}, 504, Me.Word.of(8240)), 505, Me.Word.of(idle)), 506, Me.Word.of(9)), 503, Me.Word.of(8000)), Tr.Tree.none{}}), 1, Mm.Buffer{4096, Tr.Tree.set(Word(32n), Tr.Tree.none{}, 2063, Me.Word.of(x)), Tr.Tree.none{}})}

# no result, and it looked 6 times
def waits() -> R.Ends(Me.Code.run(G.Group.slice(G.Park.look()), 0, 0, 0, Vs(), Mem(5, 0)), X.After(True{}, 0, 0, 6, 9, 8000), Vs(), X.Facts(0, True{}, 0), Mem(5, 0), X.Areas(192n, 1030n), 0, 1, 100):
  Pl.proven()(Vs())(Mem(5, 0))(192n)(1030n)(0)(0)(True{})(0)(0)(5)(9)(8000)(1)(100)((({==}, {==}), (({==}, ({==}, Unit{})), (({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))))))({==})(({==}, ({==}, ({==}, ({==}, Unit{})))))((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))))))(({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))

# there is a result
def comes() -> R.Ends(Me.Code.run(G.Group.slice(G.Park.look()), 0, 0, 0, Vs(), Mem(5, 2)), X.After(True{}, 2, 0, 6, 9, 8000), Vs(), X.Facts(0, True{}, 0), Mem(5, 2), X.Areas(192n, 1030n), 0, 1, 100):
  Pl.proven()(Vs())(Mem(5, 2))(192n)(1030n)(0)(0)(True{})(2)(0)(5)(9)(8000)(1)(100)((({==}, {==}), (({==}, ({==}, Unit{})), (({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))))))({==})(({==}, ({==}, ({==}, ({==}, Unit{})))))((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))))))(({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))

# no result for too long
def tires() -> R.Ends(Me.Code.run(G.Group.slice(G.Park.look()), 0, 0, 0, Vs(), Mem(64, 0)), X.After(True{}, 0, 0, 65, 9, 8000), Vs(), X.Facts(0, True{}, 0), Mem(64, 0), X.Areas(192n, 1030n), 0, 1, 100):
  Pl.proven()(Vs())(Mem(64, 0))(192n)(1030n)(0)(0)(True{})(0)(0)(64)(9)(8000)(1)(100)((({==}, {==}), (({==}, ({==}, Unit{})), (({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))))))({==})(({==}, ({==}, ({==}, ({==}, Unit{})))))((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))))))(({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))

# it stays; it goes back for the result; it goes back to do the work itself
def told() -> {V.Known(R.State.us(X.After(True{}, 0, 0, 6, 9, 8000)), G.Stage()) == None{} : Maybe<&2, A.Val>} & {V.Known(R.State.us(X.After(True{}, 2, 0, 6, 9, 8000)), G.Stage()) == Some{A.Num{11}} : Maybe<&2, A.Val>} & {V.Find(R.State.ps(X.After(True{}, 2, 0, 6, 9, 8000)), 1n, G.At.solo()) == Some{A.Num{0}} : Maybe<&2, A.Val>} & {V.Known(R.State.us(X.After(True{}, 0, 0, 65, 9, 8000)), G.Stage()) == Some{A.Num{11}} : Maybe<&2, A.Val>} & {V.Find(R.State.ps(X.After(True{}, 0, 0, 65, 9, 8000)), 1n, G.At.solo()) == Some{A.Num{1}} : Maybe<&2, A.Val>}:
  ({==}, ({==}, ({==}, ({==}, {==}))))
