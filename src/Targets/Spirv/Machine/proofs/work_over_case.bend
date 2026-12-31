import Base
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./lets.bend as L
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R
import ./areas_then.bend as T

import ../../Model/shared/shared/tree.bend as Tr
import ../../Shader/proofs/shader.bend as Sr
import ./work_over_text.bend as X
import ./work_over.bend as Wo

# The last part of Work.start on words that are written down here
# ================================================================
#
# The record of the own work is at 8240, and the lane reads the bank 1. does: the word 17; x: what the record says.

def Vs() -> List<&2, U32>:
  L.Puts([L.Known{G.Rel(), 384}, L.Known{G.Bank(), 1}], Sr.Zeros(90n))

# the first lane, away from its place
def Ws() -> List<&2, U32>:
  L.Puts([L.Known{G.Rel(), 384}, L.Known{G.Bank(), 1}, L.Known{G.Aside(), 8000}], Sr.Zeros(90n))

def Mem(+does: U32, +x: U32) -> Mm.Buffers:
  Mm.Buffers{Tr.Tree.set(Mm.Buffer, Tr.Tree.set(Mm.Buffer, Tr.Tree.none{}, 0, Mm.Buffer{1024, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.none{}, 401, Me.Word.of(does)), 486, Me.Word.of(8240)), Tr.Tree.none{}}), 1, Mm.Buffer{4096, Tr.Tree.set(Word(32n), Tr.Tree.none{}, 2070, Me.Word.of(x)), Tr.Tree.none{}})}

# somebody needs the work: the lane goes on
def stays() -> T.Until(Me.Code.run(G.Group.slice(X.Part()), 0, 0, 0, Vs(), Mem(1, 0)), Ma.End(), X.After(True{}, 0, False{}), 0, Vs(), X.Facts(0, True{}, 0, 0, 0), Mem(1, 0), X.Areas(192n, 1030n), 0, 1, 100):
  Wo.works()(Vs())(Mem(1, 0))(192n)(1030n)(0)(0)(True{})(0)(0)(0)(0)(1)(100)((({==}, {==}), (({==}, ({==}, Unit{})), (({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))))))({==})(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))((({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))))(({==}, ({==}, ({==}, Unit{}))))

# nobody needs it any more: 5, Fail is 1, and the lane does not run
def ends() -> T.Until(Me.Code.run(G.Group.slice(X.Part()), 0, 0, 0, Vs(), Mem(1, 1)), Ma.End(), X.After(True{}, 1, True{}), 0, Vs(), X.Facts(0, True{}, 0, 0, 0), Mem(1, 1), X.Areas(192n, 1030n), 0, 1, 100):
  Wo.works()(Vs())(Mem(1, 1))(192n)(1030n)(0)(0)(True{})(1)(0)(0)(0)(1)(100)((({==}, {==}), (({==}, ({==}, Unit{})), (({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))))))({==})(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))((({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))))(({==}, ({==}, ({==}, Unit{}))))

def told() -> {V.Find(R.State.ps(X.After(True{}, 1, True{})), 1n, 17) == Some{A.Num{5}} : Maybe<&2, A.Val>} & {V.Known(R.State.us(X.After(True{}, 1, True{})), G.Fail()) == Some{A.Num{1}} : Maybe<&2, A.Val>} & {V.Known(R.State.us(X.After(True{}, 0, False{})), Ma.Run()) == Some{A.Num{1}} : Maybe<&2, A.Val>}:
  ({==}, ({==}, {==}))

# a lane without work ends here; the first lane without work, away from its place, looks at it
def free() -> {Me.Code.run(G.Group.slice(X.Part()), 0, 0, 0, Vs(), Mem(0, 0)) == T.Code(Ma.End(), 0, Me.With(U32, Vs(), Ma.Run(), 0, 0), Mem(0, 0)) : Maybe<&2, Me.St>}:
  Wo.idles()(Vs())(Mem(0, 0))(192n)(0)(0)(True{})(0)(0)(0)(0)({==})((({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))))({==})(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))((({==}, {==}), Unit{}))

def looks() -> {Me.Code.run(G.Group.slice(X.Part()), 0, 0, 0, Ws(), Mem(0, 0)) == T.Code(G.Park.look(), 0, Me.With(U32, Ws(), Ma.Run(), 0, 0), Mem(0, 0)) : Maybe<&2, Me.St>}:
  Wo.idles()(Ws())(Mem(0, 0))(192n)(0)(0)(True{})(0)(8000)(0)(0)({==})((({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))))({==})(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))((({==}, {==}), Unit{}))
