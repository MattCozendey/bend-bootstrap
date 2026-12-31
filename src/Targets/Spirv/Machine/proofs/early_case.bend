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
import ./early_text.bend as X
import ./early.bend as E

# Early on words that are written down here
# ==========================================
#
# The links are at the word 384. One piece of one page starts at the page 2; the old space ends at the page 4, and half of the nursery is free. So a stop needs 4 + 1 + 8 + 2 = 15 pages.

def Vs() -> List<&2, U32>:
  L.Puts([L.Known{G.Rel(), 384}, L.Known{G.Piece(), 1}], Sr.Zeros(90n))

# all: the pages that there are; short: what the lane knows of the host
def Mem(+all: U32, +short: U32) -> Mm.Buffers:
  Mm.Buffers{Tr.Tree.set(Mm.Buffer, Tr.Tree.set(Mm.Buffer, Tr.Tree.none{}, 0, Mm.Buffer{1024, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.none{}, 24, Me.Word.of(262144)), 16, Me.Word.of(196608)), 18, Me.Word.of(262144)), 50, Me.Word.of(262144)), 34, Me.Word.of(all)), 464, Me.Word.of(1)), 438, Me.Word.of(2)), 439, Me.Word.of(1)), 473, Me.Word.of(short)), Tr.Tree.none{}}), 1, Mm.Buffer{4096, Tr.Tree.none{}, Tr.Tree.none{}})}

# 16 pages are enough
def enough() -> R.Ends(Me.Code.run(G.Group.slice(G.Early()), 0, 0, 0, Vs(), Mem(16, 0)), X.After(262144, 196608, 262144, 0, 262144, 16, 1, 2, 1, 0, 0, 1, 0, 0), Vs(), X.Facts(0, 1), Mem(16, 0), X.Areas(192n), 0, 1, 2075):
  E.proven()(Vs())(Mem(16, 0))(192n)(0)(0)(262144)(196608)(262144)(0)(262144)(16)(1)(2)(1)(0)(0)(1)(0)(0)(0)(1)(2075)((({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))))({==})(({==}, ({==}, ({==}, ({==}, Unit{})))))((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))))))))(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))

# 15 are not: the lane asks the host
def asks() -> R.Ends(Me.Code.run(G.Group.slice(G.Early()), 0, 0, 0, Vs(), Mem(15, 0)), X.After(262144, 196608, 262144, 0, 262144, 15, 1, 2, 1, 0, 0, 1, 0, 0), Vs(), X.Facts(0, 1), Mem(15, 0), X.Areas(192n), 0, 1, 2075):
  E.proven()(Vs())(Mem(15, 0))(192n)(0)(0)(262144)(196608)(262144)(0)(262144)(15)(1)(2)(1)(0)(0)(1)(0)(0)(0)(1)(2075)((({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))))({==})(({==}, ({==}, ({==}, ({==}, Unit{})))))((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))))))))(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))

# the host has refused: it wishes a stop
def wishes() -> R.Ends(Me.Code.run(G.Group.slice(G.Early()), 0, 0, 0, Vs(), Mem(15, 3)), X.After(262144, 196608, 262144, 0, 262144, 15, 1, 2, 1, 0, 0, 1, 3, 0), Vs(), X.Facts(0, 1), Mem(15, 3), X.Areas(192n), 0, 1, 2075):
  E.proven()(Vs())(Mem(15, 3))(192n)(0)(0)(262144)(196608)(262144)(0)(262144)(15)(1)(2)(1)(0)(0)(1)(0)(3)(0)(1)(2075)((({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))))({==})(({==}, ({==}, ({==}, ({==}, Unit{})))))((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))))))))(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))

def told() -> {V.Find(R.State.ps(X.After(262144, 196608, 262144, 0, 262144, 16, 1, 2, 1, 0, 0, 1, 0, 0)), 1n, 101) == Some{A.Num{15}} : Maybe<&2, A.Val>} & {V.Find(R.State.ps(X.After(262144, 196608, 262144, 0, 262144, 16, 1, 2, 1, 0, 0, 1, 0, 0)), 1n, 89) == Some{A.Num{0}} : Maybe<&2, A.Val>} & {V.Find(R.State.ps(X.After(262144, 196608, 262144, 0, 262144, 15, 1, 2, 1, 0, 0, 1, 0, 0)), 1n, 89) == Some{A.Num{1}} : Maybe<&2, A.Val>} & {R.State.us(X.After(262144, 196608, 262144, 0, 262144, 15, 1, 2, 1, 0, 0, 1, 3, 0)) == [V.Fact{G.Wish(), A.Num{1}}] : V.Facts()}:
  ({==}, ({==}, ({==}, {==})))
