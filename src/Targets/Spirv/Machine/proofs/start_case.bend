import Base
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ../peers.bend as Pr
import ./lets.bend as L
import ./areas.bend as A
import ./areas_eval.bend as V
import ./areas_run.bend as R

import ../../Model/shared/shared/tree.bend as Tr
import ../../Shader/proofs/shader.bend as Sr
import ./areas_then.bend as T
import ./start_text.bend as Y
import ./first_start.bend as Sa

# Group.start on words that are written down here
# ===============================================
#
# Each of the lanes has two entries, and its machine is at the word 300 of the code.

# the first lane, with pieces of the class 1: it needs the board
def root.vars() -> List<&2, U32>:
  L.Puts([L.Known{G.Base(), 0}, L.Known{G.Me(), 0}, L.Known{G.Turns(), 100}, L.Known{G.On(), 1}, L.Known{Pr.Peer.parent_bit(), 1}], Sr.Zeros(90n))

def root.words() -> Mm.Buffers:
  Mm.Buffers{Tr.Tree.set(Mm.Buffer, Tr.Tree.set(Mm.Buffer, Tr.Tree.none{}, 0, Mm.Buffer{1024, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.none{}, 6, Me.Word.of(300)), 7, Me.Word.of(72)), 8, Me.Word.of(76)), 9, Me.Word.of(1)), 10, Me.Word.of(9)), 404, Me.Word.of(2)), 487, Me.Word.of(1)), 428, Me.Word.of(1)), 429, Me.Word.of(2)), 432, Me.Word.of(1)), 433, Me.Word.of(2)), 484, Me.Word.of(1)), Tr.Tree.none{}}), 3, Mm.Buffer{256, Tr.Tree.set(Word(32n), Tr.Tree.none{}, 4, Me.Word.of(8)), Tr.Tree.none{}})}

def root.last() -> V.Facts():
  Con{V.Fact{G.T(), A.Num{1}}, Con{V.Fact{G.Piece(), A.Num{32}}, Con{V.Fact{G.Aside(), A.Num{0}}, Con{V.Fact{G.Mode(), A.Num{2}}, Y.Resumed(8n, 0, 100, 300, 72, 76, 1, 9, 2, 0, 0, 1, 1, 2, 1, 0, 2, 0, 1)}}}}

def root() -> {Me.Code.run(G.Group.slice(G.Group.start()), 0, 0, 0, root.vars(), root.words()) == T.Code(Y.Rest(), 0, L.Puts(V.Un(root.last(), Y.Areas(8n)), root.vars()), root.words()) : Maybe<&2, Me.St>}:
  Sa.root()(root.vars())(root.words())(8n)(0)(0)(0)(100)(1)(300)(72)(76)(1)(9)(2)(0)(0)(1)(1)(2)(1)(0)(2)(0)(1)({==})(({==}, ((({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))), ({==}, (({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))))))))))))))

# the lane 1 was away in one dispatch, so it reads the other bank
def lane.vars() -> List<&2, U32>:
  L.Puts([L.Known{G.Base(), 512}, L.Known{G.Me(), 1}, L.Known{G.Turns(), 100}, L.Known{G.On(), 1}, L.Known{Pr.Peer.parent_bit(), 1}], Sr.Zeros(90n))

def lane.words() -> Mm.Buffers:
  Mm.Buffers{Tr.Tree.set(Mm.Buffer, Tr.Tree.set(Mm.Buffer, Tr.Tree.none{}, 0, Mm.Buffer{1024, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.none{}, 518, Me.Word.of(300)), 519, Me.Word.of(72)), 520, Me.Word.of(76)), 521, Me.Word.of(1)), 522, Me.Word.of(9)), 916, Me.Word.of(2)), 999, Me.Word.of(1)), 940, Me.Word.of(1)), 941, Me.Word.of(2)), 944, Me.Word.of(1)), 945, Me.Word.of(2)), 996, Me.Word.of(1)), 474, Me.Word.of(1)), Tr.Tree.none{}}), 3, Mm.Buffer{256, Tr.Tree.set(Word(32n), Tr.Tree.none{}, 4, Me.Word.of(8)), Tr.Tree.none{}})}

def lane.last() -> V.Facts():
  Con{V.Fact{G.Bank(), A.Num{0}}, Y.Resumed(8n, 1, 100, 300, 72, 76, 1, 9, 2, 0, 0, 1, 1, 2, 1, 0, 2, 0, 1)}

def lane() -> {Me.Code.run(G.Group.slice(G.Group.start()), 1, 0, 0, lane.vars(), lane.words()) == T.Code(G.Seq(G.Epoch.see(), Y.Reads()), 1, L.Puts(V.Un(lane.last(), Y.Areas(8n)), lane.vars()), lane.words()) : Maybe<&2, Me.St>}:
  Sa.lane()(lane.vars())(lane.words())(8n)(1)(512)(1)(100)(1)(300)(72)(76)(1)(9)(2)(0)(0)(1)(1)(2)(1)(0)(2)(0)(1)(1)({==})({==})(({==}, ((({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))), ({==}, (({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))))))))))))))
