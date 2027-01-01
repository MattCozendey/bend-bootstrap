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
import ./halt_text.bend as Y
import ./halt.bend as Ha

# A stop, on words that are written down here
# ===========================================

# a stop in the middle of a turn, with a checkpoint: it stays, and the cells after it move
def before.vars() -> List<&2, U32>:
  L.Puts([L.Known{G.Rel(), 192}, L.Known{G.Me(), 0}, L.Known{G.Mode(), 4}, L.Known{G.Piece(), 64}, L.Known{G.Wish(), 1}], Sr.Zeros(90n))

def before.words() -> Mm.Buffers:
  Mm.Buffers{Tr.Tree.set(Mm.Buffer, Tr.Tree.none{}, 0, Mm.Buffer{1024, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.none{}, 316, Me.Word.of(1048576)), 317, Me.Word.of(100)), 247, Me.Word.of(2)), 272, Me.Word.of(5)), 239, Me.Word.of(4)), 241, Me.Word.of(4)), 24, Me.Word.of(16777216)), 34, Me.Word.of(400)), 16, Me.Word.of(900000)), 18, Me.Word.of(2105000)), 20, Me.Word.of(1)), 22, Me.Word.of(2)), 26, Me.Word.of(3)), 23, Me.Word.of(9)), 27, Me.Word.of(10)), 40, Me.Word.of(8192)), 50, Me.Word.of(2105000)), 42, Me.Word.of(2105344)), 44, Me.Word.of(7)), 56, Me.Word.of(8)), 12, Me.Word.of(6)), Tr.Tree.none{}})}

def before.after() -> R.State:
  Y.Stopped(Y.Last(Y.Is.last(1, 1048576), Y.At.once(0, 1048576, 100, 2, 5, 0, 0, 4, 4, 0, 0, 16777216, 400, 900000, 2105000, 1, 2, 3, 9, 10, 8192, 2105000, 2105344, 7, 8, 6, 0, 4, 64, 1), 0), Y.Hole(Y.Is.last(1, 1048576), Y.At.once(0, 1048576, 100, 2, 5, 0, 0, 4, 4, 0, 0, 16777216, 400, 900000, 2105000, 1, 2, 3, 9, 10, 8192, 2105000, 2105344, 7, 8, 6, 0, 4, 64, 1), 100), 0, 1048576, 100, 2, 5, 0, 0, 4, 4, 0, 0, 16777216, 400, 900000, 2105000, 1, 2, 3, 9, 10, 8192, 2105000, 2105344, 7, 8, 6, 0, 4, 64, 1)

def before() -> T.Until(Me.Code.run(G.Group.slice(G.Halt(G.V(G.KF()))), 0, 0, 0, before.vars(), before.words()), G.Collect(G.V(G.KF()), Sh.Exp.at{3, G.V(G.KF())}), before.after(), 0, before.vars(), Y.Facts(0, 0, 4, 64, 1), before.words(), Y.Areas(96n), 0, 0, 5):
  Ha.halts()(before.vars())(before.words())(96n)(0)(0)(G.V(G.KF()))(0)(4)(64)(1)(0)(1048576)(100)(2)(5)(0)(0)(4)(4)(0)(0)(16777216)(400)(900000)(2105000)(1)(2)(3)(9)(10)(8192)(2105000)(2105344)(7)(8)(6)(0)(5)((({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))))({==})(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))))))))))))))))))))(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))))

def before.says() -> {V.Find(R.State.ps(before.after()), 1n, 47) == Some{A.Num{5}} : Maybe<&2, A.Val>} & {V.Find(R.State.ps(before.after()), 1n, 49) == Some{A.Num{5}} : Maybe<&2, A.Val>} & {V.Find(R.State.ps(before.after()), 0n, 42) == Some{A.Num{1048576}} : Maybe<&2, A.Val>} & {V.Find(R.State.ps(before.after()), 0n, 56) == Some{A.Num{U32.add(1048576, U32.shln(G.Nursery(), 3n))}} : Maybe<&2, A.Val>} & {V.Find(R.State.ps(before.after()), 1n, 127) == Some{A.Num{0}} : Maybe<&2, A.Val>}:
  ({==}, ({==}, ({==}, ({==}, {==}))))

# the last stop of a turn, and there is room: all is collected at once, from the start on
def last.vars() -> List<&2, U32>:
  L.Puts([L.Known{G.Rel(), 192}, L.Known{G.Me(), 0}, L.Known{G.Mode(), 4}, L.Known{G.Piece(), 64}, L.Known{G.Wish(), 2}], Sr.Zeros(90n))

def last.words() -> Mm.Buffers:
  Mm.Buffers{Tr.Tree.set(Mm.Buffer, Tr.Tree.none{}, 0, Mm.Buffer{1024, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.none{}, 316, Me.Word.of(1048576)), 317, Me.Word.of(100)), 247, Me.Word.of(2)), 272, Me.Word.of(5)), 239, Me.Word.of(4)), 241, Me.Word.of(4)), 24, Me.Word.of(16777216)), 34, Me.Word.of(400)), 16, Me.Word.of(900000)), 18, Me.Word.of(2105000)), 20, Me.Word.of(1)), 22, Me.Word.of(2)), 26, Me.Word.of(3)), 23, Me.Word.of(9)), 27, Me.Word.of(10)), 40, Me.Word.of(8192)), 50, Me.Word.of(2105000)), 42, Me.Word.of(2105344)), 44, Me.Word.of(7)), 56, Me.Word.of(8)), 12, Me.Word.of(6)), Tr.Tree.none{}})}

def last.after() -> R.State:
  Y.Stopped(Y.Last(Y.Is.last(2, 1048576), Y.At.once(0, 1048576, 100, 2, 5, 0, 0, 4, 4, 0, 0, 16777216, 400, 900000, 2105000, 1, 2, 3, 9, 10, 8192, 2105000, 2105344, 7, 8, 6, 0, 4, 64, 2), 0), Y.Hole(Y.Is.last(2, 1048576), Y.At.once(0, 1048576, 100, 2, 5, 0, 0, 4, 4, 0, 0, 16777216, 400, 900000, 2105000, 1, 2, 3, 9, 10, 8192, 2105000, 2105344, 7, 8, 6, 0, 4, 64, 2), 100), 0, 1048576, 100, 2, 5, 0, 0, 4, 4, 0, 0, 16777216, 400, 900000, 2105000, 1, 2, 3, 9, 10, 8192, 2105000, 2105344, 7, 8, 6, 0, 4, 64, 2)

def last() -> T.Until(Me.Code.run(G.Group.slice(G.Halt(G.V(G.KF()))), 0, 0, 0, last.vars(), last.words()), G.Collect(G.V(G.KF()), Sh.Exp.at{3, G.V(G.KF())}), last.after(), 0, last.vars(), Y.Facts(0, 0, 4, 64, 2), last.words(), Y.Areas(96n), 0, 0, 5):
  Ha.halts()(last.vars())(last.words())(96n)(0)(0)(G.V(G.KF()))(0)(4)(64)(2)(0)(1048576)(100)(2)(5)(0)(0)(4)(4)(0)(0)(16777216)(400)(900000)(2105000)(1)(2)(3)(9)(10)(8192)(2105000)(2105344)(7)(8)(6)(0)(5)((({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))))({==})(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))))))))))))))))))))(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))))

def last.says() -> {V.Find(R.State.ps(last.after()), 1n, 127) == Some{A.Num{1}} : Maybe<&2, A.Val>} & {V.Find(R.State.ps(last.after()), 0n, 42) == Some{A.Num{8192}} : Maybe<&2, A.Val>} & {V.Find(R.State.ps(last.after()), 0n, 56) == Some{A.Num{G.Old.bytes()}} : Maybe<&2, A.Val>}:
  ({==}, ({==}, {==}))

# there is little memory: it collects twice
def tight.vars() -> List<&2, U32>:
  L.Puts([L.Known{G.Rel(), 192}, L.Known{G.Me(), 0}, L.Known{G.Mode(), 4}, L.Known{G.Piece(), 64}, L.Known{G.Wish(), 2}], Sr.Zeros(90n))

def tight.words() -> Mm.Buffers:
  Mm.Buffers{Tr.Tree.set(Mm.Buffer, Tr.Tree.none{}, 0, Mm.Buffer{1024, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.none{}, 316, Me.Word.of(1048576)), 317, Me.Word.of(100)), 247, Me.Word.of(2)), 272, Me.Word.of(5)), 239, Me.Word.of(4)), 241, Me.Word.of(4)), 24, Me.Word.of(16777216)), 34, Me.Word.of(300)), 16, Me.Word.of(900000)), 18, Me.Word.of(2105000)), 20, Me.Word.of(1)), 22, Me.Word.of(2)), 26, Me.Word.of(3)), 23, Me.Word.of(9)), 27, Me.Word.of(10)), 40, Me.Word.of(8192)), 50, Me.Word.of(2105000)), 42, Me.Word.of(2105344)), 44, Me.Word.of(7)), 56, Me.Word.of(8)), 12, Me.Word.of(6)), Tr.Tree.none{}})}

def tight.after() -> R.State:
  Y.Stopped(Y.Last(Y.Is.last(2, 1048576), Y.At.once(0, 1048576, 100, 2, 5, 0, 0, 4, 4, 0, 0, 16777216, 300, 900000, 2105000, 1, 2, 3, 9, 10, 8192, 2105000, 2105344, 7, 8, 6, 0, 4, 64, 2), 0), Y.Hole(Y.Is.last(2, 1048576), Y.At.once(0, 1048576, 100, 2, 5, 0, 0, 4, 4, 0, 0, 16777216, 300, 900000, 2105000, 1, 2, 3, 9, 10, 8192, 2105000, 2105344, 7, 8, 6, 0, 4, 64, 2), 100), 0, 1048576, 100, 2, 5, 0, 0, 4, 4, 0, 0, 16777216, 300, 900000, 2105000, 1, 2, 3, 9, 10, 8192, 2105000, 2105344, 7, 8, 6, 0, 4, 64, 2)

def tight() -> T.Until(Me.Code.run(G.Group.slice(G.Halt(G.V(G.KF()))), 0, 0, 0, tight.vars(), tight.words()), G.Collect(G.V(G.KF()), Sh.Exp.at{3, G.V(G.KF())}), tight.after(), 0, tight.vars(), Y.Facts(0, 0, 4, 64, 2), tight.words(), Y.Areas(96n), 0, 0, 5):
  Ha.halts()(tight.vars())(tight.words())(96n)(0)(0)(G.V(G.KF()))(0)(4)(64)(2)(0)(1048576)(100)(2)(5)(0)(0)(4)(4)(0)(0)(16777216)(300)(900000)(2105000)(1)(2)(3)(9)(10)(8192)(2105000)(2105344)(7)(8)(6)(0)(5)((({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))))({==})(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))))))))))))))))))))(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))))

def tight.says() -> {V.Find(R.State.ps(tight.after()), 1n, 127) == Some{A.Num{2}} : Maybe<&2, A.Val>} & {V.Find(R.State.ps(tight.after()), 0n, 42) == Some{A.Num{1048576}} : Maybe<&2, A.Val>}:
  ({==}, {==})
