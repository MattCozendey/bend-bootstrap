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
import ./report_text.bend as Y
import ./report.bend as Rp

# The board of a lane, on words that are written down here
# ========================================================
#
# The lane 1 has its slice at 320, and is in the epoch 4. It started its piece in it, which begins at the page 2, and has used one page.

# it works. The entry 0 is taken, and the entry 1 has no record, so it offers the entries 2 and 3
def offers.vars() -> List<&2, U32>:
  L.Puts([L.Known{G.Rel(), 192}, L.Known{G.Base(), 320}, L.Known{G.Bank(), 1}, L.Known{G.Me(), 1}, L.Known{G.Ripe(), 4}, L.Known{G.Fc(), 1}, L.Known{G.Lo(), 131072}], Sr.Zeros(90n))

def offers.words() -> Mm.Buffers:
  Mm.Buffers{Tr.Tree.set(Mm.Buffer, Tr.Tree.none{}, 0, Mm.Buffer{1024, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.none{}, 576, Me.Word.of(9000)), 580, Me.Word.of(8240)), 582, Me.Word.of(8264)), 598, Me.Word.of(5)), 529, Me.Word.of(2)), 559, Me.Word.of(4)), 362, Me.Word.of(196608)), 245, Me.Word.of(196608)), Tr.Tree.none{}})}

def offers() -> R.Ends(Me.Code.run(G.Group.slice(G.Report()), 1, 0, 0, offers.vars(), offers.words()), Y.After(True{}, 1, 0, 4, 1n, 0, 131072, Y.Recs{9000, 0, 8240, 8264, 0, 0, 0, 0, 0, 0, 0, 5}, 2, 0, 4, 196608, 0, 0, 0, 0, 0, 196608), offers.vars(), Y.Facts(320, True{}, 1, 0, 4, 1n, 0, 131072), offers.words(), Y.Areas(96n), 320, 0, 5):
  Rp.reports()(offers.vars())(offers.words())(96n)(320)(1)(True{})(1)(0)(4)(1n)(0)(131072)(Y.Recs{9000, 0, 8240, 8264, 0, 0, 0, 0, 0, 0, 0, 5})(2)(0)(4)(196608)(0)(0)(0)(0)(0)(196608)(0)(5)({==})({==})((({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))))({==})(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))))))))))))))))))))))(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))

def offers.says() -> {V.Find(R.State.ps(Y.After(True{}, 1, 0, 4, 1n, 0, 131072, Y.Recs{9000, 0, 8240, 8264, 0, 0, 0, 0, 0, 0, 0, 5}, 2, 0, 4, 196608, 0, 0, 0, 0, 0, 196608)), 1n, 109) == Some{A.Num{262184}} : Maybe<&2, A.Val>} & {V.Find(R.State.ps(Y.After(True{}, 1, 0, 4, 1n, 0, 131072, Y.Recs{9000, 0, 8240, 8264, 0, 0, 0, 0, 0, 0, 0, 5}, 2, 0, 4, 196608, 0, 0, 0, 0, 0, 196608)), 1n, 110) == Some{A.Num{8240}} : Maybe<&2, A.Val>} & {V.Find(R.State.ps(Y.After(True{}, 1, 0, 4, 1n, 0, 131072, Y.Recs{9000, 0, 8240, 8264, 0, 0, 0, 0, 0, 0, 0, 5}, 2, 0, 4, 196608, 0, 0, 0, 0, 0, 196608)), 1n, 111) == Some{A.Num{8264}} : Maybe<&2, A.Val>} & {V.Find(R.State.ps(Y.After(True{}, 1, 0, 4, 1n, 0, 131072, Y.Recs{9000, 0, 8240, 8264, 0, 0, 0, 0, 0, 0, 0, 5}, 2, 0, 4, 196608, 0, 0, 0, 0, 0, 196608)), 1n, 112) == Some{A.Num{0}} : Maybe<&2, A.Val>} & {V.Find(R.State.ps(Y.After(True{}, 1, 0, 4, 1n, 0, 131072, Y.Recs{9000, 0, 8240, 8264, 0, 0, 0, 0, 0, 0, 0, 5}, 2, 0, 4, 196608, 0, 0, 0, 0, 0, 196608)), 1n, 113) == Some{A.Num{0}} : Maybe<&2, A.Val>}:
  ({==}, ({==}, ({==}, ({==}, {==}))))

# it has no work, and there are 3 pieces, so it is free
def free.vars() -> List<&2, U32>:
  L.Puts([L.Known{G.Rel(), 192}, L.Known{G.Base(), 320}, L.Known{G.Bank(), 1}, L.Known{G.Me(), 1}, L.Known{G.Ripe(), 0}, L.Known{G.Fc(), 0}, L.Known{G.Lo(), 131072}], Sr.Zeros(90n))

def free.words() -> Mm.Buffers:
  Mm.Buffers{Tr.Tree.set(Mm.Buffer, Tr.Tree.none{}, 0, Mm.Buffer{1024, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.none{}, 598, Me.Word.of(5)), 559, Me.Word.of(4)), 362, Me.Word.of(196608)), 245, Me.Word.of(196608)), Tr.Tree.none{}})}

def free() -> R.Ends(Me.Code.run(G.Group.slice(G.Report()), 1, 0, 0, free.vars(), free.words()), Y.After(True{}, 1, 0, 0, 0n, 0, 131072, Y.Recs{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5}, 0, 0, 4, 196608, 0, 0, 0, 0, 0, 196608), free.vars(), Y.Facts(320, True{}, 1, 0, 0, 0n, 0, 131072), free.words(), Y.Areas(96n), 320, 0, 5):
  Rp.reports()(free.vars())(free.words())(96n)(320)(1)(True{})(1)(0)(0)(0n)(0)(131072)(Y.Recs{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5})(0)(0)(4)(196608)(0)(0)(0)(0)(0)(196608)(0)(5)({==})({==})((({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))))({==})(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))))))))))))))))))))))(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))

def free.says() -> {V.Find(R.State.ps(Y.After(True{}, 1, 0, 0, 0n, 0, 131072, Y.Recs{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5}, 0, 0, 4, 196608, 0, 0, 0, 0, 0, 196608)), 1n, 109) == Some{A.Num{262177}} : Maybe<&2, A.Val>} & {V.Find(R.State.ps(Y.After(True{}, 1, 0, 0, 0n, 0, 131072, Y.Recs{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5}, 0, 0, 4, 196608, 0, 0, 0, 0, 0, 196608)), 1n, 110) == Some{A.Num{0}} : Maybe<&2, A.Val>} & {V.Find(R.State.ps(Y.After(True{}, 1, 0, 0, 0n, 0, 131072, Y.Recs{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5}, 0, 0, 4, 196608, 0, 0, 0, 0, 0, 196608)), 1n, 111) == Some{A.Num{0}} : Maybe<&2, A.Val>} & {V.Find(R.State.ps(Y.After(True{}, 1, 0, 0, 0n, 0, 131072, Y.Recs{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5}, 0, 0, 4, 196608, 0, 0, 0, 0, 0, 196608)), 1n, 112) == Some{A.Num{0}} : Maybe<&2, A.Val>} & {V.Find(R.State.ps(Y.After(True{}, 1, 0, 0, 0n, 0, 131072, Y.Recs{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5}, 0, 0, 4, 196608, 0, 0, 0, 0, 0, 196608)), 1n, 113) == Some{A.Num{0}} : Maybe<&2, A.Val>}:
  ({==}, ({==}, ({==}, ({==}, {==}))))

