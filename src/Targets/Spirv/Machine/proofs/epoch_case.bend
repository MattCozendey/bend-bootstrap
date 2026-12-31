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
import ./epoch_text.bend as Y
import ./epoch.bend as Ep

# A new epoch, on words that are written down here
# ================================================
#
# The lane 1 has its slice at 320, and is in the epoch 4 with the work 2. The first lane says 4 in the bank 0, and 5 in the bank 1.

def Vs(+b: U32) -> List<&2, U32>:
  L.Puts([L.Known{G.Rel(), 192}, L.Known{G.Base(), 320}, L.Known{G.Bank(), b}, L.Known{G.Ent(), 3}], Sr.Zeros(90n))

def Memory() -> Mm.Buffers:
  Mm.Buffers{Tr.Tree.set(Mm.Buffer, Tr.Tree.none{}, 0, Mm.Buffer{1024, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.none{}, 529, Me.Word.of(2)), 559, Me.Word.of(4)), 592, Me.Word.of(0)), 593, Me.Word.of(0)), 596, Me.Word.of(0)), 616, Me.Word.of(1040)), 608, Me.Word.of(7)), 609, Me.Word.of(8)), 599, Me.Word.of(1)), 242, Me.Word.of(4)), 243, Me.Word.of(5)), Tr.Tree.none{}})}

# nothing has changed
def same() -> R.Ends(Me.Code.run(G.Group.slice(G.Epoch.see()), 1, 0, 0, Vs(0), Memory()), Y.After(U32.is_ne(4, 4), 4, 2, 4, 0, 0, 0, 1040, 7, 8, 1), Vs(0), Y.Facts(320), Memory(), Y.Areas(96n), 320, 0, 242):
  Ep.sees()(Vs(0))(Memory())(96n)(320)(1)(4)(2)(4)(0)(0)(0)(1040)(7)(8)(1)(0)(242)({==})((({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))))({==})(({==}, ({==}, Unit{})))((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))))))))))(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))

# the lane forgets its work
def forgets() -> R.Ends(Me.Code.run(G.Group.slice(G.Epoch.see()), 1, 0, 0, Vs(1), Memory()), Y.After(U32.is_ne(5, 4), 5, 2, 4, 0, 0, 0, 1040, 7, 8, 1), Vs(1), Y.Facts(320), Memory(), Y.Areas(96n), 320, 0, 242):
  Ep.sees()(Vs(1))(Memory())(96n)(320)(1)(5)(2)(4)(0)(0)(0)(1040)(7)(8)(1)(0)(242)({==})((({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))))({==})(({==}, ({==}, Unit{})))((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))))))))))(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))

def says() -> {V.Find(R.State.ps(Y.After(U32.is_ne(5, 4), 5, 2, 4, 0, 0, 0, 1040, 7, 8, 1)), 1n, 17) == Some{A.Num{0}} : Maybe<&2, A.Val>} & {V.Find(R.State.ps(Y.After(U32.is_ne(5, 4), 5, 2, 4, 0, 0, 0, 1040, 7, 8, 1)), 1n, G.At.epoch()) == Some{A.Num{5}} : Maybe<&2, A.Val>} & {V.Known(R.State.us(Y.After(U32.is_ne(5, 4), 5, 2, 4, 0, 0, 0, 1040, 7, 8, 1)), G.Ent()) == Some{A.Num{0}} : Maybe<&2, A.Val>} &
    {V.Find(R.State.ps(Y.After(U32.is_ne(4, 4), 4, 2, 4, 0, 0, 0, 1040, 7, 8, 1)), 1n, 17) == Some{A.Num{2}} : Maybe<&2, A.Val>}:
  ({==}, ({==}, ({==}, {==})))

# the first lane begins the epoch 5, and goes on
def Host() -> Mm.Buffers:
  Mm.Buffers{Tr.Tree.set(Mm.Buffer, Tr.Tree.none{}, 0, Mm.Buffer{1024, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.none{}, 12, Me.Word.of(6)), 239, Me.Word.of(4)), Tr.Tree.none{}})}

def Vs.first() -> List<&2, U32>:
  L.Puts([L.Known{G.Rel(), 192}], Sr.Zeros(90n))

def begins() -> T.Until(Me.Code.run(G.Group.slice(G.Epoch.next(G.Tops())), 0, 0, 0, Vs.first(), Host()), G.Tops(), R.State{[V.Fact{Ma.Run(), A.Num{0}}], Y.Next.words(5, 7)}, 0, Vs.first(), Y.Facts(0), Host(), Y.Areas(96n), 0, 0, 242):
  Ep.begins()(Vs.first())(Host())(96n)(0)(0)(G.Tops())(4)(6)(0)(242)((({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))))({==})(({==}, ({==}, Unit{})))((({==}, {==}), (({==}, {==}), Unit{})))(({==}, ({==}, Unit{})))
