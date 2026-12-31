import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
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
import ./decide_text.bend as D
import ./top_text.bend as To
import ./decides_text.bend as Y
import ./decides.bend as Ds

# Group.decide, on words that are written down here
# =================================================
#
# Three entries: the own work, and two calls that others took; both have their result, and the frame of the last one is on top.

def Helper.vars() -> List<&2, U32>:
  L.Puts([L.Known{G.Rel(), 192}, L.Known{G.Base(), 512}, L.Known{G.Bank(), 0}, L.Known{G.Fc(), 3}, L.Known{G.Ready(), 0}, L.Known{G.Late.var(), 0}, L.Known{G.Ent(), 3}, L.Known{G.Piece(), 16}, L.Known{G.Me(), 2}], Sr.Zeros(90n))

def Helper.words() -> Mm.Buffers:
  Mm.Buffers{Tr.Tree.set(Mm.Buffer, Tr.Tree.set(Mm.Buffer, Tr.Tree.set(Mm.Buffer, Tr.Tree.none{}, 0, Mm.Buffer{4096, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.none{}, 769, Me.Word.of(3)), 770, Me.Word.of(4096)), 771, Me.Word.of(1)), 772, Me.Word.of(4144)), 773, Me.Word.of(2)), 299, Me.Word.of(5)), 244, Me.Word.of(7)), 552, Me.Word.of(8192)), 566, Me.Word.of(15872)), Tr.Tree.none{}}), 1, Mm.Buffer{8192, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.none{}, 1026, Me.Word.of(2)), 1038, Me.Word.of(2)), 2048, Me.Word.of(1)), 3966, Me.Word.of(9)), 2054, Me.Word.of(77)), Tr.Tree.none{}}), 2, Mm.Buffer{64, Tr.Tree.none{}, Tr.Tree.none{}})}

def Owner.vars() -> List<&2, U32>:
  L.Puts([L.Known{G.Rel(), 192}, L.Known{G.Base(), 0}, L.Known{G.Bank(), 0}, L.Known{G.Fc(), 3}, L.Known{G.Ready(), 0}, L.Known{G.Late.var(), 0}, L.Known{G.Ent(), 3}, L.Known{G.Piece(), 16}, L.Known{G.Me(), 0}, L.Known{G.Stage(), 0}, L.Known{Ma.Run(), 1}, L.Known{G.Flat(), 0}, L.Known{G.Aged(), 4}, L.Known{G.Ripe(), 3}, L.Known{G.Spec(), 4}, L.Known{G.Mode(), 0}], Sr.Zeros(90n))

def Owner.words() -> Mm.Buffers:
  Mm.Buffers{Tr.Tree.set(Mm.Buffer, Tr.Tree.set(Mm.Buffer, Tr.Tree.set(Mm.Buffer, Tr.Tree.none{}, 0, Mm.Buffer{4096, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.none{}, 257, Me.Word.of(3)), 258, Me.Word.of(4096)), 259, Me.Word.of(1)), 260, Me.Word.of(4144)), 261, Me.Word.of(2)), 299, Me.Word.of(5)), 244, Me.Word.of(7)), 40, Me.Word.of(8192)), 54, Me.Word.of(15872)), Tr.Tree.none{}}), 1, Mm.Buffer{8192, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.none{}, 1026, Me.Word.of(2)), 1038, Me.Word.of(2)), 2048, Me.Word.of(1)), 3966, Me.Word.of(9)), 2054, Me.Word.of(77)), Tr.Tree.none{}}), 2, Mm.Buffer{64, Tr.Tree.none{}, Tr.Tree.none{}})}

# a helper: its piece starts at the page 7 + 16
def helper() -> {Me.Code.run(G.Group.slice(G.Group.decide()), 0, 0, 0, Helper.vars(), Helper.words()) == T.Code(Y.Rest(), 0, Me.With(U32, Y.Met(Helper.vars(), 3, 5, D.Readies(8n, 0n, [D.Seen{0, 3, 0}, D.Seen{4096, 1, 2}, D.Seen{4144, 2, 2}, D.Seen{0, 0, 0}, D.Seen{0, 0, 0}, D.Seen{0, 0, 0}, D.Seen{0, 0, 0}, D.Seen{0, 0, 0}], 3, 0)), G.Lo(), 0, Y.Low(7, 2, 16)), Helper.words()) : Maybe<&2, Me.St>}:
  Ds.helper()(Helper.vars())(Helper.words())(96n)(512)(0)(False{})(3)(0)(0)(0)(3)(4096)(1)(4144)(2)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(2)(2)(0)(0)(0)(0)(0)(3)(2)(16)(5)(7)({==})({==})(Inl{{==}})(Inr{{==}})(Inr{{==}})(Inl{{==}})(Inl{{==}})(Inl{{==}})(Inl{{==}})(Inl{{==}})({==})((({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))))({==})(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))))))))))

def owner() -> {Me.Code.run(G.Group.slice(G.Group.decide()), 0, 0, 0, Owner.vars(), Owner.words()) == T.Goes(T.Code(G.Owner.start(), 0, Y.Met(Owner.vars(), 3, 5, D.Readies(8n, 0n, [D.Seen{0, 3, 0}, D.Seen{4096, 1, 2}, D.Seen{4144, 2, 2}, D.Seen{0, 0, 0}, D.Seen{0, 0, 0}, D.Seen{0, 0, 0}, D.Seen{0, 0, 0}, D.Seen{0, 0, 0}], 3, 0)), Owner.words()), Y.Rest(), 0) : Maybe<&2, Me.St>}:
  Ds.owner()(Owner.vars())(Owner.words())(96n)(0)(0)(False{})(3)(0)(0)(0)(3)(4096)(1)(4144)(2)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(2)(2)(0)(0)(0)(0)(0)(3)(0)(16)(5)({==})(Inl{{==}})(Inr{{==}})(Inr{{==}})(Inl{{==}})(Inl{{==}})(Inl{{==}})(Inl{{==}})(Inl{{==}})({==})((({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))))({==})(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))))))))))

# two results came, and one of them for the frame on top
def results() -> {D.Readies(8n, 0n, [D.Seen{0, 3, 0}, D.Seen{4096, 1, 2}, D.Seen{4144, 2, 2}, D.Seen{0, 0, 0}, D.Seen{0, 0, 0}, D.Seen{0, 0, 0}, D.Seen{0, 0, 0}, D.Seen{0, 0, 0}], 3, 0) == 6 : U32} & {Y.Low(7, 2, 16) == U32.shln(23, 16n) : U32}:
  ({==}, {==})

def After() -> R.State:
  To.Topped(3n, 0, 0, 4, 3, 3, 4, 6, A.Num{77}, A.Num{2})

def Late.vars() -> List<&2, U32>:
  Me.With(U32, Owner.vars(), G.Ready(), 0, 6)

def ends() -> R.Ends(T.Code(Y.Last(), 0, Late.vars(), Owner.words()), After(), Y.Known(Late.vars(), 0, 1), To.Facts(0, 3n, 0, 0, 4, 3, 3, 4, 6), Owner.words(), To.Areas(96n, 1024n), 0, 0, 5):
  Ds.ends()(Late.vars())(Owner.words())(96n)(0)(0)(False{})(3)(6)(0)(0)(3)(4096)(1)(4144)(2)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(2)(2)(0)(0)(0)(0)(0)(0)(True{})(0)(8192)(0)(0)(0)(4)(3)(4)(3n)(1024n)(1)(9)(A.Num{77})(A.Num{2})(0)(5)({==})({==})(Inr{{==}})((({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))))({==})(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))))))))))))))))))((({==}, {==}), (({==}, ({==}, Unit{})), (({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))))))(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))))))(({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))

# all entries are offered, so the phase of the last one is the one of the turn; what was said of a fourth entry is gone
def says() -> {V.Known(R.State.us(After()), G.Phase()) == Some{A.Num{2}} : Maybe<&2, A.Val>} & {V.Known(R.State.us(After()), G.Watch()) == Some{A.Num{77}} : Maybe<&2, A.Val>} & {V.Known(R.State.us(After()), G.Spec()) == Some{A.Num{0}} : Maybe<&2, A.Val>} & {V.Known(R.State.us(After()), G.Aged()) == Some{A.Num{3}} : Maybe<&2, A.Val>} & {V.Find(R.State.ps(After()), 2n, 0) == Some{A.Num{3}} : Maybe<&2, A.Val>}:
  ({==}, ({==}, ({==}, ({==}, {==}))))
