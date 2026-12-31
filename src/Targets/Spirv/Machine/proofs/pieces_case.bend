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
import ./pieces_text.bend as Y
import ./pieces.bend as Pc
import ./pieces_make.bend as Pm

# The laws of the pieces on words that are written down here
# =========================================================
#
# 64 lanes, a program with 4 MB in use, and 8192 pages. The places of the registers and of the links are those of a slice with the links at the word 384. The frame of the call is at the word 158.

# the first pieces of a turn: the call is the checkpoint, and all before it stays
def first.vars() -> List<&2, U32>:
  L.Puts([L.Known{G.Rel(), 384}, L.Known{Ma.Fp(), 72}, L.Known{Ma.PD(), 1}, L.Known{Ma.XL(), 50}, L.Known{G.Vars(), 64}, L.Known{G.Piece(), 64}], Sr.Zeros(90n))

def first.memory() -> Mm.Buffers:
  Mm.Buffers{Tr.Tree.set(Mm.Buffer, Tr.Tree.none{}, 0, Mm.Buffer{1024, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.none{}, 511, Me.Word.of(0)), 439, Me.Word.of(0)), 438, Me.Word.of(0)), 510, Me.Word.of(0)), 508, Me.Word.of(0)), 509, Me.Word.of(0)), 442, Me.Word.of(0)), 443, Me.Word.of(0)), 444, Me.Word.of(0)), 445, Me.Word.of(0)), 446, Me.Word.of(0)), 447, Me.Word.of(0)), 471, Me.Word.of(0)), 473, Me.Word.of(0)), 485, Me.Word.of(0)), 433, Me.Word.of(2)), 484, Me.Word.of(0)), 441, Me.Word.of(0)), 431, Me.Word.of(5)), 0, Me.Word.of(0)), 3, Me.Word.of(0)), 4, Me.Word.of(0)), 16, Me.Word.of(8192)), 18, Me.Word.of(2104832)), 20, Me.Word.of(2105344)), 22, Me.Word.of(2629632)), 23, Me.Word.of(0)), 24, Me.Word.of(3000000)), 26, Me.Word.of(3524288)), 27, Me.Word.of(0)), 28, Me.Word.of(6553600)), 32, Me.Word.of(100)), 34, Me.Word.of(8192)), 40, Me.Word.of(8192)), 42, Me.Word.of(2105344)), 50, Me.Word.of(2104832)), 56, Me.Word.of(2105344)), 158, Me.Word.of(2999000)), Tr.Tree.none{}})}

def first.after() -> R.State:
  Y.Made(True{}, False{}, True{}, 2999000, 0, 72, 1, 50, 64, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 5, 0, 0, 0, 8192, 2104832, 2105344, 2629632, 0, 3000000, 3524288, 0, 6553600, 100, 8192, 8192, 2105344, 2104832, 2105344)

def first() -> R.Ends(Me.Code.run(G.Group.slice(G.Pieces.make()), 0, 0, 0, first.vars(), first.memory()), first.after(), first.vars(), Y.Facts(0, 72, 1, 50, 64, 64), first.memory(), Y.Areas(192n), 0, 0, 5):
  Pm.makes()(True{})(False{})(True{})(2999000)(first.vars())(first.memory())(192n)(0)(0)(72)(1)(50)(64)(64)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(2)(0)(0)(5)(0)(0)(0)(8192)(2104832)(2105344)(2629632)(0)(3000000)(3524288)(0)(6553600)(100)(8192)(8192)(2105344)(2104832)(2105344)(0)(5)({==})({==})({==})({==})(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))))))))))))))((({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))))({==})(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))))))))))))))))))))))))))))))(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))))))))))))))

def first.says0() -> {V.Find(R.State.ps(first.after()), 0n, 28) == Some{A.Num{269352960}} : Maybe<&2, A.Val>}:
  {==}

def first.says1() -> {V.Find(R.State.ps(first.after()), 0n, G.Pages.used()) == Some{A.Num{4110}} : Maybe<&2, A.Val>}:
  {==}

def first.says2() -> {V.Find(R.State.ps(first.after()), 1n, G.At.many()) == Some{A.Num{63}} : Maybe<&2, A.Val>}:
  {==}

def first.says3() -> {V.Find(R.State.ps(first.after()), 1n, G.At.base()) == Some{A.Num{46}} : Maybe<&2, A.Val>}:
  {==}

def first.says4() -> {V.Find(R.State.ps(first.after()), 0n, G.Reg.start()) == Some{A.Num{267255808}} : Maybe<&2, A.Val>}:
  {==}

def first.says5() -> {V.Find(R.State.ps(first.after()), 0n, 24) == Some{A.Num{269352960}} : Maybe<&2, A.Val>}:
  {==}

def first.says6() -> {V.Find(R.State.ps(first.after()), 0n, G.Reg.lim()) == Some{A.Num{269352448}} : Maybe<&2, A.Val>}:
  {==}

def first.says7() -> {V.Find(R.State.ps(first.after()), 1n, G.At.need()) == Some{A.Num{4252}} : Maybe<&2, A.Val>}:
  {==}

def first.says8() -> {V.Find(R.State.ps(first.after()), 1n, G.At.mode()) == Some{A.Num{G.Mode.many()}} : Maybe<&2, A.Val>}:
  {==}

def first.says9() -> {V.Find(R.State.ps(first.after()), 1n, G.At.hole()) == Some{A.Num{0}} : Maybe<&2, A.Val>}:
  {==}

def first.says10() -> {V.Find(R.State.ps(first.after()), 1n, G.At.ground()) == Some{A.Num{3014656}} : Maybe<&2, A.Val>}:
  {==}

def first.says11() -> {V.Find(R.State.ps(first.after()), 1n, G.At.back()) == Some{A.Num{2999000}} : Maybe<&2, A.Val>}:
  {==}

def first.says12() -> {V.Find(R.State.ps(first.after()), 1n, U32.add(G.At.back(), 1)) == Some{A.Num{50}} : Maybe<&2, A.Val>}:
  {==}

def first.says13() -> {V.Find(R.State.ps(first.after()), 1n, U32.add(G.At.back(), 4)) == Some{A.Num{3000000}} : Maybe<&2, A.Val>}:
  {==}

# the next pieces after a stop: the checkpoint stays, and the first nursery behind it is a hole
def again.vars() -> List<&2, U32>:
  L.Puts([L.Known{G.Rel(), 384}, L.Known{Ma.Fp(), 72}, L.Known{Ma.PD(), 1}, L.Known{Ma.XL(), 50}, L.Known{G.Vars(), 64}, L.Known{G.Piece(), 64}], Sr.Zeros(90n))

def again.memory() -> Mm.Buffers:
  Mm.Buffers{Tr.Tree.set(Mm.Buffer, Tr.Tree.none{}, 0, Mm.Buffer{1024, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.none{}, 511, Me.Word.of(0)), 439, Me.Word.of(63)), 438, Me.Word.of(46)), 510, Me.Word.of(0)), 508, Me.Word.of(3014656)), 509, Me.Word.of(0)), 442, Me.Word.of(1)), 443, Me.Word.of(2)), 444, Me.Word.of(3)), 445, Me.Word.of(4)), 446, Me.Word.of(5)), 447, Me.Word.of(6)), 471, Me.Word.of(0)), 473, Me.Word.of(0)), 485, Me.Word.of(0)), 433, Me.Word.of(2)), 484, Me.Word.of(0)), 441, Me.Word.of(0)), 431, Me.Word.of(5)), 0, Me.Word.of(0)), 3, Me.Word.of(0)), 4, Me.Word.of(0)), 16, Me.Word.of(3014656)), 18, Me.Word.of(5111296)), 20, Me.Word.of(5111808)), 22, Me.Word.of(5636096)), 23, Me.Word.of(0)), 24, Me.Word.of(5811808)), 26, Me.Word.of(6336096)), 27, Me.Word.of(0)), 28, Me.Word.of(536870912)), 32, Me.Word.of(8192)), 34, Me.Word.of(8192)), 40, Me.Word.of(3014656)), 42, Me.Word.of(5111808)), 50, Me.Word.of(5111296)), 56, Me.Word.of(5111808)), 158, Me.Word.of(2999000)), Tr.Tree.none{}})}

def again.after() -> R.State:
  Y.Made(True{}, True{}, False{}, 2999000, 0, 72, 1, 50, 64, 64, 63, 46, 0, 3014656, 0, 1, 2, 3, 4, 5, 6, 0, 0, 0, 2, 0, 0, 5, 0, 0, 0, 3014656, 5111296, 5111808, 5636096, 0, 5811808, 6336096, 0, 536870912, 8192, 8192, 3014656, 5111808, 5111296, 5111808)

def again() -> R.Ends(Me.Code.run(G.Group.slice(G.Pieces.make()), 0, 0, 0, again.vars(), again.memory()), again.after(), again.vars(), Y.Facts(0, 72, 1, 50, 64, 64), again.memory(), Y.Areas(192n), 0, 0, 5):
  Pm.makes()(True{})(True{})(False{})(2999000)(again.vars())(again.memory())(192n)(0)(0)(72)(1)(50)(64)(64)(63)(46)(0)(3014656)(0)(1)(2)(3)(4)(5)(6)(0)(0)(0)(2)(0)(0)(5)(0)(0)(0)(3014656)(5111296)(5111808)(5636096)(0)(5811808)(6336096)(0)(536870912)(8192)(8192)(3014656)(5111808)(5111296)(5111808)(0)(5)({==})({==})({==})({==})(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))))))))))))))((({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))))({==})(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))))))))))))))))))))))))))))))(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))))))))))))))

def again.says0() -> {V.Find(R.State.ps(again.after()), 1n, G.At.many()) == Some{A.Num{63}} : Maybe<&2, A.Val>}:
  {==}

def again.says1() -> {V.Find(R.State.ps(again.after()), 1n, G.At.base()) == Some{A.Num{89}} : Maybe<&2, A.Val>}:
  {==}

def again.says2() -> {V.Find(R.State.ps(again.after()), 0n, G.Reg.start()) == Some{A.Num{270073856}} : Maybe<&2, A.Val>}:
  {==}

def again.says3() -> {V.Find(R.State.ps(again.after()), 0n, 24) == Some{A.Num{272171008}} : Maybe<&2, A.Val>}:
  {==}

def again.says4() -> {V.Find(R.State.ps(again.after()), 0n, G.Reg.lim()) == Some{A.Num{272170496}} : Maybe<&2, A.Val>}:
  {==}

def again.says5() -> {V.Find(R.State.ps(again.after()), 1n, G.At.need()) == Some{A.Num{4338}} : Maybe<&2, A.Val>}:
  {==}

def again.says6() -> {V.Find(R.State.ps(again.after()), 1n, G.At.mode()) == Some{A.Num{G.Mode.many()}} : Maybe<&2, A.Val>}:
  {==}

def again.says7() -> {V.Find(R.State.ps(again.after()), 1n, G.At.hole()) == Some{A.Num{2097152}} : Maybe<&2, A.Val>}:
  {==}

def again.says8() -> {V.Find(R.State.ps(again.after()), 1n, G.At.ground()) == Some{A.Num{3014656}} : Maybe<&2, A.Val>}:
  {==}

# without memory for them nothing changes but the count
def none.vars() -> List<&2, U32>:
  L.Puts([L.Known{G.Rel(), 384}, L.Known{Ma.Fp(), 72}, L.Known{Ma.PD(), 1}, L.Known{Ma.XL(), 50}, L.Known{G.Vars(), 64}, L.Known{G.Piece(), 64}], Sr.Zeros(90n))

def none.memory() -> Mm.Buffers:
  Mm.Buffers{Tr.Tree.set(Mm.Buffer, Tr.Tree.none{}, 0, Mm.Buffer{1024, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.none{}, 511, Me.Word.of(0)), 439, Me.Word.of(0)), 438, Me.Word.of(0)), 510, Me.Word.of(0)), 508, Me.Word.of(0)), 509, Me.Word.of(0)), 442, Me.Word.of(0)), 443, Me.Word.of(0)), 444, Me.Word.of(0)), 445, Me.Word.of(0)), 446, Me.Word.of(0)), 447, Me.Word.of(0)), 471, Me.Word.of(0)), 473, Me.Word.of(0)), 485, Me.Word.of(0)), 433, Me.Word.of(2)), 484, Me.Word.of(0)), 441, Me.Word.of(0)), 431, Me.Word.of(5)), 0, Me.Word.of(0)), 3, Me.Word.of(0)), 4, Me.Word.of(0)), 16, Me.Word.of(8192)), 18, Me.Word.of(2104832)), 20, Me.Word.of(2105344)), 22, Me.Word.of(2629632)), 23, Me.Word.of(0)), 24, Me.Word.of(3000000)), 26, Me.Word.of(3524288)), 27, Me.Word.of(0)), 28, Me.Word.of(6553600)), 32, Me.Word.of(100)), 34, Me.Word.of(500)), 40, Me.Word.of(8192)), 42, Me.Word.of(2105344)), 50, Me.Word.of(2104832)), 56, Me.Word.of(2105344)), 158, Me.Word.of(2999000)), Tr.Tree.none{}})}

def none.after() -> R.State:
  Y.Made(False{}, False{}, True{}, 2999000, 0, 72, 1, 50, 64, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 5, 0, 0, 0, 8192, 2104832, 2105344, 2629632, 0, 3000000, 3524288, 0, 6553600, 100, 500, 8192, 2105344, 2104832, 2105344)

def none() -> R.Ends(Me.Code.run(G.Group.slice(G.Pieces.make()), 0, 0, 0, none.vars(), none.memory()), none.after(), none.vars(), Y.Facts(0, 72, 1, 50, 64, 64), none.memory(), Y.Areas(192n), 0, 0, 5):
  Pm.makes()(False{})(False{})(True{})(2999000)(none.vars())(none.memory())(192n)(0)(0)(72)(1)(50)(64)(64)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(2)(0)(0)(5)(0)(0)(0)(8192)(2104832)(2105344)(2629632)(0)(3000000)(3524288)(0)(6553600)(100)(500)(8192)(2105344)(2104832)(2105344)(0)(5)({==})({==})({==})({==})(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))))))))))))))((({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))))({==})(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))))))))))))))))))))))))))))))(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))))))))))))))

def none.says0() -> {V.Find(R.State.ps(none.after()), 1n, G.At.mode()) == Some{A.Num{G.Mode.none()}} : Maybe<&2, A.Val>}:
  {==}

def none.says1() -> {V.Find(R.State.ps(none.after()), 1n, G.At.ground()) == Some{A.Num{0}} : Maybe<&2, A.Val>}:
  {==}

def none.says2() -> {V.Find(R.State.ps(none.after()), 0n, 24) == Some{A.Num{3000000}} : Maybe<&2, A.Val>}:
  {==}

# the host refused: smaller pieces, and it is asked again
def smaller.vars() -> List<&2, U32>:
  L.Puts([L.Known{G.Rel(), 384}, L.Known{Ma.Fp(), 72}, L.Known{Ma.PD(), 1}, L.Known{Ma.XL(), 50}, L.Known{G.Vars(), 64}, L.Known{G.Piece(), 64}], Sr.Zeros(90n))

def smaller.memory() -> Mm.Buffers:
  Mm.Buffers{Tr.Tree.set(Mm.Buffer, Tr.Tree.none{}, 0, Mm.Buffer{1024, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.none{}, 511, Me.Word.of(0)), 439, Me.Word.of(63)), 438, Me.Word.of(46)), 510, Me.Word.of(0)), 508, Me.Word.of(0)), 509, Me.Word.of(0)), 442, Me.Word.of(0)), 443, Me.Word.of(0)), 444, Me.Word.of(0)), 445, Me.Word.of(0)), 446, Me.Word.of(0)), 447, Me.Word.of(0)), 471, Me.Word.of(0)), 473, Me.Word.of(0)), 485, Me.Word.of(0)), 433, Me.Word.of(3)), 484, Me.Word.of(0)), 441, Me.Word.of(0)), 431, Me.Word.of(5)), 0, Me.Word.of(0)), 3, Me.Word.of(0)), 4, Me.Word.of(2000)), 16, Me.Word.of(8192)), 18, Me.Word.of(2104832)), 20, Me.Word.of(2105344)), 22, Me.Word.of(2629632)), 23, Me.Word.of(0)), 24, Me.Word.of(3000000)), 26, Me.Word.of(3524288)), 27, Me.Word.of(0)), 28, Me.Word.of(6553600)), 32, Me.Word.of(100)), 34, Me.Word.of(8192)), 40, Me.Word.of(8192)), 42, Me.Word.of(2105344)), 50, Me.Word.of(2104832)), 56, Me.Word.of(2105344)), 158, Me.Word.of(2999000)), Tr.Tree.none{}})}

def smaller.after() -> R.State:
  Y.Answered(False{}, True{}, True{}, False{}, 0, 72, 1, 50, 64, 64, 63, 46, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 5, 0, 0, 2000, 8192, 2104832, 2105344, 2629632, 0, 3000000, 3524288, 0, 6553600, 100, 8192, 8192, 2105344, 2104832, 2105344)

def smaller() -> R.Ends(Me.Code.run(G.Group.slice(G.Pieces.answer()), 0, 0, 0, smaller.vars(), smaller.memory()), smaller.after(), smaller.vars(), Y.Facts(0, 72, 1, 50, 64, 64), smaller.memory(), Y.Areas(192n), 0, 0, 5):
  Pc.answers()(False{})(True{})(True{})(False{})(smaller.vars())(smaller.memory())(192n)(0)(0)(72)(1)(50)(64)(64)(63)(46)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(3)(0)(0)(5)(0)(0)(2000)(8192)(2104832)(2105344)(2629632)(0)(3000000)(3524288)(0)(6553600)(100)(8192)(8192)(2105344)(2104832)(2105344)(0)(5)({==})({==})({==})({==})((({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))))({==})(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))))))))))))))))))))))))))))))(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))))))))))))))

def smaller.says0() -> {V.Find(R.State.ps(smaller.after()), 1n, G.At.class()) == Some{A.Num{1}} : Maybe<&2, A.Val>}:
  {==}

def smaller.says1() -> {V.Find(R.State.ps(smaller.after()), 1n, G.At.many()) == Some{A.Num{63}} : Maybe<&2, A.Val>}:
  {==}

def smaller.says2() -> {V.Find(R.State.ps(smaller.after()), 0n, 4) == Some{A.Num{156}} : Maybe<&2, A.Val>}:
  {==}

def smaller.says3() -> {V.Find(R.State.ps(smaller.after()), 0n, 0) == Some{A.Num{4}} : Maybe<&2, A.Val>}:
  {==}

def smaller.says4() -> {V.Find(R.State.ps(smaller.after()), 1n, G.At.mode()) == Some{A.Num{G.Mode.asked()}} : Maybe<&2, A.Val>}:
  {==}

# the last piece was refused too: no lanes in this turn
def off.vars() -> List<&2, U32>:
  L.Puts([L.Known{G.Rel(), 384}, L.Known{Ma.Fp(), 72}, L.Known{Ma.PD(), 1}, L.Known{Ma.XL(), 50}, L.Known{G.Vars(), 64}, L.Known{G.Piece(), 8}], Sr.Zeros(90n))

def off.memory() -> Mm.Buffers:
  Mm.Buffers{Tr.Tree.set(Mm.Buffer, Tr.Tree.none{}, 0, Mm.Buffer{1024, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.none{}, 511, Me.Word.of(0)), 439, Me.Word.of(1)), 438, Me.Word.of(46)), 510, Me.Word.of(0)), 508, Me.Word.of(0)), 509, Me.Word.of(0)), 442, Me.Word.of(0)), 443, Me.Word.of(0)), 444, Me.Word.of(0)), 445, Me.Word.of(0)), 446, Me.Word.of(0)), 447, Me.Word.of(0)), 471, Me.Word.of(0)), 473, Me.Word.of(0)), 485, Me.Word.of(0)), 433, Me.Word.of(3)), 484, Me.Word.of(3)), 441, Me.Word.of(5)), 431, Me.Word.of(5)), 0, Me.Word.of(0)), 3, Me.Word.of(0)), 4, Me.Word.of(81)), 16, Me.Word.of(8192)), 18, Me.Word.of(2104832)), 20, Me.Word.of(2105344)), 22, Me.Word.of(2629632)), 23, Me.Word.of(0)), 24, Me.Word.of(3000000)), 26, Me.Word.of(3524288)), 27, Me.Word.of(0)), 28, Me.Word.of(6553600)), 32, Me.Word.of(100)), 34, Me.Word.of(8192)), 40, Me.Word.of(8192)), 42, Me.Word.of(2105344)), 50, Me.Word.of(2104832)), 56, Me.Word.of(2105344)), 158, Me.Word.of(2999000)), Tr.Tree.none{}})}

def off.after() -> R.State:
  Y.Answered(False{}, False{}, False{}, True{}, 0, 72, 1, 50, 64, 8, 1, 46, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 5, 5, 0, 0, 81, 8192, 2104832, 2105344, 2629632, 0, 3000000, 3524288, 0, 6553600, 100, 8192, 8192, 2105344, 2104832, 2105344)

def off() -> R.Ends(Me.Code.run(G.Group.slice(G.Pieces.answer()), 0, 0, 0, off.vars(), off.memory()), off.after(), off.vars(), Y.Facts(0, 72, 1, 50, 64, 8), off.memory(), Y.Areas(192n), 0, 0, 5):
  Pc.answers()(False{})(False{})(False{})(True{})(off.vars())(off.memory())(192n)(0)(0)(72)(1)(50)(64)(8)(1)(46)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(3)(3)(5)(5)(0)(0)(81)(8192)(2104832)(2105344)(2629632)(0)(3000000)(3524288)(0)(6553600)(100)(8192)(8192)(2105344)(2104832)(2105344)(0)(5)({==})({==})({==})({==})((({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))))({==})(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))))))))))))))))))))))))))))))(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))))))))))))))

def off.says0() -> {V.Find(R.State.ps(off.after()), 1n, G.At.mode()) == Some{A.Num{G.Mode.off()}} : Maybe<&2, A.Val>}:
  {==}

def off.says1() -> {V.Find(R.State.ps(off.after()), 1n, G.At.many()) == Some{A.Num{0}} : Maybe<&2, A.Val>}:
  {==}

def off.says2() -> {V.Find(R.State.ps(off.after()), 1n, G.At.less()) == Some{A.Num{6}} : Maybe<&2, A.Val>}:
  {==}

# the host gave the pages
def given.vars() -> List<&2, U32>:
  L.Puts([L.Known{G.Rel(), 384}, L.Known{Ma.Fp(), 72}, L.Known{Ma.PD(), 1}, L.Known{Ma.XL(), 50}, L.Known{G.Vars(), 64}, L.Known{G.Piece(), 64}], Sr.Zeros(90n))

def given.memory() -> Mm.Buffers:
  Mm.Buffers{Tr.Tree.set(Mm.Buffer, Tr.Tree.none{}, 0, Mm.Buffer{1024, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.none{}, 511, Me.Word.of(0)), 439, Me.Word.of(63)), 438, Me.Word.of(46)), 510, Me.Word.of(0)), 508, Me.Word.of(0)), 509, Me.Word.of(0)), 442, Me.Word.of(0)), 443, Me.Word.of(0)), 444, Me.Word.of(0)), 445, Me.Word.of(0)), 446, Me.Word.of(0)), 447, Me.Word.of(0)), 471, Me.Word.of(0)), 473, Me.Word.of(0)), 485, Me.Word.of(0)), 433, Me.Word.of(3)), 484, Me.Word.of(0)), 441, Me.Word.of(0)), 431, Me.Word.of(5)), 0, Me.Word.of(0)), 3, Me.Word.of(0)), 4, Me.Word.of(4400)), 16, Me.Word.of(8192)), 18, Me.Word.of(2104832)), 20, Me.Word.of(2105344)), 22, Me.Word.of(2629632)), 23, Me.Word.of(0)), 24, Me.Word.of(3000000)), 26, Me.Word.of(3524288)), 27, Me.Word.of(0)), 28, Me.Word.of(6553600)), 32, Me.Word.of(100)), 34, Me.Word.of(8192)), 40, Me.Word.of(8192)), 42, Me.Word.of(2105344)), 50, Me.Word.of(2104832)), 56, Me.Word.of(2105344)), 158, Me.Word.of(2999000)), Tr.Tree.none{}})}

def given.after() -> R.State:
  Y.Answered(True{}, True{}, True{}, True{}, 0, 72, 1, 50, 64, 64, 63, 46, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 5, 0, 0, 4400, 8192, 2104832, 2105344, 2629632, 0, 3000000, 3524288, 0, 6553600, 100, 8192, 8192, 2105344, 2104832, 2105344)

def given() -> R.Ends(Me.Code.run(G.Group.slice(G.Pieces.answer()), 0, 0, 0, given.vars(), given.memory()), given.after(), given.vars(), Y.Facts(0, 72, 1, 50, 64, 64), given.memory(), Y.Areas(192n), 0, 0, 5):
  Pc.answers()(True{})(True{})(True{})(True{})(given.vars())(given.memory())(192n)(0)(0)(72)(1)(50)(64)(64)(63)(46)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(3)(0)(0)(5)(0)(0)(4400)(8192)(2104832)(2105344)(2629632)(0)(3000000)(3524288)(0)(6553600)(100)(8192)(8192)(2105344)(2104832)(2105344)(0)(5)({==})({==})({==})({==})((({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))))({==})(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))))))))))))))))))))))))))))))(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))))))))))))))

def given.says0() -> {V.Find(R.State.ps(given.after()), 1n, G.At.mode()) == Some{A.Num{G.Mode.none()}} : Maybe<&2, A.Val>}:
  {==}

def given.says1() -> {V.Find(R.State.ps(given.after()), 0n, G.Pages.all()) == Some{A.Num{4400}} : Maybe<&2, A.Val>}:
  {==}

def given.says2() -> {V.Find(R.State.ps(given.after()), 1n, G.At.many()) == Some{A.Num{63}} : Maybe<&2, A.Val>}:
  {==}

# a lane that may help, and no memory for its piece: the host is asked
def asks.vars() -> List<&2, U32>:
  L.Puts([L.Known{G.Rel(), 384}, L.Known{Ma.Fp(), 72}, L.Known{Ma.PD(), 1}, L.Known{Ma.XL(), 50}, L.Known{G.Vars(), 64}, L.Known{G.Piece(), 64}], Sr.Zeros(90n))

def asks.memory() -> Mm.Buffers:
  Mm.Buffers{Tr.Tree.set(Mm.Buffer, Tr.Tree.none{}, 0, Mm.Buffer{1024, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.none{}, 511, Me.Word.of(0)), 439, Me.Word.of(0)), 438, Me.Word.of(0)), 510, Me.Word.of(0)), 508, Me.Word.of(0)), 509, Me.Word.of(0)), 442, Me.Word.of(0)), 443, Me.Word.of(0)), 444, Me.Word.of(0)), 445, Me.Word.of(0)), 446, Me.Word.of(0)), 447, Me.Word.of(0)), 471, Me.Word.of(0)), 473, Me.Word.of(0)), 485, Me.Word.of(0)), 433, Me.Word.of(2)), 484, Me.Word.of(0)), 441, Me.Word.of(0)), 431, Me.Word.of(5)), 0, Me.Word.of(0)), 3, Me.Word.of(0)), 4, Me.Word.of(0)), 16, Me.Word.of(2000000)), 18, Me.Word.of(2104832)), 20, Me.Word.of(2105344)), 22, Me.Word.of(2629632)), 23, Me.Word.of(0)), 24, Me.Word.of(3000000)), 26, Me.Word.of(3524288)), 27, Me.Word.of(0)), 28, Me.Word.of(6553600)), 32, Me.Word.of(100)), 34, Me.Word.of(500)), 40, Me.Word.of(8192)), 42, Me.Word.of(2105344)), 50, Me.Word.of(2104832)), 56, Me.Word.of(2105344)), 158, Me.Word.of(2999000)), Tr.Tree.none{}})}

def asks.after() -> R.State:
  Y.Asked(0, 72, 1, 50, 64, 64, 63, 78, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 5, 0, 0, 0, 2000000, 2104832, 2105344, 2629632, 0, 3000000, 3524288, 0, 6553600, 100, 500, 8192, 2105344, 2104832, 2105344)

def asks() -> Y.Wanted(True{}, False{}, G.V(G.KF()), Me.Code.run(G.Group.slice(G.Pieces.want(G.V(G.KF()))), 0, 0, 0, asks.vars(), asks.memory()), 0, asks.vars(), asks.memory(), 192n, 0, 72, 1, 50, 64, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 5, 0, 0, 0, 2000000, 2104832, 2105344, 2629632, 0, 3000000, 3524288, 0, 6553600, 100, 500, 8192, 2105344, 2104832, 2105344, 0, 5):
  Pc.wants()(True{})(False{})(G.V(G.KF()))(asks.vars())(asks.memory())(192n)(0)(0)(72)(1)(50)(64)(64)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(2)(0)(0)(5)(0)(0)(0)(2000000)(2104832)(2105344)(2629632)(0)(3000000)(3524288)(0)(6553600)(100)(500)(8192)(2105344)(2104832)(2105344)(0)(5)({==})({==})((({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))))({==})(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))))))))))))))))))))))))))))))(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))))))))))))))

def asks.says0() -> {V.Find(R.State.ps(asks.after()), 0n, 4) == Some{A.Num{3816}} : Maybe<&2, A.Val>}:
  {==}

def asks.says1() -> {V.Find(R.State.ps(asks.after()), 0n, 0) == Some{A.Num{4}} : Maybe<&2, A.Val>}:
  {==}

def asks.says2() -> {V.Find(R.State.ps(asks.after()), 1n, G.At.mode()) == Some{A.Num{G.Mode.asked()}} : Maybe<&2, A.Val>}:
  {==}

# with memory the lane collects
def goes.vars() -> List<&2, U32>:
  L.Puts([L.Known{G.Rel(), 384}, L.Known{Ma.Fp(), 72}, L.Known{Ma.PD(), 1}, L.Known{Ma.XL(), 50}, L.Known{G.Vars(), 64}, L.Known{G.Piece(), 64}], Sr.Zeros(90n))

def goes.memory() -> Mm.Buffers:
  Mm.Buffers{Tr.Tree.set(Mm.Buffer, Tr.Tree.none{}, 0, Mm.Buffer{1024, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.none{}, 511, Me.Word.of(0)), 439, Me.Word.of(0)), 438, Me.Word.of(0)), 510, Me.Word.of(0)), 508, Me.Word.of(0)), 509, Me.Word.of(0)), 442, Me.Word.of(0)), 443, Me.Word.of(0)), 444, Me.Word.of(0)), 445, Me.Word.of(0)), 446, Me.Word.of(0)), 447, Me.Word.of(0)), 471, Me.Word.of(0)), 473, Me.Word.of(0)), 485, Me.Word.of(0)), 433, Me.Word.of(2)), 484, Me.Word.of(0)), 441, Me.Word.of(0)), 431, Me.Word.of(5)), 0, Me.Word.of(0)), 3, Me.Word.of(0)), 4, Me.Word.of(0)), 16, Me.Word.of(2000000)), 18, Me.Word.of(2104832)), 20, Me.Word.of(2105344)), 22, Me.Word.of(2629632)), 23, Me.Word.of(0)), 24, Me.Word.of(3000000)), 26, Me.Word.of(3524288)), 27, Me.Word.of(0)), 28, Me.Word.of(6553600)), 32, Me.Word.of(100)), 34, Me.Word.of(8192)), 40, Me.Word.of(8192)), 42, Me.Word.of(2105344)), 50, Me.Word.of(2104832)), 56, Me.Word.of(2105344)), 158, Me.Word.of(2999000)), Tr.Tree.none{}})}

def goes.after() -> R.State:
  R.State{Nil{}, Y.Counted(0, 72, 1, 50, 64, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 5, 0, 0, 0, 2000000, 2104832, 2105344, 2629632, 0, 3000000, 3524288, 0, 6553600, 100, 8192, 8192, 2105344, 2104832, 2105344)}

def goes() -> Y.Wanted(True{}, True{}, G.V(G.KF()), Me.Code.run(G.Group.slice(G.Pieces.want(G.V(G.KF()))), 0, 0, 0, goes.vars(), goes.memory()), 0, goes.vars(), goes.memory(), 192n, 0, 72, 1, 50, 64, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 5, 0, 0, 0, 2000000, 2104832, 2105344, 2629632, 0, 3000000, 3524288, 0, 6553600, 100, 8192, 8192, 2105344, 2104832, 2105344, 0, 5):
  Pc.wants()(True{})(True{})(G.V(G.KF()))(goes.vars())(goes.memory())(192n)(0)(0)(72)(1)(50)(64)(64)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(2)(0)(0)(5)(0)(0)(0)(2000000)(2104832)(2105344)(2629632)(0)(3000000)(3524288)(0)(6553600)(100)(8192)(8192)(2105344)(2104832)(2105344)(0)(5)({==})({==})((({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))))({==})(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))))))))))))))))))))))))))))))(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))))))))))))))

def goes.says0() -> {V.Find(R.State.ps(goes.after()), 1n, G.At.base()) == Some{A.Num{78}} : Maybe<&2, A.Val>}:
  {==}

def goes.says1() -> {V.Find(R.State.ps(goes.after()), 1n, G.At.many()) == Some{A.Num{63}} : Maybe<&2, A.Val>}:
  {==}

# near the end of the epochs there are no pieces
def last.vars() -> List<&2, U32>:
  L.Puts([L.Known{G.Rel(), 384}, L.Known{Ma.Fp(), 72}, L.Known{Ma.PD(), 1}, L.Known{Ma.XL(), 50}, L.Known{G.Vars(), 64}, L.Known{G.Piece(), 64}], Sr.Zeros(90n))

def last.memory() -> Mm.Buffers:
  Mm.Buffers{Tr.Tree.set(Mm.Buffer, Tr.Tree.none{}, 0, Mm.Buffer{1024, Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.set(Word(32n), Tr.Tree.none{}, 511, Me.Word.of(0)), 439, Me.Word.of(0)), 438, Me.Word.of(0)), 510, Me.Word.of(0)), 508, Me.Word.of(0)), 509, Me.Word.of(0)), 442, Me.Word.of(0)), 443, Me.Word.of(0)), 444, Me.Word.of(0)), 445, Me.Word.of(0)), 446, Me.Word.of(0)), 447, Me.Word.of(0)), 471, Me.Word.of(0)), 473, Me.Word.of(0)), 485, Me.Word.of(0)), 433, Me.Word.of(2)), 484, Me.Word.of(0)), 441, Me.Word.of(0)), 431, Me.Word.of(4294967288)), 0, Me.Word.of(0)), 3, Me.Word.of(0)), 4, Me.Word.of(0)), 16, Me.Word.of(2000000)), 18, Me.Word.of(2104832)), 20, Me.Word.of(2105344)), 22, Me.Word.of(2629632)), 23, Me.Word.of(0)), 24, Me.Word.of(3000000)), 26, Me.Word.of(3524288)), 27, Me.Word.of(0)), 28, Me.Word.of(6553600)), 32, Me.Word.of(100)), 34, Me.Word.of(8192)), 40, Me.Word.of(8192)), 42, Me.Word.of(2105344)), 50, Me.Word.of(2104832)), 56, Me.Word.of(2105344)), 158, Me.Word.of(2999000)), Tr.Tree.none{}})}

def last.after() -> R.State:
  R.State{Nil{}, Y.Words(0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4294967288, 0, 0, 0, 2000000, 2104832, 2105344, 2629632, 0, 3000000, 3524288, 0, 6553600, 100, 8192, 8192, 2105344, 2104832, 2105344)}

def last() -> Y.Wanted(False{}, True{}, G.V(G.KF()), Me.Code.run(G.Group.slice(G.Pieces.want(G.V(G.KF()))), 0, 0, 0, last.vars(), last.memory()), 0, last.vars(), last.memory(), 192n, 0, 72, 1, 50, 64, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4294967288, 0, 0, 0, 2000000, 2104832, 2105344, 2629632, 0, 3000000, 3524288, 0, 6553600, 100, 8192, 8192, 2105344, 2104832, 2105344, 0, 5):
  Pc.wants()(False{})(True{})(G.V(G.KF()))(last.vars())(last.memory())(192n)(0)(0)(72)(1)(50)(64)(64)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(0)(2)(0)(0)(4294967288)(0)(0)(0)(2000000)(2104832)(2105344)(2629632)(0)(3000000)(3524288)(0)(6553600)(100)(8192)(8192)(2105344)(2104832)(2105344)(0)(5)({==})({==})((({==}, {==}), (({==}, Unit{}), (({==}, {==}), (Unit{}, Unit{})))))({==})(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))((({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{})))))))))))))))))))))))))))))))))))))(({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))))))))))))))

def last.says0() -> {V.Find(R.State.ps(last.after()), 1n, G.At.many()) == Some{A.Num{0}} : Maybe<&2, A.Val>}:
  {==}

def last.says1() -> {V.Find(R.State.ps(last.after()), 1n, G.At.base()) == Some{A.Num{0}} : Maybe<&2, A.Val>}:
  {==}

