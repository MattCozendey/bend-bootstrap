import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/loop.bend as Lo
import ../../Shader/impl.bend as Sh
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/assign.bend as A
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/columns.bend as C
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/places.bend as Pl
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/cells.bend as Ce
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as Rr
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/writes.bend as Wr
import ../../Machine/proofs/width.bend as Wi
import ../../Machine/proofs/still.bend as St
import ../../Machine/proofs/work_start.bend as Ws
import ../../Machine/proofs/reads.bend as Re
import ../../Machine/proofs/report_text.bend as Rt
import ../../Machine/proofs/start_text.bend as Y
import ../../Machine/proofs/decides_text.bend as Dt
import ../../Machine/proofs/takes_text.bend as X
import ../../Machine/proofs/idle_pass.bend as Ip
import ../../Machine/proofs/idle_loop.bend as Il
import ../../Machine/proofs/idle_end.bend as Ie
import ../../Machine/proofs/idle_run.bend as Ir
import ../../Machine/proofs/idle_reads.bend as Ird
import ../../Machine/proofs/idle_first.bend as If
import ../../Machine/proofs/idle_start.bend as Is
import ../../Machine/proofs/idle_begin.bend as Ib
import ../../Machine/proofs/epoch.bend as Ep
import ../../Machine/peers.bend as Pr
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/park_pass.bend as Pp
import ./lanes_links.bend as Ln
import ./lanes_idle_run.bend as Ru
import ./lanes_idle_board.bend as Rb
import ./lanes_idle_whole.bend as Wh
import ./lanes_idle_apart.bend as Ap
import ./lanes_idle_words.bend as Wd
import ./lanes_first.bend as Fi

# The words of the slice of a lane
# ===============================
#
# Each word that a lane without work reads or writes of its slice, as control has it. So the list of ../../Machine/proofs/idle_start.bend holds in each memory with room for the slices.

def Get.of(m: Maybe<&2, U32>) -> U32:
  Maybe.default(&2, U32, m, 0)

# the word q of the area r of the slice of the lane l: the area 0 is its machine, the area 1 is behind it
def Get(+bs: Mm.Buffers, +two: Nat, +l: Nat, +r: Nat, +q: U32) -> U32:
  Get.of(Me.Read(bs, 0, Ar.Addr(Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), r, q)))

def get.is(m: Maybe<&2, U32>, h: Sigma<&2, &2, U32, x => {m == Some{x} : Maybe<&2, U32>}>) -> {m == Some{Get.of(m)} : Maybe<&2, U32>}:
  match m h:
    case Some{_} _:
      {==}
    case None{} Tuple{+x, e}:
      K.none.some(U32, ({None{} == Some{Get.of(None{})} : Maybe<&2, U32>}), x, e)

def inside(+l: Nat, +two: Nat, +i: Nat, +h: Li.Le(1n+l, 64n), +g: Li.Le(1n+i, Sl.Slice.size(two))) -> Li.Le(1n+Nat.add(Nat.mul(l, Sl.Slice.size(two)), i), Nat.mul(64n, Sl.Slice.size(two))):
  K.le.trans(1n+Nat.add(Nat.mul(l, Sl.Slice.size(two)), i), Nat.add(Nat.mul(l, Sl.Slice.size(two)), Sl.Slice.size(two)), Nat.mul(64n, Sl.Slice.size(two)), Wd.more.in(Nat.mul(l, Sl.Slice.size(two)), i, Sl.Slice.size(two), g), Wd.slice.in(two, l, h))

def own.place(+l: Nat, +two: Nat, +i: Nat) -> {Ar.Addr(Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), 0n, Gr.U(i)) == Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), i)) : U32}:
  %Equal.sym(U32, U32.add(0, Gr.U(i)), Gr.U(i), Gr.zero.l(Gr.U(i))) : {U32.add(Gr.U(Nat.mul(l, Sl.Slice.size(two))), _) == Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), i)) : U32}
  Equal.sym(U32, Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), i)), U32.add(Gr.U(Nat.mul(l, Sl.Slice.size(two))), Gr.U(i)), Gr.nat(Nat.mul(l, Sl.Slice.size(two)), i))

def low(+i: Nat, +g: Li.Le(1n+i, 128n)) -> {U32.is_lt(Gr.U(i), 128) == True{} : Bool}:
  Equal.trans(Bool, U32.is_lt(Gr.U(i), Gr.U(128n)), Nat.is_lt(i, 128n), True{}, Wi.lt.word(i, 128n, Nu.fits.le(Nm.n32(), i, 128n, K.le.trans(i, 1n+i, 128n, K.le.succ(i, i, K.le.refl(i)), g), {==}), {==}), K.le.lt(i, 128n, g))

# each word of its machine, and each behind it
def own(+bs: Mm.Buffers, +two: Nat, +l: Nat, +z: U32, +i: Nat, +f: Fi.Fine(bs, two, z), +h: Li.Le(1n+l, 64n), +g: Li.Le(1n+i, 128n)) -> V.Holds(0n, Gr.U(i), Get(bs, two, l, 0n, Gr.U(i)), Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), bs):
  +a = Ar.Addr(Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), 0n, Gr.U(i))
  +n = Nat.add(Nat.mul(l, Sl.Slice.size(two)), i)
  (get.is(Me.Read(bs, 0, a), (%Equal.sym(U32, a, Gr.U(n), own.place(l, two, i)) : Sigma<&2, &2, U32, x => {Me.Read(bs, 0, _) == Some{x} : Maybe<&2, U32>}>; Fi.read(bs, two, z, n, f, inside(l, two, i, h, K.le.trans(1n+i, 128n, Sl.Slice.size(two), g, K.le.add(128n, Sl.Slice.links(two))))))),
    low(i, g))

def link(+bs: Mm.Buffers, +two: Nat, +l: Nat, +z: U32, +i: Nat, +f: Fi.Fine(bs, two, z), +h: Li.Le(1n+l, 64n), +g: Li.Le(1n+i, 128n)) -> V.Holds(1n, Gr.U(i), Get(bs, two, l, 1n, Gr.U(i)), Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), bs):
  +a = Ar.Addr(Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), 1n, Gr.U(i))
  +n = Nat.add(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), i))
  (get.is(Me.Read(bs, 0, a), (%Equal.sym(U32, a, Gr.U(n), Ln.place(two, l, Ln.Halves(two), i, Ln.halves(two))) : Sigma<&2, &2, U32, x => {Me.Read(bs, 0, _) == Some{x} : Maybe<&2, U32>}>; Fi.read(bs, two, z, n, f, inside(l, two, Nat.add(Sl.Slice.links(two), i), h, Wd.links.in(two, i, g))))),
    low(i, g))

def board.a(b: Bool, +bs: Mm.Buffers, +two: Nat, +l: Nat, +z: U32, +f: Fi.Fine(bs, two, z), +h: Li.Le(1n+l, 64n)) -> V.Holds(1n, U32.add(0, Rt.Board(b)), Get(bs, two, l, 1n, U32.add(0, Rt.Board(b))), Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), bs):
  match b:
    case True{}:
      link(bs, two, l, z, 109n, f, h, {==})
    case False{}:
      link(bs, two, l, z, 114n, f, h, {==})

def board.b(b: Bool, +bs: Mm.Buffers, +two: Nat, +l: Nat, +z: U32, +f: Fi.Fine(bs, two, z), +h: Li.Le(1n+l, 64n)) -> V.Holds(1n, U32.add(1, Rt.Board(b)), Get(bs, two, l, 1n, U32.add(1, Rt.Board(b))), Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), bs):
  match b:
    case True{}:
      link(bs, two, l, z, 110n, f, h, {==})
    case False{}:
      link(bs, two, l, z, 115n, f, h, {==})

def board.c(b: Bool, +bs: Mm.Buffers, +two: Nat, +l: Nat, +z: U32, +f: Fi.Fine(bs, two, z), +h: Li.Le(1n+l, 64n)) -> V.Holds(1n, U32.add(2, Rt.Board(b)), Get(bs, two, l, 1n, U32.add(2, Rt.Board(b))), Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), bs):
  match b:
    case True{}:
      link(bs, two, l, z, 111n, f, h, {==})
    case False{}:
      link(bs, two, l, z, 116n, f, h, {==})

def board.d(b: Bool, +bs: Mm.Buffers, +two: Nat, +l: Nat, +z: U32, +f: Fi.Fine(bs, two, z), +h: Li.Le(1n+l, 64n)) -> V.Holds(1n, U32.add(3, Rt.Board(b)), Get(bs, two, l, 1n, U32.add(3, Rt.Board(b))), Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), bs):
  match b:
    case True{}:
      link(bs, two, l, z, 112n, f, h, {==})
    case False{}:
      link(bs, two, l, z, 117n, f, h, {==})

def board.e(b: Bool, +bs: Mm.Buffers, +two: Nat, +l: Nat, +z: U32, +f: Fi.Fine(bs, two, z), +h: Li.Le(1n+l, 64n)) -> V.Holds(1n, U32.add(4, Rt.Board(b)), Get(bs, two, l, 1n, U32.add(4, Rt.Board(b))), Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), bs):
  match b:
    case True{}:
      link(bs, two, l, z, 113n, f, h, {==})
    case False{}:
      link(bs, two, l, z, 118n, f, h, {==})

def board.other(b: Bool, +bs: Mm.Buffers, +two: Nat, +l: Nat, +z: U32, +f: Fi.Fine(bs, two, z), +h: Li.Le(1n+l, 64n)) -> V.Holds(1n, Rt.Board(Bool.not(b)), Get(bs, two, l, 1n, Rt.Board(Bool.not(b))), Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), bs):
  match b:
    case True{}:
      link(bs, two, l, z, 114n, f, h, {==})
    case False{}:
      link(bs, two, l, z, 109n, f, h, {==})

# ALL OF THEM
def Slice(+bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool) -> V.Cells():
  Is.Slice(Get(bs, two, l, 0n, 6), Get(bs, two, l, 0n, 7), Get(bs, two, l, 0n, 8), Get(bs, two, l, 0n, 9), Get(bs, two, l, 0n, 10), Get(bs, two, l, 1n, 45), Get(bs, two, l, 1n, 20), Get(bs, two, l, 1n, 21), Get(bs, two, l, 1n, 22), Get(bs, two, l, 1n, 44), Get(bs, two, l, 1n, 103), Get(bs, two, l, 1n, 48), Get(bs, two, l, 1n, 88), Get(bs, two, l, 0n, 0), b, Rt.Recs{Get(bs, two, l, 1n, 64), Get(bs, two, l, 1n, 66), Get(bs, two, l, 1n, 68), Get(bs, two, l, 1n, 70), Get(bs, two, l, 1n, 72), Get(bs, two, l, 1n, 74), Get(bs, two, l, 1n, 76), Get(bs, two, l, 1n, 78), Get(bs, two, l, 1n, 80), Get(bs, two, l, 1n, 82), Get(bs, two, l, 1n, 84), Get(bs, two, l, 1n, 86)}, Get(bs, two, l, 1n, 17), Get(bs, two, l, 1n, 87), Get(bs, two, l, 1n, 47), Get(bs, two, l, 0n, 42), Get(bs, two, l, 1n, U32.add(0, Rt.Board(b))), Get(bs, two, l, 1n, U32.add(1, Rt.Board(b))), Get(bs, two, l, 1n, U32.add(2, Rt.Board(b))), Get(bs, two, l, 1n, U32.add(3, Rt.Board(b))), Get(bs, two, l, 1n, U32.add(4, Rt.Board(b))), Get(bs, two, l, 0n, 40), Get(bs, two, l, 1n, 65), Get(bs, two, l, 1n, 67), Get(bs, two, l, 1n, 69), Get(bs, two, l, 1n, 71), Get(bs, two, l, 1n, 73), Get(bs, two, l, 1n, 75), Get(bs, two, l, 1n, 77), Get(bs, two, l, 1n, 79), Get(bs, two, l, 1n, 81), Get(bs, two, l, 1n, 96), Get(bs, two, l, 1n, 97), Get(bs, two, l, 1n, 104), Get(bs, two, l, 1n, 124), Get(bs, two, l, 1n, 49), Get(bs, two, l, 1n, 119), Get(bs, two, l, 1n, 100), Get(bs, two, l, 1n, Rt.Board(Bool.not(b))))

def slice(+b: Bool, +bs: Mm.Buffers, +two: Nat, +l: Nat, +z: U32, +f: Fi.Fine(bs, two, z), +h: Li.Le(1n+l, 64n)) -> V.All(Slice(bs, two, l, b), Ln.Areas(Ln.Halves(two)), Gr.U(Nat.mul(l, Sl.Slice.size(two))), bs):
  (own(bs, two, l, z, 6n, f, h, {==}), (own(bs, two, l, z, 7n, f, h, {==}), (own(bs, two, l, z, 8n, f, h, {==}), (own(bs, two, l, z, 9n, f, h, {==}), (own(bs, two, l, z, 10n, f, h, {==}), (link(bs, two, l, z, 45n, f, h, {==}), (link(bs, two, l, z, 20n, f, h, {==}), (link(bs, two, l, z, 21n, f, h, {==}), (link(bs, two, l, z, 22n, f, h, {==}), (link(bs, two, l, z, 44n, f, h, {==}), (link(bs, two, l, z, 103n, f, h, {==}), (link(bs, two, l, z, 48n, f, h, {==}), (link(bs, two, l, z, 88n, f, h, {==}), (own(bs, two, l, z, 0n, f, h, {==}), (link(bs, two, l, z, 64n, f, h, {==}), (link(bs, two, l, z, 66n, f, h, {==}), (link(bs, two, l, z, 68n, f, h, {==}), (link(bs, two, l, z, 70n, f, h, {==}), (link(bs, two, l, z, 72n, f, h, {==}), (link(bs, two, l, z, 74n, f, h, {==}), (link(bs, two, l, z, 76n, f, h, {==}), (link(bs, two, l, z, 78n, f, h, {==}), (link(bs, two, l, z, 80n, f, h, {==}), (link(bs, two, l, z, 82n, f, h, {==}), (link(bs, two, l, z, 84n, f, h, {==}), (link(bs, two, l, z, 86n, f, h, {==}), (link(bs, two, l, z, 17n, f, h, {==}), (link(bs, two, l, z, 87n, f, h, {==}), (link(bs, two, l, z, 47n, f, h, {==}), (own(bs, two, l, z, 42n, f, h, {==}), (board.a(b, bs, two, l, z, f, h), (board.b(b, bs, two, l, z, f, h), (board.c(b, bs, two, l, z, f, h), (board.d(b, bs, two, l, z, f, h), (board.e(b, bs, two, l, z, f, h), (own(bs, two, l, z, 40n, f, h, {==}), (link(bs, two, l, z, 65n, f, h, {==}), (link(bs, two, l, z, 67n, f, h, {==}), (link(bs, two, l, z, 69n, f, h, {==}), (link(bs, two, l, z, 71n, f, h, {==}), (link(bs, two, l, z, 73n, f, h, {==}), (link(bs, two, l, z, 75n, f, h, {==}), (link(bs, two, l, z, 77n, f, h, {==}), (link(bs, two, l, z, 79n, f, h, {==}), (link(bs, two, l, z, 81n, f, h, {==}), (link(bs, two, l, z, 96n, f, h, {==}), (link(bs, two, l, z, 97n, f, h, {==}), (link(bs, two, l, z, 104n, f, h, {==}), (link(bs, two, l, z, 124n, f, h, {==}), (link(bs, two, l, z, 49n, f, h, {==}), (link(bs, two, l, z, 119n, f, h, {==}), (link(bs, two, l, z, 100n, f, h, {==}), (board.other(b, bs, two, l, z, f, h), Unit{})))))))))))))))))))))))))))))))))))))))))))))))))))))
