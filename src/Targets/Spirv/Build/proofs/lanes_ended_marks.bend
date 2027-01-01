# The boards and the marks of a lane whose work nobody needs
# ==========================================================
#
# LEMMA board: as the one of ./lanes_works_marks.bend, for the way ended.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/search.bend as Se
import ./lanes_enter_offer.bend as Eo
import ./lanes_lane_looks.bend as Lo
import ./lanes_lane_other.bend as Ot
import ./lanes_lane_vars.bend as Lv
import ./lanes_left_board.bend as Ld
import ./lanes_ended_way.bend as Wy
import ./lanes_works_marks.bend as Wm

def Xs() -> Data:
  List<&2, U32>

def saw(z: Bool, +k: Nat, +two: Nat, +b: Bool, +bw: U32, +e: U32, +xs: Xs(), +fc: Nat, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ez: {U32.is_eq(U32.and(bw, 29), 0) == z : Bool}, +r: L.Room(vs), +hv: {V.Num(Ld.Exp(), Gr.U(1n+k), vs, bs) == Some{bw} : Maybe<&2, U32>}, +kn: Bt.Knows(vs, bs, two, 1n+k, b, e), +len: Gc.Le(List.length(&2, U32, xs), 64n), +l64: Gc.Le(2n+k, 64n), +says: Wy.Says(Gr.U(1n+k), Me.St{vs, bs}), +sl: Bt.Slot.is(bs, two, 1n+k, Bt.Place(b, 0n), bw), +sh: Bt.Shown(xs, 0n, bs, two, b, e),
    +mk: {Bt.Marked(As.Gives(xs, 1n+k), fc, bs, two, 1n+k) == Some{cs} : Maybe<&2, Mm.Buffers>}, +fw: Gc.Le(As.Open(Gr.Nth(1n+k, xs)), 4n), +tk: {As.Free(Gr.Nth(1n+k, xs)) && Bool.not(Nat.is_eq(As.Open(Gr.Nth(1n+k, xs)), 0n)) == False{} : Bool}, +br: Bt.Board.read(vs, xs)) -> Wm.Board(two, 1n+k, b, bw, e, xs, fc, As.Gives(xs, 1n+k), vs, bs, cs):
  match z:
    case True{}:
      Wm.nothing(two, 1n+k, b, bw, e, xs, fc, vs, bs, cs, No.eq.of(U32.and(bw, 29), 0, ez), sl, sh, mk)
    case False{}:
      +lt = {K.le.lt(1n+k, 64n, l64) : {Nat.is_lt(1n+k, 64n) == True{} : Bool}}
      (sl, Inr{(((len, lt), (fw, tk)), (((Ld.s47(k, two, b, e, vs, bs, kn), br), (sh, Wy.quiet(1n+k, vs, bs, xs, two, b, e, bw, r, len, lt, kn, br, hv, Ld.ne.zero(U32.and(bw, 29), ez), says))), (mk, {==})))})

# LEMMA
def board(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +bw: U32, +e: U32, +xs: Xs(), +fc: Nat, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +sl: Se.Small(1n+k), +r: L.Room(vs), +wh: L.Has.all(Lv.Where(1n+k, two, tn), vs), +bk: Bt.Vars.has(vs, G.Bank(), Me.Bit(b)), +sb: Bt.Slot.is(bs, two, 1n+k, Bt.Place(b, 0n), bw), +se: Bt.Slot.is(bs, two, 1n+k, 47n, e), +len: Gc.Le(List.length(&2, U32, xs), 64n), +l64: Gc.Le(2n+k, 64n), +says: Wy.Says(Gr.U(1n+k), Me.St{vs, bs}),
    +sh: Bt.Shown(xs, 0n, bs, two, b, e), +mk: {Bt.Marked(As.Gives(xs, 1n+k), fc, bs, two, 1n+k) == Some{cs} : Maybe<&2, Mm.Buffers>}, +fw: Gc.Le(As.Open(Gr.Nth(1n+k, xs)), 4n), +tk: {As.Free(Gr.Nth(1n+k, xs)) && Bool.not(Nat.is_eq(As.Open(Gr.Nth(1n+k, xs)), 0n)) == False{} : Bool}, h: Wm.Read(k, two, b, e, List.length(&2, U32, xs), vs, bs)) -> Wm.Board(two, 1n+k, b, bw, e, xs, fc, As.Gives(xs, 1n+k), vs, bs, cs):
  match h:
    case Inl{+a}:
      +kn = Ld.knows(k, two, tn, b, e, vs, bs, r, bk, se, wh)
      Wm.nothing(two, 1n+k, b, bw, e, xs, fc, vs, bs, cs, Ld.bits(k, two, b, bw, vs, bs, r, Ot.board(vs, bs, 1n+k, two, b, bw, sl, r, Lo.own(vs, bs, two, 1n+k, b, e, kn), sb), a), sb, sh, mk)
    case Inr{Tuple{+ys, Tuple{+sy, Tuple{+ln, +br}}}}:
      +kn = Ld.knows(k, two, tn, b, e, vs, bs, r, bk, se, wh)
      saw(U32.is_eq(U32.and(bw, 29), 0), k, two, b, bw, e, xs, fc, vs, bs, cs, {==}, r, Ot.board(vs, bs, 1n+k, two, b, bw, sl, r, Lo.own(vs, bs, two, 1n+k, b, e, kn), sb), kn, len, l64, says, sb, sh, mk, fw, tk, (%Eo.equal(ys, xs, bs, two, b, e, sy, sh, ln) : Bt.Board.read(vs, _); br))
