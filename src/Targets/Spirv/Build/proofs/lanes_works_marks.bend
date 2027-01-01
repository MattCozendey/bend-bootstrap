# The boards and the marks of a lane that works
# =============================================
#
# What the first part of Work.start asks of the boards (Board of ./lanes_ended_pass.bend), from Boarded and the way of ./lanes_lane.bend: the lane did not read the boards, or its own one says nothing, and then it gives nothing away; or the boards give it
# no offer, and it marks the entries that others take. LEMMA board. xs: what the boards show, whether the lane reads them or not.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/takes_text.bend as X
import ./lanes_call_quiet.bend as Cq
import ./lanes_enter_offer.bend as Eo
import ./lanes_lane.bend as La
import ./lanes_lane_looks.bend as Lo
import ./lanes_lane_other.bend as Ot
import ./lanes_lane_vars.bend as Lv
import ./lanes_left_board.bend as Ld
import ./lanes_left_boards.bend as Lb
import ./lanes_works_board.bend as Wb
import ./lanes_works_way.bend as Wy

def Xs() -> Data:
  List<&2, U32>

# as Read of ./lanes_left_board.bend, but it says how many boards there are
def Read(+k: Nat, +two: Nat, +b: Bool, +e: U32, +n: Nat, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Gc.Alt({La.Is(La.Sees(1n+k), Gr.U(1n+k), Me.St{vs, bs}) == False{} : Bool}, Hp.Ex(Xs(), xs => Gc.And(Bt.Shown(xs, 0n, bs, two, b, e), Gc.And({List.length(&2, U32, xs) == n : Nat}, Bt.Board.read(vs, xs)))))

# gv: how many offers it gives, cs: the memory behind the marks
def Given(+two: Nat, +l: Nat, +b: Bool, +bw: U32, +e: U32, +xs: Xs(), +fc: Nat, +gv: Nat, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Gc.Alt(Gc.And({U32.and(bw, 29) == 0 : U32}, Gc.And({bs == cs : Mm.Buffers}, {0n == gv : Nat})), Gc.And(Gc.And(Gc.And(As.Yes(Nat.is_le(List.length(&2, U32, xs), 64n)), As.Yes(Nat.is_lt(l, 64n))), Gc.And(As.Yes(Nat.is_le(As.Open(Gr.Nth(l, xs)), 4n)), {As.Free(Gr.Nth(l, xs)) && Bool.not(Nat.is_eq(As.Open(Gr.Nth(l, xs)), 0n)) == False{} : Bool})),
    Gc.And(Gc.And(Gc.And(Bt.Slot.is(bs, two, l, 47n, e), Bt.Board.read(vs, xs)), Gc.And(Bt.Shown(xs, 0n, bs, two, b, e), {X.Goes(xs, l, 0) == False{} : Bool})), Gc.And({Bt.Marked(As.Gives(xs, l), fc, bs, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>}, {As.Gives(xs, l) == gv : Nat}))))

def Board(+two: Nat, +l: Nat, +b: Bool, +bw: U32, +e: U32, +xs: Xs(), +fc: Nat, +gv: Nat, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Gc.And(Bt.Slot.is(bs, two, l, Bt.Place(b, 0n), bw), Given(two, l, b, bw, e, xs, fc, gv, vs, bs, cs))

# Its own board says nothing
# --------------------------

def mute.if(q: Bool, +w: U32, +e: U32, +o: {As.Open(w) == 0n : Nat}, +eq: {U32.is_eq(U32.shrn(w, 16n), U32.and(e, 65535)) == q : Bool}) -> {As.Open(Bt.Counted(w, e)) == 0n : Nat}:
  match q:
    case True{}:
      %Equal.sym(U32, Bt.Counted(w, e), w, Wb.counted(True{}, w, e, eq)) : {As.Open(_) == 0n : Nat}
      o
    case False{}:
      %Equal.sym(U32, Bt.Counted(w, e), 0, Wb.counted(False{}, w, e, eq)) : {As.Open(_) == 0n : Nat}
      {==}

def mute.at(q: Bool, +xs: Xs(), +l: Nat, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +w: U32, +eq: {Nat.is_lt(l, List.length(&2, U32, xs)) == q : Bool}, +z: {U32.and(w, 29) == 0 : U32}, +sl: Bt.Slot.is(bs, two, l, Bt.Place(b, 0n), w), +sh: Bt.Shown(xs, 0n, bs, two, b, e)) -> {As.Open(Gr.Nth(l, xs)) == 0n : Nat}:
  match q:
    case True{}:
      +lt = {K.lt.le(l, List.length(&2, U32, xs), eq) : Gc.Le(1n+l, List.length(&2, U32, xs))}
      %Lb.at.one(bs, two, b, e, l, Bt.Counted(w, e), Gr.Nth(l, xs), (w, (sl, {==})), (%K.add.zero(l) : Lb.At(bs, two, b, e, _, Gr.Nth(l, xs)); Lb.nth(xs, l, 0n, bs, two, b, e, sh, lt))) : {As.Open(_) == 0n : Nat}
      mute.if(U32.is_eq(U32.shrn(w, 16n), U32.and(e, 65535)), w, e, K.p2.snd({As.Free(w) == False{} : Bool}, {As.Open(w) == 0n : Nat}, Cq.nothing(w, z)), {==})
    case False{}:
      %Equal.sym(U32, Gr.Nth(l, xs), 0, Lb.past(xs, l, eq)) : {As.Open(_) == 0n : Nat}
      {==}

def mute(+xs: Xs(), +l: Nat, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +w: U32, +z: {U32.and(w, 29) == 0 : U32}, +sl: Bt.Slot.is(bs, two, l, Bt.Place(b, 0n), w), +sh: Bt.Shown(xs, 0n, bs, two, b, e)) -> {As.Gives(xs, l) == 0n : Nat}:
  Wb.gives.none(xs, l, mute.at(Nat.is_lt(l, List.length(&2, U32, xs)), xs, l, bs, two, b, e, w, {==}, z, sl, sh))

def same(+n: Nat, +f: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, e: {n == 0n : Nat}, m: {Bt.Marked(n, f, bs, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>}) -> {bs == cs : Mm.Buffers}:
  K.some.inj(Mm.Buffers, bs, cs, (%e : {Bt.Marked(_, f, bs, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>}; m))

def nothing(+two: Nat, +l: Nat, +b: Bool, +bw: U32, +e: U32, +xs: Xs(), +fc: Nat, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +z: {U32.and(bw, 29) == 0 : U32}, +sl: Bt.Slot.is(bs, two, l, Bt.Place(b, 0n), bw), +sh: Bt.Shown(xs, 0n, bs, two, b, e), +mk: {Bt.Marked(As.Gives(xs, l), fc, bs, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>}) -> Board(two, l, b, bw, e, xs, fc, As.Gives(xs, l), vs, bs, cs):
  +g = {mute(xs, l, bs, two, b, e, bw, z, sl, sh) : {As.Gives(xs, l) == 0n : Nat}}
  (sl, Inl{(z, (same(As.Gives(xs, l), fc, bs, cs, two, l, g, mk), Equal.sym(Nat, As.Gives(xs, l), 0n, g)))})

# The lane read the boards
# ------------------------

def saw(z: Bool, +k: Nat, +two: Nat, +b: Bool, +bw: U32, +e: U32, +xs: Xs(), +fc: Nat, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ez: {U32.is_eq(U32.and(bw, 29), 0) == z : Bool}, +r: L.Room(vs), +hv: {V.Num(Ld.Exp(), Gr.U(1n+k), vs, bs) == Some{bw} : Maybe<&2, U32>}, +kn: Bt.Knows(vs, bs, two, 1n+k, b, e), +len: Gc.Le(List.length(&2, U32, xs), 64n), +l64: Gc.Le(2n+k, 64n), +says: Wy.Says(Gr.U(1n+k), Me.St{vs, bs}), +sl: Bt.Slot.is(bs, two, 1n+k, Bt.Place(b, 0n), bw), +sh: Bt.Shown(xs, 0n, bs, two, b, e),
    +mk: {Bt.Marked(As.Gives(xs, 1n+k), fc, bs, two, 1n+k) == Some{cs} : Maybe<&2, Mm.Buffers>}, +fw: Gc.Le(As.Open(Gr.Nth(1n+k, xs)), 4n), +tk: {As.Free(Gr.Nth(1n+k, xs)) && Bool.not(Nat.is_eq(As.Open(Gr.Nth(1n+k, xs)), 0n)) == False{} : Bool}, +br: Bt.Board.read(vs, xs)) -> Board(two, 1n+k, b, bw, e, xs, fc, As.Gives(xs, 1n+k), vs, bs, cs):
  match z:
    case True{}:
      nothing(two, 1n+k, b, bw, e, xs, fc, vs, bs, cs, No.eq.of(U32.and(bw, 29), 0, ez), sl, sh, mk)
    case False{}:
      +lt = {K.le.lt(1n+k, 64n, l64) : {Nat.is_lt(1n+k, 64n) == True{} : Bool}}
      (sl, Inr{(((len, lt), (fw, tk)), (((Ld.s47(k, two, b, e, vs, bs, kn), br), (sh, Wy.quiet(1n+k, vs, bs, xs, two, b, e, bw, r, len, lt, kn, br, hv, Ld.ne.zero(U32.and(bw, 29), ez), says))), (mk, {==})))})

# LEMMA
def board(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +bw: U32, +e: U32, +xs: Xs(), +fc: Nat, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +sl: Se.Small(1n+k), +r: L.Room(vs), +wh: L.Has.all(Lv.Where(1n+k, two, tn), vs), +bk: Bt.Vars.has(vs, G.Bank(), Me.Bit(b)), +sb: Bt.Slot.is(bs, two, 1n+k, Bt.Place(b, 0n), bw), +se: Bt.Slot.is(bs, two, 1n+k, 47n, e), +len: Gc.Le(List.length(&2, U32, xs), 64n), +l64: Gc.Le(2n+k, 64n), +says: Wy.Says(Gr.U(1n+k), Me.St{vs, bs}),
    +sh: Bt.Shown(xs, 0n, bs, two, b, e), +mk: {Bt.Marked(As.Gives(xs, 1n+k), fc, bs, two, 1n+k) == Some{cs} : Maybe<&2, Mm.Buffers>}, +fw: Gc.Le(As.Open(Gr.Nth(1n+k, xs)), 4n), +tk: {As.Free(Gr.Nth(1n+k, xs)) && Bool.not(Nat.is_eq(As.Open(Gr.Nth(1n+k, xs)), 0n)) == False{} : Bool}, h: Read(k, two, b, e, List.length(&2, U32, xs), vs, bs)) -> Board(two, 1n+k, b, bw, e, xs, fc, As.Gives(xs, 1n+k), vs, bs, cs):
  match h:
    case Inl{+a}:
      +kn = Ld.knows(k, two, tn, b, e, vs, bs, r, bk, se, wh)
      nothing(two, 1n+k, b, bw, e, xs, fc, vs, bs, cs, Ld.bits(k, two, b, bw, vs, bs, r, Ot.board(vs, bs, 1n+k, two, b, bw, sl, r, Lo.own(vs, bs, two, 1n+k, b, e, kn), sb), a), sb, sh, mk)
    case Inr{Tuple{+ys, Tuple{+sy, Tuple{+ln, +br}}}}:
      +kn = Ld.knows(k, two, tn, b, e, vs, bs, r, bk, se, wh)
      saw(U32.is_eq(U32.and(bw, 29), 0), k, two, b, bw, e, xs, fc, vs, bs, cs, {==}, r, Ot.board(vs, bs, 1n+k, two, b, bw, sl, r, Lo.own(vs, bs, two, 1n+k, b, e, kn), sb), kn, len, l64, says, sb, sh, mk, fw, tk, (%Eo.equal(ys, xs, bs, two, b, e, sy, sh, ln) : Bt.Board.read(vs, _); br))
