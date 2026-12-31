import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/still.bend as St
import ./lanes_enter_way.bend as Ew
import ./lanes_kept_same.bend as Ks
import ./lanes_lane.bend as La
import ./lanes_lane_looks.bend as Lo
import ./lanes_lane_other.bend as Ot
import ./lanes_lane_vars.bend as Lv
import ./lanes_left_boards.bend as Lb
import ./lanes_left_moves.bend as Lm
import ./lanes_left_pass.bend as Lp
import ./lanes_left_way.bend as Lw
import ./lanes_now.bend as N
import ./lanes_state.bend as S

# The boards give nothing to a lane that leaves
# =============================================
#
# From Boarded and the way of ./lanes_lane.bend to Board of ./lanes_left_pass.bend: the lane did not read the boards, or its own one says nothing now, or the boards give it no offer, and it shows none itself.

def Xs() -> Data:
  List<&2, U32>

def Exp() -> Sh.Exp:
  G.Board(G.V(G.Me()), G.K(0))

# As in Boarded. e: the epoch, and b the bank that is read
def Read(+k: Nat, +two: Nat, +b: Bool, +e: U32, +vs: Xs(), +bs: Mm.Buffers, +w0: Nat) -> Data:
  Gc.Alt({La.Is(La.Sees(1n+k), Gr.U(1n+k), Me.St{vs, bs}) == False{} : Bool}, Hp.Ex(Xs(), xs => Gc.And(Bt.Shown(xs, 0n, bs, two, b, e), Gc.And(Gc.Le(List.length(&2, U32, xs), w0), Bt.Board.read(vs, xs)))))

def Some.board(+k: Nat, +two: Nat, +b: Bool, +bw: U32, +e: U32, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Hp.Ex(Xs(), xs => Lp.Board(two, 1n+k, b, bw, e, xs, vs, bs))

def not.no(q: Bool, h: {Bool.not(q) == False{} : Bool}) -> {q == True{} : Bool}:
  match q:
    case True{}:
      {==}
    case False{}:
      K.ft({False{} == True{} : Bool}, h)

def bits(+k: Nat, +two: Nat, +b: Bool, +bw: U32, +vs: Xs(), +bs: Mm.Buffers, +r: L.Room(vs), +hv: {V.Num(Exp(), Gr.U(1n+k), vs, bs) == Some{bw} : Maybe<&2, U32>}, h: {La.Is(La.Sees(1n+k), Gr.U(1n+k), Me.St{vs, bs}) == False{} : Bool}) -> {U32.and(bw, 29) == 0 : U32}:
  +n = Gr.U(1n+k)
  +a = {(%Ew.value(La.Sees(1n+k), n, vs, bs, U32.and(bw, 29), r, St.two(Sh.Bin.and{}, Exp(), G.K(29), n, vs, bs, bw, 29, hv, {==})) : {U32.is_ne(_, 0) == False{} : Bool}; h) : {U32.is_ne(U32.and(bw, 29), 0) == False{} : Bool}}
  No.eq.of(U32.and(bw, 29), 0, not.no(U32.is_eq(U32.and(bw, 29), 0), a))

def knows(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +e: U32, +vs: Xs(), +bs: Mm.Buffers, +r: L.Room(vs), +bk: Bt.Vars.has(vs, G.Bank(), Me.Bit(b)), +s47: Bt.Slot.is(bs, two, 1n+k, 47n, e), w: L.Has.all(Lv.Where(1n+k, two, tn), vs)) -> Bt.Knows(vs, bs, two, 1n+k, b, e):
  match w:
    case Tuple{+w1, Tuple{+w2, Tuple{+w3, Tuple{+w4, Tuple{+w5, Tuple{+w6, _}}}}}}:
      (r, (w1, (w2, (w5, (w4, (bk, s47))))))

def ne.zero(+x: U32, +h: {U32.is_eq(x, 0) == False{} : Bool}) -> {U32.is_ne(x, 0) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(x, 0), False{}, h) : {Bool.not(_) == True{} : Bool}
  {==}

def s47(+k: Nat, +two: Nat, +b: Bool, +e: U32, +vs: Xs(), +bs: Mm.Buffers, h: Bt.Knows(vs, bs, two, 1n+k, b, e)) -> Bt.Slot.is(bs, two, 1n+k, 47n, e):
  (_, (_, (_, (_, (_, (_, a)))))) = h
  a

def saw(z: Bool, +k: Nat, +two: Nat, +b: Bool, +bw: U32, +e: U32, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs(), +w0: Nat, +ez: {U32.is_eq(U32.and(bw, 29), 0) == z : Bool}, +r: L.Room(vs), +hw: Bt.Slot.is(bs, two, 1n+k, Bt.Place(b, 0n), bw), +hv: {V.Num(Exp(), Gr.U(1n+k), vs, bs) == Some{bw} : Maybe<&2, U32>}, +kn: Bt.Knows(vs, bs, two, 1n+k, b, e), +l64: Gc.Le(2n+k, 64n), +n64: Gc.Le(w0, 64n), +says: Lw.Says(Gr.U(1n+k), Me.St{vs, bs}),
    +sh: Bt.Shown(xs, 0n, bs, two, b, e), +ln: Gc.Le(List.length(&2, U32, xs), w0), +br: Bt.Board.read(vs, xs), +op: {As.Open(Gr.Nth(1n+k, xs)) == 0n : Nat}) -> Some.board(k, two, b, bw, e, vs, bs):
  match z:
    case True{}:
      (Nil{}, (hw, Inl{No.eq.of(U32.and(bw, 29), 0, ez)}))
    case False{}:
      +len = {K.le.trans(List.length(&2, U32, xs), w0, 64n, ln, n64) : Gc.Le(List.length(&2, U32, xs), 64n)}
      +lt = {K.le.lt(1n+k, 64n, l64) : {Nat.is_lt(1n+k, 64n) == True{} : Bool}}
      (xs, (hw, Inr{((len, lt), ((s47(k, two, b, e, vs, bs, kn), br), (sh, (Lw.quiet(1n+k, vs, bs, xs, two, b, e, bw, r, len, lt, kn, br, hv, ne.zero(U32.and(bw, 29), ez), says), op))))}))

# LEMMA. cs: the memory of which the state speaks (Same); ts: the tasks when the boards were written
def board(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +bw: U32, +e: U32, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +w0: Nat, +ts: List<&2, S.Task>, +sm: Sw.Small(two), +sl: Se.Small(1n+k), +r: L.Room(vs), +wh: L.Has.all(Lv.Where(1n+k, two, tn), vs), +bk: Bt.Vars.has(vs, G.Bank(), Me.Bit(b)), +sb: Bt.Slot.is(bs, two, 1n+k, Bt.Place(b, 0n), bw), +se: Bt.Slot.is(bs, two, 1n+k, 47n, e),
    +l64: Gc.Le(2n+k, 64n), +n64: Gc.Le(w0, 64n), +says: Lw.Says(Gr.U(1n+k), Me.St{vs, bs}), +ks: Ks.Same(cs, bs), +bo: N.Boards.now(w0, cs, two, Me.Bit(b), e, ts), +no: {S.Tasks.offers(ts, 1n+k) == Nil{} : List<&2, Nat>}, h: Read(k, two, b, e, vs, bs, w0)) -> Some.board(k, two, b, bw, e, vs, bs):
  match h:
    case Inl{+a}:
      +kn = knows(k, two, tn, b, e, vs, bs, r, bk, se, wh)
      (Nil{}, (sb, Inl{bits(k, two, b, bw, vs, bs, r, Ot.board(vs, bs, 1n+k, two, b, bw, sl, r, Lo.own(vs, bs, two, 1n+k, b, e, kn), sb), a)}))
    case Inr{Tuple{+xs, Tuple{+sh, Tuple{+ln, +br}}}}:
      +kn = knows(k, two, tn, b, e, vs, bs, r, bk, se, wh)
      saw(U32.is_eq(U32.and(bw, 29), 0), k, two, b, bw, e, vs, bs, xs, w0, {==}, r, sb, Ot.board(vs, bs, 1n+k, two, b, bw, sl, r, Lo.own(vs, bs, two, 1n+k, b, e, kn), sb), kn, l64, n64, says, sh, ln, br,
        Lb.open(xs, 1n+k, w0, cs, two, b, e, ts, sm, ln, bo, no, Lm.shown(xs, 0n, two, b, e, cs, bs, ks, sh)))
