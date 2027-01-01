# What the boards say to the first lane away
# ==========================================
#
# xs is what the lane reads at the start of its pass, in the bytes of bs. The state speaks of us, after the lane saved its entries: of the same words. So the deal is that of xs (Taker.now), no board offers more than it can, and a
# lane without a task offers nothing.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_away_few.bend as Ae
import ./lanes_away_front.bend as Af
import ./lanes_away_opened.bend as Ao
import ./lanes_away_words.bend as Aw
import ./lanes_boards.bend as Bs
import ./lanes_enter_offer.bend as Eo
import ./lanes_first_writes.bend as Fa
import ./lanes_grow_state.bend as Gs
import ./lanes_left_boards.bend as Lb
import ./lanes_now.bend as N
import ./lanes_open.bend as Op
import ./lanes_state.bend as S

def Xs() -> Data:
  List<&2, U32>

def Ts() -> Data:
  List<&2, S.Task>

def len(+xs: Xs(), +w: Nat, +w0: Nat, +ln: {List.length(&2, U32, xs) == Nat.min(w, w0) : Nat}, +hw: Gc.Le(w, 64n)) -> Gc.And(Gc.Le(List.length(&2, U32, xs), 64n), Gc.Le(List.length(&2, U32, xs), w0)):
  (%Equal.sym(Nat, List.length(&2, U32, xs), Nat.min(w, w0), ln) : Gc.And(Gc.Le(_, 64n), Gc.Le(_, w0))
    (Gs.min.low(w, w0, hw), Op.min.r(w, w0)))

# LEMMA. The same boards, in us
def shown(+xs: Xs(), +two: Nat, +r: U32, +e: U32, +bs: Mm.Buffers, +us: Mm.Buffers, +sm: Sw.Small(two), +f: Fa.Fit(two), +wr: Aw.Wrote(two, bs, us), +hl: Gc.Le(List.length(&2, U32, xs), 64n), +h: N.Shows(xs, bs, two, N.Other(r), e)) -> N.Shows(xs, us, two, N.Other(r), e):
  Af.shown(xs, 0n, two, Ao.Reads(r), e, bs, us, sm, f, wr, (%Equal.sym(Nat, Nat.add(List.length(&2, U32, xs), 0n), List.length(&2, U32, xs), K.add.zero(List.length(&2, U32, xs))) : Gc.Le(_, 64n); hl), h)

def first(w: Nat, +t: N.Turn, +cs: S.Cells, +us: Mm.Buffers, +xs: Xs(), +ts: Ts(), +h1: Gc.Le(1n, w), h: N.Takers.now(Nat.sub(w, 0n), 0n, t, 0n, cs, us, xs, ts)) -> N.Taker.now(t, 0n, cs, us, xs, ts, 0n):
  match w h:
    case 0n h:
      K.ff(N.Taker.now(t, 0n, cs, us, xs, ts, 0n), h1)
    case 1n+(+p) Tuple{+a, _}:
      a

# LEMMA. The first lane in the deal
def taker(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +xs: Xs(), +cs: S.Cells, +us: Mm.Buffers, +ts: Ts(), +h1: Gc.Le(1n, w), +ln: {List.length(&2, U32, xs) == Nat.min(w, w0) : Nat}, +sh: N.Shows(xs, us, N.Prog.two(g), N.Other(r), e), h: N.Deal.now(N.Turn{g, q, s, r, e, w}, 0n, w0, ts, cs, us)) -> N.Taker.now(N.Turn{g, q, s, r, e, w}, 0n, cs, us, xs, ts, 0n):
  match h:
    case (+ys, (+sy, (+ny, +tk))):
      %Eo.equal(ys, xs, us, N.Prog.two(g), Ao.Reads(r), e, sy, sh, Equal.trans(Nat, List.length(&2, U32, ys), Nat.min(w, w0), List.length(&2, U32, xs), ny, Equal.sym(Nat, List.length(&2, U32, xs), Nat.min(w, w0), ln))) : N.Taker.now(N.Turn{g, q, s, r, e, w}, 0n, cs, us, _, ts, 0n)
      first(w, N.Turn{g, q, s, r, e, w}, cs, us, ys, ts, h1, tk)

def same(w: Nat, +ts0: Ts(), +ts: Ts(), +h1: Gc.Le(1n, w), h: N.Offers.same(Nat.sub(w, 0n), 0n, ts0, ts)) -> {S.Tasks.offers(ts0, 0n) == S.Tasks.offers(ts, 0n) : List<&2, Nat>}:
  match w h:
    case 0n h:
      K.ff({S.Tasks.offers(ts0, 0n) == S.Tasks.offers(ts, 0n) : List<&2, Nat>}, h1)
    case 1n+(+p) Tuple{+a, _}:
      a

# LEMMA. It has no task: it offers nothing
def none(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +xs: Xs(), +us: Mm.Buffers, +ts: Ts(), +sm: Sw.Small(N.Prog.two(g)), +h1: Gc.Le(1n, w), +le: Gc.Le(List.length(&2, U32, xs), w0), +eb: {N.Other(r) == Me.Bit(Ao.Reads(r)) : U32}, +sh: N.Shows(xs, us, N.Prog.two(g), N.Other(r), e), +no: {S.Nats.has(S.Tasks.lanes(ts), 0n) == False{} : Bool}, h: N.Read.now(N.Turn{g, q, s, r, e, w}, 0n, w0, ts, us)) -> {As.Open(Gr.Nth(0n, xs)) == 0n : Nat}:
  match h:
    case Tuple{_, Tuple{_, Tuple{+ts0, Tuple{+bo, +sa}}}}:
      Lb.open(xs, 0n, w0, us, N.Prog.two(g), Ao.Reads(r), e, ts0, sm, le, (%eb : N.Boards.now(w0, us, N.Prog.two(g), _, e, ts0); bo),
        Equal.trans(List<&2, Nat>, S.Tasks.offers(ts0, 0n), S.Tasks.offers(ts, 0n), Nil{}, same(w, ts0, ts, h1, sa), Bs.offers.none(ts, 0n, no)), sh)

# LEMMA. Of a lane
def few(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +xs: Xs(), +us: Mm.Buffers, +ts: Ts(), +l: Nat, +sm: Sw.Small(N.Prog.two(g)), +le: Gc.Le(List.length(&2, U32, xs), w0), +eb: {N.Other(r) == Me.Bit(Ao.Reads(r)) : U32}, +sh: N.Shows(xs, us, N.Prog.two(g), N.Other(r), e), h: N.Read.now(N.Turn{g, q, s, r, e, w}, 0n, w0, ts, us)) -> Bs.Few(Gr.Nth(l, xs)):
  match h:
    case Tuple{_, Tuple{_, Tuple{+ts0, Tuple{+bo, +sa}}}}:
      Ae.few(xs, l, w0, us, N.Prog.two(g), Ao.Reads(r), e, ts0, sm, le, (%eb : N.Boards.now(w0, us, N.Prog.two(g), _, e, ts0); bo), sh)
