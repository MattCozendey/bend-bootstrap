# What the own word of a lane says among the boards
# =================================================
#
# At most four offers, and none when the lane is free: for any lane, also when the list ends before it. From the boards that the last dispatch wrote (Boards.now of ./lanes_now.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_boards.bend as Bs
import ./lanes_left_boards.bend as Lb
import ./lanes_now.bend as N
import ./lanes_state.bend as S

def Xs() -> Data:
  List<&2, U32>

def there(+x: U32, +e: U32, +ts: List<&2, S.Task>, +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +h: Lb.At(bs, two, b, e, l, x), g: Bs.Lane(l, e, ts, bs, two, b)) -> Bs.Few(x):
  match g:
    case Tuple{+y, Tuple{+a, +s}}:
      %Lb.at.one(bs, two, b, e, l, y, x, a, h) : Bs.Few(_)
      Bs.few(y, e, ts, bs, two, l, b, s)

def few.if(q: Bool, +xs: Xs(), +l: Nat, +w0: Nat, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +ts: List<&2, S.Task>, +eq: {Nat.is_lt(l, List.length(&2, U32, xs)) == q : Bool}, +f: Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +le: Gc.Le(List.length(&2, U32, xs), w0), +bo: N.Boards.now(w0, bs, two, Me.Bit(b), e, ts), +sh: Bt.Shown(xs, 0n, bs, two, b, e)) -> Bs.Few(Gr.Nth(l, xs)):
  match q:
    case True{}:
      +lt = {K.lt.le(l, List.length(&2, U32, xs), eq) : Gc.Le(1n+l, List.length(&2, U32, xs))}
      there(Gr.Nth(l, xs), e, ts, bs, two, l, b, (%K.add.zero(l) : Lb.At(bs, two, b, e, _, Gr.Nth(l, xs)); Lb.nth(xs, l, 0n, bs, two, b, e, sh, lt)), Bs.lane(l, e, ts, bs, two, b, f, Bs.at(w0, l, bs, two, Me.Bit(b), e, ts, bo, K.le.trans(1n+l, List.length(&2, U32, xs), w0, lt, le))))
    case False{}:
      %Equal.sym(U32, Gr.Nth(l, xs), 0, Lb.past(xs, l, eq)) : Bs.Few(_)
      ({==}, {==})

# LEMMA
def few(+xs: Xs(), +l: Nat, +w0: Nat, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +ts: List<&2, S.Task>, sm: Sw.Small(two), +le: Gc.Le(List.length(&2, U32, xs), w0), +bo: N.Boards.now(w0, bs, two, Me.Bit(b), e, ts), +sh: Bt.Shown(xs, 0n, bs, two, b, e)) -> Bs.Few(Gr.Nth(l, xs)):
  match sm:
    case (+f, _):
      few.if(Nat.is_lt(l, List.length(&2, U32, xs)), xs, l, w0, bs, two, b, e, ts, {==}, f, le, bo, sh)
