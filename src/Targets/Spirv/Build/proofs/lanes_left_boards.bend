import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/assign.bend as A
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boards.bend as Bs

# A lane without open offers shows none
# =====================================
#
# The boards that a lane read say of the lane l what the state says of its board (N.Boards.now): when the tasks give it no open offer, its word has the number 0 of offers.

def Xs() -> Data:
  List<&2, U32>

# the word of the lane l, as Bt.Shown says it
def At(+bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +l: Nat, +x: U32) -> Data:
  Sigma<&2, &2, U32, w => K.P2(Bt.Slot.is(bs, two, l, Bt.Place(b, 0n), w), {x == Bt.Counted(w, e) : U32})>

def at.one(+bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +l: Nat, +x: U32, +y: U32, h: At(bs, two, b, e, l, x), g: At(bs, two, b, e, l, y)) -> {x == y : U32}:
  (+v, (+a, +p)) = h
  (+w, (+c, +q)) = g
  +s = {K.some.inj(U32, v, w, Equal.trans(Maybe<&2, U32>, Some{v}, Bt.Slot(bs, two, l, Bt.Place(b, 0n)), Some{w}, Equal.sym(Maybe<&2, U32>, Bt.Slot(bs, two, l, Bt.Place(b, 0n)), Some{v}, a), c)) : {v == w : U32}}
  Equal.trans(U32, x, Bt.Counted(v, e), y, p, (%Equal.sym(U32, v, w, s) : {Bt.Counted(_, e) == y : U32}; Equal.sym(U32, y, Bt.Counted(w, e), q)))

# the word i of the list is that of the lane i + l
def nth(xs: Xs(), i: Nat, +l: Nat, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, h: Bt.Shown(xs, l, bs, two, b, e), lt: Gc.Le(1n+i, List.length(&2, U32, xs))) -> At(bs, two, b, e, Nat.add(i, l), Gr.Nth(i, xs)):
  match xs i h:
    case Nil{} +i _:
      K.ff(At(bs, two, b, e, Nat.add(i, l), Gr.Nth(i, Nil{})), lt)
    case Con{+x, +rest} 0n Tuple{a, _}:
      a
    case Con{+x, +rest} 1n+(+i) Tuple{_, more}:
      %K.add.succ(i, l) : At(bs, two, b, e, _, Gr.Nth(i, rest))
      nth(rest, i, 1n+l, bs, two, b, e, more, lt)

# its board has none
def none(+x: U32, +e: U32, +ts: List<&2, S.Task>, +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +no: {S.Tasks.offers(ts, l) == Nil{} : List<&2, Nat>}, h: Bs.Seen(x, e, ts, bs, two, l, b)) -> {A.Open(x) == 0n : Nat}:
  match h:
    case Inl{+z}:
      %Equal.sym(U32, x, 0, z) : {A.Open(_) == 0n : Nat}
      {==}
    case Inr{Tuple{S.Board{+free, +ids, +full, +pages}, Tuple{_, Tuple{Tuple{Tuple{_, Tuple{+ys, +eq}}, _}, Tuple{_, Tuple{+ho, _}}}}}}:
      Equal.trans(Nat, A.Open(x), List.length(&2, Nat, ids), 0n, ho, Bs.start.none(ids, ys, (%no : {_ == List.append(&2, Nat, ids, ys) : List<&2, Nat>}; eq)))

def there(+x: U32, +e: U32, +ts: List<&2, S.Task>, +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +no: {S.Tasks.offers(ts, l) == Nil{} : List<&2, Nat>}, +h: At(bs, two, b, e, l, x), g: Bs.Lane(l, e, ts, bs, two, b)) -> {A.Open(x) == 0n : Nat}:
  match g:
    case Tuple{+y, Tuple{+a, +s}}:
      %at.one(bs, two, b, e, l, y, x, a, h) : {A.Open(_) == 0n : Nat}
      none(y, e, ts, bs, two, l, b, no, s)

# behind the end of the list
def past(xs: Xs(), l: Nat, h: {Nat.is_lt(l, List.length(&2, U32, xs)) == False{} : Bool}) -> {Gr.Nth(l, xs) == 0 : U32}:
  match xs l h:
    case Nil{} +l _:
      A.nth.nil(l)
    case Con{+x, +rest} 0n h:
      K.ft({x == 0 : U32}, h)
    case Con{+x, +rest} 1n+(+l) h:
      past(rest, l, h)

def open.if(q: Bool, +xs: Xs(), +l: Nat, +w0: Nat, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +ts: List<&2, S.Task>, +eq: {Nat.is_lt(l, List.length(&2, U32, xs)) == q : Bool}, +f: Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +le: Gc.Le(List.length(&2, U32, xs), w0), +bo: N.Boards.now(w0, bs, two, Me.Bit(b), e, ts), +no: {S.Tasks.offers(ts, l) == Nil{} : List<&2, Nat>}, +sh: Bt.Shown(xs, 0n, bs, two, b, e)) -> {A.Open(Gr.Nth(l, xs)) == 0n : Nat}:
  match q:
    case True{}:
      +lt = {K.lt.le(l, List.length(&2, U32, xs), eq) : Gc.Le(1n+l, List.length(&2, U32, xs))}
      there(Gr.Nth(l, xs), e, ts, bs, two, l, b, no, (%K.add.zero(l) : At(bs, two, b, e, _, Gr.Nth(l, xs)); nth(xs, l, 0n, bs, two, b, e, sh, lt)), Bs.lane(l, e, ts, bs, two, b, f, Bs.at(w0, l, bs, two, Me.Bit(b), e, ts, bo, K.le.trans(1n+l, List.length(&2, U32, xs), w0, lt, le))))
    case False{}:
      %Equal.sym(U32, Gr.Nth(l, xs), 0, past(xs, l, eq)) : {A.Open(_) == 0n : Nat}
      {==}

# LEMMA
def open(+xs: Xs(), +l: Nat, +w0: Nat, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +ts: List<&2, S.Task>, sm: Sw.Small(two), +le: Gc.Le(List.length(&2, U32, xs), w0), +bo: N.Boards.now(w0, bs, two, Me.Bit(b), e, ts), +no: {S.Tasks.offers(ts, l) == Nil{} : List<&2, Nat>}, +sh: Bt.Shown(xs, 0n, bs, two, b, e)) -> {A.Open(Gr.Nth(l, xs)) == 0n : Nat}:
  match sm:
    case Tuple{+f, _}:
      open.if(Nat.is_lt(l, List.length(&2, U32, xs)), xs, l, w0, bs, two, b, e, ts, {==}, f, le, bo, no, sh)
