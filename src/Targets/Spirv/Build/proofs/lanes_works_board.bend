# What the boards say of a lane that works
# ========================================
#
# The lane shows open offers of its own. The word that it read of its own board is that of the state (./lanes_boards.bend): it has 4 offers at the most and no more than the task has, and when it has one the lane is not free. So the lane gives some of its
# entries away, and the marks for them can be written. LEMMAS few, taken, less, rows, marks.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/assign.bend as A
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/writes.bend as W
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boards.bend as Bs
import ./lanes_call_quiet.bend as Cq
import ./lanes_idle_says.bend as Is
import ./lanes_left_boards.bend as Lb
import ./lanes_like_host.bend as Lk
import ./lanes_lined.bend as Le
import ./lanes_open.bend as O
import ./lanes_reads.bend as R
import ./lanes_taken.bend as T

def Xs() -> Data:
  List<&2, U32>

def Nats() -> Data:
  List<&2, Nat>

# The word of the lane
# --------------------

def seen.at(+xs: Xs(), +l: Nat, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +ts: List<&2, S.Task>, +h: Lb.At(bs, two, b, e, l, Gr.Nth(l, xs)), g: Bs.Lane(l, e, ts, bs, two, b)) -> Bs.Seen(Gr.Nth(l, xs), e, ts, bs, two, l, b):
  match g:
    case Tuple{+y, Tuple{+a, +s}}:
      %Lb.at.one(bs, two, b, e, l, y, Gr.Nth(l, xs), a, h) : Bs.Seen(_, e, ts, bs, two, l, b)
      s

def seen.if(q: Bool, +xs: Xs(), +l: Nat, +w0: Nat, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +ts: List<&2, S.Task>, +eq: {Nat.is_lt(l, List.length(&2, U32, xs)) == q : Bool}, +f: Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +le: Gc.Le(List.length(&2, U32, xs), w0), +bo: N.Boards.now(w0, bs, two, Me.Bit(b), e, ts), +sh: Bt.Shown(xs, 0n, bs, two, b, e)) -> Bs.Seen(Gr.Nth(l, xs), e, ts, bs, two, l, b):
  match q:
    case True{}:
      +lt = {K.lt.le(l, List.length(&2, U32, xs), eq) : Gc.Le(1n+l, List.length(&2, U32, xs))}
      seen.at(xs, l, bs, two, b, e, ts, (%K.add.zero(l) : Lb.At(bs, two, b, e, _, Gr.Nth(l, xs)); Lb.nth(xs, l, 0n, bs, two, b, e, sh, lt)), Bs.lane(l, e, ts, bs, two, b, f, Bs.at(w0, l, bs, two, Me.Bit(b), e, ts, bo, K.le.trans(1n+l, List.length(&2, U32, xs), w0, lt, le))))
    case False{}:
      Inl{Lb.past(xs, l, eq)}

# LEMMA. ts: the tasks when the boards were written
def seen(+xs: Xs(), +l: Nat, +w0: Nat, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +ts: List<&2, S.Task>, sm: Sw.Small(two), +le: Gc.Le(List.length(&2, U32, xs), w0), +bo: N.Boards.now(w0, bs, two, Me.Bit(b), e, ts), +sh: Bt.Shown(xs, 0n, bs, two, b, e)) -> Bs.Seen(Gr.Nth(l, xs), e, ts, bs, two, l, b):
  match sm:
    case Tuple{+f, _}:
      seen.if(Nat.is_lt(l, List.length(&2, U32, xs)), xs, l, w0, bs, two, b, e, ts, {==}, f, le, bo, sh)

# LEMMA
def few(+x: U32, +e: U32, +ts: List<&2, S.Task>, +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, h: Bs.Seen(x, e, ts, bs, two, l, b)) -> Gc.Le(A.Open(x), 4n):
  K.p2.fst(Gc.Le(A.Open(x), 4n), Unit, O.fews([x], l, e, ts, bs, two, b, (h, Unit{})))

def taken.if(q: Bool, +x: U32, +e: U32, +ts: List<&2, S.Task>, +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +h: Bs.Seen(x, e, ts, bs, two, l, b), +eq: {A.Free(x) == q : Bool}) -> {q && Bool.not(Nat.is_eq(A.Open(x), 0n)) == False{} : Bool}:
  match q:
    case False{}:
      {==}
    case True{}:
      +o = {Lb.none(x, e, ts, bs, two, l, b, Bs.offers.none(ts, l, T.free.none(x, e, ts, bs, two, l, b, h, eq)), h) : {A.Open(x) == 0n : Nat}}
      %Equal.sym(Nat, A.Open(x), 0n, o) : {Bool.not(Nat.is_eq(_, 0n)) == False{} : Bool}
      {==}

# LEMMA
def taken(+x: U32, +e: U32, +ts: List<&2, S.Task>, +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +h: Bs.Seen(x, e, ts, bs, two, l, b)) -> {A.Free(x) && Bool.not(Nat.is_eq(A.Open(x), 0n)) == False{} : Bool}:
  taken.if(A.Free(x), x, e, ts, bs, two, l, b, h, {==})

def start.len(ids: Nats(), +ys: Nats()) -> Gc.Le(List.length(&2, Nat, ids), List.length(&2, Nat, List.append(&2, Nat, ids, ys))):
  match ids:
    case Nil{}:
      K.le.of_zero(List.length(&2, Nat, ys))
    case Con{_, +rest}:
      start.len(rest, ys)

def less.of(+x: U32, +e: U32, +ts: List<&2, S.Task>, +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, h: Bs.Seen(x, e, ts, bs, two, l, b)) -> Gc.Le(A.Open(x), List.length(&2, Nat, S.Tasks.offers(ts, l))):
  match h:
    case Inl{+z}:
      %Equal.sym(U32, x, 0, z) : Gc.Le(A.Open(_), List.length(&2, Nat, S.Tasks.offers(ts, l)))
      K.le.of_zero(List.length(&2, Nat, S.Tasks.offers(ts, l)))
    case Inr{Tuple{S.Board{+free, +ids, +full, +pages}, Tuple{_, Tuple{Tuple{Tuple{_, Tuple{+ys, +eq}}, _}, Tuple{_, Tuple{+ho, _}}}}}}:
      %Equal.sym(Nat, A.Open(x), List.length(&2, Nat, ids), ho) : Gc.Le(_, List.length(&2, Nat, S.Tasks.offers(ts, l)))
      %Equal.sym(Nats(), S.Tasks.offers(ts, l), List.append(&2, Nat, ids, ys), eq) : Gc.Le(List.length(&2, Nat, ids), List.length(&2, Nat, _))
      start.len(ids, ys)

# LEMMA. It gives no more offers than the task has
def less(+xs: Xs(), +e: U32, +ts: List<&2, S.Task>, +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, h: Bs.Seen(Gr.Nth(l, xs), e, ts, bs, two, l, b)) -> Gc.Le(A.Gives(xs, l), List.length(&2, Nat, S.Tasks.offers(ts, l))):
  K.le.trans(A.Gives(xs, l), A.Open(Gr.Nth(l, xs)), List.length(&2, Nat, S.Tasks.offers(ts, l)), O.min.l(A.Open(Gr.Nth(l, xs)), Nat.sub(A.Frees(xs), A.Opens(A.First(l, xs)))), less.of(Gr.Nth(l, xs), e, ts, bs, two, l, b, h))

# The entries that it shows
# -------------------------

# fewer of them, as another view of the same slice says it
def link(+bs: Mm.Buffers, +two: Nat, +l: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +i: Nat, +x: U32, +f: Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +hi: Li.Le(1n+i, 128n), +vw: S.View.of(bs, l, two, v), +uw: S.View.of(bs, l, two, u), h: S.Link.is(v, two, Gr.U(i), x)) -> S.Link.is(u, two, Gr.U(i), x):
  Sw.slot.link(bs, l, two, u, i, x, f, hi, uw, Sw.link.slot(bs, l, two, v, i, x, f, vw, h))

def double.le(a: Nat, b: Nat, h: Gc.Le(a, b)) -> Gc.Le(Nat.double(a), Nat.double(b)):
  match a b h:
    case 0n +b _:
      K.le.of_zero(Nat.double(b))
    case 1n+_ 0n h:
      K.ff(Gc.Le(Nat.double(a), Nat.double(0n)), h)
    case 1n+(+p) 1n+(+q) h:
      double.le(p, q, h)

def rec.low(+n: Nat, +h: Gc.Le(1n+n, 8n)) -> Li.Le(1n+Nat.add(64n, Nat.double(n)), 128n):
  K.le.trans(1n+Nat.double(n), Nat.double(1n+n), 64n, K.le.right(1n, 1n+Nat.double(n)), K.le.trans(Nat.double(1n+n), 16n, 64n, double.le(1n+n, 8n, h), {==}))

def rec.more(+n: Nat, +h: Gc.Le(1n+n, 8n)) -> Li.Le(1n+Nat.add(65n, Nat.double(n)), 128n):
  K.le.trans(Nat.double(1n+n), 16n, 64n, double.le(1n+n, 8n, h), {==})

def place.low(b: Bool, +i: Nat, +h: Gc.Le(1n+i, 8n)) -> Li.Le(1n+Bt.Place(b, 1n+i), 128n):
  match b:
    case True{}:
      K.le.trans(1n+i, 8n, 13n, h, {==})
    case False{}:
      K.le.trans(1n+i, 8n, 18n, h, {==})

def rows.cut(n: Nat, m: Nat, +i: Nat, +f: Nat, +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +fs: Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +vw: S.View.of(bs, l, two, v), +uw: S.View.of(bs, l, two, u), +le: Gc.Le(n, m), h: N.Rows(m, i, f, v, two, b)) -> Le.Rows(n, i, f, u, two, b):
  match n m le h:
    case 0n _ _ _:
      Unit{}
    case 1n+_ 0n le _:
      K.ff(Le.Rows(n, i, f, u, two, b), le)
    case 1n+(+p) 1n+(+q) +le Tuple{Tuple{+x, Tuple{+a, Tuple{+c, Tuple{+nz, +h8}}}}, more}:
      ((x, (link(bs, two, l, v, u, Nat.add(64n, Nat.double(Nat.add(i, f))), x, fs, rec.low(Nat.add(i, f), h8), vw, uw, a), (link(bs, two, l, v, u, Bt.Place(b, 1n+i), x, fs, place.low(b, i, K.le.trans(1n+i, 1n+Nat.add(i, f), 8n, K.le.add(i, f), h8)), vw, uw, c), nz))),
        rows.cut(p, q, 1n+i, f, bs, two, l, b, v, u, fs, vw, uw, le, more))

# the entries that it gives away are the n ones from the word 44 on
def Rows(+n: Nat, +v: Mm.Buffers, +two: Nat, +b: Bool) -> Data:
  Hp.Ex(Nat, a => Gc.And(S.Link.is(v, two, 44, Gr.U(a)), Le.Rows(n, 0n, a, v, two, b)))

def rows.none(+n: Nat, +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +u: Mm.Buffers, +e: {n == 0n : Nat}, h: Hp.Ex(U32, x => S.Link.is(u, two, 44, x))) -> Rows(n, u, two, b):
  match h:
    case Tuple{+x, +a}:
      (U32.to_nat(x), ((%Equal.sym(U32, Gr.U(U32.to_nat(x)), x, Is.back(x)) : S.Link.is(u, two, 44, _); a), (%Equal.sym(Nat, n, 0n, e) : Le.Rows(_, 0n, U32.to_nat(x), u, two, b); Unit{})))

def gives.none(+xs: Xs(), +l: Nat, +o: {A.Open(Gr.Nth(l, xs)) == 0n : Nat}) -> {A.Gives(xs, l) == 0n : Nat}:
  K.le.zero(A.Gives(xs, l), (%o : Gc.Le(A.Gives(xs, l), _); O.min.l(A.Open(Gr.Nth(l, xs)), Nat.sub(A.Frees(xs), A.Opens(A.First(l, xs))))))

def rows.zero(+xs: Xs(), +l: Nat, +bs: Mm.Buffers, +two: Nat, +b: Bool, +u: Mm.Buffers, +sm: Sw.Small(two), +uw: S.View.of(bs, l, two, u), +z: {Gr.Nth(l, xs) == 0 : U32}) -> Rows(A.Gives(xs, l), u, two, b):
  rows.none(A.Gives(xs, l), bs, two, l, b, u, gives.none(xs, l, (%Equal.sym(U32, Gr.Nth(l, xs), 0, z) : {A.Open(_) == 0n : Nat}; {==})), Cq.some(u, bs, l, two, 44n, {==}, sm, uw))

def counted(q: Bool, +w: U32, +e: U32, +eq: {U32.is_eq(U32.shrn(w, 16n), U32.and(e, 65535)) == q : Bool}) -> {Bt.Counted(w, e) == Bool.pick(U32, q, w, 0) : U32}:
  Equal.cong(Bool, U32, z => Bool.pick(U32, z, w, 0), U32.is_eq(U32.shrn(w, 16n), U32.and(e, 65535)), q, eq)

def rows.on(q: Bool, +xs: Xs(), +l: Nat, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +w: U32, +f: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +sm: Sw.Small(two), +fs: Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +vw: S.View.of(bs, l, two, v), +uw: S.View.of(bs, l, two, u), +eq: {U32.is_eq(U32.shrn(w, 16n), U32.and(e, 65535)) == q : Bool}, +ew: {Gr.Nth(l, xs) == Bt.Counted(w, e) : U32}, +a: S.Link.is(v, two, 44, Gr.U(f)), h: N.Rows(A.Open(w), 0n, f, v, two, b)) -> Rows(A.Gives(xs, l), u, two, b):
  match q:
    case False{}:
      rows.zero(xs, l, bs, two, b, u, sm, uw, Equal.trans(U32, Gr.Nth(l, xs), Bt.Counted(w, e), 0, ew, counted(False{}, w, e, eq)))
    case True{}:
      +wx = {Equal.trans(U32, Gr.Nth(l, xs), Bt.Counted(w, e), w, ew, counted(True{}, w, e, eq)) : {Gr.Nth(l, xs) == w : U32}}
      (f, (link(bs, two, l, v, u, 44n, Gr.U(f), fs, {==}, vw, uw, a), rows.cut(A.Gives(xs, l), A.Open(w), 0n, f, bs, two, l, b, v, u, fs, vw, uw, (%wx : Gc.Le(A.Gives(xs, l), A.Open(_)); O.min.l(A.Open(Gr.Nth(l, xs)), Nat.sub(A.Frees(xs), A.Opens(A.First(l, xs))))), h)))

def rows.lined(+xs: Xs(), +l: Nat, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +u: Mm.Buffers, +sm: Sw.Small(two), +fs: Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +uw: S.View.of(bs, l, two, u), +at: Lb.At(bs, two, b, e, l, Gr.Nth(l, xs)), h: N.Lined(bs, two, Me.Bit(b), e, l)) -> Rows(A.Gives(xs, l), u, two, b):
  match h:
    case Tuple{+v, Tuple{+vw, Tuple{+w, Tuple{+a, Inl{+n}}}}}:
      +sl = {(%Cq.bit.eq(b) : Bt.Slot.is(bs, two, l, Bt.Place(_, 0n), w); Sw.link.slot(bs, l, two, v, Bt.Place(U32.is_eq(Me.Bit(b), 1), 0n), w, fs, vw, a)) : Bt.Slot.is(bs, two, l, Bt.Place(b, 0n), w)}
      +ew = {Lb.at.one(bs, two, b, e, l, Gr.Nth(l, xs), Bt.Counted(w, e), at, (w, (sl, {==}))) : {Gr.Nth(l, xs) == Bt.Counted(w, e) : U32}}
      rows.zero(xs, l, bs, two, b, u, sm, uw, Equal.trans(U32, Gr.Nth(l, xs), Bt.Counted(w, e), 0, ew, counted(False{}, w, e, n)))
    case Tuple{+v, Tuple{+vw, Tuple{+w, Tuple{+a, Inr{Tuple{_, Tuple{Tuple{+f, Tuple{+k, +ro}}, _}}}}}}}:
      +sl = {(%Cq.bit.eq(b) : Bt.Slot.is(bs, two, l, Bt.Place(_, 0n), w); Sw.link.slot(bs, l, two, v, Bt.Place(U32.is_eq(Me.Bit(b), 1), 0n), w, fs, vw, a)) : Bt.Slot.is(bs, two, l, Bt.Place(b, 0n), w)}
      +ew = {Lb.at.one(bs, two, b, e, l, Gr.Nth(l, xs), Bt.Counted(w, e), at, (w, (sl, {==}))) : {Gr.Nth(l, xs) == Bt.Counted(w, e) : U32}}
      rows.on(U32.is_eq(U32.shrn(w, 16n), U32.and(e, 65535)), xs, l, bs, two, b, e, w, f, v, u, sm, fs, vw, uw, {==}, ew, k, (%Cq.bit.eq(b) : N.Rows(A.Open(w), 0n, f, v, two, _); ro))

def under(w0: Nat, l: Nat, h: Gc.Le(1n+l, w0)) -> Gc.Le(1n, Nat.sub(w0, l)):
  match w0 l h:
    case 0n _ h:
      K.ff(Gc.Le(1n, Nat.sub(w0, l)), h)
    case 1n+(+p) 0n _:
      K.le.of_zero(p)
    case 1n+(+p) 1n+(+q) h:
      under(p, q, h)

def rows.if(q: Bool, +xs: Xs(), +l: Nat, +w0: Nat, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +u: Mm.Buffers, +sm: Sw.Small(two), +fs: Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), +uw: S.View.of(bs, l, two, u), +eq: {Nat.is_lt(l, List.length(&2, U32, xs)) == q : Bool}, +le: Gc.Le(List.length(&2, U32, xs), w0), +sh: Bt.Shown(xs, 0n, bs, two, b, e), +li: N.Lines(Nat.sub(w0, l), l, bs, two, Me.Bit(b), e)) -> Rows(A.Gives(xs, l), u, two, b):
  match q:
    case True{}:
      +lt = {K.lt.le(l, List.length(&2, U32, xs), eq) : Gc.Le(1n+l, List.length(&2, U32, xs))}
      rows.lined(xs, l, bs, two, b, e, u, sm, fs, uw, (%K.add.zero(l) : Lb.At(bs, two, b, e, _, Gr.Nth(l, xs)); Lb.nth(xs, l, 0n, bs, two, b, e, sh, lt)), R.lined.at(Nat.sub(w0, l), l, 0n, bs, two, Me.Bit(b), e, li, under(w0, l, K.le.trans(1n+l, List.length(&2, U32, xs), w0, lt, le))))
    case False{}:
      rows.zero(xs, l, bs, two, b, u, sm, uw, Lb.past(xs, l, eq))

# LEMMA
def rows(+xs: Xs(), +l: Nat, +w0: Nat, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +u: Mm.Buffers, sm: Sw.Small(two), +uw: S.View.of(bs, l, two, u), +le: Gc.Le(List.length(&2, U32, xs), w0), +sh: Bt.Shown(xs, 0n, bs, two, b, e), +li: N.Lines(Nat.sub(w0, l), l, bs, two, Me.Bit(b), e)) -> Rows(A.Gives(xs, l), u, two, b):
  match sm:
    case Tuple{+f, +g}:
      rows.if(Nat.is_lt(l, List.length(&2, U32, xs)), xs, l, w0, bs, two, b, e, u, (f, g), f, uw, {==}, le, sh, li)

# The marks can be written
# ------------------------

def Marked(+n: Nat, +f: Nat, +bs: Mm.Buffers, +two: Nat, +l: Nat) -> Data:
  Hp.Ex(Mm.Buffers, cs => {Bt.Marked(n, f, bs, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>})

def phase.low(+p: Nat, +f: Nat, +h: Gc.Le(Nat.add(1n+p, f), 8n)) -> Li.Le(1n+Nat.add(65n, Nat.double(f)), 128n):
  rec.more(f, K.le.trans(1n+f, 1n+Nat.add(p, f), 8n, K.le.right(p, f), h))

def marks.step(+p: Nat, +f: Nat, +bs: Mm.Buffers, +two: Nat, +l: Nat, +ds: Mm.Buffers, +w: {Bt.Hold.go(bs, two, l, Nat.add(65n, Nat.double(f)), 1) == Some{ds} : Maybe<&2, Mm.Buffers>}, h: Marked(p, 1n+f, ds, two, l)) -> Marked(1n+p, f, bs, two, l):
  match h:
    case Tuple{+cs, +a}:
      (cs, (%Equal.sym(Maybe<&2, Mm.Buffers>, Bt.Hold.go(bs, two, l, Nat.add(65n, Nat.double(f)), 1), Some{ds}, w) : {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, _, z => Bt.Marked(p, 1n+f, z, two, l)) == Some{cs} : Maybe<&2, Mm.Buffers>}; a))

def moved(+l: Nat, +two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +ds: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), +e: {W.Size(ds, 0) == W.Size(bs, 0) : Maybe<&2, U32>}) -> Hp.Ex(Mm.Buffers, u => S.View.of(ds, l, two, u)):
  Sw.view.move(l, two, v, bs, ds, sm, vw, e)

def write(+bs: Mm.Buffers, +two: Nat, +l: Nat, +i: Nat, +x: U32, a: Hp.Ex(U32, y => Bt.Slot.is(bs, two, l, i, y))) -> Hp.Ex(Mm.Buffers, ds => Gc.And({Bt.Hold.go(bs, two, l, i, x) == Some{ds} : Maybe<&2, Mm.Buffers>}, {W.Size(ds, 0) == W.Size(bs, 0) : Maybe<&2, U32>})):
  match a:
    case Tuple{+y, +a}:
      +q = Gr.U(Nat.add(Nat.mul(l, Sl.Slice.size(two)), Nat.add(Sl.Slice.links(two), i)))
      +r = {Lk.in.of.read(bs, 0, q, y, a) : W.In(bs, 0, q)}
      (St.Do(bs, 0, q, x), (St.do.is(bs, 0, q, x, r), St.do.size(bs, 0, q, x, 0, r)))

def slot(+bs: Mm.Buffers, +two: Nat, +l: Nat, +v: Mm.Buffers, +i: Nat, sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), h: Hp.Ex(U32, x => S.Link.is(v, two, Gr.U(i), x))) -> Hp.Ex(U32, y => Bt.Slot.is(bs, two, l, i, y)):
  match sm h:
    case Tuple{+f, _} Tuple{+x, +a}:
      (x, Sw.link.slot(bs, l, two, v, i, x, f, vw, a))

def marks.on(+p: Nat, +f: Nat, +bs: Mm.Buffers, +two: Nat, +l: Nat, +sm: Sw.Small(two), +h8: Gc.Le(Nat.add(p, 1n+f), 8n), +v: Mm.Buffers, +vw: S.View.of(bs, l, two, v), next: @+ds: Mm.Buffers -> Hp.Ex(Mm.Buffers, u => S.View.of(ds, l, two, u)) -> Marked(p, 1n+f, ds, two, l), h: Hp.Ex(Mm.Buffers, ds => Gc.And({Bt.Hold.go(bs, two, l, Nat.add(65n, Nat.double(f)), 1) == Some{ds} : Maybe<&2, Mm.Buffers>}, {W.Size(ds, 0) == W.Size(bs, 0) : Maybe<&2, U32>}))) -> Marked(1n+p, f, bs, two, l):
  match h:
    case Tuple{+ds, Tuple{+w, +e}}:
      marks.step(p, f, bs, two, l, ds, w, next(ds)(moved(l, two, v, bs, ds, sm, vw, e)))

# LEMMA
def marks(n: Nat, +f: Nat, +bs: Mm.Buffers, +two: Nat, +l: Nat, +sm: Sw.Small(two), +h8: Gc.Le(Nat.add(n, f), 8n), h: Hp.Ex(Mm.Buffers, v => S.View.of(bs, l, two, v))) -> Marked(n, f, bs, two, l):
  match n h:
    case 0n _:
      (bs, {==})
    case 1n+(+p) Tuple{+v, +vw}:
      +lo = phase.low(p, f, h8)
      marks.on(p, f, bs, two, l, sm, (%Equal.sym(Nat, Nat.add(p, 1n+f), 1n+Nat.add(p, f), K.add.succ(p, f)) : Gc.Le(_, 8n); h8), v, vw, +ds => e => marks(p, 1n+f, ds, two, l, sm, (%Equal.sym(Nat, Nat.add(p, 1n+f), 1n+Nat.add(p, f), K.add.succ(p, f)) : Gc.Le(_, 8n); h8), e), write(bs, two, l, Nat.add(65n, Nat.double(f)), 1, slot(bs, two, l, v, Nat.add(65n, Nat.double(f)), sm, vw, Cq.some(v, bs, l, two, Nat.add(65n, Nat.double(f)), lo, sm, vw))))
