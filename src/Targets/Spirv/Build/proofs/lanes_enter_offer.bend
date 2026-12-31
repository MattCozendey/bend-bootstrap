# The offer that a lane takes is that of its task
# ===============================================
#
# In a dispatch each free lane that the boards give an offer has its task already (Deal.now of ./lanes_now.bend): with the record, the frame of the offer, and the word on the board of the other lane. The code finds the offer by the
# boards that it read (./lanes_enter_from.bend). A lane takes one offer at most, so it is the same one.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/assign.bend as A
import ../../Machine/proofs/board_text.bend as Bt
import ./lanes_state.bend as S
import ./lanes_now.bend as N

def Xs() -> Data:
  List<&2, U32>

def Len(xs: Xs()) -> Nat:
  List.length(&2, U32, xs)

# Two reads of the boards
# -----------------------

def At(+bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +l: Nat, +x: U32) -> Data:
  Sigma<&2, &2, U32, w => K.P2(Bt.Slot.is(bs, two, l, Bt.Place(b, 0n), w), {x == Bt.Counted(w, e) : U32})>

def at.one(+bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +l: Nat, +x: U32, +y: U32, h: At(bs, two, b, e, l, x), g: At(bs, two, b, e, l, y)) -> {x == y : U32}:
  (+v, (+a, +p)) = h
  (+w, (+c, +q)) = g
  +s = {K.some.inj(U32, v, w, Equal.trans(Maybe<&2, U32>, Some{v}, Bt.Slot(bs, two, l, Bt.Place(b, 0n)), Some{w}, Equal.sym(Maybe<&2, U32>, Bt.Slot(bs, two, l, Bt.Place(b, 0n)), Some{v}, a), c)) : {v == w : U32}}
  Equal.trans(U32, x, Bt.Counted(v, e), y, p, (%Equal.sym(U32, v, w, s) : {Bt.Counted(_, e) == y : U32}; Equal.sym(U32, y, Bt.Counted(w, e), q)))

# the shorter one is the start of the longer one
def cut(ys: Xs(), xs: Xs(), +l: Nat, +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, h: Bt.Shown(ys, l, bs, two, b, e), g: Bt.Shown(xs, l, bs, two, b, e), +n: Gc.Le(Len(ys), Len(xs))) -> {ys == A.First(Len(ys), xs) : Xs()}:
  match ys xs h g:
    case Nil{} _ _ _:
      {==}
    case Con{+y, +r} Nil{} _ _:
      K.ff({Con{y, r} == A.First(1n+Len(r), Nil{}) : Xs()}, n)
    case Con{+y, +r} Con{+x, +q} Tuple{a, c} Tuple{d, f}:
      %at.one(bs, two, b, e, l, y, x, a, d) : {Con{y, r} == Con{_, A.First(Len(r), q)} : Xs()}
      Equal.cong(Xs(), Xs(), z => Con{y, z}, r, A.First(Len(r), q), cut(r, q, 1n+l, bs, two, b, e, c, f, n))

def Cut(+l: Nat, +n: Nat, +xs: Xs()) -> Data:
  Either<&2, &2, {Gr.Nth(l, A.First(n, xs)) == 0 : U32}, K.P2({Gr.Nth(l, A.First(n, xs)) == Gr.Nth(l, xs) : U32}, {A.First(l, A.First(n, xs)) == A.First(l, xs) : Xs()})>

def cut.next(+x: U32, +l: Nat, +n: Nat, +r: Xs(), h: Cut(l, n, r)) -> Cut(1n+l, 1n+n, Con{x, r}):
  match h:
    case Inl{e}:
      Inl{e}
    case Inr{Tuple{a, b}}:
      Inr{(a, Equal.cong(Xs(), Xs(), z => Con{x, z}, A.First(l, A.First(n, r)), A.First(l, r), b))}

def cut.at(l: Nat, n: Nat, xs: Xs()) -> Cut(l, n, xs):
  match l n xs:
    case +l 0n _:
      Inl{A.nth.nil(l)}
    case +l 1n+_ Nil{}:
      Inl{A.nth.nil(l)}
    case 0n 1n+(+n) Con{+x, +r}:
      Inr{({==}, {==})}
    case 1n+(+l) 1n+(+n) Con{+x, +r}:
      cut.next(x, l, n, r, cut.at(l, n, r))

def takes.of(+n: Nat, +xs: Xs(), +l: Nat, +j: Nat, +k: Nat, a: Cut(l, n, xs), b: Cut(j, n, xs), t: A.Takes(A.First(n, xs), l, j, k)) -> A.Takes(xs, l, j, k):
  match a b t:
    case Inl{+e} _ Tuple{f, _}:
      K.ff(A.Takes(xs, l, j, k), (%e : A.Yes(A.Free(_)); f))
    case Inr{_} Inl{+e} Tuple{_, Tuple{_, o}}:
      K.lt.zero(A.Takes(xs, l, j, k), k, (%e : A.Yes(Nat.is_lt(k, A.Open(_))); o))
    case Inr{Tuple{+nl, +fl}} Inr{Tuple{+nj, +fj}} Tuple{f, Tuple{s, o}}:
      ((%nl : A.Yes(A.Free(_)); f), ((%fl : {Nat.add(A.Opens(A.First(j, xs)), k) == A.Frees(_) : Nat}; (%fj : {Nat.add(A.Opens(_), k) == A.Frees(A.First(l, A.First(n, xs))) : Nat}; s)), (%nj : A.Yes(Nat.is_lt(k, A.Open(_))); o)))

# what a lane takes by the shorter one, it takes by the longer one
def takes.up(+ys: Xs(), +xs: Xs(), +l: Nat, +j: Nat, +k: Nat, +e: {ys == A.First(Len(ys), xs) : Xs()}, t: A.Takes(ys, l, j, k)) -> A.Takes(xs, l, j, k):
  takes.of(Len(ys), xs, l, j, k, cut.at(l, Len(ys), xs), cut.at(j, Len(ys), xs), (%e : A.Takes(_, l, j, k); t))

def le.other(a: Nat, b: Nat, h: {Nat.is_le(a, b) == False{} : Bool}) -> Gc.Le(b, a):
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+(+q):
      K.ft(Gc.Le(1n+q, 0n), h)
    case 1n+(+p) 0n:
      {==}
    case 1n+(+p) 1n+(+q):
      le.other(p, q, h)

def same.if(q: Bool, +xs: Xs(), +ys: Xs(), +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +l: Nat, +i: Nat, +h: Nat, +j: Nat, +k: Nat, +g: {Nat.is_le(Len(ys), Len(xs)) == q : Bool}, +sx: Bt.Shown(xs, 0n, bs, two, b, e), +sy: Bt.Shown(ys, 0n, bs, two, b, e), a: A.Takes(xs, l, i, h), c: A.Takes(ys, l, j, k)) -> K.P2({i == j : Nat}, {h == k : Nat}):
  match q:
    case True{}:
      A.one.offer()(xs, l, i, h, j, k, a, takes.up(ys, xs, l, j, k, cut(ys, xs, 0n, bs, two, b, e, sy, sx, g), c))
    case False{}:
      A.one.offer()(ys, l, i, h, j, k, takes.up(xs, ys, l, i, h, cut(xs, ys, 0n, bs, two, b, e, sx, sy, le.other(Len(ys), Len(xs), g)), a), c)

# LEMMA: two reads give the lane the same offer
def same(+xs: Xs(), +ys: Xs(), +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +l: Nat, +i: Nat, +h: Nat, +j: Nat, +k: Nat, +sx: Bt.Shown(xs, 0n, bs, two, b, e), +sy: Bt.Shown(ys, 0n, bs, two, b, e), a: A.Takes(xs, l, i, h), c: A.Takes(ys, l, j, k)) -> K.P2({i == j : Nat}, {h == k : Nat}):
  same.if(Nat.is_le(Len(ys), Len(xs)), xs, ys, bs, two, b, e, l, i, h, j, k, {==}, sx, sy, a, c)

# The task
# --------

def Turn.r(t: N.Turn) -> U32:
  match t:
    case N.Turn{_, _, _, r, _, _}:
      r

def Turn.e(t: N.Turn) -> U32:
  match t:
    case N.Turn{_, _, _, _, e, _}:
      e

def Turn.w(t: N.Turn) -> Nat:
  match t:
    case N.Turn{_, _, _, _, _, w}:
      w

# the lane l has no work and nothing to say, and its memory is idle or not made
def Waits(t: N.Turn, +l: Nat, +cs: S.Cells, +bs: Mm.Buffers) -> Data:
  match t:
    case N.Turn{+g, _, _, +r, +e, _}:
      N.Lane.waits(N.Prog.nums(g), N.Prog.layout(g), N.Prog.two(g), N.Other(r), e, l, cs, bs)

# the lane l has the task that enters the frame of the offer f, and the board of the lane j says its record as the offer k
def Task(+t: N.Turn, +l: Nat, +cs: S.Cells, +bs: Mm.Buffers, +ts: List<&2, S.Task>, +j: Nat, +k: Nat, +id: Nat, +f: S.Offer, +fs: S.Frames()) -> Data:
  Gc.And(Waits(t, l, cs, bs), Gc.And(N.Task.in(ts, S.Task.new(id, f, fs, l)), Gc.And(S.Record.at(cs, id, S.Offer.frame(f), fs), Bt.Slot.is(bs, N.Turn.two(t), j, Bt.Place(U32.is_eq(N.Other(Turn.r(t)), 1), 1n+k), S.Bytes(id)))))

def lane.of(xs: List<&2, Nat>) -> Nat:
  match xs:
    case Con{x, _}:
      x
    case Nil{}:
      0n

def head.eq(+m: Nat, +l: Nat, h: {[m] == [l] : List<&2, Nat>}) -> {m == l : Nat}:
  Equal.cong(List<&2, Nat>, Nat, z => lane.of(z), [m], [l], h)

def moved(+t: N.Turn, +l: Nat, +cs: S.Cells, +bs: Mm.Buffers, +ts: List<&2, S.Task>, +i: Nat, +h: Nat, +j: Nat, +k: Nat, +id: Nat, +f: S.Offer, +fs: S.Frames(), +e: K.P2({i == j : Nat}, {h == k : Nat}), a: Task(t, l, cs, bs, ts, j, k, id, f, fs)) -> Task(t, l, cs, bs, ts, i, h, id, f, fs):
  (+p, +q) = e
  %Equal.sym(Nat, i, j, p) : Task(t, l, cs, bs, ts, _, h, id, f, fs)
  %Equal.sym(Nat, h, k, q) : Task(t, l, cs, bs, ts, j, _, id, f, fs)
  a

def Got(+t: N.Turn, +l: Nat, +cs: S.Cells, +bs: Mm.Buffers, +ts: List<&2, S.Task>, +i: Nat, +h: Nat) -> Data:
  Hp.Ex(Nat, id => Hp.Ex(S.Offer, f => Hp.Ex(S.Frames(), fs => Task(t, l, cs, bs, ts, i, h, id, f, fs))))

def Read(+t: N.Turn, +xs: Xs(), +bs: Mm.Buffers) -> Data:
  Bt.Shown(xs, 0n, bs, N.Turn.two(t), U32.is_eq(N.Other(Turn.r(t)), 1), Turn.e(t))

def due.of(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +l: Nat, +m: Nat, +cs: S.Cells, +bs: Mm.Buffers, +ts: List<&2, S.Task>, +xs: Xs(), +ys: Xs(), +i: Nat, +h: Nat, +j: Nat, +k: Nat, +id: Nat, +f: S.Offer, +fs: S.Frames(), +wa: N.Lane.waits(N.Prog.nums(g), N.Prog.layout(g), N.Prog.two(g), N.Other(r), e, m, cs, bs), +sx: Read(N.Turn{g, q, s, r, e, w}, xs, bs), +sy: Read(N.Turn{g, q, s, r, e, w}, ys, bs),
  +a: A.Takes(xs, l, i, h), +in: N.Task.in(ts, S.Task.new(id, f, fs, m)), +la: {S.Tasks.lanes([S.Task.new(id, f, fs, m)]) == [l] : List<&2, Nat>}, +rc: S.Record.at(cs, id, S.Offer.frame(f), fs), +tk: A.Takes(ys, m, j, k), +sl: Bt.Slot.is(bs, N.Prog.two(g), j, Bt.Place(U32.is_eq(N.Other(r), 1), 1n+k), S.Bytes(id))) -> Got(N.Turn{g, q, s, r, e, w}, l, cs, bs, ts, i, h):
  +t0 = {N.Turn{g, q, s, r, e, w} : N.Turn}
  +ml = {head.eq(m, l, la) : {m == l : Nat}}
  +tk2 = {(%ml : A.Takes(ys, _, j, k); tk) : A.Takes(ys, l, j, k)}
  +wa2 = {(%ml : N.Lane.waits(N.Prog.nums(g), N.Prog.layout(g), N.Prog.two(g), N.Other(r), e, _, cs, bs); wa) : N.Lane.waits(N.Prog.nums(g), N.Prog.layout(g), N.Prog.two(g), N.Other(r), e, l, cs, bs)}
  +in2 = {(%ml : N.Task.in(ts, S.Task.new(id, f, fs, _)); in) : N.Task.in(ts, S.Task.new(id, f, fs, l))}
  (id, (f, (fs, moved(t0, l, cs, bs, ts, i, h, j, k, id, f, fs, same(xs, ys, bs, N.Prog.two(g), U32.is_eq(N.Other(r), 1), e, l, i, h, j, k, sx, sy, a, tk2), (wa2, (in2, (rc, sl)))))))

def due(t: N.Turn, u: S.Task, +o: Nat, +l: Nat, +cs: S.Cells, +bs: Mm.Buffers, +ts: List<&2, S.Task>, +xs: Xs(), +i: Nat, +h: Nat, +sx: Read(t, xs, bs), +a: A.Takes(xs, l, i, h), +in: N.Task.in(ts, u), +la: {S.Tasks.lanes([u]) == [l] : List<&2, Nat>}, d: N.Task.due(t, o, cs, bs, u)) -> Got(t, l, cs, bs, ts, i, h):
  match t u d:
    case N.Turn{+g, +q, +s, +r, +e, +w} S.Task{Some{S.Own{+id, +f, +fs}}, S.Hand.runs{+m}, +p, +es} Tuple{Tuple{_, +wa}, Tuple{+eu, Tuple{+rc, Tuple{+ys, Tuple{+j, Tuple{+k, Tuple{_, Tuple{+sy, Tuple{_, Tuple{+tk, +sl}}}}}}}}}}:
      due.of(g, q, s, r, e, w, l, m, cs, bs, ts, xs, ys, i, h, j, k, id, f, fs, wa, sx, sy, a, (%eu : N.Task.in(ts, _); in), (%eu : {S.Tasks.lanes([_]) == [l] : List<&2, Nat>}; la), rc, tk, sl)
    case N.Turn{+g, +q, +s, +r, +e, +w} S.Task{None{}, _, _, _} z:
      Empty.absurd(Got(N.Turn{g, q, s, r, e, w}, l, cs, bs, ts, i, h), z)
    case N.Turn{+g, +q, +s, +r, +e, +w} S.Task{Some{S.Own{_, _, _}}, S.Hand.leaves{_}, _, _} z:
      Empty.absurd(Got(N.Turn{g, q, s, r, e, w}, l, cs, bs, ts, i, h), z)
    case N.Turn{+g, +q, +s, +r, +e, +w} S.Task{Some{S.Own{_, _, _}}, S.Hand.left{}, _, _} z:
      Empty.absurd(Got(N.Turn{g, q, s, r, e, w}, l, cs, bs, ts, i, h), z)
    case N.Turn{+g, +q, +s, +r, +e, +w} S.Task{Some{S.Own{_, _, _}}, S.Hand.parks{}, _, _} z:
      Empty.absurd(Got(N.Turn{g, q, s, r, e, w}, l, cs, bs, ts, i, h), z)
def first.all(xs: Xs()) -> {A.First(Len(xs), xs) == xs : Xs()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      Equal.cong(Xs(), Xs(), z => Con{x, z}, A.First(Len(r), r), r, first.all(r))

def equal(+xs: Xs(), +ys: Xs(), +bs: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, sx: Bt.Shown(xs, 0n, bs, two, b, e), sy: Bt.Shown(ys, 0n, bs, two, b, e), +n: {Len(xs) == Len(ys) : Nat}) -> {xs == ys : Xs()}:
  +c = {cut(xs, ys, 0n, bs, two, b, e, sx, sy, (%n : Gc.Le(Len(xs), _); K.le.refl(Len(xs)))) : {xs == A.First(Len(xs), ys) : Xs()}}
  Equal.trans(Xs(), xs, A.First(Len(xs), ys), ys, c, (%Equal.sym(Nat, Len(xs), Len(ys), n) : {A.First(_, ys) == ys : Xs()}; first.all(ys)))

def taken(+t: N.Turn, +o: Nat, +l: Nat, +cs: S.Cells, +bs: Mm.Buffers, +ts: List<&2, S.Task>, +xs: Xs(), +i: Nat, +h: Nat, +sx: Read(t, xs, bs), +a: A.Takes(xs, l, i, h), +m: {Nat.is_lt(A.Frees(A.First(l, xs)), A.Opens(xs)) == True{} : Bool}, d: N.Taker.now(t, o, cs, bs, xs, ts, l)) -> Got(t, l, cs, bs, ts, i, h):
  match d:
    case Inl{e}:
      K.ff(Got(t, l, cs, bs, ts, i, h), Equal.trans(Bool, False{}, A.Free(Gr.Nth(l, xs)), True{}, Equal.sym(Bool, A.Free(Gr.Nth(l, xs)), False{}, e), K.p2.fst(A.Yes(A.Free(Gr.Nth(l, xs))), K.P2({Nat.add(A.Opens(A.First(i, xs)), h) == A.Frees(A.First(l, xs)) : Nat}, A.Yes(Nat.is_lt(h, A.Open(Gr.Nth(i, xs))))), a)))
    case Inr{Inl{e}}:
      Empty.absurd(Got(t, l, cs, bs, ts, i, h), A.never(A.Frees(A.First(l, xs)), K.le.trans(1n+A.Frees(A.First(l, xs)), A.Opens(xs), A.Frees(A.First(l, xs)), K.lt.le(A.Frees(A.First(l, xs)), A.Opens(xs), m), e)))
    case Inr{Inr{Tuple{+u, Tuple{+in, Tuple{+la, du}}}}}:
      due(t, u, o, l, cs, bs, ts, xs, i, h, sx, a, in, la, du)

# there are offers for the lane, by its own read
def taker(+t: N.Turn, +o: Nat, +l: Nat, +cs: S.Cells, +bs: Mm.Buffers, +ts: List<&2, S.Task>, +xs: Xs(), +ys: Xs(), +i: Nat, +h: Nat, +sx: Read(t, xs, bs), +sy: Read(t, ys, bs), +e: {Len(xs) == Len(ys) : Nat}, +a: A.Takes(xs, l, i, h), +m: {Nat.is_lt(A.Frees(A.First(l, xs)), A.Opens(xs)) == True{} : Bool}, d: N.Taker.now(t, o, cs, bs, ys, ts, l)) -> Got(t, l, cs, bs, ts, i, h):
  +q = {equal(xs, ys, bs, N.Turn.two(t), U32.is_eq(N.Other(Turn.r(t)), 1), Turn.e(t), sx, sy, e) : {xs == ys : Xs()}}
  taken(t, o, l, cs, bs, ts, xs, i, h, sx, a, m, (%Equal.sym(Xs(), xs, ys, q) : N.Taker.now(t, o, cs, bs, _, ts, l); d))
