# The state stays, when the end of a lane changed only its words
# ==============================================================
#
# The clauses of lanes_now.bend on all tasks, all records and all lanes, on top of lanes_still_lane.bend and lanes_still_task.bend. The number o of the lanes that are done is not changed here.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_still.bend as Q
import ./lanes_still_lane.bend as L
import ./lanes_still_task.bend as T

def Nats() -> Data:
  List<&2, Nat>

def Word32s() -> Data:
  List<&2, U32>

# a lane ended, and there are 64 at most
def Ended(+l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Gc.And(Sw.Small(two), Q.Near(l, r, two, bs, cs))

def near(+l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, h: Ended(l, r, two, bs, cs)) -> Q.Near(l, r, two, bs, cs):
  match h:
    case (_, n):
      n

def memory.of(+l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, n: Q.Near(l, r, two, bs, cs)) -> L.Memory.same(bs, cs):
  match n:
    case (_, ((e, _), _)):
      e

def memory(+l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +h: Ended(l, r, two, bs, cs)) -> L.Memory.same(bs, cs):
  memory.of(l, r, two, bs, cs, near(l, r, two, bs, cs, h))

def seen(+l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, h: Ended(l, r, two, bs, cs), +i: Nat, +v: Mm.Buffers, +hi: {Nat.is_lt(i, 64n) == True{} : Bool}, +vw: S.View.of(bs, i, two, v)) -> Q.Seen(Nat.is_eq(i, l), r, i, two, v, cs):
  match h:
    case (+sm, +n):
      Q.seen(l, r, i, two, v, bs, cs, hi, sm, n, vw)

def first(+l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +h: Ended(l, r, two, bs, cs)) -> Q.Sim(Nat.is_eq(0n, l), r, two, bs, cs):
  Q.first(l, r, two, bs, cs, near(l, r, two, bs, cs, h))

# What the boards of the other bank show
# --------------------------------------

def other.bank(r: Bool) -> {U32.is_eq(N.Other(Me.Bit(r)), 1) == Bool.not(r) : Bool}:
  match r:
    case True{}:
      {==}
    case False{}:
      {==}

def other.word(r: Bool) -> {Q.Is.link(r, Bt.Place(Bool.not(r), 0n)) == False{} : Bool}:
  match r:
    case True{}:
      {==}
    case False{}:
      {==}

def place.low(c: Bool) -> Gc.Le(1n+Bt.Place(c, 0n), 128n):
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def shown(xs: Word32s(), +j: Nat, +l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: U32, +n: Ended(l, r, two, bs, cs), +hj: Gc.Le(Nat.add(j, List.length(&2, U32, xs)), 64n), h: Bt.Shown(xs, j, bs, two, Bool.not(r), e)) -> Bt.Shown(xs, j, cs, two, Bool.not(r), e):
  match xs hj h:
    case Nil{} _ _:
      Unit{}
    case Con{+x, +rest} +hj Tuple{Tuple{+w, Tuple{a, c}}, more}:
      +hk = {(%K.add.succ(j, List.length(&2, U32, rest)) : Gc.Le(_, 64n); hj) : Gc.Le(1n+Nat.add(j, List.length(&2, U32, rest)), 64n)}
      ((w, (Q.slot(l, r, two, bs, cs, j, Bt.Place(Bool.not(r), 0n), w, near(l, r, two, bs, cs, n), K.le.lt(j, 64n, K.le.trans(1n+j, 1n+Nat.add(j, List.length(&2, U32, rest)), 64n, K.le.add(j, List.length(&2, U32, rest)), hk)), place.low(Bool.not(r)),
          Q.loose.no(Nat.is_eq(j, l), Q.Is.link(r, Bt.Place(Bool.not(r), 0n)), other.word(r)), a), c)),
        shown(rest, 1n+j, l, r, two, bs, cs, e, n, hk, more))

def shows(+xs: Word32s(), +l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: U32, +n: Ended(l, r, two, bs, cs), +hj: Gc.Le(List.length(&2, U32, xs), 64n), h: N.Shows(xs, bs, two, N.Other(Me.Bit(r)), e)) -> N.Shows(xs, cs, two, N.Other(Me.Bit(r)), e):
  %Equal.sym(Bool, U32.is_eq(N.Other(Me.Bit(r)), 1), Bool.not(r), other.bank(r)) : Bt.Shown(xs, 0n, cs, two, _, e)
  shown(xs, 0n, l, r, two, bs, cs, e, n, hj, (%other.bank(r) : Bt.Shown(xs, 0n, bs, two, _, e); h))

# An offer on a board
# -------------------

def record.word(r: Bool, k: Nat, h: Gc.Le(1n+k, 4n)) -> {Q.Is.link(r, Bt.Place(Bool.not(r), 1n+k)) == False{} : Bool}:
  match r k h:
    case True{} 0n _:
      {==}
    case True{} 1n _:
      {==}
    case True{} 2n _:
      {==}
    case True{} 3n _:
      {==}
    case False{} 0n _:
      {==}
    case False{} 1n _:
      {==}
    case False{} 2n _:
      {==}
    case False{} 3n _:
      {==}
    case +r 4n+k h:
      K.ff(({Q.Is.link(r, Bt.Place(Bool.not(r), 5n+k)) == False{} : Bool}), h)

def record.low(c: Bool, +k: Nat, +h: Gc.Le(1n+k, 8n)) -> Gc.Le(1n+Bt.Place(c, 1n+k), 128n):
  match c:
    case True{}:
      K.le.trans(1n+k, 8n, 13n, h, {==})
    case False{}:
      K.le.trans(1n+k, 8n, 18n, h, {==})

def few(a: Bool, b: Bool, c: Bool) -> Gc.Le(Nat.add(As.One(a), Nat.add(Nat.double(As.One(b)), Nat.double(Nat.double(As.One(c))))), 7n):
  match a b c:
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} False{} True{}:
      {==}
    case True{} False{} False{}:
      {==}
    case False{} True{} True{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      {==}

def few.word(+x: U32, +k: Nat, h: S.Yes(Nat.is_lt(k, As.Open(x)))) -> Gc.Le(1n+k, 8n):
  K.le.trans(1n+k, As.Open(x), 8n, K.lt.le(k, As.Open(x), h), K.le.trans(As.Open(x), 7n, 8n, few(As.Bit(2n, x), As.Bit(3n, x), As.Bit(4n, x)), {==}))

# a lane that shows an offer is one of xs
def shows.low(j: Nat, xs: Word32s(), +k: Nat, h: S.Yes(Nat.is_lt(k, As.Open(Gr.Nth(j, xs))))) -> Gc.Le(1n+j, List.length(&2, U32, xs)):
  match j xs:
    case 0n Nil{}:
      K.lt.zero((Gc.Le(1n, 0n)), k, h)
    case 1n+j Nil{}:
      K.lt.zero((Gc.Le(2n+j, 0n)), k, h)
    case 0n Con{_, rest}:
      K.le.of_zero(List.length(&2, U32, rest))
    case 1n+j Con{_, rest}:
      shows.low(j, rest, k, h)

def takes.last(+xs: Word32s(), +m: Nat, +j: Nat, +k: Nat, h: As.Takes(xs, m, j, k)) -> S.Yes(Nat.is_lt(k, As.Open(Gr.Nth(j, xs)))):
  match h:
    case (_, (_, a)):
      a

def takes.lane(+xs: Word32s(), +m: Nat, +j: Nat, +k: Nat, +hx: Gc.Le(List.length(&2, U32, xs), 64n), h: As.Takes(xs, m, j, k)) -> {Nat.is_lt(j, 64n) == True{} : Bool}:
  K.le.lt(j, 64n, K.le.trans(1n+j, List.length(&2, U32, xs), 64n, shows.low(j, xs, k, takes.last(xs, m, j, k, h)), hx))

def record(+l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +j: Nat, +k: Nat, +x: U32, +n: Ended(l, r, two, bs, cs), +hj: {Nat.is_lt(j, 64n) == True{} : Bool}, +hk: Gc.Le(1n+k, 8n), +nl: {Nat.is_eq(j, l) && Q.Is.link(r, Bt.Place(Bool.not(r), 1n+k)) == False{} : Bool}, h: Bt.Slot.is(bs, two, j, Bt.Place(U32.is_eq(N.Other(Me.Bit(r)), 1), 1n+k), x)) ->
  Bt.Slot.is(cs, two, j, Bt.Place(U32.is_eq(N.Other(Me.Bit(r)), 1), 1n+k), x):
  %Equal.sym(Bool, U32.is_eq(N.Other(Me.Bit(r)), 1), Bool.not(r), other.bank(r)) : Bt.Slot.is(cs, two, j, Bt.Place(_, 1n+k), x)
  Q.slot(l, r, two, bs, cs, j, Bt.Place(Bool.not(r), 1n+k), x, near(l, r, two, bs, cs, n), hj, record.low(Bool.not(r), k, hk), nl, (%other.bank(r) : Bt.Slot.is(bs, two, j, Bt.Place(_, 1n+k), x); h))

def later.of(l: Nat, j: Nat, h: Gc.Le(1n+l, j)) -> {Nat.is_eq(j, l) == False{} : Bool}:
  match l j h:
    case 0n 0n h:
      K.ff(({Nat.is_eq(0n, 0n) == False{} : Bool}), h)
    case 0n 1n+_ _:
      {==}
    case 1n+l 0n h:
      K.ff(({Nat.is_eq(0n, 1n+l) == False{} : Bool}), h)
    case 1n+l 1n+j h:
      later.of(l, j, h)

# a lane after l is not l
def later(+l: Nat, +j: Nat, +o: Nat, +a: Gc.Le(1n+l, o), +b: Gc.Le(o, j)) -> {Nat.is_eq(j, l) == False{} : Bool}:
  later.of(l, j, K.le.trans(1n+l, o, j, a, b))

def taken(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, +id: Nat, +n: Ended(l, r, N.Prog.two(g), bs, cs), +hw: Gc.Le(w, 64n), +ho: Gc.Le(1n+l, o), h: N.Taken(N.Turn{g, q, s, Me.Bit(r), e, w}, o, bs, id)) -> N.Taken(N.Turn{g, q, s, Me.Bit(r), e, w}, o, cs, id):
  match h:
    case Tuple{+xs, Tuple{+m, Tuple{+j, Tuple{+k, Tuple{Tuple{+a1, a2}, Tuple{a3, Tuple{+a4, Tuple{+a5, a6}}}}}}}}:
      +hx = {K.le.trans(List.length(&2, U32, xs), w, 64n, a4, hw) : Gc.Le(List.length(&2, U32, xs), 64n)}
      (xs, (m, (j, (k, ((a1, a2), (shows(xs, l, r, N.Prog.two(g), bs, cs, e, n, hx, a3), (a4, (a5, record(l, r, N.Prog.two(g), bs, cs, j, k, S.Bytes(id), n, takes.lane(xs, m, j, k, hx, a5), few.word(Gr.Nth(j, xs), k, takes.last(xs, m, j, k, a5)),
        (%Equal.sym(Bool, Nat.is_eq(j, l), False{}, later(l, j, o, ho, a1)) : {_ && Q.Is.link(r, Bt.Place(Bool.not(r), 1n+k)) == False{} : Bool}; {==}), a6)))))))))

def due(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Bool, +ks: S.Cells, +bs: Mm.Buffers, +cs: Mm.Buffers, u: S.Task, +n: Ended(l, r, N.Prog.two(g), bs, cs), +hw: Gc.Le(w, 64n), h: N.Task.due(N.Turn{g, q, s, Me.Bit(r), e, w}, o, ks, bs, u)) -> N.Task.due(N.Turn{g, q, s, Me.Bit(r), e, w}, o, ks, cs, u):
  match u h:
    case S.Task{Some{S.Own{+id, +f, +fs}}, S.Hand.runs{+m}, +p, +es} Tuple{a1, Tuple{a2, Tuple{a3, Tuple{+xs, Tuple{+j, Tuple{+k, Tuple{+a4, Tuple{a5, Tuple{+a6, Tuple{+a7, a8}}}}}}}}}}:
      +hx = {K.le.trans(List.length(&2, U32, xs), w, 64n, a6, hw) : Gc.Le(List.length(&2, U32, xs), 64n)}
      (a1, (a2, (a3, (xs, (j, (k, (a4, (shows(xs, l, r, N.Prog.two(g), bs, cs, e, n, hx, a5), (a6, (a7, record(l, r, N.Prog.two(g), bs, cs, j, k, S.Bytes(id), n, takes.lane(xs, m, j, k, hx, a7), K.le.trans(1n+k, 4n, 8n, a4, {==}),
        Q.loose.no(Nat.is_eq(j, l), Q.Is.link(r, Bt.Place(Bool.not(r), 1n+k)), record.word(r, k, a4)), a8)))))))))))
    case S.Task{None{}, _, _, _} h:
      h
    case S.Task{Some{S.Own{_, _, _}}, S.Hand.leaves{_}, _, _} h:
      h
    case S.Task{Some{S.Own{_, _, _}}, S.Hand.left{}, _, _} h:
      h
    case S.Task{Some{S.Own{_, _, _}}, S.Hand.parks{}, _, _} h:
      h

def opens(ids: Nats(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Bool, +owns: Nats(), +bs: Mm.Buffers, +cs: Mm.Buffers, +n: Ended(l, r, N.Prog.two(g), bs, cs), +hw: Gc.Le(w, 64n), +ho: Gc.Le(1n+l, o), h: N.Opens.now(ids, N.Turn{g, q, s, Me.Bit(r), e, w}, o, owns, bs)) ->
  N.Opens.now(ids, N.Turn{g, q, s, Me.Bit(r), e, w}, o, owns, cs):
  match ids h:
    case Nil{} _:
      Unit{}
    case Con{+id, rest} Tuple{Inl{a}, more}:
      (Inl{a}, opens(rest, g, q, s, e, w, o, l, r, owns, bs, cs, n, hw, ho, more))
    case Con{+id, rest} Tuple{Inr{a}, more}:
      (Inr{taken(g, q, s, e, w, o, l, r, bs, cs, id, n, hw, ho, a)}, opens(rest, g, q, s, e, w, o, l, r, owns, bs, cs, n, hw, ho, more))

def takers(k: Nat, +m: Nat, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Bool, +ks: S.Cells, +bs: Mm.Buffers, +cs: Mm.Buffers, +xs: Word32s(), +ts: List<&2, S.Task>, +n: Ended(l, r, N.Prog.two(g), bs, cs), +hw: Gc.Le(w, 64n), h: N.Takers.now(k, m, N.Turn{g, q, s, Me.Bit(r), e, w}, o, ks, bs, xs, ts)) ->
  N.Takers.now(k, m, N.Turn{g, q, s, Me.Bit(r), e, w}, o, ks, cs, xs, ts):
  match k h:
    case 0n _:
      Unit{}
    case 1n+k Tuple{Inl{a}, more}:
      (Inl{a}, takers(k, 1n+m, g, q, s, e, w, o, l, r, ks, bs, cs, xs, ts, n, hw, more))
    case 1n+k Tuple{Inr{Inl{a}}, more}:
      (Inr{Inl{a}}, takers(k, 1n+m, g, q, s, e, w, o, l, r, ks, bs, cs, xs, ts, n, hw, more))
    case 1n+k Tuple{Inr{Inr{Tuple{+u, Tuple{a, Tuple{b, d}}}}}, more}:
      (Inr{Inr{(u, (a, (b, due(g, q, s, e, w, o, l, r, ks, bs, cs, u, n, hw, d))))}}, takers(k, 1n+m, g, q, s, e, w, o, l, r, ks, bs, cs, xs, ts, n, hw, more))

def min.left(a: Nat, b: Nat) -> Gc.Le(Nat.min(a, b), a):
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+a 1n+b:
      min.left(a, b)

def min.low(+w: Nat, +w0: Nat, +hw: Gc.Le(w, 64n)) -> Gc.Le(Nat.min(w, w0), 64n):
  K.le.trans(Nat.min(w, w0), w, 64n, min.left(w, w0), hw)

def deal(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Bool, +w0: Nat, +ts: List<&2, S.Task>, +ks: S.Cells, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: Ended(l, r, N.Prog.two(g), bs, cs), +hw: Gc.Le(w, 64n), h: N.Deal.now(N.Turn{g, q, s, Me.Bit(r), e, w}, o, w0, ts, ks, bs)) -> N.Deal.now(N.Turn{g, q, s, Me.Bit(r), e, w}, o, w0, ts, ks, cs):
  match h:
    case Tuple{+xs, Tuple{a, Tuple{+b, c}}}:
      (xs, (shows(xs, l, r, N.Prog.two(g), bs, cs, e, n, (%Equal.sym(Nat, List.length(&2, U32, xs), Nat.min(w, w0), b) : Gc.Le(_, 64n); min.low(w, w0, hw)), a), (b, takers(Nat.sub(w, o), o, g, q, s, e, w, o, l, r, ks, bs, cs, xs, ts, n, hw, c))))
