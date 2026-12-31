# The state stays, when the end of a lane changed only its words
# ==============================================================
#
# The clauses of lanes_now.bend on all tasks, all records and all lanes, on top of lanes_still_lane.bend and lanes_still_task.bend. The number o of the lanes that are done is not changed here.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/calls.bend as Nc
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
import ./lanes_sees.bend as Se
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

# The words of a lane
# -------------------

def Tasks() -> Data:
  List<&2, S.Task>

def echo(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Bool, +b: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +notes: List<&2, Gc.Spot>, +ts: Tasks(), +said: Nats(), +n: Ended(l, r, N.Prog.two(g), bs, cs), +hw: Gc.Le(w, 64n), +ho: Gc.Le(1n+l, o), +m: Q.Sim(b, r, N.Prog.two(g), v, u),
  h: N.Echo.now(N.Turn{g, q, s, Me.Bit(r), e, w}, o, N.Prog.two(g), v, bs, notes, ts, said)) -> N.Echo.now(N.Turn{g, q, s, Me.Bit(r), e, w}, o, N.Prog.two(g), u, cs, notes, ts, said):
  match h:
    case Inl{a}:
      Inl{Q.link(b, r, N.Prog.two(g), v, u, 104n, 0, m, {==}, {==}, a)}
    case Inr{Tuple{+id, Tuple{+i, Tuple{+x, Tuple{a1, Tuple{a2, Tuple{a3, Tuple{a4, Tuple{a5, Inl{Tuple{a6, Inl{a7}}}}}}}}}}}}:
      Inr{(id, (i, (x, (Q.link(b, r, N.Prog.two(g), v, u, 104n, U32.add(S.Bytes(id), U32.shln(i, 2n)), m, {==}, {==}, a1), (Q.link(b, r, N.Prog.two(g), v, u, 105n, x, m, {==}, {==}, a2), (a3, (a4, (a5, Inl{(a6, Inl{a7})}))))))))}
    case Inr{Tuple{+id, Tuple{+i, Tuple{+x, Tuple{a1, Tuple{a2, Tuple{a3, Tuple{a4, Tuple{a5, Inl{Tuple{a6, Inr{a7}}}}}}}}}}}}:
      Inr{(id, (i, (x, (Q.link(b, r, N.Prog.two(g), v, u, 104n, U32.add(S.Bytes(id), U32.shln(i, 2n)), m, {==}, {==}, a1), (Q.link(b, r, N.Prog.two(g), v, u, 105n, x, m, {==}, {==}, a2), (a3, (a4, (a5, Inl{(a6, Inr{taken(g, q, s, e, w, o, l, r, bs, cs, id, n, hw, ho, a7)})}))))))))}
    case Inr{Tuple{+id, Tuple{+i, Tuple{+x, Tuple{a1, Tuple{a2, Tuple{a3, Tuple{a4, Tuple{a5, Inr{a6}}}}}}}}}}:
      Inr{(id, (i, (x, (Q.link(b, r, N.Prog.two(g), v, u, 104n, U32.add(S.Bytes(id), U32.shln(i, 2n)), m, {==}, {==}, a1), (Q.link(b, r, N.Prog.two(g), v, u, 105n, x, m, {==}, {==}, a2), (a3, (a4, (a5, Inr{a6}))))))))}

def none(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +m: Q.Sim(b, r, two, v, u), h: N.Offers.none(two, v)) -> N.Offers.none(two, u):
  match h:
    case Tuple{+x, Tuple{+y, Tuple{a, Tuple{c, d}}}}:
      (x, (y, (Q.link(b, r, two, v, u, 44n, x, m, {==}, {==}, a), (Q.link(b, r, two, v, u, 45n, y, m, {==}, {==}, c), d))))

def free(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +notes: List<&2, Gc.Spot>, +wants: Nats(), +said: Nats(), +e: L.Memory.same(bs, cs), +m: Q.Sim(b, r, two, v, u), h: N.Lane.free(two, v, bs, notes, wants, said)) -> N.Lane.free(two, u, cs, notes, wants, said):
  match h:
    case Inl{Tuple{a, Tuple{c, d}}}:
      Inl{(Q.link(b, r, two, v, u, 17n, 0, m, {==}, {==}, a), (Q.link(b, r, two, v, u, 44n, 0, m, {==}, {==}, c), Q.link(b, r, two, v, u, 45n, 0, m, {==}, {==}, d)))}
    case Inr{Tuple{a, Tuple{+no, Tuple{+id, Tuple{+k, Tuple{+a1, Tuple{a2, Tuple{a3, Tuple{a4, Tuple{a5, Tuple{a6, Tuple{a7, a8}}}}}}}}}}}}:
      Inr{(Q.link(b, r, two, v, u, 17n, 4, m, {==}, {==}, a), (none(b, r, two, v, u, m, no), (id, (k, (a1, (Q.link(b, r, two, v, u, 20n, Gr.U(1n+k), m, {==}, {==}, a2), (L.entry(b, r, two, v, u, Nat.double(k), S.Bytes(id), m, L.entry.first(Nat.double(k), L.half.fit(k, a1)), a3), (a4, (a5, (a6,
        (L.note(bs, cs, id, 2, 0, e, a7), L.note(bs, cs, id, 3, 0, e, a8))))))))))))}

def piece(+g: N.Prog, +e: U32, +i: Nat, ks: S.Cells, +bs: Mm.Buffers, +cs: Mm.Buffers, +b: Bool, +r: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +p: U32, +k: U32, +c: U32, +busy: Bool, +m: Q.Sim(b, r, N.Prog.two(g), v, u), h: N.Piece.now(g, e, i, ks, bs, v, p, k, c, busy)) -> N.Piece.now(g, e, i, ks, cs, u, p, k, c, busy):
  match ks h:
    case S.Cells{_, _, _, _} Inl{Tuple{a, Tuple{+x, Tuple{a1, Tuple{Tuple{a2, a4}, Inl{a3}}}}}}:
      Inl{(Q.link(b, r, N.Prog.two(g), v, u, 86n, U32.inc(e), m, {==}, {==}, a), (x, (a1, ((a2, Q.control(b, r, N.Prog.two(g), v, u, 42n, S.Bytes(N.Space.old(x)), m, {==}, {==}, a4)), Inl{a3}))))}
    case S.Cells{_, _, _, _} Inl{Tuple{a, Tuple{+x, Tuple{a1, Tuple{Tuple{a2, a4}, Inr{a3}}}}}}:
      Inl{(Q.link(b, r, N.Prog.two(g), v, u, 86n, U32.inc(e), m, {==}, {==}, a), (x, (a1, ((a2, Q.control(b, r, N.Prog.two(g), v, u, 42n, S.Bytes(N.Space.old(x)), m, {==}, {==}, a4)), Inr{L.idle(N.Prog.nums(g), b, r, N.Prog.two(g), v, u, x, m, a3)}))))}
    case S.Cells{_, _, _, _} Inr{Tuple{a, a1}}:
      Inr{(L.made(b, r, N.Prog.two(g), v, u, e, m, a), a1)}

def has.free(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +notes: List<&2, Gc.Spot>, +wants: Nats(), +said: Nats(), -X: Data, +e: L.Memory.same(bs, cs), +m: Q.Sim(b, r, two, v, u), h: Gc.Alt(X, N.Lane.free(two, v, bs, notes, wants, said))) -> Gc.Alt(X, N.Lane.free(two, u, cs, notes, wants, said)):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{a}:
      Inr{free(b, r, two, v, u, bs, cs, notes, wants, said, e, m, a)}

def full(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +m: Q.Sim(b, r, two, v, u), h: N.Full.right(two, v)) -> N.Full.right(two, u):
  match h:
    case Inl{a}:
      Inl{Q.link(b, r, two, v, u, 87n, 0, m, {==}, {==}, a)}
    case Inr{a}:
      Inr{Q.link(b, r, two, v, u, 87n, 1, m, {==}, {==}, a)}

def has(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Bool, +b: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +ts: Tasks(), +said: Nats(), +ks: S.Cells, +p: U32, +k: U32, +c: U32, +i: Nat, +n: Ended(l, r, N.Prog.two(g), bs, cs), +hw: Gc.Le(w, 64n), +ho: Gc.Le(1n+l, o), +m: Q.Sim(b, r, N.Prog.two(g), v, u),
  h: N.Lane.has(N.Turn{g, q, s, Me.Bit(r), e, w}, g, e, o, ts, said, ks, bs, v, p, k, c, i)) -> N.Lane.has(N.Turn{g, q, s, Me.Bit(r), e, w}, g, e, o, ts, said, ks, cs, u, p, k, c, i):
  match h:
    case (a0, (a1, (a2, a3))):
      (full(b, r, N.Prog.two(g), v, u, m, a0), (echo(g, q, s, e, w, o, l, r, b, v, u, bs, cs, N.Cells.notes(ks), ts, said, n, hw, ho, m, a1), (has.free(b, r, N.Prog.two(g), v, u, bs, cs, N.Cells.notes(ks), S.Tasks.wants(ts), said, S.Yes(S.Nats.has(S.Tasks.lanes(ts), 1n+i)), memory(l, r, N.Prog.two(g), bs, cs, n), m, a2),
        piece(g, e, i, ks, bs, cs, b, r, v, u, p, k, c, S.Nats.has(S.Tasks.lanes(ts), 1n+i), m, a3))))

# the status of a lane is not 6: it stays, or it is 0 or 4 now
def right(+v: Mm.Buffers, +u: Mm.Buffers, m: Q.Status(v, u, 0n), h: N.Status.right(v)) -> N.Status.right(u):
  match m h:
    case Inl{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{x, _}}}}}} Tuple{+a, Tuple{b, c}}:
      (a, (Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, 0), Me.Read(v, 0, 0), Some{a}, x, b), c))
    case Inr{Tuple{_, Inl{x}}} _:
      (0, (x, {==}))
    case Inr{Tuple{_, Inr{x}}} _:
      (4, (x, {==}))

# whether the lane knows the epoch
def Knows(+t: N.Turn, +g: N.Prog, +e: U32, +o: Nat, +ts: Tasks(), +said: Nats(), +ks: S.Cells, +bs: Mm.Buffers, +v: Mm.Buffers, +p: U32, +k: U32, +c: U32, +i: Nat) -> Data:
  Gc.Alt(Gc.And(Hp.Ex(U32, x => Gc.And(S.Link.is(v, N.Prog.two(g), G.At.epoch(), x), S.Yes(U32.is_lt(x, e)))), Gc.And(N.Made.before(v, N.Prog.two(g), e), N.Piece.free(i, ks, p, k, c))), Gc.And(S.Link.is(v, N.Prog.two(g), G.At.epoch(), e), N.Lane.has(t, g, e, o, ts, said, ks, bs, v, p, k, c, i)))

def knows(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Bool, +b: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +ts: Tasks(), +said: Nats(), +ks: S.Cells, +p: U32, +k: U32, +c: U32, +i: Nat, +n: Ended(l, r, N.Prog.two(g), bs, cs), +hw: Gc.Le(w, 64n), +ho: Gc.Le(1n+l, o), +m: Q.Sim(b, r, N.Prog.two(g), v, u),
  h: Knows(N.Turn{g, q, s, Me.Bit(r), e, w}, g, e, o, ts, said, ks, bs, v, p, k, c, i)) -> Knows(N.Turn{g, q, s, Me.Bit(r), e, w}, g, e, o, ts, said, ks, cs, u, p, k, c, i):
  match h:
    case Inl{Tuple{Tuple{+x, Tuple{a, a1}}, Tuple{a2, a3}}}:
      Inl{((x, (Q.link(b, r, N.Prog.two(g), v, u, 47n, x, m, {==}, {==}, a), a1)), (L.made(b, r, N.Prog.two(g), v, u, e, m, a2), a3))}
    case Inr{Tuple{a, a1}}:
      Inr{(Q.link(b, r, N.Prog.two(g), v, u, 47n, e, m, {==}, {==}, a), has(g, q, s, e, w, o, l, r, b, v, u, bs, cs, ts, said, ks, p, k, c, i, n, hw, ho, m, a1))}

def lane(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Bool, +v: Mm.Buffers, +bs: Mm.Buffers, +cs: Mm.Buffers, +ts: Tasks(), +said: Nats(), +ks: S.Cells, +p: U32, +k: U32, +c: U32, +i: Nat, +n: Ended(l, r, N.Prog.two(g), bs, cs), +hw: Gc.Le(w, 64n), +ho: Gc.Le(1n+l, o), +x: N.Status.right(v),
  h: Knows(N.Turn{g, q, s, Me.Bit(r), e, w}, g, e, o, ts, said, ks, bs, v, p, k, c, i), z: Q.Seen(Nat.is_eq(1n+i, l), r, 1n+i, N.Prog.two(g), v, cs)) -> Hp.Ex(Mm.Buffers, u => Gc.And(Gc.And(S.View.of(cs, 1n+i, N.Prog.two(g), u), N.Status.right(u)), Knows(N.Turn{g, q, s, Me.Bit(r), e, w}, g, e, o, ts, said, ks, cs, u, p, k, c, i))):
  match z:
    case (+u, (vw, +m)):
      (u, ((vw, right(v, u, Q.status(Nat.is_eq(1n+i, l), r, N.Prog.two(g), v, u, m), x)), knows(g, q, s, e, w, o, l, r, Nat.is_eq(1n+i, l), v, u, bs, cs, ts, said, ks, p, k, c, i, n, hw, ho, m, h)))

def lanes(j: Nat, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, +ts: Tasks(), +said: Nats(), +ks: S.Cells, +p: U32, +k: U32, +c: U32, +n: Ended(l, r, N.Prog.two(g), bs, cs), +hw: Gc.Le(w, 64n), +ho: Gc.Le(1n+l, o), +hj: Gc.Le(1n+j, 64n), h: N.Lanes.now(j, N.Turn{g, q, s, Me.Bit(r), e, w}, g, e, o, ts, said, ks, bs, p, k, c)) ->
  N.Lanes.now(j, N.Turn{g, q, s, Me.Bit(r), e, w}, g, e, o, ts, said, ks, cs, p, k, c):
  match j hj h:
    case 0n _ _:
      Unit{}
    case 1n++i +hj Tuple{Tuple{+v, Tuple{Tuple{+vw, +x}, a}}, more}:
      +hi = {K.le.trans(1n+i, 2n+i, 64n, K.le.succ(1n+i, 1n+i, K.le.refl(1n+i)), hj) : Gc.Le(1n+i, 64n)}
      (lane(g, q, s, e, w, o, l, r, v, bs, cs, ts, said, ks, p, k, c, i, n, hw, ho, x, a, seen(l, r, N.Prog.two(g), bs, cs, n, 1n+i, v, K.le.lt(1n+i, 64n, hj), vw)), lanes(i, g, q, s, e, w, o, l, r, bs, cs, ts, said, ks, p, k, c, n, hw, ho, hi, more))

# The records
# -----------

def linked(+b: Bool, +r: Bool, +two: Nat, +i: Nat, +v: Mm.Buffers, +cs: Mm.Buffers, +q: Nat, +x: U32, +hq: Gc.Le(1n+q, 128n), +nl: {b && Q.Is.link(r, q) == False{} : Bool}, h: S.Link.is(v, two, Gr.U(q), x), z: Q.Seen(b, r, i, two, v, cs)) -> N.Lane.link(cs, two, i, Gr.U(q), x):
  match z:
    case (+u, (vw, +m)):
      (u, (vw, Q.link.at(b, r, two, v, u, q, x, m, hq, nl, h)))

def lane.link(+l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +i: Nat, +q: Nat, +x: U32, +n: Ended(l, r, two, bs, cs), +hi: {Nat.is_lt(i, 64n) == True{} : Bool}, +hq: Gc.Le(1n+q, 128n), +nl: {Nat.is_eq(i, l) && Q.Is.link(r, q) == False{} : Bool}, h: N.Lane.link(bs, two, i, Gr.U(q), x)) -> N.Lane.link(cs, two, i, Gr.U(q), x):
  match h:
    case (+v, (+vw, a)):
      linked(Nat.is_eq(i, l), r, two, i, v, cs, q, x, hq, nl, a, seen(l, r, two, bs, cs, n, i, v, hi, vw))

def word(+l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: U32, +o: Nat, +id: Nat, +i: U32, +x: U32, +n: Ended(l, r, two, bs, cs), h: N.Word.comes(bs, two, e, o, id, i, x)) -> N.Word.comes(cs, two, e, o, id, i, x):
  match h:
    case Inl{a}:
      Inl{L.note(bs, cs, id, i, x, memory(l, r, two, bs, cs, n), a)}
    case Inr{Tuple{+m, Tuple{a1, Tuple{+a2, Tuple{a3, Tuple{a4, a5}}}}}}:
      +hm = {K.le.lt(m, 64n, a2) : {Nat.is_lt(m, 64n) == True{} : Bool}}
      Inr{(m, (a1, (a2, (lane.link(l, r, two, bs, cs, m, 47n, e, n, hm, {==}, Q.loose.no(Nat.is_eq(m, l), Q.Is.link(r, 47n), {==}), a3), (lane.link(l, r, two, bs, cs, m, 104n, U32.add(S.Bytes(id), U32.shln(i, 2n)), n, hm, {==}, Q.loose.no(Nat.is_eq(m, l), Q.Is.link(r, 104n), {==}), a4),
        lane.link(l, r, two, bs, cs, m, 105n, x, n, hm, {==}, Q.loose.no(Nat.is_eq(m, l), Q.Is.link(r, 105n), {==}), a5))))))}

def said(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Bool, ks: S.Cells, +bs: Mm.Buffers, +cs: Mm.Buffers, x: S.Said, +n: Ended(l, r, N.Prog.two(g), bs, cs), h: N.Said.now(N.Turn{g, q, s, Me.Bit(r), e, w}, o, ks, bs, x)) -> N.Said.now(N.Turn{g, q, s, Me.Bit(r), e, w}, o, ks, cs, x):
  match ks x h:
    case S.Cells{_, _, _, _} S.Said{+id, _, _} Tuple{a1, Tuple{a2, a3}}:
      (word(l, r, N.Prog.two(g), bs, cs, e, o, id, U32.add(2, Me.Bit(r)), 2, n, a1), (word(l, r, N.Prog.two(g), bs, cs, e, 0n, id, U32.add(2, N.Other(Me.Bit(r))), 2, n, a2), a3))

def saids(ss: List<&2, S.Said>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Bool, +ks: S.Cells, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: Ended(l, r, N.Prog.two(g), bs, cs), h: N.Saids.now(ss, N.Turn{g, q, s, Me.Bit(r), e, w}, o, ks, bs)) -> N.Saids.now(ss, N.Turn{g, q, s, Me.Bit(r), e, w}, o, ks, cs):
  match ss h:
    case Nil{} _:
      Unit{}
    case Con{x, rest} Tuple{a, more}:
      (said(g, q, s, e, w, o, l, r, ks, bs, cs, x, n, a), saids(rest, g, q, s, e, w, o, l, r, ks, bs, cs, n, more))

# The tasks
# ---------

# each lane that has a place is one of the 64
def low.if(b: Bool, +k: Nat, +l: Nat, +p: S.Space, +z: S.Space, +rest: List<&2, S.Lane>, +e: {Nat.is_eq(k, l) == b : Bool}, +a: Gc.Le(1n+k, 64n), h: {Bool.pick(Maybe<&2, S.Space>, b, Some{z}, S.Spaces.of(rest, l)) == Some{p} : Maybe<&2, S.Space>}, next: {S.Spaces.of(rest, l) == Some{p} : Maybe<&2, S.Space>} -> {Nat.is_lt(l, 64n) == True{} : Bool}) -> {Nat.is_lt(l, 64n) == True{} : Bool}:
  match b:
    case True{}:
      %K.eq.nat(k, l, e) : {Nat.is_lt(_, 64n) == True{} : Bool}
      K.le.lt(k, 64n, a)
    case False{}:
      next(h)

def low(ss: List<&2, S.Lane>, +y: Rt.Layout, +l: Nat, +p: S.Space, h: N.Spaces.order(ss, y), e: {S.Spaces.of(ss, l) == Some{p} : Maybe<&2, S.Space>}) -> {Nat.is_lt(l, 64n) == True{} : Bool}:
  match ss h:
    case Nil{} _:
      K.none.some(S.Space, ({Nat.is_lt(l, 64n) == True{} : Bool}), p, e)
    case Con{S.Lane{+k, S.Space{+z1, +z2, +z3, +z4, +z5, +z6}}, +rest} Tuple{Tuple{+a, _}, +more}:
      low.if(Nat.is_eq(k, l), k, l, p, S.Space{z1, z2, z3, z4, z5, z6}, rest, {==}, a, e, f => low(rest, y, l, p, more, f))

# what the lane has that goes on with the call c
def At.goes(+g: N.Prog, +e: U32, +said: Nats(), +ks: S.Cells, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: L.Entries(), +v: Mm.Buffers) -> Data:
  Gc.And(S.Link.is(v, N.Prog.two(g), G.At.epoch(), e), Gc.And(Gc.And(S.Link.is(v, N.Prog.two(g), 17, S.Doing(l, own)), Gc.And(N.Own.place(own, v, N.Prog.two(g)), N.Ready.of(v, N.Prog.two(g), own, es, said))),
    Hp.Ex(S.Space, s => Gc.And({S.Spaces.of(N.Cells.lanes(ks), l) == Some{s} : Maybe<&2, S.Space>}, Gc.Alt(N.Lane.goes(g, l, own, c, es, ks, s, v), N.Lane.comes(g, l, own, c, es, ks, s, v))))))

def goes.lane(+g: N.Prog, +e: U32, +said: Nats(), +ks: S.Cells, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: L.Entries(), +v: Mm.Buffers, +y: Rt.Layout, +ord: N.Spaces.order(N.Cells.lanes(ks), y), h: At.goes(g, e, said, ks, l, own, c, es, v)) -> {Nat.is_lt(l, 64n) == True{} : Bool}:
  match h:
    case (_, (_, (+p, (+a, _)))):
      low(N.Cells.lanes(ks), y, l, p, ord, a)

def goes.view(+g: N.Prog, +e: U32, +said: Nats(), +ks: S.Cells, +i: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: L.Entries(), +b: Bool, +r: Bool, +v: Mm.Buffers, +u: Mm.Buffers, +m: Q.Sim(b, r, N.Prog.two(g), v, u), h: At.goes(g, e, said, ks, i, own, c, es, v)) -> At.goes(g, e, said, ks, i, own, c, es, u):
  match h:
    case Tuple{a1, Tuple{Tuple{a2, Tuple{a3, a4}}, Tuple{+p, Tuple{a5, Inl{a6}}}}}:
      (Q.link(b, r, N.Prog.two(g), v, u, 47n, e, m, {==}, {==}, a1), ((Q.link(b, r, N.Prog.two(g), v, u, 17n, S.Doing(i, own), m, {==}, {==}, a2), (L.place(own, b, r, N.Prog.two(g), v, u, m, a3), L.ready(b, r, N.Prog.two(g), v, u, own, es, said, m, a4))), (p, (a5, Inl{T.goes(g, i, own, c, es, ks, p, b, r, v, u, m, a6)}))))
    case Tuple{a1, Tuple{Tuple{a2, Tuple{a3, a4}}, Tuple{+p, Tuple{a5, Inr{a6}}}}}:
      (Q.link(b, r, N.Prog.two(g), v, u, 47n, e, m, {==}, {==}, a1), ((Q.link(b, r, N.Prog.two(g), v, u, 17n, S.Doing(i, own), m, {==}, {==}, a2), (L.place(own, b, r, N.Prog.two(g), v, u, m, a3), L.ready(b, r, N.Prog.two(g), v, u, own, es, said, m, a4))), (p, (a5, Inr{T.comes(g, i, own, c, es, ks, p, b, r, v, u, m, a6)}))))

def goes.seen(+g: N.Prog, +e: U32, +said: Nats(), +ks: S.Cells, +i: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: L.Entries(), +b: Bool, +r: Bool, +v: Mm.Buffers, +cs: Mm.Buffers, h: At.goes(g, e, said, ks, i, own, c, es, v), z: Q.Seen(b, r, i, N.Prog.two(g), v, cs)) -> Hp.Ex(Mm.Buffers, u => Gc.And(S.View.of(cs, i, N.Prog.two(g), u), At.goes(g, e, said, ks, i, own, c, es, u))):
  match z:
    case (+u, (vw, +m)):
      (u, (vw, goes.view(g, e, said, ks, i, own, c, es, b, r, v, u, m, h)))

def goes(+g: N.Prog, +e: U32, +said: Nats(), +ks: S.Cells, +l: Nat, +r: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, u: S.Task, +n: Ended(l, r, N.Prog.two(g), bs, cs), +y: Rt.Layout, +ord: N.Spaces.order(N.Cells.lanes(ks), y), h: N.Task.goes(g, e, said, ks, bs, u)) -> N.Task.goes(g, e, said, ks, cs, u):
  match u h:
    case S.Task{+own, S.Hand.runs{+i}, S.Point.call{+c}, +es} Tuple{a, Tuple{+v, Tuple{+vw, +x}}}:
      (a, goes.seen(g, e, said, ks, i, own, c, es, Nat.is_eq(i, l), r, v, cs, x, seen(l, r, N.Prog.two(g), bs, cs, n, i, v, goes.lane(g, e, said, ks, i, own, c, es, v, y, ord, x), vw)))
    case S.Task{_, S.Hand.runs{_}, S.Point.waits{_, _, _, _}, _} h:
      h
    case S.Task{_, S.Hand.leaves{_}, _, _} h:
      h
    case S.Task{_, S.Hand.left{}, _, _} h:
      h
    case S.Task{_, S.Hand.parks{}, _, _} h:
      h

def At.leaves(+g: N.Prog, +c: U32, +e: U32, +said: Nats(), +ks: S.Cells, +l: Nat, +own: Maybe<&2, S.Own>, +id: Nat, +o: S.Offer, +q: Nc.Beside, +fs: S.Frames(), +es: L.Entries(), +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And(S.Link.is(v, N.Prog.two(g), G.At.epoch(), e), N.Ready.of(v, N.Prog.two(g), own, es, said)), Gc.And(Gc.And(N.Left.at(ks, v, c, S.Task{own, S.Hand.leaves{l}, S.Point.waits{id, o, q, fs}, es}), S.Note.is(v, id, U32.add(6, N.Other(c)), 0)),
    Hp.Ex(S.Space, s => Gc.And({S.Spaces.of(N.Cells.lanes(ks), l) == Some{s} : Maybe<&2, S.Space>}, N.Lane.leaves(g, l, own, es, q, fs, id, ks, s, v)))))

def leaves.lane(+g: N.Prog, +c: U32, +e: U32, +said: Nats(), +ks: S.Cells, +l: Nat, +own: Maybe<&2, S.Own>, +id: Nat, +o: S.Offer, +q: Nc.Beside, +fs: S.Frames(), +es: L.Entries(), +v: Mm.Buffers, +y: Rt.Layout, +ord: N.Spaces.order(N.Cells.lanes(ks), y), h: At.leaves(g, c, e, said, ks, l, own, id, o, q, fs, es, v)) -> {Nat.is_lt(l, 64n) == True{} : Bool}:
  match h:
    case (_, (_, (+p, (+a, _)))):
      low(N.Cells.lanes(ks), y, l, p, ord, a)

def leaves.seen(+g: N.Prog, +c: U32, +e: U32, +said: Nats(), +ks: S.Cells, +i: Nat, +own: Maybe<&2, S.Own>, +id: Nat, +o: S.Offer, +q: Nc.Beside, +fs: S.Frames(), +es: L.Entries(), +b: Bool, +r: Bool, +v: Mm.Buffers, +cs: Mm.Buffers, h: At.leaves(g, c, e, said, ks, i, own, id, o, q, fs, es, v), z: Q.Seen(b, r, i, N.Prog.two(g), v, cs)) ->
  Hp.Ex(Mm.Buffers, u => Gc.And(S.View.of(cs, i, N.Prog.two(g), u), At.leaves(g, c, e, said, ks, i, own, id, o, q, fs, es, u))):
  match h z:
    case Tuple{Tuple{a1, a2}, Tuple{Tuple{a3, a4}, Tuple{+p, Tuple{a5, a6}}}} Tuple{+u, Tuple{vw, +m}}:
      +two = {N.Prog.two(g) : Nat}
      +x = Q.memory(b, r, two, v, u, m)
      (u, (vw, ((Q.link(b, r, two, v, u, 47n, e, m, {==}, {==}, a1), L.ready(b, r, two, v, u, own, es, said, m, a2)), ((L.left.at(ks, v, u, c, S.Task{own, S.Hand.leaves{i}, S.Point.waits{id, o, q, fs}, es}, x, a3), L.note(v, u, id, U32.add(6, N.Other(c)), 0, x, a4)),
        (p, (a5, T.leaves(g, i, own, es, q, fs, id, ks, p, b, r, v, u, m, a6)))))))

def leaves(+g: N.Prog, +c: U32, +e: U32, +said: Nats(), +ks: S.Cells, +l: Nat, +r: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, u: S.Task, +n: Ended(l, r, N.Prog.two(g), bs, cs), +y: Rt.Layout, +ord: N.Spaces.order(N.Cells.lanes(ks), y), h: N.Task.leaves(g, c, e, said, ks, bs, u)) -> N.Task.leaves(g, c, e, said, ks, cs, u):
  match u h:
    case S.Task{+own, S.Hand.leaves{+i}, S.Point.waits{+id, +o, +q, +fs}, +es} Tuple{a, Tuple{a1, Tuple{+v, Tuple{+vw, +x}}}}:
      (a, (a1, leaves.seen(g, c, e, said, ks, i, own, id, o, q, fs, es, Nat.is_eq(i, l), r, v, cs, x, seen(l, r, N.Prog.two(g), bs, cs, n, i, v, leaves.lane(g, c, e, said, ks, i, own, id, o, q, fs, es, v, y, ord, x), vw))))
    case S.Task{_, S.Hand.leaves{_}, S.Point.call{_}, _} h:
      h
    case S.Task{_, S.Hand.runs{_}, _, _} h:
      h
    case S.Task{_, S.Hand.left{}, _, _} h:
      h
    case S.Task{_, S.Hand.parks{}, _, _} h:
      h

def left(+c: U32, +ks: S.Cells, +bs: Mm.Buffers, +cs: Mm.Buffers, u: S.Task, +e: L.Memory.same(bs, cs), h: N.Task.left(c, ks, bs, u)) -> N.Task.left(c, ks, cs, u):
  match u h:
    case S.Task{+own, S.Hand.left{}, S.Point.waits{+id, +o, +q, +fs}, +es} Tuple{a, Tuple{a1, a2}}:
      (a, (a1, L.left.at(ks, bs, cs, c, S.Task{own, S.Hand.left{}, S.Point.waits{id, o, q, fs}, es}, e, a2)))
    case S.Task{_, S.Hand.left{}, S.Point.call{_}, _} h:
      h
    case S.Task{_, S.Hand.runs{_}, _, _} h:
      h
    case S.Task{_, S.Hand.leaves{_}, _, _} h:
      h
    case S.Task{_, S.Hand.parks{}, _, _} h:
      h

def parks.seen(+g: N.Prog, +said: Nats(), +ks: S.Cells, +id: Nat, +q: Nc.Beside, +fs: S.Frames(), +es: L.Entries(), +b: Bool, +r: Bool, +v: Mm.Buffers, +cs: Mm.Buffers, h: Hp.Ex(S.Space, s => Gc.And({S.Spaces.of(N.Cells.lanes(ks), 0n) == Some{s} : Maybe<&2, S.Space>}, N.Root.parks(g, es, q, fs, id, said, ks, s, v))), z: Q.Seen(b, r, 0n, N.Prog.two(g), v, cs)) ->
  Hp.Ex(Mm.Buffers, u => Gc.And(S.View.of(cs, 0n, N.Prog.two(g), u), Hp.Ex(S.Space, s => Gc.And({S.Spaces.of(N.Cells.lanes(ks), 0n) == Some{s} : Maybe<&2, S.Space>}, N.Root.parks(g, es, q, fs, id, said, ks, s, u))))):
  match h z:
    case Tuple{+p, Tuple{a, c}} Tuple{+u, Tuple{vw, +m}}:
      (u, (vw, (p, (a, T.parks(g, es, q, fs, id, said, ks, p, b, r, v, u, m, c)))))

def parks(+g: N.Prog, +said: Nats(), +ks: S.Cells, +l: Nat, +r: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, u: S.Task, +n: Ended(l, r, N.Prog.two(g), bs, cs), h: N.Task.parks(g, said, ks, bs, u)) -> N.Task.parks(g, said, ks, cs, u):
  match u h:
    case S.Task{None{}, S.Hand.parks{}, S.Point.waits{+id, _, +q, +fs}, +es} Tuple{a, Tuple{a1, Tuple{+v, Tuple{+vw, x}}}}:
      (a, (a1, parks.seen(g, said, ks, id, q, fs, es, Nat.is_eq(0n, l), r, v, cs, x, seen(l, r, N.Prog.two(g), bs, cs, n, 0n, v, {==}, vw))))
    case S.Task{None{}, S.Hand.parks{}, S.Point.call{_}, _} h:
      h
    case S.Task{None{}, S.Hand.runs{_}, _, _} h:
      h
    case S.Task{None{}, S.Hand.leaves{_}, _, _} h:
      h
    case S.Task{None{}, S.Hand.left{}, _, _} h:
      h
    case S.Task{Some{_}, _, _, _} h:
      h

def task(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Bool, +said: Nats(), +ks: S.Cells, +bs: Mm.Buffers, +cs: Mm.Buffers, +u: S.Task, +n: Ended(l, r, N.Prog.two(g), bs, cs), +hw: Gc.Le(w, 64n), +y: Rt.Layout, +ord: N.Spaces.order(N.Cells.lanes(ks), y), h: N.Task.now(N.Turn{g, q, s, Me.Bit(r), e, w}, o, said, ks, bs, u)) -> N.Task.now(N.Turn{g, q, s, Me.Bit(r), e, w}, o, said, ks, cs, u):
  match h:
    case Inl{a}:
      Inl{goes(g, e, said, ks, l, r, bs, cs, u, n, y, ord, a)}
    case Inr{Inl{a}}:
      Inr{Inl{due(g, q, s, e, w, o, l, r, ks, bs, cs, u, n, hw, a)}}
    case Inr{Inr{Inl{a}}}:
      Inr{Inr{Inl{leaves(g, Me.Bit(r), e, said, ks, l, r, bs, cs, u, n, y, ord, a)}}}
    case Inr{Inr{Inr{Inl{a}}}}:
      Inr{Inr{Inr{Inl{leaves(g, N.Other(Me.Bit(r)), e, said, ks, l, r, bs, cs, u, n, y, ord, a)}}}}
    case Inr{Inr{Inr{Inr{Inl{Tuple{a, c}}}}}}:
      Inr{Inr{Inr{Inr{Inl{(left(Me.Bit(r), ks, bs, cs, u, memory(l, r, N.Prog.two(g), bs, cs, n), a), left(N.Other(Me.Bit(r)), ks, bs, cs, u, memory(l, r, N.Prog.two(g), bs, cs, n), c))}}}}}
    case Inr{Inr{Inr{Inr{Inr{a}}}}}:
      Inr{Inr{Inr{Inr{Inr{parks(g, said, ks, l, r, bs, cs, u, n, a)}}}}}

def tasks(ts: Tasks(), +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Bool, +said: Nats(), +ks: S.Cells, +bs: Mm.Buffers, +cs: Mm.Buffers, +n: Ended(l, r, N.Prog.two(g), bs, cs), +hw: Gc.Le(w, 64n), +y: Rt.Layout, +ord: N.Spaces.order(N.Cells.lanes(ks), y), h: N.Tasks.now(ts, N.Turn{g, q, s, Me.Bit(r), e, w}, o, said, ks, bs)) ->
  N.Tasks.now(ts, N.Turn{g, q, s, Me.Bit(r), e, w}, o, said, ks, cs):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{+u, rest} Tuple{a, more}:
      (task(g, q, s, e, w, o, l, r, said, ks, bs, cs, u, n, hw, y, ord, a), tasks(rest, g, q, s, e, w, o, l, r, said, ks, bs, cs, n, hw, y, ord, more))

def real(+y: Rt.Layout, ks: S.Cells, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: L.Memory.same(bs, cs), h: N.Cells.real(y, bs, ks)) -> N.Cells.real(y, cs, ks):
  match ks h:
    case S.Cells{_, _, _, _} Tuple{a, Tuple{+x, Tuple{a1, a2}}}:
      (a, (x, (Equal.trans(Maybe<&2, U32>, W.Size(cs, 1), W.Size(bs, 1), Some{x}, Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, m => W.Size.of(m), Mm.Buffers.at(cs, 1), Mm.Buffers.at(bs, 1), e), a1), a2)))

# WHAT THE TASKS, THE VALUES AND THE OTHER LANES HAVE STAYS. l: the lane that ended is one of the first o
def others(+g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +e: U32, +w: Nat, +o: Nat, +l: Nat, +r: Bool, +a: S.All, +us: Tasks(), +ks: S.Cells, +bs: Mm.Buffers, +cs: Mm.Buffers, +p: U32, +k: U32, +c: U32, +n: Ended(l, r, N.Prog.two(g), bs, cs), +hw: Gc.Le(w, 64n), +ho: Gc.Le(1n+l, o),
  h: N.Others.now(N.Turn{g, q, s, Me.Bit(r), e, w}, o, a, us, ks, bs, p, k, c)) -> N.Others.now(N.Turn{g, q, s, Me.Bit(r), e, w}, o, a, us, ks, cs, p, k, c):
  match h:
    case (((a1, (a2, a0)), (+a3, a4)), (a5, (a6, ((a7, (a8, a9)), (b1, b2))))):
      +two = {N.Prog.two(g) : Nat}
      +x = memory(l, r, two, bs, cs, n)
      +vs = {S.Said.ids(N.All.said(a)) : Nats()}
      +ts = {N.All.tasks(a) : Tasks()}
      (((a1, (real(N.Prog.layout(g), ks, bs, cs, x, a2), Se.cells.same(N.Prog.nums(g), N.Prog.marks(g), bs, cs, ks, L.back(bs, cs, 1, x), a0))), (a3, a4)), (tasks(us, g, q, s, e, w, o, l, r, vs, ks, bs, cs, n, hw, N.Prog.layout(g), a3, a5), (saids(N.All.said(a), g, q, s, e, w, o, l, r, ks, bs, cs, n, a6),
        ((L.quiets(S.Tasks.wants(ts), vs, bs, cs, x, a7), (opens(N.Tasks.open(ts), g, q, s, e, w, o, l, r, List.append(&2, Nat, S.Tasks.owns(ts), vs), bs, cs, n, hw, ho, a8), L.flags(List.append(&2, Nat, S.Tasks.owns(ts), N.Tasks.open(ts)), N.Tasks.lefts(ts), bs, cs, x, a9))),
          (echo(g, q, s, e, w, o, l, r, Nat.is_eq(0n, l), bs, cs, bs, cs, N.Cells.notes(ks), ts, vs, n, hw, ho, first(l, r, two, bs, cs, n), b1), lanes(63n, g, q, s, e, w, o, l, r, bs, cs, ts, vs, ks, p, k, c, n, hw, ho, {==}, b2))))))
