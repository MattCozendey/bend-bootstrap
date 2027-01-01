# The start of a lane: the words of the boards of the others
# ==========================================================
#
# N.Lined of every lane stays: no clause of a board speaks of the clock.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/divide.bend as Dv
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_links.bend as Li
import ./lanes_rest_lines.bend as Rl
import ./lanes_hush.bend as Q
import ./lanes_hush_state.bend as A

# b: whether it is the lane that wrote
def link(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +q: Nat, +x: U32, +m: Q.Sim(b, r, two, v, u), +hq: Gc.Le(1n+q, 128n), +nl: {Q.Is.link(r, q) == False{} : Bool}, h: S.Link.is(v, two, Gr.U(q), x)) -> S.Link.is(u, two, Gr.U(q), x):
  Q.link(b, r, two, v, u, q, x, m, hq, nl, h)

def none(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +m: Q.Sim(b, r, two, v, u), h: N.Offers.none(two, v)) -> N.Offers.none(two, u):
  match h:
    case Tuple{+x, Tuple{+y, Tuple{c, Tuple{d, t}}}}:
      (x, (y, (link(b, r, two, v, u, 44n, x, m, {==}, {==}, c), (link(b, r, two, v, u, 45n, y, m, {==}, {==}, d), t))))

def still(j: Nat, +b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +m: Q.Sim(b, r, two, v, u), h: N.Lane.still(j, v, two)) -> N.Lane.still(j, u, two):
  match j h:
    case 0n Tuple{x, y}:
      (link(b, r, two, v, u, 17n, 0, m, {==}, {==}, x), none(b, r, two, v, u, m, y))
    case 1n+_ Tuple{x, Tuple{y, z}}:
      (link(b, r, two, v, u, 17n, 0, m, {==}, {==}, x), (link(b, r, two, v, u, 44n, 0, m, {==}, {==}, y), link(b, r, two, v, u, 45n, 0, m, {==}, {==}, z)))

def place.low(b: Bool, +k: Nat, +h: Gc.Le(k, 8n)) -> Gc.Le(1n+Bt.Place(b, k), 128n):
  match b:
    case True{}:
      K.le.trans(k, 8n, 13n, h, {==})
    case False{}:
      K.le.trans(k, 8n, 18n, h, {==})

def entry.low(+i: Nat, +f: Nat, +h: Gc.Le(1n+Nat.add(i, f), 8n)) -> Gc.Le(1n+Nat.add(64n, Nat.double(Nat.add(i, f))), 128n):
  K.le.trans(Nat.double(Nat.add(i, f)), 16n, 63n, K.double.le(Nat.add(i, f), 8n, K.le.trans(Nat.add(i, f), 1n+Nat.add(i, f), 8n, K.le.succ(Nat.add(i, f), Nat.add(i, f), K.le.refl(Nat.add(i, f))), h)), {==})

def first.low(+i: Nat, +f: Nat, h: Gc.Le(1n+Nat.add(i, f), 8n)) -> Gc.Le(1n+i, 8n):
  K.le.trans(1n+i, 1n+Nat.add(i, f), 8n, K.le.add(i, f), h)

def rows(n: Nat, +i: Nat, +f: Nat, +b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +c: Bool, +m: Q.Sim(b, r, two, v, u), h: N.Rows(n, i, f, v, two, c)) -> N.Rows(n, i, f, u, two, c):
  match n h:
    case 0n _:
      Unit{}
    case 1n+p Tuple{Tuple{+y, Tuple{a, Tuple{d, Tuple{g, +k}}}}, t}:
      ((y, (link(b, r, two, v, u, Nat.add(64n, Nat.double(Nat.add(i, f))), y, m, entry.low(i, f, k), {==}, a), (link(b, r, two, v, u, Bt.Place(c, 1n+i), y, m, place.low(c, 1n+i, first.low(i, f, k)), A.place.no(c, r, 1n+i), d), (g, k)))), rows(p, 1n+i, f, b, r, two, v, u, c, m, t))

def Line(+v: Mm.Buffers, +two: Nat, +b: U32, +e: U32, +j: Nat) -> Data:
  Hp.Ex(U32, w => Gc.And(S.Link.is(v, two, Gr.U(Bt.Place(U32.is_eq(b, 1), 0n)), w),
    Gc.Alt({U32.is_eq(U32.shrn(w, 16n), U32.and(e, 65535)) == False{} : Bool}, Gc.And(Gc.Alt({As.Free(w) == False{} : Bool}, N.Lane.still(j, v, two)), Gc.And(Hp.Ex(Nat, f => Gc.And(S.Link.is(v, two, 44, Gr.U(f)), N.Rows(As.Open(w), 0n, f, v, two, U32.is_eq(b, 1)))), N.First.pages(j, w))))))

def free(+j: Nat, +w: U32, +b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +m: Q.Sim(b, r, two, v, u), h: Gc.Alt({As.Free(w) == False{} : Bool}, N.Lane.still(j, v, two))) -> Gc.Alt({As.Free(w) == False{} : Bool}, N.Lane.still(j, u, two)):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{a}:
      Inr{still(j, b, r, two, v, u, m, a)}

def line(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +c: U32, +ep: U32, +j: Nat, +m: Q.Sim(b, r, two, v, u), h: Line(v, two, c, ep, j)) -> Line(u, two, c, ep, j):
  match h:
    case Tuple{+w, Tuple{a, Inl{d}}}:
      (w, (link(b, r, two, v, u, Bt.Place(U32.is_eq(c, 1), 0n), w, m, place.low(U32.is_eq(c, 1), 0n, {==}), A.place.no(U32.is_eq(c, 1), r, 0n), a), Inl{d}))
    case Tuple{+w, Tuple{a, Inr{Tuple{d, Tuple{Tuple{+f, Tuple{g, t}}, q}}}}}:
      (w, (link(b, r, two, v, u, Bt.Place(U32.is_eq(c, 1), 0n), w, m, place.low(U32.is_eq(c, 1), 0n, {==}), A.place.no(U32.is_eq(c, 1), r, 0n), a),
        Inr{(free(j, w, b, r, two, v, u, m, d), ((f, (link(b, r, two, v, u, 44n, Gr.U(f), m, {==}, {==}, g), rows(As.Open(w), 0n, f, b, r, two, v, u, U32.is_eq(c, 1), m, t))), q))}))

def lined.seen(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +cs: Mm.Buffers, +c: U32, +ep: U32, +j: Nat, h: Line(v, two, c, ep, j), z: Q.Seen(b, r, j, two, v, cs)) -> N.Lined(cs, two, c, ep, j):
  match z:
    case Tuple{+u, Tuple{+uw, +m}}:
      (u, (uw, line(b, r, two, v, u, c, ep, j, m, h)))

# LEMMA
def lined(+l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +c: U32, +ep: U32, +j: Nat, +n: A.Ended(l, r, two, bs, cs), +hj: {Nat.is_lt(j, 64n) == True{} : Bool}, h: N.Lined(bs, two, c, ep, j)) -> N.Lined(cs, two, c, ep, j):
  match h:
    case Tuple{+v, Tuple{+vw, x}}:
      lined.seen(Nat.is_eq(j, l), r, two, v, cs, c, ep, j, x, A.seen(l, r, two, bs, cs, n, j, v, hj, vw))

# LEMMA
def lines(n: Nat, +k: Nat, +l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +c: U32, +ep: U32, +n1: A.Ended(l, r, two, bs, cs), +rm: Gc.Le(n, Nat.sub(64n, k)), h: N.Lines(n, k, bs, two, c, ep)) -> N.Lines(n, k, cs, two, c, ep):
  match n rm h:
    case 0n _ _:
      Unit{}
    case 1n++p +rm Tuple{a, t}:
      (lined(l, r, two, bs, cs, c, ep, k, n1, K.le.lt(k, 64n, Rl.room.one(p, 64n, k, rm)), a), lines(p, 1n+k, l, r, two, bs, cs, c, ep, n1, Rl.room.next(p, 64n, k, rm), t))

# LEMMA. The lanes from o on, up to w0
def behind(+o: Nat, +w0: Nat, +l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +c: U32, +ep: U32, +n: A.Ended(l, r, two, bs, cs), +hw: Gc.Le(w0, 64n), h: N.Lines(Nat.sub(w0, o), o, bs, two, c, ep)) -> N.Lines(Nat.sub(w0, o), o, cs, two, c, ep):
  lines(Nat.sub(w0, o), o, l, r, two, bs, cs, c, ep, n, Rl.sub.mono(w0, 64n, o, hw), h)
