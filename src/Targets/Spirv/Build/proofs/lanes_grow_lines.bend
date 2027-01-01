# The end of a lane: the words of the boards of the others
# ========================================================
#
# N.Lined of a lane that is not the one that ends stays: nothing in its slice is new.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/board_text.bend as Bt
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_rest_lines.bend as Rl
import ./lanes_grow.bend as Q
import ./lanes_grow_state.bend as A

# v and u are what one lane sees before and after. b: whether it is the first one
def Same(+b: Bool, +r: Q.Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Q.Sim(b, r, two, v, u)

def link(+b: Bool, +r: Q.Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +q: Nat, +k: U32, +e: Same(b, r, two, v, u), +hq: Gc.Le(1n+q, 128n), h: S.Link.is(v, two, Gr.U(q), k)) -> S.Link.is(u, two, Gr.U(q), k):
  Q.link(b, r, two, v, u, q, k, e, hq, {==}, h)

def none(+z: Bool, +r: Q.Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +e: Same(z, r, two, v, u), h: N.Offers.none(two, v)) -> N.Offers.none(two, u):
  match h:
    case Tuple{+a, Tuple{+b, Tuple{c, Tuple{d, t}}}}:
      (a, (b, (link(z, r, two, v, u, 44n, a, e, {==}, c), (link(z, r, two, v, u, 45n, b, e, {==}, d), t))))

def still(j: Nat, +z: Bool, +r: Q.Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +e: Same(z, r, two, v, u), h: N.Lane.still(j, v, two)) -> N.Lane.still(j, u, two):
  match j h:
    case 0n Tuple{a, b}:
      (link(z, r, two, v, u, 17n, 0, e, {==}, a), none(z, r, two, v, u, e, b))
    case 1n+_ Tuple{a, Tuple{b, c}}:
      (link(z, r, two, v, u, 17n, 0, e, {==}, a), (link(z, r, two, v, u, 44n, 0, e, {==}, b), link(z, r, two, v, u, 45n, 0, e, {==}, c)))

def place(c: Bool, +k: Nat, +hk: Gc.Le(1n+k, 9n)) -> Gc.Le(1n+Bt.Place(c, k), 128n):
  match c:
    case True{}:
      K.le.trans(1n+k, 9n, 14n, hk, {==})
    case False{}:
      K.le.trans(1n+k, 9n, 19n, hk, {==})

def double.le(a: Nat, b: Nat, h: Gc.Le(a, b)) -> Gc.Le(Nat.double(a), Nat.double(b)):
  match a b h:
    case 0n b _:
      K.le.of_zero(Nat.double(b))
    case 1n+a 0n h:
      K.ff(Gc.Le(Nat.double(1n+a), 0n), h)
    case 1n+a 1n+b h:
      double.le(a, b, h)

# the word of an offer
def offer(+m: Nat, +h: Gc.Le(1n+m, N.Offers.most())) -> Gc.Le(1n+Nat.add(64n, Nat.double(m)), 128n):
  K.le.trans(Nat.double(m), 2n+Nat.double(m), 63n, K.le.succ(Nat.double(m), 1n+Nat.double(m), K.le.succ(Nat.double(m), Nat.double(m), K.le.refl(Nat.double(m)))), K.le.trans(Nat.double(1n+m), Nat.double(8n), 63n, double.le(1n+m, 8n, h), {==}))

def rows(n: Nat, +i: Nat, +f: Nat, +z: Bool, +r: Q.Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +b: Bool, +e: Same(z, r, two, v, u), h: N.Rows(n, i, f, v, two, b)) -> N.Rows(n, i, f, u, two, b):
  match n h:
    case 0n _:
      Unit{}
    case 1n+(+p) Tuple{Tuple{+y, Tuple{a, Tuple{c, Tuple{d, +lt}}}}, t}:
      ((y, (link(z, r, two, v, u, Nat.add(64n, Nat.double(Nat.add(i, f))), y, e, offer(Nat.add(i, f), lt), a), (link(z, r, two, v, u, Bt.Place(b, 1n+i), y, e, place(b, 1n+i, K.le.trans(1n+i, 1n+Nat.add(i, f), 8n, K.le.add(i, f), lt)), c), (d, lt)))), rows(p, 1n+i, f, z, r, two, v, u, b, e, t))

def Line(+v: Mm.Buffers, +two: Nat, +b: U32, +e: U32, +j: Nat) -> Data:
  Hp.Ex(U32, w => Gc.And(S.Link.is(v, two, Gr.U(Bt.Place(U32.is_eq(b, 1), 0n)), w),
    Gc.Alt({U32.is_eq(U32.shrn(w, 16n), U32.and(e, 65535)) == False{} : Bool}, Gc.And(Gc.Alt({As.Free(w) == False{} : Bool}, N.Lane.still(j, v, two)), Gc.And(Hp.Ex(Nat, f => Gc.And(S.Link.is(v, two, 44, Gr.U(f)), N.Rows(As.Open(w), 0n, f, v, two, U32.is_eq(b, 1)))), N.First.pages(j, w))))))

def free(+j: Nat, +w: U32, +z: Bool, +r: Q.Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +e: Same(z, r, two, v, u), h: Gc.Alt({As.Free(w) == False{} : Bool}, N.Lane.still(j, v, two))) -> Gc.Alt({As.Free(w) == False{} : Bool}, N.Lane.still(j, u, two)):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{a}:
      Inr{still(j, z, r, two, v, u, e, a)}

def line(+z: Bool, +r: Q.Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +b: U32, +ep: U32, +j: Nat, +e: Same(z, r, two, v, u), h: Line(v, two, b, ep, j)) -> Line(u, two, b, ep, j):
  match h:
    case Tuple{+w, Tuple{a, Inl{c}}}:
      (w, (link(z, r, two, v, u, Bt.Place(U32.is_eq(b, 1), 0n), w, e, place(U32.is_eq(b, 1), 0n, {==}), a), Inl{c}))
    case Tuple{+w, Tuple{a, Inr{Tuple{c, Tuple{Tuple{+f, Tuple{d, t}}, q}}}}}:
      (w, (link(z, r, two, v, u, Bt.Place(U32.is_eq(b, 1), 0n), w, e, place(U32.is_eq(b, 1), 0n, {==}), a), Inr{(free(j, w, z, r, two, v, u, e, c), ((f, (link(z, r, two, v, u, 44n, Gr.U(f), e, {==}, d), rows(As.Open(w), 0n, f, z, r, two, v, u, U32.is_eq(b, 1), e, t))), q))}))

def lined.seen(+q: Bool, +r: Q.Host, +two: Nat, +v: Mm.Buffers, +cs: Mm.Buffers, +b: U32, +ep: U32, +j: Nat, h: Line(v, two, b, ep, j), z: Q.Seen(q, r, j, two, v, cs)) -> N.Lined(cs, two, b, ep, j):
  match z:
    case Tuple{+u, Tuple{+uw, +m}}:
      (u, (uw, line(q, r, two, v, u, b, ep, j, m, h)))

# LEMMA
def lined(+l: Nat, +r: Q.Host, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +b: U32, +ep: U32, +j: Nat, +n: A.Ended(l, r, two, bs, cs), +hj: {Nat.is_lt(j, 64n) == True{} : Bool}, h: N.Lined(bs, two, b, ep, j)) -> N.Lined(cs, two, b, ep, j):
  match n h:
    case Tuple{+sm, +nr} Tuple{+v, Tuple{Tuple{+vw, Tuple{+sz, +sh}}, x}}:
      lined.seen(Nat.is_eq(j, l), r, two, v, cs, b, ep, j, x, A.seen(l, r, two, bs, cs, (sm, nr), j, v, hj, (vw, (sz, sh))))

# All of them
# -----------

def lines(n: Nat, +k: Nat, +l: Nat, +r: Q.Host, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +b: U32, +ep: U32, +n1: A.Ended(l, r, two, bs, cs), +rm: Gc.Le(n, Nat.sub(64n, k)), h: N.Lines(n, k, bs, two, b, ep)) -> N.Lines(n, k, cs, two, b, ep):
  match n rm h:
    case 0n _ _:
      Unit{}
    case 1n++p +rm Tuple{a, t}:
      (lined(l, r, two, bs, cs, b, ep, k, n1, K.le.lt(k, 64n, Rl.room.one(p, 64n, k, rm)), a), lines(p, 1n+k, l, r, two, bs, cs, b, ep, n1, Rl.room.next(p, 64n, k, rm), t))

# LEMMA
def all(+o: Nat, +l: Nat, +r: Q.Host, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +b: U32, +ep: U32, +n: A.Ended(l, r, two, bs, cs), +ho: Gc.Le(o, 64n), h: N.Lines(o, 0n, bs, two, b, ep)) -> N.Lines(o, 0n, cs, two, b, ep):
  lines(o, 0n, l, r, two, bs, cs, b, ep, n, ho, h)
