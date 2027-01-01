# The end of a lane: the words of the boards of the others
# ========================================================
#
# N.Lined of a lane that is not the one that ends stays: nothing in its slice is new.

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
import ./lanes_grow.bend as Q
import ./lanes_grow_state.bend as A

# v and u are what one lane sees before and after, and it is not the lane that ends
def Same(+r: Q.Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.And(Sw.Small(two), Gc.And({W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Maybe<&2, U32>}, Q.Sim(False{}, r, two, v, u)))

def read(+r: Q.Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +j: U32, +x: U32, s: Same(r, two, v, u), +h: {Me.Read(v, 0, j) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(u, 0, j) == Some{x} : Maybe<&2, U32>}:
  match s:
    case (+sm, (+sz, +m)):
      +z = Sl.Slice.size(two)
      %Equal.sym(U32, j, Gr.U(U32.to_nat(j)), Dv.U32.nat(j)) : {Me.Read(u, 0, _) == Some{x} : Maybe<&2, U32>}
      Equal.trans(Maybe<&2, U32>, Me.Read(u, 0, Gr.U(U32.to_nat(j))), Me.Read(v, 0, Gr.U(U32.to_nat(j))), Some{x},
        Q.same(False{}, r, two, v, u, U32.to_nat(j), Sc.lt.size(j, z, Li.fits(two, sm), K.and.r(U32.is_lt(j, 1073741824), U32.is_lt(j, Gr.U(z)), Sc.read.in(Mm.Buffers.at(v, 0), j, Gr.U(z), x, h, sz))), {==}, m),
        (%Dv.U32.nat(j) : {Me.Read(v, 0, _) == Some{x} : Maybe<&2, U32>}; h))

def link(+r: Q.Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +i: U32, +k: U32, +e: Same(r, two, v, u), h: S.Link.is(v, two, i, k)) -> S.Link.is(u, two, i, k):
  read(r, two, v, u, U32.add(Gr.U(Sl.Slice.links(two)), i), k, e, h)

def none(+r: Q.Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +e: Same(r, two, v, u), h: N.Offers.none(two, v)) -> N.Offers.none(two, u):
  match h:
    case Tuple{+a, Tuple{+b, Tuple{c, Tuple{d, t}}}}:
      (a, (b, (link(r, two, v, u, 44, a, e, c), (link(r, two, v, u, 45, b, e, d), t))))

def still(j: Nat, +r: Q.Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +e: Same(r, two, v, u), h: N.Lane.still(j, v, two)) -> N.Lane.still(j, u, two):
  match j h:
    case 0n Tuple{a, b}:
      (link(r, two, v, u, 17, 0, e, a), none(r, two, v, u, e, b))
    case 1n+_ Tuple{a, Tuple{b, c}}:
      (link(r, two, v, u, 17, 0, e, a), (link(r, two, v, u, 44, 0, e, b), link(r, two, v, u, 45, 0, e, c)))

def rows(n: Nat, +i: Nat, +f: Nat, +r: Q.Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +b: Bool, +e: Same(r, two, v, u), h: N.Rows(n, i, f, v, two, b)) -> N.Rows(n, i, f, u, two, b):
  match n h:
    case 0n _:
      Unit{}
    case 1n+p Tuple{Tuple{+y, Tuple{a, Tuple{c, d}}}, t}:
      ((y, (link(r, two, v, u, Gr.U(Nat.add(64n, Nat.double(Nat.add(i, f)))), y, e, a), (link(r, two, v, u, Gr.U(Bt.Place(b, 1n+i)), y, e, c), d))), rows(p, 1n+i, f, r, two, v, u, b, e, t))

def Line(+v: Mm.Buffers, +two: Nat, +b: U32, +e: U32, +j: Nat) -> Data:
  Hp.Ex(U32, w => Gc.And(S.Link.is(v, two, Gr.U(Bt.Place(U32.is_eq(b, 1), 0n)), w),
    Gc.Alt({U32.is_eq(U32.shrn(w, 16n), U32.and(e, 65535)) == False{} : Bool}, Gc.And(Gc.Alt({As.Free(w) == False{} : Bool}, N.Lane.still(j, v, two)), Gc.And(Hp.Ex(Nat, f => Gc.And(S.Link.is(v, two, 44, Gr.U(f)), N.Rows(As.Open(w), 0n, f, v, two, U32.is_eq(b, 1)))), N.First.pages(j, w))))))

def free(+j: Nat, +w: U32, +r: Q.Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +e: Same(r, two, v, u), h: Gc.Alt({As.Free(w) == False{} : Bool}, N.Lane.still(j, v, two))) -> Gc.Alt({As.Free(w) == False{} : Bool}, N.Lane.still(j, u, two)):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{a}:
      Inr{still(j, r, two, v, u, e, a)}

def line(+r: Q.Host, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +b: U32, +ep: U32, +j: Nat, +e: Same(r, two, v, u), h: Line(v, two, b, ep, j)) -> Line(u, two, b, ep, j):
  match h:
    case Tuple{+w, Tuple{a, Inl{c}}}:
      (w, (link(r, two, v, u, Gr.U(Bt.Place(U32.is_eq(b, 1), 0n)), w, e, a), Inl{c}))
    case Tuple{+w, Tuple{a, Inr{Tuple{c, Tuple{Tuple{+f, Tuple{d, t}}, q}}}}}:
      (w, (link(r, two, v, u, Gr.U(Bt.Place(U32.is_eq(b, 1), 0n)), w, e, a), Inr{(free(j, w, r, two, v, u, e, c), ((f, (link(r, two, v, u, 44, Gr.U(f), e, d), rows(As.Open(w), 0n, f, r, two, v, u, U32.is_eq(b, 1), e, t))), q))}))

def lined.seen(q: Bool, +r: Q.Host, +two: Nat, +v: Mm.Buffers, +cs: Mm.Buffers, +b: U32, +ep: U32, +j: Nat, +no: {q == False{} : Bool}, +sm: Sw.Small(two), +sz: {W.Size(v, 0) == Some{Gr.U(Sl.Slice.size(two))} : Maybe<&2, U32>}, h: Line(v, two, b, ep, j), z: Q.Seen(q, r, j, two, v, cs)) -> N.Lined(cs, two, b, ep, j):
  match q no z:
    case True{} no _:
      K.ff((N.Lined(cs, two, b, ep, j)), Equal.sym(Bool, True{}, False{}, no))
    case False{} _ Tuple{+u, Tuple{+uw, +m}}:
      (u, (uw, line(r, two, v, u, b, ep, j, (sm, (sz, m)), h)))

# LEMMA
def lined(+l: Nat, +r: Q.Host, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +b: U32, +ep: U32, +j: Nat, +n: A.Ended(l, r, two, bs, cs), +hj: {Nat.is_lt(j, 64n) == True{} : Bool}, +no: {Nat.is_eq(j, l) == False{} : Bool}, h: N.Lined(bs, two, b, ep, j)) -> N.Lined(cs, two, b, ep, j):
  match n h:
    case Tuple{+sm, +nr} Tuple{+v, Tuple{Tuple{+vw, Tuple{+sz, +sh}}, x}}:
      lined.seen(Nat.is_eq(j, l), r, two, v, cs, b, ep, j, no, sm, sz, x, A.seen(l, r, two, bs, cs, (sm, nr), j, v, hj, (vw, (sz, sh))))

# All of them
# -----------

def lines(n: Nat, +k: Nat, +l: Nat, +r: Q.Host, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +b: U32, +ep: U32, +n1: A.Ended(l, r, two, bs, cs), +sd: Rl.Side(n, k, l), +rm: Gc.Le(n, Nat.sub(64n, k)), h: N.Lines(n, k, bs, two, b, ep)) -> N.Lines(n, k, cs, two, b, ep):
  match n sd rm h:
    case 0n _ _ _:
      Unit{}
    case 1n++p +sd +rm Tuple{a, t}:
      (lined(l, r, two, bs, cs, b, ep, k, n1, K.le.lt(k, 64n, Rl.room.one(p, 64n, k, rm)), Rl.side.ne(p, k, l, sd), a), lines(p, 1n+k, l, r, two, bs, cs, b, ep, n1, Rl.side.next(p, k, l, sd), Rl.room.next(p, 64n, k, rm), t))

# LEMMA. The lanes behind l, up to w0
def behind(+o: Nat, +w0: Nat, +l: Nat, +r: Q.Host, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +b: U32, +ep: U32, +n: A.Ended(l, r, two, bs, cs), +ho: Gc.Le(1n+l, o), +hw: Gc.Le(w0, 64n), h: N.Lines(Nat.sub(w0, o), o, bs, two, b, ep)) -> N.Lines(Nat.sub(w0, o), o, cs, two, b, ep):
  lines(Nat.sub(w0, o), o, l, r, two, bs, cs, b, ep, n, Inl{ho}, Rl.sub.mono(w0, 64n, o, hw), h)

# LEMMA. The lanes before l
def before(+l: Nat, +r: Q.Host, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +b: U32, +ep: U32, +n: A.Ended(l, r, two, bs, cs), +hl: Gc.Le(l, 64n), h: N.Lines(l, 0n, bs, two, b, ep)) -> N.Lines(l, 0n, cs, two, b, ep):
  lines(l, 0n, l, r, two, bs, cs, b, ep, n, Inr{(%Equal.sym(Nat, Nat.add(l, 0n), l, K.add.zero(l)) : Gc.Le(_, l); K.le.refl(l))}, hl, h)

def last.go(n: Nat, +k: Nat, +j: Nat, +bs: Mm.Buffers, +two: Nat, +b: U32, +ep: U32, +e: {Nat.add(n, k) == j : Nat}, +h: N.Lines(n, k, bs, two, b, ep), +t: N.Lined(bs, two, b, ep, j)) -> N.Lines(1n+n, k, bs, two, b, ep):
  match n e h:
    case 0n +e _:
      (%Equal.sym(Nat, k, j, e) : N.Lined(bs, two, b, ep, _); t, Unit{})
    case 1n++p +e Tuple{+a, +r}:
      (a, last.go(p, 1n+k, j, bs, two, b, ep, Equal.trans(Nat, Nat.add(p, 1n+k), 1n+Nat.add(p, k), j, K.add.succ(p, k), e), r, t))

# LEMMA. The lanes before l, and l
def last(+l: Nat, +bs: Mm.Buffers, +two: Nat, +b: U32, +ep: U32, h: N.Lines(l, 0n, bs, two, b, ep), t: N.Lined(bs, two, b, ep, l)) -> N.Lines(1n+l, 0n, bs, two, b, ep):
  last.go(l, 0n, l, bs, two, b, ep, K.add.zero(l), h, t)
