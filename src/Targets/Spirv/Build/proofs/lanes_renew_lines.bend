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
import ./lanes_renew.bend as Q
import ./lanes_renew_state.bend as A
import ./lanes_renew_lane.bend as L
import ./lanes_decide_counts.bend as Dc
import ./lanes_counted_proof.bend as Cn

# b: whether it is the lane that wrote
def link(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +q: Nat, +x: U32, +m: Q.Sim(b, r, two, v, u), +hq: Gc.Le(1n+q, 128n), +nl: {Q.Is.link(r, q) == False{} : Bool}, h: S.Link.is(v, two, Gr.U(q), x)) -> S.Link.is(u, two, Gr.U(q), x):
  Q.link(b, r, two, v, u, q, x, m, hq, nl, h)

def none(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +m: Q.Sim(False{}, r, two, v, u), h: N.Offers.none(two, v)) -> N.Offers.none(two, u):
  match h:
    case Tuple{+x, Tuple{+y, Tuple{c, Tuple{d, t}}}}:
      (x, (y, (Q.link.at(False{}, r, two, v, u, 44n, x, m, {==}, {==}, c), (Q.link.at(False{}, r, two, v, u, 45n, y, m, {==}, {==}, d), t))))

def still(j: Nat, +b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +m: Q.Sim(False{}, r, two, v, u), h: N.Lane.still(j, v, two)) -> N.Lane.still(j, u, two):
  match j h:
    case 0n Tuple{x, y}:
      (Q.link.at(False{}, r, two, v, u, 17n, 0, m, {==}, {==}, x), none(False{}, r, two, v, u, m, y))
    case 1n+_ Tuple{x, Tuple{y, z}}:
      (Q.link.at(False{}, r, two, v, u, 17n, 0, m, {==}, {==}, x), (Q.link.at(False{}, r, two, v, u, 44n, 0, m, {==}, {==}, y), Q.link.at(False{}, r, two, v, u, 45n, 0, m, {==}, {==}, z)))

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
      ((y, (L.entry(b, r, two, v, u, Nat.double(Nat.add(i, f)), y, m, L.entry.first(Nat.double(Nat.add(i, f)), L.half.fit(Nat.add(i, f), k)), a), (link(b, r, two, v, u, Bt.Place(c, 1n+i), y, m, place.low(c, 1n+i, first.low(i, f, k)), A.place.no(c, r, 1n+i), d), (g, k)))), rows(p, 1n+i, f, b, r, two, v, u, c, m, t))

def Line(+v: Mm.Buffers, +two: Nat, +b: U32, +e: U32, +j: Nat) -> Data:
  Hp.Ex(U32, w => Gc.And(S.Link.is(v, two, Gr.U(Bt.Place(U32.is_eq(b, 1), 0n)), w),
    Gc.Alt({U32.is_eq(U32.shrn(w, 16n), U32.and(e, 65535)) == False{} : Bool}, Gc.And(Gc.Alt({As.Free(w) == False{} : Bool}, N.Lane.still(j, v, two)), Gc.And(Hp.Ex(Nat, f => Gc.And(S.Link.is(v, two, 44, Gr.U(f)), N.Rows(As.Open(w), 0n, f, v, two, U32.is_eq(b, 1)))), N.First.pages(j, w))))))

def free(+j: Nat, +w: U32, +b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +m: Q.Sim(False{}, r, two, v, u), h: Gc.Alt({As.Free(w) == False{} : Bool}, N.Lane.still(j, v, two))) -> Gc.Alt({As.Free(w) == False{} : Bool}, N.Lane.still(j, u, two)):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{a}:
      Inr{still(j, False{}, r, two, v, u, m, a)}

def line(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +c: U32, +ep: U32, +j: Nat, +m: Q.Sim(False{}, r, two, v, u), h: Line(v, two, c, ep, j)) -> Line(u, two, c, ep, j):
  match h:
    case Tuple{+w, Tuple{a, Inl{d}}}:
      (w, (link(False{}, r, two, v, u, Bt.Place(U32.is_eq(c, 1), 0n), w, m, place.low(U32.is_eq(c, 1), 0n, {==}), A.place.no(U32.is_eq(c, 1), r, 0n), a), Inl{d}))
    case Tuple{+w, Tuple{a, Inr{Tuple{d, Tuple{Tuple{+f, Tuple{g, t}}, q}}}}}:
      (w, (link(False{}, r, two, v, u, Bt.Place(U32.is_eq(c, 1), 0n), w, m, place.low(U32.is_eq(c, 1), 0n, {==}), A.place.no(U32.is_eq(c, 1), r, 0n), a),
        Inr{(free(j, w, False{}, r, two, v, u, m, d), ((f, (Q.link.at(False{}, r, two, v, u, 44n, Gr.U(f), m, {==}, {==}, g), rows(As.Open(w), 0n, f, False{}, r, two, v, u, U32.is_eq(c, 1), m, t))), q))}))

def line.at(b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +c: U32, +ep: U32, +j: Nat, +eb: {b == False{} : Bool}, +m: Q.Sim(b, r, two, v, u), h: Line(v, two, c, ep, j)) -> Line(u, two, c, ep, j):
  match b eb m:
    case True{} eb _:
      K.ft(Line(u, two, c, ep, j), eb)
    case False{} _ +m:
      line(False{}, r, two, v, u, c, ep, j, m, h)

def lined.seen(+b: Bool, +r: Bool, +two: Nat, +v: Mm.Buffers, +cs: Mm.Buffers, +c: U32, +ep: U32, +j: Nat, +eb: {b == False{} : Bool}, h: Line(v, two, c, ep, j), z: Q.Seen(b, r, j, two, v, cs)) -> N.Lined(cs, two, c, ep, j):
  match z:
    case Tuple{+u, Tuple{+uw, +m}}:
      (u, (uw, line.at(b, r, two, v, u, c, ep, j, eb, m, h)))

# LEMMA
def lined(+l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +c: U32, +ep: U32, +j: Nat, +n: A.Ended(l, r, two, bs, cs), +hj: {Nat.is_lt(j, 64n) == True{} : Bool}, +eb: {Nat.is_eq(j, l) == False{} : Bool}, h: N.Lined(bs, two, c, ep, j)) -> N.Lined(cs, two, c, ep, j):
  match h:
    case Tuple{+v, Tuple{+vw, x}}:
      lined.seen(Nat.is_eq(j, l), r, two, v, cs, c, ep, j, eb, x, A.seen(l, r, two, bs, cs, n, j, v, hj, vw))

# none of the n lanes from k on is the lane l
def Past(+n: Nat, +k: Nat, +l: Nat) -> Data:
  Gc.Alt(Gc.Le(Nat.add(k, n), l), Gc.Le(1n+l, k))

def past.ne(+p: Nat, +k: Nat, +l: Nat, h: Past(1n+p, k, l)) -> {Nat.is_eq(k, l) == False{} : Bool}:
  match h:
    case Inl{a}:
      Dc.under(k, l, K.le.trans(1n+k, 1n+Nat.add(k, p), l, K.le.add(k, p), (%K.add.succ(k, p) : Gc.Le(_, l); a)))
    case Inr{a}:
      Cn.not.same(l, k, a)

def past.next(+p: Nat, +k: Nat, +l: Nat, h: Past(1n+p, k, l)) -> Past(p, 1n+k, l):
  match h:
    case Inl{a}:
      Inl{(%K.add.succ(k, p) : Gc.Le(_, l); a)}
    case Inr{a}:
      Inr{K.le.trans(1n+l, k, 1n+k, a, K.le.succ(k, k, K.le.refl(k)))}

# LEMMA
def lines(n: Nat, +k: Nat, +l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +c: U32, +ep: U32, +n1: A.Ended(l, r, two, bs, cs), +rm: Gc.Le(n, Nat.sub(64n, k)), +ps: Past(n, k, l), h: N.Lines(n, k, bs, two, c, ep)) -> N.Lines(n, k, cs, two, c, ep):
  match n rm ps h:
    case 0n _ _ _:
      Unit{}
    case 1n++p +rm +ps Tuple{a, t}:
      (lined(l, r, two, bs, cs, c, ep, k, n1, K.le.lt(k, 64n, Rl.room.one(p, 64n, k, rm)), past.ne(p, k, l, ps), a), lines(p, 1n+k, l, r, two, bs, cs, c, ep, n1, Rl.room.next(p, 64n, k, rm), past.next(p, k, l, ps), t))

# The lane that wrote
# -------------------

# its board in the bank b is not one of the epoch, or it says no open offer, or the lane had no entry
def Shut(+bs: Mm.Buffers, +two: Nat, +b: U32, +ep: U32, +l: Nat) -> Data:
  Hp.Ex(Mm.Buffers, v => Gc.And(S.View.of(bs, l, two, v), Hp.Ex(U32, w => Gc.And(S.Link.is(v, two, Gr.U(Bt.Place(U32.is_eq(b, 1), 0n)), w), Gc.Alt({U32.is_eq(U32.shrn(w, 16n), U32.and(ep, 65535)) == False{} : Bool}, Gc.Alt({As.Open(w) == 0n : Nat}, S.Link.is(v, two, 44, 0)))))))

def rows.none(+n: Nat, +f: Nat, +u: Mm.Buffers, +two: Nat, +c: Bool, e: {n == 0n : Nat}) -> N.Rows(n, 0n, f, u, two, c):
  %Equal.sym(Nat, n, 0n, e) : N.Rows(_, 0n, f, u, two, c)
  Unit{}

def line.new(+r: Bool, +two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +e: U32, +c: U32, +ep: U32, +l: Nat, +w: U32, +m: Q.Sim(True{}, r, two, v, u), +z: Q.Old(two, v, u, e), +zr: S.Link.is(u, two, 44, 0), +a1: S.Link.is(u, two, Gr.U(Bt.Place(U32.is_eq(c, 1), 0n)), w), q: Gc.Alt({U32.is_eq(U32.shrn(w, 16n), U32.and(ep, 65535)) == False{} : Bool}, Gc.Alt({As.Open(w) == 0n : Nat}, S.Link.is(v, two, 44, 0))),
  h: Gc.Alt({U32.is_eq(U32.shrn(w, 16n), U32.and(ep, 65535)) == False{} : Bool}, Gc.And(Gc.Alt({As.Free(w) == False{} : Bool}, N.Lane.still(l, v, two)), Gc.And(Hp.Ex(Nat, f => Gc.And(S.Link.is(v, two, 44, Gr.U(f)), N.Rows(As.Open(w), 0n, f, v, two, U32.is_eq(c, 1)))), N.First.pages(l, w))))) -> Line(u, two, c, ep, l):
  match q h:
    case Inl{d} _:
      (w, (a1, Inl{d}))
    case Inr{_} Inl{d}:
      (w, (a1, Inl{d}))
    case Inr{Inl{o}} Inr{Tuple{_, Tuple{_, p}}}:
      (w, (a1, Inr{(Inr{A.still.new(l, two, v, u, e, z)}, ((0n, (zr, rows.none(As.Open(w), 0n, u, two, U32.is_eq(c, 1), o))), p))}))
    case Inr{Inr{o}} Inr{Tuple{_, Tuple{Tuple{+f, Tuple{g, t}}, p}}}:
      (w, (a1, Inr{(Inr{A.still.new(l, two, v, u, e, z)}, ((f, ((%Q.link.one(v, two, 44, 0, Gr.U(f), o, g) : S.Link.is(u, two, 44, _); zr), rows(As.Open(w), 0n, f, True{}, r, two, v, u, U32.is_eq(c, 1), m, t))), p))}))

def zero44(+two: Nat, +v: Mm.Buffers, +u: Mm.Buffers, +e: U32, h: Q.Old(two, v, u, e)) -> S.Link.is(u, two, 44, 0):
  match h:
    case Tuple{Tuple{_, Tuple{_, Tuple{a, _}}}, _}:
      a

def shut.to(+bs: Mm.Buffers, +two: Nat, +ep: U32, +l: Nat, +v0: Mm.Buffers, +v: Mm.Buffers, +w: U32, +sm: Sw.Small(two), +v1: S.View.of(bs, l, two, v0), +vw: S.View.of(bs, l, two, v), h: Gc.Alt({U32.is_eq(U32.shrn(w, 16n), U32.and(ep, 65535)) == False{} : Bool}, Gc.Alt({As.Open(w) == 0n : Nat}, S.Link.is(v0, two, 44, 0)))) -> Gc.Alt({U32.is_eq(U32.shrn(w, 16n), U32.and(ep, 65535)) == False{} : Bool}, Gc.Alt({As.Open(w) == 0n : Nat}, S.Link.is(v, two, 44, 0))):
  match h:
    case Inl{a}:
      Inl{a}
    case Inr{Inl{a}}:
      Inr{Inl{a}}
    case Inr{Inr{a}}:
      Inr{Inr{Q.link.view(l, two, bs, v0, v, 44n, 0, sm, {==}, v1, vw, a)}}

def shut.word(+bs: Mm.Buffers, +two: Nat, +b: U32, +ep: U32, +l: Nat, +v: Mm.Buffers, +w: U32, +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), +a: S.Link.is(v, two, Gr.U(Bt.Place(U32.is_eq(b, 1), 0n)), w), h: Shut(bs, two, b, ep, l)) -> Gc.Alt({U32.is_eq(U32.shrn(w, 16n), U32.and(ep, 65535)) == False{} : Bool}, Gc.Alt({As.Open(w) == 0n : Nat}, S.Link.is(v, two, 44, 0))):
  match h:
    case Tuple{+v0, Tuple{+v1, Tuple{+w0, Tuple{+a0, q}}}}:
      +e = {Q.link.one(v, two, Gr.U(Bt.Place(U32.is_eq(b, 1), 0n)), w0, w, Q.link.view(l, two, bs, v0, v, Bt.Place(U32.is_eq(b, 1), 0n), w0, sm, place.low(U32.is_eq(b, 1), 0n, {==}), v1, vw, a0), a) : {w0 == w : U32}}
      shut.to(bs, two, ep, l, v0, v, w, sm, v1, vw, (%e : Gc.Alt({U32.is_eq(U32.shrn(_, 16n), U32.and(ep, 65535)) == False{} : Bool}, Gc.Alt({As.Open(_) == 0n : Nat}, S.Link.is(v0, two, 44, 0))); q))

def lined.new(+l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: U32, +c: U32, +ep: U32, +v: Mm.Buffers, +n: A.Ended(l, r, two, bs, cs), +nw: Q.New(l, two, bs, cs, e), +vw: S.View.of(bs, l, two, v), +sh: Shut(bs, two, c, ep, l), h: Line(v, two, c, ep, l), z: Q.Seen(Nat.is_eq(l, l), r, l, two, v, cs)) -> N.Lined(cs, two, c, ep, l):
  match h z:
    case Tuple{+w, Tuple{+a, x}} Tuple{+u, Tuple{+uw, +m}}:
      +sm = A.lanes.small(l, r, two, bs, cs, n)
      +m1 = {(%K.eq.refl(l) : Q.Sim(_, r, two, v, u); m) : Q.Sim(True{}, r, two, v, u)}
      +o = Q.old.at(l, two, bs, cs, e, v, u, sm, vw, uw, nw)
      (u, (uw, line.new(r, two, v, u, e, c, ep, l, w, m1, o, zero44(two, v, u, e, o),  Q.link(True{}, r, two, v, u, Bt.Place(U32.is_eq(c, 1), 0n), w, m1, place.low(U32.is_eq(c, 1), 0n, {==}), A.place.no(U32.is_eq(c, 1), r, 0n), a), shut.word(bs, two, c, ep, l, v, w, sm, vw, a, sh), x)))

def own(+l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: U32, +c: U32, +ep: U32, +n: A.Ended(l, r, two, bs, cs), +nw: Q.New(l, two, bs, cs, e), +hl: {Nat.is_lt(l, 64n) == True{} : Bool}, +sh: Shut(bs, two, c, ep, l), h: N.Lined(bs, two, c, ep, l)) -> N.Lined(cs, two, c, ep, l):
  match h:
    case Tuple{+v, Tuple{+vw, x}}:
      lined.new(l, r, two, bs, cs, e, c, ep, v, n, nw, vw, sh, x, A.seen(l, r, two, bs, cs, n, l, v, hl, vw))

def behind.at(m: Nat, +l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: U32, +c: U32, +ep: U32, +n: A.Ended(l, r, two, bs, cs), +nw: Q.New(l, two, bs, cs, e), +rm: Gc.Le(m, Nat.sub(64n, l)), sh: Gc.Alt({m == 0n : Nat}, Shut(bs, two, c, ep, l)), h: N.Lines(m, l, bs, two, c, ep)) -> N.Lines(m, l, cs, two, c, ep):
  match m rm sh h:
    case 0n _ _ _:
      Unit{}
    case 1n++p _ Inl{x} _:
      K.ft(N.Lines(1n+p, l, cs, two, c, ep), Equal.cong(Nat, Bool, k => Nat.is_lt(0n, k), 1n+p, 0n, x))
    case 1n++p +rm Inr{+x} Tuple{a, t}:
      (own(l, r, two, bs, cs, e, c, ep, n, nw, K.le.lt(l, 64n, Rl.room.one(p, 64n, l, rm)), x, a), lines(p, 1n+l, l, r, two, bs, cs, c, ep, n, Rl.room.next(p, 64n, l, rm), Inr{K.le.refl(1n+l)}, t))

# LEMMA. The lanes from l on, up to w0
def behind(+w0: Nat, +l: Nat, +r: Bool, +two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +e: U32, +c: U32, +ep: U32, +n: A.Ended(l, r, two, bs, cs), +nw: Q.New(l, two, bs, cs, e), +hw: Gc.Le(w0, 64n), sh: Gc.Alt({Nat.sub(w0, l) == 0n : Nat}, Shut(bs, two, c, ep, l)), h: N.Lines(Nat.sub(w0, l), l, bs, two, c, ep)) -> N.Lines(Nat.sub(w0, l), l, cs, two, c, ep):
  behind.at(Nat.sub(w0, l), l, r, two, bs, cs, e, c, ep, n, nw, Rl.sub.mono(w0, 64n, l, hw), sh, h)
