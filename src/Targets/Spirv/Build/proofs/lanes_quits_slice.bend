# The slice of a lane that gave its offer back
# ============================================
#
# As ./lanes_joins_slice.bend, with the zones of ./lanes_quits_thin.bend: v, x is what the lane sees in u and in w. The numbers that wait in its slice stay, and so do the links but those of the save and the four of the end.

import Base
import ../../Machine/proofs/together.bend as T
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/turn_touches.bend as Tt
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_clean_code.bend as Cc
import ./lanes_fail_writes.bend as Fw
import ./lanes_failed.bend as Fd
import ./lanes_fresh_code.bend as Fc
import ./lanes_gives_back.bend as B
import ./lanes_joins_keeps.bend as Jk
import ./lanes_joins_slice.bend as Js
import ./lanes_jumps.bend as J
import ./lanes_known_on.bend as Ko
import ./lanes_links.bend as Ln
import ./lanes_own_zones.bend as Oz
import ./lanes_quits_thin.bend as Qh
import ./lanes_quits_words.bend as Qw
import ./lanes_quits_wide.bend as Wi
import ./lanes_rest.bend as Re
import ./lanes_rest_slots.bend as Sx
import ./lanes_rest_view.bend as V
import ./lanes_rest_word.bend as Wo
import ./lanes_saved.bend as Sa
import ./lanes_saved_places.bend as Pl
import ./lanes_saves_writes.bend as Sw2
import ./lanes_steps.bend as Ts

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Xs() -> Data:
  List<&2, U32>

def Keeps(+l: Nat, +two: Nat, +ks: Xs(), +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Sa.Keeps(Qh.Zones(l, two, ks), u, w)

# where the four links are
# ------------------------

def Ups(+a: Nat, +two: Nat) -> Zo.Zones():
  Wo.Moved(Qh.Four(), Nat.add(a, Sl.Slice.links(two)))

def Top(+a: Nat, +two: Nat) -> Nat:
  Nat.add(Nat.add(a, Sl.Slice.links(two)), 106n)

def in.top(+a: Nat, +two: Nat, +n: Nat, +h: Gc.Le(Nat.add(n, 1n), 106n)) -> Gc.Le(Nat.add(Nat.add(Nat.add(a, Sl.Slice.links(two)), n), 1n), Top(a, two)):
  +c = Nat.add(a, Sl.Slice.links(two))
  %Equal.sym(Nat, Nat.add(Nat.add(c, n), 1n), Nat.add(c, Nat.add(n, 1n)), K.add.assoc(c, n, 1n)) : Gc.Le(_, Nat.add(c, 106n))
  K.le.mono(c, Nat.add(n, 1n), 106n, h)

def ups.low(+a: Nat, +two: Nat) -> V.Low(Ups(a, two), Nat.add(a, 66n), Top(a, two)):
  (Inr{(Js.past(a, two, 87n), in.top(a, two, 87n, {==}))}, (Inr{(Js.past(a, two, 104n), in.top(a, two, 104n, {==}))}, (Inr{(Js.past(a, two, 105n), in.top(a, two, 105n, {==}))}, (Inr{(Js.past(a, two, 17n), in.top(a, two, 17n, {==}))}, (Inr{(Js.past(a, two, 88n), in.top(a, two, 88n, {==}))}, (Inr{(Js.past(a, two, 65n), in.top(a, two, 65n, {==}))}, (Inr{(Js.past(a, two, 67n), in.top(a, two, 67n, {==}))}, (Inr{(Js.past(a, two, 69n), in.top(a, two, 69n, {==}))}, (Inr{(Js.past(a, two, 71n), in.top(a, two, 71n, {==}))}, (Inr{(Js.past(a, two, 73n), in.top(a, two, 73n, {==}))}, (Inr{(Js.past(a, two, 75n), in.top(a, two, 75n, {==}))}, (Inr{(Js.past(a, two, 77n), in.top(a, two, 77n, {==}))}, (Inr{(Js.past(a, two, 79n), in.top(a, two, 79n, {==}))}, Unit{})))))))))))))

def ups.no(+a: Nat, +two: Nat, +p: Nat, +j: U32, +e: {U32.to_nat(j) == Nat.add(a, p) : Nat}, h: Js.Low(p)) -> No(Zo.Zones.have(Ups(a, two), Wo.At0(j))):
  (_, +b) = h
  V.out(Ups(a, two), j, Nat.add(a, 66n), Top(a, two), ups.low(a, two), Inl{(%Equal.sym(Nat, U32.to_nat(j), Nat.add(a, p), e) : Gc.Le(1n+_, Nat.add(a, 66n)); (%K.add.succ(a, p) : Gc.Le(_, Nat.add(a, 66n)); K.le.mono(a, 1n+p, 66n, b)))})

def zones.no(+l: Nat, +two: Nat, +ks: Xs(), +j: U32, +a: No(Zo.Zones.have(Jk.Thin(Jk.Start(l, two), two), Wo.At0(j))), +b: No(Zo.Zones.have(Ups(Jk.Start(l, two), two), Wo.At0(j)))) -> No(Zo.Zones.have(Qh.Zones(l, two, ks), Wo.At0(j))):
  +s = Jk.Start(l, two)
  Wo.app(Jk.Thin(s, two), List.append(&2, Zo.Zone, Ups(s, two), Wi.Cells(ks)), Wo.At0(j), a, Wo.app(Ups(s, two), Wi.Cells(ks), Wo.At0(j), b, Wi.cells.no(ks, j)))

# The words that stay
# -------------------

def Views(+l: Nat, +two: Nat, +ks: Xs(), +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Gc.Le(1n+l, 64n), Re.Room(two)), Gc.And(Keeps(l, two, ks, u, w), Gc.And(S.View.of(u, l, two, v), S.View.of(w, l, two, x))))

def room(+l: Nat, +two: Nat, +ks: Xs(), +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, h: Views(l, two, ks, u, w, v, x)) -> Gc.And(Gc.Le(1n+l, 64n), Re.Room(two)):
  (a, _) = h
  a

def word(+l: Nat, +two: Nat, +ks: Xs(), +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +p: Nat, +hp: Gc.Le(1n+p, Sl.Slice.size(two)), +n: No(Zo.Zones.have(Jk.Thin(Jk.Start(l, two), two), Wo.At0(U32.add(Ko.Start(l, two), Gr.U(p))))), +m: No(Zo.Zones.have(Ups(Jk.Start(l, two), two), Wo.At0(U32.add(Ko.Start(l, two), Gr.U(p))))), h: Views(l, two, ks, u, w, v, x)) -> {Me.Read(x, 0, Gr.U(p)) == Me.Read(v, 0, Gr.U(p)) : Mu()}:
  (_, (k, (a, b))) = h
  +j = {U32.add(Ko.Start(l, two), Gr.U(p)) : U32}
  K.trans3(Mu(), Me.Read(x, 0, Gr.U(p)), Me.Read(w, 0, j), Me.Read(u, 0, j), Me.Read(v, 0, Gr.U(p)), Js.view.at(l, two, w, x, p, hp, b), V.same.read(u, w, 0, j, Pl.keeps(Qh.Zones(l, two, ks), u, w, 0, j, zones.no(l, two, ks, j, n, m), k, {==})), Equal.sym(Mu(), Me.Read(v, 0, Gr.U(p)), Me.Read(u, 0, j), Js.view.at(l, two, u, v, p, hp, a)))

# LEMMA: a word of the machine
def low(+l: Nat, +two: Nat, +ks: Xs(), +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +p: Nat, +hp: Js.Low(p), +h: Views(l, two, ks, u, w, v, x)) -> {Me.Read(x, 0, Gr.U(p)) == Me.Read(v, 0, Gr.U(p)) : Mu()}:
  +r = {room(l, two, ks, u, w, v, x, h) : Gc.And(Gc.Le(1n+l, 64n), Re.Room(two))}
  word(l, two, ks, u, w, v, x, p, Js.small(two, p, hp), Js.low.no(Jk.Start(l, two), two, p, U32.add(Ko.Start(l, two), Gr.U(p)), Oz.place(l, two, p, K.p2.fst(Gc.Le(1n+l, 64n), Re.Room(two), r), Js.small(two, p, hp), K.p2.snd(Gc.Le(1n+l, 64n), Re.Room(two), r)), hp), ups.no(Jk.Start(l, two), two, p, U32.add(Ko.Start(l, two), Gr.U(p)), Oz.place(l, two, p, K.p2.fst(Gc.Le(1n+l, 64n), Re.Room(two), r), Js.small(two, p, hp), K.p2.snd(Gc.Le(1n+l, 64n), Re.Room(two), r)), hp), h)

# LEMMA: a link
def link(+l: Nat, +two: Nat, +ks: Xs(), +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +i: U32, +hi: Gc.Le(1n+U32.to_nat(i), 128n), +n: No(Zo.Zones.have(Wo.Rel(), Js.At0(i))), +f: No(Zo.Zones.have(Qh.Four(), Wo.At0(i))), +h: Views(l, two, ks, u, w, v, x)) -> {S.Link(x, two, i) == S.Link(v, two, i) : Mu()}:
  +r = {room(l, two, ks, u, w, v, x, h) : Gc.And(Gc.Le(1n+l, 64n), Re.Room(two))}
  +p = Nat.add(Sl.Slice.links(two), U32.to_nat(i))
  +hp = {Sx.in.slice(two, U32.to_nat(i), hi) : Gc.Le(1n+p, Sl.Slice.size(two))}
  +a = Jk.Start(l, two)
  %Equal.sym(U32, U32.add(Gr.U(Sl.Slice.links(two)), i), Gr.U(p), Wo.link.nat(two, i)) : {Me.Read(x, 0, _) == Me.Read(v, 0, _) : Mu()}
  word(l, two, ks, u, w, v, x, p, hp, Js.high.no(a, two, i, U32.add(Ko.Start(l, two), Gr.U(p)), Equal.trans(Nat, U32.to_nat(U32.add(Ko.Start(l, two), Gr.U(p))), Nat.add(a, p), Nat.add(Nat.add(a, Sl.Slice.links(two)), U32.to_nat(i)), Oz.place(l, two, p, K.p2.fst(Gc.Le(1n+l, 64n), Re.Room(two), r), hp, K.p2.snd(Gc.Le(1n+l, 64n), Re.Room(two), r)),
    Equal.sym(Nat, Nat.add(Nat.add(a, Sl.Slice.links(two)), U32.to_nat(i)), Nat.add(a, p), K.add.assoc(a, Sl.Slice.links(two), U32.to_nat(i)))), n),
    Wo.moved(Qh.Four(), Nat.add(a, Sl.Slice.links(two)), i, U32.add(Ko.Start(l, two), Gr.U(p)), Equal.trans(Nat, U32.to_nat(U32.add(Ko.Start(l, two), Gr.U(p))), Nat.add(a, p), Nat.add(Nat.add(a, Sl.Slice.links(two)), U32.to_nat(i)), Oz.place(l, two, p, K.p2.fst(Gc.Le(1n+l, 64n), Re.Room(two), r), hp, K.p2.snd(Gc.Le(1n+l, 64n), Re.Room(two), r)),
    Equal.sym(Nat, Nat.add(Nat.add(a, Sl.Slice.links(two)), U32.to_nat(i)), Nat.add(a, p), K.add.assoc(a, Sl.Slice.links(two), U32.to_nat(i)))), f), h)

def links(+l: Nat, +two: Nat, +ks: Xs(), +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +i: U32, +y: U32, +hi: Gc.Le(1n+U32.to_nat(i), 128n), +n: No(Zo.Zones.have(Wo.Rel(), Js.At0(i))), +f: No(Zo.Zones.have(Qh.Four(), Wo.At0(i))), +h: Views(l, two, ks, u, w, v, x), +e: S.Link.is(v, two, i, y)) -> S.Link.is(x, two, i, y):
  Equal.trans(Mu(), S.Link(x, two, i), S.Link(v, two, i), Some{y}, link(l, two, ks, u, w, v, x, i, hi, n, f, h), e)

def zero(+l: Nat, +two: Nat, +ks: Xs(), +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +p: Nat, +hp: Js.Low(p), +y: U32, +h: Views(l, two, ks, u, w, v, x), +e: Cc.Read(v, Gr.U(p), y)) -> Cc.Read(x, Gr.U(p), y):
  Equal.trans(Mu(), Me.Read(x, 0, Gr.U(p)), Me.Read(v, 0, Gr.U(p)), Some{y}, low(l, two, ks, u, w, v, x, p, hp, h), e)

# What the state says of the lane
# -------------------------------

def status(+l: Nat, +two: Nat, +ks: Xs(), +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +h: Views(l, two, ks, u, w, v, x), s: N.Status.right(v)) -> N.Status.right(x):
  zero(l, two, ks, u, w, v, x, 0n, (Inl{{==}}, {==}), 0, h, s)

def blank(+l: Nat, +two: Nat, +ks: Xs(), +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +n: Lr.Nums, +t: Nt.Wd, +h: Views(l, two, ks, u, w, v, x), s: Fc.Blank(n, v, t)) -> Fc.Blank(n, x, t):
  (a, (b, ((c1, (c2, (c3, (c4, (c5, c6))))), (d1, (d2, (d3, (d4, d5))))))) = s
  (Cc.has.kept(n, t, v, x, 15n, low(l, two, ks, u, w, v, x, 30n, (Inr{{==}}, {==}), h), low(l, two, ks, u, w, v, x, 31n, (Inr{{==}}, {==}), h), a), (Cc.has.kept(n, Nt.Wd.num{0n}, v, x, 22n, low(l, two, ks, u, w, v, x, 44n, (Inr{{==}}, {==}), h), low(l, two, ks, u, w, v, x, 45n, (Inr{{==}}, {==}), h), b),
    ((zero(l, two, ks, u, w, v, x, 17n, (Inr{{==}}, {==}), 0, h, c1), (zero(l, two, ks, u, w, v, x, 19n, (Inr{{==}}, {==}), 0, h, c2), (zero(l, two, ks, u, w, v, x, 21n, (Inr{{==}}, {==}), 0, h, c3), (zero(l, two, ks, u, w, v, x, 23n, (Inr{{==}}, {==}), 0, h, c4), (zero(l, two, ks, u, w, v, x, 25n, (Inr{{==}}, {==}), 0, h, c5), zero(l, two, ks, u, w, v, x, 27n, (Inr{{==}}, {==}), 0, h, c6)))))),
      (zero(l, two, ks, u, w, v, x, 29n, (Inr{{==}}, {==}), 0, h, d1), (zero(l, two, ks, u, w, v, x, 41n, (Inr{{==}}, {==}), 0, h, d2), (zero(l, two, ks, u, w, v, x, 43n, (Inr{{==}}, {==}), 0, h, d3), (zero(l, two, ks, u, w, v, x, 51n, (Inr{{==}}, {==}), 0, h, d4), zero(l, two, ks, u, w, v, x, 55n, (Inr{{==}}, {==}), 0, h, d5))))))))

def helper(+l: Nat, +two: Nat, +ks: Xs(), +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +n: Lr.Nums, +h: Views(l, two, ks, u, w, v, x), s: Fc.Helper(n, v)) -> Fc.Helper(n, x):
  (b, (k0, (k1, (k2, (k3, (k4, (k5, (k6, (k7, (k8, (k9, k10))))))))))) = s
  (blank(l, two, ks, u, w, v, x, n, Nt.Wd.raw{Nil{}}, h, b), (zero(l, two, ks, u, w, v, x, 57n, (Inr{{==}}, {==}), 0, h, k0), (zero(l, two, ks, u, w, v, x, 64n, (Inr{{==}}, {==}), 0, h, k1), (zero(l, two, ks, u, w, v, x, 65n, (Inr{{==}}, {==}), 0, h, k2), (zero(l, two, ks, u, w, v, x, 32n, (Inr{{==}}, {==}), 0, h, k3), (zero(l, two, ks, u, w, v, x, 33n, (Inr{{==}}, {==}), 0, h, k4), (zero(l, two, ks, u, w, v, x, 34n, (Inr{{==}}, {==}), 0, h, k5), (zero(l, two, ks, u, w, v, x, 35n, (Inr{{==}}, {==}), 0, h, k6), (zero(l, two, ks, u, w, v, x, 36n, (Inr{{==}}, {==}), 0, h, k7), (zero(l, two, ks, u, w, v, x, 37n, (Inr{{==}}, {==}), 0, h, k8), (zero(l, two, ks, u, w, v, x, 38n, (Inr{{==}}, {==}), 0, h, k9), zero(l, two, ks, u, w, v, x, 39n, (Inr{{==}}, {==}), 0, h, k10))))))))))))

def made(+l: Nat, +two: Nat, +ks: Xs(), +u: Mm.Buffers, +w: Mm.Buffers, +v: Mm.Buffers, +x: Mm.Buffers, +k: U32, +h: Views(l, two, ks, u, w, v, x), s: N.Made.before(v, two, k)) -> N.Made.before(x, two, k):
  (+y, (a, b)) = s
  (y, (links(l, two, ks, u, w, v, x, G.At.made(), y, {==}, {==}, {==}, h, a), b))

# The link 87
# -----------

# the save writes no word of its list there
def ne.if(q: Bool, +two: Nat, +j: U32, +i: U32, +e: {U32.is_eq(J.Link.word(two, j), J.Link.word(two, i)) == q : Bool}, +no: {U32.is_eq(j, i) == False{} : Bool}) -> S.Yes(Bool.not(q)):
  match q:
    case False{}:
      {==}
    case True{}:
      +a = Gr.U(Sl.Slice.links(two))
      +c = {Equal.trans(U32, U32.add(j, a), U32.add(a, j), U32.add(i, a), Gr.comm(j, a), Equal.trans(U32, U32.add(a, j), U32.add(a, i), U32.add(i, a), Q.eq.of(U32.add(a, j), U32.add(a, i), e), Gr.comm(a, i))) : {U32.add(j, a) == U32.add(i, a) : U32}}
      K.ft(S.Yes(False{}), Equal.trans(Bool, True{}, U32.is_eq(j, i), False{}, Equal.sym(Bool, U32.is_eq(j, i), True{}, (%Gr.cancel(j, i, a, c) : {U32.is_eq(j, _) == True{} : Bool}; Q.eq.same(j))), no))

def ne(+two: Nat, +j: U32, +i: U32, +no: {U32.is_eq(j, i) == False{} : Bool}) -> S.Yes(Bool.not(U32.is_eq(J.Link.word(two, j), J.Link.word(two, i)))):
  ne.if(U32.is_eq(J.Link.word(two, j), J.Link.word(two, i)), two, j, i, {==}, no)

def low.ne(+two: Nat, +k: Nat, +i: U32, +sm: Sw.Small(two), +h: {U32.is_lt(i, 128) == True{} : Bool}, +fk: {Nu.fits(Nm.n32(), k) == True{} : Bool}, +c: {Cmp.is_eq(Nat.cmp(k, Nat.add(Sl.Slice.links(two), U32.to_nat(i)))) == False{} : Bool}) -> S.Yes(Bool.not(U32.is_eq(Gr.U(k), J.Link.word(two, i)))):
  +m = Nat.add(Sl.Slice.links(two), U32.to_nat(i))
  +le = {(%K.add.comm(Sl.Slice.links(two), 128n) : {Nat.is_le(m, _) == True{} : Bool}; K.le.mono(Sl.Slice.links(two), U32.to_nat(i), 128n, K.lt.weak(U32.to_nat(i), 128n, Q.lt.nat(i, 128, h)))) : {Nat.is_le(m, Sl.Slice.size(two)) == True{} : Bool}}
  %Equal.sym(Bool, U32.is_eq(Gr.U(k), J.Link.word(two, i)), False{}, (%Equal.sym(U32, J.Link.word(two, i), Gr.U(m), B.sum(two, i)) : {U32.is_eq(Gr.U(k), _) == False{} : Bool};
    (%Equal.sym(Cmp, U32.cmp(Gr.U(k), Gr.U(m)), Nat.cmp(k, m), Q.cmp(Nm.n32(), k, m, fk, Nu.fits.le(Nm.n32(), m, Sl.Slice.size(two), le, Ln.fits(two, sm)))) : {Cmp.is_eq(_) == False{} : Bool}; c))) : S.Yes(Bool.not(_))
  {==}

def and(+a: Bool, +b: Bool, +x: S.Yes(a), +y: S.Yes(b)) -> S.Yes(Bool.and(a, b)):
  K.and.i(a, b, x, y)

def free.full(+two: Nat, +ks: Xs(), +sm: Sw.Small(two)) -> Ts.Free(0, J.Link.word(two, G.At.full()), Sw2.Words(Sw2.Calm(two), two), ks):
  +z = J.Link.word(two, G.At.full())
  (and(Bool.not(U32.is_eq(J.Link.word(two, G.At.echo()), z)), Ts.Miss([J.Link.word(two, U32.inc(G.At.echo())), J.Link.word(two, 17), 6, 7, 8, 9, 10, J.Link.word(two, 45), J.Link.word(two, 20), J.Link.word(two, 21), J.Link.word(two, 22), J.Link.word(two, 44), J.Link.word(two, G.At.ready())], z), ne(two, G.At.echo(), G.At.full(), {==}),
    and(Bool.not(U32.is_eq(J.Link.word(two, U32.inc(G.At.echo())), z)), Ts.Miss([J.Link.word(two, 17), 6, 7, 8, 9, 10, J.Link.word(two, 45), J.Link.word(two, 20), J.Link.word(two, 21), J.Link.word(two, 22), J.Link.word(two, 44), J.Link.word(two, G.At.ready())], z), ne(two, U32.inc(G.At.echo()), G.At.full(), {==}),
    and(Bool.not(U32.is_eq(J.Link.word(two, 17), z)), Ts.Miss([6, 7, 8, 9, 10, J.Link.word(two, 45), J.Link.word(two, 20), J.Link.word(two, 21), J.Link.word(two, 22), J.Link.word(two, 44), J.Link.word(two, G.At.ready())], z), ne(two, 17, G.At.full(), {==}),
    and(Bool.not(U32.is_eq(6, z)), Ts.Miss([7, 8, 9, 10, J.Link.word(two, 45), J.Link.word(two, 20), J.Link.word(two, 21), J.Link.word(two, 22), J.Link.word(two, 44), J.Link.word(two, G.At.ready())], z), low.ne(two, 6n, G.At.full(), sm, {==}, {==}, {==}),
    and(Bool.not(U32.is_eq(7, z)), Ts.Miss([8, 9, 10, J.Link.word(two, 45), J.Link.word(two, 20), J.Link.word(two, 21), J.Link.word(two, 22), J.Link.word(two, 44), J.Link.word(two, G.At.ready())], z), low.ne(two, 7n, G.At.full(), sm, {==}, {==}, {==}),
    and(Bool.not(U32.is_eq(8, z)), Ts.Miss([9, 10, J.Link.word(two, 45), J.Link.word(two, 20), J.Link.word(two, 21), J.Link.word(two, 22), J.Link.word(two, 44), J.Link.word(two, G.At.ready())], z), low.ne(two, 8n, G.At.full(), sm, {==}, {==}, {==}),
    and(Bool.not(U32.is_eq(9, z)), Ts.Miss([10, J.Link.word(two, 45), J.Link.word(two, 20), J.Link.word(two, 21), J.Link.word(two, 22), J.Link.word(two, 44), J.Link.word(two, G.At.ready())], z), low.ne(two, 9n, G.At.full(), sm, {==}, {==}, {==}),
    and(Bool.not(U32.is_eq(10, z)), Ts.Miss([J.Link.word(two, 45), J.Link.word(two, 20), J.Link.word(two, 21), J.Link.word(two, 22), J.Link.word(two, 44), J.Link.word(two, G.At.ready())], z), low.ne(two, 10n, G.At.full(), sm, {==}, {==}, {==}),
    and(Bool.not(U32.is_eq(J.Link.word(two, 45), z)), Ts.Miss([J.Link.word(two, 20), J.Link.word(two, 21), J.Link.word(two, 22), J.Link.word(two, 44), J.Link.word(two, G.At.ready())], z), ne(two, 45, G.At.full(), {==}),
    and(Bool.not(U32.is_eq(J.Link.word(two, 20), z)), Ts.Miss([J.Link.word(two, 21), J.Link.word(two, 22), J.Link.word(two, 44), J.Link.word(two, G.At.ready())], z), ne(two, 20, G.At.full(), {==}),
    and(Bool.not(U32.is_eq(J.Link.word(two, 21), z)), Ts.Miss([J.Link.word(two, 22), J.Link.word(two, 44), J.Link.word(two, G.At.ready())], z), ne(two, 21, G.At.full(), {==}),
    and(Bool.not(U32.is_eq(J.Link.word(two, 22), z)), Ts.Miss([J.Link.word(two, 44), J.Link.word(two, G.At.ready())], z), ne(two, 22, G.At.full(), {==}),
    and(Bool.not(U32.is_eq(J.Link.word(two, 44), z)), Ts.Miss([J.Link.word(two, G.At.ready())], z), ne(two, 44, G.At.full(), {==}),
    and(Bool.not(U32.is_eq(J.Link.word(two, G.At.ready()), z)), True{}, ne(two, G.At.ready(), G.At.full(), {==}),
    {==})))))))))))))), {==})

# LEMMA
def save.full(+two: Nat, +v: Mm.Buffers, +y: Mm.Buffers, +ks: Xs(), +sm: Sw.Small(two), h: J.Writes(v, y, Sw2.Words(Sw2.Calm(two), two), ks)) -> {S.Link(y, two, G.At.full()) == S.Link(v, two, G.At.full()) : Mu()}:
  Ts.stay(v, y, Sw2.Words(Sw2.Calm(two), two), ks, 0, J.Link.word(two, G.At.full()), free.full(two, ks, sm), h)

def seen.full(+l: Nat, +two: Nat, +v: Mm.Buffers, +ds: Mm.Buffers, +h: S.View.of(ds, l, two, v)) -> {S.Link(v, two, G.At.full()) == Me.Read(ds, 0, Fw.Spot(Ln.Start(l, two), Fd.Rl(two))) : Mu()}:
  %Equal.sym(U32, J.Link.word(two, G.At.full()), Gr.U(Nat.add(Sl.Slice.links(two), 87n)), B.sum(two, G.At.full())) : {S.Link(v, two, G.At.full()) == Me.Read(ds, 0, U32.add(Ln.Start(l, two), _)) : Mu()}
  Wo.seen(l, two, G.At.full(), v, ds, {==}, Qw.words(l, two, v, ds, h))

def full.of(+j: U32, +u: Mm.Buffers, +ds: Mm.Buffers, +vu: Mm.Buffers, +y: Mm.Buffers, +two: Nat, e: {S.Link(y, two, G.At.full()) == Me.Read(ds, 0, j) : Mu()}, a: {S.Link(vu, two, G.At.full()) == Me.Read(u, 0, j) : Mu()}, t: Fw.Bits(j, u, ds), h: N.Full.right(two, vu)) -> N.Full.right(two, y):
  match t h:
    case Inr{Inl{x}} _:
      Inl{Equal.trans(Mu(), S.Link(y, two, G.At.full()), Me.Read(ds, 0, j), Some{0}, e, x)}
    case Inr{Inr{x}} _:
      Inr{Equal.trans(Mu(), S.Link(y, two, G.At.full()), Me.Read(ds, 0, j), Some{1}, e, x)}
    case Inl{x} Inl{z}:
      Inl{K.trans3(Mu(), S.Link(y, two, G.At.full()), Me.Read(ds, 0, j), Me.Read(u, 0, j), Some{0}, e, x, Equal.trans(Mu(), Me.Read(u, 0, j), S.Link(vu, two, G.At.full()), Some{0}, Equal.sym(Mu(), S.Link(vu, two, G.At.full()), Me.Read(u, 0, j), a), z))}
    case Inl{x} Inr{z}:
      Inr{K.trans3(Mu(), S.Link(y, two, G.At.full()), Me.Read(ds, 0, j), Me.Read(u, 0, j), Some{1}, e, x, Equal.trans(Mu(), Me.Read(u, 0, j), S.Link(vu, two, G.At.full()), Some{1}, Equal.sym(Mu(), S.Link(vu, two, G.At.full()), Me.Read(u, 0, j), a), z))}

# LEMMA: what the state asks of the link stays true
def full(+l: Nat, +two: Nat, +u: Mm.Buffers, +vu: Mm.Buffers, +ds: Mm.Buffers, +v: Mm.Buffers, +y: Mm.Buffers, +ks: Xs(), +sm: Sw.Small(two), +a: S.View.of(u, l, two, vu), +b: S.View.of(ds, l, two, v), +wr: J.Writes(v, y, Sw2.Words(Sw2.Calm(two), two), ks), t: Fw.Bits(Fw.Spot(Ln.Start(l, two), Fd.Rl(two)), u, ds), h: N.Full.right(two, vu)) -> N.Full.right(two, y):
  +j = Fw.Spot(Ln.Start(l, two), Fd.Rl(two))
  full.of(j, u, ds, vu, y, two, Equal.trans(Mu(), S.Link(y, two, G.At.full()), S.Link(v, two, G.At.full()), Me.Read(ds, 0, j), save.full(two, v, y, ks, sm, wr), seen.full(l, two, v, ds, b)), seen.full(l, two, vu, u, a), t, h)
