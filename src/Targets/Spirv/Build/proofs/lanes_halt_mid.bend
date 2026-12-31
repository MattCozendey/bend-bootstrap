# After a stop: the memory
# =========================
#
# A stop has collected into the old space at z, and the nursery starts again at o: behind the checkpoint, or where one lane has it. After Collected of ../../Machine/group.bend (lanes_halt_second.bend) the first lane has the
# memory alone. When a checkpoint is left, this is what the way into another stop asks (Before of lanes_halt_plan.bend): the first of two last stops comes to the second one like this, in the same turn.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/lane_room.bend as Lm
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as Rr
import ../../tuning.bend as Tu
import ./lanes_state.bend as S
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P
import ./lanes_show.bend as Sw
import ./lanes_fresh.bend as Fr
import ./lanes_now.bend as N
import ./lanes_make_numbers.bend as Mn
import ./lanes_halt_into.bend as Hi
import ./lanes_halt_start.bend as Hs
import ./lanes_halt_plan.bend as Hp0

def Spots() -> Data:
  List<&2, Gc.Spot>

def Words() -> Data:
  List<&2, Nt.Wd>

# What the collection leaves
# --------------------------

# the old space holds the cells cs, and ends in the memory
def Left(+z: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +cs: Spots()) -> Data:
  Gc.And(Gc.Regs.aged(from, to, cs, z, top), Gc.Le(top, end))

def left.apart(+y: Rt.Layout, +q: Rr.Places, +l: Nat, +top: Nat, +end: Nat, +e: {l == Lm.Lim(q) : Nat}, +sl: Gc.Le(Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q))), +le: Gc.Le(Nat.add(Rt.Layout.spare(y), l), end), ap: Lm.Apart(y, q, l, top)) -> Gc.Le(top, end):
  match ap:
    case Inl{Tuple{+ne, _}}:
      K.ff(Gc.Le(top, end), Equal.trans(Bool, False{}, Nat.is_eq(l, Lm.Lim(q)), True{}, Equal.sym(Bool, Nat.is_eq(l, Lm.Lim(q)), False{}, ne), (%e : {Nat.is_eq(l, _) == True{} : Bool}; K.eq.refl(l))))
    case Inr{+lt}:
      K.le.trans(top, Lm.Start(q), end, K.le.trans(top, 1n+top, Lm.Start(q), L.le.up(1n, top), lt), K.le.trans(Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q)), end, sl, (%e : Gc.Le(Nat.add(Rt.Layout.spare(y), _), end); le)))

# top is before the end of the memory
def left.end(+y: Rt.Layout, +q: Rr.Places, +hp: Nat, +l: Nat, +top: Nat, +end: Nat, +sl: Gc.Le(Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q))), ap: Lm.Apart(y, q, l, top), +hl: Gc.Le(hp, Nat.add(Rt.Layout.spare(y), l)), +le: Gc.Le(Nat.add(Rt.Layout.spare(y), l), end), o: Gc.Alt({l == Lm.Lim(q) : Nat}, Gc.Le(top, hp))) -> Gc.Le(top, end):
  match o:
    case Inr{e}:
      K.le.trans(top, hp, end, e, K.le.trans(hp, Nat.add(Rt.Layout.spare(y), l), end, hl, le))
    case Inl{+e}:
      left.apart(y, q, l, top, end, e, sl, le, ap)

# LEMMA: also when the collection ended in a room, which is behind the old space and is given up now
def left(+y: Rt.Layout, +q: Rr.Places, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +cs: Spots(), +sl: Gc.Le(Lm.Start(q), Nat.add(Rt.Layout.spare(y), Lm.Lim(q))), h: Lm.Fit(y, q, Gc.Regs{hp, l, from, to, top, full, end, next}, Nil{}, cs), t: Lm.Topped(q, Gc.Regs{hp, l, from, to, top, full, end, next}, cs)) -> Left(Lm.Old(q), from, to, top, full, end, next, cs):
  match h t:
    case Inl{Tuple{_, Tuple{_, Tuple{_, Tuple{+ag, +te}}}}} _:
      (ag, te)
    case Inr{Tuple{+ap, Tuple{_, Tuple{_, Tuple{_, Tuple{+hl, +le}}}}}} Tuple{+ag, +o}:
      (ag, left.end(y, q, hp, l, top, end, sl, ap, hl, le, o))

# The spare words are the end of the nursery
# ------------------------------------------

def spare.back(+y: Rt.Layout, +o: Nat, +z: Nat, +oz: Gc.Le(Nat.add(Rt.Layout.spare(y), o), z)) -> {Nat.add(Rt.Layout.spare(y), Nat.sub(z, Rt.Layout.spare(y))) == z : Nat}:
  K.le.sub(Rt.Layout.spare(y), z, K.le.trans(Rt.Layout.spare(y), Nat.add(Rt.Layout.spare(y), o), z, K.le.add(Rt.Layout.spare(y), o), oz))

def fit(+y: Rt.Layout, +m: Words(), +ks: Spots(), +base: Nat, +o: Nat, +z: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +cs: Spots(), +so: Gc.Le(Rt.Layout.start(y), base), +oz: Gc.Le(Nat.add(Rt.Layout.spare(y), o), z), h: Left(z, from, to, top, full, end, next, cs)) -> S.Space.fit(y, Hs.First(o, Nat.sub(z, Rt.Layout.spare(y)), base, z, o, Nat.sub(z, Rt.Layout.spare(y)), from, to, top, full, end, next, Nil{}, cs)):
  (+ag, +te) = h
  (so, Inl{({==}, (K.le.refl(o), ((%Equal.sym(Nat, Nat.add(Rt.Layout.spare(y), Nat.sub(z, Rt.Layout.spare(y))), z, spare.back(y, o, z, oz)) : Gc.Le(o, _); K.le.trans(o, Nat.add(Rt.Layout.spare(y), o), z, L.le.up(Rt.Layout.spare(y), o), oz)), (ag, te))))})

# No two places overlap
# ---------------------

def below(ks: Spots(), +lo: Nat, +o: Nat, +z: Nat, +oz: Gc.Le(o, z), h: Ap.Within(ks, lo, o)) -> S.Spots.below(ks, z):
  match ks h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{Tuple{_, r}, t}:
      ((%K.add.comm(n, a) : Gc.Le(_, z); K.le.trans(Nat.add(n, a), o, z, r, oz)), below(rest, lo, o, z, oz, t))

# cells from 4 to o are apart from the lowest words, and from all places from o on
def behind(ks: Spots(), +lo: Nat, +o: Nat, +z: Nat, +n: Nat, +oz: Gc.Le(o, z), h: Ap.Within(ks, lo, o)) -> Hp.Spots.apart(ks, z, n):
  match ks h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +k}, rest} Tuple{Tuple{_, r}, t}:
      (Inr{K.le.trans(Nat.add(k, a), o, z, r, oz)}, behind(rest, lo, o, z, n, oz, t))

def low(ks: Spots(), +lo: Nat, +o: Nat, +four: Gc.Le(4n, lo), h: Ap.Within(ks, lo, o)) -> Hp.Spots.apart(ks, 0n, 4n):
  match ks h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +k}, rest} Tuple{Tuple{l, _}, t}:
      (Inl{K.le.trans(4n, lo, a, four, l)}, low(rest, lo, o, four, t))

def flip(ks: Spots(), +a: Nat, +n: Nat, h: Hp.Spots.apart(ks, a, n)) -> Ap.Apart([Gc.Spot{a, n}], ks):
  (h, Unit{})

def three.of(+ks: Spots(), +a: Gc.Spot, +b: Gc.Spot, +c: Gc.Spot, x: Ap.Apart([a], ks), y: Ap.Apart([b], ks), z: Ap.Apart([c], ks)) -> Ap.Apart([a, b, c], ks):
  match a b c x y z:
    case Gc.Spot{_, _} Gc.Spot{_, _} Gc.Spot{_, _} Tuple{x0, _} Tuple{y0, _} Tuple{z0, _}:
      (x0, (y0, (z0, Unit{})))

def watch.end(+base: Nat, +lb: Gc.Le(Nat.add(4n, S.Watch.words()), base)) -> {Nat.add(S.Watch.words(), Nat.sub(base, S.Watch.words())) == base : Nat}:
  K.le.sub(S.Watch.words(), base, K.le.trans(S.Watch.words(), Nat.add(4n, S.Watch.words()), base, L.le.up(4n, S.Watch.words()), lb))

def watch.low(+base: Nat, +lb: Gc.Le(Nat.add(4n, S.Watch.words()), base)) -> Gc.Le(4n, Nat.sub(base, S.Watch.words())):
  +w = S.Watch.words()
  L.le.less(w, 4n, Nat.sub(base, w), (%Equal.sym(Nat, Nat.add(w, Nat.sub(base, w)), base, watch.end(base, lb)) : Gc.Le(Nat.add(w, 4n), _); (%K.add.comm(4n, w) : Gc.Le(_, base); lb)))

def watch.before(+base: Nat, +a: Nat, +lb: Gc.Le(Nat.add(4n, S.Watch.words()), base), +ba: Gc.Le(base, a)) -> Gc.Le(Nat.add(S.Watch.words(), Nat.sub(base, S.Watch.words())), a):
  %Equal.sym(Nat, Nat.add(S.Watch.words(), Nat.sub(base, S.Watch.words())), base, watch.end(base, lb)) : Gc.Le(_, a)
  ba

# the three places of the first lane, and none of them has a cell of ks
def spans(+ks: Spots(), +base: Nat, +o: Nat, +z: Nat, +end: Nat, +lb: Gc.Le(Nat.add(4n, S.Watch.words()), base), +bo: Gc.Le(base, o), +oz: Gc.Le(o, z), +wi: Ap.Within(ks, 32n, o), +wa: Hp.Spots.apart(ks, Nat.sub(base, S.Watch.words()), S.Watch.words())) -> Gc.And(P.Are([Sw.Watch(base), Sw.Sub(o, z), Sw.Sub(z, end)]), Gc.And(Ap.Apart(ks, [Sw.Watch(base), Sw.Sub(o, z), Sw.Sub(z, end)]), Hp.Spots.apart([Sw.Watch(base), Sw.Sub(o, z), Sw.Sub(z, end)], 0n, 4n))):
  +bz = K.le.trans(base, o, z, bo, oz)
  +w0 = K.le.trans(4n, Nat.add(4n, S.Watch.words()), base, {==}, lb)
  (Fr.three.are(Sw.Watch(base), Sw.Sub(o, z), Sw.Sub(z, end), ((Inl{watch.before(base, o, lb, bo)}, Unit{}), Unit{}), ((Inl{watch.before(base, z, lb, bz)}, Unit{}), Unit{}), ((Inl{Sw.sub.end(o, z, oz)}, Unit{}), Unit{})),
    (Ap.apart.sym([Sw.Watch(base), Sw.Sub(o, z), Sw.Sub(z, end)], ks, three.of(ks, Sw.Watch(base), Sw.Sub(o, z), Sw.Sub(z, end), flip(ks, Nat.sub(base, S.Watch.words()), S.Watch.words(), wa), flip(ks, o, Nat.sub(z, o), behind(ks, 32n, o, o, Nat.sub(z, o), K.le.refl(o), wi)), flip(ks, z, Nat.sub(end, z), behind(ks, 32n, o, z, Nat.sub(end, z), oz, wi)))),
      (Inl{watch.low(base, lb)}, (Inl{K.le.trans(4n, base, o, w0, bo)}, (Inl{K.le.trans(4n, base, z, w0, bz)}, Unit{})))))

def are(+ks: Spots(), +base: Nat, +o: Nat, +z: Nat, +end: Nat, +ka: S.Yes(S.Spots.are_apart(ks)), +wi: Ap.Within(ks, 32n, o), s: Gc.And(P.Are([Sw.Watch(base), Sw.Sub(o, z), Sw.Sub(z, end)]), Gc.And(Ap.Apart(ks, [Sw.Watch(base), Sw.Sub(o, z), Sw.Sub(z, end)]), Hp.Spots.apart([Sw.Watch(base), Sw.Sub(o, z), Sw.Sub(z, end)], 0n, 4n)))) -> S.Yes(S.Spots.are_apart(Con{S.Low.words(), Ap.app(ks, [Sw.Watch(base), Sw.Sub(o, z), Sw.Sub(z, end)])})):
  (+a, (+b, +c)) = s
  P.are.is(Con{S.Low.words(), Ap.app(ks, [Sw.Watch(base), Sw.Sub(o, z), Sw.Sub(z, end)])}, (P.apart.join(ks, [Sw.Watch(base), Sw.Sub(o, z), Sw.Sub(z, end)], 0n, 4n, low(ks, 32n, o, {==}, wi), c), P.are.join(ks, [Sw.Watch(base), Sw.Sub(o, z), Sw.Sub(z, end)], P.are.of(ks, ka), a, b)))

# LEMMA: the memory of the lanes: the first lane alone, and the shown cells before o
def fine(+y: Rt.Layout, +m: Words(), +ks: Spots(), +base: Nat, +o: Nat, +z: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +cs: Spots(), +oz: Gc.Le(Nat.add(Rt.Layout.spare(y), o), z), +so: Gc.Le(Rt.Layout.start(y), base), +lb: Gc.Le(Nat.add(4n, S.Watch.words()), base), +bo: Gc.Le(base, o), +ka: S.Yes(S.Spots.are_apart(ks)), +wi: Ap.Within(ks, 32n, o), +wa: Hp.Spots.apart(ks, Nat.sub(base, S.Watch.words()), S.Watch.words()), +h: Left(z, from, to, top, full, end, next, cs)) ->
  S.Cells.fine(y, S.Cells{m, ks, Nil{}, Con{S.Lane{0n, Hs.First(o, Nat.sub(z, Rt.Layout.spare(y)), base, z, o, Nat.sub(z, Rt.Layout.spare(y)), from, to, top, full, end, next, Nil{}, cs)}, Nil{}}}):
  +o1 = K.le.trans(o, Nat.add(Rt.Layout.spare(y), o), z, L.le.up(Rt.Layout.spare(y), o), oz)
  ((fit(y, m, ks, base, o, z, from, to, top, full, end, next, cs, so, oz, h), Unit{}), (({==}, (below(ks, 32n, o, z, o1, wi), (Unit{}, Unit{}))),
    (%Equal.sym(Nat, Nat.add(Rt.Layout.spare(y), Nat.sub(z, Rt.Layout.spare(y))), z, spare.back(y, o, z, oz)) : S.Yes(S.Spots.are_apart(Con{S.Low.words(), Ap.app(ks, [Sw.Watch(base), Sw.Sub(o, _), Sw.Sub(z, end)])}));
     are(ks, base, o, z, end, ka, wi, spans(ks, base, o, z, end, lb, bo, o1, wi, wa)))))

# The way into the second stop
# ----------------------------

def real.sides(ks: Spots(), +y: Rt.Layout, +b: Nat, h: N.Shown.real(ks, y), w: Ap.Within(ks, 32n, b)) -> Hi.Sides(ks, Rt.Layout.old(y), b):
  match ks h w:
    case Nil{} _ _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{Tuple{one, l}, r} Tuple{Tuple{_, e}, t}:
      ((one, (l, Inl{e})), real.sides(rest, y, b, r, t))

# what the first stop knows: ks are the shown cells before the end b of the checkpoint, and the nursery is one of the class c
def Between(+y: Rt.Layout, +ks: Spots(), +base: Nat, +b: Nat, +z: Nat, +c: U32) -> Data:
  Gc.And(Gc.And(S.Yes(S.Spots.are_apart(ks)), N.Shown.real(ks, y)), Gc.And(Gc.And(Ap.Within(ks, 32n, b), Hp.Spots.apart(ks, Nat.sub(base, S.Watch.words()), S.Watch.words())),
    Gc.And(Gc.And(Gc.Le(Nat.add(4n, S.Watch.words()), base), {base == Rt.Layout.start(y) : Nat}), Gc.And(Gc.Le(Nat.add(Rt.Layout.spare(y), Rt.Layout.old(y)), b),
      Gc.And({z == Nat.add(N.Nursery.words(c), b) : Nat}, Gc.And(Gc.Le(Rt.Layout.spare(y), N.Nursery.words(c)), Gc.Le(1n, N.Piece.pages(c))))))))

# LEMMA: after the first of two last stops, all is there that the way into the second one asks of the memory. There are no pieces, and no hole
def again(+y: Rt.Layout, +m: Words(), +ks: Spots(), +base: Nat, +b: Nat, +z: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +cs: Spots(), +p: U32, +c: U32, bt: Between(y, ks, base, b, z, c), h: Left(z, from, to, top, full, end, next, cs), +ne: Mn.Near(end)) ->
  Hp0.Before(y, m, ks, Nil{}, Nil{}, b, Nat.sub(z, Rt.Layout.spare(y)), base, z, b, Nat.sub(z, Rt.Layout.spare(y)), from, to, top, full, end, next, Nil{}, cs, b, 0n, Nil{}, p, c):
  ((+ka, +re), ((+wi, +wa), ((+lb, +eb), (+ob, (+ez, (+sn, +one)))))) = bt
  (+ag, +te) = h
  +old = Rt.Layout.old(y)
  +sb = K.le.trans(Rt.Layout.start(y), old, b, K.le.add(Rt.Layout.start(y), Rt.Layout.nursery(y)), K.le.trans(old, Nat.add(Rt.Layout.spare(y), old), b, L.le.up(Rt.Layout.spare(y), old), ob))
  +bb = K.le.trans(base, Rt.Layout.start(y), b, L.le.eq(base, Rt.Layout.start(y), eb), sb)
  +so = L.le.eq(Rt.Layout.start(y), base, Equal.sym(Nat, base, Rt.Layout.start(y), eb))
  +oz = {(%Equal.sym(Nat, z, Nat.add(N.Nursery.words(c), b), ez) : Gc.Le(Nat.add(Rt.Layout.spare(y), b), _); L.lin([Rt.Layout.spare(y), b, N.Nursery.words(c)], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{2n}, L.V{1n}}, [L.F{L.V{0n}, L.V{2n}}], (sn, Unit{}), {==})) : Gc.Le(Nat.add(Rt.Layout.spare(y), b), z)}
  +eq = spare.back(y, b, z, oz)
  (fine(y, m, ks, base, b, z, from, to, top, full, end, next, cs, oz, so, lb, bb, ka, wi, wa, (ag, te)), (L.le.eq(Nat.add(Rt.Layout.spare(y), Nat.sub(z, Rt.Layout.spare(y))), z, eq), (lb, (eb, (real.sides(ks, y, b, re, wi), (ob, (behind(ks, 32n, b, b, 0n, K.le.refl(b), wi), (Unit{}, (Unit{}, (Unit{}, (K.le.refl(b),
    ((%Equal.sym(Nat, Nat.add(Rt.Layout.spare(y), Nat.sub(z, Rt.Layout.spare(y))), z, eq) : Gc.Le(Nat.add(N.Nursery.words(c), b), _); L.le.eq(Nat.add(N.Nursery.words(c), b), z, Equal.sym(Nat, z, Nat.add(N.Nursery.words(c), b), ez))), (Unit{}, (one, (ne, te)))))))))))))))

# such a state: the layout of the tuning, one shown cell before the checkpoint ends, pieces of the class 3, and one cell in the old space
def real.between() -> Between(Tu.layout(), [Gc.Spot{U32.to_nat(263168), 2n}], 1024n, U32.to_nat(270336), U32.to_nat(303104), 3):
  (({==}, (({==}, {==}), Unit{})), (((({==}, {==}), Unit{}), (Inl{{==}}, Unit{})), (({==}, {==}), ({==}, ({==}, ({==}, {==}))))))

def real(+m: Words()) -> Hp0.Before(Tu.layout(), m, [Gc.Spot{U32.to_nat(263168), 2n}], Nil{}, Nil{}, U32.to_nat(270336), Nat.sub(U32.to_nat(303104), 64n), 1024n, U32.to_nat(303104), U32.to_nat(270336), Nat.sub(U32.to_nat(303104), 64n), Nt.Wd.adr{U32.to_nat(303104)}, Nt.Wd.adr{U32.to_nat(303168)}, U32.to_nat(303106), U32.to_nat(303168), U32.to_nat(319488), Nt.Wd.num{0n}, Nil{}, [Gc.Spot{U32.to_nat(303104), 2n}], U32.to_nat(270336), 0n, Nil{}, 0, 3):
  again(Tu.layout(), m, [Gc.Spot{U32.to_nat(263168), 2n}], 1024n, U32.to_nat(270336), U32.to_nat(303104), Nt.Wd.adr{U32.to_nat(303104)}, Nt.Wd.adr{U32.to_nat(303168)}, U32.to_nat(303106), U32.to_nat(303168), U32.to_nat(319488), Nt.Wd.num{0n}, [Gc.Spot{U32.to_nat(303104), 2n}], 0, 3, real.between(), (({==}, ({==}, ({==}, ({==}, {==})))), {==}), {==})
