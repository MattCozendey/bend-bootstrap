# lanes: a new nursery, the pieces, and a clean start keep one writer for each word
# =================================================================================
#
# Nursery.next, Pieces.start, Clean and Fresh of ../../Machine/group.bend on the memory of a lane that has no cell of its own: lanes_show.bend, Space.empty.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P
import ./lanes_show.bend as Sh

# The last lane
# -------------

# each of ps ends at a or before
def Below(ps: H.Spots(), +a: Nat) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Gc.Spot{+x, +n}, rest}:
      Gc.And(Gc.Le(Nat.add(n, x), a), Below(rest, a))

# all that is not the old space of the lane l lies before a, where that starts: so this lane may get more memory at its end
def Last(+y: Rt.Layout, +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +a: Nat) -> Data:
  Gc.And(Below(shown, a), Gc.And(Below(notes, a), Below(P.Spans(P.Lanes.less(ss, l), y), a)))

def below.apart(ps: H.Spots(), +a: Nat, +n: Nat, h: Below(ps, a)) -> Hp.Spots.apart(ps, a, n):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+x, +k}, rest} Tuple{c, t}:
      (Inr{c}, below.apart(rest, a, n, t))

# the old space of a lane lies past the words 0 to 3, as it lies past the frames that the lane watches
def watch.low(+base: Nat, +a: Nat, h: Below([Sh.Watch(base)], a)) -> Gc.Le(4n, a):
  (w, _) = h
  K.le.trans(4n, S.Watch.words(), a, {==}, K.le.trans(S.Watch.words(), Nat.add(S.Watch.words(), Nat.sub(base, S.Watch.words())), a, K.le.add(S.Watch.words(), Nat.sub(base, S.Watch.words())), w))

# the place from a on, however large, is free for the lane
def last.free(+y: Rt.Layout, +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +a: Nat, +n: Nat, h: Last(y, shown, notes, ss, l, a), w: Gc.Le(4n, a)) -> P.Free([Gc.Spot{a, n}], y, shown, notes, ss, l):
  (h1, (h2, h3)) = h
  ((below.apart(shown, a, n, h1), Unit{}), ((below.apart(notes, a, n, h2), Unit{}), ((below.apart(P.Spans(P.Lanes.less(ss, l), y), a, n, h3), Unit{}), (Inl{w}, Unit{}))))

def free.con(+q: Gc.Spot, +qs: H.Spots(), +y: Rt.Layout, +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, h: P.Free([q], y, shown, notes, ss, l), g: P.Free(qs, y, shown, notes, ss, l)) -> P.Free(Con{q, qs}, y, shown, notes, ss, l):
  match q h g:
    case Gc.Spot{+a, +n} Tuple{Tuple{h1, _}, Tuple{Tuple{h2, _}, Tuple{Tuple{h3, _}, Tuple{h4, _}}}} Tuple{g1, Tuple{g2, Tuple{g3, g4}}}:
      ((h1, g1), ((h2, g2), ((h3, g3), (h4, g4))))

# the parts of the free places of a lane
def free.three(+w: Gc.Spot, +x: Gc.Spot, +z: Gc.Spot, +y: Rt.Layout, +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, h: P.Free([w, x, z], y, shown, notes, ss, l)) ->
  Gc.And(P.Free([w], y, shown, notes, ss, l), Gc.And(P.Free([x], y, shown, notes, ss, l), P.Free([z], y, shown, notes, ss, l))):
  match w x z h:
    case Gc.Spot{_, _} Gc.Spot{_, _} Gc.Spot{_, _} Tuple{Tuple{a1, Tuple{a2, a3}}, Tuple{Tuple{b1, Tuple{b2, b3}}, Tuple{Tuple{c1, Tuple{c2, c3}}, Tuple{d1, Tuple{d2, d3}}}}}:
      (((a1, Unit{}), ((b1, Unit{}), ((c1, Unit{}), (d1, Unit{})))), (((a2, Unit{}), ((b2, Unit{}), ((c2, Unit{}), (d2, Unit{})))), (a3, (b3, (c3, d3)))))

def F(+q: Gc.Spot, +y: Rt.Layout, +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat) -> Data:
  P.Free([q], y, shown, notes, ss, l)

# those of the lane that has the memory s
def free.lane.slack(+y: Rt.Layout, +t: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +hp: Nat, +lim: Nat, +base: Nat, +a: Nat, +end: Nat, +next: Nt.Wd, e: Ap.Of(ss, l, Sh.Space.slack(t, hp, lim, base, a, end, next)),
  fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss})) -> Gc.And(F(Sh.Watch(base), y, shown, notes, ss, l), Gc.And(F(Sh.Sub(hp, Sh.Near(y, lim)), y, shown, notes, ss, l), F(Sh.Sub(a, end), y, shown, notes, ss, l))):
  free.three(Sh.Watch(base), Sh.Sub(hp, Sh.Near(y, lim)), Sh.Sub(a, end), y, shown, notes, ss, l, P.free.own(y, m, shown, notes, ss, l, Sh.Space.slack(t, hp, lim, base, a, end, next), e, fine))

def free.lane(+y: Rt.Layout, +k: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +hp: Nat, +lim: Nat, +base: Nat, +a: Nat, +end: Nat, +next: Nt.Wd, e: Ap.Of(ss, l, Sh.Space.empty(k, hp, lim, base, a, end, next)),
  fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss})) -> Gc.And(F(Sh.Watch(base), y, shown, notes, ss, l), Gc.And(F(Sh.Sub(hp, Sh.Near(y, lim)), y, shown, notes, ss, l), F(Sh.Sub(a, end), y, shown, notes, ss, l))):
  free.lane.slack(y, Nat.add(k, a), m, shown, notes, ss, l, hp, lim, base, a, end, next, e, fine)

def spans.are(+y: Rt.Layout, +k: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +s: S.Space, e: Ap.Of(ss, l, s), fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss})) -> P.Are(S.Space.spans(y, s)):
  L.fst(P.Are(S.Space.spans(y, s)), S.Space.fit(y, s), Sh.own(y, m, shown, notes, ss, l, s, e, fine))

# A new nursery
# -------------

def near.is(+y: Rt.Layout, +n: Nat, +a: Nat, h: Gc.Le(Rt.Layout.spare(y), Nat.add(n, a))) -> {Sh.Near(y, Nat.sub(Nat.add(n, a), Rt.Layout.spare(y))) == Nat.add(n, a) : Nat}:
  K.le.sub(Rt.Layout.spare(y), Nat.add(n, a), h)

def next.are.of(+x: Nat, +j: Nat, +a: Nat, +c: Nat, +e: Nat, +ac: Gc.Le(a, c), h: Ap.Apart([Gc.Spot{x, j}], [Sh.Sub(a, c), Sh.Sub(c, e)])) -> P.Are([Gc.Spot{x, j}, Sh.Sub(a, c), Sh.Sub(c, e)]):
  (h0, _) = h
  (h0, ((Inl{Sh.sub.end(a, c, ac)}, Unit{}), (Unit{}, Unit{})))

# the three places have no overlap, when the watched frames are apart from all from a on
def next.are(+w: Gc.Spot, +a: Nat, +c: Nat, +e: Nat, +ac: Gc.Le(a, c), +ce: Gc.Le(c, e), h: Ap.Apart([Sh.Sub(a, e)], [w])) -> P.Are([w, Sh.Sub(a, c), Sh.Sub(c, e)]):
  match w:
    case Gc.Spot{+x, +j}:
      +ae = K.le.trans(a, c, e, ac, ce)
      +in = Sh.in.first(a, Nat.sub(e, a), Nil{})
      +c1 = {(P.in.part([Sh.Sub(a, e)], a, e, a, Nat.sub(c, a), K.le.refl(a), K.le.trans(Nat.add(Nat.sub(c, a), a), c, e, Sh.sub.end(a, c, ac), ce), ae, in),
        (P.in.part([Sh.Sub(a, e)], a, e, c, Nat.sub(e, c), ac, Sh.sub.end(c, e, ce), ae, in), Unit{})) : P.Cover([Sh.Sub(a, c), Sh.Sub(c, e)], [Sh.Sub(a, e)])}
      next.are.of(x, j, a, c, e, ac, Ap.apart.sym([Sh.Sub(a, c), Sh.Sub(c, e)], [Gc.Spot{x, j}], P.cover.apart([Sh.Sub(a, c), Sh.Sub(c, e)], [Sh.Sub(a, e)], [Gc.Spot{x, j}], c1, h)))

# LAW (Nursery.next): the lane l has no cell, and takes a nursery of n words from the start a of its old space on, which goes on behind it, up to e. all from a to e is free for it
def next.go.slack(+y: Rt.Layout, +t: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +base: Nat, +a: Nat, +n: Nat, +e: Nat, +next: Nt.Wd, +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), low: Gc.Le(Rt.Layout.start(y), base),
  +sn: Gc.Le(Rt.Layout.spare(y), Nat.add(n, a)), +ne: Gc.Le(Nat.add(n, a), e), fw: F(Sh.Watch(base), y, shown, notes, ss, l), fz: F(Sh.Sub(a, e), y, shown, notes, ss, l), wz: Ap.Apart([Sh.Sub(a, e)], [Sh.Watch(base)]),
  +last2: S.Cells.last(y, shown, notes, P.Lanes.put(ss, l, Sh.Space.slack(t, a, Nat.sub(Nat.add(n, a), Rt.Layout.spare(y)), base, Nat.add(n, a), e, next)))) ->
  S.Cells.fine(y, S.Cells{m, shown, notes, P.Lanes.put(ss, l, Sh.Space.slack(t, a, Nat.sub(Nat.add(n, a), Rt.Layout.spare(y)), base, Nat.add(n, a), e, next))}):
  +c = Nat.add(n, a)
  +lim = Nat.sub(c, Rt.Layout.spare(y))
  +s2 = Sh.Space.slack(t, a, lim, base, c, e, next)
  +ac = K.le.right(n, a)
  +ae = K.le.trans(a, c, e, ac, ne)
  +qs = {[Sh.Watch(base), Sh.Sub(a, e)] : H.Spots()}
  +iz = {Inr{Sh.in.first(a, Nat.sub(e, a), Nil{})} : S.In(qs, a, Nat.sub(e, a))}
  +nr = near.is(y, n, a, sn)
  +cov = {(%Equal.sym(Nat, Sh.Near(y, lim), c, nr) : P.Cover([Sh.Watch(base), Sh.Sub(a, _), Sh.Sub(c, e)], qs);
    (Sh.in.first(Nat.sub(base, S.Watch.words()), S.Watch.words(), [Sh.Sub(a, e)]), (P.in.part(qs, a, e, a, Nat.sub(c, a), K.le.refl(a), K.le.trans(Nat.add(Nat.sub(c, a), a), c, e, Sh.sub.end(a, c, ac), ne), ae, iz),
      (P.in.part(qs, a, e, c, Nat.sub(e, c), ac, Sh.sub.end(c, e, ne), ae, iz), Unit{})))) : P.Cover(S.Space.spans(y, s2), qs)}
  +are = {(%Equal.sym(Nat, Sh.Near(y, lim), c, nr) : P.Are([Sh.Watch(base), Sh.Sub(a, _), Sh.Sub(c, e)]); next.are(Sh.Watch(base), a, c, e, ac, ne, wz)) : P.Are(S.Space.spans(y, s2))}
  +fr = free.con(Sh.Watch(base), [Sh.Sub(a, e)], y, shown, notes, ss, l, fw, fz)
  P.change(y, m, shown, notes, ss, l, s2, Nil{}, Nil{}, qs, Sh.fits(y, m, shown, notes, ss, fine), P.world(y, m, shown, notes, ss, l, fine), fr, Unit{}, Unit{}, cov, are,
    Sh.empty.fit.slack(y, t, a, lim, base, c, e, next, low, (%Equal.sym(Nat, Sh.Near(y, lim), c, nr) : Gc.Le(a, _); ac), ne), last2)

def next.go(+y: Rt.Layout, +k: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +base: Nat, +a: Nat, +n: Nat, +e: Nat, +next: Nt.Wd, +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), low: Gc.Le(Rt.Layout.start(y), base),
  +sn: Gc.Le(Rt.Layout.spare(y), Nat.add(n, a)), +ne: Gc.Le(Nat.add(n, a), e), fw: F(Sh.Watch(base), y, shown, notes, ss, l), fz: F(Sh.Sub(a, e), y, shown, notes, ss, l), wz: Ap.Apart([Sh.Sub(a, e)], [Sh.Watch(base)]),
  +last2: S.Cells.last(y, shown, notes, P.Lanes.put(ss, l, Sh.Space.empty(k, a, Nat.sub(Nat.add(n, a), Rt.Layout.spare(y)), base, Nat.add(n, a), e, next)))) ->
  S.Cells.fine(y, S.Cells{m, shown, notes, P.Lanes.put(ss, l, Sh.Space.empty(k, a, Nat.sub(Nat.add(n, a), Rt.Layout.spare(y)), base, Nat.add(n, a), e, next))}):
  next.go.slack(y, Nat.add(k, Nat.add(n, a)), m, shown, notes, ss, l, base, a, n, e, next, fine, low, sn, ne, fw, fz, wz, last2)


def base.low.slack(+y: Rt.Layout, +t: Nat, +hp: Nat, +lim: Nat, +base: Nat, +a: Nat, +end: Nat, +next: Nt.Wd, h: S.Space.fit(y, Sh.Space.slack(t, hp, lim, base, a, end, next))) -> Gc.Le(Rt.Layout.start(y), base):
  (l, _) = h
  l

def base.low(+y: Rt.Layout, +k: Nat, +hp: Nat, +lim: Nat, +base: Nat, +a: Nat, +end: Nat, +next: Nt.Wd, h: S.Space.fit(y, Sh.Space.empty(k, hp, lim, base, a, end, next))) -> Gc.Le(Rt.Layout.start(y), base):
  base.low.slack(y, Nat.add(k, a), hp, lim, base, a, end, next, h)

def three.wz(+w: Gc.Spot, +x: Gc.Spot, +a: Nat, +n: Nat, h: P.Are([w, x, Gc.Spot{a, n}])) -> Ap.Apart([Gc.Spot{a, n}], [w]):
  match w x h:
    case Gc.Spot{+b, +j} Gc.Spot{_, _} Tuple{Tuple{_, Tuple{c, _}}, _}:
      ((Ap.swap(Gc.Le(Nat.add(j, b), a), Gc.Le(Nat.add(n, a), b), c), Unit{}), Unit{})

# in the memory that the lane has: a helper in its piece, and the first lane too
def next.fine.slack(+y: Rt.Layout, +t: Nat, +t2: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +hp: Nat, +lim: Nat, +base: Nat, +a: Nat, +end: Nat, +next: Nt.Wd, +n: Nat,
  +e: Ap.Of(ss, l, Sh.Space.slack(t, hp, lim, base, a, end, next)), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), sn: Gc.Le(Rt.Layout.spare(y), Nat.add(n, a)), ne: Gc.Le(Nat.add(n, a), end),
  +last2: S.Cells.last(y, shown, notes, P.Lanes.put(ss, l, Sh.Space.slack(t2, a, Nat.sub(Nat.add(n, a), Rt.Layout.spare(y)), base, Nat.add(n, a), end, next)))) ->
  S.Cells.fine(y, S.Cells{m, shown, notes, P.Lanes.put(ss, l, Sh.Space.slack(t2, a, Nat.sub(Nat.add(n, a), Rt.Layout.spare(y)), base, Nat.add(n, a), end, next))}):
  +s = Sh.Space.slack(t, hp, lim, base, a, end, next)
  +x = Sh.Sub(hp, Sh.Near(y, lim))
  +f = free.lane.slack(y, t, m, shown, notes, ss, l, hp, lim, base, a, end, next, e, fine)
  +o = Sh.own(y, m, shown, notes, ss, l, s, e, fine)
  next.go.slack(y, t2, m, shown, notes, ss, l, base, a, n, end, next, fine, base.low.slack(y, t, hp, lim, base, a, end, next, L.snd(P.Are(S.Space.spans(y, s)), S.Space.fit(y, s), o)), sn, ne, L.fst(F(Sh.Watch(base), y, shown, notes, ss, l), Gc.And(F(Sh.Sub(hp, Sh.Near(y, lim)), y, shown, notes, ss, l), F(Sh.Sub(a, end), y, shown, notes, ss, l)), f), L.snd(F(Sh.Sub(hp, Sh.Near(y, lim)), y, shown, notes, ss, l), F(Sh.Sub(a, end), y, shown, notes, ss, l), L.snd(F(Sh.Watch(base), y, shown, notes, ss, l), Gc.And(F(Sh.Sub(hp, Sh.Near(y, lim)), y, shown, notes, ss, l), F(Sh.Sub(a, end), y, shown, notes, ss, l)), f)),
    three.wz(Sh.Watch(base), x, a, Nat.sub(end, a), L.fst(P.Are(S.Space.spans(y, s)), S.Space.fit(y, s), o)), last2)

def next.fine(+y: Rt.Layout, +k: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +hp: Nat, +lim: Nat, +base: Nat, +a: Nat, +end: Nat, +next: Nt.Wd, +n: Nat,
  +e: Ap.Of(ss, l, Sh.Space.empty(k, hp, lim, base, a, end, next)), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), sn: Gc.Le(Rt.Layout.spare(y), Nat.add(n, a)), ne: Gc.Le(Nat.add(n, a), end),
  +last2: S.Cells.last(y, shown, notes, P.Lanes.put(ss, l, Sh.Space.empty(k, a, Nat.sub(Nat.add(n, a), Rt.Layout.spare(y)), base, Nat.add(n, a), end, next)))) ->
  S.Cells.fine(y, S.Cells{m, shown, notes, P.Lanes.put(ss, l, Sh.Space.empty(k, a, Nat.sub(Nat.add(n, a), Rt.Layout.spare(y)), base, Nat.add(n, a), end, next))}):
  next.fine.slack(y, Nat.add(k, a), Nat.add(k, Nat.add(n, a)), m, shown, notes, ss, l, hp, lim, base, a, end, next, n, e, fine, sn, ne, last2)

# the first lane, whose memory gets longer, up to e
def next.last.slack(+y: Rt.Layout, +t: Nat, +t2: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +hp: Nat, +lim: Nat, +base: Nat, +a: Nat, +end: Nat, +next: Nt.Wd, +n: Nat, +e2: Nat,
  +e: Ap.Of(ss, l, Sh.Space.slack(t, hp, lim, base, a, end, next)), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), last: Last(y, shown, notes, ss, l, a), +wa: Below([Sh.Watch(base)], a), sn: Gc.Le(Rt.Layout.spare(y), Nat.add(n, a)), ne: Gc.Le(Nat.add(n, a), e2),
  +last2: S.Cells.last(y, shown, notes, P.Lanes.put(ss, l, Sh.Space.slack(t2, a, Nat.sub(Nat.add(n, a), Rt.Layout.spare(y)), base, Nat.add(n, a), e2, next)))) ->
  S.Cells.fine(y, S.Cells{m, shown, notes, P.Lanes.put(ss, l, Sh.Space.slack(t2, a, Nat.sub(Nat.add(n, a), Rt.Layout.spare(y)), base, Nat.add(n, a), e2, next))}):
  +s = Sh.Space.slack(t, hp, lim, base, a, end, next)
  +f = free.lane.slack(y, t, m, shown, notes, ss, l, hp, lim, base, a, end, next, e, fine)
  next.go.slack(y, t2, m, shown, notes, ss, l, base, a, n, e2, next, fine, base.low.slack(y, t, hp, lim, base, a, end, next, L.snd(P.Are(S.Space.spans(y, s)), S.Space.fit(y, s), Sh.own(y, m, shown, notes, ss, l, s, e, fine))), sn, ne,
    L.fst(F(Sh.Watch(base), y, shown, notes, ss, l), Gc.And(F(Sh.Sub(hp, Sh.Near(y, lim)), y, shown, notes, ss, l), F(Sh.Sub(a, end), y, shown, notes, ss, l)), f), last.free(y, shown, notes, ss, l, a, Nat.sub(e2, a), last, watch.low(base, a, wa)), (below.apart([Sh.Watch(base)], a, Nat.sub(e2, a), wa), Unit{}), last2)

def next.last(+y: Rt.Layout, +k: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +hp: Nat, +lim: Nat, +base: Nat, +a: Nat, +end: Nat, +next: Nt.Wd, +n: Nat, +e2: Nat,
  +e: Ap.Of(ss, l, Sh.Space.empty(k, hp, lim, base, a, end, next)), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), last: Last(y, shown, notes, ss, l, a), +wa: Below([Sh.Watch(base)], a), sn: Gc.Le(Rt.Layout.spare(y), Nat.add(n, a)), ne: Gc.Le(Nat.add(n, a), e2),
  +last2: S.Cells.last(y, shown, notes, P.Lanes.put(ss, l, Sh.Space.empty(k, a, Nat.sub(Nat.add(n, a), Rt.Layout.spare(y)), base, Nat.add(n, a), e2, next)))) ->
  S.Cells.fine(y, S.Cells{m, shown, notes, P.Lanes.put(ss, l, Sh.Space.empty(k, a, Nat.sub(Nat.add(n, a), Rt.Layout.spare(y)), base, Nat.add(n, a), e2, next))}):
  next.last.slack(y, Nat.add(k, a), Nat.add(k, Nat.add(n, a)), m, shown, notes, ss, l, hp, lim, base, a, end, next, n, e2, e, fine, last, wa, sn, ne, last2)

# The pieces
# ----------

# n pieces of p words from b on, for the lanes 1, 2 and so on
def Pieces(n: Nat, +b: Nat, +p: Nat) -> H.Spots():
  match n:
    case 0n:
      Nil{}
    case 1n+m:
      Con{Gc.Spot{b, p}, Pieces(m, Nat.add(p, b), p)}

def Pieces.end(n: Nat, +b: Nat, +p: Nat) -> Nat:
  match n:
    case 0n:
      b
    case 1n+m:
      Pieces.end(m, Nat.add(p, b), p)

def pieces.le(n: Nat, +b: Nat, +p: Nat) -> Gc.Le(b, Pieces.end(n, b, p)):
  match n:
    case 0n:
      K.le.refl(b)
    case 1n+(+m):
      K.le.trans(b, Nat.add(p, b), Pieces.end(m, Nat.add(p, b), p), K.le.right(p, b), pieces.le(m, Nat.add(p, b), p))

def pieces.within(n: Nat, +b: Nat, +p: Nat) -> Ap.Within(Pieces(n, b, p), b, Pieces.end(n, b, p)):
  match n:
    case 0n:
      Unit{}
    case 1n+(+m):
      +c = Nat.add(p, b)
      ((K.le.refl(b), pieces.le(m, c, p)), Sh.within.low(Pieces(m, c, p), b, c, Pieces.end(m, c, p), K.le.right(p, b), pieces.within(m, c, p)))

def pieces.are(n: Nat, +b: Nat, +p: Nat) -> P.Are(Pieces(n, b, p)):
  match n:
    case 0n:
      Unit{}
    case 1n+(+m):
      +c = Nat.add(p, b)
      (Sh.one.above(b, p, Pieces(m, c, p), c, Pieces.end(m, c, p), K.le.refl(c), pieces.within(m, c, p)), pieces.are(m, c, p))

def three.are(+w: Gc.Spot, +x: Gc.Spot, +z: Gc.Spot, wx: Ap.Apart([w], [x]), wz: Ap.Apart([w], [z]), xz: Ap.Apart([x], [z])) -> P.Are([w, x, z]):
  match w x z wx wz xz:
    case Gc.Spot{_, _} Gc.Spot{_, _} Gc.Spot{_, _} Tuple{Tuple{a, _}, _} Tuple{Tuple{b, _}, _} Tuple{Tuple{c, _}, _}:
      ((a, (b, Unit{})), ((c, Unit{}), (Unit{}, Unit{})))

def watch.near(+w: Gc.Spot, +x: Gc.Spot, +z: Gc.Spot, h: P.Are([w, x, z])) -> Ap.Apart([w], [x]):
  match w x z h:
    case Gc.Spot{_, _} Gc.Spot{_, _} Gc.Spot{_, _} Tuple{Tuple{c, _}, _}:
      ((c, Unit{}), Unit{})

# the pieces ps and the new old space, which are in the free place, and the watched frames w and the nursery x
def pieces.join(+w: Gc.Spot, +x: Gc.Spot, +ps: H.Spots(), +u: Nat, +e: Nat, +a: Nat, +j: Nat, +cp: P.Cover(ps, [Gc.Spot{a, j}]), +cu: P.Cover([Sh.Sub(u, e)], [Gc.Spot{a, j}]), +wz: Ap.Apart([Gc.Spot{a, j}], [w]), +xz: Ap.Apart([Gc.Spot{a, j}], [x]), +wx: Ap.Apart([w], [x]),
  ap: P.Are(ps), pu: Ap.Apart(ps, [Sh.Sub(u, e)])) -> P.Are(Ap.app(ps, [w, x, Sh.Sub(u, e)])):
  +z = {[Sh.Sub(u, e)] : H.Spots()}
  +zw = P.cover.apart(z, [Gc.Spot{a, j}], [w], cu, wz)
  +zx = P.cover.apart(z, [Gc.Spot{a, j}], [x], cu, xz)
  P.are.join(ps, [w, x, Sh.Sub(u, e)], ap, three.are(w, x, Sh.Sub(u, e), wx, Ap.apart.sym(z, [w], zw), Ap.apart.sym(z, [x], zx)),
    P.apart.both(ps, [w], [x, Sh.Sub(u, e)], P.cover.apart(ps, [Gc.Spot{a, j}], [w], cp, wz), P.apart.both(ps, [x], z, P.cover.apart(ps, [Gc.Spot{a, j}], [x], cp, xz), pu)))

# LAW (Pieces.start): the first lane has shown its cells (lanes_show.bend, show.small with no notes), and is the last one. It leaves n pieces of p words from b on, and its old space goes on
# behind them, up to e. Each piece is a note, until its lane takes it
def pieces.fine.slack(+y: Rt.Layout, +t: Nat, +t2: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +hp: Nat, +lim: Nat, +base: Nat, +a: Nat, +end: Nat, +next: Nt.Wd, +n: Nat, +b: Nat, +p: Nat, +e2: Nat,
  +e: Ap.Of(ss, l, Sh.Space.slack(t, hp, lim, base, a, end, next)), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), last: Last(y, shown, notes, ss, l, a), +wa: Below([Sh.Watch(base)], a), +na: Below([Sh.Sub(hp, Sh.Near(y, lim))], a),
  +hn: Gc.Le(hp, Sh.Near(y, lim)), +ab: Gc.Le(a, b), +ue: Gc.Le(Pieces.end(n, b, p), e2),
  +last2: S.Cells.last(y, shown, Ap.app(Pieces(n, b, p), notes), P.Lanes.put(ss, l, Sh.Space.slack(t2, hp, lim, base, Pieces.end(n, b, p), e2, next)))) ->
  S.Cells.fine(y, S.Cells{m, shown, Ap.app(Pieces(n, b, p), notes), P.Lanes.put(ss, l, Sh.Space.slack(t2, hp, lim, base, Pieces.end(n, b, p), e2, next))}):
  +s = Sh.Space.slack(t, hp, lim, base, a, end, next)
  +u = Pieces.end(n, b, p)
  +s2 = Sh.Space.slack(t2, hp, lim, base, u, e2, next)
  +ps = Pieces(n, b, p)
  +x = Sh.Sub(hp, Sh.Near(y, lim))
  +j = Nat.sub(e2, a)
  +au = K.le.trans(a, b, u, ab, pieces.le(n, b, p))
  +ae = K.le.trans(a, u, e2, au, ue)
  +qs = {[Sh.Watch(base), x, Gc.Spot{a, j}] : H.Spots()}
  +iz = Sh.in.third(Nat.sub(base, S.Watch.words()), S.Watch.words(), hp, Nat.sub(Sh.Near(y, lim), hp), a, j)
  +i1 = Sh.in.first(a, j, Nil{})
  +f = free.lane.slack(y, t, m, shown, notes, ss, l, hp, lim, base, a, end, next, e, fine)
  +o = Sh.own(y, m, shown, notes, ss, l, s, e, fine)
  +wp = Sh.within.low(ps, a, b, u, ab, pieces.within(n, b, p))
  +cp = P.cover.within(ps, a, e2, qs, Ap.within.up(ps, a, u, e2, ue, wp), iz, ae)
  +cq = P.cover.within(ps, a, e2, [Gc.Spot{a, j}], Ap.within.up(ps, a, u, e2, ue, wp), i1, ae)
  +wu = Sh.sub.within(a, u, e2, au, ue)
  +cu = P.cover.within([Sh.Sub(u, e2)], a, e2, qs, wu, iz, ae)
  +cv = P.cover.within([Sh.Sub(u, e2)], a, e2, [Gc.Spot{a, j}], wu, i1, ae)
  +fr = free.con(Sh.Watch(base), [x, Gc.Spot{a, j}], y, shown, notes, ss, l, L.fst(F(Sh.Watch(base), y, shown, notes, ss, l), Gc.And(F(x, y, shown, notes, ss, l), F(Sh.Sub(a, end), y, shown, notes, ss, l)), f),
    free.con(x, [Gc.Spot{a, j}], y, shown, notes, ss, l, L.fst(F(x, y, shown, notes, ss, l), F(Sh.Sub(a, end), y, shown, notes, ss, l),
      L.snd(F(Sh.Watch(base), y, shown, notes, ss, l), Gc.And(F(x, y, shown, notes, ss, l), F(Sh.Sub(a, end), y, shown, notes, ss, l)), f)), last.free(y, shown, notes, ss, l, a, j, last, watch.low(base, a, wa))))
  +cw = Sh.in.first(Nat.sub(base, S.Watch.words()), S.Watch.words(), [x, Gc.Spot{a, j}])
  +cx = Sh.in.second(Nat.sub(base, S.Watch.words()), S.Watch.words(), hp, Nat.sub(Sh.Near(y, lim), hp), [Gc.Spot{a, j}])
  +wz = {(below.apart([Sh.Watch(base)], a, j, wa), Unit{}) : Ap.Apart([Gc.Spot{a, j}], [Sh.Watch(base)])}
  +xz = {(below.apart([x], a, j, na), Unit{}) : Ap.Apart([Gc.Spot{a, j}], [x])}
  +are = pieces.join(Sh.Watch(base), x, ps, u, e2, a, j, cq, cv, wz, xz, watch.near(Sh.Watch(base), x, Sh.Sub(a, end), L.fst(P.Are(S.Space.spans(y, s)), S.Space.fit(y, s), o)), pieces.are(n, b, p),
    Sh.side(ps, [Sh.Sub(u, e2)], b, u, e2, pieces.within(n, b, p), Sh.sub.within(u, u, e2, K.le.refl(u), ue)))
  P.change(y, m, shown, notes, ss, l, s2, Nil{}, ps, qs, Sh.fits(y, m, shown, notes, ss, fine), P.world(y, m, shown, notes, ss, l, fine), fr, Unit{}, cp, (cw, (cx, cu)), are,
    Sh.empty.fit.slack(y, t2, hp, lim, base, u, e2, next, base.low.slack(y, t, hp, lim, base, a, end, next, L.snd(P.Are(S.Space.spans(y, s)), S.Space.fit(y, s), o)), hn, ue), last2)

def pieces.fine(+y: Rt.Layout, +k: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +hp: Nat, +lim: Nat, +base: Nat, +a: Nat, +end: Nat, +next: Nt.Wd, +n: Nat, +b: Nat, +p: Nat, +e2: Nat,
  +e: Ap.Of(ss, l, Sh.Space.empty(k, hp, lim, base, a, end, next)), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), last: Last(y, shown, notes, ss, l, a), +wa: Below([Sh.Watch(base)], a), +na: Below([Sh.Sub(hp, Sh.Near(y, lim))], a),
  +hn: Gc.Le(hp, Sh.Near(y, lim)), +ab: Gc.Le(a, b), +ue: Gc.Le(Pieces.end(n, b, p), e2),
  +last2: S.Cells.last(y, shown, Ap.app(Pieces(n, b, p), notes), P.Lanes.put(ss, l, Sh.Space.empty(k, hp, lim, base, Pieces.end(n, b, p), e2, next)))) ->
  S.Cells.fine(y, S.Cells{m, shown, Ap.app(Pieces(n, b, p), notes), P.Lanes.put(ss, l, Sh.Space.empty(k, hp, lim, base, Pieces.end(n, b, p), e2, next))}):
  pieces.fine.slack(y, Nat.add(k, a), Nat.add(k, Pieces.end(n, b, p)), m, shown, notes, ss, l, hp, lim, base, a, end, next, n, b, p, e2, e, fine, last, wa, na, hn, ab, ue, last2)
