# lanes: a lane begins with no cell
# =================================
#
# Clean and Fresh of ../../Machine/group.bend on the memory of a lane. The work before may have ended at any turn, so nothing is known of hp, from, to and top.
# But no code of a lane alone writes start, lim, base and old, and these and the end of the memory are all that S.Space.spans needs.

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
import ./lanes_fresh.bend as Fr

# LAW (Clean): the nursery and the old space of the lane start again, with no cell. All that it showed stays
def clean.fine(+y: Rt.Layout, +k: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +r: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +next2: Nt.Wd, +lay: S.Lay,
  +e: Ap.Of(ss, l, S.Space{start, lim, base, old, Gc.Regs{hp, r, from, to, top, full, end, next}, lay}), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), low: Gc.Le(Rt.Layout.start(y), base), sn: Gc.Le(start, Sh.Near(y, lim)), oe: Gc.Le(old, end),
  +last2: S.Cells.last(y, shown, notes, P.Lanes.put(ss, l, Sh.Space.empty(k, start, lim, base, old, end, next2)))) ->
  S.Cells.fine(y, S.Cells{m, shown, notes, P.Lanes.put(ss, l, Sh.Space.empty(k, start, lim, base, old, end, next2))}):
  +s = {S.Space{start, lim, base, old, Gc.Regs{hp, r, from, to, top, full, end, next}, lay} : S.Space}
  +s2 = Sh.Space.empty(k, start, lim, base, old, end, next2)
  +j = Nat.sub(Sh.Near(y, lim), start)
  +i = Nat.sub(end, old)
  +qs = {[Sh.Watch(base), Gc.Spot{start, j}, Gc.Spot{old, i}] : H.Spots()}
  +cov = {(Sh.in.first(Nat.sub(base, S.Watch.words()), S.Watch.words(), [Gc.Spot{start, j}, Gc.Spot{old, i}]), (Sh.in.second(Nat.sub(base, S.Watch.words()), S.Watch.words(), start, j, [Gc.Spot{old, i}]),
    (Sh.in.third(Nat.sub(base, S.Watch.words()), S.Watch.words(), start, j, old, i), Unit{}))) : P.Cover(qs, qs)}
  P.change(y, m, shown, notes, ss, l, s2, Nil{}, Nil{}, qs, Sh.fits(y, m, shown, notes, ss, fine), P.world(y, m, shown, notes, ss, l, fine), P.free.own(y, m, shown, notes, ss, l, s, e, fine), Unit{}, Unit{}, cov,
    L.fst(P.Are(S.Space.spans(y, s)), S.Space.fit(y, s), Sh.own(y, m, shown, notes, ss, l, s, e, fine)), Sh.empty.fit(y, k, start, lim, base, old, end, next2, low, sn, oe), last2)

# Fresh
# -----

# a list with one place less
def apart.drop(xs: H.Spots(), +q: Gc.Spot, +ys: H.Spots(), +a: Nat, +n: Nat, h: Hp.Spots.apart(Ap.app(xs, Con{q, ys}), a, n)) -> Hp.Spots.apart(Ap.app(xs, ys), a, n):
  match xs q h:
    case Nil{} Gc.Spot{_, _} Tuple{_, t}:
      t
    case Con{Gc.Spot{_, _}, rest} +q0 Tuple{c, t}:
      (c, apart.drop(rest, q0, ys, a, n, t))

def are.drop(xs: H.Spots(), +q: Gc.Spot, +ys: H.Spots(), h: P.Are(Ap.app(xs, Con{q, ys}))) -> P.Are(Ap.app(xs, ys)):
  match xs q h:
    case Nil{} Gc.Spot{_, _} Tuple{_, t}:
      t
    case Con{Gc.Spot{+a, +n}, +rest} +q0 Tuple{c, t}:
      (apart.drop(rest, q0, ys, a, n, c), are.drop(rest, q0, ys, t))

def left.drop(xs: H.Spots(), +q: Gc.Spot, +ys: H.Spots(), +ls: H.Spots(), h: Ap.Apart(Ap.app(xs, Con{q, ys}), ls)) -> Gc.And(Ap.Apart([q], ls), Ap.Apart(Ap.app(xs, ys), ls)):
  match xs q h:
    case Nil{} Gc.Spot{_, _} Tuple{c, t}:
      ((c, Unit{}), t)
    case Con{Gc.Spot{+a, +n}, +rest} Gc.Spot{+b, +j} Tuple{c, t}:
      +r = left.drop(rest, Gc.Spot{b, j}, ys, ls, t)
      (L.fst(Ap.Apart([Gc.Spot{b, j}], ls), Ap.Apart(Ap.app(rest, ys), ls), r), (c, L.snd(Ap.Apart([Gc.Spot{b, j}], ls), Ap.Apart(Ap.app(rest, ys), ls), r)))

# the place q of a list is apart from the others in it
def mid.head(xs: H.Spots(), +b: Nat, +j: Nat, +ys: H.Spots(), +a: Nat, +n: Nat, h: Hp.Spots.apart(Ap.app(xs, Con{Gc.Spot{b, j}, ys}), a, n)) -> Gc.Alt(Gc.Le(Nat.add(n, a), b), Gc.Le(Nat.add(j, b), a)):
  match xs h:
    case Nil{} Tuple{c, _}:
      c
    case Con{Gc.Spot{_, _}, rest} Tuple{_, t}:
      mid.head(rest, b, j, ys, a, n, t)

def mid.apart(xs: H.Spots(), +b: Nat, +j: Nat, +ys: H.Spots(), h: P.Are(Ap.app(xs, Con{Gc.Spot{b, j}, ys}))) -> Hp.Spots.apart(Ap.app(xs, ys), b, j):
  match xs h:
    case Nil{} Tuple{c, _}:
      c
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{c, t}:
      (Ap.swap(Gc.Le(Nat.add(n, a), b), Gc.Le(Nat.add(j, b), a), mid.head(rest, b, j, ys, a, n, c)), mid.apart(rest, b, j, ys, t))

# the world of the lane l when its piece q is no note any more, and that piece is free for it
def World.free(+y: Rt.Layout, +shown: H.Spots(), +xs: H.Spots(), +q: Gc.Spot, +ys: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat) -> Data:
  Gc.And(P.World(y, shown, Ap.app(xs, ys), ss, l), P.Free([q], y, shown, Ap.app(xs, ys), ss, l))

def world.free(+y: Rt.Layout, +shown: H.Spots(), +xs: H.Spots(), +b: Nat, +j: Nat, +ys: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, w: P.World(y, shown, Ap.app(xs, Con{Gc.Spot{b, j}, ys}), ss, l)) -> World.free(y, shown, xs, Gc.Spot{b, j}, ys, ss, l):
  (w1, (+w2, (w3, (w4, (w5, (w6, (+o1, (+o2, +o3)))))))) = w
  +q = {Gc.Spot{b, j} : Gc.Spot}
  +os = P.Spans(P.Lanes.less(ss, l), y)
  +ns = Ap.app(xs, Con{q, ys})
  +r = left.drop(xs, q, ys, shown, Ap.apart.sym(shown, ns, w4))
  +o = left.drop(xs, q, ys, os, w6)
  ((w1, (are.drop(xs, q, ys, w2), (w3, (Ap.apart.sym(Ap.app(xs, ys), shown, L.snd(Ap.Apart([q], shown), Ap.Apart(Ap.app(xs, ys), shown), r)), (w5, (L.snd(Ap.Apart([q], os), Ap.Apart(Ap.app(xs, ys), os), o), (o1, (apart.drop(xs, q, ys, 0n, 4n, o2), o3)))))))),
    (L.fst(Ap.Apart([q], shown), Ap.Apart(Ap.app(xs, ys), shown), r), ((mid.apart(xs, b, j, ys, w2), Unit{}), (L.fst(Ap.Apart([q], os), Ap.Apart(Ap.app(xs, ys), os), o), (mid.head(xs, b, j, ys, 0n, 4n, o2) , Unit{})))))

# where the parts of a piece of j words from b on start: its first nursery, and its old space
def Piece.base(+y: Rt.Layout, +b: Nat) -> Nat:
  Nat.add(Rt.Layout.start(y), b)

def Piece.old(+y: Rt.Layout, +h: Nat, +b: Nat) -> Nat:
  Nat.add(h, Piece.base(y, b))

# the memory of a lane that starts in its piece, with a nursery of h words
def Piece.space(+y: Rt.Layout, +k: Nat, +h: Nat, +b: Nat, +j: Nat, +next: Nt.Wd) -> S.Space:
  Sh.Space.empty(k, Piece.base(y, b), Nat.sub(Piece.old(y, h, b), Rt.Layout.spare(y)), Piece.base(y, b), Piece.old(y, h, b), Nat.add(j, b), next)

def piece.end(+h: Nat, +s: Nat, +b: Nat, +j: Nat, e: Gc.Le(Nat.add(h, s), j)) -> Gc.Le(Nat.add(h, Nat.add(s, b)), Nat.add(j, b)):
  L.lin([h, s, b, j], L.P{L.V{0n}, L.P{L.V{1n}, L.V{2n}}}, L.P{L.V{3n}, L.V{2n}}, [L.F{L.P{L.V{0n}, L.V{1n}}, L.V{3n}}], (e, Unit{}), {==})

def watch.start(+s: Nat, +b: Nat, h: Gc.Le(S.Watch.words(), s)) -> Gc.Le(S.Watch.words(), Nat.add(s, b)):
  K.le.trans(S.Watch.words(), s, Nat.add(s, b), h, K.le.add(s, b))

def le.cancel(+w: Nat, +b: Nat, +t: Nat, +h: Gc.Le(Nat.add(w, b), t)) -> Gc.Le(b, Nat.sub(t, w)):
  L.le.less(w, b, Nat.sub(t, w), (%Equal.sym(Nat, Nat.add(w, Nat.sub(t, w)), t, K.le.sub(w, t, K.le.trans(w, Nat.add(w, b), t, K.le.add(w, b), h))) : Gc.Le(Nat.add(w, b), _); h))

# LAW (Fresh, then Clean): the piece of the lane l is a note, and the lane takes it. Its work starts with no cell, with hp at the start of its nursery, and S.Space.fit holds
def fresh.fine(+y: Rt.Layout, +k: Nat, +m: H.Mem(), +shown: H.Spots(), +xs: H.Spots(), +ys: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +h: Nat, +b: Nat, +j: Nat, +next: Nt.Wd, +fine: S.Cells.fine(y, S.Cells{m, shown, Ap.app(xs, Con{Gc.Spot{b, j}, ys}), ss}),
  +ws: Gc.Le(S.Watch.words(), Rt.Layout.start(y)), +sh: Gc.Le(Rt.Layout.spare(y), h), +hj: Gc.Le(Nat.add(h, Rt.Layout.start(y)), j),
  +last2: S.Cells.last(y, shown, Ap.app(xs, ys), P.Lanes.put(ss, l, Piece.space(y, k, h, b, j, next)))) ->
  S.Cells.fine(y, S.Cells{m, shown, Ap.app(xs, ys), P.Lanes.put(ss, l, Piece.space(y, k, h, b, j, next))}):
  +base = Piece.base(y, b)
  +old = Piece.old(y, h, b)
  +end = Nat.add(j, b)
  +lim = Nat.sub(old, Rt.Layout.spare(y))
  +ns = Ap.app(xs, Con{Gc.Spot{b, j}, ys})
  +q = {[Gc.Spot{b, j}] : H.Spots()}
  +s2 = Piece.space(y, k, h, b, j, next)
  +wt = watch.start(Rt.Layout.start(y), b, ws)
  +bw = {(%Equal.sym(Nat, Nat.add(S.Watch.words(), Nat.sub(base, S.Watch.words())), base, K.le.sub(S.Watch.words(), base, wt)) : Gc.Le(_, base); K.le.refl(base)) : Gc.Le(Nat.add(S.Watch.words(), Nat.sub(base, S.Watch.words())), base)}
  +low = le.cancel(S.Watch.words(), b, base, L.le.right(S.Watch.words(), Rt.Layout.start(y), b, ws))
  +bo = K.le.right(h, base)
  +so = K.le.trans(Rt.Layout.spare(y), h, old, sh, K.le.add(h, base))
  +oe = piece.end(h, Rt.Layout.start(y), b, j, hj)
  +nr = {K.le.sub(Rt.Layout.spare(y), old, so) : {Sh.Near(y, lim) == old : Nat}}
  +be = K.le.trans(base, old, end, bo, oe)
  +bb = K.le.right(Rt.Layout.start(y), b)
  +w = world.free(y, shown, xs, b, j, ys, ss, l, P.world(y, m, shown, ns, ss, l, fine))
  +cov = {(%Equal.sym(Nat, Sh.Near(y, lim), old, nr) : P.Cover([Sh.Watch(base), Sh.Sub(base, _), Sh.Sub(old, end)], q);
    (Inl{(low, K.le.trans(Nat.add(S.Watch.words(), Nat.sub(base, S.Watch.words())), base, end, bw, be))}, (Inl{(bb, K.le.trans(Nat.add(Nat.sub(old, base), base), old, end, Sh.sub.end(base, old, bo), oe))},
      (Inl{(K.le.trans(b, base, old, bb, bo), Sh.sub.end(old, end, oe))}, Unit{})))) : P.Cover(S.Space.spans(y, s2), q)}
  +are = {(%Equal.sym(Nat, Sh.Near(y, lim), old, nr) : P.Are([Sh.Watch(base), Sh.Sub(base, _), Sh.Sub(old, end)]);
    Fr.three.are(Sh.Watch(base), Sh.Sub(base, old), Sh.Sub(old, end), ((Inl{bw}, Unit{}), Unit{}), ((Inl{K.le.trans(Nat.add(S.Watch.words(), Nat.sub(base, S.Watch.words())), base, old, bw, bo)}, Unit{}), Unit{}), ((Inl{Sh.sub.end(base, old, bo)}, Unit{}), Unit{}))) : P.Are(S.Space.spans(y, s2))}
  P.change(y, m, shown, Ap.app(xs, ys), ss, l, s2, Nil{}, Nil{}, q, Sh.fits(y, m, shown, ns, ss, fine), L.fst(P.World(y, shown, Ap.app(xs, ys), ss, l), P.Free(q, y, shown, Ap.app(xs, ys), ss, l), w), L.snd(P.World(y, shown, Ap.app(xs, ys), ss, l), P.Free(q, y, shown, Ap.app(xs, ys), ss, l), w),
    Unit{}, Unit{}, cov, are, Sh.empty.fit(y, k, base, lim, base, old, end, next, K.le.add(Rt.Layout.start(y), b), (%Equal.sym(Nat, Sh.Near(y, lim), old, nr) : Gc.Le(base, _); bo), oe), last2)
