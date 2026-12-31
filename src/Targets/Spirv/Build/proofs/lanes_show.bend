# lanes: Show, a new nursery, the pieces, and a clean start keep one writer for each word
# =======================================================================================
#
# What ../../Machine/group.bend does to the registers of a lane, as functions on S.Space. k: Slack(), how much an old space may grow before it moves.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P

# Cells have no overlap
# ---------------------

def above.apart(ps: H.Spots(), +lo: Nat, +a: Nat, +n: Nat, h: Ap.Within(ps, lo, a)) -> Hp.Spots.apart(ps, a, n):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+x, +k}, rest} Tuple{Tuple{_, r}, t}:
      (Inr{r}, above.apart(rest, lo, a, n, t))

def fit.are(ps: H.Spots(), +lo: Nat, +hi: Nat, h: Gc.Spots.fit(ps, lo, hi)) -> P.Are(ps):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{_, Tuple{_, +t}}:
      (above.apart(rest, lo, a, n, Ap.fit.within(rest, lo, a, t)), fit.are(rest, lo, a, t))

def aged.are(ps: H.Spots(), +lo: Nat, +hi: Nat, +b: Nat, h: Gc.Spots.aged(ps, lo, hi, b)) -> P.Are(ps):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, 0n}, +rest} Tuple{_, Tuple{_, +t}}:
      (above.apart(rest, lo, a, 0n, Ap.fit.within(rest, lo, a, t)), fit.are(rest, lo, a, t))
    case Con{Gc.Spot{+a, 1n+(+n)}, +rest} Tuple{_, +t}:
      (above.apart(rest, lo, a, 1n+n, Ap.aged.within(rest, lo, a, b, t)), aged.are(rest, lo, a, b, t))

# the same without the mark
def cells.within(ps: H.Spots(), +lo: Nat, +hi: Nat, h: Ap.Within(ps, lo, hi)) -> Ap.Within(H.Spots.cells(ps), lo, hi):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{_, 0n}, rest} Tuple{_, t}:
      cells.within(rest, lo, hi, t)
    case Con{Gc.Spot{_, 1n+_}, rest} Tuple{c, t}:
      (c, cells.within(rest, lo, hi, t))

def cells.apart(ps: H.Spots(), +a: Nat, +n: Nat, h: Hp.Spots.apart(ps, a, n)) -> Hp.Spots.apart(H.Spots.cells(ps), a, n):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{_, 0n}, rest} Tuple{_, t}:
      cells.apart(rest, a, n, t)
    case Con{Gc.Spot{_, 1n+_}, rest} Tuple{c, t}:
      (c, cells.apart(rest, a, n, t))

def cells.are(ps: H.Spots(), h: P.Are(ps)) -> P.Are(H.Spots.cells(ps)):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{_, 0n}, rest} Tuple{_, t}:
      cells.are(rest, t)
    case Con{Gc.Spot{+a, 1n+(+n)}, +rest} Tuple{c, t}:
      (cells.apart(rest, a, 1n+n, c), cells.are(rest, t))

# Two places
# ----------

def one.above(+a: Nat, +n: Nat, qs: H.Spots(), +mid: Nat, +hi: Nat, +r: Gc.Le(Nat.add(n, a), mid), h: Ap.Within(qs, mid, hi)) -> Hp.Spots.apart(qs, a, n):
  match qs h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+x, +k}, rest} Tuple{Tuple{+l, _}, t}:
      (Inl{K.le.trans(Nat.add(n, a), mid, x, r, l)}, one.above(a, n, rest, mid, hi, r, t))

# ps lies before mid, and qs after it
def side(ps: H.Spots(), +qs: H.Spots(), +lo: Nat, +mid: Nat, +hi: Nat, h: Ap.Within(ps, lo, mid), +g: Ap.Within(qs, mid, hi)) -> Ap.Apart(ps, qs):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{Tuple{_, r}, t}:
      (one.above(a, n, qs, mid, hi, r, g), side(rest, qs, lo, mid, hi, t, g))

# ps lies in the places xs, and qs in ys, which are apart
def cross(+ps: H.Spots(), +qs: H.Spots(), +xs: H.Spots(), +ys: H.Spots(), a: P.Cover(ps, xs), b: P.Cover(qs, ys), h: Ap.Apart(xs, ys)) -> Ap.Apart(ps, qs):
  P.cover.apart(ps, xs, qs, a, Ap.apart.sym(qs, xs, P.cover.apart(qs, ys, xs, b, Ap.apart.sym(xs, ys, h))))

def Sub(+lo: Nat, +hi: Nat) -> Gc.Spot:
  Gc.Spot{lo, Nat.sub(hi, lo)}

def sub.end(+lo: Nat, +hi: Nat, h: Gc.Le(lo, hi)) -> Gc.Le(Nat.add(Nat.sub(hi, lo), lo), hi):
  %K.add.comm(lo, Nat.sub(hi, lo)) : Gc.Le(_, hi)
  %Equal.sym(Nat, Nat.add(lo, Nat.sub(hi, lo)), hi, K.le.sub(lo, hi, h)) : Gc.Le(_, hi)
  K.le.refl(hi)

def sub.within(+lo: Nat, +mid: Nat, +hi: Nat, a: Gc.Le(lo, mid), b: Gc.Le(mid, hi)) -> Ap.Within([Sub(mid, hi)], lo, hi):
  ((a, sub.end(mid, hi, b)), Unit{})

# what lies between lo and hi lies in the place for that
def sub.cover(+ps: H.Spots(), +lo: Nat, +hi: Nat, +qs: H.Spots(), h: Ap.Within(ps, lo, hi), le: Gc.Le(lo, hi), in: S.In(qs, lo, Nat.sub(hi, lo))) -> P.Cover(ps, qs):
  P.cover.within(ps, lo, hi, qs, h, in, le)

def in.first(+a: Nat, +n: Nat, +qs: H.Spots()) -> S.In(Con{Gc.Spot{a, n}, qs}, a, n):
  Inl{(K.le.refl(a), K.le.refl(Nat.add(n, a)))}

def in.second(+b: Nat, +j: Nat, +a: Nat, +n: Nat, +qs: H.Spots()) -> S.In(Con{Gc.Spot{b, j}, Con{Gc.Spot{a, n}, qs}}, a, n):
  Inr{in.first(a, n, qs)}

def in.third(+b: Nat, +j: Nat, +c: Nat, +k: Nat, +a: Nat, +n: Nat) -> S.In([Gc.Spot{b, j}, Gc.Spot{c, k}, Gc.Spot{a, n}], a, n):
  Inr{Inr{in.first(a, n, Nil{})}}

# The three places of a lane, w before its nursery, the nursery x and the old space z, after a change: the nursery had the cells c1, then the notes n1, and has the place x1
# now; the old space the cells c2, the notes n2 and the place z1
def three(+c1: H.Spots(), +n1: H.Spots(), +x1: H.Spots(), +c2: H.Spots(), +n2: H.Spots(), +z1: H.Spots(), +w: H.Spots(), +x: H.Spots(), +z: H.Spots(),
  +p1: P.Cover(c1, x), +p2: P.Cover(n1, x), +p3: P.Cover(x1, x), +q1: P.Cover(c2, z), +q2: P.Cover(n2, z), +q3: P.Cover(z1, z), +wx: Ap.Apart(w, x), +wz: Ap.Apart(w, z), +xz: Ap.Apart(x, z), aw: P.Are(w),
  a1: P.Are(c1), a2: P.Are(n1), a3: P.Are(x1), +c1n: Ap.Apart(c1, n1), +c1x: Ap.Apart(c1, x1), +n1x: Ap.Apart(n1, x1),
  b1: P.Are(c2), b2: P.Are(n2), b3: P.Are(z1), +c2n: Ap.Apart(c2, n2), +c2z: Ap.Apart(c2, z1), +n2z: Ap.Apart(n2, z1)) ->
  P.Are(Ap.app(Ap.app(c1, c2), Ap.app(Ap.app(n1, n2), Ap.app(w, Ap.app(x1, z1))))):
  +t1 = Ap.app(x1, z1)
  +t2 = Ap.app(w, t1)
  +ns = Ap.app(n1, n2)
  +cs = Ap.app(c1, c2)
  +zx = Ap.apart.sym(x, z, xz)
  +xw = Ap.apart.sym(w, x, wx)
  +zw = Ap.apart.sym(w, z, wz)
  +ww = Ap.apart.sym(x, w, xw)
  +h1 = P.are.join(x1, z1, a3, b3, cross(x1, z1, x, z, p3, q3, xz))
  +h2 = P.are.join(w, t1, aw, h1, P.apart.both(w, x1, z1, Ap.apart.sym(x1, w, P.cover.apart(x1, x, w, p3, xw)), Ap.apart.sym(z1, w, P.cover.apart(z1, z, w, q3, zw))))
  +n1t = P.apart.both(n1, w, t1, P.cover.apart(n1, x, w, p2, xw), P.apart.both(n1, x1, z1, n1x, cross(n1, z1, x, z, p2, q3, xz)))
  +n2t = P.apart.both(n2, w, t1, P.cover.apart(n2, z, w, q2, zw), P.apart.both(n2, x1, z1, cross(n2, x1, z, x, q2, p3, zx), n2z))
  +c1t = P.apart.both(c1, w, t1, P.cover.apart(c1, x, w, p1, xw), P.apart.both(c1, x1, z1, c1x, cross(c1, z1, x, z, p1, q3, xz)))
  +c2t = P.apart.both(c2, w, t1, P.cover.apart(c2, z, w, q1, zw), P.apart.both(c2, x1, z1, cross(c2, x1, z, x, q1, p3, zx), c2z))
  +h3 = P.are.join(ns, t2, P.are.join(n1, n2, a2, b2, cross(n1, n2, x, z, p2, q2, xz)), h2, P.apart.left(n1, n2, t2, n1t, n2t))
  P.are.join(cs, Ap.app(ns, t2), P.are.join(c1, c2, a1, b1, cross(c1, c2, x, z, p1, q1, xz)), h3,
    P.apart.left(c1, c2, Ap.app(ns, t2), P.apart.both(c1, ns, t2, P.apart.both(c1, n1, n2, c1n, cross(c1, n2, x, z, p1, q2, xz)), c1t), P.apart.both(c2, ns, t2, P.apart.both(c2, n1, n2, cross(c2, n1, z, x, q1, p2, zx), c2n), c2t)))

# The memory of a lane that has some
# ----------------------------------

def own.pick(b: Bool, +rest: List<&2, S.Lane>, +l: Nat, +s0: S.Space, +s: S.Space, +y: Rt.Layout, e: Ap.Next(rest, l, s0, s, b), a: Gc.And(P.Are(S.Space.spans(y, s0)), S.Space.fit(y, s0)), ih: Ap.Of(rest, l, s) -> Gc.And(P.Are(S.Space.spans(y, s)), S.Space.fit(y, s))) ->
  Gc.And(P.Are(S.Space.spans(y, s)), S.Space.fit(y, s)):
  match b:
    case True{}:
      %K.some.inj(S.Space, s0, s, e) : Gc.And(P.Are(S.Space.spans(y, _)), S.Space.fit(y, _))
      a
    case False{}:
      ih(e)

def own.of(ss: List<&2, S.Lane>, +l: Nat, +s: S.Space, +y: Rt.Layout, e: Ap.Of(ss, l, s), h: P.Are(P.Spans(ss, y)), f: S.Spaces.fit(ss, y)) -> Gc.And(P.Are(S.Space.spans(y, s)), S.Space.fit(y, s)):
  match ss f:
    case Nil{} _:
      K.none.some(S.Space, Gc.And(P.Are(S.Space.spans(y, s)), S.Space.fit(y, s)), s, e)
    case Con{S.Lane{+k, +s0}, +rest} Tuple{f0, f1}:
      +p = S.Space.spans(y, s0)
      +q = P.Spans(rest, y)
      +r = P.are.split(p, q, h)
      own.pick(Nat.is_eq(k, l), rest, l, s0, s, y, e, (P.Split.a(p, q, r), f0), i => own.of(rest, l, s, y, i, P.Split.b(p, q, r), f1))

# its spans have no overlap, and its registers fit
def own(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +s: S.Space, e: Ap.Of(ss, l, s), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss})) -> Gc.And(P.Are(S.Space.spans(y, s)), S.Space.fit(y, s)):
  (fit, _) = fine
  +are = Ap.places.are(y, m, shown, notes, ss, fine)
  +all = P.Spans(ss, y)
  +r = P.are.split(shown, Ap.app(notes, all), P.are.of(Ap.app(shown, Ap.app(notes, all)), are))
  own.of(ss, l, s, y, e, P.Split.b(notes, all, P.are.split(notes, all, P.Split.b(shown, Ap.app(notes, all), r))), fit)

def fits(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss})) -> S.Spaces.fit(ss, y):
  (f, _) = fine
  f

def apart.nil(ps: H.Spots()) -> Ap.Apart(ps, Nil{}):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Gc.Spot{_, _}, rest}:
      (Unit{}, apart.nil(rest))

def within.low(ps: H.Spots(), +lo: Nat, +mid: Nat, +hi: Nat, +le: Gc.Le(lo, mid), h: Ap.Within(ps, mid, hi)) -> Ap.Within(ps, lo, hi):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, _}, rest} Tuple{Tuple{l, r}, t}:
      ((K.le.trans(lo, mid, a, le, l), r), within.low(rest, lo, mid, hi, le, t))

# Registers after a change
# ------------------------

# an old space with no cell, that starts at a. The memory ends at e
# The old space starts at a with no cell. t: how far it may fill before a collection. The machine adds with 32 bits, so near the end of 4 GB it is any address: then a collection comes sooner
def Regs.slack(+t: Nat, +hp: Nat, +lim: Nat, +a: Nat, +e: Nat, next: Nt.Wd) -> Gc.Regs:
  Gc.Regs{hp, lim, Nt.Wd.adr{a}, Nt.Wd.adr{t}, a, t, e, next}

def Regs.empty(+k: Nat, +hp: Nat, +lim: Nat, +a: Nat, +e: Nat, next: Nt.Wd) -> Gc.Regs:
  Regs.slack(Nat.add(k, a), hp, lim, a, e, next)

# a lane with no cell, whose nursery goes on at hp
def Space.slack(+t: Nat, +hp: Nat, +lim: Nat, +base: Nat, +a: Nat, +e: Nat, next: Nt.Wd) -> S.Space:
  S.Space{hp, lim, base, a, Regs.slack(t, hp, lim, a, e, next), S.Lay{Nil{}, Nil{}}}

def Space.empty(+k: Nat, +hp: Nat, +lim: Nat, +base: Nat, +a: Nat, +e: Nat, next: Nt.Wd) -> S.Space:
  Space.slack(Nat.add(k, a), hp, lim, base, a, e, next)

def empty.fit.slack(+y: Rt.Layout, +t: Nat, +hp: Nat, +lim: Nat, +base: Nat, +a: Nat, +e: Nat, +next: Nt.Wd, b: Gc.Le(Rt.Layout.start(y), base), n: Gc.Le(hp, Nat.add(Rt.Layout.spare(y), lim)), o: Gc.Le(a, e)) -> S.Space.fit(y, Space.slack(t, hp, lim, base, a, e, next)):
  (b, Inl{({==}, (K.le.refl(hp), (n, (({==}, ({==}, ({==}, K.le.refl(a)))), o))))})

def empty.fit(+y: Rt.Layout, +k: Nat, +hp: Nat, +lim: Nat, +base: Nat, +a: Nat, +e: Nat, +next: Nt.Wd, b: Gc.Le(Rt.Layout.start(y), base), n: Gc.Le(hp, Nat.add(Rt.Layout.spare(y), lim)), o: Gc.Le(a, e)) -> S.Space.fit(y, Space.empty(k, hp, lim, base, a, e, next)):
  empty.fit.slack(y, Nat.add(k, a), hp, lim, base, a, e, next, b, n, o)

def Near(+y: Rt.Layout, +lim: Nat) -> Nat:
  Nat.add(Rt.Layout.spare(y), lim)

def Watch(+base: Nat) -> Gc.Spot:
  Gc.Spot{Nat.sub(base, S.Watch.words()), S.Watch.words()}

# Show
# ----

# a lane that is in its nursery: its cells and the notes ns behind them, up to p, stay where they are. The nursery goes on at p, and the old space at its end
def show.small.slack(+y: Rt.Layout, +t: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd,
  +new: H.Spots(), +olds: H.Spots(), +p: Nat, +ns: H.Spots(), +e: Ap.Of(ss, l, S.Space{start, lim, base, old, Gc.Regs{hp, lim, from, to, top, full, end, next}, S.Lay{new, olds}}),
  +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), low: Gc.Le(Rt.Layout.start(y), base), +fn: Gc.Spots.fit(new, start, hp), +fo: Gc.Spots.aged(olds, old, top, Gc.Wd.place(from)), +te: Gc.Le(top, end), +fs: Gc.Spots.fit(ns, hp, p), +near: Gc.Le(p, Near(y, lim)),
  +last: S.Cells.last(y, H.Show.of(S.Lay{new, olds}, shown), Ap.app(ns, notes), P.Lanes.put(ss, l, Space.slack(t, p, lim, base, top, end, next))),
  own: P.Are(S.Space.spans(y, S.Space{start, lim, base, old, Gc.Regs{hp, lim, from, to, top, full, end, next}, S.Lay{new, olds}}))) ->
  S.Cells.fine(y, S.Cells{m, H.Show.of(S.Lay{new, olds}, shown), Ap.app(ns, notes), P.Lanes.put(ss, l, Space.slack(t, p, lim, base, top, end, next))}):
  ((+wx, (+wz, _)), ((+xz, _), _)) = own
  +s = {S.Space{start, lim, base, old, Gc.Regs{hp, lim, from, to, top, full, end, next}, S.Lay{new, olds}} : S.Space}
  +s2 = Space.slack(t, p, lim, base, top, end, next)
  +qs = S.Space.spans(y, s)
  +x = {[Sub(start, Near(y, lim))] : H.Spots()}
  +z = {[Sub(old, end)] : H.Spots()}
  +w = {[Watch(base)] : H.Spots()}
  +c1 = H.Spots.cells(new)
  +c2 = H.Spots.cells(olds)
  +sh = Ap.fit.le(new, start, hp, fn)
  +hps = Ap.fit.le(ns, hp, p, fs)
  +sp = K.le.trans(start, hp, p, sh, hps)
  +hn = K.le.trans(hp, p, Near(y, lim), hps, near)
  +sn = K.le.trans(start, p, Near(y, lim), sp, near)
  +ot = Ap.aged.le(olds, old, top, Gc.Wd.place(from), fo)
  +oe = K.le.trans(old, top, end, ot, te)
  +wn = cells.within(new, start, hp, Ap.fit.within(new, start, hp, fn))
  +wo = cells.within(olds, old, top, Ap.aged.within(olds, old, top, Gc.Wd.place(from), fo))
  +ws = Ap.fit.within(ns, hp, p, fs)
  +x1 = {[Sub(p, Near(y, lim))] : H.Spots()}
  +z1 = {[Sub(top, end)] : H.Spots()}
  +wn2 = Ap.within.up(c1, start, hp, Near(y, lim), hn, wn)
  +ws2 = Ap.within.up(ns, start, p, Near(y, lim), near, within.low(ns, start, hp, p, sh, ws))
  +wo2 = Ap.within.up(c2, old, top, end, te, wo)
  +wx2 = sub.within(start, p, Near(y, lim), sp, near)
  +wz2 = sub.within(old, top, end, ot, te)
  +ix = in.first(start, Nat.sub(Near(y, lim), start), Nil{})
  +iz = in.first(old, Nat.sub(end, old), Nil{})
  +jx = in.second(Nat.sub(base, S.Watch.words()), S.Watch.words(), start, Nat.sub(Near(y, lim), start), z)
  +jz = in.third(Nat.sub(base, S.Watch.words()), S.Watch.words(), start, Nat.sub(Near(y, lim), start), old, Nat.sub(end, old))
  +are = three(c1, ns, x1, c2, Nil{}, z1, w, x, z,
    sub.cover(c1, start, Near(y, lim), x, wn2, sn, ix), sub.cover(ns, start, Near(y, lim), x, ws2, sn, ix), sub.cover(x1, start, Near(y, lim), x, wx2, sn, ix),
    sub.cover(c2, old, end, z, wo2, oe, iz), Unit{}, sub.cover(z1, old, end, z, wz2, oe, iz), ((wx, Unit{}), Unit{}), ((wz, Unit{}), Unit{}), ((xz, Unit{}), Unit{}), (Unit{}, Unit{}),
    cells.are(new, fit.are(new, start, hp, fn)), fit.are(ns, hp, p, fs), (Unit{}, Unit{}), side(c1, ns, start, hp, p, wn, ws), side(c1, x1, start, p, Near(y, lim), Ap.within.up(c1, start, hp, p, hps, wn), sub.within(p, p, Near(y, lim), K.le.refl(p), near)),
    side(ns, x1, hp, p, Near(y, lim), ws, sub.within(p, p, Near(y, lim), K.le.refl(p), near)),
    cells.are(olds, aged.are(olds, old, top, Gc.Wd.place(from), fo)), Unit{}, (Unit{}, Unit{}), apart.nil(c2), side(c2, z1, old, top, end, wo, sub.within(top, top, end, K.le.refl(top), te)), Unit{})
  %K.app.assoc(Gc.Spot, c1, c2, shown) : S.Cells.fine(y, S.Cells{m, _, Ap.app(ns, notes), P.Lanes.put(ss, l, s2)})
  P.change(y, m, shown, notes, ss, l, s2, Ap.app(c1, c2), ns, qs, fits(y, m, shown, notes, ss, fine), P.world(y, m, shown, notes, ss, l, fine), P.free.own(y, m, shown, notes, ss, l, s, e, fine),
    P.cover.app(c1, c2, qs, sub.cover(c1, start, Near(y, lim), qs, wn2, sn, jx), sub.cover(c2, old, end, qs, wo2, oe, jz)), sub.cover(ns, start, Near(y, lim), qs, ws2, sn, jx),
    (in.first(Nat.sub(base, S.Watch.words()), S.Watch.words(), [Sub(start, Near(y, lim)), Sub(old, end)]), P.cover.app(x1, z1, qs, sub.cover(x1, start, Near(y, lim), qs, wx2, sn, jx), sub.cover(z1, old, end, qs, wz2, oe, jz))),
    (%K.app.nil(Gc.Spot, ns) : P.Are(Ap.app(Ap.app(c1, c2), Ap.app(_, S.Space.spans(y, s2)))); are), empty.fit.slack(y, t, p, lim, base, top, end, next, low, near, te),
    (%Equal.sym(H.Spots(), Ap.app(Ap.app(c1, c2), shown), Ap.app(c1, Ap.app(c2, shown)), K.app.assoc(Gc.Spot, c1, c2, shown)) : S.Cells.last(y, _, Ap.app(ns, notes), P.Lanes.put(ss, l, s2)); last))

def show.small(+y: Rt.Layout, +k: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd,
  +new: H.Spots(), +olds: H.Spots(), +p: Nat, +ns: H.Spots(), +e: Ap.Of(ss, l, S.Space{start, lim, base, old, Gc.Regs{hp, lim, from, to, top, full, end, next}, S.Lay{new, olds}}),
  +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), low: Gc.Le(Rt.Layout.start(y), base), +fn: Gc.Spots.fit(new, start, hp), +fo: Gc.Spots.aged(olds, old, top, Gc.Wd.place(from)), +te: Gc.Le(top, end), +fs: Gc.Spots.fit(ns, hp, p), +near: Gc.Le(p, Near(y, lim)),
  +last: S.Cells.last(y, H.Show.of(S.Lay{new, olds}, shown), Ap.app(ns, notes), P.Lanes.put(ss, l, Space.empty(k, p, lim, base, top, end, next))),
  own: P.Are(S.Space.spans(y, S.Space{start, lim, base, old, Gc.Regs{hp, lim, from, to, top, full, end, next}, S.Lay{new, olds}}))) ->
  S.Cells.fine(y, S.Cells{m, H.Show.of(S.Lay{new, olds}, shown), Ap.app(ns, notes), P.Lanes.put(ss, l, Space.empty(k, p, lim, base, top, end, next))}):
  show.small.slack(y, Nat.add(k, top), m, shown, notes, ss, l, start, lim, base, old, hp, from, to, top, full, end, next, new, olds, p, ns, e, fine, low, fn, fo, te, fs, near, last, own)

# a lane that is in a room at the end of its old space, up to hp: the notes are behind that, and the old space goes on at p. The nursery is the old one, and empty
def show.room.slack(+y: Rt.Layout, +t: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +r: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd,
  +olds: H.Spots(), +p: Nat, +ns: H.Spots(), +e: Ap.Of(ss, l, S.Space{start, lim, base, old, Gc.Regs{hp, r, from, to, top, full, end, next}, S.Lay{Nil{}, olds}}),
  +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), low: Gc.Le(Rt.Layout.start(y), base), +sn: Gc.Le(start, Near(y, lim)), +fo: Gc.Spots.aged(olds, old, hp, Gc.Wd.place(from)), +fs: Gc.Spots.fit(ns, hp, p), +pe: Gc.Le(p, end),
  +last: S.Cells.last(y, H.Show.of(S.Lay{Nil{}, olds}, shown), Ap.app(ns, notes), P.Lanes.put(ss, l, Space.slack(t, start, lim, base, p, end, next))),
  own: P.Are(S.Space.spans(y, S.Space{start, lim, base, old, Gc.Regs{hp, r, from, to, top, full, end, next}, S.Lay{Nil{}, olds}}))) ->
  S.Cells.fine(y, S.Cells{m, H.Show.of(S.Lay{Nil{}, olds}, shown), Ap.app(ns, notes), P.Lanes.put(ss, l, Space.slack(t, start, lim, base, p, end, next))}):
  ((+wx, (+wz, _)), ((+xz, _), _)) = own
  +s = {S.Space{start, lim, base, old, Gc.Regs{hp, r, from, to, top, full, end, next}, S.Lay{Nil{}, olds}} : S.Space}
  +s2 = Space.slack(t, start, lim, base, p, end, next)
  +qs = S.Space.spans(y, s)
  +x = {[Sub(start, Near(y, lim))] : H.Spots()}
  +z = {[Sub(old, end)] : H.Spots()}
  +w = {[Watch(base)] : H.Spots()}
  +c2 = H.Spots.cells(olds)
  +hps = Ap.fit.le(ns, hp, p, fs)
  +oh = Ap.aged.le(olds, old, hp, Gc.Wd.place(from), fo)
  +op = K.le.trans(old, hp, p, oh, hps)
  +oe = K.le.trans(old, p, end, op, pe)
  +wo = cells.within(olds, old, hp, Ap.aged.within(olds, old, hp, Gc.Wd.place(from), fo))
  +ws = Ap.fit.within(ns, hp, p, fs)
  +z1 = {[Sub(p, end)] : H.Spots()}
  +wo2 = Ap.within.up(c2, old, hp, end, K.le.trans(hp, p, end, hps, pe), wo)
  +ws2 = Ap.within.up(ns, old, p, end, pe, within.low(ns, old, hp, p, oh, ws))
  +wz2 = sub.within(old, p, end, op, pe)
  +iz = in.first(old, Nat.sub(end, old), Nil{})
  +cx = {(in.first(start, Nat.sub(Near(y, lim), start), Nil{}), Unit{}) : P.Cover(x, x)}
  +jx = in.second(Nat.sub(base, S.Watch.words()), S.Watch.words(), start, Nat.sub(Near(y, lim), start), z)
  +jz = in.third(Nat.sub(base, S.Watch.words()), S.Watch.words(), start, Nat.sub(Near(y, lim), start), old, Nat.sub(end, old))
  +are = three(Nil{}, Nil{}, x, c2, ns, z1, w, x, z, Unit{}, Unit{}, cx, sub.cover(c2, old, end, z, wo2, oe, iz), sub.cover(ns, old, end, z, ws2, oe, iz), sub.cover(z1, old, end, z, wz2, oe, iz),
    ((wx, Unit{}), Unit{}), ((wz, Unit{}), Unit{}), ((xz, Unit{}), Unit{}), (Unit{}, Unit{}), Unit{}, Unit{}, (Unit{}, Unit{}), Unit{}, Unit{}, Unit{},
    cells.are(olds, aged.are(olds, old, hp, Gc.Wd.place(from), fo)), fit.are(ns, hp, p, fs), (Unit{}, Unit{}), side(c2, ns, old, hp, p, wo, ws),
    side(c2, z1, old, p, end, Ap.within.up(c2, old, hp, p, hps, wo), sub.within(p, p, end, K.le.refl(p), pe)), side(ns, z1, hp, p, end, ws, sub.within(p, p, end, K.le.refl(p), pe)))
  P.change(y, m, shown, notes, ss, l, s2, c2, ns, qs, fits(y, m, shown, notes, ss, fine), P.world(y, m, shown, notes, ss, l, fine), P.free.own(y, m, shown, notes, ss, l, s, e, fine),
    sub.cover(c2, old, end, qs, wo2, oe, jz), sub.cover(ns, old, end, qs, ws2, oe, jz), (in.first(Nat.sub(base, S.Watch.words()), S.Watch.words(), [Sub(start, Near(y, lim)), Sub(old, end)]), (jx, sub.cover(z1, old, end, qs, wz2, oe, jz))),
    are, empty.fit.slack(y, t, start, lim, base, p, end, next, low, sn, pe), last)

def show.room(+y: Rt.Layout, +k: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +r: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd,
  +olds: H.Spots(), +p: Nat, +ns: H.Spots(), +e: Ap.Of(ss, l, S.Space{start, lim, base, old, Gc.Regs{hp, r, from, to, top, full, end, next}, S.Lay{Nil{}, olds}}),
  +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), low: Gc.Le(Rt.Layout.start(y), base), +sn: Gc.Le(start, Near(y, lim)), +fo: Gc.Spots.aged(olds, old, hp, Gc.Wd.place(from)), +fs: Gc.Spots.fit(ns, hp, p), +pe: Gc.Le(p, end),
  +last: S.Cells.last(y, H.Show.of(S.Lay{Nil{}, olds}, shown), Ap.app(ns, notes), P.Lanes.put(ss, l, Space.empty(k, start, lim, base, p, end, next))),
  own: P.Are(S.Space.spans(y, S.Space{start, lim, base, old, Gc.Regs{hp, r, from, to, top, full, end, next}, S.Lay{Nil{}, olds}}))) ->
  S.Cells.fine(y, S.Cells{m, H.Show.of(S.Lay{Nil{}, olds}, shown), Ap.app(ns, notes), P.Lanes.put(ss, l, Space.empty(k, start, lim, base, p, end, next))}):
  show.room.slack(y, Nat.add(k, p), m, shown, notes, ss, l, start, lim, base, old, hp, r, from, to, top, full, end, next, olds, p, ns, e, fine, low, sn, fo, fs, pe, last, own)
