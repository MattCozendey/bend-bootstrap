# The way into a stop: the gaps
# =============================
#
# Halt of ../../Machine/group.bend counts words of the old space of the stop that hold no cell: the hole behind the checkpoint, the rest of the nursery, and what the other lanes did not use of their pieces. Here: these
# places are apart from all cells and from each other, so the count is right (Behind of lanes_halt_into.bend).
#
#   tails    the unused ends of the pieces, one after the other
#   behind   the three kinds of gaps, the shown cells and the old cells of the first lane do not overlap

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_marks.bend as Mk
import ./lanes_state.bend as S
import ./lanes_apart.bend as Ap
import ./lanes_halt_cells.bend as Hc
import ./lanes_halt_into.bend as Hi

def Spots() -> Data:
  List<&2, Gc.Spot>

# Two lists of places
# -------------------

def miss.of(ps: Spots(), +a: Nat, +n: Nat, h: Hp.Spots.apart(ps, a, n)) -> Hc.Miss(ps, a, n):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{_, 0n}, +rest} Tuple{_, r}:
      miss.of(rest, a, n, r)
    case Con{Gc.Spot{_, 1n+_}, +rest} Tuple{e, r}:
      (e, miss.of(rest, a, n, r))

def cross.app(ps: Spots(), +qs: Spots(), +rs: Spots(), h: Ap.Apart(ps, rs), g: Ap.Apart(qs, rs)) -> Ap.Apart(Kp.app(ps, qs), rs):
  match ps h:
    case Nil{} _:
      g
    case Con{Gc.Spot{_, _}, +rest} Tuple{e, r}:
      (e, cross.app(rest, qs, rs, r, g))

def low.one(qs: Spots(), +a: Nat, +n: Nat, +mid: Nat, +hi: Nat, +e: Gc.Le(Nat.add(n, a), mid), g: Ap.Within(qs, mid, hi)) -> Hp.Spots.apart(qs, a, n):
  match qs g:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+b, _}, +rest} Tuple{Tuple{l, _}, r}:
      (Inl{K.le.trans(Nat.add(n, a), mid, b, e, l)}, low.one(rest, a, n, mid, hi, e, r))

# all of ps end where qs begin
def cross.low(ps: Spots(), +qs: Spots(), +lo: Nat, +mid: Nat, +hi: Nat, h: Ap.Within(ps, lo, mid), +g: Ap.Within(qs, mid, hi)) -> Ap.Apart(ps, qs):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{Tuple{_, e}, r}:
      (low.one(qs, a, n, mid, hi, e, g), cross.low(rest, qs, lo, mid, hi, r, g))

# The places of the first lane and of the shown cells
# ---------------------------------------------------

def High.pick(b: Bool, +a: Nat, +n: Nat, +hs: Spots()) -> Spots():
  Bool.pick(Spots(), b, Con{Gc.Spot{a, n}, hs}, hs)

def high.apart.pick(b: Bool, +x: Nat, +k: Nat, +hs: Spots(), +a: Nat, +n: Nat, e: Gc.Alt(Gc.Le(Nat.add(n, a), x), Gc.Le(Nat.add(k, x), a)), r: Hp.Spots.apart(hs, a, n)) -> Hp.Spots.apart(High.pick(b, x, k, hs), a, n):
  match b:
    case True{}:
      (e, r)
    case False{}:
      r

# what is said of all shown cells is said of those behind o
def high.apart(ks: Spots(), +o: Nat, +a: Nat, +n: Nat, h: Hp.Spots.apart(ks, a, n)) -> Hp.Spots.apart(Hi.High(ks, o), a, n):
  match ks h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+x, +k}, +rest} Tuple{e, r}:
      high.apart.pick(Nat.is_le(o, x), x, k, Hi.High(rest, o), a, n, e, high.apart(rest, o, a, n, r))

def high.within.pick(b: Bool, +x: Nat, +k: Nat, +hs: Spots(), +o: Nat, +hi: Nat, s: Hc.Side(b, x, o), e: Gc.Le(Nat.add(k, x), hi), r: Ap.Within(hs, o, hi)) -> Ap.Within(High.pick(b, x, k, hs), o, hi):
  match b s:
    case True{} l:
      ((l, e), r)
    case False{} _:
      r

def high.within(ks: Spots(), +o: Nat, +hi: Nat, h: S.Spots.below(ks, hi)) -> Ap.Within(Hi.High(ks, o), o, hi):
  match ks h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+x, +k}, +rest} Tuple{e, r}:
      high.within.pick(Nat.is_le(o, x), x, k, Hi.High(rest, o), o, hi, Hc.side(o, x), (%K.add.comm(x, k) : Gc.Le(_, hi); e), high.within(rest, o, hi, r))

# places from lo to hi, of which no two overlap
def Row(ps: Spots()) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Gc.Spot{+a, +n}, +rest}:
      Gc.And(Hp.Spots.apart(rest, a, n), Row(rest))

def row.of(ps: Spots(), +h: S.Yes(S.Spots.are_apart(ps))) -> Row(ps):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest}:
      +m = S.Spots.miss(rest, Gc.Spot{a, n})
      (Ap.miss.apart(rest, a, n, K.and.l(m, S.Spots.are_apart(rest), h)), row.of(rest, K.and.r(m, S.Spots.are_apart(rest), h)))

def high.row.pick(b: Bool, +x: Nat, +k: Nat, +hs: Spots(), e: Hp.Spots.apart(hs, x, k), r: Row(hs)) -> Row(High.pick(b, x, k, hs)):
  match b:
    case True{}:
      (e, r)
    case False{}:
      r

def high.row(ks: Spots(), +o: Nat, h: Row(ks)) -> Row(Hi.High(ks, o)):
  match ks h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+x, +k}, +rest} Tuple{e, r}:
      high.row.pick(Nat.is_le(o, x), x, k, Hi.High(rest, o), high.apart(rest, o, x, k, e), high.row(rest, o, r))

def row.apart(ps: Spots(), +lo: Nat, +hi: Nat, h: Row(ps), w: Ap.Within(ps, lo, hi)) -> Hc.Apart(ps, lo, hi):
  match ps h w:
    case Nil{} _ _:
      Unit{}
    case Con{Gc.Spot{_, 0n}, +rest} Tuple{_, r} Tuple{_, t}:
      row.apart(rest, lo, hi, r, t)
    case Con{Gc.Spot{+a, 1n+(+k)}, +rest} Tuple{e, r} Tuple{i, t}:
      (i, (miss.of(rest, a, 1n+k, e), row.apart(rest, lo, hi, r, t)))

def below.one(ps: Spots(), +lo: Nat, +a: Nat, +n: Nat, h: Ap.Within(ps, lo, a)) -> Hp.Spots.apart(ps, a, n):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{_, _}, +rest} Tuple{Tuple{_, e}, r}:
      (Inr{e}, below.one(rest, lo, a, n, r))

def fit.row(ps: Spots(), +lo: Nat, +hi: Nat, h: Gc.Spots.fit(ps, lo, hi)) -> Row(ps):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{_, Tuple{_, +r}}:
      (below.one(rest, lo, a, n, Ap.fit.within(rest, lo, a, r)), fit.row(rest, lo, a, r))

# the old cells of the lane, the last one first
def aged.row(ps: Spots(), +lo: Nat, +hi: Nat, +b: Nat, h: Gc.Spots.aged(ps, lo, hi, b)) -> Row(ps):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, 0n}, +rest} Tuple{_, Tuple{_, +r}}:
      (below.one(rest, lo, a, 0n, Ap.fit.within(rest, lo, a, r)), fit.row(rest, lo, a, r))
    case Con{Gc.Spot{+a, 1n+(+k)}, +rest} Tuple{_, +r}:
      (below.one(rest, lo, a, 1n+k, Ap.aged.within(rest, lo, a, b, r)), aged.row(rest, lo, a, b, r))

# The unused ends of the pieces
# -----------------------------

# us: how many words of each piece may hold cells. Each piece has n words, and the first one starts at a
def Tails(us: List<&2, Nat>, +a: Nat, +n: Nat) -> Spots():
  match us:
    case Nil{}:
      Nil{}
    case Con{+u, rest}:
      Con{Gc.Spot{Nat.add(u, a), Nat.sub(n, u)}, Tails(rest, Nat.add(n, a), n)}

def Total(us: List<&2, Nat>) -> Nat:
  match us:
    case Nil{}:
      0n
    case Con{u, rest}:
      Nat.add(u, Total(rest))

# n words from a on hold nothing that the stop keeps: no shown cell ks. They are not in the nursery of the first lane, w words from start on. They are behind the
# hole, which ends at hd, and before the old space of the first lane, which starts at old
type Room is Data:
  Room{ks: Spots(), start: Nat, w: Nat, hd: Nat, old: Nat}

def Bare(+e: Room, +a: Nat, +n: Nat) -> Data:
  match e:
    case Room{+ks, +start, +w, +hd, +old}:
      Gc.And(Hp.Spots.apart(ks, a, n), Gc.And(Gc.Alt(Gc.Le(Nat.add(n, a), start), Gc.Le(Nat.add(w, start), a)), Gc.And(Gc.Le(hd, a), Gc.Le(Nat.add(n, a), old))))

# the end of each piece is so
def Bares(us: List<&2, Nat>, +e: Room, +a: Nat, +n: Nat) -> Data:
  match us:
    case Nil{}:
      Unit
    case Con{+u, rest}:
      Gc.And(Gc.And(Gc.Le(u, n), Bare(e, Nat.add(u, a), Nat.sub(n, u))), Bares(rest, e, Nat.add(n, a), n))

# the end of a piece ends where the piece does
def tail.end(+u: Nat, +a: Nat, +n: Nat, +le: Gc.Le(u, n)) -> Gc.Le(Nat.add(Nat.sub(n, u), Nat.add(u, a)), Nat.add(n, a)):
  L.lin([u, a, n, Nat.sub(n, u)], L.P{L.V{3n}, L.P{L.V{0n}, L.V{1n}}}, L.P{L.V{2n}, L.V{1n}}, [L.F{L.P{L.V{0n}, L.V{3n}}, L.V{2n}}], (L.le.eq(Nat.add(u, Nat.sub(n, u)), n, K.le.sub(u, n, le)), Unit{}), {==})

# the pieces from a on are behind a place that ends there
def tails.later(us: List<&2, Nat>, +a: Nat, +n: Nat, +x: Nat, +j: Nat, +le: Gc.Le(Nat.add(j, x), a)) -> Hp.Spots.apart(Tails(us, a, n), x, j):
  match us:
    case Nil{}:
      Unit{}
    case Con{+u, +rest}:
      (Inl{K.le.trans(Nat.add(j, x), a, Nat.add(u, a), le, L.le.up(u, a))}, tails.later(rest, Nat.add(n, a), n, x, j, K.le.trans(Nat.add(j, x), a, Nat.add(n, a), le, L.le.up(n, a))))

def tails.row(us: List<&2, Nat>, +e: Room, +a: Nat, +n: Nat, h: Bares(us, e, a, n)) -> Row(Tails(us, a, n)):
  match us h:
    case Nil{} _:
      Unit{}
    case Con{+u, +rest} Tuple{Tuple{+le, _}, r}:
      (tails.later(rest, Nat.add(n, a), n, Nat.add(u, a), Nat.sub(n, u), tail.end(u, a, n, le)), tails.row(rest, e, Nat.add(n, a), n, r))

def tails.within(us: List<&2, Nat>, +ks: Spots(), +start: Nat, +w: Nat, +hd: Nat, +old: Nat, +a: Nat, +n: Nat, h: Bares(us, Room{ks, start, w, hd, old}, a, n)) -> Ap.Within(Tails(us, a, n), hd, old):
  match us h:
    case Nil{} _:
      Unit{}
    case Con{+u, +rest} Tuple{Tuple{_, Tuple{_, Tuple{_, i}}}, r}:
      (i, tails.within(rest, ks, start, w, hd, old, Nat.add(n, a), n, r))

def tails.shown(us: List<&2, Nat>, +o: Nat, +ks: Spots(), +start: Nat, +w: Nat, +hd: Nat, +old: Nat, +a: Nat, +n: Nat, h: Bares(us, Room{ks, start, w, hd, old}, a, n)) -> Ap.Apart(Tails(us, a, n), Hi.High(ks, o)):
  match us h:
    case Nil{} _:
      Unit{}
    case Con{+u, +rest} Tuple{Tuple{_, Tuple{s, _}}, r}:
      (high.apart(ks, o, Nat.add(u, a), Nat.sub(n, u), s), tails.shown(rest, o, ks, start, w, hd, old, Nat.add(n, a), n, r))

def tails.nursery(us: List<&2, Nat>, +ks: Spots(), +start: Nat, +w: Nat, +hd: Nat, +old: Nat, +a: Nat, +n: Nat, h: Bares(us, Room{ks, start, w, hd, old}, a, n)) -> Hp.Spots.apart(Tails(us, a, n), start, w):
  match us h:
    case Nil{} _:
      Unit{}
    case Con{+u, +rest} Tuple{Tuple{_, Tuple{_, Tuple{+c, _}}}, r}:
      (Ap.swap(Gc.Le(Nat.add(Nat.sub(n, u), Nat.add(u, a)), start), Gc.Le(Nat.add(w, start), Nat.add(u, a)), c), tails.nursery(rest, ks, start, w, hd, old, Nat.add(n, a), n, r))

# LEMMA: their count is that of all pieces, less what is used
def tails.count(us: List<&2, Nat>, +e: Room, +a: Nat, +n: Nat, h: Bares(us, e, a, n)) -> {Nat.add(Total(us), Mk.Size(Tails(us, a, n))) == Nat.mul(List.length(&2, Nat, us), n) : Nat}:
  match us h:
    case Nil{} _:
      {==}
    case Con{+u, +rest} Tuple{Tuple{+le, _}, r}:
      +t = Total(rest)
      +s = Mk.Size(Tails(rest, Nat.add(n, a), n))
      +j = Nat.sub(n, u)
      +e1 = {K.le.sub(u, n, le) : {Nat.add(u, j) == n : Nat}}
      %tails.count(rest, e, Nat.add(n, a), n, r) : {Nat.add(Nat.add(u, t), Nat.add(j, s)) == Nat.add(n, _) : Nat}
      %e1 : {Nat.add(Nat.add(u, t), Nat.add(j, s)) == Nat.add(_, Nat.add(t, s)) : Nat}
      L.le.anti(Nat.add(Nat.add(u, t), Nat.add(j, s)), Nat.add(Nat.add(u, j), Nat.add(t, s)),
        L.lin([u, t, j, s], L.P{L.P{L.V{0n}, L.V{1n}}, L.P{L.V{2n}, L.V{3n}}}, L.P{L.P{L.V{0n}, L.V{2n}}, L.P{L.V{1n}, L.V{3n}}}, [], Unit{}, {==}),
        L.lin([u, t, j, s], L.P{L.P{L.V{0n}, L.V{2n}}, L.P{L.V{1n}, L.V{3n}}}, L.P{L.P{L.V{0n}, L.V{1n}}, L.P{L.V{2n}, L.V{3n}}}, [], Unit{}, {==}))

# All of them
# -----------

# fn words from f on, where the first nursery was before the checkpoint; the hole, hn words from hb on; r words at the end of the nursery from x on; and the ends of the pieces
def Gaps(+f: Nat, +fn: Nat, +hb: Nat, +hn: Nat, +x: Nat, +r: Nat, +us: List<&2, Nat>, +a: Nat, +n: Nat) -> Spots():
  Con{Gc.Spot{f, fn}, Con{Gc.Spot{hb, hn}, Con{Gc.Spot{x, r}, Tails(us, a, n)}}}

# the shown cells ks, and the old cells olds of the first lane, from old to top
def Cells.are(+ks: Spots(), +olds: Spots(), +start: Nat, +w: Nat, +f: Nat, +fn: Nat, +hb: Nat, +hn: Nat, +old: Nat, +top: Nat, +b0: Nat) -> Data:
  Gc.And(Gc.And(Row(ks), S.Spots.below(ks, old)), Gc.And(Gc.And(Hp.Spots.apart(ks, f, fn), Gc.And(Hp.Spots.apart(ks, hb, hn), Hp.Spots.apart(ks, start, w))), Gc.Spots.aged(olds, old, top, b0)))

# where the gaps are: one behind the other, and all before the old space
def Order(+start: Nat, +w: Nat, +f: Nat, +fn: Nat, +hb: Nat, +hn: Nat, +x: Nat, +r: Nat, +o: Nat, +old: Nat) -> Data:
  Gc.And(Gc.And(Gc.Le(o, f), Gc.And(Gc.Le(Nat.add(fn, f), hb), Gc.Le(Nat.add(hn, hb), start))), Gc.And(Gc.And(Gc.Le(start, x), Gc.Le(Nat.add(r, x), Nat.add(w, start))), Gc.Le(Nat.add(w, start), old)))

def apart.join(ps: Spots(), +qs: Spots(), +a: Nat, +n: Nat, h: Hp.Spots.apart(ps, a, n), g: Hp.Spots.apart(qs, a, n)) -> Hp.Spots.apart(Kp.app(ps, qs), a, n):
  match ps h:
    case Nil{} _:
      g
    case Con{Gc.Spot{_, _}, +rest} Tuple{e, r}:
      (e, apart.join(rest, qs, a, n, r, g))

def row.join(ps: Spots(), +qs: Spots(), h: Row(ps), +g: Row(qs), c: Ap.Apart(ps, qs)) -> Row(Kp.app(ps, qs)):
  match ps h c:
    case Nil{} _ _:
      g
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{e, r} Tuple{d, t}:
      (apart.join(rest, qs, a, n, e, d), row.join(rest, qs, r, g, t))

def within.join(ps: Spots(), +qs: Spots(), +lo: Nat, +hi: Nat, h: Ap.Within(ps, lo, hi), g: Ap.Within(qs, lo, hi)) -> Ap.Within(Kp.app(ps, qs), lo, hi):
  match ps h:
    case Nil{} _:
      g
    case Con{Gc.Spot{_, _}, +rest} Tuple{e, r}:
      (e, within.join(rest, qs, lo, hi, r, g))

def within.less(ps: Spots(), +lo: Nat, +lo2: Nat, +hi: Nat, +le: Gc.Le(lo2, lo), h: Ap.Within(ps, lo, hi)) -> Ap.Within(ps, lo2, hi):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, _}, +rest} Tuple{Tuple{l, e}, r}:
      ((K.le.trans(lo2, lo, a, le, l), e), within.less(rest, lo, lo2, hi, le, r))

def order.old(+start: Nat, +w: Nat, +f: Nat, +fn: Nat, +hb: Nat, +hn: Nat, +x: Nat, +r: Nat, +o: Nat, +old: Nat, or: Order(start, w, f, fn, hb, hn, x, r, o, old)) -> Gc.And(Gc.Le(o, old), Gc.Le(Nat.add(w, start), old)):
  ((+of, (+fh, +hs)), (_, +wo)) = or
  (K.le.trans(o, Nat.add(fn, f), old, K.le.trans(o, f, Nat.add(fn, f), of, L.le.up(fn, f)), K.le.trans(Nat.add(fn, f), hb, old, fh, K.le.trans(hb, Nat.add(hn, hb), old, L.le.up(hn, hb), K.le.trans(Nat.add(hn, hb), start, old, hs, K.le.trans(start, Nat.add(w, start), old, L.le.up(w, start), wo))))), wo)

def gaps.within(+ks: Spots(), +start: Nat, +w: Nat, +f: Nat, +fn: Nat, +hb: Nat, +hn: Nat, +x: Nat, +r: Nat, +o: Nat, +old: Nat, +us: List<&2, Nat>, +a: Nat, +n: Nat, or: Order(start, w, f, fn, hb, hn, x, r, o, old), h: Bares(us, Room{ks, start, w, Nat.add(hn, hb), old}, a, n)) ->
  Ap.Within(Gaps(f, fn, hb, hn, x, r, us, a, n), o, old):
  ((+of, (+fh, +hs)), ((+sx, +rw), +wo)) = or
  +oh = K.le.trans(o, Nat.add(fn, f), hb, K.le.trans(o, f, Nat.add(fn, f), of, L.le.up(fn, f)), fh)
  +od = K.le.trans(o, hb, Nat.add(hn, hb), oh, L.le.up(hn, hb))
  +so = K.le.trans(start, Nat.add(w, start), old, L.le.up(w, start), wo)
  +he = K.le.trans(Nat.add(hn, hb), start, old, hs, so)
  ((of, K.le.trans(Nat.add(fn, f), hb, old, fh, K.le.trans(hb, Nat.add(hn, hb), old, L.le.up(hn, hb), he))), ((oh, he), ((K.le.trans(o, start, x, K.le.trans(o, Nat.add(hn, hb), start, od, hs), sx), K.le.trans(Nat.add(r, x), Nat.add(w, start), old, rw, wo)),
    within.less(Tails(us, a, n), Nat.add(hn, hb), o, old, od, tails.within(us, ks, start, w, Nat.add(hn, hb), old, a, n, h)))))

def gaps.row(+ks: Spots(), +start: Nat, +w: Nat, +f: Nat, +fn: Nat, +hb: Nat, +hn: Nat, +x: Nat, +r: Nat, +o: Nat, +old: Nat, +us: List<&2, Nat>, +a: Nat, +n: Nat, or: Order(start, w, f, fn, hb, hn, x, r, o, old), +h: Bares(us, Room{ks, start, w, Nat.add(hn, hb), old}, a, n)) ->
  Row(Gaps(f, fn, hb, hn, x, r, us, a, n)):
  ((+of, (+fh, +hs)), ((+sx, +rw), +wo)) = or
  +hd = Nat.add(hn, hb)
  +hx = K.le.trans(hd, start, x, hs, sx)
  +fd = K.le.trans(Nat.add(fn, f), hb, hd, fh, L.le.up(hn, hb))
  +ti = tails.within(us, ks, start, w, hd, old, a, n, h)
  ((Inl{fh}, (Inl{K.le.trans(Nat.add(fn, f), hd, x, fd, hx)}, low.one(Tails(us, a, n), f, fn, hd, old, fd, ti))),
    ((Inl{hx}, low.one(Tails(us, a, n), hb, hn, hd, old, K.le.refl(hd), ti)),
      (Ap.one.within(start, Nat.add(w, start), w, x, r, Tails(us, a, n), sx, rw, K.le.refl(Nat.add(w, start)), tails.nursery(us, ks, start, w, hd, old, a, n, h)), tails.row(us, Room{ks, start, w, hd, old}, a, n, h))))

def gaps.shown(+ks: Spots(), +start: Nat, +w: Nat, +f: Nat, +fn: Nat, +hb: Nat, +hn: Nat, +x: Nat, +r: Nat, +o: Nat, +old: Nat, +us: List<&2, Nat>, +a: Nat, +n: Nat, or: Order(start, w, f, fn, hb, hn, x, r, o, old), +h: Bares(us, Room{ks, start, w, Nat.add(hn, hb), old}, a, n),
  +h1: Hp.Spots.apart(ks, f, fn), +h2: Hp.Spots.apart(ks, hb, hn), +h3: Hp.Spots.apart(ks, start, w)) -> Ap.Apart(Gaps(f, fn, hb, hn, x, r, us, a, n), Hi.High(ks, o)):
  (_, ((+sx, +rw), _)) = or
  (high.apart(ks, o, f, fn, h1), (high.apart(ks, o, hb, hn, h2), (high.apart(ks, o, x, r, Ap.one.within(start, Nat.add(w, start), w, x, r, ks, sx, rw, K.le.refl(Nat.add(w, start)), h3)), tails.shown(us, o, ks, start, w, Nat.add(hn, hb), old, a, n, h))))

# LEMMA: the gaps that the stop counts, the shown cells behind o and the old cells of the first lane do not overlap, and no cell is in the nursery
def behind(+ks: Spots(), +olds: Spots(), +start: Nat, +w: Nat, +f: Nat, +fn: Nat, +hb: Nat, +hn: Nat, +x: Nat, +r: Nat, +o: Nat, +old: Nat, +top: Nat, +b0: Nat, +us: List<&2, Nat>, +a: Nat, +n: Nat, cs: Cells.are(ks, olds, start, w, f, fn, hb, hn, old, top, b0), +or: Order(start, w, f, fn, hb, hn, x, r, o, old),
  +h: Bares(us, Room{ks, start, w, Nat.add(hn, hb), old}, a, n)) -> Hi.Behind(ks, olds, Gaps(f, fn, hb, hn, x, r, us, a, n), o, top, start, w):
  ((rk, +be), ((+h1, (+h2, +h3)), +ag)) = cs
  +gs = Gaps(f, fn, hb, hn, x, r, us, a, n)
  +hs = Hi.High(ks, o)
  +ot = Hi.aged.le(olds, old, top, b0, ag)
  +wh = high.within(ks, o, old, be)
  +wo = Ap.aged.within(olds, old, top, b0, ag)
  +wg = gaps.within(ks, start, w, f, fn, hb, hn, x, r, o, old, us, a, n, or, h)
  +oo = order.old(start, w, f, fn, hb, hn, x, r, o, old, or)
  +wc = within.join(hs, olds, o, top, Ap.within.up(hs, o, old, top, ot, wh), within.less(olds, old, o, top, L.fst(Gc.Le(o, old), Gc.Le(Nat.add(w, start), old), oo), wo))
  (row.apart(Kp.app(Kp.app(hs, olds), gs), o, top,
      row.join(Kp.app(hs, olds), gs, row.join(hs, olds, high.row(ks, o, rk), aged.row(olds, old, top, b0, ag), cross.low(hs, olds, o, old, top, wh, wo)), gaps.row(ks, start, w, f, fn, hb, hn, x, r, o, old, us, a, n, or, h),
        cross.app(hs, olds, gs, Ap.apart.sym(gs, hs, gaps.shown(ks, start, w, f, fn, hb, hn, x, r, o, old, us, a, n, or, h, h1, h2, h3)), Ap.apart.sym(gs, olds, cross.low(gs, olds, o, old, top, wg, wo)))),
      within.join(Kp.app(hs, olds), gs, o, top, wc, Ap.within.up(gs, o, old, top, ot, wg))),
    miss.of(Kp.app(hs, olds), start, w, apart.join(hs, olds, start, w, high.apart(ks, o, start, w, h3), low.one(olds, start, w, old, top, L.snd(Gc.Le(o, old), Gc.Le(Nat.add(w, start), old), oo), wo))))
