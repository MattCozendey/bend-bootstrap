# lanes: each word of the memory has one lane that may write it
# =============================================================
#
# Show, a new nursery and the pieces of the other lanes (../../Machine/group.bend) as functions on the memory of a lane. Each keeps S.Cells.fine.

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

# From the lists of places to Bool
# --------------------------------

def or.left(a: Bool, +b: Bool, h: {a == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, h) : {Bool.or(_, b) == True{} : Bool}
  {==}

def or.right(+a: Bool, b: Bool, h: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  %Equal.sym(Bool, b, True{}, h) : {Bool.or(a, _) == True{} : Bool}
  K.or.t(a)

def spot.is(+a: Nat, +n: Nat, +x: Nat, +k: Nat, h: Gc.Alt(Gc.Le(Nat.add(n, a), x), Gc.Le(Nat.add(k, x), a))) -> S.Yes(S.Spot.is_apart(Gc.Spot{a, n}, Gc.Spot{x, k})):
  match h:
    case Inl{e}:
      or.left(Nat.is_le(Nat.add(a, n), x), Nat.is_le(Nat.add(x, k), a), (%K.add.comm(n, a) : Gc.Le(_, x); e))
    case Inr{e}:
      or.right(Nat.is_le(Nat.add(a, n), x), Nat.is_le(Nat.add(x, k), a), (%K.add.comm(k, x) : Gc.Le(_, a); e))

def apart.miss(ls: H.Spots(), +a: Nat, +n: Nat, h: Hp.Spots.apart(ls, a, n)) -> S.Yes(S.Spots.miss(ls, Gc.Spot{a, n})):
  match ls h:
    case Nil{} _:
      {==}
    case Con{Gc.Spot{+x, +k}, +rest} Tuple{c, t}:
      K.and.i(S.Spot.is_apart(Gc.Spot{a, n}, Gc.Spot{x, k}), S.Spots.miss(rest, Gc.Spot{a, n}), spot.is(a, n, x, k, c), apart.miss(rest, a, n, t))

# a list of places where no two overlap
def Are(xs: H.Spots()) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{Gc.Spot{+a, +n}, +rest}:
      Gc.And(Hp.Spots.apart(rest, a, n), Are(rest))

def are.of(xs: H.Spots(), +h: S.Yes(S.Spots.are_apart(xs))) -> Are(xs):
  match xs:
    case Nil{}:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest}:
      +m = S.Spots.miss(rest, Gc.Spot{a, n})
      (Ap.miss.apart(rest, a, n, K.and.l(m, S.Spots.are_apart(rest), h)), are.of(rest, K.and.r(m, S.Spots.are_apart(rest), h)))

def are.is(xs: H.Spots(), h: Are(xs)) -> S.Yes(S.Spots.are_apart(xs)):
  match xs h:
    case Nil{} _:
      {==}
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{c, t}:
      K.and.i(S.Spots.miss(rest, Gc.Spot{a, n}), S.Spots.are_apart(rest), apart.miss(rest, a, n, c), are.is(rest, t))

# Lists of places
# ---------------

def apart.join(xs: H.Spots(), +ys: H.Spots(), +a: Nat, +n: Nat, h: Hp.Spots.apart(xs, a, n), g: Hp.Spots.apart(ys, a, n)) -> Hp.Spots.apart(Ap.app(xs, ys), a, n):
  match xs h:
    case Nil{} _:
      g
    case Con{Gc.Spot{+x, +k}, rest} Tuple{c, t}:
      (c, apart.join(rest, ys, a, n, t, g))

# xs and ys have no two that overlap, and nor has one of xs with one of ys
def are.join(xs: H.Spots(), +ys: H.Spots(), h: Are(xs), g: Are(ys), c: Ap.Apart(xs, ys)) -> Are(Ap.app(xs, ys)):
  match xs h c:
    case Nil{} _ _:
      g
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{h0, h1} Tuple{c0, c1}:
      (apart.join(rest, ys, a, n, h0, c0), are.join(rest, ys, h1, g, c1))

# the three facts that are in it
def Split(+xs: H.Spots(), +ys: H.Spots()) -> Data:
  Gc.And(Are(xs), Gc.And(Are(ys), Ap.Apart(xs, ys)))

def split.con(+a: Nat, +n: Nat, +xs: H.Spots(), +ys: H.Spots(), h: Gc.And(Hp.Spots.apart(xs, a, n), Hp.Spots.apart(ys, a, n)), g: Split(xs, ys)) -> Split(Con{Gc.Spot{a, n}, xs}, ys):
  (h0, h1) = h
  (g0, (g1, g2)) = g
  ((h0, g0), (g1, (h1, g2)))

def are.split(xs: H.Spots(), +ys: H.Spots(), h: Are(Ap.app(xs, ys))) -> Split(xs, ys):
  match xs h:
    case Nil{} g:
      (Unit{}, (g, Unit{}))
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{c, t}:
      split.con(a, n, rest, ys, Ap.apart.app(rest, ys, a, n, c), are.split(rest, ys, t))

def apart.left(xs: H.Spots(), +ys: H.Spots(), +ls: H.Spots(), h: Ap.Apart(xs, ls), g: Ap.Apart(ys, ls)) -> Ap.Apart(Ap.app(xs, ys), ls):
  match xs h:
    case Nil{} _:
      g
    case Con{Gc.Spot{_, _}, rest} Tuple{c, t}:
      (c, apart.left(rest, ys, ls, t, g))

def apart.both(ps: H.Spots(), +xs: H.Spots(), +ys: H.Spots(), h: Ap.Apart(ps, xs), g: Ap.Apart(ps, ys)) -> Ap.Apart(ps, Ap.app(xs, ys)):
  match ps h g:
    case Nil{} _ _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{c, t} Tuple{d, u}:
      (apart.join(xs, ys, a, n, c, d), apart.both(rest, xs, ys, t, u))

# Smaller places
# --------------

# each of ps lies in one of qs, whole
def Cover(ps: H.Spots(), +qs: H.Spots()) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Gc.Spot{+a, +n}, rest}:
      Gc.And(S.In(qs, a, n), Cover(rest, qs))

def in.cover(qs: H.Spots(), +a: Nat, +n: Nat, +ls: H.Spots(), g: S.In(qs, a, n), +h: Ap.Apart(qs, ls)) -> Hp.Spots.apart(ls, a, n):
  match qs g h:
    case Nil{} e _:
      match e:
    case Con{Gc.Spot{+x, +k}, _} Inl{Tuple{+l, +r}} Tuple{+c, _}:
      Ap.one.within(x, Nat.add(k, x), k, a, n, ls, l, r, K.le.refl(Nat.add(k, x)), c)
    case Con{Gc.Spot{_, _}, rest} Inr{t} Tuple{_, u}:
      in.cover(rest, a, n, ls, t, u)

# what lies in places that are apart from ls is apart from ls
def cover.apart(ps: H.Spots(), +qs: H.Spots(), +ls: H.Spots(), g: Cover(ps, qs), +h: Ap.Apart(qs, ls)) -> Ap.Apart(ps, ls):
  match ps g:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{c, t}:
      (in.cover(qs, a, n, ls, c, h), cover.apart(rest, qs, ls, t, h))

def cover.app(xs: H.Spots(), +ys: H.Spots(), +qs: H.Spots(), h: Cover(xs, qs), g: Cover(ys, qs)) -> Cover(Ap.app(xs, ys), qs):
  match xs h:
    case Nil{} _:
      g
    case Con{Gc.Spot{_, _}, rest} Tuple{c, t}:
      (c, cover.app(rest, ys, qs, t, g))

def in.part(qs: H.Spots(), +lo: Nat, +hi: Nat, +a: Nat, +n: Nat, +l: Gc.Le(lo, a), +r: Gc.Le(Nat.add(n, a), hi), +le: Gc.Le(lo, hi), g: S.In(qs, lo, Nat.sub(hi, lo))) -> S.In(qs, a, n):
  match qs g:
    case Nil{} e:
      match e:
    case Con{Gc.Spot{+x, +k}, _} Inl{Tuple{+c, +d}}:
      Inl{(K.le.trans(x, lo, a, c, l), K.le.trans(Nat.add(n, a), hi, Nat.add(k, x), r, K.le.trans(hi, Nat.add(Nat.sub(hi, lo), lo), Nat.add(k, x), Ap.end.up(lo, hi), d)))}
    case Con{Gc.Spot{_, _}, rest} Inr{t}:
      Inr{in.part(rest, lo, hi, a, n, l, r, le, t)}

# ps lies between lo and hi, and there is a place for all that
def cover.within(ps: H.Spots(), +lo: Nat, +hi: Nat, +qs: H.Spots(), h: Ap.Within(ps, lo, hi), +g: S.In(qs, lo, Nat.sub(hi, lo)), +le: Gc.Le(lo, hi)) -> Cover(ps, qs):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{Tuple{+l, +r}, t}:
      (in.part(qs, lo, hi, a, n, l, r, le, g), cover.within(rest, lo, hi, qs, t, g, le))

# The memory of one lane
# ----------------------

# the lane l has the memory s now
def Lanes.put(ss: List<&2, S.Lane>, +l: Nat, +s: S.Space) -> List<&2, S.Lane>:
  match ss:
    case Nil{}:
      [S.Lane{l, s}]
    case Con{S.Lane{+k, +s0}, +rest}:
      Bool.pick(List<&2, S.Lane>, Nat.is_eq(k, l), Con{S.Lane{l, s}, rest}, Con{S.Lane{k, s0}, Lanes.put(rest, l, s)})

# all lanes but l
def Lanes.less(ss: List<&2, S.Lane>, +l: Nat) -> List<&2, S.Lane>:
  match ss:
    case Nil{}:
      Nil{}
    case Con{S.Lane{+k, +s0}, +rest}:
      Bool.pick(List<&2, S.Lane>, Nat.is_eq(k, l), rest, Con{S.Lane{k, s0}, Lanes.less(rest, l)})

def Spans(ss: List<&2, S.Lane>, +y: Rt.Layout) -> H.Spots():
  S.Spaces.spans(ss, y)

def less.pick(b: Bool, +k: Nat, +s0: S.Space, +rest: List<&2, S.Lane>, +less: List<&2, S.Lane>, +y: Rt.Layout, +ps: H.Spots(), h: Ap.Apart(ps, S.Space.spans(y, s0)), g: Ap.Apart(ps, Spans(rest, y)), i: Ap.Apart(ps, Spans(less, y))) ->
  Ap.Apart(ps, Spans(Bool.pick(List<&2, S.Lane>, b, rest, Con{S.Lane{k, s0}, less}), y)):
  match b:
    case True{}:
      g
    case False{}:
      apart.both(ps, S.Space.spans(y, s0), Spans(less, y), h, i)

def less.apart(ss: List<&2, S.Lane>, +l: Nat, +y: Rt.Layout, +ps: H.Spots(), h: Ap.Apart(ps, Spans(ss, y))) -> Ap.Apart(ps, Spans(Lanes.less(ss, l), y)):
  match ss:
    case Nil{}:
      h
    case Con{S.Lane{+k, +s0}, +rest}:
      +r = Ap.apart.right(ps, S.Space.spans(y, s0), Spans(rest, y), h)
      +t = L.snd(Ap.Apart(ps, S.Space.spans(y, s0)), Ap.Apart(ps, Spans(rest, y)), r)
      less.pick(Nat.is_eq(k, l), k, s0, rest, Lanes.less(rest, l), y, ps, L.fst(Ap.Apart(ps, S.Space.spans(y, s0)), Ap.Apart(ps, Spans(rest, y)), r), t, less.apart(rest, l, y, ps, t))

def Split.a(+xs: H.Spots(), +ys: H.Spots(), h: Split(xs, ys)) -> Are(xs):
  (a, _) = h
  a

def Split.b(+xs: H.Spots(), +ys: H.Spots(), h: Split(xs, ys)) -> Are(ys):
  (_, (a, _)) = h
  a

def Split.c(+xs: H.Spots(), +ys: H.Spots(), h: Split(xs, ys)) -> Ap.Apart(xs, ys):
  (_, (_, a)) = h
  a

def less.are.pick(b: Bool, +k: Nat, +s0: S.Space, +rest: List<&2, S.Lane>, +less: List<&2, S.Lane>, +y: Rt.Layout, a: Are(S.Space.spans(y, s0)), t: Are(Spans(rest, y)), c: Ap.Apart(S.Space.spans(y, s0), Spans(less, y)), i: Are(Spans(less, y))) ->
  Are(Spans(Bool.pick(List<&2, S.Lane>, b, rest, Con{S.Lane{k, s0}, less}), y)):
  match b:
    case True{}:
      t
    case False{}:
      are.join(S.Space.spans(y, s0), Spans(less, y), a, i, c)

def less.are(ss: List<&2, S.Lane>, +l: Nat, +y: Rt.Layout, h: Are(Spans(ss, y))) -> Are(Spans(Lanes.less(ss, l), y)):
  match ss:
    case Nil{}:
      h
    case Con{S.Lane{+k, +s0}, +rest}:
      +p = S.Space.spans(y, s0)
      +q = Spans(rest, y)
      +r = are.split(p, q, h)
      less.are.pick(Nat.is_eq(k, l), k, s0, rest, Lanes.less(rest, l), y, Split.a(p, q, r), Split.b(p, q, r), less.apart(rest, l, y, p, Split.c(p, q, r)), less.are(rest, l, y, Split.b(p, q, r)))

# the spans of l are apart from those of the others
def less.own.pick(b: Bool, +k: Nat, +l: Nat, +s0: S.Space, +s: S.Space, +rest: List<&2, S.Lane>, +less: List<&2, S.Lane>, +y: Rt.Layout, e: Ap.Next(rest, l, s0, s, b), +c: Ap.Apart(S.Space.spans(y, s0), Spans(rest, y)),
  ih: Ap.Of(rest, l, s) -> Ap.Apart(S.Space.spans(y, s), Spans(less, y))) -> Ap.Apart(S.Space.spans(y, s), Spans(Bool.pick(List<&2, S.Lane>, b, rest, Con{S.Lane{k, s0}, less}), y)):
  match b:
    case True{}:
      %K.some.inj(S.Space, s0, s, e) : Ap.Apart(S.Space.spans(y, _), Spans(rest, y))
      c
    case False{}:
      +f = e
      apart.both(S.Space.spans(y, s), S.Space.spans(y, s0), Spans(less, y), Ap.apart.sym(S.Space.spans(y, s0), S.Space.spans(y, s), Ap.spans.of(rest, y, l, s, S.Space.spans(y, s0), f, c)), ih(f))

def less.own(ss: List<&2, S.Lane>, +l: Nat, +y: Rt.Layout, +s: S.Space, e: Ap.Of(ss, l, s), h: Are(Spans(ss, y))) -> Ap.Apart(S.Space.spans(y, s), Spans(Lanes.less(ss, l), y)):
  match ss:
    case Nil{}:
      K.none.some(S.Space, Ap.Apart(S.Space.spans(y, s), Spans(Nil{}, y)), s, e)
    case Con{S.Lane{+k, +s0}, +rest}:
      +p = S.Space.spans(y, s0)
      +q = Spans(rest, y)
      +r = are.split(p, q, h)
      less.own.pick(Nat.is_eq(k, l), k, l, s0, s, rest, Lanes.less(rest, l), y, e, Split.c(p, q, r), f => less.own(rest, l, y, s, f, Split.b(p, q, r)))

# and back: the lane l gets the memory s
def put.pick(b: Bool, +k: Nat, +l: Nat, +s0: S.Space, +s: S.Space, +rest: List<&2, S.Lane>, +less: List<&2, S.Lane>, +put: List<&2, S.Lane>, +y: Rt.Layout, +ps: H.Spots(), +h: Ap.Apart(ps, S.Space.spans(y, s)),
  g: Ap.Apart(ps, Spans(Bool.pick(List<&2, S.Lane>, b, rest, Con{S.Lane{k, s0}, less}), y)), ih: Ap.Apart(ps, Spans(less, y)) -> Ap.Apart(ps, Spans(put, y))) ->
  Ap.Apart(ps, Spans(Bool.pick(List<&2, S.Lane>, b, Con{S.Lane{l, s}, rest}, Con{S.Lane{k, s0}, put}), y)):
  match b:
    case True{}:
      apart.both(ps, S.Space.spans(y, s), Spans(rest, y), h, g)
    case False{}:
      +r = Ap.apart.right(ps, S.Space.spans(y, s0), Spans(less, y), g)
      apart.both(ps, S.Space.spans(y, s0), Spans(put, y), L.fst(Ap.Apart(ps, S.Space.spans(y, s0)), Ap.Apart(ps, Spans(less, y)), r), ih(L.snd(Ap.Apart(ps, S.Space.spans(y, s0)), Ap.Apart(ps, Spans(less, y)), r)))

def put.apart(ss: List<&2, S.Lane>, +l: Nat, +y: Rt.Layout, +s: S.Space, +ps: H.Spots(), +h: Ap.Apart(ps, S.Space.spans(y, s)), g: Ap.Apart(ps, Spans(Lanes.less(ss, l), y))) -> Ap.Apart(ps, Spans(Lanes.put(ss, l, s), y)):
  match ss:
    case Nil{}:
      apart.both(ps, S.Space.spans(y, s), Nil{}, h, g)
    case Con{S.Lane{+k, +s0}, +rest}:
      put.pick(Nat.is_eq(k, l), k, l, s0, s, rest, Lanes.less(rest, l), Lanes.put(rest, l, s), y, ps, h, g, i => put.apart(rest, l, y, s, ps, h, i))

def put.are.pick(b: Bool, +k: Nat, +l: Nat, +s0: S.Space, +s: S.Space, +rest: List<&2, S.Lane>, +less: List<&2, S.Lane>, +put: List<&2, S.Lane>, +y: Rt.Layout, +a: Are(S.Space.spans(y, s)),
  c: Ap.Apart(S.Space.spans(y, s), Spans(Bool.pick(List<&2, S.Lane>, b, rest, Con{S.Lane{k, s0}, less}), y)), g: Are(Spans(Bool.pick(List<&2, S.Lane>, b, rest, Con{S.Lane{k, s0}, less}), y)),
  ip: Ap.Apart(S.Space.spans(y, s0), S.Space.spans(y, s)) -> Ap.Apart(S.Space.spans(y, s0), Spans(less, y)) -> Ap.Apart(S.Space.spans(y, s0), Spans(put, y)),
  ih: Ap.Apart(S.Space.spans(y, s), Spans(less, y)) -> Are(Spans(less, y)) -> Are(Spans(put, y))) ->
  Are(Spans(Bool.pick(List<&2, S.Lane>, b, Con{S.Lane{l, s}, rest}, Con{S.Lane{k, s0}, put}), y)):
  match b:
    case True{}:
      are.join(S.Space.spans(y, s), Spans(rest, y), a, g, c)
    case False{}:
      +p = S.Space.spans(y, s0)
      +q = Spans(less, y)
      +r = are.split(p, q, g)
      +t = Ap.apart.right(S.Space.spans(y, s), p, q, c)
      are.join(p, Spans(put, y), Split.a(p, q, r), ih(L.snd(Ap.Apart(S.Space.spans(y, s), p), Ap.Apart(S.Space.spans(y, s), q), t), Split.b(p, q, r)),
        ip(Ap.apart.sym(S.Space.spans(y, s), p, L.fst(Ap.Apart(S.Space.spans(y, s), p), Ap.Apart(S.Space.spans(y, s), q), t)), Split.c(p, q, r)))

def app.none(+xs: H.Spots(), h: Are(xs)) -> Are(Ap.app(xs, Nil{})):
  %Equal.sym(H.Spots(), Ap.app(xs, Nil{}), xs, K.app.nil(Gc.Spot, xs)) : Are(_)
  h

def put.are(ss: List<&2, S.Lane>, +l: Nat, +y: Rt.Layout, +s: S.Space, +a: Are(S.Space.spans(y, s)), c: Ap.Apart(S.Space.spans(y, s), Spans(Lanes.less(ss, l), y)), g: Are(Spans(Lanes.less(ss, l), y))) -> Are(Spans(Lanes.put(ss, l, s), y)):
  match ss:
    case Nil{}:
      app.none(S.Space.spans(y, s), a)
    case Con{S.Lane{+k, +s0}, +rest}:
      put.are.pick(Nat.is_eq(k, l), k, l, s0, s, rest, Lanes.less(rest, l), Lanes.put(rest, l, s), y, a, c, g, i => j => put.apart(rest, l, y, s, S.Space.spans(y, s0), i, j), i => j => put.are(rest, l, y, s, a, i, j))

def put.fit.pick(b: Bool, +k: Nat, +l: Nat, +s0: S.Space, +s: S.Space, +rest: List<&2, S.Lane>, +put: List<&2, S.Lane>, +y: Rt.Layout, f: S.Space.fit(y, s), g: S.Space.fit(y, s0), t: S.Spaces.fit(rest, y), i: S.Spaces.fit(put, y)) ->
  S.Spaces.fit(Bool.pick(List<&2, S.Lane>, b, Con{S.Lane{l, s}, rest}, Con{S.Lane{k, s0}, put}), y):
  match b:
    case True{}:
      (f, t)
    case False{}:
      (g, i)

def put.fit(ss: List<&2, S.Lane>, +l: Nat, +y: Rt.Layout, +s: S.Space, +f: S.Space.fit(y, s), h: S.Spaces.fit(ss, y)) -> S.Spaces.fit(Lanes.put(ss, l, s), y):
  match ss h:
    case Nil{} _:
      (f, Unit{})
    case Con{S.Lane{+k, +s0}, +rest} Tuple{g, +t}:
      put.fit.pick(Nat.is_eq(k, l), k, l, s0, s, rest, Lanes.put(rest, l, s), y, f, g, t, put.fit(rest, l, y, s, f, t))

# One lane changes its memory
# ---------------------------

# the places qs belong to nobody but the lane l
def Free(+qs: H.Spots(), +y: Rt.Layout, +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat) -> Data:
  Gc.And(Ap.Apart(qs, shown), Gc.And(Ap.Apart(qs, notes), Gc.And(Ap.Apart(qs, Spans(Lanes.less(ss, l), y)), Hp.Spots.apart(qs, 0n, 4n))))

# all that S.Cells.fine says of the others
def World(+y: Rt.Layout, +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat) -> Data:
  +os = Spans(Lanes.less(ss, l), y)
  Gc.And(Are(shown), Gc.And(Are(notes), Gc.And(Are(os), Gc.And(Ap.Apart(shown, notes), Gc.And(Ap.Apart(shown, os), Gc.And(Ap.Apart(notes, os),
    Gc.And(Hp.Spots.apart(shown, 0n, 4n), Gc.And(Hp.Spots.apart(notes, 0n, 4n), Hp.Spots.apart(os, 0n, 4n)))))))))

def less.low(ss: List<&2, S.Lane>, +l: Nat, +y: Rt.Layout, h: Hp.Spots.apart(Spans(ss, y), 0n, 4n)) -> Hp.Spots.apart(Spans(Lanes.less(ss, l), y), 0n, 4n):
  L.fst(Hp.Spots.apart(Spans(Lanes.less(ss, l), y), 0n, 4n), Unit, less.apart(ss, l, y, [S.Low.words()], (h, Unit{})))

def lows(+shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +y: Rt.Layout, h: Hp.Spots.apart(Ap.app(shown, Ap.app(notes, Spans(ss, y))), 0n, 4n)) ->
  Gc.And(Hp.Spots.apart(shown, 0n, 4n), Gc.And(Hp.Spots.apart(notes, 0n, 4n), Hp.Spots.apart(Spans(Lanes.less(ss, l), y), 0n, 4n))):
  +all = Spans(ss, y)
  +r = Ap.apart.app(shown, Ap.app(notes, all), 0n, 4n, h)
  +q = Ap.apart.app(notes, all, 0n, 4n, L.snd(Hp.Spots.apart(shown, 0n, 4n), Hp.Spots.apart(Ap.app(notes, all), 0n, 4n), r))
  (L.fst(Hp.Spots.apart(shown, 0n, 4n), Hp.Spots.apart(Ap.app(notes, all), 0n, 4n), r), (L.fst(Hp.Spots.apart(notes, 0n, 4n), Hp.Spots.apart(all, 0n, 4n), q), less.low(ss, l, y, L.snd(Hp.Spots.apart(notes, 0n, 4n), Hp.Spots.apart(all, 0n, 4n), q))))

def world(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss})) -> World(y, shown, notes, ss, l):
  +are = Ap.places.are(y, m, shown, notes, ss, fine)
  +low = Ap.places.low(y, m, shown, notes, ss, fine)
  +all = Spans(ss, y)
  +r = are.split(shown, Ap.app(notes, all), are.of(Ap.app(shown, Ap.app(notes, all)), are))
  +q = are.split(notes, all, Split.b(shown, Ap.app(notes, all), r))
  +c = Ap.apart.right(shown, notes, all, Split.c(shown, Ap.app(notes, all), r))
  (Split.a(shown, Ap.app(notes, all), r), (Split.a(notes, all, q), (less.are(ss, l, y, Split.b(notes, all, q)), (L.fst(Ap.Apart(shown, notes), Ap.Apart(shown, all), c),
    (less.apart(ss, l, y, shown, L.snd(Ap.Apart(shown, notes), Ap.Apart(shown, all), c)), (less.apart(ss, l, y, notes, Split.c(notes, all, q)), lows(shown, notes, ss, l, y, low)))))))

def low.one(+a: Nat, +n: Nat, +x: Nat, +k: Nat, +l: Gc.Le(x, a), +r: Gc.Le(Nat.add(n, a), Nat.add(k, x)), h: Gc.Alt(Gc.Le(4n, x), Gc.Le(Nat.add(k, x), 0n))) -> Gc.Alt(Gc.Le(4n, a), Gc.Le(Nat.add(n, a), 0n)):
  match h:
    case Inl{e}:
      Inl{K.le.trans(4n, x, a, e, l)}
    case Inr{e}:
      Inr{K.le.trans(Nat.add(n, a), Nat.add(k, x), 0n, r, e)}

def in.low(qs: H.Spots(), +a: Nat, +n: Nat, g: S.In(qs, a, n), h: Hp.Spots.apart(qs, 0n, 4n)) -> Gc.Alt(Gc.Le(4n, a), Gc.Le(Nat.add(n, a), 0n)):
  match qs g h:
    case Nil{} e _:
      match e:
    case Con{Gc.Spot{+x, +k}, _} Inl{Tuple{+l, +r}} Tuple{c, _}:
      low.one(a, n, x, k, l, r, c)
    case Con{Gc.Spot{_, _}, rest} Inr{t} Tuple{_, u}:
      in.low(rest, a, n, t, u)

# what lies in places that are apart from the words 0 to 3 is so too
def cover.low(ps: H.Spots(), +qs: H.Spots(), g: Cover(ps, qs), +h: Hp.Spots.apart(qs, 0n, 4n)) -> Hp.Spots.apart(ps, 0n, 4n):
  match ps g:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{c, t}:
      (in.low(qs, a, n, c, h), cover.low(rest, qs, t, h))

def put.low(+ss: List<&2, S.Lane>, +l: Nat, +y: Rt.Layout, +s: S.Space, h: Hp.Spots.apart(S.Space.spans(y, s), 0n, 4n), g: Hp.Spots.apart(Spans(Lanes.less(ss, l), y), 0n, 4n)) -> Hp.Spots.apart(Spans(Lanes.put(ss, l, s), y), 0n, 4n):
  L.fst(Hp.Spots.apart(Spans(Lanes.put(ss, l, s), y), 0n, 4n), Unit, put.apart(ss, l, y, s, [S.Low.words()], (h, Unit{}), (g, Unit{})))

# LAW: a lane shows the places cs, leaves the notes ns, and has the memory s now. All that lies in the places qs, which were free for it, and has no overlap
def change(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +s: S.Space, +cs: H.Spots(), +ns: H.Spots(), +qs: H.Spots(), fits: S.Spaces.fit(ss, y), w: World(y, shown, notes, ss, l),
  free: Free(qs, y, shown, notes, ss, l), +a: Cover(cs, qs), +b: Cover(ns, qs), +c: Cover(S.Space.spans(y, s), qs), are: Are(Ap.app(cs, Ap.app(ns, S.Space.spans(y, s)))), fit: S.Space.fit(y, s), last: S.Cells.last(y, Ap.app(cs, shown), Ap.app(ns, notes), Lanes.put(ss, l, s))) ->
  S.Cells.fine(y, S.Cells{m, Ap.app(cs, shown), Ap.app(ns, notes), Lanes.put(ss, l, s)}):
  (w1, (w2, (w3, (+w4, (+w5, (+w6, (o1, (o2, o3)))))))) = w
  (+f1, (+f2, (+f3, +f4))) = free
  +sp = S.Space.spans(y, s)
  +os = Spans(Lanes.less(ss, l), y)
  +pu = Spans(Lanes.put(ss, l, s), y)
  +r = are.split(cs, Ap.app(ns, sp), are)
  +q = are.split(ns, sp, Split.b(cs, Ap.app(ns, sp), r))
  +t = Ap.apart.right(cs, ns, sp, Split.c(cs, Ap.app(ns, sp), r))
  +cn = L.fst(Ap.Apart(cs, ns), Ap.Apart(cs, sp), t)
  +cp = L.snd(Ap.Apart(cs, ns), Ap.Apart(cs, sp), t)
  +ps = Ap.app(cs, shown)
  +ms = Ap.app(ns, notes)
  +tail = are.join(ms, pu, are.join(ns, notes, Split.a(ns, sp, q), w2, cover.apart(ns, qs, notes, b, f2)), put.are(ss, l, y, s, Split.b(ns, sp, q), cover.apart(sp, qs, os, c, f3), w3),
    apart.left(ns, notes, pu, put.apart(ss, l, y, s, ns, Split.c(ns, sp, q), cover.apart(ns, qs, os, b, f3)), put.apart(ss, l, y, s, notes, Ap.apart.sym(sp, notes, cover.apart(sp, qs, notes, c, f2)), w6)))
  +head = apart.both(ps, ms, pu,
    apart.left(cs, shown, ms, apart.both(cs, ns, notes, cn, cover.apart(cs, qs, notes, a, f2)), apart.both(shown, ns, notes, Ap.apart.sym(ns, shown, cover.apart(ns, qs, shown, b, f1)), w4)),
    apart.left(cs, shown, pu, put.apart(ss, l, y, s, cs, cp, cover.apart(cs, qs, os, a, f3)), put.apart(ss, l, y, s, shown, Ap.apart.sym(sp, shown, cover.apart(sp, qs, shown, c, f1)), w5)))
  +body = are.join(ps, Ap.app(ms, pu), are.join(cs, shown, Split.a(cs, Ap.app(ns, sp), r), w1, cover.apart(cs, qs, shown, a, f1)), tail, head)
  +low = apart.join(ps, Ap.app(ms, pu), 0n, 4n, apart.join(cs, shown, 0n, 4n, cover.low(cs, qs, a, f4), o1), apart.join(ms, pu, 0n, 4n, apart.join(ns, notes, 0n, 4n, cover.low(ns, qs, b, f4), o2), put.low(ss, l, y, s, cover.low(sp, qs, c, f4), o3)))
  (put.fit(ss, l, y, s, fit, fits), (last, are.is(Con{S.Low.words(), Ap.app(ps, Ap.app(ms, pu))}, (low, body))))

def own.low(+shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +y: Rt.Layout, +s: S.Space, e: Ap.Of(ss, l, s), h: Hp.Spots.apart(Ap.app(shown, Ap.app(notes, Spans(ss, y))), 0n, 4n)) -> Hp.Spots.apart(S.Space.spans(y, s), 0n, 4n):
  +all = Spans(ss, y)
  +q = L.snd(Hp.Spots.apart(notes, 0n, 4n), Hp.Spots.apart(all, 0n, 4n), Ap.apart.app(notes, all, 0n, 4n, L.snd(Hp.Spots.apart(shown, 0n, 4n), Hp.Spots.apart(Ap.app(notes, all), 0n, 4n), Ap.apart.app(shown, Ap.app(notes, all), 0n, 4n, h))))
  L.fst(Hp.Spots.apart(S.Space.spans(y, s), 0n, 4n), Unit, Ap.spans.of(ss, y, l, s, [S.Low.words()], e, (q, Unit{})))

# the spans of a lane are free for it
def free.own(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +s: S.Space, +e: Ap.Of(ss, l, s), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss})) -> Free(S.Space.spans(y, s), y, shown, notes, ss, l):
  +are = Ap.places.are(y, m, shown, notes, ss, fine)
  +low = Ap.places.low(y, m, shown, notes, ss, fine)
  +all = Spans(ss, y)
  +sp = S.Space.spans(y, s)
  +r = are.split(shown, Ap.app(notes, all), are.of(Ap.app(shown, Ap.app(notes, all)), are))
  +q = are.split(notes, all, Split.b(shown, Ap.app(notes, all), r))
  +c = Ap.apart.right(shown, notes, all, Split.c(shown, Ap.app(notes, all), r))
  (Ap.apart.sym(shown, sp, Ap.spans.of(ss, y, l, s, shown, e, L.snd(Ap.Apart(shown, notes), Ap.Apart(shown, all), c))),
    (Ap.apart.sym(notes, sp, Ap.spans.of(ss, y, l, s, notes, e, Split.c(notes, all, q))), (less.own(ss, l, y, s, e, Split.b(notes, all, q)), own.low(shown, notes, ss, l, y, s, e, low))))
