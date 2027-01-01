# The call that the outside gets
# ==============================
#
# It is a part of an open call of the outside, or main offers it. So the outside can count on the ticket that comes with it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./keys.bend as Ks
import ./atoms.bend as At
import ./edits.bend as Ed
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./stops.bend as St
import ./free.bend as Fr
import ./rows.bend as R
import ./roots2.bend as Rr
import ./begins_out.bend as Bx
import ./starts.bend as Os

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# the side of a row is the outside here
def outside(+f: R.Fix) -> R.Fix:
  R.Fix{R.Fix.r(f), R.Fix.main(f), R.Fix.t(f), R.Fix.l0(f), L.Who.out{}, R.Fix.d(f), R.Fix.g(f), R.Fix.h(f), R.Fix.a(f), R.Fix.ns(f), R.Fix.names(f), R.Fix.b(f)}

# Its root is open
# ----------------

def three.no(o: Bool, -b: Bool, h: {o == False{} : Bool}, g: So(o && b)) -> {False{} == True{} : Bool}:
  match o:
    case True{}:
      K.ft({False{} == True{} : Bool}, h)
    case False{}:
      g

# no root without a call that it is a part of
def top.no(+o: Bool, +s: Bool, +r: Bool, +fo: Bool, +u: Bool, +g: Bool, +h: So(o && (s && r)), +a: So(Tt.so(o && (s && r), fo || u)), +b: So(Tt.so(fo, Bool.not(r))), +e: So(Bool.not(u))) -> So(g):
  Tt.by(6n, [Tt.F.and{Tt.F.v{0n}, Tt.F.and{Tt.F.v{1n}, Tt.F.v{2n}}}, Tt.F.so{Tt.F.and{Tt.F.v{0n}, Tt.F.and{Tt.F.v{1n}, Tt.F.v{2n}}}, Tt.F.or{Tt.F.v{3n}, Tt.F.v{4n}}}, Tt.F.so{Tt.F.v{3n}, Tt.F.not{Tt.F.v{2n}}}, Tt.F.not{Tt.F.v{4n}}], Tt.F.v{5n}, [o, s, r, fo, u, g], Tuple{h, Tuple{a, Tuple{b, Tuple{e, Unit{}}}}}, Unit{}, {==})

def up.of(+o: Bool, +s: Bool, +r: Bool, +e: Bool, +g: Bool, +o2: Bool, +s2: Bool, +r2: Bool, +w: Bool, +h: So(o && (s && r)), +a: So(Tt.so(o && (s && (r && True{})), (e && g) || (o2 && (s2 && (r2 && w))))), +ih: So(Tt.so(w && (o2 && (s2 && r2)), g))) -> So(g):
  Tt.by(9n, [Tt.F.and{Tt.F.v{0n}, Tt.F.and{Tt.F.v{1n}, Tt.F.v{2n}}}, Tt.F.so{Tt.F.and{Tt.F.v{0n}, Tt.F.and{Tt.F.v{1n}, Tt.F.and{Tt.F.v{2n}, Tt.F.t{}}}}, Tt.F.or{Tt.F.and{Tt.F.v{3n}, Tt.F.v{4n}}, Tt.F.and{Tt.F.v{5n}, Tt.F.and{Tt.F.v{6n}, Tt.F.and{Tt.F.v{7n}, Tt.F.v{8n}}}}}},
    Tt.F.so{Tt.F.and{Tt.F.v{8n}, Tt.F.and{Tt.F.v{5n}, Tt.F.and{Tt.F.v{6n}, Tt.F.v{7n}}}}, Tt.F.v{4n}}], Tt.F.v{4n}, [o, s, r, e, g, o2, s2, r2, w], Tuple{h, Tuple{a, Tuple{ih, Unit{}}}}, Unit{}, {==})

def when(a: Bool, b: Bool, -x: Bool, f: So(a) -> So(b) -> So(x)) -> So(Tt.so(a && b, x)):
  match a b:
    case True{} True{}:
      f({==})({==})
    case True{} False{}:
      {==}
    case False{} _:
      {==}

def none.no(m: Maybe<&2, L.Call>, -b: Bool, e: {m == None{} : Maybe<&2, L.Call>}, h: So(I.there(L.Call, m, x => L.Call.is_open(x)) && b)) -> {False{} == True{} : Bool}:
  match m:
    case None{}:
      h
    case Some{+x}:
      K.none.some(L.Call, {False{} == True{} : Bool}, x, Equal.sym(Maybe<&2, L.Call>, Some{x}, None{}, e))

# n: more than the depth of i
def climb(n: Nat, m: Maybe<&2, L.Call>, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +ov: Maybe<&2, L.Who>, +di: I.Due, +e: U32, +old: W.Spots(y => I.Local(l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, ov, di}, y)), +i: U32, +h: {I.call(l, i) == m : Maybe<&2, L.Call>}, hn: {Nat.is_lt(I.rank(g, i), n) == True{} : Bool}, +hi: So(I.c.open(l, i) && (I.c.silent(l, i) && I.c.root(l, i, e)))) -> So(I.c.open(l, e) && I.c.from(l, e, L.Who.out{})):
  match n m:
    case 0n _:
      K.lt.zero(So(I.c.open(l, e) && I.c.from(l, e, L.Who.out{})), I.rank(g, i), hn)
    case 1n+_ None{}:
      K.ff(So(I.c.open(l, e) && I.c.from(l, e, L.Who.out{})), none.no(I.call(l, i), I.c.silent(l, i) && I.c.root(l, i, e), h, hi))
    case 1n+_ Some{L.Call{+node, +w1, +j, None{}, +root, +is_open, +runs, +ans, +parts, +away}}:
      top.no(I.c.open(l, i), I.c.silent(l, i), I.c.root(l, i, e), I.c.from(l, i, L.Who.out{}), I.c.is_part(l, i), I.c.open(l, e) && I.c.from(l, e, L.Who.out{}), hi,
        Rr.roots2.part(l, d, g, e, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, ov, di, old, L.Who.one{}, i, 0, 0), Rr.roots2.none(l, d, g, e, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, ov, di, old, L.Who.one{}, i, 0, 0),
        (%Equal.sym(Bool, I.c.is_part(l, i), False{}, At.of.at(l, i, L.Call{node, w1, j, None{}, root, is_open, runs, ans, parts, away}, y => Maybe.is_some(&2, U32, L.Call.under(y)), h)) : So(Bool.not(_)); {==}))
    case 1n+(+n1) Some{L.Call{+node, +w1, +j, Some{+k}, +root, +is_open, +runs, +ans, +parts, +away}}:
      up.of(I.c.open(l, i), I.c.silent(l, i), I.c.root(l, i, e), U32.is_eq(k, e), I.c.open(l, e) && I.c.from(l, e, L.Who.out{}), I.c.open(l, k), I.c.silent(l, k), I.c.root(l, k, e), I.g.less(g, k, i), hi,
        (%Fr.at.is(l, i, L.Call{node, w1, j, Some{k}, root, is_open, runs, ans, parts, away}, y => I.is_at(L.Call.under(y), k), True{}, h, At.eq.refl(k)) :
            So(Tt.so(I.c.open(l, i) && (I.c.silent(l, i) && (I.c.root(l, i, e) && _)), (U32.is_eq(k, e) && (I.c.open(l, e) && I.c.from(l, e, L.Who.out{}))) || (I.c.open(l, k) && (I.c.silent(l, k) && (I.c.root(l, k, e) && I.g.less(g, k, i))))));
          Rr.roots2.up(l, d, g, e, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, ov, di, old, L.Who.one{}, i, k, 0)),
        when(I.g.less(g, k, i), I.c.open(l, k) && (I.c.silent(l, k) && I.c.root(l, k, e)), I.c.open(l, e) && I.c.from(l, e, L.Who.out{}),
          a => b => climb(n1, I.call(l, k), l, d, g, ov, di, e, old, k, {==}, K.lt.le.lt(I.rank(g, k), I.rank(g, i), n1, a, K.lt.le(I.rank(g, i), 1n+n1, hn)), b)))

type Up is Data:
  Up{l: L.Link, d: I.Items(), g: I.Ranks(), ov: Maybe<&2, L.Who>, di: I.Due, c: U32, root: Maybe<&2, U32>}

def up.know(q: Up) -> Data:
  match q:
    case Up{+l, +d, +g, +ov, +di, +c, +root}:
      K.P2(W.Spots(y => I.Local(l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, ov, di}, y)), K.P2(So(I.c.open(l, c) && I.c.silent(l, c)), {I.by(L.Call, U32, I.call(l, c), x => L.Call.root(x)) == root : Maybe<&2, U32>}))

def up.goal(q: Up, +i: U32) -> Data:
  match q:
    case Up{+l, _, _, _, _, _, +root}:
      {Tt.so(I.is_at(root, i), I.c.open(l, i) && I.c.from(l, i, L.Who.out{})) == True{} : Bool}

def and.three(a: Bool, b: Bool, -r: Bool, h: So(a && b), g: So(r)) -> So(a && (b && r)):
  match a b:
    case True{} True{}:
      g
    case True{} False{}:
      K.ff(So(False{}), h)
    case False{} _:
      h

def root.see(m: Maybe<&2, L.Call>, +i: U32) -> {I.there(L.Call, m, x => I.is_at(L.Call.root(x), i)) == I.is_at(I.by(L.Call, U32, m, x => L.Call.root(x)), i) : Bool}:
  match m:
    case None{}:
      {==}
    case Some{L.Call{_, _, _, _, _, _, _, _, _, _}}:
      {==}

def if.so(a: Bool, -b: Bool, f: So(a) -> So(b)) -> So(Tt.so(a, b)):
  match a:
    case True{}:
      f({==})
    case False{}:
      {==}

def up.each(+q: Up, +h: up.know(q), +i: U32) -> up.goal(q, i):
  match q h:
    case Up{+l, +d, +g, +ov, +di, +c, +root} Tuple{+old, Tuple{+ho, +hr}}:
      if.so(I.is_at(root, i), I.c.open(l, i) && I.c.from(l, i, L.Who.out{}), a => climb(1n+I.rank(g, c), I.call(l, c), l, d, g, ov, di, i, old, c, {==}, K.lt.next(I.rank(g, c)),
        and.three(I.c.open(l, c), I.c.silent(l, c), I.c.root(l, c, i), ho, Equal.trans(Bool, I.c.root(l, c, i), I.is_at(I.by(L.Call, U32, I.call(l, c), x => L.Call.root(x)), i), True{}, root.see(I.call(l, c), i), (%Equal.sym(Maybe<&2, U32>, I.by(L.Call, U32, I.call(l, c), x => L.Call.root(x)), root, hr) : So(I.is_at(_, i)); a)))))

# LAW: the root of a call that is needed is an open call of the outside
def rooted(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +ov: Maybe<&2, L.Who>, +di: I.Due, +c: U32, +root: Maybe<&2, U32>, +old: W.Spots(y => I.Local(l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, ov, di}, y)), +ho: So(I.c.open(l, c) && I.c.silent(l, c)), +hr: {I.by(L.Call, U32, I.call(l, c), x => L.Call.root(x)) == root : Maybe<&2, U32>}) -> Ev.Every(j => {Tt.so(I.is_at(root, j), I.c.open(l, j) && I.c.from(l, j, L.Who.out{})) == True{} : Bool}):
  Ev.in(~Up, ~up.know, ~up.goal, ~up.each, Up{l, d, g, ov, di, c, root}, Tuple{old, Tuple{ho, hr}})

# The other tables
# ----------------

def fits.away(+parts: L.Marks(), +away: L.Marks(), +c: U32, h: K.P2(Ks.Fit(Unit, parts), Ks.Fit(Unit, away))) -> K.P2(Ks.Fit(Unit, parts), Ks.Fit(Unit, L.Marks.add(away, c))):
  match h:
    case Tuple{a, b}:
      Tuple{a, Ks.fit.add(~Unit, away, c, Unit{}, b)}

def rest.away.at(m: Maybe<&2, L.Call>, +l: L.Link, +k: U32, +c: U32, +h: Re.Held, +p: Nat, +o: Nat, +hm: {I.call(l, k) == m : Maybe<&2, L.Call>}, +r: Rs.Rest(l, h, p, o)) -> Rs.Rest(L.Link.edit.if(Maybe.is_some(&2, L.Call, m), l, k, Ed.sent.f(c, Maybe.default(&2, L.Call, m, L.Call.none()))), h, p, o):
  match m:
    case Some{L.Call{+node, +w, +t, +under, +root, +is_open, +runs, +ans, +parts, +away}}:
      Rs.rest.put(l, h, k, L.Call{node, w, t, under, root, is_open, runs, ans, parts, away}, L.Call{node, w, t, under, root, is_open, runs, ans, parts, L.Marks.add(away, c)}, p, o, p, o, hm, {==},
        fits.away(parts, away, c, Rs.fits.of(l, h, p, o, k, L.Call{node, w, t, under, root, is_open, runs, ans, parts, away}, hm, r)),
        Rs.step.same(W.count(~Unit, parts), I.one_if(is_open && Maybe.is_some(&2, U32, under)), p, o), r)
    case None{}:
      r

def rest.away(+l: L.Link, root: Maybe<&2, U32>, +c: U32, +h: Re.Held, +p: Nat, +o: Nat, +r: Rs.Rest(l, h, p, o)) -> Rs.Rest(L.Link.away(l, L.Who.out{}, root, c), h, p, o):
  match root:
    case Some{+k}:
      rest.away.at(I.call(l, k), l, k, c, h, p, o, {==}, r)
    case None{}:
      r

# LAW: the outside has the call c now
def started(+l: L.Link, +q: St.Mid, +c: U32, +node: U32, +w1: L.Who, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +is_open: Bool, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +zs: L.Us(), +hx: {I.call(l, c) == Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{L.Who.out{}}, ans, parts, away}} : Maybe<&2, L.Call>}, +ho: So(I.c.open(l, c) && I.c.silent(l, c)), +fl: St.Fine(l, Fr.with(q, Nil{}, Nil{}, Nil{}, Nil{}), Nil{}, 0n, 0n), +hb: {St.Mid.bs(q) == Nil{} : L.Us()}) -> St.Fine(Os.started(l, c, node, w1, j, under, root, is_open, ans, parts, away), Fr.with(q, Nil{}, Nil{}, Nil{}, Nil{}), Nil{}, 0n, 0n):
  +old = {Fr.fine.spots(l, Fr.with(q, Nil{}, Nil{}, Nil{}, Nil{}), Nil{}, 0n, 0n, fl) : St.Spots(l, Fr.with(q, Nil{}, Nil{}, Nil{}, Nil{}), Nil{})}
  +r = {Fr.fine.rest(l, Fr.with(q, Nil{}, Nil{}, Nil{}, Nil{}), Nil{}, 0n, 0n, fl) : Rs.Rest(l, St.Mid.h(q), 0n, 0n)}
  Tuple{Bx.begins_out(l, St.Mid.d(q), St.Mid.g(q), c, node, w1, j, under, root, is_open, ans, parts, away, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q), hx, old, rooted(l, St.Mid.d(q), St.Mid.g(q), St.Mid.ov(q), St.Mid.di(q), c, root,
      (%hb : W.Spots(y => I.Local(l, St.Mid.d(q), St.Mid.g(q), I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, _, St.Mid.ov(q), St.Mid.di(q)}, y)); old), ho, (%Equal.sym(Maybe<&2, L.Call>, I.call(l, c), Some{L.Call{node, w1, j, under, root, is_open, L.Runs.new{L.Who.out{}}, ans, parts, away}}, hx) : {I.by(L.Call, U32, _, x => L.Call.root(x)) == root : Maybe<&2, U32>}; {==}))),
    rest.away(L.Link.put(l, c, L.Call{node, w1, j, under, root, is_open, L.Runs.at{L.Who.out{}}, ans, parts, away}), root, c, St.Mid.h(q), 0n, 0n,
      Rs.rest.put(l, St.Mid.h(q), c, L.Call{node, w1, j, under, root, is_open, L.Runs.new{L.Who.out{}}, ans, parts, away}, L.Call{node, w1, j, under, root, is_open, L.Runs.at{L.Who.out{}}, ans, parts, away}, 0n, 0n, 0n, 0n, hx, {==}, Rs.fits.of(l, St.Mid.h(q), 0n, 0n, c, L.Call{node, w1, j, under, root, is_open, L.Runs.new{L.Who.out{}}, ans, parts, away}, hx, r), Rs.step.same(W.count(~Unit, parts), I.one_if(is_open && Maybe.is_some(&2, U32, under)), 0n, 0n), r))}
