# The marks when a call comes, and when a role ends
# =================================================

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/tree.bend as Tp
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./every.bend as Ev
import ./atoms.bend as At
import ./keys.bend as Ks
import ./supply.bend as Su
import ./marks.bend as Ma
import ./marks_ops.bend as Mo
import ./marks_end.bend as Me
import ./marks_new.bend as Mn

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# a call c of u that waits for somebody to take it, and the marks of v
def Fresh(+v: L.Who, +u: L.Who, +l: L.Link, +c: U32) -> Data:
  K.P2(Ma.Marks(v, l), So(Ma.lives(u, L.Link.calls(l), c)))

def fresh.marks(-v: L.Who, -u: L.Who, -l: L.Link, -c: U32, h: Fresh(v, u, l, c)) -> Ma.Marks(v, l):
  match h:
    case Tuple{a, _}:
      a

# a side that keeps its marks
def fresh.set(+v: L.Who, +u: L.Who, +l: L.Link, +c: U32, +w: L.Who, +s: L.Side, h: Fresh(v, u, l, c), e: {L.Side.near(s) == L.Side.near(L.Link.side(l, w)) : L.Marks()}) -> Fresh(v, u, L.Link.set(l, w, s), c):
  match h:
    case Tuple{a, b}:
      Tuple{Mn.set(v, l, w, s, a, e), (%Equal.sym(Ma.Calls(), L.Link.calls(L.Link.set(l, w, s)), L.Link.calls(l), At.set.calls(l, w, s)) : So(Ma.lives(u, _, c)); b)}

def keep.pick(b: Bool, -x: Bool, -y: Bool, h: So(y), g: {b == True{} : Bool} -> So(x)) -> So(Tt.pick(b, x, y)):
  match b:
    case True{}:
      g({==})
    case False{}:
      h

# another call in the place of d that lives as the old one did
def fresh.put(+v: L.Who, +u: L.Who, +l: L.Link, +c: U32, +d: U32, +y: L.Call, h: Fresh(v, u, l, c), +e: {Ma.live(v, L.Link.call(l, d)) == Ma.live(v, y) : Bool}, +f: {Ma.live(u, L.Link.call(l, d)) == Ma.live(u, y) : Bool}) -> Fresh(v, u, L.Link.put(l, d, y), c):
  match h:
    case Tuple{+a, +b}:
      Tuple{Mo.right(v, l, L.Link.put(l, d, y), Mo.put(v, l, d, y, a, e)), (%Equal.sym(Ma.Calls(), L.Link.calls(L.Link.put(l, d, y)), Tr.Tree.add(~L.Call, L.Link.calls(l), d, y), At.put.calls(l, d, y)) : So(Ma.lives(u, _, c));
        %Equal.sym(Bool, Ma.lives(u, Tr.Tree.add(~L.Call, L.Link.calls(l), d, y), c), Tt.pick(U32.is_eq(d, c), Ma.live(u, y), Ma.lives(u, L.Link.calls(l), c)), Ma.lives.add(u, L.Link.calls(l), d, y, c)) : So(_);
        keep.pick(U32.is_eq(d, c), Ma.live(u, y), Ma.lives(u, L.Link.calls(l), c), b, q => (%f : So(_); Tt.so.get(Ma.lives(u, L.Link.calls(l), d), Ma.live(u, L.Link.call(l, d)), (%Equal.sym(U32, d, c, Q.eq.of(d, c, q)) : So(Ma.lives(u, L.Link.calls(l), _)); b), Mo.there(I.call(l, d), u)))))}

def fresh.edit(b: Bool, +v: L.Who, +u: L.Who, +l: L.Link, +c: U32, +d: U32, +y: L.Call, h: Fresh(v, u, l, c), +e: {Ma.live(v, L.Link.call(l, d)) == Ma.live(v, y) : Bool}, +f: {Ma.live(u, L.Link.call(l, d)) == Ma.live(u, y) : Bool}) -> Fresh(v, u, L.Link.edit.if(b, l, d, y), c):
  match b:
    case True{}:
      fresh.put(v, u, l, c, d, y, h, e, f)
    case False{}:
      h

# A mark
# ------

def mark.near(l: L.Link, w: L.Who, +c: U32) -> {Ma.near(L.Link.set(l, w, L.Side.with_near(L.Link.side(l, w), L.Marks.add(L.Side.near(L.Link.side(l, w)), c))), w) == L.Marks.add(Ma.near(l, w), c) : L.Marks()}:
  match l w:
    case L.Link{_, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _} L.Who.out{}:
      {==}

def mark.other(l: L.Link, w: L.Who, -x: L.Marks(), v: L.Who, h: {L.Who.is_same(w, v) == False{} : Bool}) -> {Ma.near(L.Link.set(l, w, L.Side.with_near(L.Link.side(l, w), x)), v) == Ma.near(l, v) : L.Marks()}:
  match l w v:
    case L.Link{+m0, +c0, +s0, +n0, +sh, +cs, +x1, +x2, +x3, +pl, +q, +qs, +lo, +go} L.Who.one{} L.Who.one{}:
      K.ft({Ma.near(L.Link.set(L.Link{m0, c0, s0, n0, sh, cs, x1, x2, x3, pl, q, qs, lo, go}, L.Who.one{}, L.Side.with_near(L.Link.side(L.Link{m0, c0, s0, n0, sh, cs, x1, x2, x3, pl, q, qs, lo, go}, L.Who.one{}), x)), L.Who.one{}) == Ma.near(L.Link{m0, c0, s0, n0, sh, cs, x1, x2, x3, pl, q, qs, lo, go}, L.Who.one{}) : L.Marks()}, h)
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{} L.Who.out{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{} L.Who.one{}:
      {==}
    case L.Link{+m0, +c0, +s0, +n0, +sh, +cs, +x1, +x2, +x3, +pl, +q, +qs, +lo, +go} L.Who.two{} L.Who.two{}:
      K.ft({Ma.near(L.Link.set(L.Link{m0, c0, s0, n0, sh, cs, x1, x2, x3, pl, q, qs, lo, go}, L.Who.two{}, L.Side.with_near(L.Link.side(L.Link{m0, c0, s0, n0, sh, cs, x1, x2, x3, pl, q, qs, lo, go}, L.Who.two{}), x)), L.Who.two{}) == Ma.near(L.Link{m0, c0, s0, n0, sh, cs, x1, x2, x3, pl, q, qs, lo, go}, L.Who.two{}) : L.Marks()}, h)
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{} L.Who.out{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{} L.Who.two{}:
      {==}
    case L.Link{+m0, +c0, +s0, +n0, +sh, +cs, +x1, +x2, +x3, +pl, +q, +qs, +lo, +go} L.Who.out{} L.Who.out{}:
      K.ft({Ma.near(L.Link.set(L.Link{m0, c0, s0, n0, sh, cs, x1, x2, x3, pl, q, qs, lo, go}, L.Who.out{}, L.Side.with_near(L.Link.side(L.Link{m0, c0, s0, n0, sh, cs, x1, x2, x3, pl, q, qs, lo, go}, L.Who.out{}), x)), L.Who.out{}) == Ma.near(L.Link{m0, c0, s0, n0, sh, cs, x1, x2, x3, pl, q, qs, lo, go}, L.Who.out{}) : L.Marks()}, h)

def on(+v: L.Who, u: L.Who, +l: L.Link, +c: U32, q: {u == v : L.Who}, +a: Ma.Marks(v, l), f: So(Ma.lives(u, L.Link.calls(l), c))) -> K.P2(Ma.Table(v, L.Link.calls(l), Ma.near(L.Link.set(l, u, L.Side.with_near(L.Link.side(l, u), L.Marks.add(L.Side.near(L.Link.side(l, u)), c))), v)), Ks.Fit(Unit, Ma.near(L.Link.set(l, u, L.Side.with_near(L.Link.side(l, u), L.Marks.add(L.Side.near(L.Link.side(l, u)), c))), v))):
  +p = {q : {u == v : L.Who}}
  +g = {(%p : So(Ma.lives(_, L.Link.calls(l), c)); f) : So(Ma.lives(v, L.Link.calls(l), c))}
  %Equal.sym(L.Who, u, v, p) : K.P2(Ma.Table(v, L.Link.calls(l), Ma.near(L.Link.set(l, _, L.Side.with_near(L.Link.side(l, _), L.Marks.add(L.Side.near(L.Link.side(l, _)), c))), v)), Ks.Fit(Unit, Ma.near(L.Link.set(l, _, L.Side.with_near(L.Link.side(l, _), L.Marks.add(L.Side.near(L.Link.side(l, _)), c))), v)))
  %Equal.sym(L.Marks(), Ma.near(L.Link.set(l, v, L.Side.with_near(L.Link.side(l, v), L.Marks.add(L.Side.near(L.Link.side(l, v)), c))), v), L.Marks.add(Ma.near(l, v), c), mark.near(l, v, c)) : K.P2(Ma.Table(v, L.Link.calls(l), _), Ks.Fit(Unit, _))
  Tuple{Ma.table.mark(v, L.Link.calls(l), Ma.near(l, v), c, Ma.table(v, l, a), g), Ks.fit.add(~Unit, Ma.near(l, v), c, Unit{}, Ma.fit(v, l, a))}

# the call c of u gets a mark there
def marked(b: Bool, +v: L.Who, +u: L.Who, +l: L.Link, +c: U32, h: Fresh(v, u, l, c), +e: {L.Who.is_same(u, v) == b : Bool}) -> Fresh(v, u, L.Link.set(l, u, L.Side.with_near(L.Link.side(l, u), L.Marks.add(L.Side.near(L.Link.side(l, u)), c))), c):
  match b h:
    case True{} Tuple{+a, +f}:
      +s = {L.Side.with_near(L.Link.side(l, u), L.Marks.add(L.Side.near(L.Link.side(l, u)), c)) : L.Side}
      +m = {L.Link.set(l, u, s) : L.Link}
      +ec = {At.set.calls(l, u, s) : {L.Link.calls(m) == L.Link.calls(l) : Ma.Calls()}}
      +q = {Mo.who.eq(u, v, e) : {u == v : L.Who}}
      Tuple{(%Equal.sym(Ma.Calls(), L.Link.calls(m), L.Link.calls(l), ec) : K.P2(Ma.Table(v, _, Ma.near(m, v)), Ks.Fit(Unit, Ma.near(m, v))); on(v, u, l, c, q, a, f)), (%Equal.sym(Ma.Calls(), L.Link.calls(m), L.Link.calls(l), ec) : So(Ma.lives(u, _, c)); f)}
    case False{} Tuple{a, f}:
      +s = {L.Side.with_near(L.Link.side(l, u), L.Marks.add(L.Side.near(L.Link.side(l, u)), c)) : L.Side}
      +m = {L.Link.set(l, u, s) : L.Link}
      +ec = {At.set.calls(l, u, s) : {L.Link.calls(m) == L.Link.calls(l) : Ma.Calls()}}
      Tuple{Mn.by(v, l, m, a, Tuple{ec, mark.other(l, u, L.Marks.add(L.Side.near(L.Link.side(l, u)), c), v, e)}), (%Equal.sym(Ma.Calls(), L.Link.calls(m), L.Link.calls(l), ec) : So(Ma.lives(u, _, c)); f)}

def nears(b: Bool, +v: L.Who, +u: L.Who, +l: L.Link, +c: U32, h: Fresh(v, u, l, c)) -> Fresh(v, u, L.Link.nears(b, l, u, c), c):
  match b:
    case True{}:
      marked(L.Who.is_same(u, v), v, u, l, c, h, {==})
    case False{}:
      h

# Who gets it
# -----------

def send(b: Bool, +v: L.Who, +u: L.Who, +l: L.Link, +c: U32, +w: L.Who, -other: L.Link -> L.Link, +h: Fresh(v, u, l, c), ih: Ma.Marks(v, other(l))) -> Ma.Marks(v, L.Link.send(b, l, c, w, other)):
  match b:
    case True{}:
      +x = L.Link.call(l, c)
      +m = {L.Link.edit(l, c, y => L.Call.with_runs(y, L.Runs.new{w})) : L.Link}
      +s = {L.Side.add_work(L.Link.side(m, w), c) : L.Side}
      +n = {L.Link.set(m, w, s) : L.Link}
      Mo.right(v, n, L.Link.push(n, w, False{}, L.What.submit{}, c), Mo.push(v, n, w, False{}, L.What.submit{}, c, Mn.set(v, m, w, s, Mo.right(v, l, m, Mo.edit.if(L.Dict.has(~L.Call, L.Link.calls(l), c), v, l, c, L.Call.with_runs(x, L.Runs.new{w}), fresh.marks(v, u, l, c, h), Mo.runs.live(x, L.Runs.new{w}, v))), Mo.work.near(L.Link.side(m, w), c))))
    case False{}:
      ih

def no(+v: L.Who, +l: L.Link, +c: U32, h: Ma.Marks(v, l)) -> Ma.Marks(v, L.Link.no(l, c)):
  Me.answer(v, l, c, L.Answer.local{}, h)

def placed.same(l: L.Link, v: L.Who, -c: U32, -u: L.Who, -x: List<&2, L.Who>, h: Fresh(v, u, l, c)) -> Fresh(v, u, L.Link.with_places(l, x), c):
  match l v:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      h
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      h
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      h

# the places of a link, and the link without the first one
def takes(l: L.Link, next: L.Who -> L.Link -> L.Link, none: L.Link -> L.Link, -P: L.Link -> Data, -Q: L.Link -> Data, h: Q(l), g: @+x: List<&2, L.Who> -> Q(l) -> Q(L.Link.with_places(l, x)), a: @+w: L.Who -> @+m: L.Link -> Q(m) -> P(next(w)(m)), b: Q(l) -> P(none(l))) -> P(L.Place.take(l, next, none)):
  match l:
    case L.Link{+m0, +c0, +s0, +n0, +sh, +cs, +x1, +x2, +x3, Con{+w, +r}, +q, +qs, +lo, +go}:
      a(w)(L.Link{m0, c0, s0, n0, sh, cs, x1, x2, x3, r, q, qs, lo, go})(g(r)(h))
    case L.Link{_, _, _, _, _, _, _, _, _, Nil{}, _, _, _, _}:
      b(h)

def offered(+v: L.Who, +u: L.Who, +m: L.Link, +c: U32, +w: L.Who, +b: Bool, +h: Fresh(v, u, L.Link.nears(L.Link.can(m, w, c), m, u, c), c)) -> Ma.Marks(v, L.Link.send(b, L.Link.nears(L.Link.can(m, w, c), m, u, c), c, w, k => L.Link.no(k, c))):
  +n = {L.Link.nears(L.Link.can(m, w, c), m, u, c) : L.Link}
  send(b, v, u, n, c, w, k => L.Link.no(k, c), h, no(v, n, c, fresh.marks(v, u, n, c, h)))

def offer(b: Bool, +v: L.Who, +u: L.Who, +l: L.Link, +c: U32, +h: Fresh(v, u, l, c)) -> Ma.Marks(v, L.Link.offer(b, l, c, u)):
  match b:
    case False{}:
      no(v, l, c, fresh.marks(v, u, l, c, h))
    case True{}:
      takes(l, (+w) => (+m) => L.Link.send(Bool.not(L.Who.is_same(u, w)) && (L.Who.is_same(w, L.Who.out{}) || L.Link.can(m, w, c)), L.Link.nears(L.Link.can(m, w, c), m, u, c), c, w, k => L.Link.no(k, c)), m => L.Link.no(m, c), m => Ma.Marks(v, m), m => Fresh(v, u, m, c), h,
        +x => i => placed.same(l, v, c, u, x, i),
        +w => +m => i => offered(v, u, m, c, w, Bool.not(L.Who.is_same(u, w)) && (L.Who.is_same(w, L.Who.out{}) || L.Link.can(m, w, c)), nears(L.Link.can(m, w, c), v, u, m, c, i)),
        i => no(v, l, c, fresh.marks(v, u, l, c, i)))

# A new call
# ----------

def has.of(m: Maybe<&2, L.Call>, -p: L.Call -> Bool, h: {Maybe.is_some(&2, L.Call, m) == False{} : Bool}) -> {I.there(L.Call, m, p) == False{} : Bool}:
  match m:
    case Some{+x}:
      K.ft({p(x) == False{} : Bool}, h)
    case None{}:
      {==}

def no.so(a: Bool, -b: Bool, -c: Bool, h: So(Tt.so(a, b)), e: {b == False{} : Bool}) -> So(Tt.so(a, c)):
  match a:
    case True{}:
      K.ff(So(c), (%e : So(_); h))
    case False{}:
      {==}

def Named.link(n: L.Named) -> L.Link:
  match n:
    case L.Named{l, _}:
      l

def Named.c(n: L.Named) -> U32:
  match n:
    case L.Named{_, c}:
      c

# the number of the next call
def number(l: L.Link) -> U32:
  L.Supply.next(L.Link.names(l))

def added(l: L.Link, +x: L.Call, v: L.Who) -> K.P2({Named.c(L.Link.add(l, x)) == number(l) : U32}, K.P2({L.Link.calls(Named.link(L.Link.add(l, x))) == Tr.Tree.add(~L.Call, L.Link.calls(l), number(l), x) : Ma.Calls()}, {Ma.near(Named.link(L.Link.add(l, x)), v) == Ma.near(l, v) : L.Marks()})):
  match l v:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      Tuple{{==}, Tuple{{==}, {==}}}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      Tuple{{==}, Tuple{{==}, {==}}}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      Tuple{{==}, Tuple{{==}, {==}}}

def fresh.new(+v: L.Who, +u: L.Who, +l: L.Link, +x: L.Call, +n: L.Named, +c: U32, +h: Ma.Marks(v, l), +f: {L.Dict.has(~L.Call, L.Link.calls(l), c) == False{} : Bool}, +i: So(Ma.live(u, x)), a: K.P2({L.Link.calls(Named.link(n)) == Tr.Tree.add(~L.Call, L.Link.calls(l), c, x) : Ma.Calls()}, {Ma.near(Named.link(n), v) == Ma.near(l, v) : L.Marks()})) -> Fresh(v, u, Named.link(n), c):
  match a:
    case Tuple{+e, +g}:
      Tuple{(%Equal.sym(Ma.Calls(), L.Link.calls(Named.link(n)), Tr.Tree.add(~L.Call, L.Link.calls(l), c, x), e) : K.P2(Ma.Table(v, _, Ma.near(Named.link(n), v)), Ks.Fit(Unit, Ma.near(Named.link(n), v)));
          %Equal.sym(L.Marks(), Ma.near(Named.link(n), v), Ma.near(l, v), g) : K.P2(Ma.Table(v, Tr.Tree.add(~L.Call, L.Link.calls(l), c, x), _), Ks.Fit(Unit, _));
          Tuple{Ma.table.put(v, L.Link.calls(l), Ma.near(l, v), c, x, Ma.table(v, l, h), no.so(L.Dict.has(~Unit, Ma.near(l, v), c), Ma.lives(v, L.Link.calls(l), c), Ma.live(v, x), Ev.out(k => Ma.At(v, L.Link.calls(l), Ma.near(l, v), k), Ma.table(v, l, h), c), has.of(I.call(l, c), y => Ma.live(v, y), f))), Ma.fit(v, l, h)}),
        (%Equal.sym(Ma.Calls(), L.Link.calls(Named.link(n)), Tr.Tree.add(~L.Call, L.Link.calls(l), c, x), e) : So(Ma.lives(u, _, c));
          %Equal.sym(Bool, Ma.lives(u, Tr.Tree.add(~L.Call, L.Link.calls(l), c, x), c), Tt.pick(U32.is_eq(c, c), Ma.live(u, x), Ma.lives(u, L.Link.calls(l), c)), Ma.lives.add(u, L.Link.calls(l), c, x, c)) : So(_);
          %Equal.sym(Bool, U32.is_eq(c, c), True{}, At.eq.refl(c)) : So(Tt.pick(_, Ma.live(u, x), Ma.lives(u, L.Link.calls(l), c))); i)}

def fresh.at(+v: L.Who, +u: L.Who, +l: L.Link, +x: L.Call, +n: L.Named, +h: Ma.Marks(v, l), +f: {L.Dict.has(~L.Call, L.Link.calls(l), number(l)) == False{} : Bool}, i: So(Ma.live(u, x)), a: K.P2({Named.c(n) == number(l) : U32}, K.P2({L.Link.calls(Named.link(n)) == Tr.Tree.add(~L.Call, L.Link.calls(l), number(l), x) : Ma.Calls()}, {Ma.near(Named.link(n), v) == Ma.near(l, v) : L.Marks()}))) ->
  Fresh(v, u, Named.link(n), Named.c(n)):
  match a:
    case Tuple{e, g}:
      %Equal.sym(U32, Named.c(n), number(l), e) : Fresh(v, u, Named.link(n), _)
      fresh.new(v, u, l, x, n, number(l), h, f, i, g)

def fresh.named(+v: L.Who, +u: L.Who, +l: L.Link, +x: L.Call, h: Ma.Marks(v, l), f: {L.Dict.has(~L.Call, L.Link.calls(l), number(l)) == False{} : Bool}, i: So(Ma.live(u, x))) -> Fresh(v, u, Named.link(L.Link.add(l, x)), Named.c(L.Link.add(l, x))):
  fresh.at(v, u, l, x, L.Link.add(l, x), h, f, i, added(l, x, v))

def part(p: Maybe<&2, U32>, +v: L.Who, +u: L.Who, +l: L.Link, +c: U32, h: Fresh(v, u, l, c)) -> Fresh(v, u, L.Link.part(l, p, c), c):
  match p:
    case Some{+k}:
      +x = L.Link.call(l, k)
      +t = {L.Marks.add(L.Call.parts(x), c) : L.Marks()}
      fresh.edit(L.Dict.has(~L.Call, L.Link.calls(l), k), v, u, l, c, k, L.Call.with_parts(x, t), h, Mo.parts.live(x, t, v), Mo.parts.live(x, t, u))
    case None{}:
      h

def opened(+v: L.Who, +u: L.Who, +l: L.Link, +w: L.Who, +t: U32, +c: U32, h: Fresh(v, u, l, c)) -> Fresh(v, u, L.Link.open(l, w, t, c), c):
  +s = {L.Link.side(l, w) : L.Side}
  +o = {Tr.Tree.add(~U32, L.Side.open(s), t, c) : L.Dict(U32)}
  fresh.set(v, u, l, c, w, L.Side.with_open(s, o), h, Mo.open.near(s, o))

def forked(n: L.Named, +v: L.Who, +w: L.Who, +t: U32, +p: Maybe<&2, U32>, +b: Bool, h: Fresh(v, w, Named.link(n), Named.c(n))) -> Ma.Marks(v, L.Named.fork(n, w, t, p, b)):
  match n:
    case L.Named{+l, +c}:
      offer(b, v, w, L.Link.part(L.Link.open(l, w, t, c), p, c), c, part(p, v, w, L.Link.open(l, w, t, c), c, opened(v, w, l, w, t, c, h)))

def new.lives(w: L.Who, -n: U32, -t: U32, -p: Maybe<&2, U32>, -r: Maybe<&2, U32>) -> So(Ma.live(w, L.Call{n, w, t, p, r, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}})):
  match w:
    case L.Who.one{}:
      {==}
    case L.Who.two{}:
      {==}
    case L.Who.out{}:
      {==}

# the next number is free
def Free(+l: L.Link) -> Data:
  {L.Dict.has(~L.Call, L.Link.calls(l), number(l)) == False{} : Bool}

def use.names(m: Maybe<&2, L.Shape>, l: L.Link, -n: U32) -> {L.Link.names(L.Link.use.of(m, l, n)) == L.Link.names(l) : L.Supply}:
  match m l:
    case Some{_} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}
    case None{} _:
      {==}

def use.calls(m: Maybe<&2, L.Shape>, l: L.Link, -n: U32) -> {L.Link.calls(L.Link.use.of(m, l, n)) == L.Link.calls(l) : Ma.Calls()}:
  match m l:
    case Some{_} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}
    case None{} _:
      {==}

def use.free(+l: L.Link, +n: U32, f: Free(l)) -> Free(L.Link.use(l, n)):
  +m = {Tr.Tree.get(~L.Shape, L.Link.shapes(l), n) : Maybe<&2, L.Shape>}
  %Equal.sym(L.Supply, L.Link.names(L.Link.use.of(m, l, n)), L.Link.names(l), use.names(m, l, n)) : {L.Dict.has(~L.Call, L.Link.calls(L.Link.use(l, n)), L.Supply.next(_)) == False{} : Bool}
  %Equal.sym(Ma.Calls(), L.Link.calls(L.Link.use.of(m, l, n)), L.Link.calls(l), use.calls(m, l, n)) : {L.Dict.has(~L.Call, _, number(l)) == False{} : Bool}
  f

# LAW: an offer of a role
def fork(+v: L.Who, +l: L.Link, +w: L.Who, +p: Maybe<&2, U32>, +t: U32, +at: U32, h: Ma.Marks(v, l), f: Free(l)) -> Ma.Marks(v, L.Link.fork(l, w, p, t, at)):
  +n = {L.Link.node(l, w, at) : U32}
  +x = {L.Call{n, w, t, p, L.Under.root(p, l), True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}} : L.Call}
  forked(L.Link.add(L.Link.use(l, n), x), v, w, t, p, L.Under.is_ok(p, l, w), fresh.named(v, w, L.Link.use(l, n), x, Mn.use(v, l, n, h), use.free(l, n, f), new.lives(w, n, t, p, L.Under.root(p, l))))

# A call of the outside
# ---------------------

def serve(+v: L.Who, +l: L.Link, +c: U32, +w: L.Who, +h: Fresh(v, L.Who.out{}, l, c)) -> Ma.Marks(v, L.Link.serve(c, w, l)):
  +u = {L.Who.out{} : L.Who}
  send(L.Link.can(l, w, c), v, u, l, c, w, (+m) => L.Link.send(L.Link.can(m, L.Who.two{}, c), m, c, L.Who.two{}, (+k) => L.Link.send(L.Link.can(k, L.Who.one{}, c), k, c, L.Who.one{}, j => L.Link.no(j, c))), h,
    send(L.Link.can(l, L.Who.two{}, c), v, u, l, c, L.Who.two{}, (+k) => L.Link.send(L.Link.can(k, L.Who.one{}, c), k, c, L.Who.one{}, j => L.Link.no(j, c)), h,
      send(L.Link.can(l, L.Who.one{}, c), v, u, l, c, L.Who.one{}, j => L.Link.no(j, c), h, no(v, l, c, fresh.marks(v, u, l, c, h)))))

def served(n: L.Named, +v: L.Who, +t: U32, h: Fresh(v, L.Who.out{}, Named.link(n), Named.c(n))) -> Ma.Marks(v, L.Named.serve(n, t)):
  match n:
    case L.Named{+l, +c}:
      takes(L.Link.open(l, L.Who.out{}, t, c), w => m => L.Link.serve(c, w, m), m => L.Link.serve(c, L.Who.two{}, m), m => Ma.Marks(v, m), m => Fresh(v, L.Who.out{}, m, c), opened(v, L.Who.out{}, l, L.Who.out{}, t, c, h),
        +x => i => placed.same(L.Link.open(l, L.Who.out{}, t, c), v, c, L.Who.out{}, x, i), +w => +m => i => serve(v, m, c, w, i), i => serve(v, L.Link.open(l, L.Who.out{}, t, c), c, L.Who.two{}, i))

# LAW
def submit(+v: L.Who, +l: L.Link, +t: U32, +root: U32, h: Ma.Marks(v, l), f: Free(l)) -> Ma.Marks(v, L.Link.submit(l, t, root)):
  +n = {L.Link.node(l, L.Who.out{}, root) : U32}
  +x = {L.Call{n, L.Who.out{}, t, None{}, None{}, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}} : L.Call}
  served(L.Link.add(L.Link.use(l, n), x), v, t, fresh.named(v, L.Who.out{}, L.Link.use(l, n), x, Mn.use(v, l, n, h), use.free(l, n, f), {==}))

# LAW: a note of a role. A new offer needs a free number
def note(n: Ro.Note, +v: L.Who, +w: L.Who, +l: L.Link, +h: Ma.Marks(v, l), f: Free(l)) -> Ma.Marks(v, L.Link.note(n, w, l)):
  match n:
    case Ro.Note.fork{+p, +t, +at}:
      fork(v, l, w, p, t, at, h, f)
    case Ro.Note.ready{+c, +at}:
      Me.ended(v, l, c, L.Answer.value{L.Link.node(l, w, at)}, h)
    case Ro.Note.none{+c}:
      Me.ended(v, l, c, L.Answer.local{}, h)
    case Ro.Note.drop{+t}:
      Mn.drop(L.Link.by_ticket(l, w, t), v, l, h)
