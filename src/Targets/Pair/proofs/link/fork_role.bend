# An offer of a role
# ==================
#
# What the law says of an offer (Told.fork) is all that the link needs.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../../Shared/proofs/numop.bend as Q
import ../../partner.bend as Pa
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./gets.bend as Ge
import ./atoms.bend as At
import ./sees.bend as Se
import ./relabel.bend as Rb
import ./fork_look.bend as Fo
import ./fork_said.bend as Fs9
def So(b: Bool) -> Data:
  {b == True{} : Bool}

# The ticket is free
# ------------------

def some.of(+m: Maybe<&2, U32>, +j: U32, h: So(I.is_at(m, j))) -> {m == Some{j} : Maybe<&2, U32>}:
  Se.is.at(m, j, h)

def offer.some(m: Maybe<&2, Pa.Offer>, -under: Maybe<&2, U32>, h: So(Maybe.is_some(&2, Pa.Offer, m)), e: {I.opened(under, m) == None{} : Maybe<&2, Ro.Open>}) -> Empty:
  match m:
    case Some{+o}:
      K.none.some(Ro.Open, Empty, Ro.Open{under, o}, Equal.sym(Maybe<&2, Ro.Open>, Some{Ro.Open{under, o}}, None{}, e))
    case None{}:
      K.ff(Empty, h)

def there.offer(m: Maybe<&2, L.Call>, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +old: W.Spots(y => I.Local(l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, y)), +j: U32, +e: {I.call(l, j) == m : Maybe<&2, L.Call>}, hp: So(Maybe.is_some(&2, L.Call, m)), hr: {I.by(L.Call, Ro.Open, m, (+x) => I.opened(L.Call.under(x), I.offer(d, x))) == None{} : Maybe<&2, Ro.Open>}) -> Empty:
  match m:
    case Some{+y}:
      offer.some(I.offer(d, y), L.Call.under(y), (%At.of.at(l, j, y, z => Maybe.is_some(&2, Pa.Offer, I.offer(d, z)), e) : So(_); Rb.mp(I.c.has(l, j), I.d.offer(l, d, j), Ge.offer(l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, old, L.Who.one{}, j, 0, 0), (%Equal.sym(Maybe<&2, L.Call>, I.call(l, j), Some{y}, e) : So(Maybe.is_some(&2, L.Call, _)); {==}))), hr)
    case None{}:
      K.ff(Empty, hp)

def tick.no(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +old: W.Spots(y => I.Local(l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, y)), +w: L.Who, +t: U32, +j: U32, +hr: {I.role.open(d, l, w, t) == None{} : Maybe<&2, Ro.Open>}) -> So(Bool.not(I.s.open(l, w, t, j))):
  Fs9.no.if(I.s.open(l, w, t, j), +i => there.offer(I.call(l, j), l, d, g, old, j, {==}, Fo.ticket.there(l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, old, w, t, j, some.of(Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, w)), t), j, i)),
    (%some.of(Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, w)), t), j, i) : {I.by(U32, Ro.Open, _, k => I.by(L.Call, Ro.Open, I.call(l, k), (+x) => I.opened(L.Call.under(x), I.offer(d, x)))) == None{} : Maybe<&2, Ro.Open>}; hr)))

type Tn is Data:
  Tn{l: L.Link, d: I.Items(), g: I.Ranks(), w: L.Who, t: U32}

def tn.know(q: Tn) -> Data:
  match q:
    case Tn{+l, +d, +g, w, t}:
      K.P2(W.Spots(y => I.Local(l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, y)), {I.role.open(d, l, w, t) == None{} : Maybe<&2, Ro.Open>})

def tn.goal(q: Tn, +j: U32) -> Data:
  match q:
    case Tn{l, _, _, w, t}:
      So(Bool.not(I.s.open(l, w, t, j)))

def tn.each(+q: Tn, +h: tn.know(q), +j: U32) -> tn.goal(q, j):
  match q h:
    case Tn{+l, +d, +g, +w, +t} Tuple{+old, +e}:
      tick.no(l, d, g, old, w, t, j, e)

def ticks.no(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +old: W.Spots(y => I.Local(l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, y)), +w: L.Who, +t: U32, +e: {I.role.open(d, l, w, t) == None{} : Maybe<&2, Ro.Open>}) -> Ev.Every(j => So(Bool.not(I.s.open(l, w, t, j)))):
  Ev.in(~Tn, ~tn.know, ~tn.goal, ~tn.each, Tn{l, d, g, w, t}, Tuple{old, e})

# The parent
# ----------

def with.at(r: L.Runs, +w: L.Who, h: So(I.is_with(r, w))) -> So(L.Runs.is_at(r, w) || L.Runs.is_stop(r, w)):
  match r:
    case L.Runs.at{+v}:
      Fo.or.false(L.Who.is_same(v, w), h)
    case L.Runs.stop{_}:
      h
    case L.Runs.new{+v}:
      K.ff(So(L.Runs.is_at(L.Runs.new{v}, w) || L.Runs.is_stop(L.Runs.new{v}, w)), h)
    case L.Runs.none{}:
      K.ff(So(L.Runs.is_at(L.Runs.none{}, w) || L.Runs.is_stop(L.Runs.none{}, w)), h)

def pick.with(b: Bool, -o: Maybe<&2, Pa.Offer>, h: So(Maybe.is_some(&2, Pa.Offer, Bool.pick(Maybe<&2, Pa.Offer>, b, o, None{})))) -> So(b):
  match b:
    case True{}:
      {==}
    case False{}:
      h

def work.with(m: Maybe<&2, L.Call>, +w: L.Who, -d: I.Items(), h: So(Maybe.is_some(&2, Pa.Offer, I.by(L.Call, Pa.Offer, m, (+x) => Bool.pick(Maybe<&2, Pa.Offer>, I.is_with(L.Call.runs(x), w), I.offer(d, x), None{}))))) -> So(I.there(L.Call, m, x => L.Runs.is_at(L.Call.runs(x), w)) || I.there(L.Call, m, x => L.Runs.is_stop(L.Call.runs(x), w))):
  match m:
    case Some{+y}:
      with.at(L.Call.runs(y), w, pick.with(I.is_with(L.Call.runs(y), w), I.offer(d, y), h))
    case None{}:
      h

# what the law says of the parent
def Works(+l: L.Link, +d: I.Items(), +w: L.Who, m: Maybe<&2, U32>) -> Data:
  match m:
    case Some{+k}:
      So(Maybe.is_some(&2, Pa.Offer, I.role.work(d, l, w, k)))
    case None{}:
      Unit

type Pw is Data:
  Pw{l: L.Link, d: I.Items(), w: L.Who, under: Maybe<&2, U32>}

def pw.know(q: Pw) -> Data:
  match q:
    case Pw{+l, +d, +w, under}:
      Works(l, d, w, under)

def pw.goal(q: Pw, +j: U32) -> Data:
  match q:
    case Pw{+l, _, +w, under}:
      So(Tt.so(I.is_at(under, j), I.c.at(l, j, w) || I.c.stop(l, j, w)))

def pw.at(b: Bool, +l: L.Link, +d: I.Items(), +w: L.Who, +k: U32, +j: U32, e: {U32.is_eq(k, j) == b : Bool}, h: So(Maybe.is_some(&2, Pa.Offer, I.role.work(d, l, w, k)))) -> So(Tt.so(b, I.c.at(l, j, w) || I.c.stop(l, j, w))):
  match b:
    case True{}:
      %Q.eq.of(k, j, e) : So(I.c.at(l, _, w) || I.c.stop(l, _, w))
      work.with(I.call(l, k), w, d, h)
    case False{}:
      {==}

def pw.if(under: Maybe<&2, U32>, +l: L.Link, +d: I.Items(), +w: L.Who, +j: U32, h: Works(l, d, w, under)) -> So(Tt.so(I.is_at(under, j), I.c.at(l, j, w) || I.c.stop(l, j, w))):
  match under:
    case Some{+k}:
      pw.at(U32.is_eq(k, j), l, d, w, k, j, {==}, h)
    case None{}:
      {==}

def pw.each(+q: Pw, +h: pw.know(q), +j: U32) -> pw.goal(q, j):
  match q:
    case Pw{+l, +d, +w, +under}:
      pw.if(under, l, d, w, j, h)

def ups(+l: L.Link, +d: I.Items(), +w: L.Who, +under: Maybe<&2, U32>, +h: Works(l, d, w, under)) -> Ev.Every(j => So(Tt.so(I.is_at(under, j), I.c.at(l, j, w) || I.c.stop(l, j, w)))):
  Ev.in(~Pw, ~pw.know, ~pw.goal, ~pw.each, Pw{l, d, w, under}, h)

# The root
# --------

def from.out(y: L.Call, -k: U32, -r: U32) -> {I.is_at(L.Call.root_of(y, k), r) == Tt.pick(L.Who.is_same(L.Call.from(y), L.Who.out{}), U32.is_eq(k, r), I.is_at(L.Call.root(y), r)) : Bool}:
  match y:
    case L.Call{_, L.Who.out{}, _, _, _, _, _, _, _, _}:
      {==}
    case L.Call{_, L.Who.one{}, _, _, _, _, _, _, _, _}:
      {==}
    case L.Call{_, L.Who.two{}, _, _, _, _, _, _, _, _}:
      {==}

def root.is(m: Maybe<&2, L.Call>, +k: U32, +r: U32, hp: So(Maybe.is_some(&2, L.Call, m))) -> So(Tt.same(I.is_at(L.Call.root_of(Maybe.default(&2, L.Call, m, L.Call.none()), k), r), Tt.pick(I.there(L.Call, m, x => L.Who.is_same(L.Call.from(x), L.Who.out{})), U32.is_eq(k, r), I.there(L.Call, m, x => I.is_at(L.Call.root(x), r))))):
  match m:
    case Some{+y}:
      At.eqs(I.is_at(L.Call.root_of(y, k), r), Tt.pick(L.Who.is_same(L.Call.from(y), L.Who.out{}), U32.is_eq(k, r), I.is_at(L.Call.root(y), r)), from.out(y, k, r))
    case None{}:
      K.ff(So(Tt.same(I.is_at(L.Call.root_of(L.Call.none(), k), r), False{})), hp)

type Rr3 is Data:
  Rr3{l: L.Link, under: Maybe<&2, U32>, k: U32}

def rr.know(q: Rr3) -> Data:
  match q:
    case Rr3{+l, +under, _}:
      Fs9.Up.has(l, under)

def rr.goal(q: Rr3, +r: U32) -> Data:
  match q:
    case Rr3{+l, +under, +k}:
      So(Tt.so(I.is_at(under, k), Tt.same(I.is_at(L.Under.root(under, l), r), Tt.pick(I.c.from(l, k, L.Who.out{}), U32.is_eq(k, r), I.c.root(l, k, r)))))

def rr.at(b: Bool, +l: L.Link, +i: U32, +k: U32, +r: U32, e: {U32.is_eq(i, k) == b : Bool}, hp: So(I.c.has(l, i))) -> So(Tt.so(b, Tt.same(I.is_at(L.Call.root_of(L.Link.call(l, i), i), r), Tt.pick(I.c.from(l, k, L.Who.out{}), U32.is_eq(k, r), I.c.root(l, k, r))))):
  match b:
    case True{}:
      %Q.eq.of(i, k, e) : So(Tt.same(I.is_at(L.Call.root_of(L.Link.call(l, i), i), r), Tt.pick(I.c.from(l, _, L.Who.out{}), U32.is_eq(_, r), I.c.root(l, _, r))))
      root.is(I.call(l, i), i, r, hp)
    case False{}:
      {==}

def rr.if(under: Maybe<&2, U32>, +l: L.Link, +k: U32, +r: U32, hp: Fs9.Up.has(l, under)) -> So(Tt.so(I.is_at(under, k), Tt.same(I.is_at(L.Under.root(under, l), r), Tt.pick(I.c.from(l, k, L.Who.out{}), U32.is_eq(k, r), I.c.root(l, k, r))))):
  match under:
    case Some{+i}:
      rr.at(U32.is_eq(i, k), l, i, k, r, {==}, Rb.mp(U32.is_eq(i, i), I.c.has(l, i), Ev.out(z => So(Tt.so(I.is_at(Some{i}, z), I.c.has(l, z))), hp, i), At.eq.refl(i)))
    case None{}:
      {==}

def rr.each(+q: Rr3, +h: rr.know(q), +r: U32) -> rr.goal(q, r):
  match q:
    case Rr3{+l, +under, +k}:
      rr.if(under, l, k, r, h)

def rk2.goal(q: Rr3, +k: U32) -> Data:
  match q:
    case Rr3{+l, +under, _}:
      Ev.Every(r => So(Tt.so(I.is_at(under, k), Tt.same(I.is_at(L.Under.root(under, l), r), Tt.pick(I.c.from(l, k, L.Who.out{}), U32.is_eq(k, r), I.c.root(l, k, r))))))

def rk2.each(+q: Rr3, +h: rr.know(q), +k: U32) -> rk2.goal(q, k):
  match q:
    case Rr3{+l, +under, _}:
      Ev.in(~Rr3, ~rr.know, ~rr.goal, ~rr.each, Rr3{l, under, k}, h)

def roots(+l: L.Link, +under: Maybe<&2, U32>, +h: Fs9.Up.has(l, under)) -> Ev.Every(k => Ev.Every(r => So(Tt.so(I.is_at(under, k), Tt.same(I.is_at(L.Under.root(under, l), r), Tt.pick(I.c.from(l, k, L.Who.out{}), U32.is_eq(k, r), I.c.root(l, k, r))))))):
  Ev.in(~Rr3, ~rr.know, ~rk2.goal, ~rk2.each, Rr3{l, under, 0}, h)

# Only a helper has calls of the outside, and parts of them
# ---------------------------------------------------------

def out.root(y: L.Call, -k: U32) -> {Maybe.is_some(&2, U32, L.Call.root_of(y, k)) == (L.Who.is_same(L.Call.from(y), L.Who.out{}) || Maybe.is_some(&2, U32, L.Call.root(y))) : Bool}:
  match y:
    case L.Call{_, L.Who.out{}, _, _, _, _, _, _, _, _}:
      {==}
    case L.Call{_, L.Who.one{}, _, _, _, _, _, _, _, _}:
      {==}
    case L.Call{_, L.Who.two{}, _, _, _, _, _, _, _, _}:
      {==}

def rooted.if(a: Bool, r: Bool, m: Bool, top: So(Tt.so(a, Bool.not(m))), ro: So(Tt.so(Bool.not(a), Tt.same(r, Bool.not(m))))) -> So(Tt.same(a || r, Bool.not(m))):
  match a r m:
    case True{} _ True{}:
      K.ff(So(False{}), top)
    case True{} _ False{}:
      {==}
    case False{} True{} True{}:
      ro
    case False{} True{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} False{} False{}:
      ro
