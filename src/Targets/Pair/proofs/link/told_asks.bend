# What the link knows of a new offer
# ==================================
#
# A right role gives a free ticket, a block that says an offer, and a call that it runs. So the link has a node for it, and a parent that goes on or has to stop.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/taut.bend as Tt
import ../../body.bend as Bo
import ../../partner.bend as Pa
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./gets.bend as Ge
import ./atoms.bend as At
import ./sees.bend as Se
import ./traces.bend as Tc
import ./serve.bend as Sv
import ./told_rank.bend as Rk
import ./told_born.bend as Br

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# The ticket is free
# ------------------

def opened.none(o: Maybe<&2, Pa.Offer>, -p: Maybe<&2, U32>, hs: So(Maybe.is_some(&2, Pa.Offer, o)), h: {I.opened(p, o) == None{} : Maybe<&2, Ro.Open>}) -> So(False{}):
  match o:
    case Some{t}:
      K.none.some(Ro.Open, So(False{}), Ro.Open{p, t}, Equal.sym(Maybe<&2, Ro.Open>, Some{Ro.Open{p, t}}, None{}, h))
    case None{}:
      hs

def offer.none(m: Maybe<&2, L.Call>, +d: I.Items(), -w: L.Who, -t: U32, h1: So(Se.is_of(I.by(L.Call, Tc.Opn, m, Tc.Call.opn), w, t)), h2: So(Tt.so(Maybe.is_some(&2, L.Call, m), I.there(L.Call, m, x => Maybe.is_some(&2, Pa.Offer, I.offer(d, x))))),
  h3: {I.by(L.Call, Ro.Open, m, (+x) => I.opened(L.Call.under(x), I.offer(d, x))) == None{} : Maybe<&2, Ro.Open>}) -> So(False{}):
  match m:
    case Some{+x}:
      opened.none(I.offer(d, x), L.Call.under(x), h2, h3)
    case None{}:
      h1

def tick.at(m: Maybe<&2, U32>, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +old: Se.Fine(l, d, g, x), +w: L.Who, +t: U32, +hm: {Se.tick(l, w, t) == m : Maybe<&2, U32>},
  h: {I.by(U32, Ro.Open, m, c => I.by(L.Call, Ro.Open, I.call(l, c), (+y) => I.opened(L.Call.under(y), I.offer(d, y)))) == None{} : Maybe<&2, Ro.Open>}) -> {m == None{} : Maybe<&2, U32>}:
  match m:
    case Some{+c}:
      K.ff({Some{c} == None{} : Maybe<&2, U32>}, offer.none(I.call(l, c), d, w, t, Se.names(l, d, g, x, old, w, t, c, hm), Ge.offer(l, d, g, x, old, L.Who.one{}, c, 0, 0), h))
    case None{}:
      {==}

type Tik is Data:
  Tik{l: L.Link, w: L.Who, t: U32}

def tik.know(q: Tik) -> Data:
  match q:
    case Tik{l, w, t}:
      {Se.tick(l, w, t) == None{} : Maybe<&2, U32>}

def tik.goal(q: Tik, +j: U32) -> Data:
  match q:
    case Tik{l, w, t}:
      So(Bool.not(I.s.open(l, w, t, j)))

def tik.each(+q: Tik, +h: tik.know(q), +j: U32) -> tik.goal(q, j):
  match q:
    case Tik{+l, +w, +t}:
      %Equal.sym(Maybe<&2, U32>, Se.tick(l, w, t), None{}, h) : So(Bool.not(I.is_at(_, j)))
      {==}

# LAW: no call of w has this ticket
def ticket(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +old: Se.Fine(l, d, g, x), +w: L.Who, +t: U32, h: {I.role.open(d, l, w, t) == None{} : Maybe<&2, Ro.Open>}) -> Ev.Every(j => So(Bool.not(I.s.open(l, w, t, j)))):
  Ev.in(~Tik, ~tik.know, ~tik.goal, ~tik.each, Tik{l, w, t}, tick.at(Se.tick(l, w, t), l, d, g, x, old, w, t, {==}, h))

# Its block
# ---------

def node.at(m: Maybe<&2, U32>, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +old: Se.Fine(l, d, g, x), +w: L.Who, +at: U32, -o: Pa.Offer, +hm: {Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, w)), at) == m : Maybe<&2, U32>},
  h: {Ro.Item.offer(I.by(U32, Bo.Item, m, n => I.item(d, n))) == Some{o} : Maybe<&2, Pa.Offer>}) -> K.P2({Ro.Item.offer(I.item(d, Maybe.default(&2, U32, m, 0))) == Some{o} : Maybe<&2, Pa.Offer>}, So(I.l.node(l, Maybe.default(&2, U32, m, 0)))):
  match m:
    case Some{+n}:
      Tuple{h, (%At.eq.refl(n) : So(Tt.so(_, I.l.node(l, n))); %hm : So(Tt.so(I.is_at(_, n), I.l.node(l, n))); Ge.key_node(l, d, g, x, old, w, at, n, 0))}
    case None{}:
      K.none.some(Pa.Offer, K.P2({Ro.Item.offer(I.item(d, 0)) == Some{o} : Maybe<&2, Pa.Offer>}, So(I.l.node(l, 0))), o, h)

# LAW: the block that says the offer has a node
def node(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +old: Se.Fine(l, d, g, x), +w: L.Who, +at: U32, -o: Pa.Offer, h: {Ro.Item.offer(I.role.sent(d, l, w, at)) == Some{o} : Maybe<&2, Pa.Offer>}) -> K.P2({Ro.Item.offer(I.item(d, L.Link.node(l, w, at))) == Some{o} : Maybe<&2, Pa.Offer>}, So(I.l.node(l, L.Link.node(l, w, at)))):
  node.at(Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, w)), at), l, d, g, x, old, w, at, o, {==}, h)

# Its parent
# ----------

def at.if(b: Bool, -o: Maybe<&2, Pa.Offer>, h: So(Maybe.is_some(&2, Pa.Offer, Bool.pick(Maybe<&2, Pa.Offer>, b, o, None{})))) -> So(b):
  match b:
    case True{}:
      {==}
    case False{}:
      h

def or.false(b: Bool, h: So(b)) -> So(b || False{}):
  match b:
    case True{}:
      {==}
    case False{}:
      h

# w runs it
def with.at(m: Maybe<&2, L.Call>, +d: I.Items(), +w: L.Who, h: So(Maybe.is_some(&2, Pa.Offer, I.by(L.Call, Pa.Offer, m, (+x) => Bool.pick(Maybe<&2, Pa.Offer>, I.is_with(L.Call.runs(x), w), I.offer(d, x), None{}))))) -> So(I.there(L.Call, m, x => L.Runs.is_at(L.Call.runs(x), w)) || I.there(L.Call, m, x => L.Runs.is_stop(L.Call.runs(x), w))):
  match m:
    case Some{L.Call{+n, v, t, u, r, i, L.Runs.at{+z}, a, p, q}}:
      or.false(L.Who.is_same(z, w), at.if(L.Who.is_same(z, w), Ro.Item.offer(I.item(d, n)), h))
    case Some{L.Call{+n, v, t, u, r, i, L.Runs.stop{+z}, a, p, q}}:
      at.if(L.Who.is_same(z, w), Ro.Item.offer(I.item(d, n)), h)
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{_}, _, _, _}}:
      h
    case Some{L.Call{_, _, _, _, _, _, L.Runs.none{}, _, _, _}}:
      h
    case None{}:
      h

def has.at(m: Maybe<&2, L.Call>, -w: L.Who, h: So(I.there(L.Call, m, x => L.Runs.is_at(L.Call.runs(x), w)) || I.there(L.Call, m, x => L.Runs.is_stop(L.Call.runs(x), w)))) -> So(Maybe.is_some(&2, L.Call, m)):
  match m:
    case Some{_}:
      {==}
    case None{}:
      h

# what is said of the parent, when there is one
def Par(+l: L.Link, +w: L.Who, under: Maybe<&2, U32>) -> Data:
  match under:
    case Some{+k}:
      So(I.c.at(l, k, w) || I.c.stop(l, k, w))
    case None{}:
      Unit

def parent(main: Bool, under: Maybe<&2, U32>, +l: L.Link, +d: I.Items(), +w: L.Who, -work: Ro.Table(Pa.Offer), hw: @+k: U32 -> {Ro.Table.get(~Pa.Offer, work, k) == I.role.work(d, l, w, k) : Maybe<&2, Pa.Offer>}, h: So(Ro.Parent.is_ok(main, under, work))) -> K.P2(Par(l, w, under), {Maybe.is_some(&2, U32, under) == Bool.not(main) : Bool}):
  match main under:
    case True{} None{}:
      Tuple{Unit{}, {==}}
    case False{} Some{+k}:
      Tuple{with.at(I.call(l, k), d, w, (%hw(k) : So(Maybe.is_some(&2, Pa.Offer, _)); h)), {==}}
    case True{} Some{+k}:
      K.ff(K.P2(Par(l, w, Some{k}), {True{} == False{} : Bool}), h)
    case False{} None{}:
      K.ff(K.P2(Unit, {False{} == True{} : Bool}), h)

def depth(under: Maybe<&2, U32>, g: I.Ranks()) -> Nat:
  match under:
    case Some{+k}:
      1n+I.rank(g, k)
    case None{}:
      0n

type Un is Data:
  Un{l: L.Link, g: I.Ranks(), c: U32, w: L.Who, under: Maybe<&2, U32>}

def un.know(+q: Un) -> Data:
  match q:
    case Un{+l, _, +c, +w, +under}:
      K.P2(Par(l, w, under), {I.c.has(l, c) == False{} : Bool})

def on(b: Bool, -P: U32 -> Bool, +k: U32, +j: U32, eb: {U32.is_eq(k, j) == b : Bool}, h: So(P(k))) -> So(Tt.so(b, P(j))):
  match b:
    case True{}:
      %Q.eq.of(k, j, eb) : So(P(_))
      h
    case False{}:
      {==}

def runs.goal(q: Un, +j: U32) -> Data:
  match q:
    case Un{+l, _, _, +w, +under}:
      So(Tt.so(I.is_at(under, j), I.c.at(l, j, w) || I.c.stop(l, j, w)))

def runs.at(under: Maybe<&2, U32>, +l: L.Link, +w: L.Who, +j: U32, h: Par(l, w, under)) -> So(Tt.so(I.is_at(under, j), I.c.at(l, j, w) || I.c.stop(l, j, w))):
  match under:
    case Some{+k}:
      on(U32.is_eq(k, j), i => I.c.at(l, i, w) || I.c.stop(l, i, w), k, j, {==}, h)
    case None{}:
      {==}

def runs.each(+q: Un, +h: un.know(q), +j: U32) -> runs.goal(q, j):
  match q h:
    case Un{+l, _, _, +w, +under} Tuple{+a, _}:
      runs.at(under, l, w, j, a)

def has.goal(q: Un, +j: U32) -> Data:
  match q:
    case Un{+l, _, _, _, +under}:
      So(Tt.so(I.is_at(under, j), I.c.has(l, j)))

def has.on(under: Maybe<&2, U32>, +l: L.Link, +w: L.Who, +j: U32, h: Par(l, w, under)) -> So(Tt.so(I.is_at(under, j), I.c.has(l, j))):
  match under:
    case Some{+k}:
      on(U32.is_eq(k, j), i => I.c.has(l, i), k, j, {==}, has.at(I.call(l, k), w, h))
    case None{}:
      {==}

def has.each(+q: Un, +h: un.know(q), +j: U32) -> has.goal(q, j):
  match q h:
    case Un{+l, _, _, +w, +under} Tuple{+a, _}:
      has.on(under, l, w, j, a)

# it is less deep
def less.goal(q: Un, +j: U32) -> Data:
  match q:
    case Un{_, +g, +c, _, +under}:
      So(Tt.so(I.is_at(under, j), I.g.less(Rk.raise(g, c, depth(under, g)), j, c)))

def less.at(under: Maybe<&2, U32>, +l: L.Link, +g: I.Ranks(), +c: U32, +w: L.Who, +j: U32, h: Par(l, w, under), hn: {I.c.has(l, c) == False{} : Bool}) -> So(Tt.so(I.is_at(under, j), I.g.less(Rk.raise(g, c, depth(under, g)), j, c))):
  match under:
    case Some{+k}:
      on(U32.is_eq(k, j), i => I.g.less(Rk.raise(g, c, 1n+I.rank(g, k)), i, c), k, j, {==}, Rk.above(g, c, k, Rk.apart.eq(l, c, k, y => True{}, hn, (%At.has.get(l, k) : So(_); has.at(I.call(l, k), w, h)))))
    case None{}:
      {==}

def less.each(+q: Un, +h: un.know(q), +j: U32) -> less.goal(q, j):
  match q h:
    case Un{+l, +g, +c, +w, +under} Tuple{+a, +b}:
      less.at(under, l, g, c, w, j, a, b)

# Its root
# --------

def root.is(m: Maybe<&2, L.Call>, +k: U32, +r: U32, hs: So(Maybe.is_some(&2, L.Call, m))) -> So(Tt.same(I.is_at(L.Call.root_of(Maybe.default(&2, L.Call, m, L.Call.none()), k), r), Tt.pick(I.there(L.Call, m, x => L.Who.is_same(L.Call.from(x), L.Who.out{})), U32.is_eq(k, r), I.there(L.Call, m, x => I.is_at(L.Call.root(x), r))))):
  match m:
    case Some{L.Call{_, L.Who.out{}, _, _, _, _, _, _, _, _}}:
      At.same.refl(U32.is_eq(k, r))
    case Some{L.Call{_, L.Who.one{}, _, _, +u, _, _, _, _, _}}:
      At.same.refl(I.is_at(u, r))
    case Some{L.Call{_, L.Who.two{}, _, _, +u, _, _, _, _, _}}:
      At.same.refl(I.is_at(u, r))
    case None{}:
      K.ff(So(Tt.same(I.is_at(L.Call.root_of(L.Call.none(), k), r), False{})), hs)

type Rt is Data:
  Rt{l: L.Link, w: L.Who, under: Maybe<&2, U32>, k: U32}

def Root(+l: L.Link, +under: Maybe<&2, U32>, +k: U32, +r: U32) -> Data:
  So(Tt.so(I.is_at(under, k), Tt.same(I.is_at(L.Under.root(under, l), r), Tt.pick(I.c.from(l, k, L.Who.out{}), U32.is_eq(k, r), I.c.root(l, k, r)))))

def root.at(under: Maybe<&2, U32>, +l: L.Link, +w: L.Who, +k: U32, +r: U32, h: Par(l, w, under)) -> Root(l, under, k, r):
  match under:
    case Some{+u}:
      on(U32.is_eq(u, k), i => Tt.same(I.is_at(L.Under.root(Some{u}, l), r), Tt.pick(I.c.from(l, i, L.Who.out{}), U32.is_eq(i, r), I.c.root(l, i, r))), u, k, {==}, root.is(I.call(l, u), u, r, has.at(I.call(l, u), w, h)))
    case None{}:
      {==}

def rt.know(q: Rt) -> Data:
  match q:
    case Rt{+l, +w, +under, _}:
      Par(l, w, under)

def rt.goal(q: Rt, +r: U32) -> Data:
  match q:
    case Rt{+l, _, +under, +k}:
      Root(l, under, k, r)

def rt.each(+q: Rt, +h: rt.know(q), +r: U32) -> rt.goal(q, r):
  match q:
    case Rt{+l, +w, +under, +k}:
      root.at(under, l, w, k, r, h)

def rts.goal(q: Rt, +k: U32) -> Data:
  match q:
    case Rt{+l, _, +under, _}:
      Ev.Every(r => Root(l, under, k, r))

def rts.each(+q: Rt, +h: rt.know(q), +k: U32) -> rts.goal(q, k):
  match q:
    case Rt{+l, +w, +under, _}:
      Ev.in(~Rt, ~rt.know, ~rt.goal, ~rt.each, Rt{l, w, under, k}, h)

# main and its calls have no root
def rooted.is(m: Maybe<&2, L.Call>, -k: U32, b: Bool, -p: Bool, -q: Bool, hs: So(Maybe.is_some(&2, L.Call, m)), ht: So(Tt.so(I.there(L.Call, m, x => L.Who.is_same(L.Call.from(x), L.Who.out{})), Bool.not(b) && (p && q))),
  hr: So(Tt.so(Maybe.is_some(&2, L.Call, m) && Bool.not(I.there(L.Call, m, x => L.Who.is_same(L.Call.from(x), L.Who.out{}))), Tt.same(I.there(L.Call, m, x => Maybe.is_some(&2, U32, L.Call.root(x))), Bool.not(b))))) -> So(Tt.same(Maybe.is_some(&2, U32, L.Call.root_of(Maybe.default(&2, L.Call, m, L.Call.none()), k)), Bool.not(b))):
  match m b:
    case Some{L.Call{_, L.Who.out{}, _, _, _, _, _, _, _, _}} True{}:
      ht
    case Some{L.Call{_, L.Who.out{}, _, _, _, _, _, _, _, _}} False{}:
      {==}
    case Some{L.Call{_, L.Who.one{}, _, _, _, _, _, _, _, _}} _:
      hr
    case Some{L.Call{_, L.Who.two{}, _, _, _, _, _, _, _, _}} _:
      hr
    case None{} +c:
      K.ff(So(Tt.same(Maybe.is_some(&2, U32, L.Call.root_of(L.Call.none(), k)), Bool.not(c))), hs)

def main.yes(a: Bool, -b: Bool, h: {False{} == Bool.not(a && b) : Bool}) -> So(Tt.same(False{}, Bool.not(a))):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def main.root(under: Maybe<&2, U32>, +main: Bool, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +old: Se.Fine(l, d, g, x), +w: L.Who, h: Par(l, w, under), hu: {Maybe.is_some(&2, U32, under) == Bool.not(main) : Bool}, +hm: {main == L.Link.main(l) && L.Who.is_same(w, L.Who.one{}) : Bool}) -> So(Tt.same(Maybe.is_some(&2, U32, L.Under.root(under, l)), Bool.not(L.Link.main(l)))):
  match under:
    case Some{+k}:
      rooted.is(I.call(l, k), k, L.Link.main(l), Bool.not(I.c.is_part(l, k)), Bool.not(I.c.is_rooted(l, k)), has.at(I.call(l, k), w, h), Ge.top(l, d, g, x, old, L.Who.one{}, k, 0, 0), Ge.rooted(l, d, g, x, old, L.Who.one{}, k, 0, 0))
    case None{}:
      main.yes(L.Link.main(l), L.Who.is_same(w, L.Who.one{}), (%hm : {False{} == Bool.not(_) : Bool}; hu))

def over(a: Bool, -b: Bool, h: So(b)) -> So(a || b):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def three(a: Bool, b: Bool, -c: Bool, ha: So(a), hb: So(b), hc: So(c)) -> So(a && (b && c)):
  match a b:
    case True{} True{}:
      hc
    case True{} False{}:
      hb
    case False{} _:
      ha

# LAW: all that the link has to know of the call
def facts(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +c: U32, +ov: Maybe<&2, L.Who>, +di: I.Due, +old: Se.Fine(l, d, g, Rk.X1(ov, di)), +w: L.Who, +t: U32, +at: U32, +under: Maybe<&2, U32>, +main: Bool, +o: Pa.Offer, +hc: {I.c.has(l, c) == False{} : Bool}, hd: So(Bool.not(I.s.dead(l, w))), hw: So(Bool.not(L.Who.is_same(w, L.Who.out{}))), hv: So(I.x.over(Rk.X1(ov, di), w)),
  ht: {I.role.open(d, l, w, t) == None{} : Maybe<&2, Ro.Open>}, hi: {Ro.Item.offer(I.role.sent(d, l, w, at)) == Some{o} : Maybe<&2, Pa.Offer>}, +hp: Par(l, w, under), +hu: {Maybe.is_some(&2, U32, under) == Bool.not(main) : Bool}, +hm: {main == L.Link.main(l) && L.Who.is_same(w, L.Who.one{}) : Bool}) ->
  Br.Facts(l, d, Rk.raise(g, c, depth(under, g)), c, w, t, L.Link.node(l, w, at), under, L.Under.root(under, l), ov, di):
  +n = {L.Link.node(l, w, at) : U32}
  +h = {node(l, d, g, Rk.X1(ov, di), old, w, at, o, hi) : K.P2({Ro.Item.offer(I.item(d, n)) == Some{o} : Maybe<&2, Pa.Offer>}, So(I.l.node(l, n)))}
  +q = {Un{l, g, c, w, under} : Un}
  Tuple{ticket(l, d, g, Rk.X1(ov, di), old, w, t, ht), Tuple{hd, Tuple{(%Equal.sym(Maybe<&2, Pa.Offer>, Ro.Item.offer(I.item(d, n)), Some{o}, K.p2.fst({Ro.Item.offer(I.item(d, n)) == Some{o} : Maybe<&2, Pa.Offer>}, So(I.l.node(l, n)), h)) : So(Maybe.is_some(&2, Pa.Offer, _)); {==}),
    Tuple{K.p2.snd({Ro.Item.offer(I.item(d, n)) == Some{o} : Maybe<&2, Pa.Offer>}, So(I.l.node(l, n)), h), Tuple{over(I.s.runs(l, w), I.x.over(Rk.X1(ov, di), w), hv),
      Tuple{Ev.in(~Un, ~un.know, ~runs.goal, ~runs.each, q, Tuple{hp, hc}), Tuple{Ev.in(~Un, ~un.know, ~less.goal, ~less.each, q, Tuple{hp, hc}),
        Tuple{three(Bool.not(L.Who.is_same(w, L.Who.out{})), Tt.same(Maybe.is_some(&2, U32, L.Under.root(under, l)), Bool.not(L.Link.main(l))), Tt.same(Maybe.is_some(&2, U32, under), Bool.not(L.Link.main(l) && L.Who.is_same(w, L.Who.one{}))), hw, main.root(under, main, l, d, g, Rk.X1(ov, di), old, w, hp, hu, hm),
              (%hm : So(Tt.same(Maybe.is_some(&2, U32, under), Bool.not(_))); %Equal.sym(Bool, Maybe.is_some(&2, U32, under), Bool.not(main), hu) : So(Tt.same(_, Bool.not(main))); At.same.refl(Bool.not(main)))),
          Ev.in(~Rt, ~rt.know, ~rts.goal, ~rts.each, Rt{l, w, under, 0}, hp)}}}}}}}}
