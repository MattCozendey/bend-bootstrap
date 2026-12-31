# A call of the outside ends
# ==========================
#
# Written by mkoutshut.py. With it ends all that the outside has of it: the offers whose parent has its ticket. The roles see nothing of that.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../shared/target.bend as T
import ../../body.bend as Bo
import ../../partner.bend as Pa
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./gets.bend as Ge
import ./atoms.bend as At
import ./opens.bend as Op
import ./traces.bend as Tc
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./stops.bend as St
import ./free.bend as Fr
import ./blocks.bend as Bl
import ./tokens.bend as Tk
import ./talks.bend as Ta
import ./talk_steps.bend as Ts
import ./waits.bend as Wt
import ./ends.bend as En

import ../../../../Shared/proofs/numop.bend as Q
import ./keys.bend as Ks
import ./tables.bend as Tb
import ./over.bend as Ov
import ./sees.bend as Se
import ./talk_rows.bend as Rt

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# What the outside had of the call c
# ----------------------------------

def same.is(a: Bool, b: Bool, h: So(Tt.same(a, b))) -> {a == b : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{} True{}:
      K.ff({False{} == True{} : Bool}, h)

def done.is(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +c: U32, +node: U32, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +k: U32, +hx: {I.call(l, c) == Some{L.Call{node, L.Who.out{}, j, under, root, True{}, runs, ans, parts, away}} : Maybe<&2, L.Call>}, +hf: Ks.Fit(Unit, away), +hl: Se.Fine(l, d, g, x)) -> {I.has(Fr.undone(Tr.Tree.keys(~Unit, away)), k) == Se.is_out(Tc.has(l, k), c) : Bool}:
  Equal.trans(Bool, I.has(Fr.undone(Tr.Tree.keys(~Unit, away)), k), I.has(Tr.Tree.keys(~Unit, away), k), Se.is_out(Tc.has(l, k), c), Fr.undone.has(Tr.Tree.keys(~Unit, away), k),
    Equal.trans(Bool, I.has(Tr.Tree.keys(~Unit, away), k), L.Dict.has(~Unit, away, k), Se.is_out(Tc.has(l, k), c), Ks.keys(~Unit, away, k, hf),
      Equal.trans(Bool, L.Dict.has(~Unit, away, k), I.c.away(l, c, k), Se.is_out(Tc.has(l, k), c), Equal.sym(Bool, I.c.away(l, c, k), L.Dict.has(~Unit, away, k), At.of.at(l, c, L.Call{node, L.Who.out{}, j, under, root, True{}, runs, ans, parts, away}, z => L.Dict.has(~Unit, L.Call.away(z), k), hx)),
        Equal.trans(Bool, I.c.away(l, c, k), I.c.root(l, k, c) && (I.c.at(l, k, L.Who.out{}) || I.c.stop(l, k, L.Who.out{})), Se.is_out(Tc.has(l, k), c),
          same.is(I.c.away(l, c, k), I.c.root(l, k, c) && (I.c.at(l, k, L.Who.out{}) || I.c.stop(l, k, L.Who.out{})), Tt.so.get(I.c.has(l, c), Tt.same(I.c.away(l, c, k), I.c.root(l, k, c) && (I.c.at(l, k, L.Who.out{}) || I.c.stop(l, k, L.Who.out{}))),
            (%Equal.sym(Maybe<&2, L.Call>, I.call(l, c), Some{L.Call{node, L.Who.out{}, j, under, root, True{}, runs, ans, parts, away}}, hx) : So(Maybe.is_some(&2, L.Call, _)); {==}), Ge.away(l, d, g, x, hl, L.Who.one{}, c, k, 0))),
          Se.out.has(I.call(l, k), c)))))

# The roles
# ---------

def no.out(b: Bool, e: {True{} == b && False{} : Bool}) -> {True{} == False{} : Bool}:
  match b:
    case True{}:
      e
    case False{}:
      e

def work.case(h: Maybe<&2, Tc.Has>, b: Bool, +c: U32, -d: I.Items(), v: L.Who, eb: {b == Se.is_out(h, c) : Bool}, e: {L.Who.is_same(L.Who.out{}, v) == False{} : Bool}) -> {Tb.pick(Pa.Offer, b, None{}, I.by(Tc.Has, Pa.Offer, h, z => Se.see.work(d, v, z))) == I.by(Tc.Has, Pa.Offer, h, z => Se.see.work(d, v, z)) : Maybe<&2, Pa.Offer>}:
  match h b v:
    case None{} True{} _:
      {==}
    case None{} False{} _:
      {==}
    case Some{_} False{} _:
      {==}
    case Some{Tc.Has{+n, L.Who.out{}, +r}} True{} L.Who.one{}:
      {==}
    case Some{Tc.Has{+n, L.Who.out{}, +r}} True{} L.Who.two{}:
      {==}
    case Some{Tc.Has{+n, L.Who.out{}, +r}} True{} L.Who.out{}:
      K.ft({None{} == I.by(Tc.Has, Pa.Offer, Some{Tc.Has{n, L.Who.out{}, r}}, z => Se.see.work(d, L.Who.out{}, z)) : Maybe<&2, Pa.Offer>}, e)
    case Some{Tc.Has{+n, L.Who.one{}, +r}} True{} +v1:
      K.ft({None{} == I.by(Tc.Has, Pa.Offer, Some{Tc.Has{n, L.Who.one{}, r}}, z => Se.see.work(d, v1, z)) : Maybe<&2, Pa.Offer>}, no.out(I.is_at(r, c), eb))
    case Some{Tc.Has{+n, L.Who.two{}, +r}} True{} +v1:
      K.ft({None{} == I.by(Tc.Has, Pa.Offer, Some{Tc.Has{n, L.Who.two{}, r}}, z => Se.see.work(d, v1, z)) : Maybe<&2, Pa.Offer>}, no.out(I.is_at(r, c), eb))

def role(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +y: I.X, +c: U32, +node: U32, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +v: L.Who, +k: U32, +e: {L.Who.is_same(L.Who.out{}, v) == False{} : Bool}, +hx: {I.call(l, c) == Some{L.Call{node, L.Who.out{}, j, under, root, True{}, runs, ans, parts, away}} : Maybe<&2, L.Call>}, +hf: Ks.Fit(Unit, away), +hl: Se.Fine(l, d, g, x), +hm: Se.Fine(m, d, g, y), +hc: {Se.tick(l, L.Who.out{}, j) == Some{c} : Maybe<&2, U32>}, +tt: Tc.Turn(l, m, [c], Fr.undone(Tr.Tree.keys(~Unit, away)))) -> {Ta.role4(d, m, v, k) == Ta.role4(d, l, v, k) : Ta.Four}:
  +t = {Se.looks(False{}, l, m, [c], Fr.undone(Tr.Tree.keys(~Unit, away)), tt) : Se.Turns(l, m, [c], Fr.undone(Tr.Tree.keys(~Unit, away)))}
  +es = {En.side.turn(l, m, [c], Fr.undone(Tr.Tree.keys(~Unit, away)), v, tt) : {Tc.calm.side(L.Link.side(m, v)) == Tc.calm.side(L.Link.side(l, v)) : Tc.CalmSide}}
  Ta.four.eq(I.role.got(d, m, v, k), I.role.got(d, l, v, k), I.role.sent(d, m, v, k), I.role.sent(d, l, v, k), I.role.open(d, m, v, k), I.role.open(d, l, v, k), I.role.work(d, m, v, k), I.role.work(d, l, v, k),
    Ta.got.calm(d, l, m, v, k, es), Ta.sent.calm(d, l, m, v, k, es),
    Equal.trans(Maybe<&2, Ro.Open>, I.role.open(d, m, v, k), Tb.pick(Ro.Open, L.Who.is_same(L.Who.out{}, v) && U32.is_eq(j, k), None{}, I.role.open(d, l, v, k)), I.role.open(d, l, v, k), Se.role.open.one(l, m, d, g, x, y, hl, hm, L.Who.out{}, j, c, hc, Fr.undone(Tr.Tree.keys(~Unit, away)), t, v, k),
      (%Equal.sym(Bool, L.Who.is_same(L.Who.out{}, v), False{}, e) : {Tb.pick(Ro.Open, _ && U32.is_eq(j, k), None{}, I.role.open(d, l, v, k)) == I.role.open(d, l, v, k) : Maybe<&2, Ro.Open>}; {==})),
    Equal.trans(Maybe<&2, Pa.Offer>, I.role.work(d, m, v, k), Tb.pick(Pa.Offer, I.has(Fr.undone(Tr.Tree.keys(~Unit, away)), k), None{}, I.role.work(d, l, v, k)), I.role.work(d, l, v, k), Se.role.work.turn(l, m, d, [c], Fr.undone(Tr.Tree.keys(~Unit, away)), t, v, k),
      (%Equal.sym(Maybe<&2, Pa.Offer>, I.role.work(d, l, v, k), I.by(Tc.Has, Pa.Offer, Tc.has(l, k), z => Se.see.work(d, v, z)), Se.role.work(d, l, v, k)) : {Tb.pick(Pa.Offer, I.has(Fr.undone(Tr.Tree.keys(~Unit, away)), k), None{}, _) == _ : Maybe<&2, Pa.Offer>};
        work.case(Tc.has(l, k), I.has(Fr.undone(Tr.Tree.keys(~Unit, away)), k), c, d, v, done.is(l, d, g, x, c, node, j, under, root, runs, ans, parts, away, k, hx, hf, hl), e))))

# What the outside sees
# ---------------------

def tick.r(+l: L.Link, +r: U32) -> U32:
  Maybe.default(&2, U32, I.by(Tc.Opn, U32, Tc.opn(l, r), Se.Opn.t), 0)

def from.of(m: Maybe<&2, L.Call>, h: So(I.there(L.Call, m, x => L.Call.is_open(x)) && I.there(L.Call, m, x => L.Who.is_same(L.Call.from(x), L.Who.out{})))) ->
  K.P2({I.by(Tc.Opn, U32, I.by(L.Call, Tc.Opn, m, Tc.Call.opn), Se.Opn.t) == Some{Maybe.default(&2, U32, I.by(Tc.Opn, U32, I.by(L.Call, Tc.Opn, m, Tc.Call.opn), Se.Opn.t), 0)} : Maybe<&2, U32>}, So(Se.is_of(I.by(L.Call, Tc.Opn, m, Tc.Call.opn), L.Who.out{}, Maybe.default(&2, U32, I.by(Tc.Opn, U32, I.by(L.Call, Tc.Opn, m, Tc.Call.opn), Se.Opn.t), 0)))):
  match m:
    case None{}:
      K.ff(K.P2({None{} == Some{0} : Maybe<&2, U32>}, So(False{})), h)
    case Some{L.Call{+n, +v, +t, +u, +r, True{}, _, _, _, _}}:
      Tuple{{==}, Wt.and.in(L.Who.is_same(v, L.Who.out{}), U32.is_eq(t, t), h, At.eq.refl(t))}
    case Some{L.Call{+n, +v, +t, +u, +r, False{}, _, _, _, _}}:
      K.ff(K.P2({None{} == Some{0} : Maybe<&2, U32>}, So(False{})), h)

def some.eq(a: U32, b: U32, e: {Some{a} == Some{b} : Maybe<&2, U32>}) -> {a == b : U32}:
  Equal.cong(Maybe<&2, U32>, U32, z => Maybe.default(&2, U32, z, 0), Some{a}, Some{b}, e)

def eq.of(a: U32, b: U32, e: {a == b : U32}) -> So(U32.is_eq(a, b)):
  %e : So(U32.is_eq(a, _))
  At.eq.refl(a)

def both(a: Bool, b: Bool, h: So(a) -> So(b), g: So(b) -> So(a)) -> {a == b : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      K.ff({True{} == False{} : Bool}, h({==}))
    case False{} True{}:
      K.ff({False{} == True{} : Bool}, g({==}))

# the ticket of an open call of the outside
def root.back(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +r: U32, +c: U32, +j: U32, +hl: Se.Fine(l, d, g, x), hc: {Se.tick(l, L.Who.out{}, j) == Some{c} : Maybe<&2, U32>}, e: So(U32.is_eq(tick.r(l, r), j)), h: K.P2({I.by(Tc.Opn, U32, Tc.opn(l, r), Se.Opn.t) == Some{tick.r(l, r)} : Maybe<&2, U32>}, So(Se.is_of(Tc.opn(l, r), L.Who.out{}, tick.r(l, r))))) -> So(U32.is_eq(r, c)):
  match h:
    case Tuple{_, o}:
      eq.of(r, c, some.eq(r, c, Equal.trans(Maybe<&2, U32>, Some{r}, Se.tick(l, L.Who.out{}, j), Some{c}, Equal.sym(Maybe<&2, U32>, Se.tick(l, L.Who.out{}, j), Some{r}, (%Q.eq.of(tick.r(l, r), j, e) : {Se.tick(l, L.Who.out{}, _) == Some{r} : Maybe<&2, U32>}; Se.ticket(l, d, g, x, hl, L.Who.out{}, tick.r(l, r), r, o))), hc)))

# the root r is c just when its ticket is j
def root.is(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +r: U32, +c: U32, +j: U32, +hl: Se.Fine(l, d, g, x), +ho: So(I.c.open(l, r) && I.c.from(l, r, L.Who.out{})), +hc: {Se.tick(l, L.Who.out{}, j) == Some{c} : Maybe<&2, U32>}, +hj: {I.by(Tc.Opn, U32, Tc.opn(l, c), Se.Opn.t) == Some{j} : Maybe<&2, U32>}) -> {U32.is_eq(r, c) == U32.is_eq(tick.r(l, r), j) : Bool}:
  both(U32.is_eq(r, c), U32.is_eq(tick.r(l, r), j), e => (%Equal.sym(U32, r, c, Q.eq.of(r, c, e)) : So(U32.is_eq(tick.r(l, _), j)); %Equal.sym(Maybe<&2, U32>, I.by(Tc.Opn, U32, Tc.opn(l, c), Se.Opn.t), Some{j}, hj) : So(U32.is_eq(Maybe.default(&2, U32, _, 0), j)); At.eq.refl(j)),
    e => root.back(l, d, g, x, r, c, j, hl, hc, e, from.of(I.call(l, r), ho)))

def and.true(b: Bool) -> {b && True{} == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# the root is open, and from the outside
def Roots(root: Maybe<&2, U32>, -l: L.Link) -> Data:
  match root:
    case Some{r}:
      {I.c.open(l, r) && I.c.from(l, r, L.Who.out{}) == True{} : Bool}
    case None{}:
      Unit

def ticket.case(+l: L.Link, +r: U32, +j: U32, +o: Pa.Offer, h: K.P2({I.by(Tc.Opn, U32, Tc.opn(l, r), Se.Opn.t) == Some{tick.r(l, r)} : Maybe<&2, U32>}, So(Se.is_of(Tc.opn(l, r), L.Who.out{}, tick.r(l, r))))) -> {Tb.pick(Ro.Open, U32.is_eq(tick.r(l, r), j), None{}, Some{Ro.Open{I.by(Tc.Opn, U32, Tc.opn(l, r), Se.Opn.t), o}}) == Op.left(Some{Ro.Open{I.by(Tc.Opn, U32, Tc.opn(l, r), Se.Opn.t), o}}, j) : Maybe<&2, Ro.Open>}:
  match h:
    case Tuple{e, _}:
      %Equal.sym(Maybe<&2, U32>, I.by(Tc.Opn, U32, Tc.opn(l, r), Se.Opn.t), Some{tick.r(l, r)}, e) : {Tb.pick(Ro.Open, U32.is_eq(tick.r(l, r), j), None{}, Some{Ro.Open{_, o}}) == Op.left(Some{Ro.Open{_, o}}, j) : Maybe<&2, Ro.Open>}
      {==}

def root.case(root: Maybe<&2, U32>, b: Bool, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +c: U32, +j: U32, +k: U32, +o: Pa.Offer, +hl: Se.Fine(l, d, g, x), eb: {b == I.is_at(root, c) && True{} : Bool}, +hr: Roots(root, l), +hc: {Se.tick(l, L.Who.out{}, j) == Some{c} : Maybe<&2, U32>}, +hj: {I.by(Tc.Opn, U32, Tc.opn(l, c), Se.Opn.t) == Some{j} : Maybe<&2, U32>}) -> {Tb.pick(Ro.Open, b, None{}, Some{Ro.Open{Se.see.ticket(l, root), o}}) == Op.left(Some{Ro.Open{Se.see.ticket(l, root), o}}, j) : Maybe<&2, Ro.Open>}:
  match root b hr:
    case None{} True{} _:
      K.ft({None{} == Some{Ro.Open{None{}, o}} : Maybe<&2, Ro.Open>}, eb)
    case None{} False{} _:
      {==}
    case Some{+r} +b1 +h1:
      +e = {Equal.trans(Bool, b1, U32.is_eq(r, c) && True{}, U32.is_eq(tick.r(l, r), j), eb, Equal.trans(Bool, U32.is_eq(r, c) && True{}, U32.is_eq(r, c), U32.is_eq(tick.r(l, r), j), and.true(U32.is_eq(r, c)), root.is(l, d, g, x, r, c, j, hl, h1, hc, hj))) : {b1 == U32.is_eq(tick.r(l, r), j) : Bool}}
      %Equal.sym(Bool, b1, U32.is_eq(tick.r(l, r), j), e) : {Tb.pick(Ro.Open, _, None{}, Some{Ro.Open{I.by(Tc.Opn, U32, Tc.opn(l, r), Se.Opn.t), o}}) == Op.left(Some{Ro.Open{I.by(Tc.Opn, U32, Tc.opn(l, r), Se.Opn.t), o}}, j) : Maybe<&2, Ro.Open>}
      ticket.case(l, r, j, o, from.of(I.call(l, r), h1))

def pick.none(b: Bool) -> {Tb.pick(Ro.Open, b, None{}, None{}) == None{} : Maybe<&2, Ro.Open>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def offer.case(o: Maybe<&2, Pa.Offer>, root: Maybe<&2, U32>, b: Bool, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +c: U32, +j: U32, +k: U32, +hl: Se.Fine(l, d, g, x), eb: {b == I.is_at(root, c) && True{} : Bool}, +hr: Roots(root, l), +hc: {Se.tick(l, L.Who.out{}, j) == Some{c} : Maybe<&2, U32>}, +hj: {I.by(Tc.Opn, U32, Tc.opn(l, c), Se.Opn.t) == Some{j} : Maybe<&2, U32>}) -> {Tb.pick(Ro.Open, b, None{}, I.opened(Se.see.ticket(l, root), o)) == Op.left(I.opened(Se.see.ticket(l, root), o), j) : Maybe<&2, Ro.Open>}:
  match o:
    case Some{+o1}:
      root.case(root, b, l, d, g, x, c, j, k, o1, hl, eb, hr, hc, hj)
    case None{}:
      pick.none(b)

def roots(root: Maybe<&2, U32>, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +k: U32, +n: U32, +hl: Se.Fine(l, d, g, x), +hk: {Tc.has(l, k) == Some{Tc.Has{n, L.Who.out{}, root}} : Maybe<&2, Tc.Has>}) -> Roots(root, l):
  match root:
    case None{}:
      Unit{}
    case Some{+r}:
      Tt.so.get(I.c.root(l, k, r) && (I.c.at(l, k, L.Who.out{}) || I.c.stop(l, k, L.Who.out{})), I.c.open(l, r) && I.c.from(l, r, L.Who.out{}),
        (%Equal.sym(Bool, I.c.root(l, k, r) && (I.c.at(l, k, L.Who.out{}) || I.c.stop(l, k, L.Who.out{})), Se.is_out(Tc.has(l, k), r), Se.out.has(I.call(l, k), r)) : So(_); %Equal.sym(Maybe<&2, Tc.Has>, Tc.has(l, k), Some{Tc.Has{n, L.Who.out{}, Some{r}}}, hk) : So(Se.is_out(_, r)); %Equal.sym(Bool, U32.is_eq(r, r), True{}, At.eq.refl(r)) : So(_ && True{}); {==}),
        Ge.root(l, d, g, x, hl, L.Who.one{}, k, r, 0))

# m: what the outside has under the number k
def open.case(h: Maybe<&2, Tc.Has>, b: Bool, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +c: U32, +j: U32, +k: U32, +hl: Se.Fine(l, d, g, x), +hk: {Tc.has(l, k) == h : Maybe<&2, Tc.Has>}, eb: {b == Se.is_out(h, c) : Bool}, +hc: {Se.tick(l, L.Who.out{}, j) == Some{c} : Maybe<&2, U32>}, +hj: {I.by(Tc.Opn, U32, Tc.opn(l, c), Se.Opn.t) == Some{j} : Maybe<&2, U32>}) ->
  {Tb.pick(Ro.Open, b, None{}, I.by(Tc.Has, Ro.Open, h, z => Se.see.out(d, l, z))) == Op.left(I.by(Tc.Has, Ro.Open, h, z => Se.see.out(d, l, z)), j) : Maybe<&2, Ro.Open>}:
  match h b:
    case None{} True{}:
      {==}
    case None{} False{}:
      {==}
    case Some{Tc.Has{_, L.Who.one{}, _}} True{}:
      {==}
    case Some{Tc.Has{_, L.Who.one{}, _}} False{}:
      {==}
    case Some{Tc.Has{_, L.Who.two{}, _}} True{}:
      {==}
    case Some{Tc.Has{_, L.Who.two{}, _}} False{}:
      {==}
    case Some{Tc.Has{+n, L.Who.out{}, +root}} +b1:
      offer.case(Ro.Item.offer(I.item(d, n)), root, b1, l, d, g, x, c, j, k, hl, eb, roots(root, l, d, g, x, k, n, hl, hk), hc, hj)

# LAW: what the outside sees of it
def out(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +y: I.X, +c: U32, +node: U32, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +k: U32, +hx: {I.call(l, c) == Some{L.Call{node, L.Who.out{}, j, under, root, True{}, runs, ans, parts, away}} : Maybe<&2, L.Call>}, +hf: Ks.Fit(Unit, away), +hl: Se.Fine(l, d, g, x), +hm: Se.Fine(m, d, g, y), +hc: {Se.tick(l, L.Who.out{}, j) == Some{c} : Maybe<&2, U32>}, +tt: Tc.Turn(l, m, [c], Fr.undone(Tr.Tree.keys(~Unit, away)))) -> {Ta.out4(d, m, k) == Rt.stopped4(Ta.out4(d, l, k), j, U32.is_eq(j, k)) : Ta.Four}:
  +t = {Se.looks(False{}, l, m, [c], Fr.undone(Tr.Tree.keys(~Unit, away)), tt) : Se.Turns(l, m, [c], Fr.undone(Tr.Tree.keys(~Unit, away)))}
  +es = {En.side.turn(l, m, [c], Fr.undone(Tr.Tree.keys(~Unit, away)), L.Who.out{}, tt) : {Tc.calm.side(L.Link.side(m, L.Who.out{})) == Tc.calm.side(L.Link.side(l, L.Who.out{})) : Tc.CalmSide}}
  +hj = {(%Equal.sym(Maybe<&2, Tc.Opn>, Tc.opn(l, c), Some{Tc.Opn{node, L.Who.out{}, j, under, root}}, Tc.ask.at(Tc.Opn, l, c, L.Call{node, L.Who.out{}, j, under, root, True{}, runs, ans, parts, away}, Tc.Call.opn, hx)) : {I.by(Tc.Opn, U32, _, Se.Opn.t) == Some{j} : Maybe<&2, U32>}; {==}) : {I.by(Tc.Opn, U32, Tc.opn(l, c), Se.Opn.t) == Some{j} : Maybe<&2, U32>}}
  Ta.four.eq(I.out.got(d, m, k), I.out.got(d, l, k), I.out.sent(d, m, k), I.out.sent(d, l, k), I.out.open(d, m, k), Op.left(I.out.open(d, l, k), j), I.out.work(d, m, k), Tb.pick(Pa.Offer, U32.is_eq(j, k), None{}, I.out.work(d, l, k)),
    Ta.sent.calm(d, l, m, L.Who.out{}, k, es), Ta.got.calm(d, l, m, L.Who.out{}, k, es),
    Equal.trans(Maybe<&2, Ro.Open>, I.out.open(d, m, k), Tb.pick(Ro.Open, I.has(Fr.undone(Tr.Tree.keys(~Unit, away)), k), None{}, I.out.open(d, l, k)), Op.left(I.out.open(d, l, k), j), Se.out.open.turn(l, m, d, g, x, y, hl, hm, [c], Fr.undone(Tr.Tree.keys(~Unit, away)), t, k),
      (%Equal.sym(Maybe<&2, Ro.Open>, I.out.open(d, l, k), I.by(Tc.Has, Ro.Open, Tc.has(l, k), z => Se.see.out(d, l, z)), Se.out.open(l, d, g, x, hl, k)) : {Tb.pick(Ro.Open, I.has(Fr.undone(Tr.Tree.keys(~Unit, away)), k), None{}, _) == Op.left(_, j) : Maybe<&2, Ro.Open>};
        open.case(Tc.has(l, k), I.has(Fr.undone(Tr.Tree.keys(~Unit, away)), k), l, d, g, x, c, j, k, hl, {==}, done.is(l, d, g, x, c, node, j, under, root, runs, ans, parts, away, k, hx, hf, hl), hc, hj))),
    Se.out.work.one(l, m, d, g, x, y, hl, hm, L.Who.out{}, j, c, hc, Fr.undone(Tr.Tree.keys(~Unit, away)), t, k))

type Sh is Data:
  Sh{l: L.Link, m: L.Link, d: I.Items(), g: I.Ranks(), x: I.X, y: I.X, v: L.Who, c: U32, node: U32, j: U32, under: Maybe<&2, U32>, root: Maybe<&2, U32>, runs: L.Runs, ans: L.Answer, parts: L.Marks(), away: L.Marks()}

def know(q: Sh) -> Data:
  match q:
    case Sh{+l, +m, +d, +g, +x, +y, +v, +c, +node, +j, +under, +root, +runs, +ans, +parts, +away}:
      K.P2({I.call(l, c) == Some{L.Call{node, L.Who.out{}, j, under, root, True{}, runs, ans, parts, away}} : Maybe<&2, L.Call>}, K.P2(Ks.Fit(Unit, away), K.P2(Se.Fine(l, d, g, x), K.P2(Se.Fine(m, d, g, y), K.P2({Se.tick(l, L.Who.out{}, j) == Some{c} : Maybe<&2, U32>}, K.P2(Tc.Turn(l, m, [c], Fr.undone(Tr.Tree.keys(~Unit, away))), Unit))))))

def role.goal(q: Sh, +k: U32) -> Data:
  match q:
    case Sh{l, m, d, _, _, _, v, _, _, _, _, _, _, _, _, _}:
      Ta.Same.at(d, l, m, v, k)

def role.at(v: L.Who, +l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +y: I.X, +c: U32, +node: U32, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +k: U32, +hx: {I.call(l, c) == Some{L.Call{node, L.Who.out{}, j, under, root, True{}, runs, ans, parts, away}} : Maybe<&2, L.Call>}, +hf: Ks.Fit(Unit, away), +hl: Se.Fine(l, d, g, x), +hm: Se.Fine(m, d, g, y), +hc: {Se.tick(l, L.Who.out{}, j) == Some{c} : Maybe<&2, U32>}, +tt: Tc.Turn(l, m, [c], Fr.undone(Tr.Tree.keys(~Unit, away)))) -> W.Unless(L.Who.is_same(L.Who.out{}, v), Ta.Same.at(d, l, m, v, k)):
  match v:
    case L.Who.one{}:
      role(l, m, d, g, x, y, c, node, j, under, root, runs, ans, parts, away, L.Who.one{}, k, {==}, hx, hf, hl, hm, hc, tt)
    case L.Who.two{}:
      role(l, m, d, g, x, y, c, node, j, under, root, runs, ans, parts, away, L.Who.two{}, k, {==}, hx, hf, hl, hm, hc, tt)
    case L.Who.out{}:
      Unit{}

def unless(b: Bool, -G: Data, e: {b == False{} : Bool}, h: W.Unless(b, G)) -> G:
  match b:
    case True{}:
      K.ft(G, e)
    case False{}:
      h

def one.know(q: Sh) -> Data:
  match q:
    case Sh{+l, +m, +d, +g, +x, +y, +v, +c, +node, +j, +under, +root, +runs, +ans, +parts, +away}:
      K.P2(know(Sh{l, m, d, g, x, y, v, c, node, j, under, root, runs, ans, parts, away}), {L.Who.is_same(L.Who.out{}, v) == False{} : Bool})

def one.each(+q: Sh, +h: one.know(q), +k: U32) -> role.goal(q, k):
  match q h:
    case Sh{+l, +m, +d, +g, +x, +y, +v, +c, +node, +j, +under, +root, +runs, +ans, +parts, +away} Tuple{Tuple{+hx, Tuple{+hf, Tuple{+hl, Tuple{+hm, Tuple{+hc, Tuple{+tt, _}}}}}}, +e}:
      unless(L.Who.is_same(L.Who.out{}, v), Ta.Same.at(d, l, m, v, k), e, role.at(v, l, m, d, g, x, y, c, node, j, under, root, runs, ans, parts, away, k, hx, hf, hl, hm, hc, tt))

# LAW: the others see nothing of it
def others(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +y: I.X, +c: U32, +node: U32, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +h: know(Sh{l, m, d, g, x, y, L.Who.out{}, c, node, j, under, root, runs, ans, parts, away})) -> Ta.Others(d, l, m, L.Who.out{}):
  W.Three{Ev.in(~Sh, ~one.know, ~role.goal, ~one.each, Sh{l, m, d, g, x, y, L.Who.one{}, c, node, j, under, root, runs, ans, parts, away}, Tuple{h, {==}}), Ev.in(~Sh, ~one.know, ~role.goal, ~one.each, Sh{l, m, d, g, x, y, L.Who.two{}, c, node, j, under, root, runs, ans, parts, away}, Tuple{h, {==}}), Unit{}}

def out.goal(q: Sh, +k: U32) -> Data:
  match q:
    case Sh{+l, +m, +d, _, _, _, _, _, _, +j, _, _, _, _, _, _}:
      {Ta.out4(d, m, k) == Rt.stopped4(Ta.out4(d, l, k), j, U32.is_eq(j, k)) : Ta.Four}

def out.each(+q: Sh, +h: know(q), +k: U32) -> out.goal(q, k):
  match q h:
    case Sh{+l, +m, +d, +g, +x, +y, _, +c, +node, +j, +under, +root, +runs, +ans, +parts, +away} Tuple{+hx, Tuple{+hf, Tuple{+hl, Tuple{+hm, Tuple{+hc, Tuple{+tt, _}}}}}}:
      out(l, m, d, g, x, y, c, node, j, under, root, runs, ans, parts, away, k, hx, hf, hl, hm, hc, tt)

# LAW: and for all numbers what the outside sees
def outside(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +y: I.X, +c: U32, +node: U32, +j: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +h: know(Sh{l, m, d, g, x, y, L.Who.out{}, c, node, j, under, root, runs, ans, parts, away})) -> Ev.Every(k => {Ta.out4(d, m, k) == Rt.stopped4(Ta.out4(d, l, k), j, U32.is_eq(j, k)) : Ta.Four}):
  Ev.in(~Sh, ~know, ~out.goal, ~out.each, Sh{l, m, d, g, x, y, L.Who.out{}, c, node, j, under, root, runs, ans, parts, away}, h)
