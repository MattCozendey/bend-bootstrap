# What the talks see of a new call
# ================================
#
# One call more, with a ticket of w. Nobody has it, so only the one who offered it sees something new. What a call lists is no matter for the talks.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../body.bend as Bo
import ../../partner.bend as Pa
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./gets.bend as Ge
import ./atoms.bend as At
import ./tables.bend as Tb
import ./traces.bend as Tc
import ./sees.bend as Se
import ./talks.bend as Ta
import ./talk_steps.bend as Ts
import ./relabel.bend as Rb
def So(b: Bool) -> Data:
  {b == True{} : Bool}

# A call without its list
# -----------------------

def bare(x: L.Call) -> Maybe<&2, L.Call>:
  match x:
    case L.Call{a, b, c, d, e, f, g, h, _, i}:
      Some{L.Call{a, b, c, d, e, f, g, h, Tr.Tree.none{}, i}}

def look(l: L.Link, j: U32) -> Maybe<&2, L.Call>:
  Tc.ask(L.Call, l, j, bare)

# m is l with the call c, that is y
def Grew(-l: L.Link, -m: L.Link, +c: U32, +y: L.Call) -> Data:
  Ev.Every(j => {look(m, j) == Tb.pick(L.Call, U32.is_eq(c, j), bare(y), look(l, j)) : Maybe<&2, L.Call>})

# a question that does not see the list
def Blind(-B: Data, -q: L.Call -> Maybe<&2, B>) -> Type:
  @-a: U32 -> @-b: L.Who -> @-c: U32 -> @-d: Maybe<&2, U32> -> @-e: Maybe<&2, U32> -> @-f: Bool -> @-g: L.Runs -> @-h: L.Answer -> @-p: L.Marks() -> @-i: L.Marks() -> {q(L.Call{a, b, c, d, e, f, g, h, p, i}) == q(L.Call{a, b, c, d, e, f, g, h, Tr.Tree.none{}, i}) : Maybe<&2, B>}

def by.look(-B: Data, m: Maybe<&2, L.Call>, -q: L.Call -> Maybe<&2, B>, e: Blind(B, q)) -> {I.by(L.Call, B, m, q) == I.by(L.Call, B, I.by(L.Call, L.Call, m, bare), q) : Maybe<&2, B>}:
  match m:
    case Some{L.Call{a, b, c, d, z, f, g, h, p, i}}:
      e(a)(b)(c)(d)(z)(f)(g)(h)(p)(i)
    case None{}:
      {==}

def pick.by(-B: Data, b: Bool, -u: Maybe<&2, L.Call>, -a: Maybe<&2, L.Call>, -q: L.Call -> Maybe<&2, B>) -> {I.by(L.Call, B, Tb.pick(L.Call, b, u, a), q) == Tb.pick(B, b, I.by(L.Call, B, u, q), I.by(L.Call, B, a, q)) : Maybe<&2, B>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def bare.ask(-B: Data, y: L.Call, -q: L.Call -> Maybe<&2, B>, e: Blind(B, q)) -> {I.by(L.Call, B, bare(y), q) == q(y) : Maybe<&2, B>}:
  match y:
    case L.Call{a, b, c, d, z, f, g, h, p, i}:
      Equal.sym(Maybe<&2, B>, q(L.Call{a, b, c, d, z, f, g, h, p, i}), q(L.Call{a, b, c, d, z, f, g, h, Tr.Tree.none{}, i}), e(a)(b)(c)(d)(z)(f)(g)(h)(p)(i))

# LAW: each such question, after the call came
def ask(-B: Data, +l: L.Link, +m: L.Link, +c: U32, +y: L.Call, +j: U32, -q: L.Call -> Maybe<&2, B>, +h: Grew(l, m, c, y), e1: Blind(B, q), e2: Blind(B, q), e3: Blind(B, q)) -> {Tc.ask(B, m, j, q) == Tb.pick(B, U32.is_eq(c, j), q(y), Tc.ask(B, l, j, q)) : Maybe<&2, B>}:
  %Equal.sym(Maybe<&2, B>, Tc.ask(B, m, j, q), I.by(L.Call, B, look(m, j), q), by.look(B, I.call(m, j), q, e1)) : {_ == Tb.pick(B, U32.is_eq(c, j), q(y), Tc.ask(B, l, j, q)) : Maybe<&2, B>}
  %Equal.sym(Maybe<&2, B>, Tc.ask(B, l, j, q), I.by(L.Call, B, look(l, j), q), by.look(B, I.call(l, j), q, e2)) : {I.by(L.Call, B, look(m, j), q) == Tb.pick(B, U32.is_eq(c, j), q(y), _) : Maybe<&2, B>}
  %Equal.sym(Maybe<&2, L.Call>, look(m, j), Tb.pick(L.Call, U32.is_eq(c, j), bare(y), look(l, j)), Ev.out(i => {look(m, i) == Tb.pick(L.Call, U32.is_eq(c, i), bare(y), look(l, i)) : Maybe<&2, L.Call>}, h, j)) : {I.by(L.Call, B, _, q) == Tb.pick(B, U32.is_eq(c, j), q(y), I.by(L.Call, B, look(l, j), q)) : Maybe<&2, B>}
  %bare.ask(B, y, q, e3) : {I.by(L.Call, B, Tb.pick(L.Call, U32.is_eq(c, j), bare(y), look(l, j)), q) == Tb.pick(B, U32.is_eq(c, j), _, I.by(L.Call, B, look(l, j), q)) : Maybe<&2, B>}
  pick.by(B, U32.is_eq(c, j), bare(y), look(l, j), q)

# The call is new
# ---------------

def New(+l: L.Link, +c: U32) -> Data:
  So(Bool.not(I.c.has(l, c)))

def two.no(a: Bool, x: So(a), y: So(Bool.not(a))) -> Empty:
  match a:
    case True{}:
      K.ff(Empty, y)
    case False{}:
      K.ff(Empty, x)

def other.if(b: Bool, +l: L.Link, +c: U32, +j: U32, e: {U32.is_eq(c, j) == b : Bool}, hn: New(l, c), hp: So(I.c.has(l, j))) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, two.no(I.c.has(l, c), (%Equal.sym(U32, c, j, Q.eq.of(c, j, e)) : So(I.c.has(l, _)); hp), hn))
    case False{}:
      {==}

def other(+l: L.Link, +c: U32, +j: U32, hn: New(l, c), hp: So(I.c.has(l, j))) -> {U32.is_eq(c, j) == False{} : Bool}:
  other.if(U32.is_eq(c, j), l, c, j, {==}, hn, hp)

# an old call
def ask.old(-B: Data, +l: L.Link, +m: L.Link, +c: U32, +y: L.Call, +j: U32, -q: L.Call -> Maybe<&2, B>, +h: Grew(l, m, c, y), +hn: New(l, c), hp: So(I.c.has(l, j)), e1: Blind(B, q), e2: Blind(B, q), e3: Blind(B, q)) -> {Tc.ask(B, m, j, q) == Tc.ask(B, l, j, q) : Maybe<&2, B>}:
  %other(l, c, j, hn, hp) : {Tc.ask(B, m, j, q) == Tb.pick(B, _, q(y), Tc.ask(B, l, j, q)) : Maybe<&2, B>}
  ask(B, l, m, c, y, j, q, h, e1, e2, e3)

def none.is(m: Maybe<&2, L.Call>, h: So(Bool.not(Maybe.is_some(&2, L.Call, m)))) -> {m == None{} : Maybe<&2, L.Call>}:
  match m:
    case Some{+x}:
      K.ff({Some{x} == None{} : Maybe<&2, L.Call>}, h)
    case None{}:
      {==}

def none.pick(-B: Data, b: Bool, -l: L.Link, +c: U32, +j: U32, -q: L.Call -> Maybe<&2, B>, e: {U32.is_eq(c, j) == b : Bool}, hn: {I.call(l, c) == None{} : Maybe<&2, L.Call>}) -> {Tb.pick(B, b, None{}, Tc.ask(B, l, j, q)) == Tc.ask(B, l, j, q) : Maybe<&2, B>}:
  match b:
    case True{}:
      %Q.eq.of(c, j, e) : {None{} == Tc.ask(B, l, _, q) : Maybe<&2, B>}
      %Equal.sym(Maybe<&2, L.Call>, I.call(l, c), None{}, hn) : {None{} == I.by(L.Call, B, _, q) : Maybe<&2, B>}
      {==}
    case False{}:
      {==}

# a question that has no answer for the new call
def ask.none(-B: Data, +l: L.Link, +m: L.Link, +c: U32, +y: L.Call, +j: U32, -q: L.Call -> Maybe<&2, B>, +h: Grew(l, m, c, y), hn: New(l, c), hq: {q(y) == None{} : Maybe<&2, B>}, e1: Blind(B, q), e2: Blind(B, q), e3: Blind(B, q)) -> {Tc.ask(B, m, j, q) == Tc.ask(B, l, j, q) : Maybe<&2, B>}:
  Equal.trans(Maybe<&2, B>, Tc.ask(B, m, j, q), Tb.pick(B, U32.is_eq(c, j), q(y), Tc.ask(B, l, j, q)), Tc.ask(B, l, j, q), ask(B, l, m, c, y, j, q, h, e1, e2, e3),
    (%Equal.sym(Maybe<&2, B>, q(y), None{}, hq) : {Tb.pick(B, U32.is_eq(c, j), _, Tc.ask(B, l, j, q)) == Tc.ask(B, l, j, q) : Maybe<&2, B>}; none.pick(B, U32.is_eq(c, j), l, c, j, q, {==}, none.is(I.call(l, c), hn))))

# The tickets
# -----------

def ticket.there(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +old: W.Spots(y => I.Local(l, d, g, x, y)), +v: L.Who, +k: U32, +i: U32, e: {Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, v)), k) == Some{i} : Maybe<&2, U32>}) -> So(I.c.has(l, i)):
  Rb.has.of(I.call(l, i), y => L.Call.is_open(y), Se.and.l(I.c.open(l, i), I.c.from(l, i, v) && I.c.ticket(l, i, k), Rb.mp(I.s.open(l, v, k, i), I.c.open(l, i) && (I.c.from(l, i, v) && I.c.ticket(l, i, k)), Ge.names(l, d, g, x, old, v, i, k, 0), Rb.at.self(Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, v)), k), i, e))))

# by the tickets that were there
def by.old(-B: Data, +l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +old: W.Spots(y => I.Local(l, d, g, x, y)), +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +hg: Grew(l, m, c, L.Call{node, w, t, under, root, True{}, runs, ans, parts, away}), +hn: New(l, c), +v: L.Who, +k: U32, -q: L.Call -> Maybe<&2, B>, e1: Blind(B, q), e2: Blind(B, q), e3: Blind(B, q)) ->
  {I.by(U32, B, Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, v)), k), i => Tc.ask(B, m, i, q)) == I.by(U32, B, Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, v)), k), i => Tc.ask(B, l, i, q)) : Maybe<&2, B>}:
  Rb.by.same(U32, B, Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, v)), k), i => Tc.ask(B, m, i, q), i => Tc.ask(B, l, i, q), +i => e => ask.old(B, l, m, c, L.Call{node, w, t, under, root, True{}, runs, ans, parts, away}, i, q, hg, hn, ticket.there(l, d, g, x, old, v, k, i, e), e1, e2, e3))

def here(-B: Data, +l: L.Link, +m: L.Link, +c: U32, +y: L.Call, -q: L.Call -> Maybe<&2, B>, +h: Grew(l, m, c, y), e1: Blind(B, q), e2: Blind(B, q), e3: Blind(B, q)) -> {Tc.ask(B, m, c, q) == q(y) : Maybe<&2, B>}:
  %At.eq.refl(c) : {Tc.ask(B, m, c, q) == Tb.pick(B, _, q(y), Tc.ask(B, l, c, q)) : Maybe<&2, B>}
  ask(B, l, m, c, y, c, q, h, e1, e2, e3)

def by.pick(-B: Data, b: Bool, -a: Maybe<&2, U32>, +c: U32, -f: U32 -> Maybe<&2, B>, -u: Maybe<&2, B>, e: {f(c) == u : Maybe<&2, B>}) -> {I.by(U32, B, Tb.pick(U32, b, Some{c}, a), f) == Tb.pick(B, b, u, I.by(U32, B, a, f)) : Maybe<&2, B>}:
  match b:
    case True{}:
      e
    case False{}:
      {==}

# by the tickets of w, with the new one
def by.new(-B: Data, +l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +old: W.Spots(y => I.Local(l, d, g, x, y)), +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +hg: Grew(l, m, c, L.Call{node, w, t, under, root, True{}, runs, ans, parts, away}), +hn: New(l, c), +k: U32, -q: L.Call -> Maybe<&2, B>, e1: Blind(B, q), e2: Blind(B, q), e3: Blind(B, q), f1: Blind(B, q), f2: Blind(B, q), f3: Blind(B, q)) ->
  {I.by(U32, B, Tr.Tree.get(~U32, Tr.Tree.add(~U32, L.Side.open(L.Link.side(l, w)), t, c), k), i => Tc.ask(B, m, i, q)) == Tb.pick(B, U32.is_eq(t, k), q(L.Call{node, w, t, under, root, True{}, runs, ans, parts, away}), I.by(U32, B, Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, w)), k), i => Tc.ask(B, l, i, q))) : Maybe<&2, B>}:
  %Equal.sym(Maybe<&2, U32>, Tr.Tree.get(~U32, Tr.Tree.add(~U32, L.Side.open(L.Link.side(l, w)), t, c), k), Tb.pick(U32, U32.is_eq(t, k), Some{c}, Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, w)), k)), Tb.dict.add(~U32, L.Side.open(L.Link.side(l, w)), t, c, k)) :
    {I.by(U32, B, _, i => Tc.ask(B, m, i, q)) == Tb.pick(B, U32.is_eq(t, k), q(L.Call{node, w, t, under, root, True{}, runs, ans, parts, away}), I.by(U32, B, Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, w)), k), i => Tc.ask(B, l, i, q))) : Maybe<&2, B>}
  %by.old(B, l, m, d, g, x, old, c, node, w, t, under, root, runs, ans, parts, away, hg, hn, w, k, q, e1, e2, e3) : {I.by(U32, B, Tb.pick(U32, U32.is_eq(t, k), Some{c}, Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, w)), k)), i => Tc.ask(B, m, i, q)) == Tb.pick(B, U32.is_eq(t, k), q(L.Call{node, w, t, under, root, True{}, runs, ans, parts, away}), _) : Maybe<&2, B>}
  by.pick(B, U32.is_eq(t, k), Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, w)), k), c, i => Tc.ask(B, m, i, q), q(L.Call{node, w, t, under, root, True{}, runs, ans, parts, away}), here(B, l, m, c, L.Call{node, w, t, under, root, True{}, runs, ans, parts, away}, q, hg, f1, f2, f3))

# The tables
# ----------

def opens(b: Bool, o: L.Dict(U32), +t: U32, +c: U32) -> L.Dict(U32):
  match b:
    case True{}:
      Tr.Tree.add(~U32, o, t, c)
    case False{}:
      o

# the sides: only w has a ticket more
def Side.at(-l: L.Link, -m: L.Link, +w: L.Who, +t: U32, +c: U32, v: L.Who) -> Data:
  {Ts.seen(L.Link.side(m, v)) == Ts.Seen{L.Side.view(L.Link.side(l, v)), L.Side.keys(L.Link.side(l, v)), opens(L.Who.is_same(w, v), L.Side.open(L.Link.side(l, v)), t, c)} : Ts.Seen}

def Nobody(+r: L.Runs) -> Data:
  W.Sides(v => {I.is_with(r, v) == False{} : Bool})

def work(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +old: W.Spots(y => I.Local(l, d, g, x, y)), +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +hg: Grew(l, m, c, L.Call{node, w, t, under, root, True{}, runs, ans, parts, away}), +hn: New(l, c), +v: L.Who, +k: U32, hr: {I.is_with(runs, v) == False{} : Bool}) -> {I.role.work(d, m, v, k) == I.role.work(d, l, v, k) : Maybe<&2, Pa.Offer>}:
  ask.none(Pa.Offer, l, m, c, L.Call{node, w, t, under, root, True{}, runs, ans, parts, away}, k, (+z) => Bool.pick(Maybe<&2, Pa.Offer>, I.is_with(L.Call.runs(z), v), I.offer(d, z), None{}), hg, hn, (%Equal.sym(Bool, I.is_with(runs, v), False{}, hr) : {Bool.pick(Maybe<&2, Pa.Offer>, _, I.offer(d, L.Call{node, w, t, under, root, True{}, runs, ans, parts, away}), None{}) == None{} : Maybe<&2, Pa.Offer>}; {==}), z1 => z2 => z3 => z4 => z5 => z6 => z7 => z8 => z9 => z10 => {==}, z1 => z2 => z3 => z4 => z5 => z6 => z7 => z8 => z9 => z10 => {==}, z1 => z2 => z3 => z4 => z5 => z6 => z7 => z8 => z9 => z10 => {==})

# the ticket of a root is an old one
def or.false(a: Bool, h: So(a)) -> So(a || False{}):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def with.two(r: L.Runs, h: So(I.is_with(r, L.Who.out{}))) -> So(L.Runs.is_at(r, L.Who.out{}) || L.Runs.is_stop(r, L.Who.out{})):
  match r:
    case L.Runs.at{+v}:
      or.false(L.Who.is_same(v, L.Who.out{}), h)
    case L.Runs.stop{_}:
      h
    case L.Runs.new{_}:
      K.ff(So(L.Runs.is_at(r, L.Who.out{}) || L.Runs.is_stop(r, L.Who.out{})), h)
    case L.Runs.none{}:
      K.ff(So(L.Runs.is_at(r, L.Who.out{}) || L.Runs.is_stop(r, L.Who.out{})), h)

def root.there(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +old: W.Spots(y => I.Local(l, d, g, x, y)), +k: U32, +y: L.Call, +r: U32, +e: {I.call(l, k) == Some{y} : Maybe<&2, L.Call>}, er: {L.Call.root(y) == Some{r} : Maybe<&2, U32>}, hw: So(I.is_with(L.Call.runs(y), L.Who.out{}))) -> So(I.c.has(l, r)):
  Rb.has.of(I.call(l, r), z => L.Call.is_open(z), Se.and.l(I.c.open(l, r), I.c.from(l, r, L.Who.out{}), Rb.mp(I.c.root(l, k, r) && (I.c.at(l, k, L.Who.out{}) || I.c.stop(l, k, L.Who.out{})), I.c.open(l, r) && I.c.from(l, r, L.Who.out{}), Ge.root(l, d, g, x, old, L.Who.one{}, k, r, 0),
    (%Equal.sym(Maybe<&2, L.Call>, I.call(l, k), Some{y}, e) : So(I.there(L.Call, _, z => I.is_at(L.Call.root(z), r)) && (I.there(L.Call, _, z => L.Runs.is_at(L.Call.runs(z), L.Who.out{})) || I.there(L.Call, _, z => L.Runs.is_stop(L.Call.runs(z), L.Who.out{}))));
      %Equal.sym(Maybe<&2, U32>, L.Call.root(y), Some{r}, er) : So(I.is_at(_, r) && (L.Runs.is_at(L.Call.runs(y), L.Who.out{}) || L.Runs.is_stop(L.Call.runs(y), L.Who.out{})));
      %Equal.sym(Bool, U32.is_eq(r, r), True{}, At.eq.refl(r)) : So(_ && (L.Runs.is_at(L.Call.runs(y), L.Who.out{}) || L.Runs.is_stop(L.Call.runs(y), L.Who.out{}))); with.two(L.Call.runs(y), hw)))))

def ticket(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +old: W.Spots(y => I.Local(l, d, g, x, y)), +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +hg: Grew(l, m, c, L.Call{node, w, t, under, root, True{}, runs, ans, parts, away}), +hn: New(l, c), +k: U32, +y: L.Call, +e: {I.call(l, k) == Some{y} : Maybe<&2, L.Call>}, +hw: So(I.is_with(L.Call.runs(y), L.Who.out{}))) -> {I.ticket(m, L.Call.root(y)) == I.ticket(l, L.Call.root(y)) : Maybe<&2, U32>}:
  Rb.by.same(U32, U32, L.Call.root(y), r => Tc.ask(U32, m, r, z => Some{L.Call.t(z)}), r => Tc.ask(U32, l, r, z => Some{L.Call.t(z)}), +r => er => ask.old(U32, l, m, c, L.Call{node, w, t, under, root, True{}, runs, ans, parts, away}, r, z => Some{L.Call.t(z)}, hg, hn, root.there(l, d, g, x, old, k, y, r, e, er, hw), z1 => z2 => z3 => z4 => z5 => z6 => z7 => z8 => z9 => z10 => {==}, z1 => z2 => z3 => z4 => z5 => z6 => z7 => z8 => z9 => z10 => {==}, z1 => z2 => z3 => z4 => z5 => z6 => z7 => z8 => z9 => z10 => {==}))

def out.pick(b: Bool, -A: Data, -u: Maybe<&2, A>, -v: Maybe<&2, A>, h: So(b) -> {u == v : Maybe<&2, A>}) -> {Bool.pick(Maybe<&2, A>, b, u, None{}) == Bool.pick(Maybe<&2, A>, b, v, None{}) : Maybe<&2, A>}:
  match b:
    case True{}:
      h({==})
    case False{}:
      {==}

def out.open(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +old: W.Spots(y => I.Local(l, d, g, x, y)), +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +hg: Grew(l, m, c, L.Call{node, w, t, under, root, True{}, runs, ans, parts, away}), +hn: New(l, c), +k: U32, hr: {I.is_with(runs, L.Who.out{}) == False{} : Bool}) -> {I.out.open(d, m, k) == I.out.open(d, l, k) : Maybe<&2, Ro.Open>}:
  Equal.trans(Maybe<&2, Ro.Open>, Tc.ask(Ro.Open, m, k, (+z) => Bool.pick(Maybe<&2, Ro.Open>, I.is_with(L.Call.runs(z), L.Who.out{}), I.opened(I.ticket(m, L.Call.root(z)), I.offer(d, z)), None{})), Tc.ask(Ro.Open, l, k, (+z) => Bool.pick(Maybe<&2, Ro.Open>, I.is_with(L.Call.runs(z), L.Who.out{}), I.opened(I.ticket(m, L.Call.root(z)), I.offer(d, z)), None{})), Tc.ask(Ro.Open, l, k, (+z) => Bool.pick(Maybe<&2, Ro.Open>, I.is_with(L.Call.runs(z), L.Who.out{}), I.opened(I.ticket(l, L.Call.root(z)), I.offer(d, z)), None{})),
    ask.none(Ro.Open, l, m, c, L.Call{node, w, t, under, root, True{}, runs, ans, parts, away}, k, (+z) => Bool.pick(Maybe<&2, Ro.Open>, I.is_with(L.Call.runs(z), L.Who.out{}), I.opened(I.ticket(m, L.Call.root(z)), I.offer(d, z)), None{}), hg, hn, (%Equal.sym(Bool, I.is_with(runs, L.Who.out{}), False{}, hr) : {Bool.pick(Maybe<&2, Ro.Open>, _, I.opened(I.ticket(m, root), I.offer(d, L.Call{node, w, t, under, root, True{}, runs, ans, parts, away})), None{}) == None{} : Maybe<&2, Ro.Open>}; {==}), z1 => z2 => z3 => z4 => z5 => z6 => z7 => z8 => z9 => z10 => {==}, z1 => z2 => z3 => z4 => z5 => z6 => z7 => z8 => z9 => z10 => {==}, z1 => z2 => z3 => z4 => z5 => z6 => z7 => z8 => z9 => z10 => {==}),
    Rb.by.same(L.Call, Ro.Open, I.call(l, k), (+z) => Bool.pick(Maybe<&2, Ro.Open>, I.is_with(L.Call.runs(z), L.Who.out{}), I.opened(I.ticket(m, L.Call.root(z)), I.offer(d, z)), None{}), (+z) => Bool.pick(Maybe<&2, Ro.Open>, I.is_with(L.Call.runs(z), L.Who.out{}), I.opened(I.ticket(l, L.Call.root(z)), I.offer(d, z)), None{}), +y => e => out.pick(I.is_with(L.Call.runs(y), L.Who.out{}), Ro.Open, I.opened(I.ticket(m, L.Call.root(y)), I.offer(d, y)), I.opened(I.ticket(l, L.Call.root(y)), I.offer(d, y)),
      +i => Equal.cong(Maybe<&2, U32>, Maybe<&2, Ro.Open>, z => I.opened(z, I.offer(d, y)), I.ticket(m, L.Call.root(y)), I.ticket(l, L.Call.root(y)), ticket(l, m, d, g, x, old, c, node, w, t, under, root, runs, ans, parts, away, hg, hn, k, y, e, i)))))

# The sides
# ---------

def Seen.view(s: Ts.Seen) -> L.View:
  match s:
    case Ts.Seen{v, _, _}:
      v

def Seen.keys(s: Ts.Seen) -> L.Dict(U32):
  match s:
    case Ts.Seen{_, k, _}:
      k

def Seen.open(s: Ts.Seen) -> L.Dict(U32):
  match s:
    case Ts.Seen{_, _, o}:
      o

def view.is(s: L.Side) -> {Seen.view(Ts.seen(s)) == L.Side.view(s) : L.View}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def keys.is(s: L.Side) -> {Seen.keys(Ts.seen(s)) == L.Side.keys(s) : L.Dict(U32)}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def open.is(s: L.Side) -> {Seen.open(Ts.seen(s)) == L.Side.open(s) : L.Dict(U32)}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def view.eq(+l: L.Link, +m: L.Link, +w: L.Who, +t: U32, +c: U32, +v: L.Who, +s: Side.at(l, m, w, t, c, v)) -> {L.Side.view(L.Link.side(m, v)) == L.Side.view(L.Link.side(l, v)) : L.View}:
  %view.is(L.Link.side(m, v)) : {_ == L.Side.view(L.Link.side(l, v)) : L.View}
  Equal.cong(Ts.Seen, L.View, z => Seen.view(z), Ts.seen(L.Link.side(m, v)), Ts.Seen{L.Side.view(L.Link.side(l, v)), L.Side.keys(L.Link.side(l, v)), opens(L.Who.is_same(w, v), L.Side.open(L.Link.side(l, v)), t, c)}, s)

def keys.eq(+l: L.Link, +m: L.Link, +w: L.Who, +t: U32, +c: U32, +v: L.Who, +s: Side.at(l, m, w, t, c, v)) -> {L.Side.keys(L.Link.side(m, v)) == L.Side.keys(L.Link.side(l, v)) : L.Dict(U32)}:
  %keys.is(L.Link.side(m, v)) : {_ == L.Side.keys(L.Link.side(l, v)) : L.Dict(U32)}
  Equal.cong(Ts.Seen, L.Dict(U32), z => Seen.keys(z), Ts.seen(L.Link.side(m, v)), Ts.Seen{L.Side.view(L.Link.side(l, v)), L.Side.keys(L.Link.side(l, v)), opens(L.Who.is_same(w, v), L.Side.open(L.Link.side(l, v)), t, c)}, s)

def open.eq(+l: L.Link, +m: L.Link, +w: L.Who, +t: U32, +c: U32, +v: L.Who, +s: Side.at(l, m, w, t, c, v)) -> {L.Side.open(L.Link.side(m, v)) == opens(L.Who.is_same(w, v), L.Side.open(L.Link.side(l, v)), t, c) : L.Dict(U32)}:
  %open.is(L.Link.side(m, v)) : {_ == opens(L.Who.is_same(w, v), L.Side.open(L.Link.side(l, v)), t, c) : L.Dict(U32)}
  Equal.cong(Ts.Seen, L.Dict(U32), z => Seen.open(z), Ts.seen(L.Link.side(m, v)), Ts.Seen{L.Side.view(L.Link.side(l, v)), L.Side.keys(L.Link.side(l, v)), opens(L.Who.is_same(w, v), L.Side.open(L.Link.side(l, v)), t, c)}, s)

def got(+l: L.Link, +m: L.Link, +w: L.Who, +t: U32, +c: U32, +v: L.Who, +s: Side.at(l, m, w, t, c, v), +d: I.Items(), +k: U32) -> {I.role.got(d, m, v, k) == I.role.got(d, l, v, k) : Maybe<&2, Bo.Item>}:
  %Equal.sym(L.View, L.Side.view(L.Link.side(m, v)), L.Side.view(L.Link.side(l, v)), view.eq(l, m, w, t, c, v, s)) : {I.by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(_), k), n => I.item(d, n)) == I.role.got(d, l, v, k) : Maybe<&2, Bo.Item>}
  {==}

def sent(+l: L.Link, +m: L.Link, +w: L.Who, +t: U32, +c: U32, +v: L.Who, +s: Side.at(l, m, w, t, c, v), +d: I.Items(), +k: U32) -> {I.role.sent(d, m, v, k) == I.role.sent(d, l, v, k) : Maybe<&2, Bo.Item>}:
  %Equal.sym(L.Dict(U32), L.Side.keys(L.Link.side(m, v)), L.Side.keys(L.Link.side(l, v)), keys.eq(l, m, w, t, c, v, s)) : {I.by(U32, Bo.Item, Tr.Tree.get(~U32, _, k), n => I.item(d, n)) == I.role.sent(d, l, v, k) : Maybe<&2, Bo.Item>}
  {==}

# the tickets of another side
def by.other(-B: Data, +l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +old: W.Spots(y => I.Local(l, d, g, x, y)), +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +hg: Grew(l, m, c, L.Call{node, w, t, under, root, True{}, runs, ans, parts, away}), +hn: New(l, c), +v: L.Who, +s: Side.at(l, m, w, t, c, v), +k: U32, +e: {L.Who.is_same(w, v) == False{} : Bool}, -q: L.Call -> Maybe<&2, B>, e1: Blind(B, q), e2: Blind(B, q), e3: Blind(B, q)) ->
  {I.by(U32, B, Tr.Tree.get(~U32, L.Side.open(L.Link.side(m, v)), k), i => Tc.ask(B, m, i, q)) == I.by(U32, B, Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, v)), k), i => Tc.ask(B, l, i, q)) : Maybe<&2, B>}:
  %Equal.sym(L.Dict(U32), L.Side.open(L.Link.side(m, v)), opens(L.Who.is_same(w, v), L.Side.open(L.Link.side(l, v)), t, c), open.eq(l, m, w, t, c, v, s)) : {I.by(U32, B, Tr.Tree.get(~U32, _, k), i => Tc.ask(B, m, i, q)) == I.by(U32, B, Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, v)), k), i => Tc.ask(B, l, i, q)) : Maybe<&2, B>}
  %Equal.sym(Bool, L.Who.is_same(w, v), False{}, e) : {I.by(U32, B, Tr.Tree.get(~U32, opens(_, L.Side.open(L.Link.side(l, v)), t, c), k), i => Tc.ask(B, m, i, q)) == I.by(U32, B, Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, v)), k), i => Tc.ask(B, l, i, q)) : Maybe<&2, B>}
  by.old(B, l, m, d, g, x, old, c, node, w, t, under, root, runs, ans, parts, away, hg, hn, v, k, q, e1, e2, e3)

# the tickets of w
def by.own(-B: Data, +l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +old: W.Spots(y => I.Local(l, d, g, x, y)), +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +hg: Grew(l, m, c, L.Call{node, w, t, under, root, True{}, runs, ans, parts, away}), +hn: New(l, c), +s: Side.at(l, m, w, t, c, w), +k: U32, -q: L.Call -> Maybe<&2, B>, e1: Blind(B, q), e2: Blind(B, q), e3: Blind(B, q), f1: Blind(B, q), f2: Blind(B, q), f3: Blind(B, q)) ->
  {I.by(U32, B, Tr.Tree.get(~U32, L.Side.open(L.Link.side(m, w)), k), i => Tc.ask(B, m, i, q)) == Tb.pick(B, U32.is_eq(t, k), q(L.Call{node, w, t, under, root, True{}, runs, ans, parts, away}), I.by(U32, B, Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, w)), k), i => Tc.ask(B, l, i, q))) : Maybe<&2, B>}:
  %Equal.sym(L.Dict(U32), L.Side.open(L.Link.side(m, w)), opens(L.Who.is_same(w, w), L.Side.open(L.Link.side(l, w)), t, c), open.eq(l, m, w, t, c, w, s)) :
    {I.by(U32, B, Tr.Tree.get(~U32, _, k), i => Tc.ask(B, m, i, q)) == Tb.pick(B, U32.is_eq(t, k), q(L.Call{node, w, t, under, root, True{}, runs, ans, parts, away}), I.by(U32, B, Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, w)), k), i => Tc.ask(B, l, i, q))) : Maybe<&2, B>}
  %Equal.sym(Bool, L.Who.is_same(w, w), True{}, At.who.refl(w)) :
    {I.by(U32, B, Tr.Tree.get(~U32, opens(_, L.Side.open(L.Link.side(l, w)), t, c), k), i => Tc.ask(B, m, i, q)) == Tb.pick(B, U32.is_eq(t, k), q(L.Call{node, w, t, under, root, True{}, runs, ans, parts, away}), I.by(U32, B, Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, w)), k), i => Tc.ask(B, l, i, q))) : Maybe<&2, B>}
  by.new(B, l, m, d, g, x, old, c, node, w, t, under, root, runs, ans, parts, away, hg, hn, k, q, e1, e2, e3, f1, f2, f3)

def role.other(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +old: W.Spots(y => I.Local(l, d, g, x, y)), +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +hg: Grew(l, m, c, L.Call{node, w, t, under, root, True{}, runs, ans, parts, away}), +hn: New(l, c), +v: L.Who, +s: Side.at(l, m, w, t, c, v), +k: U32, +e: {L.Who.is_same(w, v) == False{} : Bool}, hr: {I.is_with(runs, v) == False{} : Bool}) -> {Ta.role4(d, m, v, k) == Ta.role4(d, l, v, k) : Ta.Four}:
  Ta.four.eq(I.role.got(d, m, v, k), I.role.got(d, l, v, k), I.role.sent(d, m, v, k), I.role.sent(d, l, v, k), I.role.open(d, m, v, k), I.role.open(d, l, v, k), I.role.work(d, m, v, k), I.role.work(d, l, v, k), got(l, m, w, t, c, v, s, d, k), sent(l, m, w, t, c, v, s, d, k), by.other(Ro.Open, l, m, d, g, x, old, c, node, w, t, under, root, runs, ans, parts, away, hg, hn, v, s, k, e, (+z) => I.opened(L.Call.under(z), I.offer(d, z)), z1 => z2 => z3 => z4 => z5 => z6 => z7 => z8 => z9 => z10 => {==}, z1 => z2 => z3 => z4 => z5 => z6 => z7 => z8 => z9 => z10 => {==}, z1 => z2 => z3 => z4 => z5 => z6 => z7 => z8 => z9 => z10 => {==}), work(l, m, d, g, x, old, c, node, w, t, under, root, runs, ans, parts, away, hg, hn, v, k, hr))

def out.other(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +old: W.Spots(y => I.Local(l, d, g, x, y)), +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +hg: Grew(l, m, c, L.Call{node, w, t, under, root, True{}, runs, ans, parts, away}), +hn: New(l, c), +s: Side.at(l, m, w, t, c, L.Who.out{}), +k: U32, +e: {L.Who.is_same(w, L.Who.out{}) == False{} : Bool}, hr: {I.is_with(runs, L.Who.out{}) == False{} : Bool}) -> {Ta.out4(d, m, k) == Ta.out4(d, l, k) : Ta.Four}:
  Ta.four.eq(I.out.got(d, m, k), I.out.got(d, l, k), I.out.sent(d, m, k), I.out.sent(d, l, k), I.out.open(d, m, k), I.out.open(d, l, k), I.out.work(d, m, k), I.out.work(d, l, k),
    sent(l, m, w, t, c, L.Who.out{}, s, d, k), got(l, m, w, t, c, L.Who.out{}, s, d, k), out.open(l, m, d, g, x, old, c, node, w, t, under, root, runs, ans, parts, away, hg, hn, k, hr), by.other(Pa.Offer, l, m, d, g, x, old, c, node, w, t, under, root, runs, ans, parts, away, hg, hn, L.Who.out{}, s, k, e, z => I.offer(d, z), z1 => z2 => z3 => z4 => z5 => z6 => z7 => z8 => z9 => z10 => {==}, z1 => z2 => z3 => z4 => z5 => z6 => z7 => z8 => z9 => z10 => {==}, z1 => z2 => z3 => z4 => z5 => z6 => z7 => z8 => z9 => z10 => {==}))

# LAW: another side sees nothing
def other.side(v: L.Who, +l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +old: W.Spots(y => I.Local(l, d, g, x, y)), +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +hg: Grew(l, m, c, L.Call{node, w, t, under, root, True{}, runs, ans, parts, away}), +hn: New(l, c), +s: Side.at(l, m, w, t, c, v), +k: U32, +e: {L.Who.is_same(w, v) == False{} : Bool}, hr: {I.is_with(runs, v) == False{} : Bool}) -> Ta.Same.at(d, l, m, v, k):
  match v:
    case L.Who.one{}:
      role.other(l, m, d, g, x, old, c, node, w, t, under, root, runs, ans, parts, away, hg, hn, L.Who.one{}, s, k, e, hr)
    case L.Who.two{}:
      role.other(l, m, d, g, x, old, c, node, w, t, under, root, runs, ans, parts, away, hg, hn, L.Who.two{}, s, k, e, hr)
    case L.Who.out{}:
      out.other(l, m, d, g, x, old, c, node, w, t, under, root, runs, ans, parts, away, hg, hn, s, k, e, hr)

# what w sees: its offer o with the ticket t
def offered(w: L.Who, z: Ta.Four, b: Bool, under: Maybe<&2, U32>, o: Pa.Offer) -> Ta.Four:
  match w z:
    case L.Who.one{} Ta.Four{a, s, p, q}:
      Ta.Four{a, s, Tb.pick(Ro.Open, b, Some{Ro.Open{under, o}}, p), q}
    case L.Who.two{} Ta.Four{a, s, p, q}:
      Ta.Four{a, s, Tb.pick(Ro.Open, b, Some{Ro.Open{under, o}}, p), q}
    case L.Who.out{} Ta.Four{a, s, p, q}:
      Ta.Four{a, s, p, Tb.pick(Pa.Offer, b, Some{o}, q)}

def role.own(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +old: W.Spots(y => I.Local(l, d, g, x, y)), +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +hg: Grew(l, m, c, L.Call{node, w, t, under, root, True{}, runs, ans, parts, away}), +hn: New(l, c), +s: Side.at(l, m, w, t, c, w), +k: U32, +o: Pa.Offer, +ho: {I.offer(d, L.Call{node, w, t, under, root, True{}, runs, ans, parts, away}) == Some{o} : Maybe<&2, Pa.Offer>}, hr: {I.is_with(runs, w) == False{} : Bool}) ->
  {Ta.role4(d, m, w, k) == Ta.Four{I.role.got(d, l, w, k), I.role.sent(d, l, w, k), Tb.pick(Ro.Open, U32.is_eq(t, k), Some{Ro.Open{under, o}}, I.role.open(d, l, w, k)), I.role.work(d, l, w, k)} : Ta.Four}:
  Ta.four.eq(I.role.got(d, m, w, k), I.role.got(d, l, w, k), I.role.sent(d, m, w, k), I.role.sent(d, l, w, k), I.role.open(d, m, w, k), Tb.pick(Ro.Open, U32.is_eq(t, k), Some{Ro.Open{under, o}}, I.role.open(d, l, w, k)), I.role.work(d, m, w, k), I.role.work(d, l, w, k),
    got(l, m, w, t, c, w, s, d, k), sent(l, m, w, t, c, w, s, d, k),
    (%Equal.cong(Maybe<&2, Pa.Offer>, Maybe<&2, Ro.Open>, z => I.opened(under, z), I.offer(d, L.Call{node, w, t, under, root, True{}, runs, ans, parts, away}), Some{o}, ho) : {I.role.open(d, m, w, k) == Tb.pick(Ro.Open, U32.is_eq(t, k), _, I.role.open(d, l, w, k)) : Maybe<&2, Ro.Open>}; by.own(Ro.Open, l, m, d, g, x, old, c, node, w, t, under, root, runs, ans, parts, away, hg, hn, s, k, (+z) => I.opened(L.Call.under(z), I.offer(d, z)), z1 => z2 => z3 => z4 => z5 => z6 => z7 => z8 => z9 => z10 => {==}, z1 => z2 => z3 => z4 => z5 => z6 => z7 => z8 => z9 => z10 => {==}, z1 => z2 => z3 => z4 => z5 => z6 => z7 => z8 => z9 => z10 => {==}, z1 => z2 => z3 => z4 => z5 => z6 => z7 => z8 => z9 => z10 => {==}, z1 => z2 => z3 => z4 => z5 => z6 => z7 => z8 => z9 => z10 => {==}, z1 => z2 => z3 => z4 => z5 => z6 => z7 => z8 => z9 => z10 => {==})), work(l, m, d, g, x, old, c, node, w, t, under, root, runs, ans, parts, away, hg, hn, w, k, hr))

def out.own(+l: L.Link, +m: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +old: W.Spots(y => I.Local(l, d, g, x, y)), +c: U32, +node: U32, +w: L.Who, +t: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +runs: L.Runs, +ans: L.Answer, +parts: L.Marks(), +away: L.Marks(), +hg: Grew(l, m, c, L.Call{node, w, t, under, root, True{}, runs, ans, parts, away}), +hn: New(l, c), +s: Side.at(l, m, w, t, c, w), +k: U32, +o: Pa.Offer, +ho: {I.offer(d, L.Call{node, w, t, under, root, True{}, runs, ans, parts, away}) == Some{o} : Maybe<&2, Pa.Offer>}, hr: {I.is_with(runs, L.Who.out{}) == False{} : Bool}, +ew: {w == L.Who.out{} : L.Who}) ->
  {Ta.out4(d, m, k) == Ta.Four{I.out.got(d, l, k), I.out.sent(d, l, k), I.out.open(d, l, k), Tb.pick(Pa.Offer, U32.is_eq(t, k), Some{o}, I.out.work(d, l, k))} : Ta.Four}:
  Ta.four.eq(I.out.got(d, m, k), I.out.got(d, l, k), I.out.sent(d, m, k), I.out.sent(d, l, k), I.out.open(d, m, k), I.out.open(d, l, k), I.out.work(d, m, k), Tb.pick(Pa.Offer, U32.is_eq(t, k), Some{o}, I.out.work(d, l, k)),
    (%ew : {I.role.sent(d, m, _, k) == I.role.sent(d, l, _, k) : Maybe<&2, Bo.Item>}; sent(l, m, w, t, c, w, s, d, k)), (%ew : {I.role.got(d, m, _, k) == I.role.got(d, l, _, k) : Maybe<&2, Bo.Item>}; got(l, m, w, t, c, w, s, d, k)), out.open(l, m, d, g, x, old, c, node, w, t, under, root, runs, ans, parts, away, hg, hn, k, hr),
    (%ho : {I.out.work(d, m, k) == Tb.pick(Pa.Offer, U32.is_eq(t, k), _, I.out.work(d, l, k)) : Maybe<&2, Pa.Offer>};
      %ew : {I.by(U32, Pa.Offer, Tr.Tree.get(~U32, L.Side.open(L.Link.side(m, _)), k), i => Tc.ask(Pa.Offer, m, i, z => I.offer(d, z))) == Tb.pick(Pa.Offer, U32.is_eq(t, k), I.offer(d, L.Call{node, w, t, under, root, True{}, runs, ans, parts, away}), I.by(U32, Pa.Offer, Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, _)), k), i => Tc.ask(Pa.Offer, l, i, z => I.offer(d, z)))) : Maybe<&2, Pa.Offer>};
      by.own(Pa.Offer, l, m, d, g, x, old, c, node, w, t, under, root, runs, ans, parts, away, hg, hn, s, k, z => I.offer(d, z), z1 => z2 => z3 => z4 => z5 => z6 => z7 => z8 => z9 => z10 => {==}, z1 => z2 => z3 => z4 => z5 => z6 => z7 => z8 => z9 => z10 => {==}, z1 => z2 => z3 => z4 => z5 => z6 => z7 => z8 => z9 => z10 => {==}, z1 => z2 => z3 => z4 => z5 => z6 => z7 => z8 => z9 => z10 => {==}, z1 => z2 => z3 => z4 => z5 => z6 => z7 => z8 => z9 => z10 => {==}, z1 => z2 => z3 => z4 => z5 => z6 => z7 => z8 => z9 => z10 => {==})))
