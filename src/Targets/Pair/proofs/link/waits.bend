# How a row ends the wait of a role
# =================================
#
# Written by mkwaits.py. A role that waits gets a row only when a command of it ends the wait. Here: the link knows which commands do.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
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
import ./opens.bend as Op
import ./traces.bend as Tc
import ./stops.bend as St
import ./sees.bend as Se

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# Fewer offers
# ------------

# what is open in os2 is open in os
def Fewer(-os: Ro.Table(Ro.Open), -os2: Ro.Table(Ro.Open)) -> Data:
  Ev.Every(k => So(Tt.so(Ro.Opens.have(os2, k), Ro.Opens.have(os, k))))

def so.out(a: Bool, -b: Bool, h: So(Tt.so(a, b)), g: So(a)) -> So(b):
  match a:
    case True{}:
      h
    case False{}:
      K.ff(So(b), g)

def so.in(a: Bool, b: Bool, h: So(a) -> So(b)) -> So(Tt.so(a, b)):
  match a:
    case True{}:
      h({==})
    case False{}:
      {==}

def and.in(a: Bool, -b: Bool, h: So(a), g: So(b)) -> So(a && b):
  match a:
    case True{}:
      g
    case False{}:
      K.ff(So(False{}), h)

def and.l(a: Bool, -b: Bool, h: So(a && b)) -> So(a):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def and.r(a: Bool, -b: Bool, h: So(a && b)) -> So(b):
  match a:
    case True{}:
      h
    case False{}:
      K.ff(So(b), h)

def or.r(a: Bool, -b: Bool, h: So(b)) -> So(a || b):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def not.in(a: Bool, h: So(a) -> {False{} == True{} : Bool}) -> So(Bool.not(a)):
  match a:
    case True{}:
      h({==})
    case False{}:
      {==}

def not.out(a: Bool, h: So(Bool.not(a)), g: So(a)) -> {False{} == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      g

def all.fewer(ts: L.Us(), +os: Ro.Table(Ro.Open), +os2: Ro.Table(Ro.Open), +f: Fewer(os, os2), +h: So(Ro.Opens.have_all(ts, os2))) -> So(Ro.Opens.have_all(ts, os)):
  match ts:
    case Nil{}:
      {==}
    case Con{+k, +r}:
      and.in(Ro.Opens.have(os, k), Ro.Opens.have_all(r, os), so.out(Ro.Opens.have(os2, k), Ro.Opens.have(os, k), Ev.out(j => So(Tt.so(Ro.Opens.have(os2, j), Ro.Opens.have(os, j))), f, k), and.l(Ro.Opens.have(os2, k), Ro.Opens.have_all(r, os2), h)),
        all.fewer(r, os, os2, f, and.r(Ro.Opens.have(os2, k), Ro.Opens.have_all(r, os2), h)))

# LAW: a wait that is over stays over
def over.fewer(w: Ro.Wait, +os: Ro.Table(Ro.Open), +os2: Ro.Table(Ro.Open), +f: Fewer(os, os2), h: So(Ro.Wait.is_over(w, os))) -> So(Ro.Wait.is_over(w, os2)):
  match w:
    case Ro.Wait.none{}:
      {==}
    case Ro.Wait.begin{}:
      h
    case Ro.Wait.response{}:
      h
    case Ro.Wait.any{+ts}:
      not.in(Ro.Opens.have_all(ts, os2), g => not.out(Ro.Opens.have_all(ts, os), h, all.fewer(ts, os, os2, f, g)))

type Del is Data:
  Del{os: Ro.Table(Ro.Open), j: U32}

def pick.so(-A: Data, b: Bool, m: Maybe<&2, A>) -> So(Tt.so(Maybe.is_some(&2, A, Tb.pick(A, b, None{}, m)), Maybe.is_some(&2, A, m))):
  match b m:
    case True{} _:
      {==}
    case False{} None{}:
      {==}
    case False{} Some{_}:
      {==}

def so.some(b: Bool) -> So(Tt.so(b, True{})):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def left.so(m: Maybe<&2, Ro.Open>, +t: U32) -> So(Tt.so(Maybe.is_some(&2, Ro.Open, Op.left(m, t)), Maybe.is_some(&2, Ro.Open, m))):
  match m:
    case None{}:
      {==}
    case Some{+o}:
      so.some(Maybe.is_some(&2, Ro.Open, Op.left(Some{o}, t)))

def del.know(q: Del) -> Data:
  Unit

def del.goal(q: Del, +k: U32) -> Data:
  match q:
    case Del{+os, +j}:
      So(Tt.so(Ro.Opens.have(Ro.Table.del(~Ro.Open, os, j), k), Ro.Opens.have(os, k)))

def del.each(+q: Del, +h: del.know(q), +k: U32) -> del.goal(q, k):
  match q:
    case Del{+os, +j}:
      %Equal.sym(Maybe<&2, Ro.Open>, Ro.Table.get(~Ro.Open, Ro.Table.del(~Ro.Open, os, j), k), Tb.pick(Ro.Open, U32.is_eq(j, k), None{}, Ro.Table.get(~Ro.Open, os, k)), Tb.table.del(~Ro.Open, os, j, k)) : So(Tt.so(Maybe.is_some(&2, Ro.Open, _), Ro.Opens.have(os, k)))
      pick.so(Ro.Open, U32.is_eq(j, k), Ro.Table.get(~Ro.Open, os, k))

def fewer.del(+os: Ro.Table(Ro.Open), +j: U32) -> Fewer(os, Ro.Table.del(~Ro.Open, os, j)):
  Ev.in(~Del, ~del.know, ~del.goal, ~del.each, Del{os, j}, Unit{})

def without.know(q: Del) -> Data:
  match q:
    case Del{os, _}:
      Op.Once(~Ro.Open, os)

def without.goal(q: Del, +k: U32) -> Data:
  match q:
    case Del{+os, +j}:
      So(Tt.so(Ro.Opens.have(Ro.Opens.without(os, j), k), Ro.Opens.have(os, k)))

def without.each(+q: Del, +h: without.know(q), +k: U32) -> without.goal(q, k):
  match q:
    case Del{+os, +j}:
      %Equal.sym(Maybe<&2, Ro.Open>, Op.Got(Ro.Opens.without(os, j), k), Op.left(Op.Got(os, k), j), Op.without(os, j, k, h)) : So(Tt.so(Maybe.is_some(&2, Ro.Open, _), Ro.Opens.have(os, k)))
      left.so(Ro.Table.get(~Ro.Open, os, k), j)

def fewer.without(+os: Ro.Table(Ro.Open), +j: U32, +h: Op.Once(~Ro.Open, os)) -> Fewer(os, Ro.Opens.without(os, j)):
  Ev.in(~Del, ~without.know, ~without.goal, ~without.each, Del{os, j}, h)

# The end of an offer that is waited for
# --------------------------------------

def not.all.at(b: Bool, +k: U32, +r: L.Us(), +os: Ro.Table(Ro.Open), +j: U32, e: {U32.is_eq(k, j) == b : Bool}, h: So(b || I.has(r, j)), n: So(Bool.not(Ro.Opens.have(os, j))), ih: So(I.has(r, j)) -> So(Bool.not(Ro.Opens.have_all(r, os)))) -> So(Bool.not(Ro.Opens.have(os, k) && Ro.Opens.have_all(r, os))):
  match b:
    case True{}:
      not.in(Ro.Opens.have(os, k) && Ro.Opens.have_all(r, os), g => not.out(Ro.Opens.have(os, j), n, (%Q.eq.of(k, j, e) : So(Ro.Opens.have(os, _)); and.l(Ro.Opens.have(os, k), Ro.Opens.have_all(r, os), g))))
    case False{}:
      not.in(Ro.Opens.have(os, k) && Ro.Opens.have_all(r, os), g => not.out(Ro.Opens.have_all(r, os), ih(h), and.r(Ro.Opens.have(os, k), Ro.Opens.have_all(r, os), g)))

def not.all(ts: L.Us(), +os: Ro.Table(Ro.Open), +j: U32, h: So(I.has(ts, j)), +n: So(Bool.not(Ro.Opens.have(os, j)))) -> So(Bool.not(Ro.Opens.have_all(ts, os))):
  match ts:
    case Nil{}:
      K.ff(So(Bool.not(Ro.Opens.have_all(Nil{}, os))), h)
    case Con{+k, +r}:
      not.all.at(U32.is_eq(k, j), k, r, os, j, {==}, h, n, g => not.all(r, os, j, g, n))

def one.has.at(b: Bool, +x: U32, +y: U32, +xs: L.Us(), +ys: L.Us(), +j: U32, e: {U32.is_eq(x, j) == b : Bool}, h: So(U32.is_eq(x, y)), g: So(b || I.has(xs, j)), ih: So(I.has(xs, j)) -> So(I.has(ys, j))) -> So(U32.is_eq(y, j) || I.has(ys, j)):
  match b:
    case True{}:
      %Q.eq.of(x, y, h) : So(U32.is_eq(_, j) || I.has(ys, j))
      %Equal.sym(Bool, U32.is_eq(x, j), True{}, e) : So(_ || I.has(ys, j))
      {==}
    case False{}:
      or.r(U32.is_eq(y, j), I.has(ys, j), ih(g))

def one.has(a: L.Us(), b: L.Us(), +j: U32, h: So(I.Us.are_one(a, b)), g: So(I.has(a, j))) -> So(I.has(b, j)):
  match a b:
    case Nil{} _:
      K.ff(So(I.has(b, j)), g)
    case Con{+x, +xs} Nil{}:
      K.ff(So(False{}), h)
    case Con{+x, +xs} Con{+y, +ys}:
      +h1 = {h : So(U32.is_eq(x, y) && I.Us.are_one(xs, ys))}
      one.has.at(U32.is_eq(x, j), x, y, xs, ys, j, {==}, and.l(U32.is_eq(x, y), I.Us.are_one(xs, ys), h1), g, r => one.has(xs, ys, j, and.r(U32.is_eq(x, y), I.Us.are_one(xs, ys), h1), r))

# the ticket of a call
def tick.of(+l: L.Link, c: U32) -> U32:
  Maybe.default(&2, U32, I.by(L.Call, U32, I.call(l, c), x => Some{L.Call.t(x)}), 0)

def tickets.acc(cs: L.Us(), +l: L.Link, +ts: L.Us(), +j: U32, h: So(I.has(ts, j))) -> So(I.has(I.tickets(cs, l, ts), j)):
  match cs:
    case Nil{}:
      h
    case Con{+c, +r}:
      tickets.acc(r, l, Con{tick.of(l, c), ts}, j, or.r(U32.is_eq(tick.of(l, c), j), I.has(ts, j), h))

def tickets.at(b: Bool, +k: U32, +r: L.Us(), +l: L.Link, +ts: L.Us(), +j: U32, +c: U32, ek: {U32.is_eq(k, c) == b : Bool}, h: So(b || I.has(r, c)), +e: So(U32.is_eq(tick.of(l, c), j)), ih: So(I.has(r, c)) -> So(I.has(I.tickets(r, l, Con{tick.of(l, k), ts}), j))) -> So(I.has(I.tickets(r, l, Con{tick.of(l, k), ts}), j)):
  match b:
    case True{}:
      tickets.acc(r, l, Con{tick.of(l, k), ts}, j, (%Equal.sym(U32, k, c, Q.eq.of(k, c, ek)) : So(U32.is_eq(tick.of(l, _), j) || I.has(ts, j)); %Equal.sym(Bool, U32.is_eq(tick.of(l, c), j), True{}, e) : So(_ || I.has(ts, j)); {==}))
    case False{}:
      ih(h)

def tickets.has(cs: L.Us(), +l: L.Link, +ts: L.Us(), +j: U32, +c: U32, h: So(I.has(cs, c)), +e: So(U32.is_eq(tick.of(l, c), j))) -> So(I.has(I.tickets(cs, l, ts), j)):
  match cs:
    case Nil{}:
      K.ff(So(I.has(I.tickets(Nil{}, l, ts), j)), h)
    case Con{+k, +r}:
      tickets.at(U32.is_eq(k, c), k, r, l, ts, j, c, {==}, h, e, g => tickets.has(r, l, Con{tick.of(l, k), ts}, j, c, g, e))

# the answer to the offer with the ticket j ends the wait
def Named(w: Ro.Wait, +j: U32) -> Data:
  match w:
    case Ro.Wait.any{ts}:
      So(I.has(ts, j))
    case _:
      Empty

def over.named(w: Ro.Wait, +os: Ro.Table(Ro.Open), +j: U32, h: Named(w, j), +n: So(Bool.not(Ro.Opens.have(os, j)))) -> So(Ro.Wait.is_over(w, os)):
  match w:
    case Ro.Wait.any{+ts}:
      not.all(ts, os, j, h, n)
    case Ro.Wait.none{}:
      {==}
    case Ro.Wait.begin{}:
      Empty.absurd(So(False{}), h)
    case Ro.Wait.response{}:
      Empty.absurd(So(False{}), h)

def named.of(x: L.Wait, y: Ro.Wait, +os: Ro.Table(Ro.Open), +l: L.Link, +j: U32, +c: U32, h: So(I.is.waiting(False{}, x, y, os, l)), +e: So(U32.is_eq(tick.of(l, c), j)), +o: So(Ro.Opens.have(os, j)), hn: So(L.Wait.is_any(x) || I.has(I.Wait.names(x), c))) -> Named(y, j):
  match x y:
    case L.Wait.none{} _:
      K.ff(Named(y, j), hn)
    case L.Wait.user{} _:
      K.ff(Named(y, j), hn)
    case L.Wait.named{+cs, _} Ro.Wait.none{}:
      K.ff(Empty, h)
    case L.Wait.named{+cs, _} Ro.Wait.begin{}:
      K.ff(Empty, h)
    case L.Wait.named{+cs, _} Ro.Wait.response{}:
      K.ff(Empty, h)
    case L.Wait.any{} Ro.Wait.none{}:
      K.ff(Empty, h)
    case L.Wait.any{} Ro.Wait.begin{}:
      K.ff(Empty, h)
    case L.Wait.any{} Ro.Wait.response{}:
      K.ff(Empty, h)
    case L.Wait.named{+cs, _} Ro.Wait.any{+ts}:
      one.has(I.tickets(cs, l, Nil{}), ts, j, and.r(L.Us.are(cs), I.Us.are_one(I.tickets(cs, l, Nil{}), ts), h), tickets.has(cs, l, Nil{}, j, c, hn, e))
    case L.Wait.any{} Ro.Wait.any{+ts}:
      one.has(Ro.Opens.names(os), ts, j, and.r(L.Us.are(ts), I.Us.are_one(Ro.Opens.names(os), ts), h), (%Equal.sym(Bool, I.has(Ro.Opens.names(os), j), Ro.Opens.have(os, j), Op.names(os, j)) : So(_); o))

# The same wait after a step
# --------------------------

def tick.see(m: Maybe<&2, L.Call>, h: So(I.there(L.Call, m, x => L.Call.is_open(x)))) -> {I.by(L.Call, U32, m, x => Some{L.Call.t(x)}) == I.by(Tc.Opn, U32, I.by(L.Call, Tc.Opn, m, Tc.Call.opn), Se.Opn.t) : Maybe<&2, U32>}:
  Se.ticket.call(m, h)

# the calls cs are open in l and in m, and there the same offers
def Stay(cs: L.Us(), -l: L.Link, -m: L.Link) -> Data:
  match cs:
    case Nil{}:
      Unit
    case Con{+c, r}:
      K.P2(K.P2({I.c.open(l, c) == True{} : Bool}, {I.c.open(m, c) == True{} : Bool}), K.P2({Tc.opn(m, c) == Tc.opn(l, c) : Maybe<&2, Tc.Opn>}, Stay(r, l, m)))

def tick.stay(+l: L.Link, +m: L.Link, +c: U32, ho: So(I.c.open(l, c)), hm: So(I.c.open(m, c)), e: {Tc.opn(m, c) == Tc.opn(l, c) : Maybe<&2, Tc.Opn>}) -> {tick.of(m, c) == tick.of(l, c) : U32}:
  %Equal.sym(Maybe<&2, U32>, I.by(L.Call, U32, I.call(m, c), x => Some{L.Call.t(x)}), I.by(Tc.Opn, U32, Tc.opn(m, c), Se.Opn.t), Se.ticket.call(I.call(m, c), hm)) : {Maybe.default(&2, U32, _, 0) == tick.of(l, c) : U32}
  %Equal.sym(Maybe<&2, U32>, I.by(L.Call, U32, I.call(l, c), x => Some{L.Call.t(x)}), I.by(Tc.Opn, U32, Tc.opn(l, c), Se.Opn.t), Se.ticket.call(I.call(l, c), ho)) : {Maybe.default(&2, U32, I.by(Tc.Opn, U32, Tc.opn(m, c), Se.Opn.t), 0) == Maybe.default(&2, U32, _, 0) : U32}
  Equal.cong(Maybe<&2, Tc.Opn>, U32, z => Maybe.default(&2, U32, I.by(Tc.Opn, U32, z, Se.Opn.t), 0), Tc.opn(m, c), Tc.opn(l, c), e)

def tickets.stay(cs: L.Us(), +l: L.Link, +m: L.Link, +ts: L.Us(), h: Stay(cs, l, m)) -> {I.tickets(cs, m, ts) == I.tickets(cs, l, ts) : L.Us()}:
  match cs h:
    case Nil{} _:
      {==}
    case Con{+c, +r} Tuple{Tuple{a, b}, Tuple{e, h2}}:
      %Equal.sym(U32, tick.of(m, c), tick.of(l, c), tick.stay(l, m, c, a, b, e)) : {I.tickets(r, m, Con{_, ts}) == I.tickets(r, l, Con{tick.of(l, c), ts}) : L.Us()}
      tickets.stay(r, l, m, Con{tick.of(l, c), ts}, h2)

def waiting.eq(runs: Bool, x: L.Wait, y: Ro.Wait, +os: Ro.Table(Ro.Open), +l: L.Link, +m: L.Link, +e: {I.tickets(I.Wait.names(x), m, Nil{}) == I.tickets(I.Wait.names(x), l, Nil{}) : L.Us()}, h: So(I.is.waiting(runs, x, y, os, l))) -> So(I.is.waiting(runs, x, y, os, m)):
  match runs x y:
    case True{} _ Ro.Wait.none{}:
      h
    case True{} _ Ro.Wait.begin{}:
      h
    case True{} _ Ro.Wait.response{}:
      h
    case True{} _ Ro.Wait.any{+ts}:
      h
    case False{} L.Wait.none{} Ro.Wait.none{}:
      h
    case False{} L.Wait.none{} Ro.Wait.begin{}:
      h
    case False{} L.Wait.none{} Ro.Wait.response{}:
      h
    case False{} L.Wait.none{} Ro.Wait.any{+ts}:
      h
    case False{} L.Wait.user{} Ro.Wait.none{}:
      h
    case False{} L.Wait.user{} Ro.Wait.begin{}:
      h
    case False{} L.Wait.user{} Ro.Wait.response{}:
      h
    case False{} L.Wait.user{} Ro.Wait.any{+ts}:
      h
    case False{} L.Wait.named{+cs, _} Ro.Wait.none{}:
      h
    case False{} L.Wait.named{+cs, _} Ro.Wait.begin{}:
      h
    case False{} L.Wait.named{+cs, _} Ro.Wait.response{}:
      h
    case False{} L.Wait.named{+cs, _} Ro.Wait.any{+ts}:
      %Equal.sym(L.Us(), I.tickets(cs, m, Nil{}), I.tickets(cs, l, Nil{}), e) : So(L.Us.are(cs) && I.Us.are_one(_, ts))
      h
    case False{} L.Wait.any{} Ro.Wait.none{}:
      h
    case False{} L.Wait.any{} Ro.Wait.begin{}:
      h
    case False{} L.Wait.any{} Ro.Wait.response{}:
      h
    case False{} L.Wait.any{} Ro.Wait.any{+ts}:
      h

# LAW: the calls that a role waits for are still open
def waiting.stay(+runs: Bool, +x: L.Wait, +y: Ro.Wait, +os: Ro.Table(Ro.Open), +l: L.Link, +m: L.Link, +hs: Stay(I.Wait.names(x), l, m), h: So(I.is.waiting(runs, x, y, os, l))) -> So(I.is.waiting(runs, x, y, os, m)):
  waiting.eq(runs, x, y, os, l, m, tickets.stay(I.Wait.names(x), l, m, Nil{}, hs), h)

def tickets.calls(cs: L.Us(), +l: L.Link, +m: L.Link, +ts: L.Us(), +e: {L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}) -> {I.tickets(cs, m, ts) == I.tickets(cs, l, ts) : L.Us()}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +r}:
      %Equal.sym(U32, tick.of(m, c), tick.of(l, c), Equal.cong(L.Dict(L.Call), U32, z => Maybe.default(&2, U32, I.by(L.Call, U32, Tr.Tree.get(~L.Call, z, c), x => Some{L.Call.t(x)}), 0), L.Link.calls(m), L.Link.calls(l), e)) : {I.tickets(r, m, Con{_, ts}) == I.tickets(r, l, Con{tick.of(l, c), ts}) : L.Us()}
      tickets.calls(r, l, m, Con{tick.of(l, c), ts}, e)

# LAW: nothing changed for the calls
def waiting.calls(+runs: Bool, +x: L.Wait, +y: Ro.Wait, +os: Ro.Table(Ro.Open), +l: L.Link, +m: L.Link, +e: {L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}, h: So(I.is.waiting(runs, x, y, os, l))) -> So(I.is.waiting(runs, x, y, os, m)):
  waiting.eq(runs, x, y, os, l, m, tickets.calls(I.Wait.names(x), l, m, Nil{}, e), h)
