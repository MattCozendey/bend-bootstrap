# The calls that a role waits for by their names
# ==============================================
#
# Waits.of looks each ticket up. Each call that it names is open and of w, and the calls that have their answer are first.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/taut.bend as Tt
import ../../read.bend as Rd
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./atoms.bend as At
import ./sees.bend as Se
import ./traces.bend as Tc
import ./talks.bend as Ta
import ./row_shut.bend as Rh
import ./waits.bend as Wt
import ./build.bend as Nb

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# What it says of each call
# -------------------------

def P4(a: Bool, b: Bool, c: Bool, d: Bool) -> Data:
  K.P2(So(a), K.P2(So(b), K.P2(So(c), So(d))))

def Named(+l: L.Link, +w: L.Who, +cs: L.Us(), +aw: L.Marks(), +fi: L.Us(), +j: U32) -> Data:
  P4(Tt.so(I.has(cs, j), L.Dict.has(~Unit, aw, j) && (I.c.open(l, j) && (I.c.from(l, j, w) && Tt.so(I.c.silent(l, j) && I.c.near(l, j), I.has(cs, j))))), Tt.so(L.Dict.has(~Unit, aw, j), I.has(cs, j)),
    Tt.so(I.has(fi, j), L.Dict.has(~Unit, aw, j)), Tt.so(L.Dict.has(~Unit, aw, j) && Bool.not(I.c.silent(l, j)), I.has(fi, j)))

type Bag is Data:
  Bag{l: L.Link, w: L.Who, x: L.Waits, c: U32, here: Bool}

def bag.know(+q: Bag) -> Data:
  match q:
    case Bag{+l, +w, L.Waits{+cs, +aw, +fi}, +c, +h}:
      K.P2(Ev.Every(j => Named(l, w, cs, aw, fi, j)), K.P2(So(I.c.open(l, c)), K.P2(So(I.c.from(l, c, w)), {h == Bool.not(I.c.silent(l, c)) : Bool})))

def bag.goal(q: Bag, +j: U32) -> Data:
  match q:
    case Bag{+l, +w, L.Waits{+cs, +aw, +fi}, +c, +h}:
      Named(l, w, Con{c, cs}, L.Marks.add(aw, c), Rd.Us.if(h, c, fi), j)

# with the marks looked up
def With(+l: L.Link, +w: L.Who, +cs: L.Us(), +v: Bool, +b: Bool, +fi: L.Us(), +h: Bool, +c: U32, +j: U32) -> Data:
  P4(Tt.so(b || I.has(cs, j), Tt.pick(b, True{}, v) && (I.c.open(l, j) && (I.c.from(l, j, w) && Tt.so(I.c.silent(l, j) && I.c.near(l, j), b || I.has(cs, j))))), Tt.so(Tt.pick(b, True{}, v), b || I.has(cs, j)),
    Tt.so(I.has(Rd.Us.if(h, c, fi), j), Tt.pick(b, True{}, v)), Tt.so(Tt.pick(b, True{}, v) && Bool.not(I.c.silent(l, j)), I.has(Rd.Us.if(h, c, fi), j)))

def so.all(a: Bool) -> So(Tt.so(a, True{})):
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def two(a: Bool, b: Bool, +s: Bool, ha: So(a), hb: So(b)) -> So(True{} && (a && (b && Tt.so(s, True{})))):
  match a b:
    case True{} True{}:
      so.all(s)
    case True{} False{}:
      hb
    case False{} _:
      ha

def first.if(b: Bool, h: Bool, +c: U32, +fi: L.Us(), +j: U32, eb: {U32.is_eq(c, j) == b : Bool}) -> {I.has(Rd.Us.if(h, c, fi), j) == Tt.pick(h, b || I.has(fi, j), I.has(fi, j)) : Bool}:
  match h:
    case True{}:
      %eb : {U32.is_eq(c, j) || I.has(fi, j) == _ || I.has(fi, j) : Bool}
      {==}
    case False{}:
      {==}

def heard(s: Bool, h: Bool, -f: Bool, e: {h == Bool.not(s) : Bool}) -> So(Tt.so(Bool.not(s), Tt.pick(h, True{}, f))):
  match s h:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      K.ff(So(Tt.so(True{}, f)), e)

def pick.same(h: Bool, -a: Bool) -> {Tt.pick(h, a, a) == a : Bool}:
  match h:
    case True{}:
      {==}
    case False{}:
      {==}

def with.if(b: Bool, +l: L.Link, +w: L.Who, +cs: L.Us(), +aw: L.Marks(), +fi: L.Us(), +h: Bool, +c: U32, +j: U32, +eb: {U32.is_eq(c, j) == b : Bool}, n: Named(l, w, cs, aw, fi, j), +ho: So(I.c.open(l, c)), +hf: So(I.c.from(l, c, w)), +hh: {h == Bool.not(I.c.silent(l, c)) : Bool}) ->
  With(l, w, cs, L.Dict.has(~Unit, aw, j), b, fi, h, c, j):
  match b n:
    case True{} _:
      +e = {Q.eq.of(c, j, eb) : {c == j : U32}}
      +o = {(%e : So(I.c.open(l, _)); ho) : So(I.c.open(l, j))}
      +f = {(%e : So(I.c.from(l, _, w)); hf) : So(I.c.from(l, j, w))}
      +g = {(%e : {h == Bool.not(I.c.silent(l, _)) : Bool}; hh) : {h == Bool.not(I.c.silent(l, j)) : Bool}}
      Tuple{two(I.c.open(l, j), I.c.from(l, j, w), I.c.silent(l, j) && I.c.near(l, j), o, f), Tuple{{==}, Tuple{so.all(I.has(Rd.Us.if(h, c, fi), j)),
        (%Equal.sym(Bool, I.has(Rd.Us.if(h, c, fi), j), Tt.pick(h, True{}, I.has(fi, j)), first.if(True{}, h, c, fi, j, eb)) : So(Tt.so(Bool.not(I.c.silent(l, j)), _)); heard(I.c.silent(l, j), h, I.has(fi, j), g))}}}
    case False{} Tuple{n1, Tuple{n2, Tuple{n3, n4}}}:
      +e = {Equal.trans(Bool, I.has(Rd.Us.if(h, c, fi), j), Tt.pick(h, I.has(fi, j), I.has(fi, j)), I.has(fi, j), first.if(False{}, h, c, fi, j, eb), pick.same(h, I.has(fi, j))) : {I.has(Rd.Us.if(h, c, fi), j) == I.has(fi, j) : Bool}}
      Tuple{n1, Tuple{n2, Tuple{(%Equal.sym(Bool, I.has(Rd.Us.if(h, c, fi), j), I.has(fi, j), e) : So(Tt.so(_, L.Dict.has(~Unit, aw, j))); n3),
        (%Equal.sym(Bool, I.has(Rd.Us.if(h, c, fi), j), I.has(fi, j), e) : So(Tt.so(L.Dict.has(~Unit, aw, j) && Bool.not(I.c.silent(l, j)), _)); n4)}}}

def bag.each(+q: Bag, +hs: bag.know(q), +j: U32) -> bag.goal(q, j):
  match q hs:
    case Bag{+l, +w, L.Waits{+cs, +aw, +fi}, +c, +h} Tuple{+n, Tuple{+ho, Tuple{+hf, +hh}}}:
      +b = {U32.is_eq(c, j) : Bool}
      %Equal.sym(Bool, L.Dict.has(~Unit, L.Marks.add(aw, c), j), Tt.pick(b, True{}, L.Dict.has(~Unit, aw, j)), Nb.mark.add(aw, c, j)) :
        P4(Tt.so(b || I.has(cs, j), _ && (I.c.open(l, j) && (I.c.from(l, j, w) && Tt.so(I.c.silent(l, j) && I.c.near(l, j), b || I.has(cs, j))))), Tt.so(_, b || I.has(cs, j)), Tt.so(I.has(Rd.Us.if(h, c, fi), j), _), Tt.so(_ && Bool.not(I.c.silent(l, j)), I.has(Rd.Us.if(h, c, fi), j)))
      with.if(b, l, w, cs, aw, fi, h, c, j, {==}, Ev.out(i => Named(l, w, cs, aw, fi, i), n, j), ho, hf, hh)

# One ticket
# ----------

def All(+l: L.Link, +w: L.Who, x: L.Waits) -> Data:
  match x:
    case L.Waits{+cs, +aw, +fi}:
      Ev.Every(j => Named(l, w, cs, aw, fi, j))

def add(x: L.Waits, +l: L.Link, +w: L.Who, +c: U32, +h: Bool, n: All(l, w, x), ho: So(I.c.open(l, c)), hf: So(I.c.from(l, c, w)), hh: {h == Bool.not(I.c.silent(l, c)) : Bool}) -> All(l, w, L.Waits.add(x, c, h)):
  match x:
    case L.Waits{+cs, +aw, +fi}:
      Ev.in(~Bag, ~bag.know, ~bag.goal, ~bag.each, Bag{l, w, L.Waits{cs, aw, fi}, c, h}, Tuple{n, Tuple{ho, Tuple{hf, hh}}})

def call.has(m: Maybe<&2, L.Call>, +w: L.Who, +t: U32, h: So(Se.is_of(I.by(L.Call, Tc.Opn, m, Tc.Call.opn), w, t))) -> K.P2({Bool.not(L.Answer.is_none(L.Call.answer(Maybe.default(&2, L.Call, m, L.Call.none())))) == Bool.not(I.there(L.Call, m, x => L.Answer.is_none(L.Call.answer(x)))) : Bool}, {Maybe.default(&2, U32, I.by(L.Call, U32, m, x => Some{L.Call.t(x)}), 0) == t : U32}):
  match m:
    case Some{L.Call{n, v, +t1, u, r, True{}, z, a, p, q}}:
      Tuple{{==}, Q.eq.of(t1, t, Se.and.r(L.Who.is_same(v, w), U32.is_eq(t1, t), h))}
    case Some{L.Call{n, v, +t1, u, r, False{}, z, +a, p, q}}:
      K.ff(K.P2({Bool.not(L.Answer.is_none(a)) == Bool.not(L.Answer.is_none(a)) : Bool}, {t1 == t : U32}), h)
    case None{}:
      K.ff(K.P2({Bool.not(L.Answer.is_none(L.Call.answer(L.Call.none()))) == True{} : Bool}, {0 == t : U32}), h)

def find.at(m: Maybe<&2, U32>, +l: L.Link, +d: I.Items(), -g: I.Ranks(), -x: I.X, +old: Se.Fine(l, d, g, x), +w: L.Who, +t: U32, +hm: {Se.tick(l, w, t) == m : Maybe<&2, U32>},
  h: So(Maybe.is_some(&2, Ro.Open, I.by(U32, Ro.Open, m, c => I.by(L.Call, Ro.Open, I.call(l, c), (+y) => I.opened(L.Call.under(y), I.offer(d, y))))))) -> So(Se.is_of(Tc.opn(l, Maybe.default(&2, U32, m, 0)), w, t)):
  match m:
    case Some{+c}:
      Se.names(l, d, g, x, old, w, t, c, hm)
    case None{}:
      K.ff(So(Se.is_of(Tc.opn(l, 0), w, t)), h)

# the call with the ticket t
def found(+l: L.Link, +w: L.Who, +t: U32) -> U32:
  Maybe.default(&2, U32, L.Link.by_ticket(l, w, t), 0)

def find(+l: L.Link, +d: I.Items(), -g: I.Ranks(), -x: I.X, +old: Se.Fine(l, d, g, x), +w: L.Who, +u: Ro.Talk, +ht: Ta.Talks(l, d, w, u), +t: U32, h: So(Ro.Opens.have(W.open(u), t))) -> So(Se.is_of(Tc.opn(l, found(l, w, t)), w, t)):
  find.at(Se.tick(l, w, t), l, d, g, x, old, w, t, {==}, (%Rh.open.at(l, d, w, u, ht, t) : So(Maybe.is_some(&2, Ro.Open, _)); h))

# All of them
# -----------

def here(+l: L.Link, +c: U32) -> Bool:
  Bool.not(L.Answer.is_none(L.Call.answer(L.Link.call(l, c))))

def own(+l: L.Link, +c: U32, +w: L.Who, +t: U32, h: So(Se.is_of(Tc.opn(l, c), w, t))) -> So(I.c.open(l, c) && (I.c.from(l, c, w) && I.c.ticket(l, c, t))):
  %Equal.sym(Bool, I.c.open(l, c) && (I.c.from(l, c, w) && I.c.ticket(l, c, t)), Se.is_of(Tc.opn(l, c), w, t), Se.of.opn(l, c, w, t)) : So(_)
  h

# LAW: what Waits.of says is right
def all(ts: L.Us(), +l: L.Link, +d: I.Items(), -g: I.Ranks(), -x: I.X, +old: Se.Fine(l, d, g, x), +w: L.Who, +u: Ro.Talk, +ht: Ta.Talks(l, d, w, u), +v: L.Waits, n: All(l, w, v), +h: So(Ro.Opens.have_all(ts, W.open(u)))) -> All(l, w, L.Waits.of(ts, l, w, v)):
  match ts:
    case Nil{}:
      n
    case Con{+t, +rest}:
      +c = {found(l, w, t) : U32}
      +f = {find(l, d, g, x, old, w, u, ht, t, Se.and.l(Ro.Opens.have(W.open(u), t), Ro.Opens.have_all(rest, W.open(u)), h)) : So(Se.is_of(Tc.opn(l, c), w, t))}
      +o = {own(l, c, w, t, f) : So(I.c.open(l, c) && (I.c.from(l, c, w) && I.c.ticket(l, c, t)))}
      all(rest, l, d, g, x, old, w, u, ht, L.Waits.add(v, c, here(l, c)), add(v, l, w, c, here(l, c), n, Se.and.l(I.c.open(l, c), I.c.from(l, c, w) && I.c.ticket(l, c, t), o), Se.and.l(I.c.from(l, c, w), I.c.ticket(l, c, t), Se.and.r(I.c.open(l, c), I.c.from(l, c, w) && I.c.ticket(l, c, t), o)),
        K.p2.fst({here(l, c) == Bool.not(I.c.silent(l, c)) : Bool}, {Maybe.default(&2, U32, I.by(L.Call, U32, I.call(l, c), y => Some{L.Call.t(y)}), 0) == t : U32}, call.has(I.call(l, c), w, t, f))), Se.and.r(Ro.Opens.have(W.open(u), t), Ro.Opens.have_all(rest, W.open(u)), h))

def Waits.cs(x: L.Waits) -> L.Us():
  match x:
    case L.Waits{cs, _, _}:
      cs

def cs.add(x: L.Waits, -c: U32, -h: Bool) -> {Waits.cs(L.Waits.add(x, c, h)) == Con{c, Waits.cs(x)} : L.Us()}:
  match x:
    case L.Waits{_, _, _}:
      {==}

# LAW: it names the tickets, the last one first
def named(ts: L.Us(), +l: L.Link, +d: I.Items(), -g: I.Ranks(), -x: I.X, +old: Se.Fine(l, d, g, x), +w: L.Who, +u: Ro.Talk, +ht: Ta.Talks(l, d, w, u), +v: L.Waits, +h: So(Ro.Opens.have_all(ts, W.open(u)))) ->
  {I.tickets(Waits.cs(L.Waits.of(ts, l, w, v)), l, Nil{}) == I.tickets(Waits.cs(v), l, List.append(&2, U32, ts, Nil{})) : L.Us()}:
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      +c = {found(l, w, t) : U32}
      +a = {List.append(&2, U32, rest, Nil{}) : L.Us()}
      +y = {L.Waits.add(v, c, here(l, c)) : L.Waits}
      +f = {find(l, d, g, x, old, w, u, ht, t, Se.and.l(Ro.Opens.have(W.open(u), t), Ro.Opens.have_all(rest, W.open(u)), h)) : So(Se.is_of(Tc.opn(l, c), w, t))}
      +e = {K.p2.snd({here(l, c) == Bool.not(I.c.silent(l, c)) : Bool}, {Maybe.default(&2, U32, I.by(L.Call, U32, I.call(l, c), z => Some{L.Call.t(z)}), 0) == t : U32}, call.has(I.call(l, c), w, t, f)) : {Maybe.default(&2, U32, I.by(L.Call, U32, I.call(l, c), z => Some{L.Call.t(z)}), 0) == t : U32}}
      Equal.trans(L.Us(), I.tickets(Waits.cs(L.Waits.of(rest, l, w, y)), l, Nil{}), I.tickets(Waits.cs(y), l, a), I.tickets(Waits.cs(v), l, Con{t, a}), named(rest, l, d, g, x, old, w, u, ht, y, Se.and.r(Ro.Opens.have(W.open(u), t), Ro.Opens.have_all(rest, W.open(u)), h)),
        (%Equal.sym(L.Us(), Waits.cs(y), Con{c, Waits.cs(v)}, cs.add(v, c, here(l, c))) : {I.tickets(_, l, a) == I.tickets(Waits.cs(v), l, Con{t, a}) : L.Us()};
          %e : {I.tickets(Waits.cs(v), l, Con{Maybe.default(&2, U32, I.by(L.Call, U32, I.call(l, c), z => Some{L.Call.t(z)}), 0), a}) == I.tickets(Waits.cs(v), l, Con{_, a}) : L.Us()}; {==}))

def append.nil(ts: L.Us()) -> {List.append(&2, U32, ts, Nil{}) == ts : L.Us()}:
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      Equal.cong(L.Us(), L.Us(), z => Con{t, z}, List.append(&2, U32, rest, Nil{}), rest, append.nil(rest))

# nothing is waited for before the first ticket
type No is Data:
  No{l: L.Link, w: L.Who}

def no.know(q: No) -> Data:
  Unit

def no.goal(q: No, +j: U32) -> Data:
  match q:
    case No{+l, +w}:
      Named(l, w, Nil{}, Tr.Tree.none{}, Nil{}, j)

def no.each(+q: No, +h: Unit, +j: U32) -> no.goal(q, j):
  match q:
    case No{+l, +w}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, {==}}}}

def empty(+l: L.Link, +w: L.Who) -> All(l, w, L.Waits{Nil{}, Tr.Tree.none{}, Nil{}}):
  Ev.in(~No, ~no.know, ~no.goal, ~no.each, No{l, w}, Unit{})

# they are at least one
def some(ts: L.Us(), +l: L.Link, +w: L.Who, +v: L.Waits, h: So(L.Us.are(Waits.cs(v)))) -> So(L.Us.are(Waits.cs(L.Waits.of(ts, l, w, v)))):
  match ts:
    case Nil{}:
      h
    case Con{+t, +rest}:
      +c = {found(l, w, t) : U32}
      some(rest, l, w, L.Waits.add(v, c, here(l, c)), (%Equal.sym(L.Us(), Waits.cs(L.Waits.add(v, c, here(l, c))), Con{c, Waits.cs(v)}, cs.add(v, c, here(l, c))) : So(L.Us.are(_)); {==}))

# the same calls have the same tickets
def tickets.calls(cs: L.Us(), +l: L.Link, +m: L.Link, +ts: L.Us(), +e: {L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}) -> {I.tickets(cs, m, ts) == I.tickets(cs, l, ts) : L.Us()}:
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      %e : {I.tickets(rest, m, Con{Maybe.default(&2, U32, I.by(L.Call, U32, I.call(m, c), x => Some{L.Call.t(x)}), 0), ts}) == I.tickets(rest, l, Con{Maybe.default(&2, U32, I.by(L.Call, U32, Tr.Tree.get(~L.Call, _, c), x => Some{L.Call.t(x)}), 0), ts}) : L.Us()}
      tickets.calls(rest, l, m, Con{Maybe.default(&2, U32, I.by(L.Call, U32, I.call(m, c), x => Some{L.Call.t(x)}), 0), ts}, e)

def one.self(ts: L.Us()) -> So(I.Us.are_one(ts, ts)):
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      %Equal.sym(Bool, U32.is_eq(t, t), True{}, At.eq.refl(t)) : So(_ && I.Us.are_one(rest, rest))
      one.self(rest)

# As the small step asks it
# -------------------------

type Wq is Data:
  Wq{l: L.Link, w: L.Who, cs: L.Us(), aw: L.Marks(), fi: L.Us()}

def wq.know(+q: Wq) -> Data:
  match q:
    case Wq{+l, +w, +cs, +aw, +fi}:
      Ev.Every(j => Named(l, w, cs, aw, fi, j))

def names.goal(+q: Wq, +j: U32) -> Data:
  match q:
    case Wq{+l, +w, +cs, +aw, +fi}:
      So(Tt.so(I.has(cs, j), L.Dict.has(~Unit, aw, j) && (I.c.open(l, j) && (I.c.from(l, j, w) && Tt.so(I.c.silent(l, j) && I.c.near(l, j), I.has(cs, j))))))

def names.of(+l: L.Link, +w: L.Who, +cs: L.Us(), +aw: L.Marks(), +fi: L.Us(), +j: U32, h: Named(l, w, cs, aw, fi, j)) -> So(Tt.so(I.has(cs, j), L.Dict.has(~Unit, aw, j) && (I.c.open(l, j) && (I.c.from(l, j, w) && Tt.so(I.c.silent(l, j) && I.c.near(l, j), I.has(cs, j)))))):
  match h:
    case Tuple{a, _}:
      a

def names.each(+q: Wq, +h: wq.know(q), +j: U32) -> names.goal(q, j):
  match q:
    case Wq{+l, +w, +cs, +aw, +fi}:
      names.of(l, w, cs, aw, fi, j, Ev.out(i => Named(l, w, cs, aw, fi, i), h, j))

def names(+l: L.Link, +w: L.Who, +cs: L.Us(), +aw: L.Marks(), +fi: L.Us(), +h: Ev.Every(j => Named(l, w, cs, aw, fi, j))) -> Ev.Every(j => So(Tt.so(I.has(cs, j), L.Dict.has(~Unit, aw, j) && (I.c.open(l, j) && (I.c.from(l, j, w) && Tt.so(I.c.silent(l, j) && I.c.near(l, j), I.has(cs, j))))))):
  Ev.in(~Wq, ~wq.know, ~names.goal, ~names.each, Wq{l, w, cs, aw, fi}, h)

def marks.goal(+q: Wq, +j: U32) -> Data:
  match q:
    case Wq{+l, +w, +cs, +aw, +fi}:
      So(Tt.so(L.Dict.has(~Unit, aw, j), I.has(cs, j)))

def marks.of(+l: L.Link, +w: L.Who, +cs: L.Us(), +aw: L.Marks(), +fi: L.Us(), +j: U32, h: Named(l, w, cs, aw, fi, j)) -> So(Tt.so(L.Dict.has(~Unit, aw, j), I.has(cs, j))):
  match h:
    case Tuple{_, Tuple{a, _}}:
      a

def marks.each(+q: Wq, +h: wq.know(q), +j: U32) -> marks.goal(q, j):
  match q:
    case Wq{+l, +w, +cs, +aw, +fi}:
      marks.of(l, w, cs, aw, fi, j, Ev.out(i => Named(l, w, cs, aw, fi, i), h, j))

def marks(+l: L.Link, +w: L.Who, +cs: L.Us(), +aw: L.Marks(), +fi: L.Us(), +h: Ev.Every(j => Named(l, w, cs, aw, fi, j))) -> Ev.Every(j => So(Tt.so(L.Dict.has(~Unit, aw, j), I.has(cs, j)))):
  Ev.in(~Wq, ~wq.know, ~marks.goal, ~marks.each, Wq{l, w, cs, aw, fi}, h)

def firsts.goal(+q: Wq, +j: U32) -> Data:
  match q:
    case Wq{+l, +w, +cs, +aw, +fi}:
      So(Tt.so(I.has(fi, j), L.Dict.has(~Unit, aw, j)))

def firsts.of(+l: L.Link, +w: L.Who, +cs: L.Us(), +aw: L.Marks(), +fi: L.Us(), +j: U32, h: Named(l, w, cs, aw, fi, j)) -> So(Tt.so(I.has(fi, j), L.Dict.has(~Unit, aw, j))):
  match h:
    case Tuple{_, Tuple{_, Tuple{a, _}}}:
      a

def firsts.each(+q: Wq, +h: wq.know(q), +j: U32) -> firsts.goal(q, j):
  match q:
    case Wq{+l, +w, +cs, +aw, +fi}:
      firsts.of(l, w, cs, aw, fi, j, Ev.out(i => Named(l, w, cs, aw, fi, i), h, j))

def firsts(+l: L.Link, +w: L.Who, +cs: L.Us(), +aw: L.Marks(), +fi: L.Us(), +h: Ev.Every(j => Named(l, w, cs, aw, fi, j))) -> Ev.Every(j => So(Tt.so(I.has(fi, j), L.Dict.has(~Unit, aw, j)))):
  Ev.in(~Wq, ~wq.know, ~firsts.goal, ~firsts.each, Wq{l, w, cs, aw, fi}, h)

def ready.goal(+q: Wq, +j: U32) -> Data:
  match q:
    case Wq{+l, +w, +cs, +aw, +fi}:
      So(Tt.so(L.Dict.has(~Unit, aw, j) && Bool.not(I.c.silent(l, j)), I.has(fi, j)))

def ready.of(+l: L.Link, +w: L.Who, +cs: L.Us(), +aw: L.Marks(), +fi: L.Us(), +j: U32, h: Named(l, w, cs, aw, fi, j)) -> So(Tt.so(L.Dict.has(~Unit, aw, j) && Bool.not(I.c.silent(l, j)), I.has(fi, j))):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, a}}}:
      a

def ready.each(+q: Wq, +h: wq.know(q), +j: U32) -> ready.goal(q, j):
  match q:
    case Wq{+l, +w, +cs, +aw, +fi}:
      ready.of(l, w, cs, aw, fi, j, Ev.out(i => Named(l, w, cs, aw, fi, i), h, j))

def ready(+l: L.Link, +w: L.Who, +cs: L.Us(), +aw: L.Marks(), +fi: L.Us(), +h: Ev.Every(j => Named(l, w, cs, aw, fi, j))) -> Ev.Every(j => So(Tt.so(L.Dict.has(~Unit, aw, j) && Bool.not(I.c.silent(l, j)), I.has(fi, j)))):
  Ev.in(~Wq, ~wq.know, ~ready.goal, ~ready.each, Wq{l, w, cs, aw, fi}, h)
