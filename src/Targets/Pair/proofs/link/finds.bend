# Main waits, and the other role has an offer that it waits for
# =============================================================
#
# finds looks only at the side of main and at the calls. So it stays when something else changes, and the next take wakes the offer (goes_act.bend).

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./atoms.bend as At
import ./goes.bend as G
import ./goes_end.bend as Ge
import ./goes_row.bend as R
import ./outs.bend as Tu
import ./goes_main.bend as M

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def me() -> L.Who:
  L.Who.one{}

def one.near(cs: L.Us(), +t: Tu.Calls()) -> Bool:
  match cs:
    case Nil{}:
      False{}
    case Con{+c, rest}:
      Ge.is_near(t, c) || one.near(rest, t)

def wait.finds(x: L.Wait, near: L.Marks(), +t: Tu.Calls()) -> Bool:
  match x:
    case L.Wait.any{}:
      Maybe.is_some(&2, U32, Tr.Tree.first(~Unit, near))
    case L.Wait.named{_, wake}:
      one.near(wake, t)
    case _:
      False{}

def finds(+s: L.Side, +t: Tu.Calls()) -> Bool:
  Ge.waiting(s) && wait.finds(L.Side.wait(s), L.Side.near(s), t)

def Finds(+l: L.Link) -> Bool:
  finds(G.one(l), L.Link.calls(l))

# whether the pair waits after the message, or main is woken next
def Rests(x: L.Out) -> Bool:
  match x:
    case L.Out{+l, Ro.Tell{_, _, last}}:
      G.Last.waits(last) || Finds(l)

# An empty message
# ----------------

def Fin(r: L.Rest) -> Data:
  So(Rests(L.Said.end(L.Said{Nil{}, Nil{}}, r)))

def lasts(+l: L.Link, +on: Maybe<&2, L.Us()>, h: So(G.Last.waits(L.Last.of(L.Link.ask(l), on)))) -> Fin(L.Rest{l, on}):
  R.or.l(G.Last.waits(L.Last.of(L.Link.ask(l), on)), Finds(L.Link.ask_said(l)), h)

# the other role has an offer of main
def found(-p: L.Link, -l: L.Link, -x: L.Wait, +a: {G.one(p) == G.one(l) : L.Side}, h: So(Ge.waiting(G.one(l))), e: {L.Side.wait(G.one(l)) == x : L.Wait}, g: So(wait.finds(x, L.Side.near(G.one(l)), L.Link.calls(p)))) -> So(Finds(p)):
  %Equal.sym(L.Side, G.one(p), G.one(l), a) : So(finds(_, L.Link.calls(p)))
  %Equal.sym(Bool, Ge.waiting(G.one(l)), True{}, h) : So(_ && wait.finds(L.Side.wait(G.one(l)), L.Side.near(G.one(l)), L.Link.calls(p)))
  %Equal.sym(L.Wait, L.Side.wait(G.one(l)), x, e) : So(wait.finds(_, L.Side.near(G.one(l)), L.Link.calls(p)))
  g

def fin.some(+l: L.Link, -c: U32, -x: L.Wait, h: So(Ge.waiting(G.one(l))), e: {L.Side.wait(G.one(l)) == x : L.Wait}, g: So(wait.finds(x, L.Side.near(G.one(l)), L.Link.calls(L.Link.ask_said(l))))) -> Fin(L.Woken.rest(L.Woken{l, Some{c}}, me())):
  R.or.r(G.Last.waits(L.Last.of(L.Link.ask(l), None{})), Finds(L.Link.ask_said(l)), found(L.Link.ask_said(l), l, x, Ge.said.one(l), h, e, g))

def fin.none(+l: L.Link, +h: So(Ge.waiting(G.one(l))), +cs: L.Us(), e: {L.Wait.on(L.Side.wait(G.one(l))) == Some{cs} : Maybe<&2, L.Us()>}) -> Fin(L.Woken.rest(L.Woken{l, None{}}, me())):
  %Equal.sym(Bool, Ge.waiting(G.one(l)), True{}, h) : Fin(L.Rest{l, Bool.pick(Maybe<&2, L.Us()>, _, L.Wait.on(L.Side.wait(G.one(l))), None{})})
  %Equal.sym(Maybe<&2, L.Us()>, L.Wait.on(L.Side.wait(G.one(l))), Some{cs}, e) : Fin(L.Rest{l, _})
  lasts(l, Some{cs}, Ge.last.on(L.Link.ask(l), cs))

def fin.any(m: Maybe<&2, U32>, +l: L.Link, +h: So(Ge.waiting(G.one(l))), +e: {L.Side.wait(G.one(l)) == L.Wait.any{} : L.Wait}, +f: {Tr.Tree.first(~Unit, L.Side.near(G.one(l))) == m : Maybe<&2, U32>}) -> Fin(L.Woken.rest(L.Woken{l, m}, me())):
  match m:
    case Some{+c}:
      fin.some(l, c, L.Wait.any{}, h, e, (%Equal.sym(Maybe<&2, U32>, Tr.Tree.first(~Unit, L.Side.near(G.one(l))), Some{c}, f) : So(Maybe.is_some(&2, U32, _)); {==}))
    case None{}:
      fin.none(l, h, Nil{}, (%Equal.sym(L.Wait, L.Side.wait(G.one(l)), L.Wait.any{}, e) : {L.Wait.on(_) == Some{Nil{}} : Maybe<&2, L.Us()>}; {==}))

def named.at(+k: L.Link, +cs: L.Us(), more: L.Us(), +h: So(Ge.waiting(G.one(k))), +e: {L.Side.wait(G.one(k)) == L.Wait.named{cs, more} : L.Wait}, g: @+c: U32 -> @+r: L.Us() -> {more == Con{c, r} : L.Us()} -> So(Ge.is_near(L.Link.calls(k), c))) -> Fin(L.Woken.rest(L.Woken{k, L.Us.head(more)}, me())):
  match more:
    case Con{+c, +r}:
      +p = {L.Link.ask_said(k) : L.Link}
      fin.some(k, c, L.Wait.named{cs, Con{c, r}}, h, e, R.or.l(Ge.is_near(L.Link.calls(p), c), one.near(r, L.Link.calls(p)), (%Equal.sym(Tu.Calls(), L.Link.calls(p), L.Link.calls(k), Ge.said.calls(k)) : So(Ge.is_near(_, c)); g(c)(r)({==}))))
    case Nil{}:
      fin.none(k, h, cs, (%Equal.sym(L.Wait, L.Side.wait(G.one(k)), L.Wait.named{cs, Nil{}}, e) : {L.Wait.on(_) == Some{cs} : Maybe<&2, L.Us()>}; {==}))

def waits(x: L.Wait, +n: L.Link, +h: So(Ge.waiting(G.one(n))), +e: {L.Side.wait(G.one(n)) == x : L.Wait}, u: So(Tt.so(I.is_user(x), Maybe.is_some(&2, L.Body, L.Link.ask(n)))), z: So(Bool.not(L.Wait.is_none(x)))) -> Fin(L.Woken.rest(L.Wait.near(x, n, me()), me())):
  match x:
    case L.Wait.none{}:
      K.ff(Fin(L.Woken.rest(L.Wait.near(L.Wait.none{}, n, me()), me())), z)
    case L.Wait.user{}:
      lasts(n, L.Side.stuck(G.one(n), None{}), Ge.last.ask(L.Link.ask(n), L.Side.stuck(G.one(n), None{}), u))
    case L.Wait.any{}:
      fin.any(Tr.Tree.first(~Unit, L.Side.near(G.one(n))), n, h, e, {==})
    case L.Wait.named{+cs, +wake}:
      +more = {L.Calls.near(wake, n, me()) : L.Us()}
      +s = {L.Side.with_wait(G.one(n), L.Wait.named{cs, more}) : L.Side}
      +k = {L.Link.set(n, me(), s) : L.Link}
      +q = {M.one.set(n, s) : {G.one(k) == s : L.Side}}
      named.at(k, cs, more,
        (%Equal.sym(L.Side, G.one(k), s, q) : So(Ge.waiting(_)); %Equal.sym(Bool, Ge.waiting(s), Ge.waiting(G.one(n)), Ge.shorter.waits(G.one(n), cs, more, (%Equal.sym(L.Wait, L.Side.wait(G.one(n)), L.Wait.named{cs, wake}, e) : So(Ge.wait.is_named(_)); {==}))) : So(_); h),
        (%Equal.sym(L.Side, G.one(k), s, q) : {L.Side.wait(_) == L.Wait.named{cs, more} : L.Wait}; Ge.shorter.is(G.one(n), L.Wait.named{cs, more})),
        +c => +r => f => (%Equal.sym(Tu.Calls(), L.Link.calls(k), L.Link.calls(n), At.set.calls(n, me(), s)) : So(Ge.is_near(_, c)); Ge.nears(wake, n, c, r, f)))

# LAW: a message without a word says that the pair waits, or main is woken next
def quiet(+n: L.Link, +room: Nat, +o: Bool, +hm: {L.Link.main(n) == True{} : Bool}, +hn: {L.Side.news(L.Link.side(n, L.Who.out{})) == L.News.none() : L.News}, +h: So(Ge.waiting(G.one(n))), u: So(Tt.so(I.is_user(L.Side.wait(G.one(n))), Maybe.is_some(&2, L.Body, L.Link.ask(n)))), z: So(Bool.not(L.Wait.is_none(L.Side.wait(G.one(n)))))) ->
  So(Rests(L.Line.out(L.Line{n, Nil{}, room, o}, True{}))):
  +b = {Bool.not(L.Link.runs(n)) : Bool}
  +r = {L.Woken.rest(L.Link.near(n, me()), me()) : L.Rest}
  %Equal.sym(L.News, L.Side.news(L.Link.side(n, L.Who.out{})), L.News.none(), hn) : Fin(L.Rest.all(L.Link.rest(L.Link.main(n), n, True{}), Bool.not(L.News.is_some(_))))
  %Equal.sym(Bool, L.Link.main(n), True{}, hm) : Fin(L.Rest.all(L.Link.rest(_, n, True{}), True{}))
  %Ge.rest.all(L.Rest.all(r, True{} || b)) : Fin(_)
  %Ge.true.or(b) : Fin(L.Rest.all(r, _))
  %Ge.rest.all(r) : Fin(_)
  %Equal.sym(Bool, Ge.waiting(G.one(n)), True{}, h) : Fin(L.Woken.rest(L.Woken.if(_, n, me()), me()))
  waits(L.Side.wait(G.one(n)), n, h, {==}, u, z)

# n has the facts of l
def quiet.of(+l: L.Link, +n: L.Link, +room: Nat, +o: Bool, +f: {Ge.facts(n) == Ge.facts(l) : Ge.Facts}, hn: {L.Side.news(L.Link.side(n, L.Who.out{})) == L.News.none() : L.News}, hm: {L.Link.main(l) == True{} : Bool}, st: G.Stuck(l), u: So(Tt.so(I.is_user(L.Side.wait(G.one(l))), Maybe.is_some(&2, L.Body, L.Link.ask(l))))) ->
  So(Rests(L.Line.out(L.Line{n, Nil{}, room, o}, True{}))):
  match st:
    case Tuple{s1, Tuple{s2, s3}}:
      +e1 = {Equal.cong(Ge.Facts, L.Side, z => Ge.Facts.one(z), Ge.facts(n), Ge.facts(l), f) : {G.one(n) == G.one(l) : L.Side}}
      +e2 = {Equal.cong(Ge.Facts, Maybe<&2, L.Body>, z => Ge.Facts.ask(z), Ge.facts(n), Ge.facts(l), f) : {L.Link.ask(n) == L.Link.ask(l) : Maybe<&2, L.Body>}}
      quiet(n, room, o, Equal.trans(Bool, L.Link.main(n), L.Link.main(l), True{}, Equal.cong(Ge.Facts, Bool, z => Ge.Facts.main(z), Ge.facts(n), Ge.facts(l), f), hm), hn,
        (%Equal.sym(L.Side, G.one(n), G.one(l), e1) : So(Ge.waiting(_)); K.and.i(L.Side.is_idle(G.one(l)), Bool.not(L.Side.hears(G.one(l))), s1, s2)),
        (%Equal.sym(L.Side, G.one(n), G.one(l), e1) : So(Tt.so(I.is_user(L.Side.wait(_)), Maybe.is_some(&2, L.Body, L.Link.ask(n)))); %Equal.sym(Maybe<&2, L.Body>, L.Link.ask(n), L.Link.ask(l), e2) : So(Tt.so(I.is_user(L.Side.wait(G.one(l))), Maybe.is_some(&2, L.Body, _))); u),
        (%Equal.sym(L.Side, G.one(n), G.one(l), e1) : So(Bool.not(L.Wait.is_none(L.Side.wait(_)))); s3))

# The next take
# -------------

def head.if(b: Bool, +c: U32, +rest: L.Us(), more: Unit -> L.Us(), -r: Bool, h: So(b || r), ih: So(r) -> So(Maybe.is_some(&2, U32, L.Us.head(more(Unit{}))))) -> So(Maybe.is_some(&2, U32, L.Us.head(L.Us.from(b, c, rest, more)))):
  match b:
    case True{}:
      {==}
    case False{}:
      ih(h)

def head(cs: L.Us(), +l: L.Link, h: So(one.near(cs, L.Link.calls(l)))) -> So(Maybe.is_some(&2, U32, L.Us.head(L.Calls.near(cs, l, me())))):
  match cs:
    case Nil{}:
      h
    case Con{+c, +rest}:
      head.if(Ge.is_near(L.Link.calls(l), c), c, rest, z => L.Calls.near(rest, l, me()), one.near(rest, L.Link.calls(l)), h, i => head(rest, l, i))

def near.some(x: L.Wait, +l: L.Link, h: So(wait.finds(x, L.Side.near(G.one(l)), L.Link.calls(l)))) -> So(Maybe.is_some(&2, U32, Ge.Woken.c(L.Wait.near(x, l, me())))):
  match x:
    case L.Wait.any{}:
      h
    case L.Wait.named{+cs, +wake}:
      head(wake, l, h)
    case L.Wait.none{}:
      h
    case L.Wait.user{}:
      h

# LAW: the look at main finds the offer
def near(+l: L.Link, +h: So(Finds(l))) -> So(Maybe.is_some(&2, U32, Ge.Woken.c(L.Link.near(l, me())))):
  +s = {G.one(l) : L.Side}
  %Equal.sym(Bool, Ge.waiting(s), True{}, K.and.l(Ge.waiting(s), wait.finds(L.Side.wait(s), L.Side.near(s), L.Link.calls(l)), h)) : So(Maybe.is_some(&2, U32, Ge.Woken.c(L.Woken.if(_, l, me()))))
  near.some(L.Side.wait(s), l, K.and.r(Ge.waiting(s), wait.finds(L.Side.wait(s), L.Side.near(s), L.Link.calls(l)), h))
