# A wake hits an open offer without an answer, that its side waits for
# ====================================================================

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../link.bend as L
import ./inv.bend as I
import ./every.bend as Ev
import ./atoms.bend as At
import ./marks.bend as Ma
import ./marks_new.bend as Mn
import ./looks.bend as Lk
import ./looks_row.bend as Lr
import ./goes.bend as G

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# Awaited of goes.bend, for each side
def Awaits(+w: L.Who, -l: L.Link, +c: U32) -> Data:
  K.P2(So(I.c.open(l, c) && (I.c.from(l, c, w) && I.c.silent(l, c))), So(L.Wait.is_any(L.Side.wait(L.Link.side(l, w))) || (I.s.named(l, w, c) && I.s.awaits(l, w, c))))

def Hit(x: L.Woken, +w: L.Who) -> Data:
  match x:
    case L.Woken{+m, Some{+c}}:
      Awaits(w, m, c)
    case L.Woken{_, None{}}:
      Unit

# LAW: Marks and Looks hold in the first link, and each step keeps them (marks_*.bend, looks_*.bend)
def Hit.law(+w: L.Who, +l: L.Link) -> Type:
  Ma.Marks(w, l) -> Lk.Looks(w, l) -> Hit(L.Link.near(l, w), w)

# The offer
# ---------

def there(m: Maybe<&2, L.Call>, -w: L.Who, h: So(I.there(L.Call, m, x => Ma.live(w, x)))) -> So(I.there(L.Call, m, x => L.Call.is_open(x)) && (I.there(L.Call, m, x => L.Who.is_same(L.Call.from(x), w)) && I.there(L.Call, m, x => L.Answer.is_none(L.Call.answer(x))))):
  match m:
    case Some{L.Call{_, _, _, _, _, _, _, _, _, _}}:
      h
    case None{}:
      K.ff(So(False{} && (False{} && False{})), h)

def lives(+l: L.Link, +w: L.Who, +c: U32, h: So(Ma.lives(w, L.Link.calls(l), c))) -> So(I.c.open(l, c) && (I.c.from(l, c, w) && I.c.silent(l, c))):
  there(I.call(l, c), w, h)

def none.none(-c: U32, -P: Data, h: {None{} == Some{c} : Maybe<&2, U32>}) -> P:
  K.none.some(U32, P, c, h)

def four(a: Bool, b: Bool, c: Bool, d: Bool, h: So(a && b && c && d)) -> So(a && (b && c)):
  match a b c d:
    case True{} True{} True{} _:
      {==}
    case True{} True{} False{} True{}:
      h
    case True{} True{} False{} False{}:
      h
    case True{} False{} True{} True{}:
      h
    case True{} False{} True{} False{}:
      h
    case True{} False{} False{} True{}:
      h
    case True{} False{} False{} False{}:
      h
    case False{} True{} True{} True{}:
      h
    case False{} True{} True{} False{}:
      h
    case False{} True{} False{} True{}:
      h
    case False{} True{} False{} False{}:
      h
    case False{} False{} True{} True{}:
      h
    case False{} False{} True{} False{}:
      h
    case False{} False{} False{} True{}:
      h
    case False{} False{} False{} False{}:
      h

def call.live(m: Maybe<&2, L.Call>, +w: L.Who, h: So(L.Call.is_open(Maybe.default(&2, L.Call, m, L.Call.none())) && (L.Who.is_same(L.Call.from(Maybe.default(&2, L.Call, m, L.Call.none())), w) && L.Answer.is_none(L.Call.answer(Maybe.default(&2, L.Call, m, L.Call.none())))))) -> So(I.there(L.Call, m, x => Ma.live(w, x))):
  match m:
    case Some{L.Call{_, _, _, _, _, _, _, _, _, _}}:
      h
    case None{}:
      K.ff(So(False{}), h)

def from.head(b: Bool, +c: U32, -r: L.Us(), -y: L.Us(), +k: U32, +l: L.Link, +w: L.Who, e: {L.Us.head(L.Us.from(b, c, r, _ => y)) == Some{k} : Maybe<&2, U32>}, g: So(b) -> So(Ma.lives(w, L.Link.calls(l), c)), h: {L.Us.head(y) == Some{k} : Maybe<&2, U32>} -> So(Ma.lives(w, L.Link.calls(l), k))) -> So(Ma.lives(w, L.Link.calls(l), k)):
  match b:
    case True{}:
      %K.some.inj(U32, c, k, e) : So(Ma.lives(w, L.Link.calls(l), _))
      g({==})
    case False{}:
      h(e)

# the first one that is left to look at lives
def near.head(cs: L.Us(), +l: L.Link, +w: L.Who, +k: U32, e: {L.Us.head(L.Calls.near(cs, l, w)) == Some{k} : Maybe<&2, U32>}) -> So(Ma.lives(w, L.Link.calls(l), k)):
  match cs:
    case Nil{}:
      none.none(k, So(Ma.lives(w, L.Link.calls(l), k)), e)
    case Con{+c, +rest}:
      +x = L.Link.call(l, c)
      from.head(L.Call.is_open(x) && L.Who.is_same(L.Call.from(x), w) && L.Answer.is_none(L.Call.answer(x)) && L.Runs.is_near(L.Call.runs(x)), c, rest, L.Calls.near(rest, l, w), k, l, w, e,
        g => call.live(I.call(l, c), w, four(L.Call.is_open(x), L.Who.is_same(L.Call.from(x), w), L.Answer.is_none(L.Call.answer(x)), L.Runs.is_near(L.Call.runs(x)), g)), i => near.head(rest, l, w, k, i))

# The wait
# --------

def side.set(l: L.Link, w: L.Who, -s: L.Side) -> {L.Link.side(L.Link.set(l, w, s), w) == s : L.Side}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def with.wait(s: L.Side, -x: L.Wait) -> {L.Side.wait(L.Side.with_wait(s, x)) == x : L.Wait}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def or.any(a: Bool, -b: Bool, h: So(b)) -> So(a || b):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def at.see(s: L.Side, +c: U32, h: Lk.At(Lk.see(s), c), g: So(I.has(I.Wait.wakes(L.Side.wait(s)), c))) -> So(L.Wait.is_any(L.Side.wait(s)) || (I.has(I.Wait.names(L.Side.wait(s)), c) && L.Dict.has(~Unit, L.Side.awaits(s), c))):
  match s:
    case L.Side{_, _, _, _, _, +x, +a, _, _, _, _, _, _, _}:
      or.any(L.Wait.is_any(x), I.has(I.Wait.names(x), c) && L.Dict.has(~Unit, a, c), Tt.so.get(I.has(I.Wait.wakes(x), c), I.has(I.Wait.names(x), c) && L.Dict.has(~Unit, a, c), g, h))

def named(m: Maybe<&2, U32>, +w: L.Who, +l: L.Link, +cs: L.Us(), +wake: L.Us(), +y: L.Wait, +k: L.Link, ek: {k == L.Link.set(l, w, L.Side.with_wait(L.Link.side(l, w), y)) : L.Link}, ey: {y == L.Wait.named{cs, L.Calls.near(wake, l, w)} : L.Wait}, +e: {L.Us.head(L.Calls.near(wake, l, w)) == m : Maybe<&2, U32>}, h: Lk.Looks(w, k)) -> Hit(L.Woken{k, m}, w):
  match m:
    case None{}:
      Unit{}
    case Some{+c}:
      +s = {L.Link.side(l, w) : L.Side}
      +t = {L.Side.with_wait(s, y) : L.Side}
      +n = {L.Link.set(l, w, t) : L.Link}
      +p = {ek : {k == n : L.Link}}
      +q = {ey : {y == L.Wait.named{cs, L.Calls.near(wake, l, w)} : L.Wait}}
      Tuple{(%Equal.sym(L.Link, k, n, p) : So(I.c.open(_, c) && (I.c.from(_, c, w) && I.c.silent(_, c))); lives(n, w, c, (%Equal.sym(Ma.Calls(), L.Link.calls(n), L.Link.calls(l), At.set.calls(l, w, t)) : So(Ma.lives(w, _, c)); near.head(wake, l, w, c, e)))),
        at.see(L.Link.side(k, w), c, Ev.out(j => Lk.At(Lk.seen(k, w), j), h, c),
          (%Equal.sym(L.Link, k, n, p) : So(I.has(I.Wait.wakes(L.Side.wait(L.Link.side(_, w))), c)); %Equal.sym(L.Side, L.Link.side(n, w), t, side.set(l, w, t)) : So(I.has(I.Wait.wakes(L.Side.wait(_)), c));
            %Equal.sym(L.Wait, L.Side.wait(t), y, with.wait(s, y)) : So(I.has(I.Wait.wakes(_), c)); %Equal.sym(L.Wait, y, L.Wait.named{cs, L.Calls.near(wake, l, w)}, q) : So(I.has(I.Wait.wakes(_), c));
            Mn.head.has(L.Calls.near(wake, l, w), c, Equal.sym(Maybe<&2, U32>, L.Us.head(L.Calls.near(wake, l, w)), Some{c}, e))))}

def any(m: Maybe<&2, U32>, +w: L.Who, +l: L.Link, h: Ma.Marks(w, l), e: {Tr.Tree.first(~Unit, Ma.near(l, w)) == m : Maybe<&2, U32>}, i: {L.Wait.any{} == L.Side.wait(L.Link.side(l, w)) : L.Wait}) -> Hit(L.Woken{l, m}, w):
  match m:
    case None{}:
      Unit{}
    case Some{+c}:
      Tuple{lives(l, w, c, Mn.first.lives(w, l, c, h, e)), (%i : So(L.Wait.is_any(_) || (I.has(I.Wait.names(_), c) && I.s.awaits(l, w, c))); {==})}

def near(x: L.Wait, +w: L.Who, +l: L.Link, h: Ma.Marks(w, l), +g: Lk.Looks(w, l), +i: {x == L.Side.wait(L.Link.side(l, w)) : L.Wait}) -> Hit(L.Wait.near(x, l, w), w):
  match x:
    case L.Wait.named{+cs, +wake}:
      +y = {L.Wait.named{cs, L.Calls.near(wake, l, w)} : L.Wait}
      named(L.Us.head(L.Calls.near(wake, l, w)), w, l, cs, wake, y, L.Link.set(l, w, L.Side.with_wait(L.Link.side(l, w), y)), {==}, {==}, {==}, Lr.near(L.Wait.named{cs, wake}, w, l, w, g, i))
    case L.Wait.any{}:
      any(Tr.Tree.first(~Unit, Ma.near(l, w)), w, l, h, {==}, i)
    case L.Wait.none{}:
      Unit{}
    case L.Wait.user{}:
      Unit{}

def near.if(b: Bool, +w: L.Who, +l: L.Link, h: Ma.Marks(w, l), g: Lk.Looks(w, l)) -> Hit(L.Woken.if(b, l, w), w):
  match b:
    case True{}:
      near(L.Side.wait(L.Link.side(l, w)), w, l, h, g, {==})
    case False{}:
      Unit{}

# LAW
def hit(+w: L.Who, +l: L.Link) -> Hit.law(w, l):
  h => g => near.if(L.Side.is_idle(L.Link.side(l, w)) && Bool.not(L.Side.hears(L.Link.side(l, w))), w, l, h, g)

# LAW: what goes.bend and goes_on.bend ask of a wake for main
def main(+l: L.Link, +c: U32, h: Awaits(L.Who.one{}, l, c)) -> G.Awaited(l, c):
  h
