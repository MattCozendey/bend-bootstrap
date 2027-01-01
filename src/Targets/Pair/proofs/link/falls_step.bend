# The turns never grow in the other steps
# =======================================

import Base
import ../../../../Shared/tree.bend as Tr
import ../../role.bend as Ro
import ../../link.bend as L
import ./marks.bend as Ma
import ./sizes.bend as Sz
import ./turns.bend as Tu
import ./goes.bend as G
import ./looks_new.bend as Ln
import ./looks_step.bend as Ls
import ./marks_step.bend as Ms
import ./falls.bend as F
import ./falls_row.bend as R

# A clean
# -------

def offer_drop(b: Bool, +v: Ma.Calls(), +l: L.Link, +w: L.Who, +n: U32, h: F.Falls(v, l)) -> F.Falls(v, L.Link.offer_drop(b, l, w, n)):
  match b:
    case True{}:
      R.dropped(v, l, w, Con{n, L.Side.drops(L.Link.side(l, w))}, h)
    case False{}:
      h

def drop_from(+v: Ma.Calls(), +l: L.Link, +w: L.Who, +n: U32, h: F.Falls(v, l)) -> F.Falls(v, L.Link.drop_from(l, w, n)):
  offer_drop(L.Link.holds(l, w, n), v, l, w, n, h)

def unused(b: Bool, +v: Ma.Calls(), +l: L.Link, +n: U32, h: F.Falls(v, l)) -> F.Falls(v, L.Link.unused(b, l, n)):
  match b:
    case True{}:
      h
    case False{}:
      +a = {L.Link.drop_from(l, L.Who.one{}, n) : L.Link}
      +b = {L.Link.drop_from(a, L.Who.two{}, n) : L.Link}
      R.settle(v, L.Link.drop_from(b, L.Who.out{}, n), n, drop_from(v, b, L.Who.out{}, n, drop_from(v, a, L.Who.two{}, n, drop_from(v, l, L.Who.one{}, n, h))))

def uncount(x: Maybe<&2, L.Shape>, +v: Ma.Calls(), +l: L.Link, +n: U32, h: F.Falls(v, l)) -> F.Falls(v, L.Link.uncount(x, l, n)):
  match x:
    case None{}:
      h
    case Some{+y}:
      +t = {Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, L.Shape.with_users(y, Nat.sub(L.Shape.users(y), 1n))) : L.Dict(L.Shape)}
      unused(Nat.is_lt(1n, L.Shape.users(y)), v, L.Link.with_shapes(l, t), n, F.by(v, l, L.Link.with_shapes(l, t), h, Ln.shapes.same(l, t, L.Who.one{})))

def loose.then(x: L.Loose, -more: L.Link -> L.Link, +v: Ma.Calls(), h: F.Falls(v, Ls.Loose.link(x)), ih: @+m: L.Link -> F.Falls(v, m) -> F.Falls(v, more(m))) -> F.Falls(v, L.Loose.then(x, more)):
  match x:
    case L.Loose{+l, Some{+n}}:
      ih(L.Link.uncount(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), l, n))(uncount(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), v, l, n, h))
    case L.Loose{_, None{}}:
      h

def count(n: Nat, +v: Ma.Calls(), +l: L.Link, h: F.Falls(v, l)) -> F.Falls(v, L.Link.count(n, l)):
  match n:
    case 0n:
      h
    case 1n+m:
      +y = {L.Link.next_loose(l) : L.Loose}
      loose.then(y, k => L.Link.count(m, k), v, F.by(v, l, Ls.Loose.link(y), h, Ls.next_loose(l, L.Who.one{})), +k => i => count(m, v, k, i))

# LAW
def clean(+v: Ma.Calls(), +l: L.Link, h: F.Falls(v, l)) -> F.Falls(v, L.Link.clean(l)):
  count(L.Link.cap(l), v, l, h)

def want(c: Maybe<&2, U32>, +v: Ma.Calls(), +l: L.Link, +w: L.Who, h: F.Falls(v, l)) -> F.Falls(v, L.Link.want(c, l, w)):
  match c:
    case Some{+n}:
      drop_from(v, l, w, n, h)
    case None{}:
      h

# LAW
def give_up(+v: Ma.Calls(), +l: L.Link, +w: L.Who, +k: U32, h: F.Falls(v, l)) -> F.Falls(v, L.Link.give_up(l, w, k)):
  want(Tr.Tree.get(~U32, L.View.cells(L.Side.view(L.Link.side(l, w))), k), v, l, w, h)

# A side ends
# -----------

def end_all(cs: L.Us(), +v: Ma.Calls(), +l: L.Link, h: F.Falls(v, l)) -> F.Falls(v, L.Link.end_all(cs, l)):
  match cs:
    case Nil{}:
      h
    case Con{+c, +rest}:
      end_all(rest, v, L.Link.ended(l, c, L.Answer.local{}), F.ended(v, l, c, L.Answer.local{}, h))

def unheld_all(ns: L.Us(), +v: Ma.Calls(), +l: L.Link, h: F.Falls(v, l)) -> F.Falls(v, L.Link.unheld_all(ns, l)):
  match ns:
    case Nil{}:
      h
    case Con{+n, +rest}:
      unheld_all(rest, v, L.Link.unheld(l, n), R.unheld(v, l, n, h))

# LAW
def died(+v: Ma.Calls(), +l: L.Link, +w: L.Who, h: F.Falls(v, l)) -> F.Falls(v, L.Link.died(l, w)):
  +s = {L.Link.side(l, w) : L.Side}
  +e = {L.Link.set(l, w, L.Side.end(s)) : L.Link}
  +m = {L.Link.end_all(Tr.Tree.keys(~Unit, L.Side.work(s)), e) : L.Link}
  +open = {L.Side.open(L.Link.side(m, w)) : L.Dict(U32)}
  +a = {L.Link.close_all(L.Tickets.calls(Tr.Tree.keys(~U32, open), open), m) : L.Link}
  +b = {L.Link.lose_all(L.Tickets.calls(Tr.Tree.keys(~U32, L.Side.keys(s)), L.Side.keys(s)), a) : L.Link}
  unheld_all(Tr.Tree.keys(~U32, L.View.has(L.Side.view(s))), v, b,
    F.lose_all(L.Tickets.calls(Tr.Tree.keys(~U32, L.Side.keys(s)), L.Side.keys(s)), v, a,
      F.close_all(L.Tickets.calls(Tr.Tree.keys(~U32, open), open), v, m, end_all(Tr.Tree.keys(~Unit, L.Side.work(s)), v, e, F.set(v, l, w, L.Side.end(s), h)))))

# A take
# ------

def woken(x: L.Woken, -other: L.Link -> L.Acting, +v: Ma.Calls(), h: F.Falls(v, G.Woken.link(x)), ih: @+m: L.Link -> F.Falls(v, m) -> F.Falls(v, Ms.Acting.link(other(m)))) -> F.Falls(v, Ms.Acting.link(L.Woken.act(x, other))):
  match x:
    case L.Woken{_, Some{_}}:
      h
    case L.Woken{+l, None{}}:
      ih(l)(h)

def runs(b: Bool, +l: L.Link, +w: L.Who, -other: L.Link -> L.Acting, +v: Ma.Calls(), h: F.Falls(v, l), ih: @+m: L.Link -> F.Falls(v, m) -> F.Falls(v, Ms.Acting.link(other(m)))) -> F.Falls(v, Ms.Acting.link(L.Runs.act(b, l, w, other))):
  match b:
    case True{}:
      h
    case False{}:
      woken(L.Link.near(l, w), other, v, R.looked(v, l, w, h), ih)

# LAW
def act(+v: Ma.Calls(), +l: L.Link, +w: L.Who, h: F.Falls(v, l)) -> F.Falls(v, Ms.Acting.link(L.Link.act(l, w))):
  runs(L.Side.runs(L.Link.side(l, w)), l, w, m => L.Link.act_of(m, L.Who.other(w), k => L.Acting{k, L.Act.idle{}}), v, h,
    +m => i => runs(L.Side.runs(L.Link.side(m, L.Who.other(w))), m, L.Who.other(w), k => L.Acting{k, L.Act.idle{}}, v, i, +k => j => j))

# LAW
def wake(+v: Ma.Calls(), +l: L.Link, +c: U32, h: F.Falls(v, l)) -> F.Falls(v, L.Link.wake(l, c)):
  F.stop_all(v, l, [c], h)

# The number
# ----------

def start(+l: L.Link) -> F.Falls(L.Link.calls(l), l):
  Tu.under.self(L.Link.calls(l))

# LAW: what falls has no more turns
def less(+l: L.Link, +m: L.Link, h: F.Falls(L.Link.calls(l), m)) -> Tu.Le(Sz.turns(m), Sz.turns(l)):
  Tu.total.le(L.Link.calls(m), L.Link.calls(l), h)

# LAW: from the message to the next one. A step takes other steps in between by F.told, act, wake and died
def pass(+l: L.Link, +ws: List<&2, L.Who>, +ss: List<&2, Ro.Say<L.Body>>, f: F.NoSubmits(ss)) -> Tu.Le(Sz.turns(L.Link.says(ss, L.Link.next(l, ws))), Sz.turns(l)):
  less(l, L.Link.says(ss, L.Link.next(l, ws)), F.says(ss, L.Link.calls(l), L.Link.next(l, ws), F.next(L.Link.calls(l), l, ws, start(l)), f))
