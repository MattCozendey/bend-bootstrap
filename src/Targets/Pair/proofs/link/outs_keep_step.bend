# The outside does not get more in the other steps
# ================================================

import Base
import ../../../../Shared/tree.bend as Tr
import ../../link.bend as L
import ./goes.bend as G
import ./marks_step.bend as Ms
import ./looks_step.bend as Ls
import ./outs_keep.bend as H
import ./outs_keep_row.bend as R

# A clean
# -------

def loose.same(l: L.Link) -> H.Same(l, Ls.Loose.link(L.Link.next_loose(l))):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, Nil{}, _}:
      Tuple{{==}, {==}}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, Con{_, _}, _}:
      Tuple{{==}, {==}}

def drops.side(s: L.Side, -x: L.Us(), -ws: List<&2, L.Who>) -> {H.side(L.Side.with_drops(s, x), ws) == H.side(s, ws) : H.Out}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def dropped(yes: Bool, +b: H.Base, +v: L.Who, +l: L.Link, +w: L.Who, +n: U32, h: H.Home(b, v, l)) -> H.Home(b, v, L.Link.offer_drop(yes, l, w, n)):
  match yes:
    case True{}:
      +s = {L.Side.with_drops(L.Link.side(l, w), Con{n, L.Side.drops(L.Link.side(l, w))}) : L.Side}
      H.set(b, v, l, w, s, h, drops.side(L.Link.side(l, w), Con{n, L.Side.drops(L.Link.side(l, w))}, H.places(l)))
    case False{}:
      h

def drop_from(+b: H.Base, +v: L.Who, +l: L.Link, w: L.Who, +n: U32, +h: H.Home(b, v, l)) -> H.Home(b, v, L.Link.drop_from(l, w, n)):
  match w:
    case L.Who.one{}:
      dropped(L.Link.holds(l, L.Who.one{}, n), b, v, l, L.Who.one{}, n, h)
    case L.Who.two{}:
      dropped(L.Link.holds(l, L.Who.two{}, n), b, v, l, L.Who.two{}, n, h)
    case L.Who.out{}:
      dropped(L.Link.holds(l, L.Who.out{}, n), b, v, l, L.Who.out{}, n, h)

def unused(yes: Bool, +b: H.Base, +v: L.Who, +l: L.Link, +n: U32, h: H.Home(b, v, l)) -> H.Home(b, v, L.Link.unused(yes, l, n)):
  match yes:
    case True{}:
      h
    case False{}:
      +a = {L.Link.drop_from(l, L.Who.one{}, n) : L.Link}
      +yes = {L.Link.drop_from(a, L.Who.two{}, n) : L.Link}
      R.settle(b, v, L.Link.drop_from(yes, L.Who.out{}, n), n, drop_from(b, v, yes, L.Who.out{}, n, drop_from(b, v, a, L.Who.two{}, n, drop_from(b, v, l, L.Who.one{}, n, h))))

def uncount(x: Maybe<&2, L.Shape>, +b: H.Base, +v: L.Who, +l: L.Link, +n: U32, h: H.Home(b, v, l)) -> H.Home(b, v, L.Link.uncount(x, l, n)):
  match x:
    case None{}:
      h
    case Some{+y}:
      +t = {Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, L.Shape.with_users(y, Nat.sub(L.Shape.users(y), 1n))) : L.Dict(L.Shape)}
      unused(Nat.is_lt(1n, L.Shape.users(y)), b, v, L.Link.with_shapes(l, t), n, H.same(b, v, l, L.Link.with_shapes(l, t), h, H.shapes.same(l, t)))

def loose.then(x: L.Loose, -more: L.Link -> L.Link, +b: H.Base, +v: L.Who, h: H.Home(b, v, Ls.Loose.link(x)), ih: @+m: L.Link -> H.Home(b, v, m) -> H.Home(b, v, more(m))) -> H.Home(b, v, L.Loose.then(x, more)):
  match x:
    case L.Loose{+l, Some{+n}}:
      ih(L.Link.uncount(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), l, n))(uncount(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), b, v, l, n, h))
    case L.Loose{_, None{}}:
      h

def count(n: Nat, +b: H.Base, +v: L.Who, +l: L.Link, h: H.Home(b, v, l)) -> H.Home(b, v, L.Link.count(n, l)):
  match n:
    case 0n:
      h
    case 1n+m:
      +y = {L.Link.next_loose(l) : L.Loose}
      loose.then(y, k => L.Link.count(m, k), b, v, H.same(b, v, l, Ls.Loose.link(y), h, loose.same(l)), +k => i => count(m, b, v, k, i))

# LAW
def clean(+b: H.Base, +v: L.Who, +l: L.Link, h: H.Home(b, v, l)) -> H.Home(b, v, L.Link.clean(l)):
  count(L.Link.cap(l), b, v, l, h)

def want(c: Maybe<&2, U32>, +b: H.Base, +v: L.Who, +l: L.Link, +w: L.Who, h: H.Home(b, v, l)) -> H.Home(b, v, L.Link.want(c, l, w)):
  match c:
    case Some{+n}:
      drop_from(b, v, l, w, n, h)
    case None{}:
      h

# LAW
def give_up(+b: H.Base, +v: L.Who, +l: L.Link, +w: L.Who, +k: U32, h: H.Home(b, v, l)) -> H.Home(b, v, L.Link.give_up(l, w, k)):
  want(Tr.Tree.get(~U32, L.View.cells(L.Side.view(L.Link.side(l, w))), k), b, v, l, w, h)

# A side ends
# -----------

def end_all(cs: L.Us(), +b: H.Base, +v: L.Who, +l: L.Link, h: H.Home(b, v, l)) -> H.Home(b, v, L.Link.end_all(cs, l)):
  match cs:
    case Nil{}:
      h
    case Con{+c, +rest}:
      end_all(rest, b, v, L.Link.ended(l, c, L.Answer.local{}), H.ended(b, v, l, c, L.Answer.local{}, h))

def unheld_all(ns: L.Us(), +b: H.Base, +v: L.Who, +l: L.Link, h: H.Home(b, v, l)) -> H.Home(b, v, L.Link.unheld_all(ns, l)):
  match ns:
    case Nil{}:
      h
    case Con{+n, +rest}:
      unheld_all(rest, b, v, L.Link.unheld(l, n), R.unheld(b, v, l, n, h))

# LAW
def died(+b: H.Base, +v: L.Who, +l: L.Link, h: H.Home(b, v, l)) -> H.Home(b, v, L.Link.died(l, v)):
  +s = {L.Link.side(l, v) : L.Side}
  +e = {L.Link.set(l, v, L.Side.end(s)) : L.Link}
  +m = {L.Link.end_all(Tr.Tree.keys(~Unit, L.Side.work(s)), e) : L.Link}
  +open = {L.Side.open(L.Link.side(m, v)) : L.Dict(U32)}
  +a = {L.Link.close_all(L.Tickets.calls(Tr.Tree.keys(~U32, open), open), m) : L.Link}
  +yes = {L.Link.lose_all(L.Tickets.calls(Tr.Tree.keys(~U32, L.Side.keys(s)), L.Side.keys(s)), a) : L.Link}
  unheld_all(Tr.Tree.keys(~U32, L.View.has(L.Side.view(s))), b, v, yes,
    H.lose_all(L.Tickets.calls(Tr.Tree.keys(~U32, L.Side.keys(s)), L.Side.keys(s)), b, v, a,
      H.close_all(L.Tickets.calls(Tr.Tree.keys(~U32, open), open), b, v, m, end_all(Tr.Tree.keys(~Unit, L.Side.work(s)), b, v, e, H.mine(b, v, l, L.Side.end(s), h)))))

# A take
# ------

def woken(x: L.Woken, -other: L.Link -> L.Acting, +b: H.Base, +v: L.Who, h: H.Home(b, v, G.Woken.link(x)), ih: @+m: L.Link -> H.Home(b, v, m) -> H.Home(b, v, Ms.Acting.link(other(m)))) -> H.Home(b, v, Ms.Acting.link(L.Woken.act(x, other))):
  match x:
    case L.Woken{_, Some{_}}:
      h
    case L.Woken{+l, None{}}:
      ih(l)(h)

def runs(yes: Bool, +l: L.Link, +w: L.Who, -other: L.Link -> L.Acting, +b: H.Base, +v: L.Who, h: H.Home(b, v, l), ih: @+m: L.Link -> H.Home(b, v, m) -> H.Home(b, v, Ms.Acting.link(other(m)))) -> H.Home(b, v, Ms.Acting.link(L.Runs.act(yes, l, w, other))):
  match yes:
    case True{}:
      h
    case False{}:
      woken(L.Link.near(l, w), other, b, v, R.looked(b, v, l, w, h), ih)

# LAW
def act(+b: H.Base, +v: L.Who, +l: L.Link, +w: L.Who, h: H.Home(b, v, l)) -> H.Home(b, v, Ms.Acting.link(L.Link.act(l, w))):
  runs(L.Side.runs(L.Link.side(l, w)), l, w, m => L.Link.act_of(m, L.Who.other(w), k => L.Acting{k, L.Act.idle{}}), b, v, h,
    +m => i => runs(L.Side.runs(L.Link.side(m, L.Who.other(w))), m, L.Who.other(w), k => L.Acting{k, L.Act.idle{}}, b, v, i, +k => j => j))

# LAW
def wake(+b: H.Base, +v: L.Who, +l: L.Link, +c: U32, h: H.Home(b, v, l)) -> H.Home(b, v, L.Link.wake(l, c)):
  H.stop_all(b, v, l, [c], h)
