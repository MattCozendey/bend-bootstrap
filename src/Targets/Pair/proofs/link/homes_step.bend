# The outside stays empty in the other steps
# ==========================================

import Base
import ../../../../Shared/tree.bend as Tr
import ../../link.bend as L
import ./atoms.bend as At
import ./goes.bend as G
import ./marks_step.bend as Ms
import ./looks_step.bend as Ls
import ./homes.bend as H
import ./homes_row.bend as R

# A clean
# -------

def loose.same(l: L.Link) -> H.Same(l, Ls.Loose.link(L.Link.next_loose(l))):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, Nil{}, _}:
      Tuple{{==}, {==}}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, Con{_, _}, _}:
      Tuple{{==}, {==}}

def dropped(b: Bool, +v: L.Who, +l: L.Link, +w: L.Who, +n: U32, +g: H.So(Bool.not(L.Who.is_same(w, L.Who.out{}))), h: H.Home(v, l)) -> H.Home(v, L.Link.offer_drop(b, l, w, n)):
  match b:
    case True{}:
      +s = {L.Side.with_drops(L.Link.side(l, w), Con{n, L.Side.drops(L.Link.side(l, w))}) : L.Side}
      H.move(v, l, L.Link.set(l, w, s), h, At.set.calls(l, w, s), H.role.sides(l, w, s, g))
    case False{}:
      h

# the outside holds nothing
def held(l: L.Link, +n: U32, h: H.Empty.out(H.out(l))) -> {L.Link.holds(l, L.Who.out{}, n) == False{} : Bool}:
  match l h:
    case L.Link{_, _, _, _, _, _, _, _, L.Side{L.View{+k, _, _}, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _} Tuple{_, Tuple{_, Tuple{e, _}}}:
      %Equal.sym(L.Dict(U32), k, Tr.Tree.none{}, e) : {L.Dict.has(~U32, _, n) == False{} : Bool}
      {==}

def drop_from(+v: L.Who, +l: L.Link, w: L.Who, +n: U32, +h: H.Home(v, l)) -> H.Home(v, L.Link.drop_from(l, w, n)):
  match w:
    case L.Who.one{}:
      dropped(L.Link.holds(l, L.Who.one{}, n), v, l, L.Who.one{}, n, {==}, h)
    case L.Who.two{}:
      dropped(L.Link.holds(l, L.Who.two{}, n), v, l, L.Who.two{}, n, {==}, h)
    case L.Who.out{}:
      %Equal.sym(Bool, L.Link.holds(l, L.Who.out{}, n), False{}, held(l, n, H.none(v, l, h))) : H.Home(v, L.Link.offer_drop(_, l, L.Who.out{}, n))
      h

def unused(b: Bool, +v: L.Who, +l: L.Link, +n: U32, h: H.Home(v, l)) -> H.Home(v, L.Link.unused(b, l, n)):
  match b:
    case True{}:
      h
    case False{}:
      +a = {L.Link.drop_from(l, L.Who.one{}, n) : L.Link}
      +b = {L.Link.drop_from(a, L.Who.two{}, n) : L.Link}
      R.settle(v, L.Link.drop_from(b, L.Who.out{}, n), n, drop_from(v, b, L.Who.out{}, n, drop_from(v, a, L.Who.two{}, n, drop_from(v, l, L.Who.one{}, n, h))))

def uncount(x: Maybe<&2, L.Shape>, +v: L.Who, +l: L.Link, +n: U32, h: H.Home(v, l)) -> H.Home(v, L.Link.uncount(x, l, n)):
  match x:
    case None{}:
      h
    case Some{+y}:
      +t = {Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, L.Shape.with_users(y, Nat.sub(L.Shape.users(y), 1n))) : L.Dict(L.Shape)}
      unused(Nat.is_lt(1n, L.Shape.users(y)), v, L.Link.with_shapes(l, t), n, H.same(v, l, L.Link.with_shapes(l, t), h, H.shapes.same(l, t)))

def loose.then(x: L.Loose, -more: L.Link -> L.Link, +v: L.Who, h: H.Home(v, Ls.Loose.link(x)), ih: @+m: L.Link -> H.Home(v, m) -> H.Home(v, more(m))) -> H.Home(v, L.Loose.then(x, more)):
  match x:
    case L.Loose{+l, Some{+n}}:
      ih(L.Link.uncount(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), l, n))(uncount(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), v, l, n, h))
    case L.Loose{_, None{}}:
      h

def count(n: Nat, +v: L.Who, +l: L.Link, h: H.Home(v, l)) -> H.Home(v, L.Link.count(n, l)):
  match n:
    case 0n:
      h
    case 1n+m:
      +y = {L.Link.next_loose(l) : L.Loose}
      loose.then(y, k => L.Link.count(m, k), v, H.same(v, l, Ls.Loose.link(y), h, loose.same(l)), +k => i => count(m, v, k, i))

# LAW
def clean(+v: L.Who, +l: L.Link, h: H.Home(v, l)) -> H.Home(v, L.Link.clean(l)):
  count(L.Link.cap(l), v, l, h)

def want(c: Maybe<&2, U32>, +v: L.Who, +l: L.Link, +w: L.Who, h: H.Home(v, l)) -> H.Home(v, L.Link.want(c, l, w)):
  match c:
    case Some{+n}:
      drop_from(v, l, w, n, h)
    case None{}:
      h

# LAW
def give_up(+v: L.Who, +l: L.Link, +w: L.Who, +k: U32, h: H.Home(v, l)) -> H.Home(v, L.Link.give_up(l, w, k)):
  want(Tr.Tree.get(~U32, L.View.cells(L.Side.view(L.Link.side(l, w))), k), v, l, w, h)

# A side ends
# -----------

def end_all(cs: L.Us(), +v: L.Who, +l: L.Link, h: H.Home(v, l)) -> H.Home(v, L.Link.end_all(cs, l)):
  match cs:
    case Nil{}:
      h
    case Con{+c, +rest}:
      end_all(rest, v, L.Link.ended(l, c, L.Answer.local{}), H.ended(v, l, c, L.Answer.local{}, h))

def unheld_all(ns: L.Us(), +v: L.Who, +l: L.Link, h: H.Home(v, l)) -> H.Home(v, L.Link.unheld_all(ns, l)):
  match ns:
    case Nil{}:
      h
    case Con{+n, +rest}:
      unheld_all(rest, v, L.Link.unheld(l, n), R.unheld(v, l, n, h))

# LAW
def died(+v: L.Who, +l: L.Link, h: H.Home(v, l)) -> H.Home(v, L.Link.died(l, v)):
  +s = {L.Link.side(l, v) : L.Side}
  +e = {L.Link.set(l, v, L.Side.end(s)) : L.Link}
  +m = {L.Link.end_all(Tr.Tree.keys(~Unit, L.Side.work(s)), e) : L.Link}
  +open = {L.Side.open(L.Link.side(m, v)) : L.Dict(U32)}
  +a = {L.Link.close_all(L.Tickets.calls(Tr.Tree.keys(~U32, open), open), m) : L.Link}
  +b = {L.Link.lose_all(L.Tickets.calls(Tr.Tree.keys(~U32, L.Side.keys(s)), L.Side.keys(s)), a) : L.Link}
  unheld_all(Tr.Tree.keys(~U32, L.View.has(L.Side.view(s))), v, b,
    H.lose_all(L.Tickets.calls(Tr.Tree.keys(~U32, L.Side.keys(s)), L.Side.keys(s)), v, a,
      H.close_all(L.Tickets.calls(Tr.Tree.keys(~U32, open), open), v, m, end_all(Tr.Tree.keys(~Unit, L.Side.work(s)), v, e, H.mine(v, l, L.Side.end(s), h)))))

# A take
# ------

def woken(x: L.Woken, -other: L.Link -> L.Acting, +v: L.Who, h: H.Home(v, G.Woken.link(x)), ih: @+m: L.Link -> H.Home(v, m) -> H.Home(v, Ms.Acting.link(other(m)))) -> H.Home(v, Ms.Acting.link(L.Woken.act(x, other))):
  match x:
    case L.Woken{_, Some{_}}:
      h
    case L.Woken{+l, None{}}:
      ih(l)(h)

def runs(b: Bool, +l: L.Link, +w: L.Who, -other: L.Link -> L.Acting, +v: L.Who, h: H.Home(v, l), ih: @+m: L.Link -> H.Home(v, m) -> H.Home(v, Ms.Acting.link(other(m)))) -> H.Home(v, Ms.Acting.link(L.Runs.act(b, l, w, other))):
  match b:
    case True{}:
      h
    case False{}:
      woken(L.Link.near(l, w), other, v, R.looked(v, l, w, h), ih)

# LAW
def act(+v: L.Who, +l: L.Link, +w: L.Who, h: H.Home(v, l)) -> H.Home(v, Ms.Acting.link(L.Link.act(l, w))):
  runs(L.Side.runs(L.Link.side(l, w)), l, w, m => L.Link.act_of(m, L.Who.other(w), k => L.Acting{k, L.Act.idle{}}), v, h,
    +m => i => runs(L.Side.runs(L.Link.side(m, L.Who.other(w))), m, L.Who.other(w), k => L.Acting{k, L.Act.idle{}}, v, i, +k => j => j))

# LAW
def wake(+v: L.Who, +l: L.Link, +c: U32, h: H.Home(v, l)) -> H.Home(v, L.Link.wake(l, c)):
  H.stop_all(v, l, [c], h)
