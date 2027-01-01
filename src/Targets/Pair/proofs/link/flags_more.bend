# Who runs and who is dead stays: the look, the clean and a cell that is given up
# ===============================================================================
#
# Written by mkmore.py out of below_row.tpl.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../link.bend as L
import ./flags.bend as Fg9
def So(b: Bool) -> Data:
  {b == True{} : Bool}

# Blocks that go
# --------------

def drops(b: Bool, +l: L.Link, +w: L.Who, +n: U32) -> Fg9.On(l, L.Link.offer_drop(b, l, w, n)):
  match b:
    case True{}:
      Fg9.set(l, w, L.Side.with_drops(L.Link.side(l, w), Con{n, L.Side.drops(L.Link.side(l, w))}), Fg9.keep.drops(L.Link.side(l, w), Con{n, L.Side.drops(L.Link.side(l, w))}))
    case False{}:
      Fg9.self(l)

def drop_from(+l: L.Link, +w: L.Who, +n: U32) -> Fg9.On(l, L.Link.drop_from(l, w, n)):
  drops(L.Link.holds(l, w, n), l, w, n)

def bury.is(m: Maybe<&2, L.Shape>, l: L.Link, -n: U32) -> {Fg9.fg(L.Link.bury(m, l, n)) == Fg9.fg(l) : Fg9.Fg}:
  match m l:
    case Some{L.Shape{_, _, _}} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}
    case None{} _:
      {==}

def settle.if(b: Bool, +l: L.Link, +n: U32) -> Fg9.On(l, L.Link.settle.if(b, l, n)):
  match b:
    case True{}:
      Fg9.self(l)
    case False{}:
      bury.is(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), l, n)

def settle(+l: L.Link, +n: U32) -> Fg9.On(l, L.Link.settle(l, n)):
  settle.if(L.Link.holds(l, L.Who.one{}, n) || L.Link.holds(l, L.Who.two{}, n) || L.Link.holds(l, L.Who.out{}, n), l, n)

def unused(b: Bool, +l: L.Link, +n: U32) -> Fg9.On(l, L.Link.unused(b, l, n)):
  match b:
    case True{}:
      Fg9.self(l)
    case False{}:
      +a = {L.Link.drop_from(l, L.Who.one{}, n) : L.Link}
      +b2 = {L.Link.drop_from(a, L.Who.two{}, n) : L.Link}
      +c = {L.Link.drop_from(b2, L.Who.out{}, n) : L.Link}
      Fg9.then(l, c, L.Link.settle(c, n), Fg9.then(l, b2, c, Fg9.then(l, a, b2, drop_from(l, L.Who.one{}, n), drop_from(a, L.Who.two{}, n)), drop_from(b2, L.Who.out{}, n)), settle(c, n))

def uncount(m: Maybe<&2, L.Shape>, +l: L.Link, +n: U32) -> Fg9.On(l, L.Link.uncount(m, l, n)):
  match m:
    case None{}:
      Fg9.self(l)
    case Some{+y}:
      +t = {Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, L.Shape.with_users(y, Nat.sub(L.Shape.users(y), 1n))) : L.Dict(L.Shape)}
      Fg9.then(l, L.Link.with_shapes(l, t), L.Link.unused(Nat.is_lt(1n, L.Shape.users(y)), L.Link.with_shapes(l, t), n), Fg9.with_shapes(l, t), unused(Nat.is_lt(1n, L.Shape.users(y)), L.Link.with_shapes(l, t), n))

def Loose.link(x: L.Loose) -> L.Link:
  match x:
    case L.Loose{l, _}:
      l

def loose.is(l: L.Link) -> {Fg9.fg(Loose.link(L.Link.next_loose(l))) == Fg9.fg(l) : Fg9.Fg}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, Con{_, _}, _}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, Nil{}, _}:
      {==}

def loose.then(x: L.Loose, +l: L.Link, more: L.Link -> L.Link, h: Fg9.On(l, Loose.link(x)), ih: @+k: L.Link -> Fg9.On(k, more(k))) -> Fg9.On(l, L.Loose.then(x, more)):
  match x:
    case L.Loose{+k, Some{+n}}:
      +z = {L.Link.uncount(Tr.Tree.get(~L.Shape, L.Link.shapes(k), n), k, n) : L.Link}
      Fg9.then(l, z, more(z), Fg9.then(l, k, z, h, uncount(Tr.Tree.get(~L.Shape, L.Link.shapes(k), n), k, n)), ih(z))
    case L.Loose{_, None{}}:
      h

def count(n: Nat, +l: L.Link) -> Fg9.On(l, L.Link.count(n, l)):
  match n:
    case 0n:
      Fg9.self(l)
    case 1n+(+m):
      loose.then(L.Link.next_loose(l), l, k => L.Link.count(m, k), loose.is(l), +k => count(m, k))

# LAW: the count of the users
def clean(+l: L.Link) -> Fg9.On(l, L.Link.clean(l)):
  count(L.Link.cap(l), l)

def want(m: Maybe<&2, U32>, +l: L.Link, +w: L.Who) -> Fg9.On(l, L.Link.want(m, l, w)):
  match m:
    case Some{+n}:
      drop_from(l, w, n)
    case None{}:
      Fg9.self(l)

# LAW: a cell that is given up
def give_up(+l: L.Link, +w: L.Who, +k: U32) -> Fg9.On(l, L.Link.give_up(l, w, k)):
  want(Tr.Tree.get(~U32, L.View.cells(L.Side.view(L.Link.side(l, w))), k), l, w)

def unheld.if(b: Bool, +l: L.Link, +n: U32) -> Fg9.On(l, L.Link.unheld.if(b, l, n)):
  match b:
    case True{}:
      Fg9.self(l)
    case False{}:
      settle(l, n)

def unheld(+l: L.Link, +n: U32) -> Fg9.On(l, L.Link.unheld(l, n)):
  unheld.if(L.Shape.is_used(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n)), l, n)

def unheld_all(ns: L.Us(), +l: L.Link) -> Fg9.On(l, L.Link.unheld_all(ns, l)):
  match ns:
    case Nil{}:
      Fg9.self(l)
    case Con{+n, +rest}:
      Fg9.then(l, L.Link.unheld(l, n), L.Link.unheld_all(rest, L.Link.unheld(l, n)), unheld(l, n), unheld_all(rest, L.Link.unheld(l, n)))

def Woken.link(x: L.Woken) -> L.Link:
  match x:
    case L.Woken{l, _}:
      l

def wait.near(x: L.Wait, +l: L.Link, +w: L.Who) -> Fg9.On(l, Woken.link(L.Wait.near(x, l, w))):
  match x:
    case L.Wait.named{+cs, +wake}:
      Fg9.set(l, w, L.Side.with_wait(L.Link.side(l, w), L.Wait.named{cs, L.Calls.near(wake, l, w)}), Fg9.keep.wait(L.Link.side(l, w), L.Wait.named{cs, L.Calls.near(wake, l, w)}))
    case L.Wait.any{}:
      Fg9.self(l)
    case L.Wait.none{}:
      Fg9.self(l)
    case L.Wait.user{}:
      Fg9.self(l)

def near.if(b: Bool, +l: L.Link, +w: L.Who) -> Fg9.On(l, Woken.link(L.Woken.if(b, l, w))):
  match b:
    case True{}:
      wait.near(L.Side.wait(L.Link.side(l, w)), l, w)
    case False{}:
      Fg9.self(l)

# LAW: a look at what the other role has
def near(+l: L.Link, +w: L.Who) -> Fg9.On(l, Woken.link(L.Link.near(l, w))):
  near.if(L.Side.is_idle(L.Link.side(l, w)) && Bool.not(L.Side.hears(L.Link.side(l, w))), l, w)

def Rest.link(x: L.Rest) -> L.Link:
  match x:
    case L.Rest{l, _}:
      l

def woken.rest(x: L.Woken, -w: L.Who, -l: L.Link, h: Fg9.On(l, Woken.link(x))) -> Fg9.On(l, Rest.link(L.Woken.rest(x, w))):
  match x:
    case L.Woken{_, _}:
      h

def rest.all(x: L.Rest, b: Bool, -l: L.Link, h: Fg9.On(l, Rest.link(x))) -> Fg9.On(l, Rest.link(L.Rest.all(x, b))):
  match x b:
    case L.Rest{_, _} True{}:
      h
    case L.Rest{_, _} False{}:
      h

def rest.or(x: L.Rest, more: L.Link -> L.Rest, +l: L.Link, h: Fg9.On(l, Rest.link(x)), ih: @+k: L.Link -> Fg9.On(k, Rest.link(more(k)))) -> Fg9.On(l, Rest.link(L.Rest.or(x, more))):
  match x:
    case L.Rest{_, Some{_}}:
      h
    case L.Rest{+k, None{}}:
      Fg9.then(l, k, Rest.link(more(k)), h, ih(k))

def rest(b: Bool, +l: L.Link, +o: Bool) -> Fg9.On(l, Rest.link(L.Link.rest(b, l, o))):
  match b:
    case True{}:
      rest.all(L.Woken.rest(L.Link.near(l, L.Who.one{}), L.Who.one{}), o || Bool.not(L.Link.runs(l)), l, woken.rest(L.Link.near(l, L.Who.one{}), L.Who.one{}, l, near(l, L.Who.one{})))
    case False{}:
      rest.all(L.Rest.or(L.Woken.rest(L.Link.near(l, L.Who.one{}), L.Who.one{}), (+m) => L.Rest.or(L.Woken.rest(L.Link.near(m, L.Who.two{}), L.Who.two{}), k => L.Rest{k, None{}})), Bool.not(L.Link.runs(l)) && Nat.is_lt(0n, L.Side.count(L.Link.side(l, L.Who.out{}))), l,
        rest.or(L.Woken.rest(L.Link.near(l, L.Who.one{}), L.Who.one{}), (+m) => L.Rest.or(L.Woken.rest(L.Link.near(m, L.Who.two{}), L.Who.two{}), k => L.Rest{k, None{}}), l, woken.rest(L.Link.near(l, L.Who.one{}), L.Who.one{}, l, near(l, L.Who.one{})),
          +m => rest.or(L.Woken.rest(L.Link.near(m, L.Who.two{}), L.Who.two{}), k => L.Rest{k, None{}}, m, woken.rest(L.Link.near(m, L.Who.two{}), L.Who.two{}, m, near(m, L.Who.two{})), +k => Fg9.self(k))))
