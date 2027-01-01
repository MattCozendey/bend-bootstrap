# What a side looks at in a clean, and when a side ends
# ==========================================

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./every.bend as Ev
import ./atoms.bend as At
import ./keys.bend as Ks
import ./marks.bend as Ma
import ./marks_ops.bend as M0
import ./looks.bend as Lk
import ./marks_step.bend as Ms
import ./looks_ops.bend as Mo
import ./looks_end.bend as Me
import ./looks_new.bend as Mn
import ./looks_row.bend as Mr
import ./goes.bend as G

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# A clean
# -------

def offer_drop(b: Bool, +v: L.Who, +l: L.Link, +w: L.Who, +n: U32, h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.offer_drop(b, l, w, n)):
  match b:
    case True{}:
      Mr.dropped(v, l, w, Con{n, L.Side.drops(L.Link.side(l, w))}, h)
    case False{}:
      h

def drop_from(+v: L.Who, +l: L.Link, +w: L.Who, +n: U32, h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.drop_from(l, w, n)):
  offer_drop(L.Link.holds(l, w, n), v, l, w, n, h)

def unused(b: Bool, +v: L.Who, +l: L.Link, +n: U32, h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.unused(b, l, n)):
  match b:
    case True{}:
      h
    case False{}:
      +a = {L.Link.drop_from(l, L.Who.one{}, n) : L.Link}
      +b = {L.Link.drop_from(a, L.Who.two{}, n) : L.Link}
      Mr.settle(v, L.Link.drop_from(b, L.Who.out{}, n), n, drop_from(v, b, L.Who.out{}, n, drop_from(v, a, L.Who.two{}, n, drop_from(v, l, L.Who.one{}, n, h))))

def uncount(x: Maybe<&2, L.Shape>, +v: L.Who, +l: L.Link, +n: U32, h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.uncount(x, l, n)):
  match x:
    case None{}:
      h
    case Some{+y}:
      +t = {Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, L.Shape.with_users(y, Nat.sub(L.Shape.users(y), 1n))) : L.Dict(L.Shape)}
      unused(Nat.is_lt(1n, L.Shape.users(y)), v, L.Link.with_shapes(l, t), n, Mn.by(v, l, L.Link.with_shapes(l, t), h, Mn.shapes.same(l, t, v)))

def Loose.link(x: L.Loose) -> L.Link:
  match x:
    case L.Loose{l, _}:
      l

def next_loose(l: L.Link, v: L.Who) -> Mn.Alike(l, Loose.link(L.Link.next_loose(l)), v):
  match l v:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, Nil{}, _} L.Who.one{}:
      Tuple{{==}, {==}}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, Nil{}, _} L.Who.two{}:
      Tuple{{==}, {==}}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, Nil{}, _} L.Who.out{}:
      Tuple{{==}, {==}}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, Con{_, _}, _} L.Who.one{}:
      Tuple{{==}, {==}}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, Con{_, _}, _} L.Who.two{}:
      Tuple{{==}, {==}}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, Con{_, _}, _} L.Who.out{}:
      Tuple{{==}, {==}}

def loose.then(x: L.Loose, -more: L.Link -> L.Link, +v: L.Who, h: Lk.Looks(v, Loose.link(x)), ih: @+m: L.Link -> Lk.Looks(v, m) -> Lk.Looks(v, more(m))) -> Lk.Looks(v, L.Loose.then(x, more)):
  match x:
    case L.Loose{+l, Some{+n}}:
      ih(L.Link.uncount(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), l, n))(uncount(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), v, l, n, h))
    case L.Loose{_, None{}}:
      h

def count(n: Nat, +v: L.Who, +l: L.Link, h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.count(n, l)):
  match n:
    case 0n:
      h
    case 1n+m:
      +y = {L.Link.next_loose(l) : L.Loose}
      loose.then(y, k => L.Link.count(m, k), v, Mn.by(v, l, Loose.link(y), h, next_loose(l, v)), +k => i => count(m, v, k, i))

# LAW
def clean(+v: L.Who, +l: L.Link, h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.clean(l)):
  count(L.Link.cap(l), v, l, h)

def want(c: Maybe<&2, U32>, +v: L.Who, +l: L.Link, +w: L.Who, h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.want(c, l, w)):
  match c:
    case Some{+n}:
      drop_from(v, l, w, n, h)
    case None{}:
      h

# LAW
def give_up(+v: L.Who, +l: L.Link, +w: L.Who, +k: U32, h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.give_up(l, w, k)):
  want(Tr.Tree.get(~U32, L.View.cells(L.Side.view(L.Link.side(l, w))), k), v, l, w, h)

# A side ends
# -----------

def end.see(s: L.Side) -> {Lk.see(L.Side.end(s)) == Lk.Seen{L.Wait.none{}, Tr.Tree.none{}} : Lk.Seen}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def end(+v: L.Who, +l: L.Link, +w: L.Who, +s: L.Side, h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.set(l, w, L.Side.end(s))):
  Mn.other(v, l, w, L.Side.end(s), h, (%Equal.sym(Lk.Seen, Lk.see(L.Side.end(s)), Lk.Seen{L.Wait.none{}, Tr.Tree.none{}}, end.see(s)) : Lk.Sees(_); Mn.quiet(L.Wait.none{}, {==})))

def end_all(cs: L.Us(), +v: L.Who, +l: L.Link, h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.end_all(cs, l)):
  match cs:
    case Nil{}:
      h
    case Con{+c, +rest}:
      end_all(rest, v, L.Link.ended(l, c, L.Answer.local{}), Me.ended(v, l, c, L.Answer.local{}, h))

def unheld_all(ns: L.Us(), +v: L.Who, +l: L.Link, h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.unheld_all(ns, l)):
  match ns:
    case Nil{}:
      h
    case Con{+n, +rest}:
      unheld_all(rest, v, L.Link.unheld(l, n), Mr.unheld(v, l, n, h))

# LAW
def died(+v: L.Who, +l: L.Link, +w: L.Who, h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.died(l, w)):
  +s = {L.Link.side(l, w) : L.Side}
  +e = {L.Link.set(l, w, L.Side.end(s)) : L.Link}
  +m = {L.Link.end_all(Tr.Tree.keys(~Unit, L.Side.work(s)), e) : L.Link}
  +open = {L.Side.open(L.Link.side(m, w)) : L.Dict(U32)}
  +a = {L.Link.close_all(L.Tickets.calls(Tr.Tree.keys(~U32, open), open), m) : L.Link}
  +b = {L.Link.lose_all(L.Tickets.calls(Tr.Tree.keys(~U32, L.Side.keys(s)), L.Side.keys(s)), a) : L.Link}
  unheld_all(Tr.Tree.keys(~U32, L.View.has(L.Side.view(s))), v, b,
    Mn.lose_all(L.Tickets.calls(Tr.Tree.keys(~U32, L.Side.keys(s)), L.Side.keys(s)), v, a,
      Me.close_all(L.Tickets.calls(Tr.Tree.keys(~U32, open), open), v, m, end_all(Tr.Tree.keys(~Unit, L.Side.work(s)), v, e, end(v, l, w, s, h)))))

# The first state
# ---------------

def new.main(b: Bool) -> Lk.Sees(Lk.Seen{Bool.pick(L.Wait, b, L.Wait.user{}, L.Wait.none{}), Tr.Tree.none{}}):
  match b:
    case True{}:
      Mn.quiet(L.Wait.user{}, {==})
    case False{}:
      Mn.quiet(L.Wait.none{}, {==})

# LAW
def new(+v: L.Who, +main: Bool, +cap: Nat, +slots: U32) -> Lk.Looks(v, L.Link.new(main, cap, slots)):
  match v:
    case L.Who.one{}:
      new.main(main)
    case L.Who.two{}:
      Mn.quiet(L.Wait.none{}, {==})
    case L.Who.out{}:
      Mn.quiet(L.Wait.none{}, {==})

# A take
# ------

def woken(x: L.Woken, -other: L.Link -> L.Acting, +v: L.Who, h: Lk.Looks(v, G.Woken.link(x)), ih: @+m: L.Link -> Lk.Looks(v, m) -> Lk.Looks(v, Ms.Acting.link(other(m)))) -> Lk.Looks(v, Ms.Acting.link(L.Woken.act(x, other))):
  match x:
    case L.Woken{_, Some{_}}:
      h
    case L.Woken{+l, None{}}:
      ih(l)(h)

def runs(b: Bool, +l: L.Link, +w: L.Who, -other: L.Link -> L.Acting, +v: L.Who, h: Lk.Looks(v, l), ih: @+m: L.Link -> Lk.Looks(v, m) -> Lk.Looks(v, Ms.Acting.link(other(m)))) -> Lk.Looks(v, Ms.Acting.link(L.Runs.act(b, l, w, other))):
  match b:
    case True{}:
      h
    case False{}:
      woken(L.Link.near(l, w), other, v, Mr.looked(v, l, w, h), ih)

# LAW
def act(+v: L.Who, +l: L.Link, +w: L.Who, h: Lk.Looks(v, l)) -> Lk.Looks(v, Ms.Acting.link(L.Link.act(l, w))):
  runs(L.Side.runs(L.Link.side(l, w)), l, w, m => L.Link.act_of(m, L.Who.other(w), k => L.Acting{k, L.Act.idle{}}), v, h,
    +m => i => runs(L.Side.runs(L.Link.side(m, L.Who.other(w))), m, L.Who.other(w), k => L.Acting{k, L.Act.idle{}}, v, i, +k => j => j))

# LAW
def wake(+v: L.Who, +l: L.Link, +c: U32, h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.wake(l, c)):
  Me.stop_all(v, l, [c], h)
