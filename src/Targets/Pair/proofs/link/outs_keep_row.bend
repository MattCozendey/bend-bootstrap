# The outside does not get more while a row of a role is made
# ===========================================================

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../role.bend as Ro
import ../../link.bend as L
import ./goes.bend as G
import ./outs_keep.bend as H

def In(+b: H.Base, +v: L.Who, +x: L.Line) -> Data:
  H.Home(b, v, L.Line.link(x))

def LineIn(+b: H.Base, +v: L.Who, m: Maybe<&2, L.Line>) -> Data:
  match m:
    case Some{+z}:
      In(b, v, z)
    case None{}:
      Unit

# One command
# -----------

def with(+b: H.Base, +v: L.Who, x: L.Line, -m: L.Link, h: H.Home(b, v, m)) -> In(b, v, L.Line.with_link(x, m)):
  match x:
    case L.Line{_, _, _, _}:
      h

def short(+b: H.Base, +v: L.Who, yes: Bool, x: L.Line, -ends: Bool, -f: L.Link -> L.Link, -p: L.Put, h: H.Home(b, v, f(L.Line.link(x)))) -> LineIn(b, v, L.Line.short.if(yes, x, ends, f, p)):
  match yes x:
    case True{} L.Line{_, _, _, _}:
      h
    case False{} L.Line{_, _, _, _}:
      Unit{}

def viewed(+l: L.Link, +w: L.Who, +u: L.View) -> L.Link:
  L.Link.set(l, w, L.Side.with_view(L.Link.side(l, w), u))

def long(+b: H.Base, +v: L.Who, c: Maybe<&2, L.Cut>, yes: Bool, x: L.Line, -ends: Bool, -n: U32, -f: L.Link -> L.Link, -p: U32 -> List<&2, Ro.Slice<L.Body>> -> L.Put, -none: L.Line -> Maybe<&2, L.Line>, h: @+u: L.View -> H.Home(b, v, f(viewed(L.Line.link(x), v, u))), i: LineIn(b, v, none(x))) -> LineIn(b, v, L.Line.long(c, yes, x, ends, v, n, f, p, none)):
  match c yes x:
    case Some{L.Cut{+u, _, _}} _ L.Line{_, _, _, _}:
      h(u)
    case None{} True{} L.Line{_, _, _, _}:
      i
    case None{} False{} L.Line{_, _, _, _}:
      Unit{}

def view(+b: H.Base, +v: L.Who, +l: L.Link, +u: L.View, h: H.Home(b, v, l)) -> H.Home(b, v, viewed(l, v, u)):
  H.mine(b, v, l, L.Side.with_view(L.Link.side(l, v), u), h)

def away(w: L.Who, root: Maybe<&2, U32>, +b: H.Base, +v: L.Who, +l: L.Link, +c: U32, h: H.Home(b, v, l)) -> H.Home(b, v, L.Link.away(l, w, root, c)):
  match w root:
    case L.Who.out{} Some{+r}:
      H.edit.away(b, v, l, r, L.Marks.add(L.Call.away(L.Link.call(l, r)), c), h)
    case L.Who.out{} None{}:
      h
    case L.Who.one{} _:
      h
    case L.Who.two{} _:
      h

def gone(+b: H.Base, +v: L.Who, +l: L.Link, +c: U32, h: H.Home(b, v, l)) -> H.Home(b, v, L.Link.no(L.Link.free(l, c), c)):
  H.answer(b, v, L.Link.free(l, c), c, L.Answer.local{}, H.right(b, v, l, L.Link.free(l, c), H.free(b, v, l, c, h)))

def at.fine(w: L.Who, g: H.So(Bool.not(L.Who.is_same(w, L.Who.out{})))) -> H.Fine(L.Runs.at{w}):
  match w:
    case L.Who.one{}:
      {==}
    case L.Who.two{}:
      {==}
    case L.Who.out{}:
      K.ff(H.Fine(L.Runs.at{L.Who.out{}}), g)

def sent(+b: H.Base, +v: L.Who, +l: L.Link, +root: Maybe<&2, U32>, +c: U32, +h: H.Home(b, v, l)) -> H.Home(b, v, L.Link.away(L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{v})), v, root, c)):
  away(v, root, b, v, L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{v})), c, H.edit.runs(b, v, l, c, L.Runs.at{v}, h, at.fine(v, H.role(b, v, l, h))))

def submit(yes: Bool, +b: H.Base, +v: L.Who, +x: L.Line, +c: U32, +y: L.Call, +h: In(b, v, x)) -> LineIn(b, v, L.Line.submit(yes, x, v, c, y)):
  match yes:
    case False{}:
      h
    case True{}:
      +l = {L.Line.link(x) : L.Link}
      long(b, v, L.Link.cut(l, v, L.Call.node(y), L.Line.room(x)), L.Line.is_empty(x), x, True{}, L.Call.node(y), k => L.Link.away(L.Link.edit(k, c, z => L.Call.with_runs(z, L.Runs.at{v})), v, L.Call.root(y), c), cell => ss => L.Put.call{L.Root.ticket(L.Call.root(y), l), c, cell, ss},
        z => Some{L.Line.with_link(z, L.Link.no(L.Link.free(l, c), c))}, +u => sent(b, v, viewed(l, v, u), L.Call.root(y), c, view(b, v, l, u, h)), with(b, v, x, L.Link.no(L.Link.free(l, c), c), gone(b, v, l, c, h)))

def cancel(yes: Bool, +b: H.Base, +v: L.Who, +x: L.Line, +c: U32, +h: In(b, v, x)) -> LineIn(b, v, L.Line.cancel(yes, x, c)):
  match yes:
    case False{}:
      h
    case True{}:
      +l = {L.Line.link(x) : L.Link}
      short(b, v, L.Line.is_empty(x) || Nat.is_le(16n, L.Line.room(x)), x, False{}, k => L.Link.tidy(L.Link.over(k, c), c), L.Put.stop{c}, H.right(b, v, L.Link.over(l, c), L.Link.tidy(L.Link.over(l, c), c), H.tidy(b, v, L.Link.over(l, c), c, H.over(b, v, l, c, h))))

def answer(yes: Bool, a: L.Answer, +b: H.Base, +v: L.Who, +x: L.Line, +ends: Bool, +c: U32, +t: U32, +h: In(b, v, x)) -> LineIn(b, v, L.Line.answer(yes, a, x, ends, v, c, t)):
  match yes a:
    case False{} _:
      h
    case True{} L.Answer.none{}:
      h
    case True{} L.Answer.local{}:
      short(b, v, L.Line.is_empty(x) || Nat.is_le(16n, L.Line.room(x)), x, ends, l => L.Link.close(l, c), L.Put.local{t}, H.close(b, v, L.Line.link(x), c, h))
    case True{} L.Answer.value{+n}:
      long(b, v, L.Link.cut(L.Line.link(x), v, n, L.Line.room(x)), L.Line.is_empty(x), x, ends, n, l => L.Link.close(l, c), cell => ss => L.Put.value{t, cell, ss}, z => L.Line.short(z, ends, l => L.Link.close(l, c), L.Put.local{t}),
        +u => H.close(b, v, viewed(L.Line.link(x), v, u), c, view(b, v, L.Line.link(x), u, h)), short(b, v, L.Line.is_empty(x) || Nat.is_le(16n, L.Line.room(x)), x, ends, l => L.Link.close(l, c), L.Put.local{t}, H.close(b, v, L.Line.link(x), c, h)))

def one(d: L.What, +b: H.Base, +v: L.Who, +x: L.Line, +c: U32, +y: L.Call, +h: In(b, v, x)) -> LineIn(b, v, L.Line.one.of(d, v, x, c, y)):
  match d:
    case L.What.submit{}:
      submit(L.Runs.is_new(L.Call.runs(y), v), b, v, x, c, y, h)
    case L.What.cancel{}:
      cancel(L.Runs.is_stop(L.Call.runs(y), v), b, v, x, c, h)
    case L.What.answer{}:
      answer(L.Call.is_open(y) && L.Who.is_same(L.Call.from(y), v), L.Call.answer(y), b, v, x, L.Side.ends(L.Link.side(L.Line.link(x), v), c), c, L.Call.t(y), h)

# The queues
# ----------

def WentIn(+b: H.Base, +v: L.Who, g: L.Went) -> Data:
  match g:
    case L.Went{x, _}:
      In(b, v, x)

def TakenIn(+b: H.Base, +v: L.Who, g: L.Taken) -> Data:
  match g:
    case L.Taken{x, _}:
      In(b, v, x)

def next(+b: H.Base, +v: L.Who, m: Maybe<&2, L.Line>, -x: L.Line, -all: L.Us(), -more: L.Line -> L.Went, h: In(b, v, x), a: LineIn(b, v, m), ih: @+z: L.Line -> In(b, v, z) -> WentIn(b, v, more(z))) -> WentIn(b, v, L.Went.next(m, x, all, more)):
  match m:
    case Some{+z}:
      ih(z)(a)
    case None{}:
      h

def go(cs: L.Us(), +b: H.Base, +v: L.Who, +d: L.What, +x: L.Line, +h: In(b, v, x)) -> WentIn(b, v, L.Line.go(cs, d, v, x)):
  match cs:
    case Nil{}:
      h
    case Con{+c, +rest}:
      next(b, v, L.Line.one(d, v, x, c), x, Con{c, rest}, y => L.Line.go(rest, d, v, y), h, one(d, b, v, x, c, L.Link.call(L.Line.link(x), c), h), +z => a => go(rest, b, v, d, z, a))

def done(+b: H.Base, +v: L.Who, g: L.Went, h: WentIn(b, v, g)) -> TakenIn(b, v, L.Went.done(g)):
  match g:
    case L.Went{_, _}:
      h

def late(+b: H.Base, +v: L.Who, g: L.Went, +q: L.Us(), +d: L.What, h: WentIn(b, v, g)) -> TakenIn(b, v, L.Went.late(g, q, d, v)):
  match g:
    case L.Went{+x, Nil{}}:
      done(b, v, L.Line.go(List.reverse(&2, U32, q), d, v, x), go(List.reverse(&2, U32, q), b, v, d, x, h))
    case L.Went{_, Con{_, _}}:
      h

def queue(+b: H.Base, +v: L.Who, yes: Bool, q: L.Queue, +x: L.Line, +d: L.What, h: In(b, v, x)) -> TakenIn(b, v, L.Line.queue.if(yes, q, x, d, v)):
  match yes q:
    case True{} L.Queue{+todo, +more}:
      late(b, v, L.Line.go(todo, d, v, x), more, d, go(todo, b, v, d, x, h))
    case False{} L.Queue{_, _}:
      h

def keep(+b: H.Base, +v: L.Who, x: L.Line, +n: L.News, h: In(b, v, x)) -> In(b, v, L.Line.keep(x, v, n)):
  match x:
    case L.Line{+l, +rev, +room, +o}:
      +s = {L.Link.side(l, v) : L.Side}
      +ns = {L.News.join(n, L.Side.news(s)) : L.News}
      H.mine(b, v, l, L.Side.with_news(s, ns), h)

def cancels(+b: H.Base, +v: L.Who, g: L.Taken, +a: L.Queue, +s: L.Queue, h: TakenIn(b, v, g)) -> In(b, v, L.Taken.cancels(g, v, a, s)):
  match g:
    case L.Taken{+x, +c}:
      keep(b, v, x, L.News{a, s, c}, h)

def answers(+b: H.Base, +v: L.Who, g: L.Taken, +s: L.Queue, +c: L.Queue, h: TakenIn(b, v, g)) -> In(b, v, L.Taken.answers(g, v, s, c)):
  match g:
    case L.Taken{+x, +a}:
      cancels(b, v, L.Line.queue.if(L.Line.is_over(x), c, x, L.What.cancel{}, v), a, s, queue(b, v, L.Line.is_over(x), c, x, L.What.cancel{}, h))

def submits(+b: H.Base, +v: L.Who, g: L.Taken, +a: L.Queue, +c: L.Queue, h: TakenIn(b, v, g)) -> In(b, v, L.Taken.submits(g, v, a, c)):
  match g:
    case L.Taken{+x, +s}:
      +yes = {L.Line.is_over(x) || L.Wait.is_any(L.Side.wait(L.Link.side(L.Line.link(x), v))) : Bool}
      answers(b, v, L.Line.queue.if(yes, a, x, L.What.answer{}, v), s, c, queue(b, v, yes, a, x, L.What.answer{}, h))

def first(+b: H.Base, +v: L.Who, g: L.Went, n: L.News, h: WentIn(b, v, g)) -> In(b, v, L.Went.first(g, v, n)):
  match g n:
    case L.Went{+x, Nil{}} L.News{+a, +s, +c}:
      submits(b, v, L.Line.queue(s, x, L.What.submit{}, v), a, c, queue(b, v, True{}, s, x, L.What.submit{}, h))
    case L.Went{+x, Con{_, _}} +all:
      keep(b, v, x, all, h)

# LAW: all that a side hears
def word(u: Maybe<&2, Ro.Say<L.Body>>, +b: H.Base, +v: L.Who, x: L.Line, h: In(b, v, x)) -> In(b, v, L.Line.user(x, u)):
  match u x:
    case Some{+s} L.Line{+l, _, _, _}:
      H.same(b, v, l, L.Link.gone_too(l, L.Say.body(s)), h, H.gone_too.same(l, L.Say.body(s)))
    case None{} L.Line{_, _, _, _}:
      h

def line(+b: H.Base, +v: L.Who, +x: L.Line, h: In(b, v, x)) -> In(b, v, L.Link.line(v, x)):
  +l = {L.Line.link(x) : L.Link}
  +s = {L.Link.side(l, v) : L.Side}
  +m = {L.Link.set(l, v, L.Side.unheard(s)) : L.Link}
  +y = {L.Line.user(L.Line.with_link(x, m), L.Side.user(s)) : L.Line}
  first(b, v, L.Line.go(L.Side.first(s), L.What.answer{}, v, y), L.Side.news(s), go(L.Side.first(s), b, v, L.What.answer{}, y, word(L.Side.user(s), b, v, L.Line.with_link(x, m), with(b, v, x, m, H.mine(b, v, l, L.Side.unheard(s), h)))))

# Cells that go
# -------------

def bury(+b: H.Base, +v: L.Who, +l: L.Link, +n: U32, h: H.Home(b, v, l)) -> H.Home(b, v, L.Link.bury(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), l, n)):
  H.same(b, v, l, L.Link.bury(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), l, n), h, H.bury.same(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), l, n))

def settle.if(yes: Bool, +b: H.Base, +v: L.Who, +l: L.Link, +n: U32, h: H.Home(b, v, l)) -> H.Home(b, v, L.Link.settle.if(yes, l, n)):
  match yes:
    case True{}:
      h
    case False{}:
      bury(b, v, l, n, h)

def settle(+b: H.Base, +v: L.Who, +l: L.Link, +n: U32, h: H.Home(b, v, l)) -> H.Home(b, v, L.Link.settle(l, n)):
  settle.if(L.Link.holds(l, L.Who.one{}, n) || L.Link.holds(l, L.Who.two{}, n) || L.Link.holds(l, L.Who.out{}, n), b, v, l, n, h)

def unheld.if(yes: Bool, +b: H.Base, +v: L.Who, +l: L.Link, +n: U32, h: H.Home(b, v, l)) -> H.Home(b, v, L.Link.unheld.if(yes, l, n)):
  match yes:
    case True{}:
      h
    case False{}:
      settle(b, v, l, n, h)

def unheld(+b: H.Base, +v: L.Who, +l: L.Link, +n: U32, h: H.Home(b, v, l)) -> H.Home(b, v, L.Link.unheld(l, n)):
  unheld.if(L.Shape.is_used(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n)), b, v, l, n, h)

def EvictedIn(+b: H.Base, +v: L.Who, x: L.Evicted) -> Data:
  match x:
    case L.Evicted{+m, _, _, _, _}:
      H.Home(b, v, m)

def add(c: Maybe<&2, U32>, yes: Bool, x: L.Evicted, +b: H.Base, +v: L.Who, +n: U32, h: EvictedIn(b, v, x)) -> EvictedIn(b, v, L.Evicted.add(c, yes, x, v, n)):
  match c yes x:
    case None{} _ L.Evicted{_, _, _, _, _}:
      h
    case Some{_} False{} L.Evicted{_, _, _, _, _}:
      h
    case Some{+k} True{} L.Evicted{+m, +u, _, _, _}:
      +u2 = {L.View.drop(u, L.Who.is_same(v, L.Who.out{}), n, k) : L.View}
      unheld(b, v, viewed(m, v, u2), n, view(b, v, m, u2, h))

def all(ns: L.Us(), +b: H.Base, +v: L.Who, +x: L.Evicted, h: EvictedIn(b, v, x)) -> EvictedIn(b, v, L.Evicted.all(ns, v, x)):
  match ns:
    case Nil{}:
      h
    case Con{+n, +rest}:
      +yes = {Nat.is_le(5n, L.Evicted.room(x)) : Bool}
      +c = {L.View.of(L.Evicted.view(x), n) : Maybe<&2, U32>}
      all(rest, b, v, L.Evicted.add(c, yes, x, v, n), add(c, yes, x, b, v, n, h))

def dropped(+b: H.Base, +v: L.Who, +l: L.Link, +ns: L.Us(), h: H.Home(b, v, l)) -> H.Home(b, v, L.Link.set(l, v, L.Side.with_drops(L.Link.side(l, v), ns))):
  H.mine(b, v, l, L.Side.with_drops(L.Link.side(l, v), ns), h)

def lined(x: L.Evicted, +b: H.Base, +v: L.Who, -rev: List<&2, L.Put>, -room: Nat, -o: Bool, h: EvictedIn(b, v, x)) -> In(b, v, L.Evicted.line(x, v, rev, room, o)):
  match x:
    case L.Evicted{+m, _, _, _, +left}:
      dropped(b, v, m, left, h)

def evict(+b: H.Base, +v: L.Who, x: L.Line, h: In(b, v, x)) -> In(b, v, L.Line.evict(x, v)):
  match x:
    case L.Line{+l, +rev, +room, +o}:
      +s = {L.Link.side(l, v) : L.Side}
      +y = {L.Evicted{L.Link.set(l, v, L.Side.with_drops(s, Nil{})), L.Side.view(s), Nil{}, L.Link.cap(l), Nil{}} : L.Evicted}
      lined(L.Evicted.all(L.Side.drops(s), v, y), b, v, rev, room, o, all(L.Side.drops(s), b, v, y, dropped(b, v, l, Nil{}, h)))

# A step of a role starts
# -----------------------

def Launch.link(x: L.Launch) -> L.Link:
  match x:
    case L.Launch{l, _}:
      l

def started(+b: H.Base, +v: L.Who, x: L.Line, h: In(b, v, x)) -> H.Home(b, v, Launch.link(L.Line.start.if(True{}, x, v))):
  match x:
    case L.Line{+l, _, _, _}:
      H.mine(b, v, l, L.Side.with_runs(L.Link.side(l, v), True{}), h)

def waits(+b: H.Base, +v: L.Who, x: L.Line, h: In(b, v, x)) -> H.Home(b, v, Launch.link(L.Line.start.if(False{}, x, v))):
  match x:
    case L.Line{_, _, _, _}:
      h

def start(yes: Bool, +b: H.Base, +v: L.Who, +x: L.Line, h: In(b, v, x)) -> H.Home(b, v, Launch.link(L.Line.start.if(yes, L.Line.last(yes, x, v), v))):
  match yes:
    case True{}:
      started(b, v, L.Line.evict(x, v), evict(b, v, x, h))
    case False{}:
      waits(b, v, x, h)

def launch.if(yes: Bool, +b: H.Base, +v: L.Who, +l: L.Link, h: H.Home(b, v, l)) -> H.Home(b, v, Launch.link(L.Link.launch.if(yes, l, v))):
  match yes:
    case True{}:
      +x = {L.Line{l, Nil{}, L.Link.cap(l), L.Wait.is_none(L.Side.wait(L.Link.side(l, v)))} : L.Line}
      +y = {L.Link.line(v, x) : L.Line}
      start(L.Line.is_over(y), b, v, y, line(b, v, x, h))
    case False{}:
      h

# LAW
def launch(+b: H.Base, +v: L.Who, +l: L.Link, h: H.Home(b, v, l)) -> H.Home(b, v, Launch.link(L.Link.launch(l, v))):
  launch.if(L.Link.is_ready(l, v), b, v, l, h)

# The message
# -----------

def near(x: L.Wait, +b: H.Base, +v: L.Who, +l: L.Link, +w: L.Who, h: H.Home(b, v, l)) -> H.Home(b, v, G.Woken.link(L.Wait.near(x, l, w))):
  match x:
    case L.Wait.named{+cs, +wake}:
      H.set(b, v, l, w, L.Side.with_wait(L.Link.side(l, w), L.Wait.named{cs, L.Calls.near(wake, l, w)}), h, H.wait.side(L.Link.side(l, w), L.Wait.named{cs, L.Calls.near(wake, l, w)}, H.places(l)))
    case L.Wait.any{}:
      h
    case L.Wait.none{}:
      h
    case L.Wait.user{}:
      h

def near.if(yes: Bool, +b: H.Base, +v: L.Who, +l: L.Link, +w: L.Who, h: H.Home(b, v, l)) -> H.Home(b, v, G.Woken.link(L.Woken.if(yes, l, w))):
  match yes:
    case True{}:
      near(L.Side.wait(L.Link.side(l, w)), b, v, l, w, h)
    case False{}:
      h

# LAW: a look for an offer that the other role has
def looked(+b: H.Base, +v: L.Who, +l: L.Link, +w: L.Who, h: H.Home(b, v, l)) -> H.Home(b, v, G.Woken.link(L.Link.near(l, w))):
  near.if(L.Side.is_idle(L.Link.side(l, w)) && Bool.not(L.Side.hears(L.Link.side(l, w))), b, v, l, w, h)

def Rest.link(r: L.Rest) -> L.Link:
  match r:
    case L.Rest{l, _}:
      l

def rested(x: L.Woken, -w: L.Who, -b: H.Base, -v: L.Who, h: H.Home(b, v, G.Woken.link(x))) -> H.Home(b, v, Rest.link(L.Woken.rest(x, w))):
  match x:
    case L.Woken{_, _}:
      h

def rest.or(r: L.Rest, -more: L.Link -> L.Rest, -b: H.Base, -v: L.Who, h: H.Home(b, v, Rest.link(r)), ih: @+m: L.Link -> H.Home(b, v, m) -> H.Home(b, v, Rest.link(more(m)))) -> H.Home(b, v, Rest.link(L.Rest.or(r, more))):
  match r:
    case L.Rest{_, Some{_}}:
      h
    case L.Rest{+m, None{}}:
      ih(m)(h)

def rest.all(r: L.Rest, yes: Bool, -b: H.Base, -v: L.Who, h: H.Home(b, v, Rest.link(r))) -> H.Home(b, v, Rest.link(L.Rest.all(r, yes))):
  match r yes:
    case L.Rest{_, _} True{}:
      h
    case L.Rest{_, _} False{}:
      h

def rest(yes: Bool, +b: H.Base, +v: L.Who, +l: L.Link, +i: Bool, h: H.Home(b, v, l)) -> H.Home(b, v, Rest.link(L.Link.rest(yes, l, i))):
  match yes:
    case True{}:
      rest.all(L.Woken.rest(L.Link.near(l, L.Who.one{}), L.Who.one{}), i || Bool.not(L.Link.runs(l)), b, v, rested(L.Link.near(l, L.Who.one{}), L.Who.one{}, b, v, looked(b, v, l, L.Who.one{}, h)))
    case False{}:
      rest.all(L.Rest.or(L.Woken.rest(L.Link.near(l, L.Who.one{}), L.Who.one{}), (+m) => L.Rest.or(L.Woken.rest(L.Link.near(m, L.Who.two{}), L.Who.two{}), k => L.Rest{k, None{}})),
        Bool.not(L.Link.runs(l)) && Nat.is_lt(0n, L.Side.count(L.Link.side(l, L.Who.out{}))), b, v,
        rest.or(L.Woken.rest(L.Link.near(l, L.Who.one{}), L.Who.one{}), (+m) => L.Rest.or(L.Woken.rest(L.Link.near(m, L.Who.two{}), L.Who.two{}), k => L.Rest{k, None{}}), b, v, rested(L.Link.near(l, L.Who.one{}), L.Who.one{}, b, v, looked(b, v, l, L.Who.one{}, h)),
          +m => i => rest.or(L.Woken.rest(L.Link.near(m, L.Who.two{}), L.Who.two{}), k => L.Rest{k, None{}}, b, v, rested(L.Link.near(m, L.Who.two{}), L.Who.two{}, b, v, looked(b, v, m, L.Who.two{}, i)), +k => j => j)))

def Out.link(x: L.Out) -> L.Link:
  match x:
    case L.Out{l, _}:
      l

def end(x: L.Said, r: L.Rest, +b: H.Base, +v: L.Who, h: H.Home(b, v, Rest.link(r))) -> H.Home(b, v, Out.link(L.Said.end(x, r))):
  match x r:
    case L.Said{_, _} L.Rest{+l, _}:
      H.same(b, v, l, L.Link.ask_said(l), h, H.said.same(l))

def out.line(+b: H.Base, +v: L.Who, x: L.Line, +i: Bool, h: In(b, v, x)) -> H.Home(b, v, Out.link(L.Line.out(x, i))):
  match x:
    case L.Line{+l, +rev, _, _}:
      +yes = {Bool.not(L.News.is_some(L.Side.news(L.Link.side(l, L.Who.out{})))) : Bool}
      +r = {L.Link.rest(L.Link.main(l), l, i) : L.Rest}
      end(L.Puts.tell(rev, L.Said{Nil{}, Nil{}}), L.Rest.all(r, yes), b, v, rest.all(r, yes, b, v, rest(L.Link.main(l), b, v, l, i, h)))
