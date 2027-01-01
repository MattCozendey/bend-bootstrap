# The outside stays empty while a row of a role is made, and in the message
# =========================================================================

import Base
import ../../../../Shared/tree.bend as Tr
import ../../role.bend as Ro
import ../../link.bend as L
import ./goes.bend as G
import ./solo.bend as So0
import ./homes.bend as H

def In(+v: L.Who, +x: L.Line) -> Data:
  H.Home(v, L.Line.link(x))

def LineIn(+v: L.Who, m: Maybe<&2, L.Line>) -> Data:
  match m:
    case Some{+z}:
      In(v, z)
    case None{}:
      Unit

# One command
# -----------

def with(+v: L.Who, x: L.Line, -m: L.Link, h: H.Home(v, m)) -> In(v, L.Line.with_link(x, m)):
  match x:
    case L.Line{_, _, _, _}:
      h

def short(+v: L.Who, b: Bool, x: L.Line, -ends: Bool, -f: L.Link -> L.Link, -p: L.Put, h: H.Home(v, f(L.Line.link(x)))) -> LineIn(v, L.Line.short.if(b, x, ends, f, p)):
  match b x:
    case True{} L.Line{_, _, _, _}:
      h
    case False{} L.Line{_, _, _, _}:
      Unit{}

def viewed(+l: L.Link, +w: L.Who, +u: L.View) -> L.Link:
  L.Link.set(l, w, L.Side.with_view(L.Link.side(l, w), u))

def long(+v: L.Who, c: Maybe<&2, L.Cut>, b: Bool, x: L.Line, -ends: Bool, -n: U32, -f: L.Link -> L.Link, -p: U32 -> List<&2, Ro.Slice<L.Body>> -> L.Put, -none: L.Line -> Maybe<&2, L.Line>, h: @+u: L.View -> H.Home(v, f(viewed(L.Line.link(x), v, u))), i: LineIn(v, none(x))) -> LineIn(v, L.Line.long(c, b, x, ends, v, n, f, p, none)):
  match c b x:
    case Some{L.Cut{+u, _, _}} _ L.Line{_, _, _, _}:
      h(u)
    case None{} True{} L.Line{_, _, _, _}:
      i
    case None{} False{} L.Line{_, _, _, _}:
      Unit{}

def view(+v: L.Who, +l: L.Link, +u: L.View, h: H.Home(v, l)) -> H.Home(v, viewed(l, v, u)):
  H.mine(v, l, L.Side.with_view(L.Link.side(l, v), u), h)

def away(w: L.Who, root: Maybe<&2, U32>, +v: L.Who, +l: L.Link, +c: U32, h: H.Home(v, l)) -> H.Home(v, L.Link.away(l, w, root, c)):
  match w root:
    case L.Who.out{} Some{+r}:
      H.edit.away(v, l, r, L.Marks.add(L.Call.away(L.Link.call(l, r)), c), h)
    case L.Who.out{} None{}:
      h
    case L.Who.one{} _:
      h
    case L.Who.two{} _:
      h

def gone(+v: L.Who, +l: L.Link, +c: U32, h: H.Home(v, l)) -> H.Home(v, L.Link.no(L.Link.free(l, c), c)):
  H.answer(v, L.Link.free(l, c), c, L.Answer.local{}, H.right(v, l, L.Link.free(l, c), H.free(v, l, c, h)))

def at.fine(w: L.Who, g: H.So(Bool.not(L.Who.is_same(w, L.Who.out{})))) -> H.Fine(L.Runs.at{w}):
  match w:
    case L.Who.one{}:
      {==}
    case L.Who.two{}:
      {==}
    case L.Who.out{}:
      g

def sent(+v: L.Who, +l: L.Link, +root: Maybe<&2, U32>, +c: U32, +h: H.Home(v, l)) -> H.Home(v, L.Link.away(L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{v})), v, root, c)):
  away(v, root, v, L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{v})), c, H.edit.runs(v, l, c, L.Runs.at{v}, h, at.fine(v, H.role(v, l, h))))

def submit(b: Bool, +v: L.Who, +x: L.Line, +c: U32, +y: L.Call, +h: In(v, x)) -> LineIn(v, L.Line.submit(b, x, v, c, y)):
  match b:
    case False{}:
      h
    case True{}:
      +l = {L.Line.link(x) : L.Link}
      long(v, L.Link.cut(l, v, L.Call.node(y), L.Line.room(x)), L.Line.is_empty(x), x, True{}, L.Call.node(y), k => L.Link.away(L.Link.edit(k, c, z => L.Call.with_runs(z, L.Runs.at{v})), v, L.Call.root(y), c), cell => ss => L.Put.call{L.Root.ticket(L.Call.root(y), l), c, cell, ss},
        z => Some{L.Line.with_link(z, L.Link.no(L.Link.free(l, c), c))}, +u => sent(v, viewed(l, v, u), L.Call.root(y), c, view(v, l, u, h)), with(v, x, L.Link.no(L.Link.free(l, c), c), gone(v, l, c, h)))

def cancel(b: Bool, +v: L.Who, +x: L.Line, +c: U32, +h: In(v, x)) -> LineIn(v, L.Line.cancel(b, x, c)):
  match b:
    case False{}:
      h
    case True{}:
      +l = {L.Line.link(x) : L.Link}
      short(v, L.Line.is_empty(x) || Nat.is_le(16n, L.Line.room(x)), x, False{}, k => L.Link.tidy(L.Link.over(k, c), c), L.Put.stop{c}, H.right(v, L.Link.over(l, c), L.Link.tidy(L.Link.over(l, c), c), H.tidy(v, L.Link.over(l, c), c, H.over(v, l, c, h))))

def answer(b: Bool, a: L.Answer, +v: L.Who, +x: L.Line, +ends: Bool, +c: U32, +t: U32, +h: In(v, x)) -> LineIn(v, L.Line.answer(b, a, x, ends, v, c, t)):
  match b a:
    case False{} _:
      h
    case True{} L.Answer.none{}:
      h
    case True{} L.Answer.local{}:
      short(v, L.Line.is_empty(x) || Nat.is_le(16n, L.Line.room(x)), x, ends, l => L.Link.close(l, c), L.Put.local{t}, H.close(v, L.Line.link(x), c, h))
    case True{} L.Answer.value{+n}:
      long(v, L.Link.cut(L.Line.link(x), v, n, L.Line.room(x)), L.Line.is_empty(x), x, ends, n, l => L.Link.close(l, c), cell => ss => L.Put.value{t, cell, ss}, z => L.Line.short(z, ends, l => L.Link.close(l, c), L.Put.local{t}),
        +u => H.close(v, viewed(L.Line.link(x), v, u), c, view(v, L.Line.link(x), u, h)), short(v, L.Line.is_empty(x) || Nat.is_le(16n, L.Line.room(x)), x, ends, l => L.Link.close(l, c), L.Put.local{t}, H.close(v, L.Line.link(x), c, h)))

def one(d: L.What, +v: L.Who, +x: L.Line, +c: U32, +y: L.Call, +h: In(v, x)) -> LineIn(v, L.Line.one.of(d, v, x, c, y)):
  match d:
    case L.What.submit{}:
      submit(L.Runs.is_new(L.Call.runs(y), v), v, x, c, y, h)
    case L.What.cancel{}:
      cancel(L.Runs.is_stop(L.Call.runs(y), v), v, x, c, h)
    case L.What.answer{}:
      answer(L.Call.is_open(y) && L.Who.is_same(L.Call.from(y), v), L.Call.answer(y), v, x, L.Side.ends(L.Link.side(L.Line.link(x), v), c), c, L.Call.t(y), h)

# The queues
# ----------

def WentIn(+v: L.Who, g: L.Went) -> Data:
  match g:
    case L.Went{x, _}:
      In(v, x)

def TakenIn(+v: L.Who, g: L.Taken) -> Data:
  match g:
    case L.Taken{x, _}:
      In(v, x)

def next(+v: L.Who, m: Maybe<&2, L.Line>, -x: L.Line, -all: L.Us(), -more: L.Line -> L.Went, h: In(v, x), a: LineIn(v, m), ih: @+z: L.Line -> In(v, z) -> WentIn(v, more(z))) -> WentIn(v, L.Went.next(m, x, all, more)):
  match m:
    case Some{+z}:
      ih(z)(a)
    case None{}:
      h

def go(cs: L.Us(), +v: L.Who, +d: L.What, +x: L.Line, +h: In(v, x)) -> WentIn(v, L.Line.go(cs, d, v, x)):
  match cs:
    case Nil{}:
      h
    case Con{+c, +rest}:
      next(v, L.Line.one(d, v, x, c), x, Con{c, rest}, y => L.Line.go(rest, d, v, y), h, one(d, v, x, c, L.Link.call(L.Line.link(x), c), h), +z => a => go(rest, v, d, z, a))

def done(+v: L.Who, g: L.Went, h: WentIn(v, g)) -> TakenIn(v, L.Went.done(g)):
  match g:
    case L.Went{_, _}:
      h

def late(+v: L.Who, g: L.Went, +q: L.Us(), +d: L.What, h: WentIn(v, g)) -> TakenIn(v, L.Went.late(g, q, d, v)):
  match g:
    case L.Went{+x, Nil{}}:
      done(v, L.Line.go(List.reverse(&2, U32, q), d, v, x), go(List.reverse(&2, U32, q), v, d, x, h))
    case L.Went{_, Con{_, _}}:
      h

def queue(+v: L.Who, b: Bool, q: L.Queue, +x: L.Line, +d: L.What, h: In(v, x)) -> TakenIn(v, L.Line.queue.if(b, q, x, d, v)):
  match b q:
    case True{} L.Queue{+todo, +more}:
      late(v, L.Line.go(todo, d, v, x), more, d, go(todo, v, d, x, h))
    case False{} L.Queue{_, _}:
      h

def keep(+v: L.Who, x: L.Line, +n: L.News, h: In(v, x)) -> In(v, L.Line.keep(x, v, n)):
  match x:
    case L.Line{+l, +rev, +room, +o}:
      +s = {L.Link.side(l, v) : L.Side}
      +ns = {L.News.join(n, L.Side.news(s)) : L.News}
      H.mine(v, l, L.Side.with_news(s, ns), h)

def cancels(+v: L.Who, g: L.Taken, +a: L.Queue, +s: L.Queue, h: TakenIn(v, g)) -> In(v, L.Taken.cancels(g, v, a, s)):
  match g:
    case L.Taken{+x, +c}:
      keep(v, x, L.News{a, s, c}, h)

def answers(+v: L.Who, g: L.Taken, +s: L.Queue, +c: L.Queue, h: TakenIn(v, g)) -> In(v, L.Taken.answers(g, v, s, c)):
  match g:
    case L.Taken{+x, +a}:
      cancels(v, L.Line.queue.if(L.Line.is_over(x), c, x, L.What.cancel{}, v), a, s, queue(v, L.Line.is_over(x), c, x, L.What.cancel{}, h))

def submits(+v: L.Who, g: L.Taken, +a: L.Queue, +c: L.Queue, h: TakenIn(v, g)) -> In(v, L.Taken.submits(g, v, a, c)):
  match g:
    case L.Taken{+x, +s}:
      +b = {L.Line.is_over(x) || L.Wait.is_any(L.Side.wait(L.Link.side(L.Line.link(x), v))) : Bool}
      answers(v, L.Line.queue.if(b, a, x, L.What.answer{}, v), s, c, queue(v, b, a, x, L.What.answer{}, h))

def first(+v: L.Who, g: L.Went, n: L.News, h: WentIn(v, g)) -> In(v, L.Went.first(g, v, n)):
  match g n:
    case L.Went{+x, Nil{}} L.News{+a, +s, +c}:
      submits(v, L.Line.queue(s, x, L.What.submit{}, v), a, c, queue(v, True{}, s, x, L.What.submit{}, h))
    case L.Went{+x, Con{_, _}} +all:
      keep(v, x, all, h)

# LAW: all that a side hears
def word(u: Maybe<&2, Ro.Say<L.Body>>, +v: L.Who, x: L.Line, h: In(v, x)) -> In(v, L.Line.user(x, u)):
  match u x:
    case Some{+s} L.Line{+l, _, _, _}:
      H.same(v, l, L.Link.gone_too(l, L.Say.body(s)), h, H.gone_too.same(l, L.Say.body(s)))
    case None{} L.Line{_, _, _, _}:
      h

def line(+v: L.Who, +x: L.Line, h: In(v, x)) -> In(v, L.Link.line(v, x)):
  +l = {L.Line.link(x) : L.Link}
  +s = {L.Link.side(l, v) : L.Side}
  +m = {L.Link.set(l, v, L.Side.unheard(s)) : L.Link}
  +y = {L.Line.user(L.Line.with_link(x, m), L.Side.user(s)) : L.Line}
  first(v, L.Line.go(L.Side.first(s), L.What.answer{}, v, y), L.Side.news(s), go(L.Side.first(s), v, L.What.answer{}, y, word(L.Side.user(s), v, L.Line.with_link(x, m), with(v, x, m, H.mine(v, l, L.Side.unheard(s), h)))))

# Cells that go
# -------------

def bury(+v: L.Who, +l: L.Link, +n: U32, h: H.Home(v, l)) -> H.Home(v, L.Link.bury(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), l, n)):
  H.same(v, l, L.Link.bury(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), l, n), h, H.bury.same(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), l, n))

def settle.if(b: Bool, +v: L.Who, +l: L.Link, +n: U32, h: H.Home(v, l)) -> H.Home(v, L.Link.settle.if(b, l, n)):
  match b:
    case True{}:
      h
    case False{}:
      bury(v, l, n, h)

def settle(+v: L.Who, +l: L.Link, +n: U32, h: H.Home(v, l)) -> H.Home(v, L.Link.settle(l, n)):
  settle.if(L.Link.holds(l, L.Who.one{}, n) || L.Link.holds(l, L.Who.two{}, n) || L.Link.holds(l, L.Who.out{}, n), v, l, n, h)

def unheld.if(b: Bool, +v: L.Who, +l: L.Link, +n: U32, h: H.Home(v, l)) -> H.Home(v, L.Link.unheld.if(b, l, n)):
  match b:
    case True{}:
      h
    case False{}:
      settle(v, l, n, h)

def unheld(+v: L.Who, +l: L.Link, +n: U32, h: H.Home(v, l)) -> H.Home(v, L.Link.unheld(l, n)):
  unheld.if(L.Shape.is_used(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n)), v, l, n, h)

def EvictedIn(+v: L.Who, x: L.Evicted) -> Data:
  match x:
    case L.Evicted{+m, _, _, _, _}:
      H.Home(v, m)

def add(c: Maybe<&2, U32>, b: Bool, x: L.Evicted, +v: L.Who, +n: U32, h: EvictedIn(v, x)) -> EvictedIn(v, L.Evicted.add(c, b, x, v, n)):
  match c b x:
    case None{} _ L.Evicted{_, _, _, _, _}:
      h
    case Some{_} False{} L.Evicted{_, _, _, _, _}:
      h
    case Some{+k} True{} L.Evicted{+m, +u, _, _, _}:
      +u2 = {L.View.drop(u, L.Who.is_same(v, L.Who.out{}), n, k) : L.View}
      unheld(v, viewed(m, v, u2), n, view(v, m, u2, h))

def all(ns: L.Us(), +v: L.Who, +x: L.Evicted, h: EvictedIn(v, x)) -> EvictedIn(v, L.Evicted.all(ns, v, x)):
  match ns:
    case Nil{}:
      h
    case Con{+n, +rest}:
      +b = {Nat.is_le(5n, L.Evicted.room(x)) : Bool}
      +c = {L.View.of(L.Evicted.view(x), n) : Maybe<&2, U32>}
      all(rest, v, L.Evicted.add(c, b, x, v, n), add(c, b, x, v, n, h))

def dropped(+v: L.Who, +l: L.Link, +ns: L.Us(), h: H.Home(v, l)) -> H.Home(v, L.Link.set(l, v, L.Side.with_drops(L.Link.side(l, v), ns))):
  H.mine(v, l, L.Side.with_drops(L.Link.side(l, v), ns), h)

def lined(x: L.Evicted, +v: L.Who, -rev: List<&2, L.Put>, -room: Nat, -o: Bool, h: EvictedIn(v, x)) -> In(v, L.Evicted.line(x, v, rev, room, o)):
  match x:
    case L.Evicted{+m, _, _, _, +left}:
      dropped(v, m, left, h)

def evict(+v: L.Who, x: L.Line, h: In(v, x)) -> In(v, L.Line.evict(x, v)):
  match x:
    case L.Line{+l, +rev, +room, +o}:
      +s = {L.Link.side(l, v) : L.Side}
      +y = {L.Evicted{L.Link.set(l, v, L.Side.with_drops(s, Nil{})), L.Side.view(s), Nil{}, L.Link.cap(l), Nil{}} : L.Evicted}
      lined(L.Evicted.all(L.Side.drops(s), v, y), v, rev, room, o, all(L.Side.drops(s), v, y, dropped(v, l, Nil{}, h)))

# A step of a role starts
# -----------------------

def Launch.link(x: L.Launch) -> L.Link:
  match x:
    case L.Launch{l, _}:
      l

def started(+v: L.Who, x: L.Line, h: In(v, x)) -> H.Home(v, Launch.link(L.Line.start.if(True{}, x, v))):
  match x:
    case L.Line{+l, _, _, _}:
      H.mine(v, l, L.Side.with_runs(L.Link.side(l, v), True{}), h)

def waits(+v: L.Who, x: L.Line, h: In(v, x)) -> H.Home(v, Launch.link(L.Line.start.if(False{}, x, v))):
  match x:
    case L.Line{_, _, _, _}:
      h

def start(b: Bool, +v: L.Who, +x: L.Line, h: In(v, x)) -> H.Home(v, Launch.link(L.Line.start.if(b, L.Line.last(b, x, v), v))):
  match b:
    case True{}:
      started(v, L.Line.evict(x, v), evict(v, x, h))
    case False{}:
      waits(v, x, h)

def launch.if(b: Bool, +v: L.Who, +l: L.Link, h: H.Home(v, l)) -> H.Home(v, Launch.link(L.Link.launch.if(b, l, v))):
  match b:
    case True{}:
      +x = {L.Line{l, Nil{}, L.Link.cap(l), L.Wait.is_none(L.Side.wait(L.Link.side(l, v)))} : L.Line}
      +y = {L.Link.line(v, x) : L.Line}
      start(L.Line.is_over(y), v, y, line(v, x, h))
    case False{}:
      h

# LAW
def launch(+v: L.Who, +l: L.Link, h: H.Home(v, l)) -> H.Home(v, Launch.link(L.Link.launch(l, v))):
  launch.if(L.Link.is_ready(l, v), v, l, h)

# The message
# -----------

def near(x: L.Wait, +v: L.Who, +l: L.Link, +w: L.Who, h: H.Home(v, l)) -> H.Home(v, G.Woken.link(L.Wait.near(x, l, w))):
  match x:
    case L.Wait.named{+cs, +wake}:
      H.set(v, l, w, L.Side.with_wait(L.Link.side(l, w), L.Wait.named{cs, L.Calls.near(wake, l, w)}), h, H.wait.side(L.Link.side(l, w), L.Wait.named{cs, L.Calls.near(wake, l, w)}, H.places(l)))
    case L.Wait.any{}:
      h
    case L.Wait.none{}:
      h
    case L.Wait.user{}:
      h

def near.if(b: Bool, +v: L.Who, +l: L.Link, +w: L.Who, h: H.Home(v, l)) -> H.Home(v, G.Woken.link(L.Woken.if(b, l, w))):
  match b:
    case True{}:
      near(L.Side.wait(L.Link.side(l, w)), v, l, w, h)
    case False{}:
      h

# LAW: a look for an offer that the other role has
def looked(+v: L.Who, +l: L.Link, +w: L.Who, h: H.Home(v, l)) -> H.Home(v, G.Woken.link(L.Link.near(l, w))):
  near.if(L.Side.is_idle(L.Link.side(l, w)) && Bool.not(L.Side.hears(L.Link.side(l, w))), v, l, w, h)

def Rest.link(r: L.Rest) -> L.Link:
  match r:
    case L.Rest{l, _}:
      l

def rested(x: L.Woken, -w: L.Who, -v: L.Who, h: H.Home(v, G.Woken.link(x))) -> H.Home(v, Rest.link(L.Woken.rest(x, w))):
  match x:
    case L.Woken{_, _}:
      h

def rest.or(r: L.Rest, -more: L.Link -> L.Rest, -v: L.Who, h: H.Home(v, Rest.link(r)), ih: @+m: L.Link -> H.Home(v, m) -> H.Home(v, Rest.link(more(m)))) -> H.Home(v, Rest.link(L.Rest.or(r, more))):
  match r:
    case L.Rest{_, Some{_}}:
      h
    case L.Rest{+m, None{}}:
      ih(m)(h)

def rest.all(r: L.Rest, b: Bool, -v: L.Who, h: H.Home(v, Rest.link(r))) -> H.Home(v, Rest.link(L.Rest.all(r, b))):
  match r b:
    case L.Rest{_, _} True{}:
      h
    case L.Rest{_, _} False{}:
      h

def rest(b: Bool, +v: L.Who, +l: L.Link, +i: Bool, h: H.Home(v, l)) -> H.Home(v, Rest.link(L.Link.rest(b, l, i))):
  match b:
    case True{}:
      rest.all(L.Woken.rest(L.Link.near(l, L.Who.one{}), L.Who.one{}), i || Bool.not(L.Link.runs(l)), v, rested(L.Link.near(l, L.Who.one{}), L.Who.one{}, v, looked(v, l, L.Who.one{}, h)))
    case False{}:
      rest.all(L.Rest.or(L.Woken.rest(L.Link.near(l, L.Who.one{}), L.Who.one{}), (+m) => L.Rest.or(L.Woken.rest(L.Link.near(m, L.Who.two{}), L.Who.two{}), k => L.Rest{k, None{}})),
        Bool.not(L.Link.runs(l)) && Nat.is_lt(0n, L.Side.count(L.Link.side(l, L.Who.out{}))), v,
        rest.or(L.Woken.rest(L.Link.near(l, L.Who.one{}), L.Who.one{}), (+m) => L.Rest.or(L.Woken.rest(L.Link.near(m, L.Who.two{}), L.Who.two{}), k => L.Rest{k, None{}}), v, rested(L.Link.near(l, L.Who.one{}), L.Who.one{}, v, looked(v, l, L.Who.one{}, h)),
          +m => i => rest.or(L.Woken.rest(L.Link.near(m, L.Who.two{}), L.Who.two{}), k => L.Rest{k, None{}}, v, rested(L.Link.near(m, L.Who.two{}), L.Who.two{}, v, looked(v, m, L.Who.two{}, i)), +k => j => j)))

def Out.link(x: L.Out) -> L.Link:
  match x:
    case L.Out{l, _}:
      l

def end(x: L.Said, r: L.Rest, +v: L.Who, h: H.Home(v, Rest.link(r))) -> H.Home(v, Out.link(L.Said.end(x, r))):
  match x r:
    case L.Said{_, _} L.Rest{+l, _}:
      H.same(v, l, L.Link.ask_said(l), h, H.said.same(l))

def out.line(+v: L.Who, x: L.Line, +i: Bool, h: In(v, x)) -> H.Home(v, Out.link(L.Line.out(x, i))):
  match x:
    case L.Line{+l, +rev, _, _}:
      +b = {Bool.not(L.News.is_some(L.Side.news(L.Link.side(l, L.Who.out{})))) : Bool}
      +r = {L.Link.rest(L.Link.main(l), l, i) : L.Rest}
      end(L.Puts.tell(rev, L.Said{Nil{}, Nil{}}), L.Rest.all(r, b), v, rest.all(r, b, v, rest(L.Link.main(l), v, l, i, h)))

# LAW
def heard(l: L.Link, +v: L.Who, h: H.Home(v, l)) -> H.Home(v, So0.heard(l)):
  match l h:
    case L.Link{_, _, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _} Tuple{a, Tuple{b, Tuple{_, Tuple{_, Tuple{k, g}}}}}:
      Tuple{a, Tuple{b, Tuple{{==}, Tuple{{==}, Tuple{k, g}}}}}

def out_of(+v: L.Who, +l: L.Link, +i: Bool, +h: H.Home(v, l)) -> H.Home(v, Out.link(L.Link.out_of(l, i))):
  %Equal.sym(L.Out, L.Link.out_of(l, i), L.Line.out(L.Line{So0.heard(l), Nil{}, L.Link.cap(l), True{}}, i), So0.message(l, i, H.solo(v, l, h))) : H.Home(v, Out.link(_))
  out.line(v, L.Line{So0.heard(l), Nil{}, L.Link.cap(l), True{}}, i, heard(l, v, h))
