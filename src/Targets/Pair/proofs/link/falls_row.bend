# The turns never grow while a row is made, and in the message
# ===========================================================

import Base
import ../../../../Shared/tree.bend as Tr
import ../../role.bend as Ro
import ../../link.bend as L
import ./atoms.bend as At
import ./marks.bend as Ma
import ./lessens.bend as Le0
import ./goes.bend as G
import ./looks_new.bend as Ln
import ./falls.bend as F

def In(+v: Ma.Calls(), +x: L.Line) -> Data:
  F.Falls(v, L.Line.link(x))

def LineIn(+v: Ma.Calls(), m: Maybe<&2, L.Line>) -> Data:
  match m:
    case Some{+z}:
      In(v, z)
    case None{}:
      Unit

# One command
# -----------

def with(+v: Ma.Calls(), x: L.Line, -m: L.Link, h: F.Falls(v, m)) -> In(v, L.Line.with_link(x, m)):
  match x:
    case L.Line{_, _, _, _}:
      h

def short(+v: Ma.Calls(), b: Bool, x: L.Line, -ends: Bool, -f: L.Link -> L.Link, -p: L.Put, h: F.Falls(v, f(L.Line.link(x)))) -> LineIn(v, L.Line.short.if(b, x, ends, f, p)):
  match b x:
    case True{} L.Line{_, _, _, _}:
      h
    case False{} L.Line{_, _, _, _}:
      Unit{}

def viewed(+l: L.Link, +w: L.Who, +u: L.View) -> L.Link:
  L.Link.set(l, w, L.Side.with_view(L.Link.side(l, w), u))

def long(+v: Ma.Calls(), c: Maybe<&2, L.Cut>, b: Bool, x: L.Line, -ends: Bool, -w: L.Who, -n: U32, -f: L.Link -> L.Link, -p: U32 -> List<&2, Ro.Slice<L.Body>> -> L.Put, -none: L.Line -> Maybe<&2, L.Line>, h: @+u: L.View -> F.Falls(v, f(viewed(L.Line.link(x), w, u))), i: LineIn(v, none(x))) -> LineIn(v, L.Line.long(c, b, x, ends, w, n, f, p, none)):
  match c b x:
    case Some{L.Cut{+u, _, _}} _ L.Line{_, _, _, _}:
      h(u)
    case None{} True{} L.Line{_, _, _, _}:
      i
    case None{} False{} L.Line{_, _, _, _}:
      Unit{}

def view(+v: Ma.Calls(), +l: L.Link, +w: L.Who, +u: L.View, h: F.Falls(v, l)) -> F.Falls(v, viewed(l, w, u)):
  F.set(v, l, w, L.Side.with_view(L.Link.side(l, w), u), h)

def away(w: L.Who, root: Maybe<&2, U32>, +v: Ma.Calls(), +l: L.Link, +c: U32, h: F.Falls(v, l)) -> F.Falls(v, L.Link.away(l, w, root, c)):
  match w root:
    case L.Who.out{} Some{+r}:
      F.down(v, l, L.Link.away(l, L.Who.out{}, Some{r}, c), h, Le0.away(L.Who.out{}, Some{r}, l, c))
    case L.Who.out{} None{}:
      h
    case L.Who.one{} _:
      h
    case L.Who.two{} _:
      h

def gone(+v: Ma.Calls(), +l: L.Link, +c: U32, h: F.Falls(v, l)) -> F.Falls(v, L.Link.no(L.Link.free(l, c), c)):
  F.answer(v, L.Link.free(l, c), c, L.Answer.local{}, F.right(v, l, L.Link.free(l, c), F.free(v, l, c, h)))

def sent(+v: Ma.Calls(), +l: L.Link, +w: L.Who, +root: Maybe<&2, U32>, +c: U32, h: F.Falls(v, l), e: {L.Runs.is_new(L.Call.runs(L.Link.call(l, c)), w) == True{} : Bool}) -> F.Falls(v, L.Link.away(L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{w})), w, root, c)):
  +x = L.Link.call(l, c)
  +m = {L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{w})) : L.Link}
  away(w, root, v, m, c, F.down(v, l, m, h, Le0.edit.if(L.Dict.has(~L.Call, L.Link.calls(l), c), l, c, L.Call.with_runs(x, L.Runs.at{w}), Le0.runs.less(x, L.Runs.at{w}, Le0.new.less(x, w, e)))))


def submit(b: Bool, +v: Ma.Calls(), +w: L.Who, +x: L.Line, +c: U32, +y: L.Call, +h: In(v, x), +e: {L.Runs.is_new(L.Call.runs(L.Link.call(L.Line.link(x), c)), w) == b : Bool}) -> LineIn(v, L.Line.submit(b, x, w, c, y)):
  match b:
    case False{}:
      h
    case True{}:
      +l = {L.Line.link(x) : L.Link}
      long(v, L.Link.cut(l, w, L.Call.node(y), L.Line.room(x)), L.Line.is_empty(x), x, True{}, w, L.Call.node(y), k => L.Link.away(L.Link.edit(k, c, z => L.Call.with_runs(z, L.Runs.at{w})), w, L.Call.root(y), c), cell => ss => L.Put.call{L.Root.ticket(L.Call.root(y), l), c, cell, ss},
        z => Some{L.Line.with_link(z, L.Link.no(L.Link.free(l, c), c))}, +u => sent(v, viewed(l, w, u), w, L.Call.root(y), c, view(v, l, w, u, h), (%Equal.sym(Ma.Calls(), L.Link.calls(viewed(l, w, u)), L.Link.calls(l), At.set.calls(l, w, L.Side.with_view(L.Link.side(l, w), u))) : {L.Runs.is_new(L.Call.runs(Maybe.default(&2, L.Call, Tr.Tree.get(~L.Call, _, c), L.Call.none())), w) == True{} : Bool}; e)), with(v, x, L.Link.no(L.Link.free(l, c), c), gone(v, l, c, h)))

def cancel(b: Bool, +v: Ma.Calls(), +x: L.Line, +c: U32, +h: In(v, x)) -> LineIn(v, L.Line.cancel(b, x, c)):
  match b:
    case False{}:
      h
    case True{}:
      +l = {L.Line.link(x) : L.Link}
      short(v, L.Line.is_empty(x) || Nat.is_le(16n, L.Line.room(x)), x, False{}, k => L.Link.tidy(L.Link.over(k, c), c), L.Put.stop{c}, F.right(v, L.Link.over(l, c), L.Link.tidy(L.Link.over(l, c), c), F.tidy(v, L.Link.over(l, c), c, F.over(v, l, c, h))))

def answer(b: Bool, a: L.Answer, +v: Ma.Calls(), +x: L.Line, +ends: Bool, +w: L.Who, +c: U32, +t: U32, +h: In(v, x)) -> LineIn(v, L.Line.answer(b, a, x, ends, w, c, t)):
  match b a:
    case False{} _:
      h
    case True{} L.Answer.none{}:
      h
    case True{} L.Answer.local{}:
      short(v, L.Line.is_empty(x) || Nat.is_le(16n, L.Line.room(x)), x, ends, l => L.Link.close(l, c), L.Put.local{t}, F.close(v, L.Line.link(x), c, h))
    case True{} L.Answer.value{+n}:
      long(v, L.Link.cut(L.Line.link(x), w, n, L.Line.room(x)), L.Line.is_empty(x), x, ends, w, n, l => L.Link.close(l, c), cell => ss => L.Put.value{t, cell, ss}, z => L.Line.short(z, ends, l => L.Link.close(l, c), L.Put.local{t}),
        +u => F.close(v, viewed(L.Line.link(x), w, u), c, view(v, L.Line.link(x), w, u, h)), short(v, L.Line.is_empty(x) || Nat.is_le(16n, L.Line.room(x)), x, ends, l => L.Link.close(l, c), L.Put.local{t}, F.close(v, L.Line.link(x), c, h)))

def one(d: L.What, +v: Ma.Calls(), +w: L.Who, +x: L.Line, +c: U32, +y: L.Call, +h: In(v, x), e: {L.Link.call(L.Line.link(x), c) == y : L.Call}) -> LineIn(v, L.Line.one.of(d, w, x, c, y)):
  match d:
    case L.What.submit{}:
      submit(L.Runs.is_new(L.Call.runs(y), w), v, w, x, c, y, h, Equal.cong(L.Call, Bool, z => L.Runs.is_new(L.Call.runs(z), w), L.Link.call(L.Line.link(x), c), y, e))
    case L.What.cancel{}:
      cancel(L.Runs.is_stop(L.Call.runs(y), w), v, x, c, h)
    case L.What.answer{}:
      answer(L.Call.is_open(y) && L.Who.is_same(L.Call.from(y), w), L.Call.answer(y), v, x, L.Side.ends(L.Link.side(L.Line.link(x), w), c), w, c, L.Call.t(y), h)

# The queues
# ----------

def WentIn(+v: Ma.Calls(), g: L.Went) -> Data:
  match g:
    case L.Went{x, _}:
      In(v, x)

def TakenIn(+v: Ma.Calls(), g: L.Taken) -> Data:
  match g:
    case L.Taken{x, _}:
      In(v, x)

def next(+v: Ma.Calls(), m: Maybe<&2, L.Line>, -x: L.Line, -all: L.Us(), -more: L.Line -> L.Went, h: In(v, x), a: LineIn(v, m), ih: @+z: L.Line -> In(v, z) -> WentIn(v, more(z))) -> WentIn(v, L.Went.next(m, x, all, more)):
  match m:
    case Some{+z}:
      ih(z)(a)
    case None{}:
      h

def go(cs: L.Us(), +v: Ma.Calls(), +d: L.What, +w: L.Who, +x: L.Line, +h: In(v, x)) -> WentIn(v, L.Line.go(cs, d, w, x)):
  match cs:
    case Nil{}:
      h
    case Con{+c, +rest}:
      next(v, L.Line.one(d, w, x, c), x, Con{c, rest}, y => L.Line.go(rest, d, w, y), h, one(d, v, w, x, c, L.Link.call(L.Line.link(x), c), h, {==}), +z => a => go(rest, v, d, w, z, a))

def done(+v: Ma.Calls(), g: L.Went, h: WentIn(v, g)) -> TakenIn(v, L.Went.done(g)):
  match g:
    case L.Went{_, _}:
      h

def late(+v: Ma.Calls(), g: L.Went, +q: L.Us(), +d: L.What, +w: L.Who, h: WentIn(v, g)) -> TakenIn(v, L.Went.late(g, q, d, w)):
  match g:
    case L.Went{+x, Nil{}}:
      done(v, L.Line.go(List.reverse(&2, U32, q), d, w, x), go(List.reverse(&2, U32, q), v, d, w, x, h))
    case L.Went{_, Con{_, _}}:
      h

def queue(+v: Ma.Calls(), b: Bool, q: L.Queue, +x: L.Line, +d: L.What, +w: L.Who, h: In(v, x)) -> TakenIn(v, L.Line.queue.if(b, q, x, d, w)):
  match b q:
    case True{} L.Queue{+todo, +more}:
      late(v, L.Line.go(todo, d, w, x), more, d, w, go(todo, v, d, w, x, h))
    case False{} L.Queue{_, _}:
      h

def keep(+v: Ma.Calls(), x: L.Line, +w: L.Who, +n: L.News, h: In(v, x)) -> In(v, L.Line.keep(x, w, n)):
  match x:
    case L.Line{+l, +rev, +room, +o}:
      +s = {L.Link.side(l, w) : L.Side}
      +ns = {L.News.join(n, L.Side.news(s)) : L.News}
      F.set(v, l, w, L.Side.with_news(s, ns), h)

def cancels(+v: Ma.Calls(), g: L.Taken, +w: L.Who, +a: L.Queue, +s: L.Queue, h: TakenIn(v, g)) -> In(v, L.Taken.cancels(g, w, a, s)):
  match g:
    case L.Taken{+x, +c}:
      keep(v, x, w, L.News{a, s, c}, h)

def answers(+v: Ma.Calls(), g: L.Taken, +w: L.Who, +s: L.Queue, +c: L.Queue, h: TakenIn(v, g)) -> In(v, L.Taken.answers(g, w, s, c)):
  match g:
    case L.Taken{+x, +a}:
      cancels(v, L.Line.queue.if(L.Line.is_over(x), c, x, L.What.cancel{}, w), w, a, s, queue(v, L.Line.is_over(x), c, x, L.What.cancel{}, w, h))

def submits(+v: Ma.Calls(), g: L.Taken, +w: L.Who, +a: L.Queue, +c: L.Queue, h: TakenIn(v, g)) -> In(v, L.Taken.submits(g, w, a, c)):
  match g:
    case L.Taken{+x, +s}:
      +b = {L.Line.is_over(x) || L.Wait.is_any(L.Side.wait(L.Link.side(L.Line.link(x), w))) : Bool}
      answers(v, L.Line.queue.if(b, a, x, L.What.answer{}, w), w, s, c, queue(v, b, a, x, L.What.answer{}, w, h))

def first(+v: Ma.Calls(), g: L.Went, +w: L.Who, n: L.News, h: WentIn(v, g)) -> In(v, L.Went.first(g, w, n)):
  match g n:
    case L.Went{+x, Nil{}} L.News{+a, +s, +c}:
      submits(v, L.Line.queue(s, x, L.What.submit{}, w), w, a, c, queue(v, True{}, s, x, L.What.submit{}, w, h))
    case L.Went{+x, Con{_, _}} +all:
      keep(v, x, w, all, h)

# LAW: all that a side hears
def word(u: Maybe<&2, Ro.Say<L.Body>>, +v: Ma.Calls(), x: L.Line, h: In(v, x)) -> In(v, L.Line.user(x, u)):
  match u x:
    case Some{+s} L.Line{+l, _, _, _}:
      F.by(v, l, L.Link.gone_too(l, L.Say.body(s)), h, Ln.gone_too.same(l, L.Say.body(s), L.Who.one{}))
    case None{} L.Line{_, _, _, _}:
      h

def line(+v: Ma.Calls(), +w: L.Who, +x: L.Line, h: In(v, x)) -> In(v, L.Link.line(w, x)):
  +l = {L.Line.link(x) : L.Link}
  +s = {L.Link.side(l, w) : L.Side}
  +m = {L.Link.set(l, w, L.Side.unheard(s)) : L.Link}
  +y = {L.Line.user(L.Line.with_link(x, m), L.Side.user(s)) : L.Line}
  first(v, L.Line.go(L.Side.first(s), L.What.answer{}, w, y), w, L.Side.news(s), go(L.Side.first(s), v, L.What.answer{}, w, y, word(L.Side.user(s), v, L.Line.with_link(x, m), with(v, x, m, F.set(v, l, w, L.Side.unheard(s), h)))))

# Cells that go
# -------------

def bury(+v: Ma.Calls(), +l: L.Link, +n: U32, h: F.Falls(v, l)) -> F.Falls(v, L.Link.bury(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), l, n)):
  F.by(v, l, L.Link.bury(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), l, n), h, Ln.bury(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), l, n, L.Who.one{}))

def settle.if(b: Bool, +v: Ma.Calls(), +l: L.Link, +n: U32, h: F.Falls(v, l)) -> F.Falls(v, L.Link.settle.if(b, l, n)):
  match b:
    case True{}:
      h
    case False{}:
      bury(v, l, n, h)

def settle(+v: Ma.Calls(), +l: L.Link, +n: U32, h: F.Falls(v, l)) -> F.Falls(v, L.Link.settle(l, n)):
  settle.if(L.Link.holds(l, L.Who.one{}, n) || L.Link.holds(l, L.Who.two{}, n) || L.Link.holds(l, L.Who.out{}, n), v, l, n, h)

def unheld.if(b: Bool, +v: Ma.Calls(), +l: L.Link, +n: U32, h: F.Falls(v, l)) -> F.Falls(v, L.Link.unheld.if(b, l, n)):
  match b:
    case True{}:
      h
    case False{}:
      settle(v, l, n, h)

def unheld(+v: Ma.Calls(), +l: L.Link, +n: U32, h: F.Falls(v, l)) -> F.Falls(v, L.Link.unheld(l, n)):
  unheld.if(L.Shape.is_used(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n)), v, l, n, h)

def EvictedIn(+v: Ma.Calls(), x: L.Evicted) -> Data:
  match x:
    case L.Evicted{+m, _, _, _, _}:
      F.Falls(v, m)

def add(c: Maybe<&2, U32>, b: Bool, x: L.Evicted, +v: Ma.Calls(), +w: L.Who, +n: U32, h: EvictedIn(v, x)) -> EvictedIn(v, L.Evicted.add(c, b, x, w, n)):
  match c b x:
    case None{} _ L.Evicted{_, _, _, _, _}:
      h
    case Some{_} False{} L.Evicted{_, _, _, _, _}:
      h
    case Some{+k} True{} L.Evicted{+m, +u, _, _, _}:
      +u2 = {L.View.drop(u, L.Who.is_same(w, L.Who.out{}), n, k) : L.View}
      unheld(v, viewed(m, w, u2), n, view(v, m, w, u2, h))

def all(ns: L.Us(), +v: Ma.Calls(), +w: L.Who, +x: L.Evicted, h: EvictedIn(v, x)) -> EvictedIn(v, L.Evicted.all(ns, w, x)):
  match ns:
    case Nil{}:
      h
    case Con{+n, +rest}:
      +b = {Nat.is_le(5n, L.Evicted.room(x)) : Bool}
      +c = {L.View.of(L.Evicted.view(x), n) : Maybe<&2, U32>}
      all(rest, v, w, L.Evicted.add(c, b, x, w, n), add(c, b, x, v, w, n, h))

def dropped(+v: Ma.Calls(), +l: L.Link, +w: L.Who, +ns: L.Us(), h: F.Falls(v, l)) -> F.Falls(v, L.Link.set(l, w, L.Side.with_drops(L.Link.side(l, w), ns))):
  F.set(v, l, w, L.Side.with_drops(L.Link.side(l, w), ns), h)

def lined(x: L.Evicted, +v: Ma.Calls(), +w: L.Who, -rev: List<&2, L.Put>, -room: Nat, -o: Bool, h: EvictedIn(v, x)) -> In(v, L.Evicted.line(x, w, rev, room, o)):
  match x:
    case L.Evicted{+m, _, _, _, +left}:
      dropped(v, m, w, left, h)

def evict(+v: Ma.Calls(), x: L.Line, +w: L.Who, h: In(v, x)) -> In(v, L.Line.evict(x, w)):
  match x:
    case L.Line{+l, +rev, +room, +o}:
      +s = {L.Link.side(l, w) : L.Side}
      +y = {L.Evicted{L.Link.set(l, w, L.Side.with_drops(s, Nil{})), L.Side.view(s), Nil{}, L.Link.cap(l), Nil{}} : L.Evicted}
      lined(L.Evicted.all(L.Side.drops(s), w, y), v, w, rev, room, o, all(L.Side.drops(s), v, w, y, dropped(v, l, w, Nil{}, h)))

# A step of a role starts
# -----------------------

def Launch.link(x: L.Launch) -> L.Link:
  match x:
    case L.Launch{l, _}:
      l

def started(+v: Ma.Calls(), x: L.Line, +w: L.Who, h: In(v, x)) -> F.Falls(v, Launch.link(L.Line.start.if(True{}, x, w))):
  match x:
    case L.Line{+l, _, _, _}:
      F.set(v, l, w, L.Side.with_runs(L.Link.side(l, w), True{}), h)

def waits(+v: Ma.Calls(), x: L.Line, -w: L.Who, h: In(v, x)) -> F.Falls(v, Launch.link(L.Line.start.if(False{}, x, w))):
  match x:
    case L.Line{_, _, _, _}:
      h

def start(b: Bool, +v: Ma.Calls(), +x: L.Line, +w: L.Who, h: In(v, x)) -> F.Falls(v, Launch.link(L.Line.start.if(b, L.Line.last(b, x, w), w))):
  match b:
    case True{}:
      started(v, L.Line.evict(x, w), w, evict(v, x, w, h))
    case False{}:
      waits(v, x, w, h)

def launch.if(b: Bool, +v: Ma.Calls(), +l: L.Link, +w: L.Who, h: F.Falls(v, l)) -> F.Falls(v, Launch.link(L.Link.launch.if(b, l, w))):
  match b:
    case True{}:
      +x = {L.Line{l, Nil{}, L.Link.cap(l), L.Wait.is_none(L.Side.wait(L.Link.side(l, w)))} : L.Line}
      +y = {L.Link.line(w, x) : L.Line}
      start(L.Line.is_over(y), v, y, w, line(v, w, x, h))
    case False{}:
      h

# LAW
def launch(+v: Ma.Calls(), +l: L.Link, +w: L.Who, h: F.Falls(v, l)) -> F.Falls(v, Launch.link(L.Link.launch(l, w))):
  launch.if(L.Link.is_ready(l, w), v, l, w, h)

# The message
# -----------

def near(x: L.Wait, +v: Ma.Calls(), +l: L.Link, +w: L.Who, h: F.Falls(v, l)) -> F.Falls(v, G.Woken.link(L.Wait.near(x, l, w))):
  match x:
    case L.Wait.named{+cs, +wake}:
      F.set(v, l, w, L.Side.with_wait(L.Link.side(l, w), L.Wait.named{cs, L.Calls.near(wake, l, w)}), h)
    case L.Wait.any{}:
      h
    case L.Wait.none{}:
      h
    case L.Wait.user{}:
      h

def near.if(b: Bool, +v: Ma.Calls(), +l: L.Link, +w: L.Who, h: F.Falls(v, l)) -> F.Falls(v, G.Woken.link(L.Woken.if(b, l, w))):
  match b:
    case True{}:
      near(L.Side.wait(L.Link.side(l, w)), v, l, w, h)
    case False{}:
      h

# LAW: a look for an offer that the other role has
def looked(+v: Ma.Calls(), +l: L.Link, +w: L.Who, h: F.Falls(v, l)) -> F.Falls(v, G.Woken.link(L.Link.near(l, w))):
  near.if(L.Side.is_idle(L.Link.side(l, w)) && Bool.not(L.Side.hears(L.Link.side(l, w))), v, l, w, h)

def Rest.link(r: L.Rest) -> L.Link:
  match r:
    case L.Rest{l, _}:
      l

def rested(x: L.Woken, -w: L.Who, -v: Ma.Calls(), h: F.Falls(v, G.Woken.link(x))) -> F.Falls(v, Rest.link(L.Woken.rest(x, w))):
  match x:
    case L.Woken{_, _}:
      h

def rest.or(r: L.Rest, -more: L.Link -> L.Rest, -v: Ma.Calls(), h: F.Falls(v, Rest.link(r)), ih: @+m: L.Link -> F.Falls(v, m) -> F.Falls(v, Rest.link(more(m)))) -> F.Falls(v, Rest.link(L.Rest.or(r, more))):
  match r:
    case L.Rest{_, Some{_}}:
      h
    case L.Rest{+m, None{}}:
      ih(m)(h)

def rest.all(r: L.Rest, b: Bool, -v: Ma.Calls(), h: F.Falls(v, Rest.link(r))) -> F.Falls(v, Rest.link(L.Rest.all(r, b))):
  match r b:
    case L.Rest{_, _} True{}:
      h
    case L.Rest{_, _} False{}:
      h

def rest(b: Bool, +v: Ma.Calls(), +l: L.Link, +i: Bool, h: F.Falls(v, l)) -> F.Falls(v, Rest.link(L.Link.rest(b, l, i))):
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

def end(x: L.Said, r: L.Rest, +v: Ma.Calls(), h: F.Falls(v, Rest.link(r))) -> F.Falls(v, Out.link(L.Said.end(x, r))):
  match x r:
    case L.Said{_, _} L.Rest{+l, _}:
      F.by(v, l, L.Link.ask_said(l), h, Ln.said.same(l, L.Who.one{}))

def out.line(+v: Ma.Calls(), x: L.Line, +i: Bool, h: In(v, x)) -> F.Falls(v, Out.link(L.Line.out(x, i))):
  match x:
    case L.Line{+l, +rev, _, _}:
      +b = {Bool.not(L.News.is_some(L.Side.news(L.Link.side(l, L.Who.out{})))) : Bool}
      +r = {L.Link.rest(L.Link.main(l), l, i) : L.Rest}
      end(L.Puts.tell(rev, L.Said{Nil{}, Nil{}}), L.Rest.all(r, b), v, rest.all(r, b, v, rest(L.Link.main(l), v, l, i, h)))

# LAW
def out_of(+v: Ma.Calls(), +l: L.Link, +i: Bool, h: F.Falls(v, l)) -> F.Falls(v, Out.link(L.Link.out_of(l, i))):
  +x = {L.Line{l, Nil{}, L.Link.cap(l), True{}} : L.Line}
  +y = {L.Line.evict(x, L.Who.out{}) : L.Line}
  out.line(v, L.Link.line(L.Who.out{}, y), i, line(v, L.Who.out{}, y, evict(v, x, L.Who.out{}, h)))
