# The answer that main waits for stays while the other role hears, and in a clean
# ==============================================================================

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./atoms.bend as At
import ./goes_due.bend as Gd
import ./due.bend as D
import ./due_end.bend as De

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def shapes.same(l: L.Link, -x: L.Dict(L.Shape)) -> D.Same(l, L.Link.with_shapes(l, x)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, {==}}}}

def gone_too.same(l: L.Link, -x: L.Us()) -> D.Same(l, L.Link.gone_too(l, x)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, {==}}}}

def bury.same(m: Maybe<&2, L.Shape>, l: L.Link, -n: U32) -> D.Same(l, L.Link.bury(m, l, n)):
  match m l:
    case Some{L.Shape{_, _, _}} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, {==}}}}
    case None{} _:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, {==}}}}

# an answer to a call of the other role is not the one for main
def far.who(w: L.Who, h: So(L.Who.is_same(w, L.Who.two{}))) -> {L.Who.is_same(w, L.Who.one{}) == False{} : Bool}:
  match w:
    case L.Who.one{}:
      K.ff({True{} == False{} : Bool}, h)
    case L.Who.two{}:
      {==}
    case L.Who.out{}:
      {==}

def not.v.if(b: Bool, +v: U32, +l: L.Link, +c: U32, +y: L.Call, h: D.Due(v, l), e: {y == L.Link.call(l, c) : L.Call}, f: {L.Who.is_same(L.Call.from(y), L.Who.two{}) == b : Bool}) -> So(Tt.so(b, Bool.not(U32.is_eq(c, v)))):
  match b:
    case True{}:
      De.else.of(v, l, c, h, (%e : {Gd.got(_) == False{} : Bool}; De.far.got(y, far.who(L.Call.from(y), f))))
    case False{}:
      {==}

def and.so(a: Bool, b: Bool, -c: Bool, h: So(Tt.so(b, c))) -> So(Tt.so(a && b, c)):
  match a b:
    case True{} _:
      h
    case False{} _:
      {==}

def not.v(+v: U32, +l: L.Link, +c: U32, +y: L.Call, h: D.Due(v, l), e: {y == L.Link.call(l, c) : L.Call}) -> So(Tt.so(L.Call.is_open(y) && L.Who.is_same(L.Call.from(y), L.Who.two{}), Bool.not(U32.is_eq(c, v)))):
  and.so(L.Call.is_open(y), L.Who.is_same(L.Call.from(y), L.Who.two{}), Bool.not(U32.is_eq(c, v)), not.v.if(L.Who.is_same(L.Call.from(y), L.Who.two{}), v, l, c, y, h, e, {==}))

def In(+v: U32, +x: L.Line) -> Data:
  D.Due(v, L.Line.link(x))

def LineIn(+v: U32, m: Maybe<&2, L.Line>) -> Data:
  match m:
    case Some{+z}:
      In(v, z)
    case None{}:
      Unit

# One command
# -----------

def with(+v: U32, x: L.Line, -m: L.Link, h: D.Due(v, m)) -> In(v, L.Line.with_link(x, m)):
  match x:
    case L.Line{_, _, _, _}:
      h

def short(+v: U32, b: Bool, x: L.Line, -ends: Bool, -f: L.Link -> L.Link, -p: L.Put, h: D.Due(v, f(L.Line.link(x)))) -> LineIn(v, L.Line.short.if(b, x, ends, f, p)):
  match b x:
    case True{} L.Line{_, _, _, _}:
      h
    case False{} L.Line{_, _, _, _}:
      Unit{}

def viewed(+l: L.Link, +w: L.Who, +u: L.View) -> L.Link:
  L.Link.set(l, w, L.Side.with_view(L.Link.side(l, w), u))

def long(+v: U32, c: Maybe<&2, L.Cut>, b: Bool, x: L.Line, -ends: Bool, -n: U32, -f: L.Link -> L.Link, -p: U32 -> List<&2, Ro.Slice<L.Body>> -> L.Put, -none: L.Line -> Maybe<&2, L.Line>, h: @+u: L.View -> D.Due(v, f(viewed(L.Line.link(x), L.Who.two{}, u))), i: LineIn(v, none(x))) -> LineIn(v, L.Line.long(c, b, x, ends, L.Who.two{}, n, f, p, none)):
  match c b x:
    case Some{L.Cut{+u, _, _}} _ L.Line{_, _, _, _}:
      h(u)
    case None{} True{} L.Line{_, _, _, _}:
      i
    case None{} False{} L.Line{_, _, _, _}:
      Unit{}

def view(+v: U32, +l: L.Link, +w: L.Who, +u: L.View, h: D.Due(v, l)) -> D.Due(v, viewed(l, w, u)):
  D.side(v, l, w, L.Side.with_view(L.Link.side(l, w), u), h, D.view.core(L.Link.side(l, w), u), D.view.open(L.Link.side(l, w), u))

def away(w: L.Who, root: Maybe<&2, U32>, +v: U32, +l: L.Link, +c: U32, h: D.Due(v, l)) -> D.Due(v, L.Link.away(l, w, root, c)):
  match w root:
    case L.Who.out{} Some{+r}:
      De.edit.away(v, l, r, L.Marks.add(L.Call.away(L.Link.call(l, r)), c), h)
    case L.Who.out{} None{}:
      h
    case L.Who.one{} _:
      h
    case L.Who.two{} _:
      h

def gone(+v: U32, +l: L.Link, +c: U32, h: D.Due(v, l)) -> D.Due(v, L.Link.no(L.Link.free(l, c), c)):
  De.answer(v, L.Link.free(l, c), c, L.Answer.local{}, De.free(v, l, c, h))

def sent(+v: U32, +l: L.Link, +root: Maybe<&2, U32>, +c: U32, h: D.Due(v, l)) -> D.Due(v, L.Link.away(L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{L.Who.two{}})), L.Who.two{}, root, c)):
  +x = L.Link.call(l, c)
  away(L.Who.two{}, root, v, L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{L.Who.two{}})), c, De.edit.runs(v, l, c, L.Runs.at{L.Who.two{}}, h, {==}))

def submit(b: Bool, +v: U32, +x: L.Line, +c: U32, +y: L.Call, +h: In(v, x)) -> LineIn(v, L.Line.submit(b, x, L.Who.two{}, c, y)):
  match b:
    case False{}:
      h
    case True{}:
      +l = {L.Line.link(x) : L.Link}
      long(v, L.Link.cut(l, L.Who.two{}, L.Call.node(y), L.Line.room(x)), L.Line.is_empty(x), x, True{}, L.Call.node(y), k => L.Link.away(L.Link.edit(k, c, z => L.Call.with_runs(z, L.Runs.at{L.Who.two{}})), L.Who.two{}, L.Call.root(y), c), cell => ss => L.Put.call{L.Root.ticket(L.Call.root(y), l), c, cell, ss},
        z => Some{L.Line.with_link(z, L.Link.no(L.Link.free(l, c), c))}, +u => sent(v, viewed(l, L.Who.two{}, u), L.Call.root(y), c, view(v, l, L.Who.two{}, u, h)), with(v, x, L.Link.no(L.Link.free(l, c), c), gone(v, l, c, h)))

def cancel(b: Bool, +v: U32, +x: L.Line, +c: U32, +h: In(v, x)) -> LineIn(v, L.Line.cancel(b, x, c)):
  match b:
    case False{}:
      h
    case True{}:
      +l = {L.Line.link(x) : L.Link}
      short(v, L.Line.is_empty(x) || Nat.is_le(16n, L.Line.room(x)), x, False{}, k => L.Link.tidy(L.Link.over(k, c), c), L.Put.stop{c}, De.tidy(v, L.Link.over(l, c), c, De.over(v, l, c, h)))

def answer(b: Bool, a: L.Answer, +v: U32, +x: L.Line, +ends: Bool, +c: U32, +t: U32, +h: In(v, x), +g: So(Tt.so(b, Bool.not(U32.is_eq(c, v))))) -> LineIn(v, L.Line.answer(b, a, x, ends, L.Who.two{}, c, t)):
  match b a:
    case False{} _:
      h
    case True{} L.Answer.none{}:
      h
    case True{} L.Answer.local{}:
      short(v, L.Line.is_empty(x) || Nat.is_le(16n, L.Line.room(x)), x, ends, l => L.Link.close(l, c), L.Put.local{t}, De.close(v, L.Line.link(x), c, h, K.not.t(U32.is_eq(c, v), g)))
    case True{} L.Answer.value{+n}:
      long(v, L.Link.cut(L.Line.link(x), L.Who.two{}, n, L.Line.room(x)), L.Line.is_empty(x), x, ends, n, l => L.Link.close(l, c), cell => ss => L.Put.value{t, cell, ss}, z => L.Line.short(z, ends, l => L.Link.close(l, c), L.Put.local{t}),
        +u => De.close(v, viewed(L.Line.link(x), L.Who.two{}, u), c, view(v, L.Line.link(x), L.Who.two{}, u, h), K.not.t(U32.is_eq(c, v), g)), short(v, L.Line.is_empty(x) || Nat.is_le(16n, L.Line.room(x)), x, ends, l => L.Link.close(l, c), L.Put.local{t}, De.close(v, L.Line.link(x), c, h, K.not.t(U32.is_eq(c, v), g))))

def one(d: L.What, +v: U32, +x: L.Line, +c: U32, +y: L.Call, +h: In(v, x), e: {y == L.Link.call(L.Line.link(x), c) : L.Call}) -> LineIn(v, L.Line.one.of(d, L.Who.two{}, x, c, y)):
  match d:
    case L.What.submit{}:
      submit(L.Runs.is_new(L.Call.runs(y), L.Who.two{}), v, x, c, y, h)
    case L.What.cancel{}:
      cancel(L.Runs.is_stop(L.Call.runs(y), L.Who.two{}), v, x, c, h)
    case L.What.answer{}:
      answer(L.Call.is_open(y) && L.Who.is_same(L.Call.from(y), L.Who.two{}), L.Call.answer(y), v, x, L.Side.ends(L.Link.side(L.Line.link(x), L.Who.two{}), c), c, L.Call.t(y), h, not.v(v, L.Line.link(x), c, y, h, e))

# The queues
# ----------

def WentIn(+v: U32, g: L.Went) -> Data:
  match g:
    case L.Went{x, _}:
      In(v, x)

def TakenIn(+v: U32, g: L.Taken) -> Data:
  match g:
    case L.Taken{x, _}:
      In(v, x)

def next(+v: U32, m: Maybe<&2, L.Line>, -x: L.Line, -all: L.Us(), -more: L.Line -> L.Went, h: In(v, x), a: LineIn(v, m), ih: @+z: L.Line -> In(v, z) -> WentIn(v, more(z))) -> WentIn(v, L.Went.next(m, x, all, more)):
  match m:
    case Some{+z}:
      ih(z)(a)
    case None{}:
      h

def go(cs: L.Us(), +v: U32, +d: L.What, +x: L.Line, +h: In(v, x)) -> WentIn(v, L.Line.go(cs, d, L.Who.two{}, x)):
  match cs:
    case Nil{}:
      h
    case Con{+c, +rest}:
      next(v, L.Line.one(d, L.Who.two{}, x, c), x, Con{c, rest}, y => L.Line.go(rest, d, L.Who.two{}, y), h, one(d, v, x, c, L.Link.call(L.Line.link(x), c), h, {==}), +z => a => go(rest, v, d, z, a))

def done(+v: U32, g: L.Went, h: WentIn(v, g)) -> TakenIn(v, L.Went.done(g)):
  match g:
    case L.Went{_, _}:
      h

def late(+v: U32, g: L.Went, +q: L.Us(), +d: L.What, h: WentIn(v, g)) -> TakenIn(v, L.Went.late(g, q, d, L.Who.two{})):
  match g:
    case L.Went{+x, Nil{}}:
      done(v, L.Line.go(List.reverse(&2, U32, q), d, L.Who.two{}, x), go(List.reverse(&2, U32, q), v, d, x, h))
    case L.Went{_, Con{_, _}}:
      h

def queue(+v: U32, b: Bool, q: L.Queue, +x: L.Line, +d: L.What, h: In(v, x)) -> TakenIn(v, L.Line.queue.if(b, q, x, d, L.Who.two{})):
  match b q:
    case True{} L.Queue{+todo, +more}:
      late(v, L.Line.go(todo, d, L.Who.two{}, x), more, d, go(todo, v, d, x, h))
    case False{} L.Queue{_, _}:
      h

def keep(+v: U32, x: L.Line, +n: L.News, h: In(v, x)) -> In(v, L.Line.keep(x, L.Who.two{}, n)):
  match x:
    case L.Line{+l, +rev, +room, +o}:
      +s = {L.Link.side(l, L.Who.two{}) : L.Side}
      +ns = {L.News.join(n, L.Side.news(s)) : L.News}
      D.two(v, l, L.Side.with_news(s, ns), h, D.news.open(s, ns))

def cancels(+v: U32, g: L.Taken, +a: L.Queue, +s: L.Queue, h: TakenIn(v, g)) -> In(v, L.Taken.cancels(g, L.Who.two{}, a, s)):
  match g:
    case L.Taken{+x, +c}:
      keep(v, x, L.News{a, s, c}, h)

def answers(+v: U32, g: L.Taken, +s: L.Queue, +c: L.Queue, h: TakenIn(v, g)) -> In(v, L.Taken.answers(g, L.Who.two{}, s, c)):
  match g:
    case L.Taken{+x, +a}:
      cancels(v, L.Line.queue.if(L.Line.is_over(x), c, x, L.What.cancel{}, L.Who.two{}), a, s, queue(v, L.Line.is_over(x), c, x, L.What.cancel{}, h))

def submits(+v: U32, g: L.Taken, +a: L.Queue, +c: L.Queue, h: TakenIn(v, g)) -> In(v, L.Taken.submits(g, L.Who.two{}, a, c)):
  match g:
    case L.Taken{+x, +s}:
      +b = {L.Line.is_over(x) || L.Wait.is_any(L.Side.wait(L.Link.side(L.Line.link(x), L.Who.two{}))) : Bool}
      answers(v, L.Line.queue.if(b, a, x, L.What.answer{}, L.Who.two{}), s, c, queue(v, b, a, x, L.What.answer{}, h))

def first(+v: U32, g: L.Went, n: L.News, h: WentIn(v, g)) -> In(v, L.Went.first(g, L.Who.two{}, n)):
  match g n:
    case L.Went{+x, Nil{}} L.News{+a, +s, +c}:
      submits(v, L.Line.queue(s, x, L.What.submit{}, L.Who.two{}), a, c, queue(v, True{}, s, x, L.What.submit{}, h))
    case L.Went{+x, Con{_, _}} +all:
      keep(v, x, all, h)

# LAW: all that a side hears
def word(u: Maybe<&2, Ro.Say<L.Body>>, +v: U32, x: L.Line, h: In(v, x)) -> In(v, L.Line.user(x, u)):
  match u x:
    case Some{+s} L.Line{+l, _, _, _}:
      D.same(v, l, L.Link.gone_too(l, L.Say.body(s)), h, gone_too.same(l, L.Say.body(s)))
    case None{} L.Line{_, _, _, _}:
      h

def line(+v: U32, +x: L.Line, h: In(v, x)) -> In(v, L.Link.line(L.Who.two{}, x)):
  +l = {L.Line.link(x) : L.Link}
  +s = {L.Link.side(l, L.Who.two{}) : L.Side}
  +m = {L.Link.set(l, L.Who.two{}, L.Side.unheard(s)) : L.Link}
  +y = {L.Line.user(L.Line.with_link(x, m), L.Side.user(s)) : L.Line}
  first(v, L.Line.go(L.Side.first(s), L.What.answer{}, L.Who.two{}, y), L.Side.news(s), go(L.Side.first(s), v, L.What.answer{}, y, word(L.Side.user(s), v, L.Line.with_link(x, m), with(v, x, m, D.two(v, l, L.Side.unheard(s), h, D.unheard.open(s))))))

# Cells that go
# -------------

def bury(+v: U32, +l: L.Link, +n: U32, h: D.Due(v, l)) -> D.Due(v, L.Link.bury(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), l, n)):
  D.same(v, l, L.Link.bury(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), l, n), h, bury.same(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), l, n))

def settle.if(b: Bool, +v: U32, +l: L.Link, +n: U32, h: D.Due(v, l)) -> D.Due(v, L.Link.settle.if(b, l, n)):
  match b:
    case True{}:
      h
    case False{}:
      bury(v, l, n, h)

def settle(+v: U32, +l: L.Link, +n: U32, h: D.Due(v, l)) -> D.Due(v, L.Link.settle(l, n)):
  settle.if(L.Link.holds(l, L.Who.one{}, n) || L.Link.holds(l, L.Who.two{}, n) || L.Link.holds(l, L.Who.out{}, n), v, l, n, h)

def unheld.if(b: Bool, +v: U32, +l: L.Link, +n: U32, h: D.Due(v, l)) -> D.Due(v, L.Link.unheld.if(b, l, n)):
  match b:
    case True{}:
      h
    case False{}:
      settle(v, l, n, h)

def unheld(+v: U32, +l: L.Link, +n: U32, h: D.Due(v, l)) -> D.Due(v, L.Link.unheld(l, n)):
  unheld.if(L.Shape.is_used(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n)), v, l, n, h)

def EvictedIn(+v: U32, x: L.Evicted) -> Data:
  match x:
    case L.Evicted{+m, _, _, _, _}:
      D.Due(v, m)

def add(c: Maybe<&2, U32>, b: Bool, x: L.Evicted, +v: U32, +w: L.Who, +n: U32, h: EvictedIn(v, x)) -> EvictedIn(v, L.Evicted.add(c, b, x, w, n)):
  match c b x:
    case None{} _ L.Evicted{_, _, _, _, _}:
      h
    case Some{_} False{} L.Evicted{_, _, _, _, _}:
      h
    case Some{+k} True{} L.Evicted{+m, +u, _, _, _}:
      +u2 = {L.View.drop(u, L.Who.is_same(w, L.Who.out{}), n, k) : L.View}
      unheld(v, viewed(m, w, u2), n, view(v, m, w, u2, h))

def all(ns: L.Us(), +v: U32, +w: L.Who, +x: L.Evicted, h: EvictedIn(v, x)) -> EvictedIn(v, L.Evicted.all(ns, w, x)):
  match ns:
    case Nil{}:
      h
    case Con{+n, +rest}:
      +b = {Nat.is_le(5n, L.Evicted.room(x)) : Bool}
      +c = {L.View.of(L.Evicted.view(x), n) : Maybe<&2, U32>}
      all(rest, v, w, L.Evicted.add(c, b, x, w, n), add(c, b, x, v, w, n, h))

def dropped(+v: U32, +l: L.Link, +w: L.Who, +ns: L.Us(), h: D.Due(v, l)) -> D.Due(v, L.Link.set(l, w, L.Side.with_drops(L.Link.side(l, w), ns))):
  D.side(v, l, w, L.Side.with_drops(L.Link.side(l, w), ns), h, D.drops.core(L.Link.side(l, w), ns), D.drops.open(L.Link.side(l, w), ns))

def lined(x: L.Evicted, +v: U32, +w: L.Who, -rev: List<&2, L.Put>, -room: Nat, -o: Bool, h: EvictedIn(v, x)) -> In(v, L.Evicted.line(x, w, rev, room, o)):
  match x:
    case L.Evicted{+m, _, _, _, +left}:
      dropped(v, m, w, left, h)

def evict(+v: U32, x: L.Line, +w: L.Who, h: In(v, x)) -> In(v, L.Line.evict(x, w)):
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

def started(+v: U32, x: L.Line, h: In(v, x)) -> D.Due(v, Launch.link(L.Line.start.if(True{}, x, L.Who.two{}))):
  match x:
    case L.Line{+l, _, _, _}:
      D.two(v, l, L.Side.with_runs(L.Link.side(l, L.Who.two{}), True{}), h, D.runs.open(L.Link.side(l, L.Who.two{}), True{}))

def waits(+v: U32, x: L.Line, h: In(v, x)) -> D.Due(v, Launch.link(L.Line.start.if(False{}, x, L.Who.two{}))):
  match x:
    case L.Line{_, _, _, _}:
      h

def start(b: Bool, +v: U32, +x: L.Line, h: In(v, x)) -> D.Due(v, Launch.link(L.Line.start.if(b, L.Line.last(b, x, L.Who.two{}), L.Who.two{}))):
  match b:
    case True{}:
      started(v, L.Line.evict(x, L.Who.two{}), evict(v, x, L.Who.two{}, h))
    case False{}:
      waits(v, x, h)

def launch.if(b: Bool, +v: U32, +l: L.Link, h: D.Due(v, l)) -> D.Due(v, Launch.link(L.Link.launch.if(b, l, L.Who.two{}))):
  match b:
    case True{}:
      +x = {L.Line{l, Nil{}, L.Link.cap(l), L.Wait.is_none(L.Side.wait(L.Link.side(l, L.Who.two{})))} : L.Line}
      +y = {L.Link.line(L.Who.two{}, x) : L.Line}
      start(L.Line.is_over(y), v, y, line(v, x, h))
    case False{}:
      h

# LAW
def launch(+v: U32, +l: L.Link, h: D.Due(v, l)) -> D.Due(v, Launch.link(L.Link.launch(l, L.Who.two{}))):
  launch.if(L.Link.is_ready(l, L.Who.two{}), v, l, h)

# A clean
# -------

def offer_drop(b: Bool, +v: U32, +l: L.Link, +w: L.Who, +n: U32, h: D.Due(v, l)) -> D.Due(v, L.Link.offer_drop(b, l, w, n)):
  match b:
    case True{}:
      dropped(v, l, w, Con{n, L.Side.drops(L.Link.side(l, w))}, h)
    case False{}:
      h

def drop_from(+v: U32, +l: L.Link, +w: L.Who, +n: U32, h: D.Due(v, l)) -> D.Due(v, L.Link.drop_from(l, w, n)):
  offer_drop(L.Link.holds(l, w, n), v, l, w, n, h)

def unused(b: Bool, +v: U32, +l: L.Link, +n: U32, h: D.Due(v, l)) -> D.Due(v, L.Link.unused(b, l, n)):
  match b:
    case True{}:
      h
    case False{}:
      +a = {L.Link.drop_from(l, L.Who.one{}, n) : L.Link}
      +b = {L.Link.drop_from(a, L.Who.two{}, n) : L.Link}
      settle(v, L.Link.drop_from(b, L.Who.out{}, n), n, drop_from(v, b, L.Who.out{}, n, drop_from(v, a, L.Who.two{}, n, drop_from(v, l, L.Who.one{}, n, h))))

def uncount(x: Maybe<&2, L.Shape>, +v: U32, +l: L.Link, +n: U32, h: D.Due(v, l)) -> D.Due(v, L.Link.uncount(x, l, n)):
  match x:
    case None{}:
      h
    case Some{+y}:
      +t = {Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, L.Shape.with_users(y, Nat.sub(L.Shape.users(y), 1n))) : L.Dict(L.Shape)}
      unused(Nat.is_lt(1n, L.Shape.users(y)), v, L.Link.with_shapes(l, t), n, D.same(v, l, L.Link.with_shapes(l, t), h, shapes.same(l, t)))

def Loose.link(x: L.Loose) -> L.Link:
  match x:
    case L.Loose{l, _}:
      l

def next_loose(l: L.Link) -> D.Same(l, Loose.link(L.Link.next_loose(l))):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, Nil{}, _}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, {==}}}}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, Con{_, _}, _}:
      Tuple{{==}, Tuple{{==}, Tuple{{==}, {==}}}}

def loose.then(x: L.Loose, -more: L.Link -> L.Link, +v: U32, h: D.Due(v, Loose.link(x)), ih: @+m: L.Link -> D.Due(v, m) -> D.Due(v, more(m))) -> D.Due(v, L.Loose.then(x, more)):
  match x:
    case L.Loose{+l, Some{+n}}:
      ih(L.Link.uncount(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), l, n))(uncount(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), v, l, n, h))
    case L.Loose{_, None{}}:
      h

def count(n: Nat, +v: U32, +l: L.Link, h: D.Due(v, l)) -> D.Due(v, L.Link.count(n, l)):
  match n:
    case 0n:
      h
    case 1n+m:
      +y = {L.Link.next_loose(l) : L.Loose}
      loose.then(y, k => L.Link.count(m, k), v, D.same(v, l, Loose.link(y), h, next_loose(l)), +k => i => count(m, v, k, i))

# LAW
def clean(+v: U32, +l: L.Link, h: D.Due(v, l)) -> D.Due(v, L.Link.clean(l)):
  count(L.Link.cap(l), v, l, h)

def want(c: Maybe<&2, U32>, +v: U32, +l: L.Link, +w: L.Who, h: D.Due(v, l)) -> D.Due(v, L.Link.want(c, l, w)):
  match c:
    case Some{+n}:
      drop_from(v, l, w, n, h)
    case None{}:
      h

# LAW
def give_up(+v: U32, +l: L.Link, +w: L.Who, +k: U32, h: D.Due(v, l)) -> D.Due(v, L.Link.give_up(l, w, k)):
  want(Tr.Tree.get(~U32, L.View.cells(L.Side.view(L.Link.side(l, w))), k), v, l, w, h)

