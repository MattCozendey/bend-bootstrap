# What a side looks at while a row is made, and in the other steps of the pair
# ================================================================

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./atoms.bend as At
import ./every.bend as Ev
import ./keys.bend as Ks
import ./marks.bend as Ma
import ./marks_ops.bend as M0
import ./looks.bend as Lk
import ./looks_ops.bend as Mo
import ./looks_end.bend as Me
import ./looks_new.bend as Mn
import ./goes.bend as G

def In(+v: L.Who, +x: L.Line) -> Data:
  Lk.Looks(v, L.Line.link(x))

def LineIn(+v: L.Who, m: Maybe<&2, L.Line>) -> Data:
  match m:
    case Some{+z}:
      In(v, z)
    case None{}:
      Unit

# One command
# -----------

def with(+v: L.Who, x: L.Line, -m: L.Link, h: Lk.Looks(v, m)) -> In(v, L.Line.with_link(x, m)):
  match x:
    case L.Line{_, _, _, _}:
      h

def short(+v: L.Who, b: Bool, x: L.Line, -ends: Bool, -f: L.Link -> L.Link, -p: L.Put, h: Lk.Looks(v, f(L.Line.link(x)))) -> LineIn(v, L.Line.short.if(b, x, ends, f, p)):
  match b x:
    case True{} L.Line{_, _, _, _}:
      h
    case False{} L.Line{_, _, _, _}:
      Unit{}

def viewed(+l: L.Link, +w: L.Who, +u: L.View) -> L.Link:
  L.Link.set(l, w, L.Side.with_view(L.Link.side(l, w), u))

def long(+v: L.Who, c: Maybe<&2, L.Cut>, b: Bool, x: L.Line, -ends: Bool, -w: L.Who, -n: U32, -f: L.Link -> L.Link, -p: U32 -> List<&2, Ro.Slice<L.Body>> -> L.Put, -none: L.Line -> Maybe<&2, L.Line>, h: @+u: L.View -> Lk.Looks(v, f(viewed(L.Line.link(x), w, u))), i: LineIn(v, none(x))) -> LineIn(v, L.Line.long(c, b, x, ends, w, n, f, p, none)):
  match c b x:
    case Some{L.Cut{+u, _, _}} _ L.Line{_, _, _, _}:
      h(u)
    case None{} True{} L.Line{_, _, _, _}:
      i
    case None{} False{} L.Line{_, _, _, _}:
      Unit{}

def view(+v: L.Who, +l: L.Link, +w: L.Who, +u: L.View, h: Lk.Looks(v, l)) -> Lk.Looks(v, viewed(l, w, u)):
  Mn.set(v, l, w, L.Side.with_view(L.Link.side(l, w), u), h, Mo.view.near(L.Link.side(l, w), u))

def edit(+v: L.Who, +l: L.Link, +c: U32, +y: L.Call, h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.edit.if(L.Dict.has(~L.Call, L.Link.calls(l), c), l, c, y)):
  Mo.right(v, l, L.Link.edit.if(L.Dict.has(~L.Call, L.Link.calls(l), c), l, c, y), Mo.edit.if(L.Dict.has(~L.Call, L.Link.calls(l), c), v, l, c, y, h))

def away(w: L.Who, root: Maybe<&2, U32>, +v: L.Who, +l: L.Link, +c: U32, h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.away(l, w, root, c)):
  match w root:
    case L.Who.out{} Some{+r}:
      +x = L.Link.call(l, r)
      +t = {L.Marks.add(L.Call.away(x), c) : L.Marks()}
      edit(v, l, r, L.Call.with_away(x, t), h)
    case L.Who.out{} None{}:
      h
    case L.Who.one{} _:
      h
    case L.Who.two{} _:
      h

def gone(+v: L.Who, +l: L.Link, +c: U32, h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.no(L.Link.free(l, c), c)):
  Me.answer(v, L.Link.free(l, c), c, L.Answer.local{}, Mo.right(v, l, L.Link.free(l, c), Me.free(v, l, c, h)))

def sent(+v: L.Who, +l: L.Link, +w: L.Who, +root: Maybe<&2, U32>, +c: U32, h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.away(L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{w})), w, root, c)):
  +x = L.Link.call(l, c)
  away(w, root, v, L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{w})), c, edit(v, l, c, L.Call.with_runs(x, L.Runs.at{w}), h))

def submit(b: Bool, +v: L.Who, +w: L.Who, +x: L.Line, +c: U32, +y: L.Call, +h: In(v, x)) -> LineIn(v, L.Line.submit(b, x, w, c, y)):
  match b:
    case False{}:
      h
    case True{}:
      +l = {L.Line.link(x) : L.Link}
      long(v, L.Link.cut(l, w, L.Call.node(y), L.Line.room(x)), L.Line.is_empty(x), x, True{}, w, L.Call.node(y), k => L.Link.away(L.Link.edit(k, c, z => L.Call.with_runs(z, L.Runs.at{w})), w, L.Call.root(y), c), cell => ss => L.Put.call{L.Root.ticket(L.Call.root(y), l), c, cell, ss},
        z => Some{L.Line.with_link(z, L.Link.no(L.Link.free(l, c), c))}, +u => sent(v, viewed(l, w, u), w, L.Call.root(y), c, view(v, l, w, u, h)), with(v, x, L.Link.no(L.Link.free(l, c), c), gone(v, l, c, h)))

def cancel(b: Bool, +v: L.Who, +x: L.Line, +c: U32, +h: In(v, x)) -> LineIn(v, L.Line.cancel(b, x, c)):
  match b:
    case False{}:
      h
    case True{}:
      +l = {L.Line.link(x) : L.Link}
      short(v, L.Line.is_empty(x) || Nat.is_le(16n, L.Line.room(x)), x, False{}, k => L.Link.tidy(L.Link.over(k, c), c), L.Put.stop{c}, Mo.right(v, L.Link.over(l, c), L.Link.tidy(L.Link.over(l, c), c), Me.tidy(v, L.Link.over(l, c), c, Me.over(v, l, c, h))))

def answer(b: Bool, a: L.Answer, +v: L.Who, +x: L.Line, +ends: Bool, +w: L.Who, +c: U32, +t: U32, +h: In(v, x)) -> LineIn(v, L.Line.answer(b, a, x, ends, w, c, t)):
  match b a:
    case False{} _:
      h
    case True{} L.Answer.none{}:
      h
    case True{} L.Answer.local{}:
      short(v, L.Line.is_empty(x) || Nat.is_le(16n, L.Line.room(x)), x, ends, l => L.Link.close(l, c), L.Put.local{t}, Me.close(v, L.Line.link(x), c, h))
    case True{} L.Answer.value{+n}:
      long(v, L.Link.cut(L.Line.link(x), w, n, L.Line.room(x)), L.Line.is_empty(x), x, ends, w, n, l => L.Link.close(l, c), cell => ss => L.Put.value{t, cell, ss}, z => L.Line.short(z, ends, l => L.Link.close(l, c), L.Put.local{t}),
        +u => Me.close(v, viewed(L.Line.link(x), w, u), c, view(v, L.Line.link(x), w, u, h)), short(v, L.Line.is_empty(x) || Nat.is_le(16n, L.Line.room(x)), x, ends, l => L.Link.close(l, c), L.Put.local{t}, Me.close(v, L.Line.link(x), c, h)))

def one(d: L.What, +v: L.Who, +w: L.Who, +x: L.Line, +c: U32, +y: L.Call, +h: In(v, x)) -> LineIn(v, L.Line.one.of(d, w, x, c, y)):
  match d:
    case L.What.submit{}:
      submit(L.Runs.is_new(L.Call.runs(y), w), v, w, x, c, y, h)
    case L.What.cancel{}:
      cancel(L.Runs.is_stop(L.Call.runs(y), w), v, x, c, h)
    case L.What.answer{}:
      answer(L.Call.is_open(y) && L.Who.is_same(L.Call.from(y), w), L.Call.answer(y), v, x, L.Side.ends(L.Link.side(L.Line.link(x), w), c), w, c, L.Call.t(y), h)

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

def go(cs: L.Us(), +v: L.Who, +d: L.What, +w: L.Who, +x: L.Line, +h: In(v, x)) -> WentIn(v, L.Line.go(cs, d, w, x)):
  match cs:
    case Nil{}:
      h
    case Con{+c, +rest}:
      next(v, L.Line.one(d, w, x, c), x, Con{c, rest}, y => L.Line.go(rest, d, w, y), h, one(d, v, w, x, c, L.Link.call(L.Line.link(x), c), h), +z => a => go(rest, v, d, w, z, a))

def done(+v: L.Who, g: L.Went, h: WentIn(v, g)) -> TakenIn(v, L.Went.done(g)):
  match g:
    case L.Went{_, _}:
      h

def late(+v: L.Who, g: L.Went, +q: L.Us(), +d: L.What, +w: L.Who, h: WentIn(v, g)) -> TakenIn(v, L.Went.late(g, q, d, w)):
  match g:
    case L.Went{+x, Nil{}}:
      done(v, L.Line.go(List.reverse(&2, U32, q), d, w, x), go(List.reverse(&2, U32, q), v, d, w, x, h))
    case L.Went{_, Con{_, _}}:
      h

def queue(+v: L.Who, b: Bool, q: L.Queue, +x: L.Line, +d: L.What, +w: L.Who, h: In(v, x)) -> TakenIn(v, L.Line.queue.if(b, q, x, d, w)):
  match b q:
    case True{} L.Queue{+todo, +more}:
      late(v, L.Line.go(todo, d, w, x), more, d, w, go(todo, v, d, w, x, h))
    case False{} L.Queue{_, _}:
      h

def keep(+v: L.Who, x: L.Line, +w: L.Who, +n: L.News, h: In(v, x)) -> In(v, L.Line.keep(x, w, n)):
  match x:
    case L.Line{+l, +rev, +room, +o}:
      +s = {L.Link.side(l, w) : L.Side}
      +ns = {L.News.join(n, L.Side.news(s)) : L.News}
      Mn.set(v, l, w, L.Side.with_news(s, ns), h, Mo.news.near(s, ns))

def cancels(+v: L.Who, g: L.Taken, +w: L.Who, +a: L.Queue, +s: L.Queue, h: TakenIn(v, g)) -> In(v, L.Taken.cancels(g, w, a, s)):
  match g:
    case L.Taken{+x, +c}:
      keep(v, x, w, L.News{a, s, c}, h)

def answers(+v: L.Who, g: L.Taken, +w: L.Who, +s: L.Queue, +c: L.Queue, h: TakenIn(v, g)) -> In(v, L.Taken.answers(g, w, s, c)):
  match g:
    case L.Taken{+x, +a}:
      cancels(v, L.Line.queue.if(L.Line.is_over(x), c, x, L.What.cancel{}, w), w, a, s, queue(v, L.Line.is_over(x), c, x, L.What.cancel{}, w, h))

def submits(+v: L.Who, g: L.Taken, +w: L.Who, +a: L.Queue, +c: L.Queue, h: TakenIn(v, g)) -> In(v, L.Taken.submits(g, w, a, c)):
  match g:
    case L.Taken{+x, +s}:
      +b = {L.Line.is_over(x) || L.Wait.is_any(L.Side.wait(L.Link.side(L.Line.link(x), w))) : Bool}
      answers(v, L.Line.queue.if(b, a, x, L.What.answer{}, w), w, s, c, queue(v, b, a, x, L.What.answer{}, w, h))

def first(+v: L.Who, g: L.Went, +w: L.Who, n: L.News, h: WentIn(v, g)) -> In(v, L.Went.first(g, w, n)):
  match g n:
    case L.Went{+x, Nil{}} L.News{+a, +s, +c}:
      submits(v, L.Line.queue(s, x, L.What.submit{}, w), w, a, c, queue(v, True{}, s, x, L.What.submit{}, w, h))
    case L.Went{+x, Con{_, _}} +all:
      keep(v, x, w, all, h)

# LAW: all that a side hears
def word(u: Maybe<&2, Ro.Say<L.Body>>, +v: L.Who, x: L.Line, h: In(v, x)) -> In(v, L.Line.user(x, u)):
  match u x:
    case Some{+s} L.Line{+l, _, _, _}:
      Mn.by(v, l, L.Link.gone_too(l, L.Say.body(s)), h, Mn.gone_too.same(l, L.Say.body(s), v))
    case None{} L.Line{_, _, _, _}:
      h

def line(+v: L.Who, +w: L.Who, +x: L.Line, h: In(v, x)) -> In(v, L.Link.line(w, x)):
  +l = {L.Line.link(x) : L.Link}
  +s = {L.Link.side(l, w) : L.Side}
  +m = {L.Link.set(l, w, L.Side.unheard(s)) : L.Link}
  +y = {L.Line.user(L.Line.with_link(x, m), L.Side.user(s)) : L.Line}
  first(v, L.Line.go(L.Side.first(s), L.What.answer{}, w, y), w, L.Side.news(s), go(L.Side.first(s), v, L.What.answer{}, w, y, word(L.Side.user(s), v, L.Line.with_link(x, m), with(v, x, m, Mn.set(v, l, w, L.Side.unheard(s), h, Mo.unheard.near(s))))))

# Cells that go
# -------------

def bury(+v: L.Who, +l: L.Link, +n: U32, h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.bury(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), l, n)):
  Mn.by(v, l, L.Link.bury(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), l, n), h, Mn.bury(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), l, n, v))

def settle.if(b: Bool, +v: L.Who, +l: L.Link, +n: U32, h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.settle.if(b, l, n)):
  match b:
    case True{}:
      h
    case False{}:
      bury(v, l, n, h)

def settle(+v: L.Who, +l: L.Link, +n: U32, h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.settle(l, n)):
  settle.if(L.Link.holds(l, L.Who.one{}, n) || L.Link.holds(l, L.Who.two{}, n) || L.Link.holds(l, L.Who.out{}, n), v, l, n, h)

def unheld.if(b: Bool, +v: L.Who, +l: L.Link, +n: U32, h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.unheld.if(b, l, n)):
  match b:
    case True{}:
      h
    case False{}:
      settle(v, l, n, h)

def unheld(+v: L.Who, +l: L.Link, +n: U32, h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.unheld(l, n)):
  unheld.if(L.Shape.is_used(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n)), v, l, n, h)

def EvictedIn(+v: L.Who, x: L.Evicted) -> Data:
  match x:
    case L.Evicted{+m, _, _, _, _}:
      Lk.Looks(v, m)

def add(c: Maybe<&2, U32>, b: Bool, x: L.Evicted, +v: L.Who, +w: L.Who, +n: U32, h: EvictedIn(v, x)) -> EvictedIn(v, L.Evicted.add(c, b, x, w, n)):
  match c b x:
    case None{} _ L.Evicted{_, _, _, _, _}:
      h
    case Some{_} False{} L.Evicted{_, _, _, _, _}:
      h
    case Some{+k} True{} L.Evicted{+m, +u, _, _, _}:
      +u2 = {L.View.drop(u, L.Who.is_same(w, L.Who.out{}), n, k) : L.View}
      unheld(v, viewed(m, w, u2), n, view(v, m, w, u2, h))

def all(ns: L.Us(), +v: L.Who, +w: L.Who, +x: L.Evicted, h: EvictedIn(v, x)) -> EvictedIn(v, L.Evicted.all(ns, w, x)):
  match ns:
    case Nil{}:
      h
    case Con{+n, +rest}:
      +b = {Nat.is_le(5n, L.Evicted.room(x)) : Bool}
      +c = {L.View.of(L.Evicted.view(x), n) : Maybe<&2, U32>}
      all(rest, v, w, L.Evicted.add(c, b, x, w, n), add(c, b, x, v, w, n, h))

def dropped(+v: L.Who, +l: L.Link, +w: L.Who, +ns: L.Us(), h: Lk.Looks(v, l)) -> Lk.Looks(v, L.Link.set(l, w, L.Side.with_drops(L.Link.side(l, w), ns))):
  Mn.set(v, l, w, L.Side.with_drops(L.Link.side(l, w), ns), h, Mo.drops.near(L.Link.side(l, w), ns))

def lined(x: L.Evicted, +v: L.Who, +w: L.Who, -rev: List<&2, L.Put>, -room: Nat, -o: Bool, h: EvictedIn(v, x)) -> In(v, L.Evicted.line(x, w, rev, room, o)):
  match x:
    case L.Evicted{+m, _, _, _, +left}:
      dropped(v, m, w, left, h)

def evict(+v: L.Who, x: L.Line, +w: L.Who, h: In(v, x)) -> In(v, L.Line.evict(x, w)):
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

def started(+v: L.Who, x: L.Line, +w: L.Who, h: In(v, x)) -> Lk.Looks(v, Launch.link(L.Line.start.if(True{}, x, w))):
  match x:
    case L.Line{+l, _, _, _}:
      Mn.set(v, l, w, L.Side.with_runs(L.Link.side(l, w), True{}), h, Mo.runs.near(L.Link.side(l, w), True{}))

def waits(+v: L.Who, x: L.Line, -w: L.Who, h: In(v, x)) -> Lk.Looks(v, Launch.link(L.Line.start.if(False{}, x, w))):
  match x:
    case L.Line{_, _, _, _}:
      h

def start(b: Bool, +v: L.Who, +x: L.Line, +w: L.Who, h: In(v, x)) -> Lk.Looks(v, Launch.link(L.Line.start.if(b, L.Line.last(b, x, w), w))):
  match b:
    case True{}:
      started(v, L.Line.evict(x, w), w, evict(v, x, w, h))
    case False{}:
      waits(v, x, w, h)

def launch.if(b: Bool, +v: L.Who, +l: L.Link, +w: L.Who, h: Lk.Looks(v, l)) -> Lk.Looks(v, Launch.link(L.Link.launch.if(b, l, w))):
  match b:
    case True{}:
      +x = {L.Line{l, Nil{}, L.Link.cap(l), L.Wait.is_none(L.Side.wait(L.Link.side(l, w)))} : L.Line}
      +y = {L.Link.line(w, x) : L.Line}
      start(L.Line.is_over(y), v, y, w, line(v, w, x, h))
    case False{}:
      h

# LAW
def launch(+v: L.Who, +l: L.Link, +w: L.Who, h: Lk.Looks(v, l)) -> Lk.Looks(v, Launch.link(L.Link.launch(l, w))):
  launch.if(L.Link.is_ready(l, w), v, l, w, h)

# The message
# -----------

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def or.more(a: Bool, b: Bool, -c: Bool, h: So(Tt.so(a, c))) -> So(Tt.so(a, b || c)):
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      h
    case False{} _:
      {==}

type Row is Data:
  Row{cs: L.Us(), wake: L.Us(), a: L.Marks(), l: L.Link, w: L.Who}

def from.has(b: Bool, +c: U32, +r: L.Us(), +y: L.Us(), +k: U32, h: So(Tt.so(I.has(y, k), I.has(r, k)))) -> So(Tt.so(I.has(L.Us.from(b, c, r, _ => y), k), U32.is_eq(c, k) || I.has(r, k))):
  match b:
    case True{}:
      At.so.refl(U32.is_eq(c, k) || I.has(r, k))
    case False{}:
      or.more(I.has(y, k), U32.is_eq(c, k), I.has(r, k), h)

# what is left to look at was there before
def near.has(cs: L.Us(), +l: L.Link, +w: L.Who, +k: U32) -> So(Tt.so(I.has(L.Calls.near(cs, l, w), k), I.has(cs, k))):
  match cs:
    case Nil{}:
      {==}
    case Con{+c, +rest}:
      +x = L.Link.call(l, c)
      from.has(L.Call.is_open(x) && L.Who.is_same(L.Call.from(x), w) && L.Answer.is_none(L.Call.answer(x)) && L.Runs.is_near(L.Call.runs(x)), c, rest, L.Calls.near(rest, l, w), k, near.has(rest, l, w, k))

def row.know(q: Row) -> Data:
  match q:
    case Row{+cs, +wake, +a, _, _}:
      Lk.Sees(Lk.Seen{L.Wait.named{cs, wake}, a})

def row.goal(q: Row, +k: U32) -> Data:
  match q:
    case Row{+cs, +wake, +a, +l, +w}:
      Lk.At(Lk.Seen{L.Wait.named{cs, L.Calls.near(wake, l, w)}, a}, k)

def row.each(+q: Row, +h: row.know(q), +k: U32) -> row.goal(q, k):
  match q:
    case Row{+cs, +wake, +a, +l, +w}:
      Ma.so.then(I.has(L.Calls.near(wake, l, w), k), I.has(wake, k), I.has(cs, k) && L.Dict.has(~Unit, a, k), near.has(wake, l, w, k), Ev.out(j => Lk.At(Lk.Seen{L.Wait.named{cs, wake}, a}, j), h, k))

def narrow(+cs: L.Us(), +wake: L.Us(), +a: L.Marks(), +l: L.Link, +w: L.Who, h: Lk.Sees(Lk.Seen{L.Wait.named{cs, wake}, a})) -> Lk.Sees(Lk.Seen{L.Wait.named{cs, L.Calls.near(wake, l, w)}, a}):
  Ev.in(~Row, ~row.know, ~row.goal, ~row.each, Row{cs, wake, a, l, w}, h)

def wait.see(s: L.Side, -x: L.Wait) -> {Lk.see(L.Side.with_wait(s, x)) == Lk.Seen{x, L.Side.awaits(s)} : Lk.Seen}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def see.wait(s: L.Side) -> {Lk.see(s) == Lk.Seen{L.Side.wait(s), L.Side.awaits(s)} : Lk.Seen}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def narrowed(b: Bool, +v: L.Who, +l: L.Link, +w: L.Who, +cs: L.Us(), +wake: L.Us(), h: Lk.Looks(v, l), i: {L.Wait.named{cs, wake} == L.Side.wait(L.Link.side(l, w)) : L.Wait}, +e: {L.Who.is_same(w, v) == b : Bool}) -> Lk.Sees(Bool.pick(Lk.Seen, b, Lk.see(L.Side.with_wait(L.Link.side(l, w), L.Wait.named{cs, L.Calls.near(wake, l, w)})), Lk.seen(l, v))):
  match b:
    case True{}:
      +s = {L.Link.side(l, w) : L.Side}
      %Equal.sym(Lk.Seen, Lk.see(L.Side.with_wait(s, L.Wait.named{cs, L.Calls.near(wake, l, w)})), Lk.Seen{L.Wait.named{cs, L.Calls.near(wake, l, w)}, L.Side.awaits(s)}, wait.see(s, L.Wait.named{cs, L.Calls.near(wake, l, w)})) : Lk.Sees(_)
      narrow(cs, wake, L.Side.awaits(s), l, w, (%Equal.sym(L.Wait, L.Wait.named{cs, wake}, L.Side.wait(s), i) : Lk.Sees(Lk.Seen{_, L.Side.awaits(s)}); %see.wait(s) : Lk.Sees(_); %Equal.sym(L.Who, w, v, M0.who.eq(w, v, e)) : Lk.Sees(Lk.seen(l, _)); h))
    case False{}:
      h

def near(x: L.Wait, +v: L.Who, +l: L.Link, +w: L.Who, h: Lk.Looks(v, l), i: {x == L.Side.wait(L.Link.side(l, w)) : L.Wait}) -> Lk.Looks(v, G.Woken.link(L.Wait.near(x, l, w))):
  match x:
    case L.Wait.named{+cs, +wake}:
      +y = {L.Wait.named{cs, L.Calls.near(wake, l, w)} : L.Wait}
      +t = {L.Side.with_wait(L.Link.side(l, w), y) : L.Side}
      %Equal.sym(Lk.Seen, Lk.seen(L.Link.set(l, w, t), v), Bool.pick(Lk.Seen, L.Who.is_same(w, v), Lk.see(t), Lk.seen(l, v)), Mn.seen.pick(l, w, t, v)) : Lk.Sees(_)
      narrowed(L.Who.is_same(w, v), v, l, w, cs, wake, h, i, {==})
    case L.Wait.any{}:
      h
    case L.Wait.none{}:
      h
    case L.Wait.user{}:
      h

def near.if(b: Bool, +v: L.Who, +l: L.Link, +w: L.Who, h: Lk.Looks(v, l)) -> Lk.Looks(v, G.Woken.link(L.Woken.if(b, l, w))):
  match b:
    case True{}:
      near(L.Side.wait(L.Link.side(l, w)), v, l, w, h, {==})
    case False{}:
      h

# LAW: a look for an offer that the other role has
def looked(+v: L.Who, +l: L.Link, +w: L.Who, h: Lk.Looks(v, l)) -> Lk.Looks(v, G.Woken.link(L.Link.near(l, w))):
  near.if(L.Side.is_idle(L.Link.side(l, w)) && Bool.not(L.Side.hears(L.Link.side(l, w))), v, l, w, h)

def Rest.link(r: L.Rest) -> L.Link:
  match r:
    case L.Rest{l, _}:
      l

def rested(x: L.Woken, -w: L.Who, -v: L.Who, h: Lk.Looks(v, G.Woken.link(x))) -> Lk.Looks(v, Rest.link(L.Woken.rest(x, w))):
  match x:
    case L.Woken{_, _}:
      h

def rest.or(r: L.Rest, -more: L.Link -> L.Rest, -v: L.Who, h: Lk.Looks(v, Rest.link(r)), ih: @+m: L.Link -> Lk.Looks(v, m) -> Lk.Looks(v, Rest.link(more(m)))) -> Lk.Looks(v, Rest.link(L.Rest.or(r, more))):
  match r:
    case L.Rest{_, Some{_}}:
      h
    case L.Rest{+m, None{}}:
      ih(m)(h)

def rest.all(r: L.Rest, b: Bool, -v: L.Who, h: Lk.Looks(v, Rest.link(r))) -> Lk.Looks(v, Rest.link(L.Rest.all(r, b))):
  match r b:
    case L.Rest{_, _} True{}:
      h
    case L.Rest{_, _} False{}:
      h

def rest(b: Bool, +v: L.Who, +l: L.Link, +i: Bool, h: Lk.Looks(v, l)) -> Lk.Looks(v, Rest.link(L.Link.rest(b, l, i))):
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

def end(x: L.Said, r: L.Rest, +v: L.Who, h: Lk.Looks(v, Rest.link(r))) -> Lk.Looks(v, Out.link(L.Said.end(x, r))):
  match x r:
    case L.Said{_, _} L.Rest{+l, _}:
      Mn.by(v, l, L.Link.ask_said(l), h, Mn.said.same(l, v))

def out.line(+v: L.Who, x: L.Line, +i: Bool, h: In(v, x)) -> Lk.Looks(v, Out.link(L.Line.out(x, i))):
  match x:
    case L.Line{+l, +rev, _, _}:
      +b = {Bool.not(L.News.is_some(L.Side.news(L.Link.side(l, L.Who.out{})))) : Bool}
      +r = {L.Link.rest(L.Link.main(l), l, i) : L.Rest}
      end(L.Puts.tell(rev, L.Said{Nil{}, Nil{}}), L.Rest.all(r, b), v, rest.all(r, b, v, rest(L.Link.main(l), v, l, i, h)))

# LAW
def out_of(+v: L.Who, +l: L.Link, +i: Bool, h: Lk.Looks(v, l)) -> Lk.Looks(v, Out.link(L.Link.out_of(l, i))):
  +x = {L.Line{l, Nil{}, L.Link.cap(l), True{}} : L.Line}
  +y = {L.Line.evict(x, L.Who.out{}) : L.Line}
  out.line(v, L.Link.line(L.Who.out{}, y), i, line(v, L.Who.out{}, y, evict(v, x, L.Who.out{}, h)))
