# The tally of a whole row, with the bodies in the heap
# =====================================================
#
# Written from tally_row.bend: the same proof for Th.Body.there, which says that a body is in the heap with its size.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./every.bend as Ev
import ./sizes.bend as Sz
import ./there.bend as Th
import ./turns.bend as Tu
import ./lessens.bend as Le0
import ./there_tally.bend as Ta

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# The blocks have their bytes
# ---------------------------

def Still.shapes(s: Le0.Still) -> L.Dict(L.Shape):
  match s:
    case Le0.Still{x, _, _, _}:
      x

def Start.still(b: Ta.Start) -> Le0.Still:
  match b:
    case Ta.Start{s, _, _, _}:
      s

def Fine(-h: Sz.Heap(), -b: Ta.Start) -> Data:
  Ev.Every(n => Th.Shape.there(h, n, Tr.Tree.get(~L.Shape, Still.shapes(Start.still(b)), n)))

def tally.still(b: Ta.Start, x: L.Line, -h: Sz.Heap(), a: Ta.Tally(h, b, x)) -> {Start.still(b) == Le0.still(L.Line.link(x)) : Le0.Still}:
  match b x a:
    case Ta.Start{+s, _, _, _} L.Line{+l, _, _, _} Tuple{e, _}:
      Equal.sym(Le0.Still, Le0.still(l), s, e)

def fit(+b: Ta.Start, +x: L.Line, -h: Sz.Heap(), a: Ta.Tally(h, b, x), f: Fine(h, b)) -> Th.Shapes.there(h, L.Line.link(x)):
  %tally.still(b, x, h, a) : Ev.Every(n => Th.Shape.there(h, n, Tr.Tree.get(~L.Shape, Still.shapes(_), n)))
  f

# LAW: a command with blocks
def block(+s: Ta.Start, +x: L.Line, -ends: Bool, +w: L.Who, +n: U32, f: L.Link -> L.Link, +p: Ta.Long, none: L.Line -> Maybe<&2, L.Line>, -h: Sz.Heap(), +a: Ta.Tally(h, s, x), e: Fine(h, s),
  g: @+v: L.View -> Le0.Spent(Ta.viewed(L.Line.link(x), w, v), f(Ta.viewed(L.Line.link(x), w, v))), i: Ta.Tallies(h, s, none(x))) ->
  Ta.Tallies(h, s, L.Line.block(x, ends, w, n, f, cell => ss => Ta.Long.put(p, cell, ss), none)):
  Ta.long(s, L.Link.cut(L.Line.link(x), w, n, L.Line.room(x)), L.Line.is_empty(x), x, ends, w, n, f, p, none, h, a, Ta.cut(L.Line.link(x), w, n, L.Line.room(x), h, fit(s, x, h, a, e)), g, i)

# One entry of a queue
# --------------------

# the same calls with other blocks
def viewed.call(+l: L.Link, +w: L.Who, -v: L.View, +c: U32) -> {L.Link.call(l, c) == L.Link.call(Ta.viewed(l, w, v), c) : L.Call}:
  %Le0.set.calls(l, w, L.Side.with_view(L.Link.side(l, w), v)) : {L.Link.call(l, c) == Maybe.default(&2, L.Call, Tr.Tree.get(~L.Call, _, c), L.Call.none()) : L.Call}
  {==}

def gone(+l: L.Link, +c: U32) -> Le0.Down(l, L.Link.no(L.Link.free(l, c), c)):
  Le0.then(l, L.Link.free(l, c), L.Link.no(L.Link.free(l, c), c), Le0.free(l, c), Le0.answer(L.Link.free(l, c), c))

def given(+l: L.Link, +w: L.Who, +c: U32, +root: Maybe<&2, U32>, h: So(L.Runs.is_new(L.Call.runs(L.Link.call(l, c)), w))) -> Le0.Spent(l, L.Link.away(L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{w})), w, root, c)):
  +m = {L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{w})) : L.Link}
  Le0.spent.then(l, m, L.Link.away(m, w, root, c), Le0.sent(l, w, c, h), Le0.away(w, root, m, c))

def submit(+s: Ta.Start, b: Bool, +x: L.Line, +w: L.Who, +c: U32, +y: L.Call, -h: Sz.Heap(), +a: Ta.Tally(h, s, x), e: Fine(h, s), +hy: {y == L.Link.call(L.Line.link(x), c) : L.Call}, +hb: {L.Runs.is_new(L.Call.runs(y), w) == b : Bool}) -> Ta.Tallies(h, s, L.Line.submit(b, x, w, c, y)):
  match b:
    case False{}:
      a
    case True{}:
      block(s, x, True{}, w, L.Call.node(y), l => L.Link.away(L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{w})), w, L.Call.root(y), c), Ta.Long.call{L.Root.ticket(L.Call.root(y), L.Line.link(x)), c},
        z => Some{L.Line.with_link(z, L.Link.no(L.Link.free(L.Line.link(x), c), c))}, h, a, e,
        +v => given(Ta.viewed(L.Line.link(x), w, v), w, c, L.Call.root(y), (%viewed.call(L.Line.link(x), w, v, c) : So(L.Runs.is_new(L.Call.runs(_), w)); %hy : So(L.Runs.is_new(L.Call.runs(_), w)); hb)),
        Ta.link(s, x, L.Link.no(L.Link.free(L.Line.link(x), c), c), h, a, gone(L.Line.link(x), c)))

def stop.some(r: L.Runs, -w: L.Who, h: So(L.Runs.is_stop(r, w))) -> {L.Runs.is_none(r) == False{} : Bool}:
  match r:
    case L.Runs.stop{_}:
      {==}
    case L.Runs.new{_}:
      {==}
    case L.Runs.at{_}:
      {==}
    case L.Runs.none{}:
      K.ff({True{} == False{} : Bool}, h)

def cancel(+s: Ta.Start, b: Bool, +x: L.Line, +c: U32, +y: L.Call, -w: L.Who, -h: Sz.Heap(), +a: Ta.Tally(h, s, x), +hy: {y == L.Link.call(L.Line.link(x), c) : L.Call}, +hb: {L.Runs.is_stop(L.Call.runs(y), w) == b : Bool}) -> Ta.Tallies(h, s, L.Line.cancel(b, x, c)):
  match b:
    case False{}:
      a
    case True{}:
      +l = {L.Line.link(x) : L.Link}
      Ta.short(s, x, False{}, z => L.Link.tidy(L.Link.over(z, c), c), Ta.Short.stop{c}, h, a,
        Le0.spent.then(l, L.Link.over(l, c), L.Link.tidy(L.Link.over(l, c), c), Le0.over.spent(l, c, (%hy : {L.Runs.is_none(L.Call.runs(_)) == False{} : Bool}; stop.some(L.Call.runs(y), w, hb))), Le0.tidy(L.Link.over(l, c), c)))

def answer(+s: Ta.Start, b: Bool, r: L.Answer, +x: L.Line, +ends: Bool, +w: L.Who, +c: U32, +t: U32, -h: Sz.Heap(), +a: Ta.Tally(h, s, x), e: Fine(h, s), +ho: So(Tt.so(b, L.Call.is_open(L.Link.call(L.Line.link(x), c))))) -> Ta.Tallies(h, s, L.Line.answer(b, r, x, ends, w, c, t)):
  match b r:
    case False{} _:
      a
    case True{} L.Answer.none{}:
      a
    case True{} L.Answer.local{}:
      Ta.short(s, x, ends, l => L.Link.close(l, c), Ta.Short.local{t}, h, a, Le0.close.spent(L.Line.link(x), c, ho))
    case True{} L.Answer.value{+n}:
      block(s, x, ends, w, n, l => L.Link.close(l, c), Ta.Long.value{t}, z => L.Line.short(z, ends, l => L.Link.close(l, c), L.Put.local{t}), h, a, e,
        +v => Le0.close.spent(Ta.viewed(L.Line.link(x), w, v), c, (%viewed.call(L.Line.link(x), w, v, c) : So(L.Call.is_open(_)); ho)),
        Ta.short(s, x, ends, l => L.Link.close(l, c), Ta.Short.local{t}, h, a, Le0.close.spent(L.Line.link(x), c, ho)))

def so.and(a: Bool, b: Bool) -> So(Tt.so(a && b, a)):
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def one.of(+s: Ta.Start, d: L.What, +w: L.Who, +x: L.Line, +c: U32, +y: L.Call, -h: Sz.Heap(), +a: Ta.Tally(h, s, x), +e: Fine(h, s), +hy: {y == L.Link.call(L.Line.link(x), c) : L.Call}) -> Ta.Tallies(h, s, L.Line.one.of(d, w, x, c, y)):
  match d:
    case L.What.submit{}:
      submit(s, L.Runs.is_new(L.Call.runs(y), w), x, w, c, y, h, a, e, hy, {==})
    case L.What.cancel{}:
      cancel(s, L.Runs.is_stop(L.Call.runs(y), w), x, c, y, w, h, a, hy, {==})
    case L.What.answer{}:
      answer(s, L.Call.is_open(y) && L.Who.is_same(L.Call.from(y), w), L.Call.answer(y), x, L.Side.ends(L.Link.side(L.Line.link(x), w), c), w, c, L.Call.t(y), h, a, e,
        (%hy : So(Tt.so(L.Call.is_open(y) && L.Who.is_same(L.Call.from(y), w), L.Call.is_open(_))); so.and(L.Call.is_open(y), L.Who.is_same(L.Call.from(y), w))))

def one(+s: Ta.Start, +d: L.What, +w: L.Who, +x: L.Line, +c: U32, -h: Sz.Heap(), a: Ta.Tally(h, s, x), e: Fine(h, s)) -> Ta.Tallies(h, s, L.Line.one(d, w, x, c)):
  one.of(s, d, w, x, c, L.Link.call(L.Line.link(x), c), h, a, e, {==})

# The queues
# ----------

def Went.ok(-h: Sz.Heap(), +s: Ta.Start, g: L.Went) -> Data:
  match g:
    case L.Went{x, _}:
      Ta.Tally(h, s, x)

def Taken.ok(-h: Sz.Heap(), +s: Ta.Start, t: L.Taken) -> Data:
  match t:
    case L.Taken{x, _}:
      Ta.Tally(h, s, x)

def next(+s: Ta.Start, m: Maybe<&2, L.Line>, -x: L.Line, -all: L.Us(), -more: L.Line -> L.Went, -h: Sz.Heap(), a: Ta.Tally(h, s, x), b: Ta.Tallies(h, s, m), ih: @+z: L.Line -> Ta.Tally(h, s, z) -> Went.ok(h, s, more(z))) -> Went.ok(h, s, L.Went.next(m, x, all, more)):
  match m:
    case Some{+z}:
      ih(z)(b)
    case None{}:
      a

def go(+s: Ta.Start, cs: L.Us(), +d: L.What, +w: L.Who, +x: L.Line, -h: Sz.Heap(), +a: Ta.Tally(h, s, x), +e: Fine(h, s)) -> Went.ok(h, s, L.Line.go(cs, d, w, x)):
  match cs:
    case Nil{}:
      a
    case Con{+c, +rest}:
      next(s, L.Line.one(d, w, x, c), x, Con{c, rest}, y => L.Line.go(rest, d, w, y), h, a, one(s, d, w, x, c, h, a, e), +z => b => go(s, rest, d, w, z, h, b, e))

def done(+s: Ta.Start, g: L.Went, -h: Sz.Heap(), a: Went.ok(h, s, g)) -> Taken.ok(h, s, L.Went.done(g)):
  match g:
    case L.Went{_, _}:
      a

def late(+s: Ta.Start, g: L.Went, +q: L.Us(), +d: L.What, +w: L.Who, -h: Sz.Heap(), a: Went.ok(h, s, g), e: Fine(h, s)) -> Taken.ok(h, s, L.Went.late(g, q, d, w)):
  match g:
    case L.Went{+x, Nil{}}:
      done(s, L.Line.go(List.reverse(&2, U32, q), d, w, x), h, go(s, List.reverse(&2, U32, q), d, w, x, h, a, e))
    case L.Went{_, Con{_, _}}:
      a

def queue(+s: Ta.Start, q: L.Queue, +x: L.Line, +d: L.What, +w: L.Who, -h: Sz.Heap(), a: Ta.Tally(h, s, x), +e: Fine(h, s)) -> Taken.ok(h, s, L.Line.queue(q, x, d, w)):
  match q:
    case L.Queue{+todo, +more}:
      late(s, L.Line.go(todo, d, w, x), more, d, w, h, go(s, todo, d, w, x, h, a, e), e)

def queue.if(+s: Ta.Start, can: Bool, +q: L.Queue, +x: L.Line, +d: L.What, +w: L.Who, -h: Sz.Heap(), a: Ta.Tally(h, s, x), e: Fine(h, s)) -> Taken.ok(h, s, L.Line.queue.if(can, q, x, d, w)):
  match can:
    case True{}:
      queue(s, q, x, d, w, h, a, e)
    case False{}:
      a

def keep(+s: Ta.Start, x: L.Line, +w: L.Who, +n: L.News, -h: Sz.Heap(), a: Ta.Tally(h, s, x)) -> Ta.Tally(h, s, L.Line.keep(x, w, n)):
  match x:
    case L.Line{+l, +rev, +room, +o}:
      +t = L.Link.side(l, w)
      +ns = {L.News.join(n, L.Side.news(t)) : L.News}
      Ta.link(s, L.Line{l, rev, room, o}, L.Link.set(l, w, L.Side.with_news(t, ns)), h, a, Le0.set(l, w, L.Side.with_news(t, ns), Le0.news(t, ns)))

def cancels(+s: Ta.Start, t: L.Taken, +w: L.Who, +a: L.Queue, +q: L.Queue, -h: Sz.Heap(), i: Taken.ok(h, s, t)) -> Ta.Tally(h, s, L.Taken.cancels(t, w, a, q)):
  match t:
    case L.Taken{+x, +c}:
      keep(s, x, w, L.News{a, q, c}, h, i)

def answers(+s: Ta.Start, t: L.Taken, +w: L.Who, +q: L.Queue, +c: L.Queue, -h: Sz.Heap(), i: Taken.ok(h, s, t), e: Fine(h, s)) -> Ta.Tally(h, s, L.Taken.answers(t, w, q, c)):
  match t:
    case L.Taken{+x, +a}:
      cancels(s, L.Line.queue.if(L.Line.is_over(x), c, x, L.What.cancel{}, w), w, a, q, h, queue.if(s, L.Line.is_over(x), c, x, L.What.cancel{}, w, h, i, e))

def submits(+s: Ta.Start, t: L.Taken, +w: L.Who, +a: L.Queue, +c: L.Queue, -h: Sz.Heap(), i: Taken.ok(h, s, t), +e: Fine(h, s)) -> Ta.Tally(h, s, L.Taken.submits(t, w, a, c)):
  match t:
    case L.Taken{+x, +q}:
      +b = {L.Line.is_over(x) || L.Wait.is_any(L.Side.wait(L.Link.side(L.Line.link(x), w))) : Bool}
      answers(s, L.Line.queue.if(b, a, x, L.What.answer{}, w), w, q, c, h, queue.if(s, b, a, x, L.What.answer{}, w, h, i, e), e)

def first(+s: Ta.Start, g: L.Went, +w: L.Who, n: L.News, -h: Sz.Heap(), i: Went.ok(h, s, g), +e: Fine(h, s)) -> Ta.Tally(h, s, L.Went.first(g, w, n)):
  match g n:
    case L.Went{+x, Nil{}} L.News{+a, +q, +c}:
      submits(s, L.Line.queue(q, x, L.What.submit{}, w), w, a, c, h, queue(s, q, x, L.What.submit{}, w, h, i, e), e)
    case L.Went{+x, Con{_, _}} +all:
      keep(s, x, w, all, h, i)

# LAW: all that a side hears. x: the row with the word of the user in it
def line(+s: Ta.Start, +w: L.Who, +x: L.Line, -h: Sz.Heap(), e: Fine(h, s),
  a: Ta.Tally(h, s, L.Line.user(L.Line.with_link(x, L.Link.set(L.Line.link(x), w, L.Side.unheard(L.Link.side(L.Line.link(x), w)))), L.Side.user(L.Link.side(L.Line.link(x), w))))) -> Ta.Tally(h, s, L.Link.line(w, x)):
  +t = L.Link.side(L.Line.link(x), w)
  +y = {L.Line.user(L.Line.with_link(x, L.Link.set(L.Line.link(x), w, L.Side.unheard(t))), L.Side.user(t)) : L.Line}
  +f = {e : Fine(h, s)}
  first(s, L.Line.go(L.Side.first(t), L.What.answer{}, w, y), w, L.Side.news(t), h, go(s, L.Side.first(t), L.What.answer{}, w, y, h, a, f), f)
