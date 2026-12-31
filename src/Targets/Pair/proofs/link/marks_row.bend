# The marks while a row is made, and in the other steps of the pair
# ================================================================

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./atoms.bend as At
import ./keys.bend as Ks
import ./marks.bend as Ma
import ./marks_ops.bend as Mo
import ./marks_end.bend as Me
import ./marks_new.bend as Mn

def In(+v: L.Who, +x: L.Line) -> Data:
  Ma.Marks(v, L.Line.link(x))

def LineIn(+v: L.Who, m: Maybe<&2, L.Line>) -> Data:
  match m:
    case Some{+z}:
      In(v, z)
    case None{}:
      Unit

# One command
# -----------

def with(+v: L.Who, x: L.Line, -m: L.Link, h: Ma.Marks(v, m)) -> In(v, L.Line.with_link(x, m)):
  match x:
    case L.Line{_, _, _, _}:
      h

def short(+v: L.Who, b: Bool, x: L.Line, -ends: Bool, -f: L.Link -> L.Link, -p: L.Put, h: Ma.Marks(v, f(L.Line.link(x)))) -> LineIn(v, L.Line.short.if(b, x, ends, f, p)):
  match b x:
    case True{} L.Line{_, _, _, _}:
      h
    case False{} L.Line{_, _, _, _}:
      Unit{}

def viewed(+l: L.Link, +w: L.Who, +u: L.View) -> L.Link:
  L.Link.set(l, w, L.Side.with_view(L.Link.side(l, w), u))

def long(+v: L.Who, c: Maybe<&2, L.Cut>, b: Bool, x: L.Line, -ends: Bool, -w: L.Who, -n: U32, -f: L.Link -> L.Link, -p: U32 -> List<&2, Ro.Slice<L.Body>> -> L.Put, -none: L.Line -> Maybe<&2, L.Line>, h: @+u: L.View -> Ma.Marks(v, f(viewed(L.Line.link(x), w, u))), i: LineIn(v, none(x))) -> LineIn(v, L.Line.long(c, b, x, ends, w, n, f, p, none)):
  match c b x:
    case Some{L.Cut{+u, _, _}} _ L.Line{_, _, _, _}:
      h(u)
    case None{} True{} L.Line{_, _, _, _}:
      i
    case None{} False{} L.Line{_, _, _, _}:
      Unit{}

def view(+v: L.Who, +l: L.Link, +w: L.Who, +u: L.View, h: Ma.Marks(v, l)) -> Ma.Marks(v, viewed(l, w, u)):
  Mn.set(v, l, w, L.Side.with_view(L.Link.side(l, w), u), h, Mo.view.near(L.Link.side(l, w), u))

def edit(+v: L.Who, +l: L.Link, +c: U32, +y: L.Call, h: Ma.Marks(v, l), e: {Ma.live(v, L.Link.call(l, c)) == Ma.live(v, y) : Bool}) -> Ma.Marks(v, L.Link.edit.if(L.Dict.has(~L.Call, L.Link.calls(l), c), l, c, y)):
  Mo.right(v, l, L.Link.edit.if(L.Dict.has(~L.Call, L.Link.calls(l), c), l, c, y), Mo.edit.if(L.Dict.has(~L.Call, L.Link.calls(l), c), v, l, c, y, h, e))

def away(w: L.Who, root: Maybe<&2, U32>, +v: L.Who, +l: L.Link, +c: U32, h: Ma.Marks(v, l)) -> Ma.Marks(v, L.Link.away(l, w, root, c)):
  match w root:
    case L.Who.out{} Some{+r}:
      +x = L.Link.call(l, r)
      +t = {L.Marks.add(L.Call.away(x), c) : L.Marks()}
      edit(v, l, r, L.Call.with_away(x, t), h, Mo.away.live(x, t, v))
    case L.Who.out{} None{}:
      h
    case L.Who.one{} _:
      h
    case L.Who.two{} _:
      h

def gone(+v: L.Who, +l: L.Link, +c: U32, h: Ma.Marks(v, l)) -> Ma.Marks(v, L.Link.no(L.Link.free(l, c), c)):
  Me.answer(v, L.Link.free(l, c), c, L.Answer.local{}, Mo.right(v, l, L.Link.free(l, c), Me.free(v, l, c, h)))

def sent(+v: L.Who, +l: L.Link, +w: L.Who, +root: Maybe<&2, U32>, +c: U32, h: Ma.Marks(v, l)) -> Ma.Marks(v, L.Link.away(L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{w})), w, root, c)):
  +x = L.Link.call(l, c)
  away(w, root, v, L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{w})), c, edit(v, l, c, L.Call.with_runs(x, L.Runs.at{w}), h, Mo.runs.live(x, L.Runs.at{w}, v)))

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
      with.In(v, L.Line{l, rev, room, o}, L.Link.set(l, w, L.Side.with_news(s, ns)), Le0.set(l, w, L.Side.with_news(s, ns), Le0.news(s, ns)), h)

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

