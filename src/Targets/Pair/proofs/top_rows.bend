# What a row, a launch, a wake and the end of a helper do to the flags
# ====================================================================

import Base
import ../../../Shared/tree.bend as Tr
import ../role.bend as Ro
import ../read.bend as Rd
import ../link.bend as L
import ./top_flags.bend as F

# The commands of a row
# ---------------------

def ln(x: L.Line) -> L.Link:
  L.Line.link(x)

# a command keeps the flags, when there is one
def M(-x: L.Line, m: Maybe<&2, L.Line>) -> Data:
  match m:
    case Some{y}: F.E(ln(x), ln(y))
    case None{}: Unit

def short.if(b: Bool, x: L.Line, -ends: Bool, -f: L.Link -> L.Link, -p: L.Put, go: @+l: L.Link -> F.E(l, f(l))) -> M(x, L.Line.short.if(b, x, ends, f, p)):
  match b x:
    case True{} L.Line{+l, _, _, _}: go(l)
    case False{} _: Unit{}

def short(+x: L.Line, -ends: Bool, -f: L.Link -> L.Link, -p: L.Put, go: @+l: L.Link -> F.E(l, f(l))) -> M(x, L.Line.short(x, ends, f, p)):
  short.if(L.Line.is_empty(x) || Nat.is_le(16n, L.Line.room(x)), x, ends, f, p, go)

def long(c: Maybe<&2, L.Cut>, b: Bool, x: L.Line, -ends: Bool, +w: L.Who, -n: U32, -f: L.Link -> L.Link, -p: U32 -> List<&2, Ro.Slice<L.Body>> -> L.Put, -none: L.Line -> Maybe<&2, L.Line>,
  go: @+l: L.Link -> F.E(l, f(l)), no: M(x, none(x))) -> M(x, L.Line.long(c, b, x, ends, w, n, f, p, none)):
  match c b x:
    case Some{L.Cut{+view, _, _}} _ L.Line{+l, _, _, _}:
      +m: L.Link = L.Link.set(l, w, L.Side.with_view(L.Link.side(l, w), view))
      F.tr(l, m, f(m), F.set(l, w, L.Side.with_view(L.Link.side(l, w), view), F.s.view(L.Link.side(l, w), view)), go(m))
    case None{} True{} _: no
    case None{} False{} _: Unit{}

def block(+x: L.Line, -ends: Bool, +w: L.Who, +n: U32, -f: L.Link -> L.Link, -p: U32 -> List<&2, Ro.Slice<L.Body>> -> L.Put, -none: L.Line -> Maybe<&2, L.Line>,
  go: @+l: L.Link -> F.E(l, f(l)), no: M(x, none(x))) -> M(x, L.Line.block(x, ends, w, n, f, p, none)):
  long(L.Link.cut(L.Line.link(x), w, n, L.Line.room(x)), L.Line.is_empty(x), x, ends, w, n, f, p, none, go, no)

def away(+l: L.Link, w: L.Who, root: Maybe<&2, U32>, +c: U32) -> F.E(l, L.Link.away(l, w, root, c)):
  match w root:
    case L.Who.out{} Some{+r}: F.edit(l, r, (+x) => L.Call.with_away(x, L.Marks.add(L.Call.away(x), c)))
    case L.Who.out{} None{}: {==}
    case L.Who.one{} _: {==}
    case L.Who.two{} _: {==}

def submitted(+l: L.Link, +w: L.Who, +c: U32, +y: L.Call) -> F.E(l, L.Link.away(L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{w})), w, L.Call.root(y), c)):
  +m: L.Link = L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{w}))
  F.tr(l, m, L.Link.away(m, w, L.Call.root(y), c), F.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{w})), away(m, w, L.Call.root(y), c))

def freed(+l: L.Link, +c: U32) -> F.E(l, L.Link.no(L.Link.free(l, c), c)):
  F.tr(l, L.Link.free(l, c), L.Link.no(L.Link.free(l, c), c), F.free(l, c), F.answer(L.Link.free(l, c), c, L.Answer.local{}))

def over(+l: L.Link, +c: U32) -> F.E(l, L.Link.tidy(L.Link.over(l, c), c)):
  F.tr(l, L.Link.over(l, c), L.Link.tidy(L.Link.over(l, c), c), F.over(l, c), F.tidy(L.Link.over(l, c), c))

def with_link(x: L.Line, -l: L.Link, -m: L.Link, e: F.E(l, m), h: {ln(x) == l : L.Link}) -> M(x, Some{L.Line.with_link(x, m)}):
  match x:
    case L.Line{_, _, _, _}: %Equal.sym(L.Link, ln(x), l, h) : F.E(_, m)
      e

def submit(b: Bool, +x: L.Line, +w: L.Who, +c: U32, +y: L.Call) -> M(x, L.Line.submit(b, x, w, c, y)):
  match b:
    case False{}: {==}
    case True{}:
      block(x, True{}, w, L.Call.node(y), l => L.Link.away(L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{w})), w, L.Call.root(y), c),
        cell => ss => L.Put.call{L.Root.ticket(L.Call.root(y), L.Line.link(x)), c, cell, ss}, z => Some{L.Line.with_link(z, L.Link.no(L.Link.free(L.Line.link(x), c), c))},
        +l => submitted(l, w, c, y), with_link(x, ln(x), L.Link.no(L.Link.free(ln(x), c), c), freed(ln(x), c), {==}))

def cancel(b: Bool, +x: L.Line, +c: U32) -> M(x, L.Line.cancel(b, x, c)):
  match b:
    case False{}: {==}
    case True{}: short(x, False{}, l => L.Link.tidy(L.Link.over(l, c), c), L.Put.stop{c}, +l => over(l, c))

def answer(b: Bool, a: L.Answer, +x: L.Line, +ends: Bool, +w: L.Who, +c: U32, +t: U32) -> M(x, L.Line.answer(b, a, x, ends, w, c, t)):
  match b a:
    case False{} _: {==}
    case True{} L.Answer.none{}: {==}
    case True{} L.Answer.local{}: short(x, ends, l => L.Link.close(l, c), L.Put.local{t}, +l => F.close(l, c))
    case True{} L.Answer.value{+n}:
      block(x, ends, w, n, l => L.Link.close(l, c), cell => ss => L.Put.value{t, cell, ss}, z => L.Line.short(z, ends, l => L.Link.close(l, c), L.Put.local{t}),
        +l => F.close(l, c), short(x, ends, l => L.Link.close(l, c), L.Put.local{t}, +l => F.close(l, c)))

def one.of(d: L.What, +w: L.Who, +x: L.Line, +c: U32, +y: L.Call) -> M(x, L.Line.one.of(d, w, x, c, y)):
  match d:
    case L.What.submit{}: submit(L.Runs.is_new(L.Call.runs(y), w), x, w, c, y)
    case L.What.cancel{}: cancel(L.Runs.is_stop(L.Call.runs(y), w), x, c)
    case L.What.answer{}: answer(L.Call.is_open(y) && L.Who.is_same(L.Call.from(y), w), L.Call.answer(y), x, L.Side.ends(L.Link.side(L.Line.link(x), w), c), w, c, L.Call.t(y))

def one(d: L.What, +w: L.Who, +x: L.Line, +c: U32) -> M(x, L.Line.one(d, w, x, c)):
  one.of(d, w, x, c, L.Link.call(L.Line.link(x), c))

# The queues
# ----------

def Went.l(g: L.Went) -> L.Line:
  match g:
    case L.Went{x, _}: x

def Taken.l(g: L.Taken) -> L.Line:
  match g:
    case L.Taken{x, _}: x

# the flags of a line
def N(-x: L.Line, -y: L.Line) -> Data:
  F.E(ln(x), ln(y))

def n.tr(-x: L.Line, -y: L.Line, -z: L.Line, a: N(x, y), b: N(y, z)) -> N(x, z):
  F.tr(ln(x), ln(y), ln(z), a, b)

def went.next(y: Maybe<&2, L.Line>, -x: L.Line, -all: L.Us(), -more: L.Line -> L.Went, h: M(x, y), go: @+z: L.Line -> N(z, Went.l(more(z)))) -> N(x, Went.l(L.Went.next(y, x, all, more))):
  match y:
    case Some{+z}: n.tr(x, z, Went.l(more(z)), h, go(z))
    case None{}: {==}

def go(cs: L.Us(), +d: L.What, +w: L.Who, +x: L.Line) -> N(x, Went.l(L.Line.go(cs, d, w, x))):
  match cs:
    case Nil{}: {==}
    case Con{+c, +rest}: went.next(L.Line.one(d, w, x, c), x, Con{c, rest}, y => L.Line.go(rest, d, w, y), one(d, w, x, c), +y => go(rest, d, w, y))

def went.done(g: L.Went) -> N(Went.l(g), Taken.l(L.Went.done(g))):
  match g:
    case L.Went{_, _}: {==}

def went.late(g: L.Went, +late: L.Us(), +d: L.What, +w: L.Who) -> N(Went.l(g), Taken.l(L.Went.late(g, late, d, w))):
  match g:
    case L.Went{+x, Nil{}}: n.tr(x, Went.l(L.Line.go(List.reverse(&2, U32, late), d, w, x)), Taken.l(L.Went.done(L.Line.go(List.reverse(&2, U32, late), d, w, x))), go(List.reverse(&2, U32, late), d, w, x), went.done(L.Line.go(List.reverse(&2, U32, late), d, w, x)))
    case L.Went{_, Con{_, _}}: {==}

def queue(q: L.Queue, +x: L.Line, +d: L.What, +w: L.Who) -> N(x, Taken.l(L.Line.queue(q, x, d, w))):
  match q:
    case L.Queue{+todo, +late}: n.tr(x, Went.l(L.Line.go(todo, d, w, x)), Taken.l(L.Went.late(L.Line.go(todo, d, w, x), late, d, w)), go(todo, d, w, x), went.late(L.Line.go(todo, d, w, x), late, d, w))

def queue.if(b: Bool, +q: L.Queue, +x: L.Line, +d: L.What, +w: L.Who) -> N(x, Taken.l(L.Line.queue.if(b, q, x, d, w))):
  match b:
    case True{}: queue(q, x, d, w)
    case False{}: {==}

def keep(x: L.Line, +w: L.Who, -n: L.News) -> N(x, L.Line.keep(x, w, n)):
  match x:
    case L.Line{+l, _, _, _}: F.set(l, w, L.Side.with_news(L.Link.side(l, w), L.News.join(n, L.Side.news(L.Link.side(l, w)))), F.s.news(L.Link.side(l, w), L.News.join(n, L.Side.news(L.Link.side(l, w)))))

def cancels(t: L.Taken, +w: L.Who, +a: L.Queue, +s: L.Queue) -> N(Taken.l(t), L.Taken.cancels(t, w, a, s)):
  match t:
    case L.Taken{+x, +c}: keep(x, w, L.News{a, s, c})

def answers(t: L.Taken, +w: L.Who, +s: L.Queue, +c: L.Queue) -> N(Taken.l(t), L.Taken.answers(t, w, s, c)):
  match t:
    case L.Taken{+x, +a}:
      +u: L.Taken = L.Line.queue.if(L.Line.is_over(x), c, x, L.What.cancel{}, w)
      n.tr(x, Taken.l(u), L.Taken.cancels(u, w, a, s), queue.if(L.Line.is_over(x), c, x, L.What.cancel{}, w), cancels(u, w, a, s))

def submits(t: L.Taken, +w: L.Who, +a: L.Queue, +c: L.Queue) -> N(Taken.l(t), L.Taken.submits(t, w, a, c)):
  match t:
    case L.Taken{+x, +s}:
      +b: Bool = L.Line.is_over(x) || L.Wait.is_any(L.Side.wait(L.Link.side(L.Line.link(x), w)))
      +u: L.Taken = L.Line.queue.if(b, a, x, L.What.answer{}, w)
      n.tr(x, Taken.l(u), L.Taken.answers(u, w, s, c), queue.if(b, a, x, L.What.answer{}, w), answers(u, w, s, c))

def first(g: L.Went, +w: L.Who, n: L.News) -> N(Went.l(g), L.Went.first(g, w, n)):
  match g n:
    case L.Went{+x, Nil{}} L.News{+a, +s, +c}:
      +u: L.Taken = L.Line.queue(s, x, L.What.submit{}, w)
      n.tr(x, Taken.l(u), L.Taken.submits(u, w, a, c), queue(s, x, L.What.submit{}, w), submits(u, w, a, c))
    case L.Went{+x, Con{_, _}} +all: keep(x, w, all)

def gone_too(l: L.Link, -ns: L.Us()) -> F.E(l, L.Link.gone_too(l, ns)):
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}: {==}

def user(x: L.Line, s: Maybe<&2, Ro.Say<L.Body>>) -> N(x, L.Line.user(x, s)):
  match x s:
    case L.Line{l, _, _, _} Some{u}: gone_too(l, L.Say.body(u))
    case L.Line{_, _, _, _} None{}: {==}

def line.with(x: L.Line, -m: L.Link) -> {ln(L.Line.with_link(x, m)) == m : L.Link}:
  match x:
    case L.Line{_, _, _, _}: {==}

# LEMMA
def line(+w: L.Who, +x: L.Line) -> N(x, L.Link.line(w, x)):
  +l: L.Link = L.Line.link(x)
  +s: L.Side = L.Link.side(l, w)
  +m: L.Link = L.Link.set(l, w, L.Side.unheard(s))
  +y: L.Line = L.Line.with_link(x, m)
  +z: L.Line = L.Line.user(y, L.Side.user(s))
  +g: L.Went = L.Line.go(L.Side.first(s), L.What.answer{}, w, z)
  +a: N(x, y) = (%Equal.sym(L.Link, ln(y), m, line.with(x, m)) : F.E(l, _); F.set(l, w, L.Side.unheard(s), F.s.unheard(s)))
  n.tr(x, y, L.Link.line(w, x), a, n.tr(y, z, L.Link.line(w, x), user(y, L.Side.user(s)), n.tr(z, Went.l(g), L.Link.line(w, x), go(L.Side.first(s), L.What.answer{}, w, z), first(g, w, L.Side.news(s)))))

# The cells that a side gives up
# ------------------------------

def Ev.l(x: L.Evicted) -> L.Link:
  match x:
    case L.Evicted{l, _, _, _, _}: l

def ev.add(cell: Maybe<&2, U32>, b: Bool, x: L.Evicted, +w: L.Who, +n: U32) -> F.E(Ev.l(x), Ev.l(L.Evicted.add(cell, b, x, w, n))):
  match cell b x:
    case None{} _ _: {==}
    case Some{_} False{} L.Evicted{_, _, _, _, _}: {==}
    case Some{+k} True{} L.Evicted{+l, +view, _, _, _}:
      +v: L.View = L.View.drop(view, L.Who.is_same(w, L.Who.out{}), n, k)
      +m: L.Link = L.Link.set(l, w, L.Side.with_view(L.Link.side(l, w), v))
      F.tr(l, m, L.Link.unheld(m, n), F.set(l, w, L.Side.with_view(L.Link.side(l, w), v), F.s.view(L.Link.side(l, w), v)), F.unheld(m, n))

def ev.all(ns: L.Us(), +w: L.Who, +x: L.Evicted) -> F.E(Ev.l(x), Ev.l(L.Evicted.all(ns, w, x))):
  match ns:
    case Nil{}: {==}
    case Con{+n, +rest}:
      +y: L.Evicted = L.Evicted.add(L.View.of(L.Evicted.view(x), n), Nat.is_le(5n, L.Evicted.room(x)), x, w, n)
      F.tr(Ev.l(x), Ev.l(y), Ev.l(L.Evicted.all(rest, w, y)), ev.add(L.View.of(L.Evicted.view(x), n), Nat.is_le(5n, L.Evicted.room(x)), x, w, n), ev.all(rest, w, y))

def ev.line(x: L.Evicted, +w: L.Who, -rev: List<&2, L.Put>, -room: Nat, -b: Bool) -> F.E(Ev.l(x), ln(L.Evicted.line(x, w, rev, room, b))):
  match x:
    case L.Evicted{+l, _, _, _, +left}: F.set(l, w, L.Side.with_drops(L.Link.side(l, w), left), F.s.drops(L.Link.side(l, w), left))

# LEMMA
def evict(x: L.Line, +w: L.Who) -> N(x, L.Line.evict(x, w)):
  match x:
    case L.Line{+l, +rev, +room, +b}:
      +s: L.Side = L.Link.side(l, w)
      +m: L.Link = L.Link.set(l, w, L.Side.with_drops(s, Nil{}))
      +e: L.Evicted = L.Evicted{m, L.Side.view(s), Nil{}, L.Link.cap(l), Nil{}}
      +g: L.Evicted = L.Evicted.all(L.Side.drops(s), w, e)
      F.tr(l, m, ln(L.Evicted.line(g, w, rev, room, b)), F.set(l, w, L.Side.with_drops(s, Nil{}), F.s.drops(s, Nil{})), F.tr(m, Ev.l(g), ln(L.Evicted.line(g, w, rev, room, b)), ev.all(L.Side.drops(s), w, e), ev.line(g, w, rev, room, b)))
