# What a row for the outside does with its queues, in the number of outs.bend
# =========================================================================
#
# As goes_out.bend: what the outside has gets less, or all is as it was. x: the row, w is the outside.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./outs.bend as Tu
import ./outs_less.bend as Le0
import ./goes.bend as G

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def out() -> L.Who:
  L.Who.out{}

# t: the number before the row
def moved(+t: Nat, x: L.Line) -> Bool:
  match x:
    case L.Line{l, _, _, _}:
      Nat.is_lt(Tu.of(l), t)

def Moves(+t: Nat, m: Maybe<&2, L.Line>) -> Data:
  match m:
    case Some{z}:
      So(moved(t, z))
    case None{}:
      Unit

# another link of which the outside has not more
def with.moved(+t: Nat, x: L.Line, +m: L.Link, d: Le0.Down(L.Line.link(x), m), h: So(moved(t, x))) -> So(moved(t, L.Line.with_link(x, m))):
  match x d:
    case L.Line{+l, _, _, _} Tuple{_, u}:
      K.le.lt.lt(Tu.of(m), Tu.of(l), t, Tu.total.le(L.Link.calls(m), L.Link.calls(l), u), h)

# One entry
# ---------

# m: the row after an entry of the row x
def Cost(-x: L.Line, m: Maybe<&2, L.Line>) -> Data:
  match m:
    case Some{z}:
      G.Alt<Le0.Spent(L.Line.link(x), L.Line.link(z)), {z == x : L.Line}>
    case None{}:
      Unit

def with.link(x: L.Line, -m: L.Link) -> {m == L.Line.link(L.Line.with_link(x, m)) : L.Link}:
  match x:
    case L.Line{_, _, _, _}:
      {==}

def short(b: Bool, x: L.Line, -ends: Bool, -f: L.Link -> L.Link, -p: L.Put, h: Le0.Spent(L.Line.link(x), f(L.Line.link(x)))) -> Cost(x, L.Line.short.if(b, x, ends, f, p)):
  match b x:
    case True{} L.Line{_, _, _, _}:
      G.Alt.l{h}
    case False{} L.Line{_, _, _, _}:
      Unit{}

def viewed(+l: L.Link, +u: L.View) -> L.Link:
  L.Link.set(l, out(), L.Side.with_view(L.Link.side(l, out()), u))

def long(c: Maybe<&2, L.Cut>, b: Bool, x: L.Line, -ends: Bool, -n: U32, -f: L.Link -> L.Link, -p: U32 -> List<&2, Ro.Slice<L.Body>> -> L.Put, -none: L.Line -> Maybe<&2, L.Line>, h: @+u: L.View -> Le0.Spent(L.Line.link(x), f(viewed(L.Line.link(x), u))), i: Cost(x, none(x))) ->
  Cost(x, L.Line.long(c, b, x, ends, out(), n, f, p, none)):
  match c b x:
    case Some{L.Cut{+u, _, _}} _ L.Line{_, _, _, _}:
      G.Alt.l{h(u)}
    case None{} True{} L.Line{_, _, _, _}:
      i
    case None{} False{} L.Line{_, _, _, _}:
      Unit{}

def view(+l: L.Link, +u: L.View) -> Le0.Down(l, viewed(l, u)):
  Le0.set(l, out(), L.Side.with_view(L.Link.side(l, out()), u), Le0.view(L.Link.side(l, out()), u))

# first less, then not more
def after(+l: L.Link, +k: L.Link, +m: L.Link, a: Le0.Down(l, k), b: Le0.Spent(k, m)) -> Le0.Spent(l, m):
  match a b:
    case Tuple{e, u} Tuple{f, h}:
      Tuple{Equal.trans(Le0.Still, Le0.still(m), Le0.still(k), Le0.still(l), f, e), K.le.trans(1n+Tu.of(m), Tu.of(k), Tu.of(l), h, Tu.total.le(L.Link.calls(k), L.Link.calls(l), u))}

def view.call(+l: L.Link, +u: L.View, +c: U32) -> {L.Link.call(l, c) == L.Link.call(viewed(l, u), c) : L.Call}:
  %Le0.set.calls(l, out(), L.Side.with_view(L.Link.side(l, out()), u)) : {L.Link.call(l, c) == Maybe.default(&2, L.Call, Tu.get(_, c), L.Call.none()) : L.Call}
  {==}

def gone(+l: L.Link, +c: U32) -> L.Link:
  L.Link.no(L.Link.free(l, c), c)

def new.has(+x: L.Call, h: Le0.is.new(x)) -> Le0.Has(x):
  K.le.trans(1n, 2n, Tu.Runs.out(L.Call.runs(x)), {==}, Le0.new.less(x, h))

def gone.spent(+l: L.Link, +c: U32, h: Le0.is.new(L.Link.call(l, c))) -> Le0.Spent(l, gone(l, c)):
  +m = {L.Link.free(l, c) : L.Link}
  Le0.spent.then(l, m, gone(l, c), Le0.freeing(L.Call.runs(L.Link.call(l, c)), l, l, c, L.Link.call(l, c), {==}, Le0.self(l), new.has(L.Link.call(l, c), h), {==}), Le0.answer(m, c))

def sent(+l: L.Link, +u: L.View, +c: U32, +root: Maybe<&2, U32>, h: Le0.is.new(L.Link.call(l, c))) -> Le0.Spent(l, L.Link.away(L.Link.edit(viewed(l, u), c, z => L.Call.with_runs(z, L.Runs.at{out()})), out(), root, c)):
  +k = {viewed(l, u) : L.Link}
  +m = {L.Link.edit(k, c, z => L.Call.with_runs(z, L.Runs.at{L.Who.out{}})) : L.Link}
  after(l, k, L.Link.away(m, out(), root, c), view(l, u), Le0.spent.then(k, m, L.Link.away(m, out(), root, c), Le0.sent(k, c, (%view.call(l, u, c) : Le0.is.new(_); h)), Le0.away(out(), root, m, c)))

def submit(b: Bool, +x: L.Line, +c: U32, +y: L.Call, +hy: {y == L.Link.call(L.Line.link(x), c) : L.Call}, +hb: {L.Runs.is_new(L.Call.runs(y), out()) == b : Bool}) -> Cost(x, L.Line.submit(b, x, out(), c, y)):
  match b:
    case False{}:
      G.Alt.r{{==}}
    case True{}:
      +l = {L.Line.link(x) : L.Link}
      +h = {(%hy : Le0.is.new(_); hb) : Le0.is.new(L.Link.call(l, c))}
      long(L.Link.cut(l, out(), L.Call.node(y), L.Line.room(x)), L.Line.is_empty(x), x, True{}, L.Call.node(y), k => L.Link.away(L.Link.edit(k, c, z => L.Call.with_runs(z, L.Runs.at{out()})), out(), L.Call.root(y), c), cell => ss => L.Put.call{L.Root.ticket(L.Call.root(y), l), c, cell, ss},
        z => Some{L.Line.with_link(z, gone(l, c))}, +u => sent(l, u, c, L.Call.root(y), h), G.Alt.l{(%with.link(x, gone(l, c)) : Le0.Spent(l, _); gone.spent(l, c, h))})

def stop.has(r: L.Runs, h: So(L.Runs.is_stop(r, out()))) -> Tu.Le(1n, Tu.Runs.out(r)):
  match r:
    case L.Runs.stop{L.Who.out{}}:
      {==}
    case L.Runs.stop{L.Who.one{}}:
      h
    case L.Runs.stop{L.Who.two{}}:
      h
    case L.Runs.none{}:
      h
    case L.Runs.at{+v}:
      K.ff(Tu.Le(1n, Tu.Runs.out(L.Runs.at{v})), h)
    case L.Runs.new{+v}:
      K.ff(Tu.Le(1n, Tu.Runs.out(L.Runs.new{v})), h)

def cancel(b: Bool, +x: L.Line, +c: U32, +y: L.Call, +hy: {y == L.Link.call(L.Line.link(x), c) : L.Call}, +hb: {L.Runs.is_stop(L.Call.runs(y), out()) == b : Bool}) -> Cost(x, L.Line.cancel(b, x, c)):
  match b:
    case False{}:
      G.Alt.r{{==}}
    case True{}:
      +l = {L.Line.link(x) : L.Link}
      short(L.Line.is_empty(x) || Nat.is_le(16n, L.Line.room(x)), x, False{}, k => L.Link.tidy(L.Link.over(k, c), c), L.Put.stop{c},
        Le0.spent.then(l, L.Link.over(l, c), L.Link.tidy(L.Link.over(l, c), c), Le0.over.spent(l, c, (%hy : Le0.Has(_); stop.has(L.Call.runs(y), hb))), Le0.tidy(L.Link.over(l, c), c)))

def asks.is(y: L.Call, h: So(L.Call.is_open(y) && L.Who.is_same(L.Call.from(y), out()))) -> So(Tu.Call.asks(y)):
  match y:
    case L.Call{_, _, _, _, _, _, _, _, _, _}:
      h

def closed(+l: L.Link, +c: U32, +y: L.Call, +hy: {y == L.Link.call(l, c) : L.Call}, h: So(Tu.Call.asks(y))) -> Le0.Spent(l, L.Link.close(l, c)):
  Le0.close.spent(l, c, (%hy : So(Tu.Call.asks(_)); h))

def answer(b: Bool, a: L.Answer, +x: L.Line, +ends: Bool, +c: U32, +k: U32, +y: L.Call, +hy: {y == L.Link.call(L.Line.link(x), c) : L.Call}, +hb: {L.Call.is_open(y) && L.Who.is_same(L.Call.from(y), out()) == b : Bool}) -> Cost(x, L.Line.answer(b, a, x, ends, out(), c, k)):
  match b a:
    case False{} _:
      G.Alt.r{{==}}
    case True{} L.Answer.none{}:
      G.Alt.r{{==}}
    case True{} L.Answer.local{}:
      short(L.Line.is_empty(x) || Nat.is_le(16n, L.Line.room(x)), x, ends, l => L.Link.close(l, c), L.Put.local{k}, closed(L.Line.link(x), c, y, hy, asks.is(y, hb)))
    case True{} L.Answer.value{+n}:
      +l = {L.Line.link(x) : L.Link}
      +h = {asks.is(y, hb) : So(Tu.Call.asks(y))}
      long(L.Link.cut(l, out(), n, L.Line.room(x)), L.Line.is_empty(x), x, ends, n, j => L.Link.close(j, c), cell => ss => L.Put.value{k, cell, ss}, z => L.Line.short(z, ends, j => L.Link.close(j, c), L.Put.local{k}),
        +u => after(l, viewed(l, u), L.Link.close(viewed(l, u), c), view(l, u), closed(viewed(l, u), c, y, Equal.trans(L.Call, y, L.Link.call(l, c), L.Link.call(viewed(l, u), c), hy, view.call(l, u, c)), h)),
        short(L.Line.is_empty(x) || Nat.is_le(16n, L.Line.room(x)), x, ends, j => L.Link.close(j, c), L.Put.local{k}, closed(l, c, y, hy, h)))

def one(d: L.What, +x: L.Line, +c: U32, +y: L.Call, +hy: {y == L.Link.call(L.Line.link(x), c) : L.Call}) -> Cost(x, L.Line.one.of(d, out(), x, c, y)):
  match d:
    case L.What.submit{}:
      submit(L.Runs.is_new(L.Call.runs(y), out()), x, c, y, hy, {==})
    case L.What.cancel{}:
      cancel(L.Runs.is_stop(L.Call.runs(y), out()), x, c, y, hy, {==})
    case L.What.answer{}:
      answer(L.Call.is_open(y) && L.Who.is_same(L.Call.from(y), out()), L.Call.answer(y), x, L.Side.ends(L.Link.side(L.Line.link(x), out()), c), c, L.Call.t(y), y, hy, {==})

# An empty row has room for each entry
# ------------------------------------

def Some.is(m: Maybe<&2, L.Line>) -> Data:
  So(Maybe.is_some(&2, L.Line, m))

def fits.short(x: L.Line, -ends: Bool, -f: L.Link -> L.Link, -p: L.Put, e: So(L.Line.is_empty(x))) -> Some.is(L.Line.short.if(L.Line.is_empty(x) || Nat.is_le(16n, L.Line.room(x)), x, ends, f, p)):
  match x:
    case L.Line{_, Nil{}, _, _}:
      {==}
    case L.Line{+l, Con{+q, +r}, +room, +o}:
      K.ff(Some.is(L.Line.short.if(False{} || Nat.is_le(16n, room), L.Line{l, Con{q, r}, room, o}, ends, f, p)), e)

def fits.long(c: Maybe<&2, L.Cut>, b: Bool, x: L.Line, -ends: Bool, -n: U32, -f: L.Link -> L.Link, -p: U32 -> List<&2, Ro.Slice<L.Body>> -> L.Put, -none: L.Line -> Maybe<&2, L.Line>, e: So(b), i: Some.is(none(x))) -> Some.is(L.Line.long(c, b, x, ends, out(), n, f, p, none)):
  match c b x:
    case Some{L.Cut{_, _, _}} _ L.Line{_, _, _, _}:
      {==}
    case None{} True{} L.Line{_, _, _, _}:
      i
    case None{} False{} L.Line{_, _, _, _}:
      e

def fits.submit(b: Bool, +x: L.Line, +c: U32, +y: L.Call, e: So(L.Line.is_empty(x))) -> Some.is(L.Line.submit(b, x, out(), c, y)):
  match b:
    case False{}:
      {==}
    case True{}:
      +l = {L.Line.link(x) : L.Link}
      fits.long(L.Link.cut(l, out(), L.Call.node(y), L.Line.room(x)), L.Line.is_empty(x), x, True{}, L.Call.node(y), k => L.Link.away(L.Link.edit(k, c, z => L.Call.with_runs(z, L.Runs.at{out()})), out(), L.Call.root(y), c), cell => ss => L.Put.call{L.Root.ticket(L.Call.root(y), l), c, cell, ss},
        z => Some{L.Line.with_link(z, gone(l, c))}, e, {==})

def fits.cancel(b: Bool, +x: L.Line, +c: U32, e: So(L.Line.is_empty(x))) -> Some.is(L.Line.cancel(b, x, c)):
  match b:
    case False{}:
      {==}
    case True{}:
      fits.short(x, False{}, k => L.Link.tidy(L.Link.over(k, c), c), L.Put.stop{c}, e)

def fits.answer(b: Bool, a: L.Answer, +x: L.Line, +ends: Bool, +c: U32, +k: U32, +e: So(L.Line.is_empty(x))) -> Some.is(L.Line.answer(b, a, x, ends, out(), c, k)):
  match b a:
    case False{} _:
      {==}
    case True{} L.Answer.none{}:
      {==}
    case True{} L.Answer.local{}:
      fits.short(x, ends, l => L.Link.close(l, c), L.Put.local{k}, e)
    case True{} L.Answer.value{+n}:
      fits.long(L.Link.cut(L.Line.link(x), out(), n, L.Line.room(x)), L.Line.is_empty(x), x, ends, n, j => L.Link.close(j, c), cell => ss => L.Put.value{k, cell, ss}, z => L.Line.short(z, ends, j => L.Link.close(j, c), L.Put.local{k}), e, fits.short(x, ends, j => L.Link.close(j, c), L.Put.local{k}, e))

def fits(d: L.What, +x: L.Line, +c: U32, +y: L.Call, e: So(L.Line.is_empty(x))) -> Some.is(L.Line.one.of(d, out(), x, c, y)):
  match d:
    case L.What.submit{}:
      fits.submit(L.Runs.is_new(L.Call.runs(y), out()), x, c, y, e)
    case L.What.cancel{}:
      fits.cancel(L.Runs.is_stop(L.Call.runs(y), out()), x, c, e)
    case L.What.answer{}:
      fits.answer(L.Call.is_open(y) && L.Who.is_same(L.Call.from(y), out()), L.Call.answer(y), x, L.Side.ends(L.Link.side(L.Line.link(x), out()), c), c, L.Call.t(y), e)

# What the entry says of the number
# ---------------------------------

def back(+t: Nat, x: L.Line, z: L.Line, s: Le0.Spent(L.Line.link(x), L.Line.link(z)), g: Tu.Le(Tu.of(L.Line.link(x)), t)) -> So(moved(t, z)):
  match x z s:
    case L.Line{+l, _, _, _} L.Line{+m, _, _, _} Tuple{_, u}:
      K.le.lt(Tu.of(m), t, K.le.trans(1n+Tu.of(m), Tu.of(l), t, u, g))

def lt.le(+t: Nat, x: L.Line, h: So(moved(t, x))) -> Tu.Le(Tu.of(L.Line.link(x)), t):
  match x:
    case L.Line{+l, _, _, _}:
      K.le.trans(Tu.of(l), 1n+Tu.of(l), t, K.le.succ(Tu.of(l), Tu.of(l), K.le.refl(Tu.of(l))), K.lt.le(Tu.of(l), t, h))

def stays(+t: Nat, m: Maybe<&2, L.Line>, +x: L.Line, a: Cost(x, m), +h: So(moved(t, x))) -> Moves(t, m):
  match m a:
    case Some{+z} G.Alt.l{s}:
      back(t, x, z, s, lt.le(t, x, h))
    case Some{+z} G.Alt.r{e}:
      %Equal.sym(L.Line, z, x, e) : So(moved(t, _))
      h
    case None{} _:
      Unit{}

def stay.one(+d: L.What, +t: Nat, +x: L.Line, +c: U32, +y: L.Call, +hy: {y == L.Link.call(L.Line.link(x), c) : L.Call}, h: So(moved(t, x))) -> Moves(t, L.Line.one.of(d, out(), x, c, y)):
  stays(t, L.Line.one.of(d, out(), x, c, y), x, one(d, x, c, y, hy), h)

def Strong(+t: Nat, m: Maybe<&2, L.Line>) -> Data:
  match m:
    case Some{z}:
      So(moved(t, z))
    case None{}:
      {False{} == True{} : Bool}

def Step(+t: Nat, +x: L.Line, -m: Maybe<&2, L.Line>) -> Data:
  G.Alt<Strong(t, m), {m == Some{x} : Maybe<&2, L.Line>}>

def steps(+t: Nat, m: Maybe<&2, L.Line>, +x: L.Line, a: Cost(x, m), f: Some.is(m), g: Tu.Le(Tu.of(L.Line.link(x)), t)) -> Step(t, x, m):
  match m a:
    case Some{+z} G.Alt.l{s}:
      G.Alt.l{back(t, x, z, s, g)}
    case Some{+z} G.Alt.r{e}:
      G.Alt.r{Equal.cong(L.Line, Maybe<&2, L.Line>, j => Some{j}, z, x, e)}
    case None{} _:
      G.Alt.l{f}

def one.of(+d: L.What, +t: Nat, +x: L.Line, +c: U32, +y: L.Call, e: So(L.Line.is_empty(x)), g: Tu.Le(Tu.of(L.Line.link(x)), t), +hy: {y == L.Link.call(L.Line.link(x), c) : L.Call}) -> Step(t, x, L.Line.one.of(d, out(), x, c, y)):
  steps(t, L.Line.one.of(d, out(), x, c, y), x, one(d, x, c, y, hy), fits(d, x, c, y, e), g)

# The lists
# ---------

def Went.moved(+t: Nat, g: L.Went) -> Data:
  match g:
    case L.Went{x, _}:
      So(moved(t, x))

def Taken.moved(+t: Nat, g: L.Taken) -> Data:
  match g:
    case L.Taken{x, _}:
      So(moved(t, x))

def stay.next(+t: Nat, m: Maybe<&2, L.Line>, -x: L.Line, -all: L.Us(), -more: L.Line -> L.Went, h: So(moved(t, x)), a: Moves(t, m), ih: @+z: L.Line -> So(moved(t, z)) -> Went.moved(t, more(z))) -> Went.moved(t, L.Went.next(m, x, all, more)):
  match m:
    case Some{+z}:
      ih(z)(a)
    case None{}:
      h

def stay.go(cs: L.Us(), +t: Nat, +d: L.What, +x: L.Line, +h: So(moved(t, x))) -> Went.moved(t, L.Line.go(cs, d, out(), x)):
  match cs:
    case Nil{}:
      h
    case Con{+c, +rest}:
      stay.next(t, L.Line.one(d, out(), x, c), x, Con{c, rest}, y => L.Line.go(rest, d, out(), y), h, stay.one(d, t, x, c, L.Link.call(L.Line.link(x), c), {==}, h), +z => a => stay.go(rest, t, d, z, a))

def stay.done(+t: Nat, g: L.Went, h: Went.moved(t, g)) -> Taken.moved(t, L.Went.done(g)):
  match g:
    case L.Went{_, _}:
      h

def stay.late(+t: Nat, g: L.Went, +q: L.Us(), +d: L.What, h: Went.moved(t, g)) -> Taken.moved(t, L.Went.late(g, q, d, out())):
  match g:
    case L.Went{+x, Nil{}}:
      stay.done(t, L.Line.go(List.reverse(&2, U32, q), d, out(), x), stay.go(List.reverse(&2, U32, q), t, d, x, h))
    case L.Went{_, Con{_, _}}:
      h

def stay.queue(+t: Nat, b: Bool, q: L.Queue, +x: L.Line, +d: L.What, h: So(moved(t, x))) -> Taken.moved(t, L.Line.queue.if(b, q, x, d, out())):
  match b q:
    case True{} L.Queue{+todo, +more}:
      stay.late(t, L.Line.go(todo, d, out(), x), more, d, stay.go(todo, t, d, x, h))
    case False{} L.Queue{_, _}:
      h

def stay.keep(+t: Nat, x: L.Line, +n: L.News, h: So(moved(t, x))) -> So(moved(t, L.Line.keep(x, out(), n))):
  match x:
    case L.Line{+l, +rev, +room, +o}:
      +s = {L.Link.side(l, out()) : L.Side}
      +ns = {L.News.join(n, L.Side.news(s)) : L.News}
      with.moved(t, L.Line{l, rev, room, o}, L.Link.set(l, out(), L.Side.with_news(s, ns)), Le0.set(l, out(), L.Side.with_news(s, ns), Le0.news(s, ns)), h)

def stay.cancels(+t: Nat, g: L.Taken, +a: L.Queue, +s: L.Queue, h: Taken.moved(t, g)) -> So(moved(t, L.Taken.cancels(g, out(), a, s))):
  match g:
    case L.Taken{+x, +c}:
      stay.keep(t, x, L.News{a, s, c}, h)

def stay.answers(+t: Nat, g: L.Taken, +s: L.Queue, +c: L.Queue, h: Taken.moved(t, g)) -> So(moved(t, L.Taken.answers(g, out(), s, c))):
  match g:
    case L.Taken{+x, +a}:
      stay.cancels(t, L.Line.queue.if(L.Line.is_over(x), c, x, L.What.cancel{}, out()), a, s, stay.queue(t, L.Line.is_over(x), c, x, L.What.cancel{}, h))

def stay.submits(+t: Nat, g: L.Taken, +a: L.Queue, +c: L.Queue, h: Taken.moved(t, g)) -> So(moved(t, L.Taken.submits(g, out(), a, c))):
  match g:
    case L.Taken{+x, +s}:
      +b = {L.Line.is_over(x) || L.Wait.is_any(L.Side.wait(L.Link.side(L.Line.link(x), out()))) : Bool}
      stay.answers(t, L.Line.queue.if(b, a, x, L.What.answer{}, out()), s, c, stay.queue(t, b, a, x, L.What.answer{}, h))

def stay.first(+t: Nat, g: L.Went, n: L.News, h: Went.moved(t, g)) -> So(moved(t, L.Went.first(g, out(), n))):
  match g n:
    case L.Went{+x, Nil{}} L.News{+a, +s, +c}:
      stay.submits(t, L.Line.queue(s, x, L.What.submit{}, out()), a, c, stay.queue(t, True{}, s, x, L.What.submit{}, h))
    case L.Went{+x, Con{_, _}} +all:
      stay.keep(t, x, all, h)

# Lists of entries that say nothing
# ---------------------------------

def Went(+t: Nat, +x: L.Line, -g: L.Went) -> Data:
  G.Alt<Went.moved(t, g), {g == L.Went{x, Nil{}} : L.Went}>

def Taken(+t: Nat, +x: L.Line, -g: L.Taken) -> Data:
  G.Alt<Taken.moved(t, g), {g == L.Taken{x, L.Queue.none()} : L.Taken}>

def next.strong(+t: Nat, m: Maybe<&2, L.Line>, -x: L.Line, -all: L.Us(), -more: L.Line -> L.Went, h: Strong(t, m), o: @+z: L.Line -> So(moved(t, z)) -> Went.moved(t, more(z))) -> Went.moved(t, L.Went.next(m, x, all, more)):
  match m:
    case Some{+z}:
      o(z)(h)
    case None{}:
      K.ff(Went.moved(t, L.Went{x, all}), h)

def next(+t: Nat, m: Maybe<&2, L.Line>, +x: L.Line, -all: L.Us(), -more: L.Line -> L.Went, a: Step(t, x, m), o: @+z: L.Line -> So(moved(t, z)) -> Went.moved(t, more(z)), ih: Went(t, x, more(x))) -> Went(t, x, L.Went.next(m, x, all, more)):
  match a:
    case G.Alt.l{h}:
      G.Alt.l{next.strong(t, m, x, all, more, h, o)}
    case G.Alt.r{e}:
      %Equal.sym(Maybe<&2, L.Line>, m, Some{x}, e) : Went(t, x, L.Went.next(_, x, all, more))
      ih

def go(cs: L.Us(), +t: Nat, +d: L.What, +x: L.Line, +e: So(L.Line.is_empty(x)), +g: Tu.Le(Tu.of(L.Line.link(x)), t)) -> Went(t, x, L.Line.go(cs, d, out(), x)):
  match cs:
    case Nil{}:
      G.Alt.r{{==}}
    case Con{+c, +rest}:
      next(t, L.Line.one(d, out(), x, c), x, Con{c, rest}, y => L.Line.go(rest, d, out(), y), one.of(d, t, x, c, L.Link.call(L.Line.link(x), c), e, g, {==}), +z => a => stay.go(rest, t, d, z, a), go(rest, t, d, x, e, g))

def done(+t: Nat, g: L.Went, +x: L.Line, a: Went(t, x, g)) -> Taken(t, x, L.Went.done(g)):
  match a:
    case G.Alt.l{h}:
      G.Alt.l{stay.done(t, g, h)}
    case G.Alt.r{e}:
      G.Alt.r{Equal.cong(L.Went, L.Taken, z => L.Went.done(z), g, L.Went{x, Nil{}}, e)}

def late(+t: Nat, g: L.Went, +q: L.Us(), +d: L.What, +x: L.Line, a: Went(t, x, g), b: Went(t, x, L.Line.go(List.reverse(&2, U32, q), d, out(), x))) -> Taken(t, x, L.Went.late(g, q, d, out())):
  match a:
    case G.Alt.l{h}:
      G.Alt.l{stay.late(t, g, q, d, h)}
    case G.Alt.r{e}:
      %Equal.sym(L.Went, g, L.Went{x, Nil{}}, e) : Taken(t, x, L.Went.late(_, q, d, out()))
      done(t, L.Line.go(List.reverse(&2, U32, q), d, out(), x), x, b)

def queue(q: L.Queue, +t: Nat, +d: L.What, +x: L.Line, +e: So(L.Line.is_empty(x)), +g: Tu.Le(Tu.of(L.Line.link(x)), t)) -> Taken(t, x, L.Line.queue(q, x, d, out())):
  match q:
    case L.Queue{+todo, +more}:
      late(t, L.Line.go(todo, d, out(), x), more, d, x, go(todo, t, d, x, e, g), go(List.reverse(&2, U32, more), t, d, x, e, g))

# The whole row
# -------------

def Row(+t: Nat, +x: L.Line, +y: L.Line) -> Data:
  G.Alt<So(moved(t, y)), {y == L.Line.keep(x, out(), L.News.none()) : L.Line}>

def cancels(+t: Nat, g: L.Taken, +x: L.Line, a: Taken(t, x, g)) -> Row(t, x, L.Taken.cancels(g, out(), L.Queue.none(), L.Queue.none())):
  match a:
    case G.Alt.l{h}:
      G.Alt.l{stay.cancels(t, g, L.Queue.none(), L.Queue.none(), h)}
    case G.Alt.r{e}:
      G.Alt.r{Equal.cong(L.Taken, L.Line, z => L.Taken.cancels(z, out(), L.Queue.none(), L.Queue.none()), g, L.Taken{x, L.Queue.none()}, e)}

def answers(+t: Nat, g: L.Taken, +c: L.Queue, +x: L.Line, +e: So(L.Line.is_empty(x)), +o: So(L.Line.is_over(x)), +l: Tu.Le(Tu.of(L.Line.link(x)), t), a: Taken(t, x, g)) -> Row(t, x, L.Taken.answers(g, out(), L.Queue.none(), c)):
  match a:
    case G.Alt.l{h}:
      G.Alt.l{stay.answers(t, g, L.Queue.none(), c, h)}
    case G.Alt.r{q}:
      %Equal.sym(L.Taken, g, L.Taken{x, L.Queue.none()}, q) : Row(t, x, L.Taken.answers(_, out(), L.Queue.none(), c))
      %Equal.sym(Bool, L.Line.is_over(x), True{}, o) : Row(t, x, L.Taken.cancels(L.Line.queue.if(_, c, x, L.What.cancel{}, out()), out(), L.Queue.none(), L.Queue.none()))
      cancels(t, L.Line.queue(c, x, L.What.cancel{}, out()), x, queue(c, t, L.What.cancel{}, x, e, l))

def always(+t: Nat, b: Bool, +a: L.Queue, +c: L.Queue, +x: L.Line, +e: So(L.Line.is_empty(x)), +o: So(L.Line.is_over(x)), +l: Tu.Le(Tu.of(L.Line.link(x)), t)) -> Row(t, x, L.Taken.answers(L.Line.queue.if(True{} || b, a, x, L.What.answer{}, out()), out(), L.Queue.none(), c)):
  match b:
    case True{}:
      answers(t, L.Line.queue(a, x, L.What.answer{}, out()), c, x, e, o, l, queue(a, t, L.What.answer{}, x, e, l))
    case False{}:
      answers(t, L.Line.queue(a, x, L.What.answer{}, out()), c, x, e, o, l, queue(a, t, L.What.answer{}, x, e, l))

def submits(+t: Nat, g: L.Taken, +a: L.Queue, +c: L.Queue, +x: L.Line, +e: So(L.Line.is_empty(x)), +o: So(L.Line.is_over(x)), +l: Tu.Le(Tu.of(L.Line.link(x)), t), h: Taken(t, x, g)) -> Row(t, x, L.Taken.submits(g, out(), a, c)):
  match h:
    case G.Alt.l{i}:
      G.Alt.l{stay.submits(t, g, a, c, i)}
    case G.Alt.r{q}:
      +b = {L.Wait.is_any(L.Side.wait(L.Link.side(L.Line.link(x), out()))) : Bool}
      %Equal.sym(L.Taken, g, L.Taken{x, L.Queue.none()}, q) : Row(t, x, L.Taken.submits(_, out(), a, c))
      %Equal.sym(Bool, L.Line.is_over(x), True{}, o) : Row(t, x, L.Taken.answers(L.Line.queue.if(_ || b, a, x, L.What.answer{}, out()), out(), L.Queue.none(), c))
      always(t, b, a, c, x, e, o, l)

def from.first(+t: Nat, g: L.Went, +a: L.Queue, +s: L.Queue, +c: L.Queue, +x: L.Line, +e: So(L.Line.is_empty(x)), +o: So(L.Line.is_over(x)), +l: Tu.Le(Tu.of(L.Line.link(x)), t), h: Went(t, x, g)) -> Row(t, x, L.Went.first(g, out(), L.News{a, s, c})):
  match h:
    case G.Alt.l{i}:
      G.Alt.l{stay.first(t, g, L.News{a, s, c}, i)}
    case G.Alt.r{q}:
      %Equal.sym(L.Went, g, L.Went{x, Nil{}}, q) : Row(t, x, L.Went.first(_, out(), L.News{a, s, c}))
      submits(t, L.Line.queue(s, x, L.What.submit{}, out()), a, c, x, e, o, l, queue(s, t, L.What.submit{}, x, e, l))

# LAW: x: an empty row that a side can get
def row(+t: Nat, +fs: L.Us(), n: L.News, +x: L.Line, +e: So(L.Line.is_empty(x)), +o: So(L.Line.is_over(x)), +l: Tu.Le(Tu.of(L.Line.link(x)), t)) -> Row(t, x, L.Went.first(L.Line.go(fs, L.What.answer{}, out(), x), out(), n)):
  match n:
    case L.News{+a, +s, +c}:
      from.first(t, L.Line.go(fs, L.What.answer{}, out(), x), a, s, c, x, e, o, l, go(fs, t, L.What.answer{}, x, e, l))
