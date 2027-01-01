# A full supply stays full: the look, the clean, the end of a role, a start and a message
# ======================================================================================
#
# Written by mkmore.py out of below_row.tpl and grows_tail.txt.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../role.bend as Ro
import ../../link.bend as L
import ./blocks.bend as Bl
import ./supply.bend as Su9
import ./grows.bend as Gr9
import ./pair_parts.bend as Pp9
def So(b: Bool) -> Data:
  {b == True{} : Bool}

def like(+l: L.Link, -m: L.Link, e: {L.Link.names(m) == L.Link.names(l) : L.Supply}) -> Gr9.On(l, m):
  %Equal.sym(L.Supply, L.Link.names(m), L.Link.names(l), e) : Su9.Since(L.Link.names(l), _)
  Su9.since.self(L.Link.names(l))

# Blocks that go
# --------------

def drops(b: Bool, +l: L.Link, +w: L.Who, +n: U32) -> Gr9.On(l, L.Link.offer_drop(b, l, w, n)):
  match b:
    case True{}:
      Gr9.set(l, w, L.Side.with_drops(L.Link.side(l, w), Con{n, L.Side.drops(L.Link.side(l, w))}))
    case False{}:
      Gr9.self(l)

def drop_from(+l: L.Link, +w: L.Who, +n: U32) -> Gr9.On(l, L.Link.drop_from(l, w, n)):
  drops(L.Link.holds(l, w, n), l, w, n)

def bury.is(m: Maybe<&2, L.Shape>, l: L.Link, -n: U32) -> {L.Link.names(L.Link.bury(m, l, n)) == L.Link.names(l) : L.Supply}:
  match m l:
    case Some{L.Shape{_, _, _}} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}
    case None{} _:
      {==}

def settle.if(b: Bool, +l: L.Link, +n: U32) -> Gr9.On(l, L.Link.settle.if(b, l, n)):
  match b:
    case True{}:
      Gr9.self(l)
    case False{}:
      like(l, L.Link.bury(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), l, n), bury.is(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), l, n))

def settle(+l: L.Link, +n: U32) -> Gr9.On(l, L.Link.settle(l, n)):
  settle.if(L.Link.holds(l, L.Who.one{}, n) || L.Link.holds(l, L.Who.two{}, n) || L.Link.holds(l, L.Who.out{}, n), l, n)

def unused(b: Bool, +l: L.Link, +n: U32) -> Gr9.On(l, L.Link.unused(b, l, n)):
  match b:
    case True{}:
      Gr9.self(l)
    case False{}:
      +a = {L.Link.drop_from(l, L.Who.one{}, n) : L.Link}
      +b2 = {L.Link.drop_from(a, L.Who.two{}, n) : L.Link}
      +c = {L.Link.drop_from(b2, L.Who.out{}, n) : L.Link}
      Gr9.then(l, c, L.Link.settle(c, n), Gr9.then(l, b2, c, Gr9.then(l, a, b2, drop_from(l, L.Who.one{}, n), drop_from(a, L.Who.two{}, n)), drop_from(b2, L.Who.out{}, n)), settle(c, n))

def uncount(m: Maybe<&2, L.Shape>, +l: L.Link, +n: U32) -> Gr9.On(l, L.Link.uncount(m, l, n)):
  match m:
    case None{}:
      Gr9.self(l)
    case Some{+y}:
      +t = {Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, L.Shape.with_users(y, Nat.sub(L.Shape.users(y), 1n))) : L.Dict(L.Shape)}
      Gr9.then(l, L.Link.with_shapes(l, t), L.Link.unused(Nat.is_lt(1n, L.Shape.users(y)), L.Link.with_shapes(l, t), n), Gr9.with_shapes(l, t), unused(Nat.is_lt(1n, L.Shape.users(y)), L.Link.with_shapes(l, t), n))

def Loose.link(x: L.Loose) -> L.Link:
  match x:
    case L.Loose{l, _}:
      l

def loose.is(l: L.Link) -> {L.Link.names(Loose.link(L.Link.next_loose(l))) == L.Link.names(l) : L.Supply}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, Con{_, _}, _}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, Nil{}, _}:
      {==}

def loose.then(x: L.Loose, +l: L.Link, more: L.Link -> L.Link, h: Gr9.On(l, Loose.link(x)), ih: @+k: L.Link -> Gr9.On(k, more(k))) -> Gr9.On(l, L.Loose.then(x, more)):
  match x:
    case L.Loose{+k, Some{+n}}:
      +z = {L.Link.uncount(Tr.Tree.get(~L.Shape, L.Link.shapes(k), n), k, n) : L.Link}
      Gr9.then(l, z, more(z), Gr9.then(l, k, z, h, uncount(Tr.Tree.get(~L.Shape, L.Link.shapes(k), n), k, n)), ih(z))
    case L.Loose{_, None{}}:
      h

def count(n: Nat, +l: L.Link) -> Gr9.On(l, L.Link.count(n, l)):
  match n:
    case 0n:
      Gr9.self(l)
    case 1n+(+m):
      loose.then(L.Link.next_loose(l), l, k => L.Link.count(m, k), like(l, Loose.link(L.Link.next_loose(l)), loose.is(l)), +k => count(m, k))

# LAW: the count of the users
def clean(+l: L.Link) -> Gr9.On(l, L.Link.clean(l)):
  count(L.Link.cap(l), l)

def want(m: Maybe<&2, U32>, +l: L.Link, +w: L.Who) -> Gr9.On(l, L.Link.want(m, l, w)):
  match m:
    case Some{+n}:
      drop_from(l, w, n)
    case None{}:
      Gr9.self(l)

# LAW: a cell that is given up
def give_up(+l: L.Link, +w: L.Who, +k: U32) -> Gr9.On(l, L.Link.give_up(l, w, k)):
  want(Tr.Tree.get(~U32, L.View.cells(L.Side.view(L.Link.side(l, w))), k), l, w)

def unheld.if(b: Bool, +l: L.Link, +n: U32) -> Gr9.On(l, L.Link.unheld.if(b, l, n)):
  match b:
    case True{}:
      Gr9.self(l)
    case False{}:
      settle(l, n)

def unheld(+l: L.Link, +n: U32) -> Gr9.On(l, L.Link.unheld(l, n)):
  unheld.if(L.Shape.is_used(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n)), l, n)

def unheld_all(ns: L.Us(), +l: L.Link) -> Gr9.On(l, L.Link.unheld_all(ns, l)):
  match ns:
    case Nil{}:
      Gr9.self(l)
    case Con{+n, +rest}:
      Gr9.then(l, L.Link.unheld(l, n), L.Link.unheld_all(rest, L.Link.unheld(l, n)), unheld(l, n), unheld_all(rest, L.Link.unheld(l, n)))

def Woken.link(x: L.Woken) -> L.Link:
  match x:
    case L.Woken{l, _}:
      l

def wait.near(x: L.Wait, +l: L.Link, +w: L.Who) -> Gr9.On(l, Woken.link(L.Wait.near(x, l, w))):
  match x:
    case L.Wait.named{+cs, +wake}:
      Gr9.set(l, w, L.Side.with_wait(L.Link.side(l, w), L.Wait.named{cs, L.Calls.near(wake, l, w)}))
    case L.Wait.any{}:
      Gr9.self(l)
    case L.Wait.none{}:
      Gr9.self(l)
    case L.Wait.user{}:
      Gr9.self(l)

def near.if(b: Bool, +l: L.Link, +w: L.Who) -> Gr9.On(l, Woken.link(L.Woken.if(b, l, w))):
  match b:
    case True{}:
      wait.near(L.Side.wait(L.Link.side(l, w)), l, w)
    case False{}:
      Gr9.self(l)

# LAW: a look at what the other role has
def near(+l: L.Link, +w: L.Who) -> Gr9.On(l, Woken.link(L.Link.near(l, w))):
  near.if(L.Side.is_idle(L.Link.side(l, w)) && Bool.not(L.Side.hears(L.Link.side(l, w))), l, w)

def Rest.link(x: L.Rest) -> L.Link:
  match x:
    case L.Rest{l, _}:
      l

def woken.rest(x: L.Woken, -w: L.Who, -l: L.Link, h: Gr9.On(l, Woken.link(x))) -> Gr9.On(l, Rest.link(L.Woken.rest(x, w))):
  match x:
    case L.Woken{_, _}:
      h

def rest.all(x: L.Rest, b: Bool, -l: L.Link, h: Gr9.On(l, Rest.link(x))) -> Gr9.On(l, Rest.link(L.Rest.all(x, b))):
  match x b:
    case L.Rest{_, _} True{}:
      h
    case L.Rest{_, _} False{}:
      h

def rest.or(x: L.Rest, more: L.Link -> L.Rest, +l: L.Link, h: Gr9.On(l, Rest.link(x)), ih: @+k: L.Link -> Gr9.On(k, Rest.link(more(k)))) -> Gr9.On(l, Rest.link(L.Rest.or(x, more))):
  match x:
    case L.Rest{_, Some{_}}:
      h
    case L.Rest{+k, None{}}:
      Gr9.then(l, k, Rest.link(more(k)), h, ih(k))

def rest(b: Bool, +l: L.Link, +o: Bool) -> Gr9.On(l, Rest.link(L.Link.rest(b, l, o))):
  match b:
    case True{}:
      rest.all(L.Woken.rest(L.Link.near(l, L.Who.one{}), L.Who.one{}), o || Bool.not(L.Link.runs(l)), l, woken.rest(L.Link.near(l, L.Who.one{}), L.Who.one{}, l, near(l, L.Who.one{})))
    case False{}:
      rest.all(L.Rest.or(L.Woken.rest(L.Link.near(l, L.Who.one{}), L.Who.one{}), (+m) => L.Rest.or(L.Woken.rest(L.Link.near(m, L.Who.two{}), L.Who.two{}), k => L.Rest{k, None{}})), Bool.not(L.Link.runs(l)) && Nat.is_lt(0n, L.Side.count(L.Link.side(l, L.Who.out{}))), l,
        rest.or(L.Woken.rest(L.Link.near(l, L.Who.one{}), L.Who.one{}), (+m) => L.Rest.or(L.Woken.rest(L.Link.near(m, L.Who.two{}), L.Who.two{}), k => L.Rest{k, None{}}), l, woken.rest(L.Link.near(l, L.Who.one{}), L.Who.one{}, l, near(l, L.Who.one{})),
          +m => rest.or(L.Woken.rest(L.Link.near(m, L.Who.two{}), L.Who.two{}), k => L.Rest{k, None{}}, m, woken.rest(L.Link.near(m, L.Who.two{}), L.Who.two{}, m, near(m, L.Who.two{})), +k => Gr9.self(k))))

# The end of a role
# -----------------

# LAW: a role that ended
def died(+l: L.Link, +w: L.Who) -> Gr9.On(l, L.Link.died(l, w)):
  +s = {L.Link.side(l, w) : L.Side}
  +a = {L.Link.set(l, w, L.Side.end(s)) : L.Link}
  +m = {L.Link.end_all(Tr.Tree.keys(~Unit, L.Side.work(s)), a) : L.Link}
  +open = {L.Side.open(L.Link.side(m, w)) : L.Dict(U32)}
  +b = {L.Link.close_all(L.Tickets.calls(Tr.Tree.keys(~U32, open), open), m) : L.Link}
  +c = {L.Link.lose_all(L.Tickets.calls(Tr.Tree.keys(~U32, L.Side.keys(s)), L.Side.keys(s)), b) : L.Link}
  Gr9.then(l, c, L.Link.unheld_all(Tr.Tree.keys(~U32, L.View.has(L.Side.view(s))), c), Gr9.then(l, b, c, Gr9.then(l, m, b, Gr9.then(l, a, m, Gr9.set(l, w, L.Side.end(s)), Gr9.end_all(Tr.Tree.keys(~Unit, L.Side.work(s)), a)),
    Gr9.close_all(L.Tickets.calls(Tr.Tree.keys(~U32, open), open), m)), Gr9.lose_all(L.Tickets.calls(Tr.Tree.keys(~U32, L.Side.keys(s)), L.Side.keys(s)), b)), unheld_all(Tr.Tree.keys(~U32, L.View.has(L.Side.view(s))), c))

# A row
# -----

def Ok(-l0: L.Link, x: L.Line) -> Data:
  Gr9.On(l0, L.Line.link(x))

def OkM(-l0: L.Link, m: Maybe<&2, L.Line>) -> Data:
  match m:
    case Some{x}:
      Ok(l0, x)
    case None{}:
      Unit

def with.link(+l0: L.Link, x: L.Line, +l: L.Link, h: Ok(l0, x), a: Gr9.On(L.Line.link(x), l)) -> Ok(l0, L.Line.with_link(x, l)):
  match x:
    case L.Line{+k, _, _, _}:
      Gr9.then(l0, k, l, h, a)

def short.if(b: Bool, +l0: L.Link, x: L.Line, -e: Bool, -f: L.Link -> L.Link, -q: L.Put, h: Ok(l0, x), hf: @+k: L.Link -> Gr9.On(k, f(k))) -> OkM(l0, L.Line.short.if(b, x, e, f, q)):
  match b x:
    case True{} L.Line{+l, _, _, _}:
      Gr9.then(l0, l, f(l), h, hf(l))
    case False{} _:
      Unit{}

def short(+l0: L.Link, +x: L.Line, -e: Bool, -f: L.Link -> L.Link, -q: L.Put, h: Ok(l0, x), hf: @+k: L.Link -> Gr9.On(k, f(k))) -> OkM(l0, L.Line.short(x, e, f, q)):
  short.if(L.Line.is_empty(x) || Nat.is_le(16n, L.Line.room(x)), l0, x, e, f, q, h, hf)

def long(c: Maybe<&2, L.Cut>, b: Bool, +l0: L.Link, +w: L.Who, x: L.Line, -e: Bool, -n: U32, -f: L.Link -> L.Link, -q: U32 -> Bl.Slices() -> L.Put, -none: L.Line -> Maybe<&2, L.Line>, h: Ok(l0, x), hf: @+k: L.Link -> Gr9.On(k, f(k)), hn: OkM(l0, none(x))) -> OkM(l0, L.Line.long(c, b, x, e, w, n, f, q, none)):
  match c b x:
    case Some{L.Cut{+v, _, _}} _ L.Line{+l, _, _, _}:
      +k = {L.Link.set(l, w, L.Side.with_view(L.Link.side(l, w), v)) : L.Link}
      Gr9.then(l0, k, f(k), Gr9.then(l0, l, k, h, Gr9.set(l, w, L.Side.with_view(L.Link.side(l, w), v))), hf(k))
    case None{} True{} _:
      hn
    case None{} False{} _:
      Unit{}

def away(+l: L.Link, w: L.Who, root: Maybe<&2, U32>, +c: U32) -> Gr9.On(l, L.Link.away(l, w, root, c)):
  match w root:
    case L.Who.out{} Some{+r}:
      Gr9.edit(l, r, (+x) => L.Call.with_away(x, L.Marks.add(L.Call.away(x), c)))
    case L.Who.out{} None{}:
      Gr9.self(l)
    case L.Who.one{} _:
      Gr9.self(l)
    case L.Who.two{} _:
      Gr9.self(l)

def begun(+l: L.Link, +w: L.Who, +c: U32, +root: Maybe<&2, U32>) -> Gr9.On(l, L.Link.away(L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{w})), w, root, c)):
  +m = {L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{w})) : L.Link}
  Gr9.then(l, m, L.Link.away(m, w, root, c), Gr9.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{w})), away(m, w, root, c))

def submit(b: Bool, +l0: L.Link, +w: L.Who, +x: L.Line, +c: U32, +h: Ok(l0, x)) -> OkM(l0, L.Line.submit(b, x, w, c, L.Link.call(L.Line.link(x), c))):
  match b:
    case False{}:
      h
    case True{}:
      long(L.Link.cut(L.Line.link(x), w, L.Call.node(L.Link.call(L.Line.link(x), c)), L.Line.room(x)), L.Line.is_empty(x), l0, w, x, True{}, L.Call.node(L.Link.call(L.Line.link(x), c)), l => L.Link.away(L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{w})), w, L.Call.root(L.Link.call(L.Line.link(x), c)), c),
        cell => ss => L.Put.call{L.Root.ticket(L.Call.root(L.Link.call(L.Line.link(x), c)), L.Line.link(x)), c, cell, ss}, z => Some{L.Line.with_link(z, L.Link.no(L.Link.free(L.Line.link(x), c), c))}, h, +k => begun(k, w, c, L.Call.root(L.Link.call(L.Line.link(x), c))),
        with.link(l0, x, L.Link.no(L.Link.free(L.Line.link(x), c), c), h, Gr9.then(L.Line.link(x), L.Link.free(L.Line.link(x), c), L.Link.no(L.Link.free(L.Line.link(x), c), c), Gr9.free(L.Line.link(x), c), Gr9.no(L.Link.free(L.Line.link(x), c), c))))

def cancel(b: Bool, +l0: L.Link, +x: L.Line, +c: U32, +h: Ok(l0, x)) -> OkM(l0, L.Line.cancel(b, x, c)):
  match b:
    case False{}:
      h
    case True{}:
      short(l0, x, False{}, l => L.Link.tidy(L.Link.over(l, c), c), L.Put.stop{c}, h, +k => Gr9.then(k, L.Link.over(k, c), L.Link.tidy(L.Link.over(k, c), c), Gr9.over(k, c), Gr9.tidy(L.Link.over(k, c), c)))

def answer(b: Bool, a: L.Answer, +l0: L.Link, +w: L.Who, +x: L.Line, +e: Bool, +c: U32, +t: U32, +h: Ok(l0, x)) -> OkM(l0, L.Line.answer(b, a, x, e, w, c, t)):
  match b a:
    case False{} _:
      h
    case True{} L.Answer.none{}:
      h
    case True{} L.Answer.local{}:
      short(l0, x, e, l => L.Link.close(l, c), L.Put.local{t}, h, +k => Gr9.close(k, c))
    case True{} L.Answer.value{+n}:
      long(L.Link.cut(L.Line.link(x), w, n, L.Line.room(x)), L.Line.is_empty(x), l0, w, x, e, n, l => L.Link.close(l, c), cell => ss => L.Put.value{t, cell, ss}, z => L.Line.short(z, e, l => L.Link.close(l, c), L.Put.local{t}), h, +k => Gr9.close(k, c),
        short(l0, x, e, l => L.Link.close(l, c), L.Put.local{t}, h, +k => Gr9.close(k, c)))

def one(d: L.What, +l0: L.Link, +w: L.Who, +x: L.Line, +c: U32, +h: Ok(l0, x)) -> OkM(l0, L.Line.one(d, w, x, c)):
  match d:
    case L.What.submit{}:
      submit(L.Runs.is_new(L.Call.runs(L.Link.call(L.Line.link(x), c)), w), l0, w, x, c, h)
    case L.What.cancel{}:
      cancel(L.Runs.is_stop(L.Call.runs(L.Link.call(L.Line.link(x), c)), w), l0, x, c, h)
    case L.What.answer{}:
      answer(L.Call.is_open(L.Link.call(L.Line.link(x), c)) && L.Who.is_same(L.Call.from(L.Link.call(L.Line.link(x), c)), w), L.Call.answer(L.Link.call(L.Line.link(x), c)), l0, w, x, L.Side.ends(L.Link.side(L.Line.link(x), w), c), c, L.Call.t(L.Link.call(L.Line.link(x), c)), h)

def OkW(-l0: L.Link, g: L.Went) -> Data:
  match g:
    case L.Went{x, _}:
      Ok(l0, x)

def OkT(-l0: L.Link, g: L.Taken) -> Data:
  match g:
    case L.Taken{x, _}:
      Ok(l0, x)

def went(m: Maybe<&2, L.Line>, -l0: L.Link, -x: L.Line, -all: L.Us(), -more: L.Line -> L.Went, h: OkM(l0, m), k: Ok(l0, x), ih: @+z: L.Line -> Ok(l0, z) -> OkW(l0, more(z))) -> OkW(l0, L.Went.next(m, x, all, more)):
  match m:
    case Some{+z}:
      ih(z)(h)
    case None{}:
      k

def go(cs: L.Us(), +d: L.What, +l0: L.Link, +w: L.Who, +x: L.Line, +h: Ok(l0, x)) -> OkW(l0, L.Line.go(cs, d, w, x)):
  match cs:
    case Nil{}:
      h
    case Con{+c, +rest}:
      went(L.Line.one(d, w, x, c), l0, x, Con{c, rest}, y => L.Line.go(rest, d, w, y), one(d, l0, w, x, c, h), h, +z => k => go(rest, d, l0, w, z, k))

def done(g: L.Went, -l0: L.Link, h: OkW(l0, g)) -> OkT(l0, L.Went.done(g)):
  match g:
    case L.Went{_, _}:
      h

def late(g: L.Went, +ls: L.Us(), +d: L.What, +l0: L.Link, +w: L.Who, h: OkW(l0, g)) -> OkT(l0, L.Went.late(g, ls, d, w)):
  match g:
    case L.Went{+x, Nil{}}:
      done(L.Line.go(List.reverse(&2, U32, ls), d, w, x), l0, go(List.reverse(&2, U32, ls), d, l0, w, x, h))
    case L.Went{_, Con{_, _}}:
      h

def queue(q: L.Queue, +x: L.Line, +d: L.What, +l0: L.Link, +w: L.Who, +h: Ok(l0, x)) -> OkT(l0, L.Line.queue(q, x, d, w)):
  match q:
    case L.Queue{+todo, +ls}:
      late(L.Line.go(todo, d, w, x), ls, d, l0, w, go(todo, d, l0, w, x, h))

def queue.if(b: Bool, +q: L.Queue, +x: L.Line, +d: L.What, +l0: L.Link, +w: L.Who, +h: Ok(l0, x)) -> OkT(l0, L.Line.queue.if(b, q, x, d, w)):
  match b:
    case True{}:
      queue(q, x, d, l0, w, h)
    case False{}:
      h

def keep(x: L.Line, +l0: L.Link, +w: L.Who, -n: L.News, h: Ok(l0, x)) -> Ok(l0, L.Line.keep(x, w, n)):
  match x:
    case L.Line{+l, _, _, _}:
      Gr9.then(l0, l, L.Link.set(l, w, L.Side.with_news(L.Link.side(l, w), L.News.join(n, L.Side.news(L.Link.side(l, w))))), h, Gr9.set(l, w, L.Side.with_news(L.Link.side(l, w), L.News.join(n, L.Side.news(L.Link.side(l, w))))))

def cancels(t: L.Taken, +l0: L.Link, +w: L.Who, -a: L.Queue, -s: L.Queue, h: OkT(l0, t)) -> Ok(l0, L.Taken.cancels(t, w, a, s)):
  match t:
    case L.Taken{x, c}:
      keep(x, l0, w, L.News{a, s, c}, h)

def answers(t: L.Taken, +l0: L.Link, +w: L.Who, -s: L.Queue, +c: L.Queue, h: OkT(l0, t)) -> Ok(l0, L.Taken.answers(t, w, s, c)):
  match t:
    case L.Taken{+x, a}:
      cancels(L.Line.queue.if(L.Line.is_over(x), c, x, L.What.cancel{}, w), l0, w, a, s, queue.if(L.Line.is_over(x), c, x, L.What.cancel{}, l0, w, h))

def submits(t: L.Taken, +l0: L.Link, +w: L.Who, +a: L.Queue, +c: L.Queue, h: OkT(l0, t)) -> Ok(l0, L.Taken.submits(t, w, a, c)):
  match t:
    case L.Taken{+x, s}:
      answers(L.Line.queue.if(L.Line.is_over(x) || L.Wait.is_any(L.Side.wait(L.Link.side(L.Line.link(x), w))), a, x, L.What.answer{}, w), l0, w, s, c, queue.if(L.Line.is_over(x) || L.Wait.is_any(L.Side.wait(L.Link.side(L.Line.link(x), w))), a, x, L.What.answer{}, l0, w, h))

def first(g: L.Went, +l0: L.Link, +w: L.Who, n: L.News, h: OkW(l0, g)) -> Ok(l0, L.Went.first(g, w, n)):
  match g n:
    case L.Went{+x, Nil{}} L.News{+a, +s, +c}:
      submits(L.Line.queue(s, x, L.What.submit{}, w), l0, w, a, c, queue(s, x, L.What.submit{}, l0, w, h))
    case L.Went{x, Con{_, _}} n:
      keep(x, l0, w, n, h)

def gone_too.is(l: L.Link, -ns: L.Us()) -> {L.Link.names(L.Link.gone_too(l, ns)) == L.Link.names(l) : L.Supply}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def user(x: L.Line, m: Maybe<&2, Ro.Say<L.Body>>, +l0: L.Link, h: Ok(l0, x)) -> Ok(l0, L.Line.user(x, m)):
  match x m:
    case L.Line{+l, _, _, _} Some{+u}:
      Gr9.then(l0, l, L.Link.gone_too(l, L.Say.body(u)), h, like(l, L.Link.gone_too(l, L.Say.body(u)), gone_too.is(l, L.Say.body(u))))
    case _ None{}:
      h

def line(+l0: L.Link, +w: L.Who, +x: L.Line, +h: Ok(l0, x)) -> Ok(l0, L.Link.line(w, x)):
  +l = {L.Line.link(x) : L.Link}
  +s = {L.Link.side(l, w) : L.Side}
  +m = {L.Link.set(l, w, L.Side.unheard(s)) : L.Link}
  +y = {L.Line.user(L.Line.with_link(x, m), L.Side.user(s)) : L.Line}
  first(L.Line.go(L.Side.first(s), L.What.answer{}, w, y), l0, w, L.Side.news(s), go(L.Side.first(s), L.What.answer{}, l0, w, y, user(L.Line.with_link(x, m), L.Side.user(s), l0, with.link(l0, x, m, h, Gr9.set(l, w, L.Side.unheard(s))))))

# The cells that go
# -----------------

def OkE(-l0: L.Link, x: L.Evicted) -> Data:
  match x:
    case L.Evicted{l, _, _, _, _}:
      Gr9.On(l0, l)

def evict.add(m: Maybe<&2, U32>, b: Bool, x: L.Evicted, +l0: L.Link, +w: L.Who, +n: U32, h: OkE(l0, x)) -> OkE(l0, L.Evicted.add(m, b, x, w, n)):
  match m b x:
    case None{} _ _:
      h
    case Some{_} False{} L.Evicted{_, _, _, _, _}:
      h
    case Some{+k} True{} L.Evicted{+l, +v, _, _, _}:
      +m2 = {L.Link.set(l, w, L.Side.with_view(L.Link.side(l, w), L.View.drop(v, L.Who.is_same(w, L.Who.out{}), n, k))) : L.Link}
      Gr9.then(l0, m2, L.Link.unheld(m2, n), Gr9.then(l0, l, m2, h, Gr9.set(l, w, L.Side.with_view(L.Link.side(l, w), L.View.drop(v, L.Who.is_same(w, L.Who.out{}), n, k)))), unheld(m2, n))

def evict.all(ns: L.Us(), +x: L.Evicted, +l0: L.Link, +w: L.Who, h: OkE(l0, x)) -> OkE(l0, L.Evicted.all(ns, w, x)):
  match ns:
    case Nil{}:
      h
    case Con{+n, +rest}:
      evict.all(rest, L.Evicted.add(L.View.of(L.Evicted.view(x), n), Nat.is_le(5n, L.Evicted.room(x)), x, w, n), l0, w, evict.add(L.View.of(L.Evicted.view(x), n), Nat.is_le(5n, L.Evicted.room(x)), x, l0, w, n, h))

def evict.line(x: L.Evicted, +l0: L.Link, +w: L.Who, -rev: List<&2, L.Put>, -room: Nat, -o: Bool, h: OkE(l0, x)) -> Ok(l0, L.Evicted.line(x, w, rev, room, o)):
  match x:
    case L.Evicted{+l, _, _, _, left}:
      Gr9.then(l0, l, L.Link.set(l, w, L.Side.with_drops(L.Link.side(l, w), left)), h, Gr9.set(l, w, L.Side.with_drops(L.Link.side(l, w), left)))

def evict(x: L.Line, +l0: L.Link, +w: L.Who, h: Ok(l0, x)) -> Ok(l0, L.Line.evict(x, w)):
  match x:
    case L.Line{+l, rev, room, o}:
      +s = {L.Link.side(l, w) : L.Side}
      +y = {L.Evicted{L.Link.set(l, w, L.Side.with_drops(s, Nil{})), L.Side.view(s), Nil{}, L.Link.cap(l), Nil{}} : L.Evicted}
      evict.line(L.Evicted.all(L.Side.drops(s), w, y), l0, w, rev, room, o, evict.all(L.Side.drops(s), y, l0, w, Gr9.then(l0, l, L.Link.set(l, w, L.Side.with_drops(s, Nil{})), h, Gr9.set(l, w, L.Side.with_drops(s, Nil{})))))

# The start and the message
# -------------------------

def start.last(b: Bool, +x: L.Line, +l0: L.Link, +w: L.Who, h: Ok(l0, x)) -> Ok(l0, L.Line.last(b, x, w)):
  match b:
    case True{}:
      evict(x, l0, w, h)
    case False{}:
      h

def start.if(b: Bool, x: L.Line, +l0: L.Link, +w: L.Who, h: Ok(l0, x)) -> Gr9.On(l0, Pp9.Launch.link(L.Line.start.if(b, x, w))):
  match b x:
    case True{} L.Line{+l, _, _, _}:
      Gr9.then(l0, l, L.Link.set(l, w, L.Side.with_runs(L.Link.side(l, w), True{})), h, Gr9.set(l, w, L.Side.with_runs(L.Link.side(l, w), True{})))
    case False{} L.Line{_, _, _, _}:
      h

def launch.if(b: Bool, +l: L.Link, +w: L.Who) -> Gr9.On(l, Pp9.Launch.link(L.Link.launch.if(b, l, w))):
  match b:
    case True{}:
      +x = {L.Line{l, Nil{}, L.Link.cap(l), L.Wait.is_none(L.Side.wait(L.Link.side(l, w)))} : L.Line}
      +y = {L.Link.line(w, x) : L.Line}
      start.if(L.Line.is_over(y), L.Line.last(L.Line.is_over(y), y, w), l, w, start.last(L.Line.is_over(y), y, l, w, line(l, w, x, Gr9.self(l))))
    case False{}:
      Gr9.self(l)

# LAW: a role that starts, or not
def launch(+l: L.Link, +w: L.Who) -> Gr9.On(l, Pp9.Launch.link(L.Link.launch(l, w))):
  launch.if(L.Link.is_ready(l, w), l, w)

def ask_said.is(l: L.Link) -> {L.Link.names(L.Link.ask_said(l)) == L.Link.names(l) : L.Supply}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def said.end(x: L.Said, y: L.Rest, +l: L.Link, h: Gr9.On(l, Rest.link(y))) -> Gr9.On(l, Pp9.Out.link(L.Said.end(x, y))):
  match x y:
    case L.Said{_, _} L.Rest{+k, _}:
      Gr9.then(l, k, L.Link.ask_said(k), h, like(k, L.Link.ask_said(k), ask_said.is(k)))

def out(x: L.Line, +l0: L.Link, +b: Bool, h: Ok(l0, x)) -> Gr9.On(l0, Pp9.Out.link(L.Line.out(x, b))):
  match x:
    case L.Line{+l, +rev, _, _}:
      +o = {Bool.not(L.News.is_some(L.Side.news(L.Link.side(l, L.Who.out{})))) : Bool}
      said.end(L.Puts.tell(rev, L.Said{Nil{}, Nil{}}), L.Rest.all(L.Link.rest(L.Link.main(l), l, b), o), l0, rest.all(L.Link.rest(L.Link.main(l), l, b), o, l0, Gr9.then(l0, l, Rest.link(L.Link.rest(L.Link.main(l), l, b)), h, rest(L.Link.main(l), l, b))))

# LAW: a message to the outside
def out_of(+l: L.Link, +b: Bool) -> Gr9.On(l, Pp9.Out.link(L.Link.out_of(l, b))):
  +x = {L.Line{l, Nil{}, L.Link.cap(l), True{}} : L.Line}
  +y = {L.Line.evict(x, L.Who.out{}) : L.Line}
  out(L.Link.line(L.Who.out{}, y), l, b, line(l, L.Who.out{}, y, evict(x, l, L.Who.out{}, Gr9.self(l))))
