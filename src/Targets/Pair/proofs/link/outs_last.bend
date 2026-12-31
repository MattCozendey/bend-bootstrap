# The message of a pair that rests, in the numbers of outs.bend and held.bend
# ===========================================================================
#
# After the message the outside has less calls, or as many and less blocks, or as many of both, and then the pair waits or main is woken next.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./goes.bend as G
import ./goes_end.bend as Ge
import ./outs.bend as Tu
import ./outs_less.bend as Le0
import ./outs_row.bend as O
import ./held.bend as H

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def out() -> L.Who:
  L.Who.out{}

# The blocks that the outside gives up
# ------------------------------------

def Cells(cells: L.Us(), +t: L.Dict(U32), +s: L.Dict(U32)) -> Data:
  match cells:
    case Nil{}:
      {s == t : L.Dict(U32)}
    case Con{_, _}:
      Tu.Le(1n+H.num(H.top(), s), H.num(H.top(), t))

# t: the blocks at first
def Gone(+t: L.Dict(U32), x: L.Evicted) -> Data:
  match x:
    case L.Evicted{+m, view, cells, _, _}:
      +s = {L.View.has(view) : L.Dict(U32)}
      K.P2({H.has(m) == s : L.Dict(U32)}, Cells(cells, t, s))

def set.has(l: L.Link, -s: L.Side) -> {H.has(L.Link.set(l, out(), s)) == L.View.has(L.Side.view(s)) : L.Dict(U32)}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def viewed(s: L.Side, -v: L.View) -> {L.View.has(L.Side.view(L.Side.with_view(s, v))) == L.View.has(v) : L.Dict(U32)}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def drops.has(s: L.Side, -x: L.Us()) -> {L.View.has(L.Side.view(L.Side.with_drops(s, x))) == L.View.has(L.Side.view(s)) : L.Dict(U32)}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def news.has(s: L.Side, -x: L.News) -> {L.View.has(L.Side.view(L.Side.with_news(s, x))) == L.View.has(L.Side.view(s)) : L.Dict(U32)}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def unheard.has(s: L.Side) -> {L.View.has(L.Side.view(L.Side.unheard(s))) == L.View.has(L.Side.view(s)) : L.Dict(U32)}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def bury.has(x: Maybe<&2, L.Shape>, l: L.Link, -n: U32) -> {H.has(L.Link.bury(x, l, n)) == H.has(l) : L.Dict(U32)}:
  match x l:
    case Some{L.Shape{_, _, _}} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}
    case None{} _:
      {==}

def settle.has(b: Bool, +l: L.Link, +n: U32) -> {H.has(L.Link.settle.if(b, l, n)) == H.has(l) : L.Dict(U32)}:
  match b:
    case True{}:
      {==}
    case False{}:
      bury.has(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), l, n)

def unheld.has(b: Bool, +l: L.Link, +n: U32) -> {H.has(L.Link.unheld.if(b, l, n)) == H.has(l) : L.Dict(U32)}:
  match b:
    case True{}:
      {==}
    case False{}:
      settle.has(L.Link.holds(l, L.Who.one{}, n) || L.Link.holds(l, L.Who.two{}, n) || L.Link.holds(l, L.Who.out{}, n), l, n)

def drop.has(v: L.View, -n: U32, -k: U32) -> {L.View.has(L.View.drop(v, True{}, n, k)) == Tr.Tree.del(~U32, L.View.has(v), n) : L.Dict(U32)}:
  match v:
    case L.View{_, _, _}:
      {==}

def is.some(-m: Maybe<&2, U32>, +k: U32, e: {m == Some{k} : Maybe<&2, U32>}) -> So(Maybe.is_some(&2, U32, m)):
  %Equal.sym(Maybe<&2, U32>, m, Some{k}, e) : So(Maybe.is_some(&2, U32, _))
  {==}

# one more goes
def less(cells: L.Us(), +t: L.Dict(U32), +s: L.Dict(U32), +n: U32, +g: So(Maybe.is_some(&2, U32, Tr.Tree.get(~U32, s, n))), h: Cells(cells, t, s)) -> Tu.Le(1n+H.num(H.top(), Tr.Tree.del(~U32, s, n)), H.num(H.top(), t)):
  match cells:
    case Nil{}:
      %h : Tu.Le(1n+H.num(H.top(), Tr.Tree.del(~U32, s, n)), H.num(H.top(), _))
      H.del.less(H.top(), s, n, H.top.is(n), g)
    case Con{_, _}:
      K.le.trans(1n+H.num(H.top(), Tr.Tree.del(~U32, s, n)), 1n+H.num(H.top(), s), H.num(H.top(), t), H.del.le(H.top(), s, n), h)

# s2 is s by another name: the two are changed here, where they are variables, or the kernel counts the blocks
def cells.put(+c: U32, +cells: L.Us(), +t: L.Dict(U32), +s: L.Dict(U32), +s2: L.Dict(U32), e: {s == s2 : L.Dict(U32)}, h: Tu.Le(1n+H.num(H.top(), s), H.num(H.top(), t))) -> Cells(Con{c, cells}, t, s2):
  %e : Cells(Con{c, cells}, t, _)
  h

def add(c: Maybe<&2, U32>, b: Bool, x: L.Evicted, +n: U32, +t: L.Dict(U32), +e: {L.View.of(L.Evicted.view(x), n) == c : Maybe<&2, U32>}, h: Gone(t, x)) -> Gone(t, L.Evicted.add(c, b, x, out(), n)):
  match c b x h:
    case None{} _ L.Evicted{_, _, _, _, _} +h0:
      h0
    case Some{_} False{} L.Evicted{_, _, _, _, _} +h0:
      h0
    case Some{+k} True{} L.Evicted{+m, +view, +cells, _, _} Tuple{_, h2}:
      +v = {L.View.drop(view, True{}, n, k) : L.View}
      +s = {L.Side.with_view(L.Link.side(m, out()), v) : L.Side}
      +m2 = {L.Link.set(m, out(), s) : L.Link}
      Tuple{Equal.trans(L.Dict(U32), H.has(L.Link.unheld(m2, n)), H.has(m2), L.View.has(v), unheld.has(L.Shape.is_used(Tr.Tree.get(~L.Shape, L.Link.shapes(m2), n)), m2, n),
          Equal.trans(L.Dict(U32), H.has(m2), L.View.has(L.Side.view(s)), L.View.has(v), set.has(m, s), viewed(L.Link.side(m, out()), v))),
        cells.put(k, cells, t, L.View.has(v), L.View.has(L.View.drop(view, L.Who.is_same(out(), L.Who.out{}), n, k)), {==}, (%Equal.sym(L.Dict(U32), L.View.has(v), Tr.Tree.del(~U32, L.View.has(view), n), drop.has(view, n, k)) : Tu.Le(1n+H.num(H.top(), _), H.num(H.top(), t)); less(cells, t, L.View.has(view), n, is.some(L.View.of(view, n), k, e), h2)))}

def all(ns: L.Us(), +x: L.Evicted, +t: L.Dict(U32), h: Gone(t, x)) -> Gone(t, L.Evicted.all(ns, out(), x)):
  match ns:
    case Nil{}:
      h
    case Con{+n, +rest}:
      +b = {Nat.is_le(5n, L.Evicted.room(x)) : Bool}
      +c = {L.View.of(L.Evicted.view(x), n) : Maybe<&2, U32>}
      all(rest, L.Evicted.add(c, b, x, out(), n), t, add(c, b, x, n, t, {==}, h))

# l: the link before
def Fewer(-l: L.Link, x: L.Line) -> Data:
  match x:
    case L.Line{m, rev, _, _}:
      G.Alt<K.P2({rev == Nil{} : List<&2, L.Put>}, {H.has(m) == H.has(l) : L.Dict(U32)}), Tu.Le(1n+H.of(m), H.of(l))>

def lined(x: L.Evicted, +l: L.Link, -room: Nat, -o: Bool, h: Gone(H.has(l), x)) -> Fewer(l, L.Evicted.line(x, out(), Nil{}, room, o)):
  match x h:
    case L.Evicted{+m, +view, Nil{}, _, +left} Tuple{+a, b}:
      +s = {L.Side.with_drops(L.Link.side(m, out()), left) : L.Side}
      G.Alt.l{Tuple{{==}, Equal.trans(L.Dict(U32), H.has(L.Link.set(m, out(), s)), H.has(m), H.has(l), Equal.trans(L.Dict(U32), H.has(L.Link.set(m, out(), s)), L.View.has(L.Side.view(s)), H.has(m), set.has(m, s), drops.has(L.Link.side(m, out()), left)), Equal.trans(L.Dict(U32), H.has(m), L.View.has(view), H.has(l), a, b))}}
    case L.Evicted{+m, +view, Con{_, _}, _, +left} Tuple{+a, b}:
      +s = {L.Side.with_drops(L.Link.side(m, out()), left) : L.Side}
      G.Alt.r{(%Equal.sym(L.Dict(U32), H.has(L.Link.set(m, out(), s)), L.View.has(view), Equal.trans(L.Dict(U32), H.has(L.Link.set(m, out(), s)), H.has(m), L.View.has(view), Equal.trans(L.Dict(U32), H.has(L.Link.set(m, out(), s)), L.View.has(L.Side.view(s)), H.has(m), set.has(m, s), drops.has(L.Link.side(m, out()), left)), a)) : Tu.Le(1n+H.num(H.top(), _), H.of(l)); b)}

def evict(+l: L.Link, +room: Nat, -o: Bool) -> Fewer(l, L.Line.evict(L.Line{l, Nil{}, room, o}, out())):
  +s = {L.Link.side(l, out()) : L.Side}
  +t = {L.Side.with_drops(s, Nil{}) : L.Side}
  +x = {L.Evicted{L.Link.set(l, out(), t), L.Side.view(s), Nil{}, L.Link.cap(l), Nil{}} : L.Evicted}
  lined(L.Evicted.all(L.Side.drops(s), out(), x), l, room, o, all(L.Side.drops(s), x, H.has(l), Tuple{Equal.trans(L.Dict(U32), H.has(L.Link.set(l, out(), t)), L.View.has(L.Side.view(t)), L.View.has(L.Side.view(s)), set.has(l, t), drops.has(s, Nil{})), {==}}))

# A row that is not empty at first
# --------------------------------

# it does something, or leaves the calls and the blocks as they are
def Like(-x: L.Line, -y: L.Line) -> Data:
  K.P2({L.Link.calls(L.Line.link(y)) == L.Link.calls(L.Line.link(x)) : Tu.Calls()}, {H.has(L.Line.link(y)) == H.has(L.Line.link(x)) : L.Dict(U32)})

def Row(+t: Nat, -x: L.Line, +y: L.Line) -> Data:
  G.Alt<So(O.moved(t, y)), Like(x, y)>

def RowM(+t: Nat, -x: L.Line, m: Maybe<&2, L.Line>) -> Data:
  match m:
    case Some{+z}:
      Row(t, x, z)
    case None{}:
      Unit

def like.of(-x: L.Line, +y: L.Line, h: Like(x, y)) -> {Tu.of(L.Line.link(y)) == Tu.of(L.Line.link(x)) : Nat}:
  match h:
    case Tuple{a, _}:
      Equal.cong(Tu.Calls(), Nat, z => Tu.total(z), L.Link.calls(L.Line.link(y)), L.Link.calls(L.Line.link(x)), a)

def entry(m: Maybe<&2, L.Line>, +t: Nat, +x: L.Line, +y: L.Line, +g: Tu.Le(Tu.of(L.Line.link(x)), t), h: Row(t, x, y), +a: O.Cost(y, m)) -> RowM(t, x, m):
  match m h a:
    case None{} _ _:
      Unit{}
    case Some{+z} G.Alt.l{i} +a0:
      G.Alt.l{O.stays(t, Some{z}, y, a0, i)}
    case Some{+z} G.Alt.r{+i} G.Alt.l{s}:
      G.Alt.l{O.back(t, y, z, s, (%Equal.sym(Nat, Tu.of(L.Line.link(y)), Tu.of(L.Line.link(x)), like.of(x, y, i)) : Tu.Le(_, t); g))}
    case Some{+z} G.Alt.r{+i} G.Alt.r{e}:
      G.Alt.r{(%Equal.sym(L.Line, z, y, e) : Like(x, _); i)}

def WentR(+t: Nat, -x: L.Line, g: L.Went) -> Data:
  match g:
    case L.Went{+y, _}:
      Row(t, x, y)

def TakenR(+t: Nat, -x: L.Line, g: L.Taken) -> Data:
  match g:
    case L.Taken{+y, _}:
      Row(t, x, y)

def next(m: Maybe<&2, L.Line>, +t: Nat, -x: L.Line, -y: L.Line, -rest: L.Us(), -more: L.Line -> L.Went, h: Row(t, x, y), a: RowM(t, x, m), ih: @+z: L.Line -> Row(t, x, z) -> WentR(t, x, more(z))) -> WentR(t, x, L.Went.next(m, y, rest, more)):
  match m:
    case Some{+z}:
      ih(z)(a)
    case None{}:
      h

def go(cs: L.Us(), +t: Nat, +d: L.What, +x: L.Line, +y: L.Line, +g: Tu.Le(Tu.of(L.Line.link(x)), t), +h: Row(t, x, y)) -> WentR(t, x, L.Line.go(cs, d, out(), y)):
  match cs:
    case Nil{}:
      h
    case Con{+c, +rest}:
      +m = {L.Line.one(d, out(), y, c) : Maybe<&2, L.Line>}
      next(m, t, x, y, Con{c, rest}, z => L.Line.go(rest, d, out(), z), h, entry(m, t, x, y, g, h, O.one(d, y, c, L.Link.call(L.Line.link(y), c), {==})), +z => a => go(rest, t, d, x, z, g, a))

def done(+t: Nat, -x: L.Line, g: L.Went, h: WentR(t, x, g)) -> TakenR(t, x, L.Went.done(g)):
  match g:
    case L.Went{_, _}:
      h

def late(+t: Nat, +x: L.Line, g: L.Went, +q: L.Us(), +d: L.What, +i: Tu.Le(Tu.of(L.Line.link(x)), t), h: WentR(t, x, g)) -> TakenR(t, x, L.Went.late(g, q, d, out())):
  match g:
    case L.Went{+y, Nil{}}:
      done(t, x, L.Line.go(List.reverse(&2, U32, q), d, out(), y), go(List.reverse(&2, U32, q), t, d, x, y, i, h))
    case L.Went{_, Con{_, _}}:
      h

def queue(b: Bool, q: L.Queue, +t: Nat, +x: L.Line, +y: L.Line, +d: L.What, +i: Tu.Le(Tu.of(L.Line.link(x)), t), h: Row(t, x, y)) -> TakenR(t, x, L.Line.queue.if(b, q, y, d, out())):
  match b q:
    case True{} L.Queue{+todo, +more}:
      late(t, x, L.Line.go(todo, d, out(), y), more, d, i, go(todo, t, d, x, y, i, h))
    case False{} L.Queue{_, _}:
      h

def keep(+t: Nat, +x: L.Line, y: L.Line, +n: L.News, h: Row(t, x, y)) -> Row(t, x, L.Line.keep(y, out(), n)):
  match y h:
    case +y0 G.Alt.l{i}:
      G.Alt.l{O.stay.keep(t, y0, n, i)}
    case L.Line{+l, _, _, _} G.Alt.r{Tuple{a, b}}:
      +s = {L.Link.side(l, out()) : L.Side}
      +ns = {L.News.join(n, L.Side.news(s)) : L.News}
      +m = {L.Link.set(l, out(), L.Side.with_news(s, ns)) : L.Link}
      G.Alt.r{Tuple{Equal.trans(Tu.Calls(), L.Link.calls(m), L.Link.calls(l), L.Link.calls(L.Line.link(x)), Equal.sym(Tu.Calls(), L.Link.calls(l), L.Link.calls(m), Le0.set.calls(l, out(), L.Side.with_news(s, ns))), a),
        Equal.trans(L.Dict(U32), H.has(m), H.has(l), H.has(L.Line.link(x)), Equal.trans(L.Dict(U32), H.has(m), L.View.has(L.Side.view(L.Side.with_news(s, ns))), H.has(l), set.has(l, L.Side.with_news(s, ns)), news.has(s, ns)), b)}}

def cancels(+t: Nat, +x: L.Line, g: L.Taken, +a: L.Queue, +s: L.Queue, h: TakenR(t, x, g)) -> Row(t, x, L.Taken.cancels(g, out(), a, s)):
  match g:
    case L.Taken{+y, +c}:
      keep(t, x, y, L.News{a, s, c}, h)

def answers(+t: Nat, +x: L.Line, g: L.Taken, +s: L.Queue, +c: L.Queue, +i: Tu.Le(Tu.of(L.Line.link(x)), t), h: TakenR(t, x, g)) -> Row(t, x, L.Taken.answers(g, out(), s, c)):
  match g:
    case L.Taken{+y, +a}:
      cancels(t, x, L.Line.queue.if(L.Line.is_over(y), c, y, L.What.cancel{}, out()), a, s, queue(L.Line.is_over(y), c, t, x, y, L.What.cancel{}, i, h))

def submits(+t: Nat, +x: L.Line, g: L.Taken, +a: L.Queue, +c: L.Queue, +i: Tu.Le(Tu.of(L.Line.link(x)), t), h: TakenR(t, x, g)) -> Row(t, x, L.Taken.submits(g, out(), a, c)):
  match g:
    case L.Taken{+y, +s}:
      +b = {L.Line.is_over(y) || L.Wait.is_any(L.Side.wait(L.Link.side(L.Line.link(y), out()))) : Bool}
      answers(t, x, L.Line.queue.if(b, a, y, L.What.answer{}, out()), s, c, i, queue(b, a, t, x, y, L.What.answer{}, i, h))

def first(+t: Nat, +x: L.Line, g: L.Went, n: L.News, +i: Tu.Le(Tu.of(L.Line.link(x)), t), h: WentR(t, x, g)) -> Row(t, x, L.Went.first(g, out(), n)):
  match g n:
    case L.Went{+y, Nil{}} L.News{+a, +s, +c}:
      submits(t, x, L.Line.queue(s, y, L.What.submit{}, out()), a, c, i, queue(True{}, s, t, x, y, L.What.submit{}, i, h))
    case L.Went{+y, Con{_, _}} +all:
      keep(t, x, y, all, h)

# LAW
def row(+t: Nat, +fs: L.Us(), +n: L.News, +x: L.Line, +i: Tu.Le(Tu.of(L.Line.link(x)), t)) -> Row(t, x, L.Went.first(L.Line.go(fs, L.What.answer{}, out(), x), out(), n)):
  first(t, x, L.Line.go(fs, L.What.answer{}, out(), x), n, i, go(fs, t, L.What.answer{}, x, x, i, G.Alt.r{Tuple{{==}, {==}}}))
