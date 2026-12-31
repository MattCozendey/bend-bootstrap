# What a row of main does with its queues
# =======================================
#
# Either a command ended the wait of main, or the row is as it was: each entry said nothing.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./every.bend as Ev
import ./atoms.bend as At
import ./goes.bend as G

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# A row that ended the wait
# -------------------------

def Overs(m: Maybe<&2, L.Line>) -> Data:
  match m:
    case Some{z}:
      So(L.Line.is_over(z))
    case None{}:
      Unit

def or.l(a: Bool, b: Bool, h: So(a)) -> So(a || b):
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} _:
      K.ff(So(False{} || b), h)

def or.r(a: Bool, b: Bool, h: So(b)) -> So(a || b):
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      K.ff(So(False{} || False{}), h)

def with.over(x: L.Line, -m: L.Link, h: So(L.Line.is_over(x))) -> So(L.Line.is_over(L.Line.with_link(x, m))):
  match x:
    case L.Line{_, _, _, _}:
      h

def short.over(b: Bool, x: L.Line, -ends: Bool, -f: L.Link -> L.Link, -p: L.Put, h: So(L.Line.is_over(x) || ends)) -> Overs(L.Line.short.if(b, x, ends, f, p)):
  match b x:
    case True{} L.Line{_, _, _, _}:
      h
    case False{} L.Line{_, _, _, _}:
      Unit{}

def long.over(c: Maybe<&2, L.Cut>, b: Bool, x: L.Line, -ends: Bool, -w: L.Who, -n: U32, -f: L.Link -> L.Link, -p: U32 -> List<&2, Ro.Slice<L.Body>> -> L.Put, -none: L.Line -> Maybe<&2, L.Line>, h: So(L.Line.is_over(x) || ends), i: Overs(none(x))) -> Overs(L.Line.long(c, b, x, ends, w, n, f, p, none)):
  match c b x:
    case Some{L.Cut{_, _, _}} _ L.Line{_, _, _, _}:
      h
    case None{} True{} L.Line{_, _, _, _}:
      i
    case None{} False{} L.Line{_, _, _, _}:
      Unit{}

# what is over stays over
def submit.over(b: Bool, +x: L.Line, +w: L.Who, +c: U32, +y: L.Call, +h: So(L.Line.is_over(x))) -> Overs(L.Line.submit(b, x, w, c, y)):
  match b:
    case False{}:
      h
    case True{}:
      long.over(L.Link.cut(L.Line.link(x), w, L.Call.node(y), L.Line.room(x)), L.Line.is_empty(x), x, True{}, w, L.Call.node(y), l => L.Link.away(L.Link.edit(l, c, z => L.Call.with_runs(z, L.Runs.at{w})), w, L.Call.root(y), c),
        cell => ss => L.Put.call{L.Root.ticket(L.Call.root(y), L.Line.link(x)), c, cell, ss}, z => Some{L.Line.with_link(z, L.Link.no(L.Link.free(L.Line.link(x), c), c))}, or.l(L.Line.is_over(x), True{}, h), with.over(x, L.Link.no(L.Link.free(L.Line.link(x), c), c), h))

def cancel.over(b: Bool, +x: L.Line, +c: U32, +h: So(L.Line.is_over(x))) -> Overs(L.Line.cancel(b, x, c)):
  match b:
    case False{}:
      h
    case True{}:
      short.over(L.Line.is_empty(x) || Nat.is_le(16n, L.Line.room(x)), x, False{}, l => L.Link.tidy(L.Link.over(l, c), c), L.Put.stop{c}, or.l(L.Line.is_over(x), False{}, h))

# ends: whether it ends the wait when it goes in
def answer.over(b: Bool, a: L.Answer, +x: L.Line, +ends: Bool, +w: L.Who, +c: U32, +t: U32, +h: So(L.Line.is_over(x) || ends), k: Overs(Some{x})) -> Overs(L.Line.answer(b, a, x, ends, w, c, t)):
  match b a:
    case False{} _:
      k
    case True{} L.Answer.none{}:
      k
    case True{} L.Answer.local{}:
      short.over(L.Line.is_empty(x) || Nat.is_le(16n, L.Line.room(x)), x, ends, l => L.Link.close(l, c), L.Put.local{t}, h)
    case True{} L.Answer.value{+n}:
      long.over(L.Link.cut(L.Line.link(x), w, n, L.Line.room(x)), L.Line.is_empty(x), x, ends, w, n, l => L.Link.close(l, c), cell => ss => L.Put.value{t, cell, ss}, z => L.Line.short(z, ends, l => L.Link.close(l, c), L.Put.local{t}), h,
        short.over(L.Line.is_empty(x) || Nat.is_le(16n, L.Line.room(x)), x, ends, l => L.Link.close(l, c), L.Put.local{t}, h))

def one.over(d: L.What, +w: L.Who, +x: L.Line, +c: U32, +y: L.Call, +h: So(L.Line.is_over(x))) -> Overs(L.Line.one.of(d, w, x, c, y)):
  match d:
    case L.What.submit{}:
      submit.over(L.Runs.is_new(L.Call.runs(y), w), x, w, c, y, h)
    case L.What.cancel{}:
      cancel.over(L.Runs.is_stop(L.Call.runs(y), w), x, c, h)
    case L.What.answer{}:
      +e = {L.Side.ends(L.Link.side(L.Line.link(x), w), c) : Bool}
      answer.over(L.Call.is_open(y) && L.Who.is_same(L.Call.from(y), w), L.Call.answer(y), x, e, w, c, L.Call.t(y), or.l(L.Line.is_over(x), e, h), h)

def Went.over(g: L.Went) -> Data:
  match g:
    case L.Went{x, _}:
      So(L.Line.is_over(x))

def Taken.over(g: L.Taken) -> Data:
  match g:
    case L.Taken{x, _}:
      So(L.Line.is_over(x))

def next.over(m: Maybe<&2, L.Line>, -x: L.Line, -all: L.Us(), -more: L.Line -> L.Went, h: So(L.Line.is_over(x)), a: Overs(m), ih: @+z: L.Line -> So(L.Line.is_over(z)) -> Went.over(more(z))) -> Went.over(L.Went.next(m, x, all, more)):
  match m:
    case Some{+z}:
      ih(z)(a)
    case None{}:
      h

def go.over(cs: L.Us(), +d: L.What, +w: L.Who, +x: L.Line, +h: So(L.Line.is_over(x))) -> Went.over(L.Line.go(cs, d, w, x)):
  match cs:
    case Nil{}:
      h
    case Con{+c, +rest}:
      next.over(L.Line.one(d, w, x, c), x, Con{c, rest}, y => L.Line.go(rest, d, w, y), h, one.over(d, w, x, c, L.Link.call(L.Line.link(x), c), h), +z => a => go.over(rest, d, w, z, a))

def done.over(g: L.Went, h: Went.over(g)) -> Taken.over(L.Went.done(g)):
  match g:
    case L.Went{_, _}:
      h

def late.over(g: L.Went, +late: L.Us(), +d: L.What, +w: L.Who, h: Went.over(g)) -> Taken.over(L.Went.late(g, late, d, w)):
  match g:
    case L.Went{+x, Nil{}}:
      done.over(L.Line.go(List.reverse(&2, U32, late), d, w, x), go.over(List.reverse(&2, U32, late), d, w, x, h))
    case L.Went{_, Con{_, _}}:
      h

def queue.over(b: Bool, q: L.Queue, +x: L.Line, +d: L.What, +w: L.Who, h: So(L.Line.is_over(x))) -> Taken.over(L.Line.queue.if(b, q, x, d, w)):
  match b q:
    case True{} L.Queue{+todo, +late}:
      late.over(L.Line.go(todo, d, w, x), late, d, w, go.over(todo, d, w, x, h))
    case False{} L.Queue{_, _}:
      h

def keep.over(x: L.Line, -w: L.Who, -n: L.News, h: So(L.Line.is_over(x))) -> So(L.Line.is_over(L.Line.keep(x, w, n))):
  match x:
    case L.Line{_, _, _, _}:
      h

def cancels.over(t: L.Taken, -w: L.Who, -a: L.Queue, -s: L.Queue, h: Taken.over(t)) -> So(L.Line.is_over(L.Taken.cancels(t, w, a, s))):
  match t:
    case L.Taken{+x, +c}:
      keep.over(x, w, L.News{a, s, c}, h)

def answers.over(t: L.Taken, +w: L.Who, -s: L.Queue, +c: L.Queue, h: Taken.over(t)) -> So(L.Line.is_over(L.Taken.answers(t, w, s, c))):
  match t:
    case L.Taken{+x, +a}:
      cancels.over(L.Line.queue.if(L.Line.is_over(x), c, x, L.What.cancel{}, w), w, a, s, queue.over(L.Line.is_over(x), c, x, L.What.cancel{}, w, h))

def submits.over(t: L.Taken, +w: L.Who, +a: L.Queue, +c: L.Queue, h: Taken.over(t)) -> So(L.Line.is_over(L.Taken.submits(t, w, a, c))):
  match t:
    case L.Taken{+x, +s}:
      +b = {L.Line.is_over(x) || L.Wait.is_any(L.Side.wait(L.Link.side(L.Line.link(x), w))) : Bool}
      answers.over(L.Line.queue.if(b, a, x, L.What.answer{}, w), w, s, c, queue.over(b, a, x, L.What.answer{}, w, h))

def first.over(g: L.Went, +w: L.Who, n: L.News, h: Went.over(g)) -> So(L.Line.is_over(L.Went.first(g, w, n))):
  match g n:
    case L.Went{+x, Nil{}} L.News{+a, +s, +c}:
      submits.over(L.Line.queue(s, x, L.What.submit{}, w), w, a, c, queue.over(True{}, s, x, L.What.submit{}, w, h))
    case L.Went{+x, Con{_, _}} +all:
      keep.over(x, w, all, h)
