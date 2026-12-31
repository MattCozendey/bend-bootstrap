# What a row for the outside does with its queues
# ===============================================
#
# Either the row says something, or less can be said of the calls than before (a call that is too long goes back), or all is as it was.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./sizes.bend as Sz
import ./turns.bend as Tu
import ./lessens.bend as Le0
import ./tally_row.bend as Tw
import ./goes.bend as G
import ./goes_row.bend as R

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# A row that did something
# ------------------------

def Put.says(p: L.Put) -> Bool:
  match p:
    case L.Put.say{_}:
      False{}
    case L.Put.evict{Nil{}}:
      False{}
    case L.Put.evict{Con{_, _}}:
      True{}
    case L.Put.call{_, _, _, _}:
      True{}
    case L.Put.stop{_}:
      True{}
    case L.Put.value{_, _, _}:
      True{}
    case L.Put.local{_}:
      True{}

def says(ps: List<&2, L.Put>) -> Bool:
  match ps:
    case Nil{}:
      False{}
    case Con{p, rest}:
      Put.says(p) || says(rest)

# t: the turns before the row
def moved(+t: Nat, x: L.Line) -> Bool:
  match x:
    case L.Line{l, rev, _, _}:
      says(rev) || Nat.is_lt(Sz.turns(l), t)

def Moves(+t: Nat, m: Maybe<&2, L.Line>) -> Data:
  match m:
    case Some{z}:
      So(moved(t, z))
    case None{}:
      Unit

def only(b: Bool, h: So(False{} || b)) -> So(b):
  match b:
    case True{}:
      {==}
    case False{}:
      K.ff(So(False{}), h)

def down(b: Bool, +n: Nat, +m: Nat, +t: Nat, g: Tu.Le(m, n), h: So(b || Nat.is_lt(n, t))) -> So(b || Nat.is_lt(m, t)):
  match b:
    case True{}:
      R.or.l(True{}, Nat.is_lt(m, t), {==})
    case False{}:
      R.or.r(False{}, Nat.is_lt(m, t), K.le.lt.lt(m, n, t, g, only(Nat.is_lt(n, t), h)))

# another link of which not more can be said
def with.moved(+t: Nat, x: L.Line, +m: L.Link, d: Le0.Down(L.Line.link(x), m), h: So(moved(t, x))) -> So(moved(t, L.Line.with_link(x, m))):
  match x d:
    case L.Line{+l, +rev, _, _} Tuple{_, u}:
      down(says(rev), Sz.turns(l), Sz.turns(m), t, Tu.total.le(L.Link.calls(m), L.Link.calls(l), u), h)

def short.moved(+t: Nat, b: Bool, x: L.Line, -ends: Bool, f: L.Link -> L.Link, +p: L.Put, h: So(Put.says(p))) -> Moves(t, L.Line.short.if(b, x, ends, f, p)):
  match b x:
    case True{} L.Line{+l, +rev, _, _}:
      R.or.l(Put.says(p) || says(rev), Nat.is_lt(Sz.turns(f(l)), t), R.or.l(Put.says(p), says(rev), h))
    case False{} L.Line{_, _, _, _}:
      Unit{}

def long.moved(+t: Nat, c: Maybe<&2, L.Cut>, b: Bool, x: L.Line, -ends: Bool, +w: L.Who, +n: U32, f: L.Link -> L.Link, p: U32 -> List<&2, Ro.Slice<L.Body>> -> L.Put, -none: L.Line -> Maybe<&2, L.Line>, h: @+k: U32 -> @+ss: List<&2, Ro.Slice<L.Body>> -> So(Put.says(p(k)(ss))), i: Moves(t, none(x))) ->
  Moves(t, L.Line.long(c, b, x, ends, w, n, f, p, none)):
  match c b x:
    case Some{L.Cut{+view, +ss, _}} _ L.Line{+l, +rev, _, _}:
      +k = {L.View.cell(view, n) : U32}
      +qs = {List.reverse(&2, Ro.Slice<L.Body>, ss) : List<&2, Ro.Slice<L.Body>>}
      +q = {p(k)(qs) : L.Put}
      R.or.l(Put.says(q) || says(rev), Nat.is_lt(Sz.turns(f(L.Link.set(l, w, L.Side.with_view(L.Link.side(l, w), view)))), t), R.or.l(Put.says(q), says(rev), h(k)(qs)))
    case None{} True{} L.Line{_, _, _, _}:
      i
    case None{} False{} L.Line{_, _, _, _}:
      Unit{}

# the link after a call that is too long
def gone(+l: L.Link, +c: U32) -> L.Link:
  L.Link.no(L.Link.free(l, c), c)

# One entry
# ---------

def stay.submit(b: Bool, +t: Nat, +w: L.Who, +x: L.Line, +c: U32, +y: L.Call, +h: So(moved(t, x))) -> Moves(t, L.Line.submit(b, x, w, c, y)):
  match b:
    case False{}:
      h
    case True{}:
      +l = {L.Line.link(x) : L.Link}
      long.moved(t, L.Link.cut(l, w, L.Call.node(y), L.Line.room(x)), L.Line.is_empty(x), x, True{}, w, L.Call.node(y), k => L.Link.away(L.Link.edit(k, c, z => L.Call.with_runs(z, L.Runs.at{w})), w, L.Call.root(y), c), cell => ss => L.Put.call{L.Root.ticket(L.Call.root(y), l), c, cell, ss},
        z => Some{L.Line.with_link(z, gone(l, c))}, +k => +ss => {==}, with.moved(t, x, gone(l, c), Tw.gone(l, c), h))

def stay.cancel(b: Bool, +t: Nat, +x: L.Line, +c: U32, h: So(moved(t, x))) -> Moves(t, L.Line.cancel(b, x, c)):
  match b:
    case False{}:
      h
    case True{}:
      short.moved(t, L.Line.is_empty(x) || Nat.is_le(16n, L.Line.room(x)), x, False{}, l => L.Link.tidy(L.Link.over(l, c), c), L.Put.stop{c}, {==})

def stay.answer(b: Bool, a: L.Answer, +t: Nat, +x: L.Line, +ends: Bool, +w: L.Who, +c: U32, +k: U32, h: So(moved(t, x))) -> Moves(t, L.Line.answer(b, a, x, ends, w, c, k)):
  match b a:
    case False{} _:
      h
    case True{} L.Answer.none{}:
      h
    case True{} L.Answer.local{}:
      short.moved(t, L.Line.is_empty(x) || Nat.is_le(16n, L.Line.room(x)), x, ends, l => L.Link.close(l, c), L.Put.local{k}, {==})
    case True{} L.Answer.value{+n}:
      long.moved(t, L.Link.cut(L.Line.link(x), w, n, L.Line.room(x)), L.Line.is_empty(x), x, ends, w, n, l => L.Link.close(l, c), cell => ss => L.Put.value{k, cell, ss}, z => L.Line.short(z, ends, l => L.Link.close(l, c), L.Put.local{k}), +i => +ss => {==},
        short.moved(t, L.Line.is_empty(x) || Nat.is_le(16n, L.Line.room(x)), x, ends, l => L.Link.close(l, c), L.Put.local{k}, {==}))

# what did something stays so
def stay.one(d: L.What, +t: Nat, +w: L.Who, +x: L.Line, +c: U32, +y: L.Call, +h: So(moved(t, x))) -> Moves(t, L.Line.one.of(d, w, x, c, y)):
  match d:
    case L.What.submit{}:
      stay.submit(L.Runs.is_new(L.Call.runs(y), w), t, w, x, c, y, h)
    case L.What.cancel{}:
      stay.cancel(L.Runs.is_stop(L.Call.runs(y), w), t, x, c, h)
    case L.What.answer{}:
      stay.answer(L.Call.is_open(y) && L.Who.is_same(L.Call.from(y), w), L.Call.answer(y), t, x, L.Side.ends(L.Link.side(L.Line.link(x), w), c), w, c, L.Call.t(y), h)

# Entries that say nothing
# ------------------------

# x: an empty row
def Strong(+t: Nat, m: Maybe<&2, L.Line>) -> Data:
  match m:
    case Some{z}:
      So(moved(t, z))
    case None{}:
      {False{} == True{} : Bool}

def Step(+t: Nat, +x: L.Line, -m: Maybe<&2, L.Line>) -> Data:
  G.Alt<Strong(t, m), {m == Some{x} : Maybe<&2, L.Line>}>

def short(+t: Nat, x: L.Line, -ends: Bool, f: L.Link -> L.Link, +p: L.Put, e: So(L.Line.is_empty(x)), h: So(Put.says(p))) -> Strong(t, L.Line.short.if(L.Line.is_empty(x) || Nat.is_le(16n, L.Line.room(x)), x, ends, f, p)):
  match x:
    case L.Line{+l, Nil{}, +room, _}:
      R.or.l(Put.says(p) || False{}, Nat.is_lt(Sz.turns(f(l)), t), R.or.l(Put.says(p), False{}, h))
    case L.Line{+l, Con{+q, +r}, +room, +o}:
      K.ff(Strong(t, L.Line.short.if(False{} || Nat.is_le(16n, room), L.Line{l, Con{q, r}, room, o}, ends, f, p)), e)

def long(+t: Nat, c: Maybe<&2, L.Cut>, b: Bool, x: L.Line, -ends: Bool, +w: L.Who, +n: U32, f: L.Link -> L.Link, p: U32 -> List<&2, Ro.Slice<L.Body>> -> L.Put, -none: L.Line -> Maybe<&2, L.Line>, e: So(b), h: @+k: U32 -> @+ss: List<&2, Ro.Slice<L.Body>> -> So(Put.says(p(k)(ss))), i: Strong(t, none(x))) ->
  Strong(t, L.Line.long(c, b, x, ends, w, n, f, p, none)):
  match c b x:
    case Some{L.Cut{+view, +ss, _}} _ L.Line{+l, +rev, _, _}:
      +k = {L.View.cell(view, n) : U32}
      +qs = {List.reverse(&2, Ro.Slice<L.Body>, ss) : List<&2, Ro.Slice<L.Body>>}
      +q = {p(k)(qs) : L.Put}
      R.or.l(Put.says(q) || says(rev), Nat.is_lt(Sz.turns(f(L.Link.set(l, w, L.Side.with_view(L.Link.side(l, w), view)))), t), R.or.l(Put.says(q), says(rev), h(k)(qs)))
    case None{} True{} L.Line{_, _, _, _}:
      i
    case None{} False{} L.Line{+l, +r, +room, +o}:
      K.ff({False{} == True{} : Bool}, e)

def runs.none(r: L.Runs, -w: L.Who, h: So(L.Runs.is_new(r, w))) -> {L.Runs.is_none(r) == False{} : Bool}:
  match r:
    case L.Runs.new{_}:
      {==}
    case L.Runs.none{}:
      K.ff({True{} == False{} : Bool}, h)
    case L.Runs.at{_}:
      {==}
    case L.Runs.stop{_}:
      {==}

# less can be said of a call that goes back
def gone.spent(+l: L.Link, +c: U32, +y: L.Call, +e: {y == L.Link.call(l, c) : L.Call}, -w: L.Who, h: So(L.Runs.is_new(L.Call.runs(y), w))) -> Le0.Spent(l, gone(l, c)):
  +m = {L.Link.free(l, c) : L.Link}
  Le0.spent.then(l, m, gone(l, c), Le0.freeing(L.Call.runs(L.Link.call(l, c)), l, l, c, L.Link.call(l, c), {==}, Le0.self(l), (%e : {L.Runs.is_none(L.Call.runs(_)) == False{} : Bool}; runs.none(L.Call.runs(y), w, h)), {==}), Le0.answer(m, c))

def back(+t: Nat, x: L.Line, +m: L.Link, s: Le0.Spent(L.Line.link(x), m), g: Tu.Le(Sz.turns(L.Line.link(x)), t)) -> So(moved(t, L.Line.with_link(x, m))):
  match x s:
    case L.Line{+l, +rev, _, _} Tuple{_, u}:
      R.or.r(says(rev), Nat.is_lt(Sz.turns(m), t), K.le.lt(Sz.turns(m), t, K.le.trans(1n+Sz.turns(m), Sz.turns(l), t, u, g)))

def submit(b: Bool, +t: Nat, +x: L.Line, +w: L.Who, +c: U32, +y: L.Call, +e: So(L.Line.is_empty(x)), +g: Tu.Le(Sz.turns(L.Line.link(x)), t), +hy: {y == L.Link.call(L.Line.link(x), c) : L.Call}, +hb: {L.Runs.is_new(L.Call.runs(y), w) == b : Bool}) -> Step(t, x, L.Line.submit(b, x, w, c, y)):
  match b:
    case False{}:
      G.Alt.r{{==}}
    case True{}:
      +l = {L.Line.link(x) : L.Link}
      G.Alt.l{long(t, L.Link.cut(l, w, L.Call.node(y), L.Line.room(x)), L.Line.is_empty(x), x, True{}, w, L.Call.node(y), k => L.Link.away(L.Link.edit(k, c, z => L.Call.with_runs(z, L.Runs.at{w})), w, L.Call.root(y), c), cell => ss => L.Put.call{L.Root.ticket(L.Call.root(y), l), c, cell, ss},
        z => Some{L.Line.with_link(z, gone(l, c))}, e, +k => +ss => {==}, back(t, x, gone(l, c), gone.spent(l, c, y, hy, w, hb), g))}

def cancel(b: Bool, +t: Nat, +x: L.Line, +c: U32, +e: So(L.Line.is_empty(x))) -> Step(t, x, L.Line.cancel(b, x, c)):
  match b:
    case False{}:
      G.Alt.r{{==}}
    case True{}:
      G.Alt.l{short(t, x, False{}, l => L.Link.tidy(L.Link.over(l, c), c), L.Put.stop{c}, e, {==})}

def answer(b: Bool, a: L.Answer, +t: Nat, +x: L.Line, +ends: Bool, +w: L.Who, +c: U32, +k: U32, +e: So(L.Line.is_empty(x))) -> Step(t, x, L.Line.answer(b, a, x, ends, w, c, k)):
  match b a:
    case False{} _:
      G.Alt.r{{==}}
    case True{} L.Answer.none{}:
      G.Alt.r{{==}}
    case True{} L.Answer.local{}:
      G.Alt.l{short(t, x, ends, l => L.Link.close(l, c), L.Put.local{k}, e, {==})}
    case True{} L.Answer.value{+n}:
      G.Alt.l{long(t, L.Link.cut(L.Line.link(x), w, n, L.Line.room(x)), L.Line.is_empty(x), x, ends, w, n, l => L.Link.close(l, c), cell => ss => L.Put.value{k, cell, ss}, z => L.Line.short(z, ends, l => L.Link.close(l, c), L.Put.local{k}), e, +i => +ss => {==}, short(t, x, ends, l => L.Link.close(l, c), L.Put.local{k}, e, {==}))}

def one.of(d: L.What, +t: Nat, +w: L.Who, +x: L.Line, +c: U32, +y: L.Call, +e: So(L.Line.is_empty(x)), +g: Tu.Le(Sz.turns(L.Line.link(x)), t), +hy: {y == L.Link.call(L.Line.link(x), c) : L.Call}) -> Step(t, x, L.Line.one.of(d, w, x, c, y)):
  match d:
    case L.What.submit{}:
      submit(L.Runs.is_new(L.Call.runs(y), w), t, x, w, c, y, e, g, hy, {==})
    case L.What.cancel{}:
      cancel(L.Runs.is_stop(L.Call.runs(y), w), t, x, c, e)
    case L.What.answer{}:
      answer(L.Call.is_open(y) && L.Who.is_same(L.Call.from(y), w), L.Call.answer(y), t, x, L.Side.ends(L.Link.side(L.Line.link(x), w), c), w, c, L.Call.t(y), e)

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

def stay.go(cs: L.Us(), +t: Nat, +d: L.What, +w: L.Who, +x: L.Line, +h: So(moved(t, x))) -> Went.moved(t, L.Line.go(cs, d, w, x)):
  match cs:
    case Nil{}:
      h
    case Con{+c, +rest}:
      stay.next(t, L.Line.one(d, w, x, c), x, Con{c, rest}, y => L.Line.go(rest, d, w, y), h, stay.one(d, t, w, x, c, L.Link.call(L.Line.link(x), c), h), +z => a => stay.go(rest, t, d, w, z, a))

def stay.done(+t: Nat, g: L.Went, h: Went.moved(t, g)) -> Taken.moved(t, L.Went.done(g)):
  match g:
    case L.Went{_, _}:
      h

def stay.late(+t: Nat, g: L.Went, +q: L.Us(), +d: L.What, +w: L.Who, h: Went.moved(t, g)) -> Taken.moved(t, L.Went.late(g, q, d, w)):
  match g:
    case L.Went{+x, Nil{}}:
      stay.done(t, L.Line.go(List.reverse(&2, U32, q), d, w, x), stay.go(List.reverse(&2, U32, q), t, d, w, x, h))
    case L.Went{_, Con{_, _}}:
      h

def stay.queue(+t: Nat, b: Bool, q: L.Queue, +x: L.Line, +d: L.What, +w: L.Who, h: So(moved(t, x))) -> Taken.moved(t, L.Line.queue.if(b, q, x, d, w)):
  match b q:
    case True{} L.Queue{+todo, +more}:
      stay.late(t, L.Line.go(todo, d, w, x), more, d, w, stay.go(todo, t, d, w, x, h))
    case False{} L.Queue{_, _}:
      h

def stay.keep(+t: Nat, x: L.Line, +w: L.Who, +n: L.News, h: So(moved(t, x))) -> So(moved(t, L.Line.keep(x, w, n))):
  match x:
    case L.Line{+l, +rev, +room, +o}:
      +s = {L.Link.side(l, w) : L.Side}
      +ns = {L.News.join(n, L.Side.news(s)) : L.News}
      with.moved(t, L.Line{l, rev, room, o}, L.Link.set(l, w, L.Side.with_news(s, ns)), Le0.set(l, w, L.Side.with_news(s, ns), Le0.news(s, ns)), h)

def stay.cancels(+t: Nat, g: L.Taken, +w: L.Who, +a: L.Queue, +s: L.Queue, h: Taken.moved(t, g)) -> So(moved(t, L.Taken.cancels(g, w, a, s))):
  match g:
    case L.Taken{+x, +c}:
      stay.keep(t, x, w, L.News{a, s, c}, h)

def stay.answers(+t: Nat, g: L.Taken, +w: L.Who, +s: L.Queue, +c: L.Queue, h: Taken.moved(t, g)) -> So(moved(t, L.Taken.answers(g, w, s, c))):
  match g:
    case L.Taken{+x, +a}:
      stay.cancels(t, L.Line.queue.if(L.Line.is_over(x), c, x, L.What.cancel{}, w), w, a, s, stay.queue(t, L.Line.is_over(x), c, x, L.What.cancel{}, w, h))

def stay.submits(+t: Nat, g: L.Taken, +w: L.Who, +a: L.Queue, +c: L.Queue, h: Taken.moved(t, g)) -> So(moved(t, L.Taken.submits(g, w, a, c))):
  match g:
    case L.Taken{+x, +s}:
      +b = {L.Line.is_over(x) || L.Wait.is_any(L.Side.wait(L.Link.side(L.Line.link(x), w))) : Bool}
      stay.answers(t, L.Line.queue.if(b, a, x, L.What.answer{}, w), w, s, c, stay.queue(t, b, a, x, L.What.answer{}, w, h))

def stay.first(+t: Nat, g: L.Went, +w: L.Who, n: L.News, h: Went.moved(t, g)) -> So(moved(t, L.Went.first(g, w, n))):
  match g n:
    case L.Went{+x, Nil{}} L.News{+a, +s, +c}:
      stay.submits(t, L.Line.queue(s, x, L.What.submit{}, w), w, a, c, stay.queue(t, True{}, s, x, L.What.submit{}, w, h))
    case L.Went{+x, Con{_, _}} +all:
      stay.keep(t, x, w, all, h)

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

def go(cs: L.Us(), +t: Nat, +d: L.What, +w: L.Who, +x: L.Line, +e: So(L.Line.is_empty(x)), +g: Tu.Le(Sz.turns(L.Line.link(x)), t)) -> Went(t, x, L.Line.go(cs, d, w, x)):
  match cs:
    case Nil{}:
      G.Alt.r{{==}}
    case Con{+c, +rest}:
      next(t, L.Line.one(d, w, x, c), x, Con{c, rest}, y => L.Line.go(rest, d, w, y), one.of(d, t, w, x, c, L.Link.call(L.Line.link(x), c), e, g, {==}), +z => a => stay.go(rest, t, d, w, z, a), go(rest, t, d, w, x, e, g))

def done(+t: Nat, g: L.Went, +x: L.Line, a: Went(t, x, g)) -> Taken(t, x, L.Went.done(g)):
  match a:
    case G.Alt.l{h}:
      G.Alt.l{stay.done(t, g, h)}
    case G.Alt.r{e}:
      G.Alt.r{Equal.cong(L.Went, L.Taken, z => L.Went.done(z), g, L.Went{x, Nil{}}, e)}

def late(+t: Nat, g: L.Went, +q: L.Us(), +d: L.What, +w: L.Who, +x: L.Line, a: Went(t, x, g), b: Went(t, x, L.Line.go(List.reverse(&2, U32, q), d, w, x))) -> Taken(t, x, L.Went.late(g, q, d, w)):
  match a:
    case G.Alt.l{h}:
      G.Alt.l{stay.late(t, g, q, d, w, h)}
    case G.Alt.r{e}:
      %Equal.sym(L.Went, g, L.Went{x, Nil{}}, e) : Taken(t, x, L.Went.late(_, q, d, w))
      done(t, L.Line.go(List.reverse(&2, U32, q), d, w, x), x, b)

def queue(q: L.Queue, +t: Nat, +d: L.What, +w: L.Who, +x: L.Line, +e: So(L.Line.is_empty(x)), +g: Tu.Le(Sz.turns(L.Line.link(x)), t)) -> Taken(t, x, L.Line.queue(q, x, d, w)):
  match q:
    case L.Queue{+todo, +more}:
      late(t, L.Line.go(todo, d, w, x), more, d, w, x, go(todo, t, d, w, x, e, g), go(List.reverse(&2, U32, more), t, d, w, x, e, g))

# The whole row
# -------------

def Row(+t: Nat, +x: L.Line, -w: L.Who, +y: L.Line) -> Data:
  G.Alt<So(moved(t, y)), {y == L.Line.keep(x, w, L.News.none()) : L.Line}>

def cancels(+t: Nat, g: L.Taken, +w: L.Who, +x: L.Line, a: Taken(t, x, g)) -> Row(t, x, w, L.Taken.cancels(g, w, L.Queue.none(), L.Queue.none())):
  match a:
    case G.Alt.l{h}:
      G.Alt.l{stay.cancels(t, g, w, L.Queue.none(), L.Queue.none(), h)}
    case G.Alt.r{e}:
      G.Alt.r{Equal.cong(L.Taken, L.Line, z => L.Taken.cancels(z, w, L.Queue.none(), L.Queue.none()), g, L.Taken{x, L.Queue.none()}, e)}

def answers(+t: Nat, g: L.Taken, +w: L.Who, +c: L.Queue, +x: L.Line, +e: So(L.Line.is_empty(x)), +o: So(L.Line.is_over(x)), +l: Tu.Le(Sz.turns(L.Line.link(x)), t), a: Taken(t, x, g)) -> Row(t, x, w, L.Taken.answers(g, w, L.Queue.none(), c)):
  match a:
    case G.Alt.l{h}:
      G.Alt.l{stay.answers(t, g, w, L.Queue.none(), c, h)}
    case G.Alt.r{q}:
      %Equal.sym(L.Taken, g, L.Taken{x, L.Queue.none()}, q) : Row(t, x, w, L.Taken.answers(_, w, L.Queue.none(), c))
      %Equal.sym(Bool, L.Line.is_over(x), True{}, o) : Row(t, x, w, L.Taken.cancels(L.Line.queue.if(_, c, x, L.What.cancel{}, w), w, L.Queue.none(), L.Queue.none()))
      cancels(t, L.Line.queue(c, x, L.What.cancel{}, w), w, x, queue(c, t, L.What.cancel{}, w, x, e, l))

def always(+t: Nat, b: Bool, +a: L.Queue, +w: L.Who, +c: L.Queue, +x: L.Line, +e: So(L.Line.is_empty(x)), +o: So(L.Line.is_over(x)), +l: Tu.Le(Sz.turns(L.Line.link(x)), t)) -> Row(t, x, w, L.Taken.answers(L.Line.queue.if(True{} || b, a, x, L.What.answer{}, w), w, L.Queue.none(), c)):
  match b:
    case True{}:
      answers(t, L.Line.queue(a, x, L.What.answer{}, w), w, c, x, e, o, l, queue(a, t, L.What.answer{}, w, x, e, l))
    case False{}:
      answers(t, L.Line.queue(a, x, L.What.answer{}, w), w, c, x, e, o, l, queue(a, t, L.What.answer{}, w, x, e, l))

def submits(+t: Nat, g: L.Taken, +w: L.Who, +a: L.Queue, +c: L.Queue, +x: L.Line, +e: So(L.Line.is_empty(x)), +o: So(L.Line.is_over(x)), +l: Tu.Le(Sz.turns(L.Line.link(x)), t), h: Taken(t, x, g)) -> Row(t, x, w, L.Taken.submits(g, w, a, c)):
  match h:
    case G.Alt.l{i}:
      G.Alt.l{stay.submits(t, g, w, a, c, i)}
    case G.Alt.r{q}:
      +b = {L.Wait.is_any(L.Side.wait(L.Link.side(L.Line.link(x), w))) : Bool}
      %Equal.sym(L.Taken, g, L.Taken{x, L.Queue.none()}, q) : Row(t, x, w, L.Taken.submits(_, w, a, c))
      %Equal.sym(Bool, L.Line.is_over(x), True{}, o) : Row(t, x, w, L.Taken.answers(L.Line.queue.if(_ || b, a, x, L.What.answer{}, w), w, L.Queue.none(), c))
      always(t, b, a, w, c, x, e, o, l)

def from.first(+t: Nat, g: L.Went, +w: L.Who, +a: L.Queue, +s: L.Queue, +c: L.Queue, +x: L.Line, +e: So(L.Line.is_empty(x)), +o: So(L.Line.is_over(x)), +l: Tu.Le(Sz.turns(L.Line.link(x)), t), h: Went(t, x, g)) -> Row(t, x, w, L.Went.first(g, w, L.News{a, s, c})):
  match h:
    case G.Alt.l{i}:
      G.Alt.l{stay.first(t, g, w, L.News{a, s, c}, i)}
    case G.Alt.r{q}:
      %Equal.sym(L.Went, g, L.Went{x, Nil{}}, q) : Row(t, x, w, L.Went.first(_, w, L.News{a, s, c}))
      submits(t, L.Line.queue(s, x, L.What.submit{}, w), w, a, c, x, e, o, l, queue(s, t, L.What.submit{}, w, x, e, l))

# LAW: x: an empty row that a side can get
def row(+t: Nat, +fs: L.Us(), +w: L.Who, n: L.News, +x: L.Line, +e: So(L.Line.is_empty(x)), +o: So(L.Line.is_over(x)), +l: Tu.Le(Sz.turns(L.Line.link(x)), t)) -> Row(t, x, w, L.Went.first(L.Line.go(fs, L.What.answer{}, w, x), w, n)):
  match n:
    case L.News{+a, +s, +c}:
      from.first(t, L.Line.go(fs, L.What.answer{}, w, x), w, a, s, c, x, e, o, l, go(fs, t, L.What.answer{}, w, x, e, l))
