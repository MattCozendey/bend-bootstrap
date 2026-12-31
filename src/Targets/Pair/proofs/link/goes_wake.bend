# After a wake main runs
# ======================
#
# The offer that main waits for gets the answer local. What the end of its parts does later takes nothing from main.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../role.bend as Ro
import ../../read.bend as Rd
import ../../link.bend as L
import ./inv.bend as I
import ./every.bend as Ev
import ./atoms.bend as At
import ./goes.bend as G
import ./goes_row.bend as R
import ./goes_start.bend as S
import ./goes_main.bend as M

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def No(b: Bool) -> Data:
  {b == False{} : Bool}

# Main, with b: something that can end its wait
# ---------------------------------------------

def Fine(+b: Bool, +s: L.Side) -> Data:
  K.P2(So(L.Side.is_idle(s)), K.P2(So(Tt.so(b, L.Side.hears(s))), M.Each(L.Side.first(s), s)))

def Loud(+b: Bool, +l: L.Link) -> Data:
  K.P2({L.Link.main(l) == True{} : Bool}, K.P2(Fine(b, G.one(l)), S.NoNew(l, L.Who.one{})))

# Pushes
# ------

type Push is Data:
  Push{c: U32, r: L.Us(), t: L.Marks()}

def In(+r: L.Us(), -t: L.Marks()) -> Data:
  Ev.Every(k => So(Tt.so(I.has(r, k), L.Dict.has(~Unit, t, k))))

def push.know(q: Push) -> Data:
  match q:
    case Push{+c, +r, +t}:
      K.P2(So(L.Dict.has(~Unit, t, c)), In(r, t))

def push.goal(q: Push, +k: U32) -> Data:
  match q:
    case Push{+c, +r, +t}:
      So(Tt.so(I.has(Con{c, r}, k), L.Dict.has(~Unit, t, k)))

def so.true(a: Bool) -> So(Tt.so(a, True{})):
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def push.so(a: Bool, b: Bool, x: Bool, y: Bool, h: So(x), e: So(Tt.so(a, Tt.same(x, y))), g: So(Tt.so(b, y))) -> So(Tt.so(a || b, y)):
  match a b x y:
    case +a0 +b0 _ True{}:
      so.true(a0 || b0)
    case True{} +b0 True{} False{}:
      K.ff(So(Tt.so(True{} || b0, False{})), e)
    case True{} +b0 False{} False{}:
      K.ff(So(Tt.so(True{} || b0, False{})), h)
    case False{} True{} _ False{}:
      K.ff(So(False{}), g)
    case False{} False{} _ False{}:
      {==}

def push.each(+q: Push, +hs: push.know(q), +k: U32) -> push.goal(q, k):
  match q hs:
    case Push{+c, +r, +t} Tuple{+h, +g}:
      push.so(U32.is_eq(c, k), I.has(r, k), L.Dict.has(~Unit, t, c), L.Dict.has(~Unit, t, k), h, At.cong(c, k, j => L.Dict.has(~Unit, t, j)), Ev.out(j => So(Tt.so(I.has(r, j), L.Dict.has(~Unit, t, j))), g, k))

def pushed(b: Bool, +c: U32, +r: L.Us(), +t: L.Marks(), h: So(Tt.so(b, L.Dict.has(~Unit, t, c))), +g: In(r, t)) -> In(Rd.Us.if(b, c, r), t):
  match b:
    case True{}:
      Ev.in(~Push, ~push.know, ~push.goal, ~push.each, Push{c, r, t}, Tuple{h, g})
    case False{}:
      g

def queue.some(q: L.Queue, -c: U32) -> So(L.Queue.is_some(L.Queue.push(q, c))):
  match q:
    case L.Queue{+todo, _}:
      R.or.r(L.Us.are(todo), True{}, {==})

def first.some(b: Bool, -c: U32, r: L.Us(), h: So(L.Us.are(r))) -> So(L.Us.are(Rd.Us.if(b, c, r))):
  match b:
    case True{}:
      {==}
    case False{}:
      h

# what can end a wait stays when more comes
def ends.more(+a: L.Queue, +s: L.Queue, x: L.What, +c: U32, -d: L.Queue, any: Bool, h: So((any && L.Queue.is_some(a)) || L.Queue.is_some(s))) -> So(L.News.can_end(L.News.push(L.News{a, s, d}, x, c), any)):
  match x any:
    case L.What.answer{} True{}:
      R.or.l(L.Queue.is_some(L.Queue.push(a, c)), L.Queue.is_some(s), queue.some(a, c))
    case L.What.answer{} False{}:
      h
    case L.What.submit{} +e:
      R.or.r(e && L.Queue.is_some(a), L.Queue.is_some(L.Queue.push(s, c)), queue.some(s, c))
    case L.What.cancel{} _:
      h

def news.some(n: L.News, x: L.What, +c: U32) -> So(L.News.is_some(L.News.push(n, x, c))):
  match n x:
    case L.News{+a, +s, +d} L.What.answer{}:
      R.or.l(L.Queue.is_some(L.Queue.push(a, c)) || L.Queue.is_some(s), L.Queue.is_some(d), R.or.l(L.Queue.is_some(L.Queue.push(a, c)), L.Queue.is_some(s), queue.some(a, c)))
    case L.News{+a, +s, +d} L.What.submit{}:
      R.or.l(L.Queue.is_some(a) || L.Queue.is_some(L.Queue.push(s, c)), L.Queue.is_some(d), R.or.r(L.Queue.is_some(a), L.Queue.is_some(L.Queue.push(s, c)), queue.some(s, c)))
    case L.News{+a, +s, +d} L.What.cancel{}:
      R.or.r(L.Queue.is_some(a) || L.Queue.is_some(s), L.Queue.is_some(L.Queue.push(d, c)), queue.some(d, c))

def or.map(a: Bool, b: Bool, +c: Bool, +d: Bool, h: So(a || b), f: So(a) -> So(c), g: So(b) -> So(d)) -> So(c || d):
  match a b:
    case True{} _:
      R.or.l(c, d, f({==}))
    case False{} True{}:
      R.or.r(c, d, g({==}))
    case False{} False{}:
      K.ff(So(c || d), h)

def ends.keep(n: L.News, +x: L.What, +c: U32, +any: Bool, h: So(L.News.can_end(n, any))) -> So(L.News.can_end(L.News.push(n, x, c), any)):
  match n:
    case L.News{+a, +s, +d}:
      ends.more(a, s, x, c, d, any, h)

# what main hears stays when more comes
def hears.keep(s: L.Side, +b: Bool, +x: L.What, +c: U32, h: So(L.Side.hears(s))) -> So(L.Side.hears(L.Side.push(s, b, x, c))):
  match s:
    case L.Side{_, _, _, _, _, L.Wait.none{}, _, _, _, _, _, +n, _, _}:
      news.some(n, x, c)
    case L.Side{_, _, _, _, _, L.Wait.user{}, _, _, _, _, _, _, _, _}:
      h
    case L.Side{_, _, _, _, _, L.Wait.named{_, _}, _, _, _, _, +f, +n, _, _}:
      or.map(L.Us.are(f), L.News.can_end(n, False{}), L.Us.are(Rd.Us.if(b, c, f)), L.News.can_end(L.News.push(n, x, c), False{}), h, i => first.some(b, c, f, i), i => ends.keep(n, x, c, False{}, i))
    case L.Side{_, _, _, _, _, L.Wait.any{}, _, _, _, _, _, +n, _, _}:
      ends.keep(n, x, c, True{}, h)

def can.answer(n: L.News, +c: U32) -> So(L.News.can_end(L.News.push(n, L.What.answer{}, c), True{})):
  match n:
    case L.News{+a, +s, _}:
      R.or.l(L.Queue.is_some(L.Queue.push(a, c)), L.Queue.is_some(s), queue.some(a, c))

# main waits for the offer c
def waits(+s: L.Side, +c: U32) -> Bool:
  L.Wait.is_any(L.Side.wait(s)) || (I.has(I.Wait.names(L.Side.wait(s)), c) && L.Dict.has(~Unit, L.Side.awaits(s), c))

def hears.new(s: L.Side, +c: U32, h: So(waits(s, c))) -> So(L.Side.hears(L.Side.push(s, L.Dict.has(~Unit, L.Side.awaits(s), c), L.What.answer{}, c))):
  match s:
    case L.Side{+a1, +a2, +a3, +a4, +a5, L.Wait.none{}, +a7, +a8, +a9, +b1, +b2, +b3, +b4, +b5}:
      K.ff(So(L.Side.hears(L.Side.push(L.Side{a1, a2, a3, a4, a5, L.Wait.none{}, a7, a8, a9, b1, b2, b3, b4, b5}, L.Dict.has(~Unit, a7, c), L.What.answer{}, c))), h)
    case L.Side{+a1, +a2, +a3, +a4, +a5, L.Wait.user{}, +a7, +a8, +a9, +b1, +b2, +b3, +b4, +b5}:
      K.ff(So(L.Side.hears(L.Side.push(L.Side{a1, a2, a3, a4, a5, L.Wait.user{}, a7, a8, a9, b1, b2, b3, b4, b5}, L.Dict.has(~Unit, a7, c), L.What.answer{}, c))), h)
    case L.Side{_, _, _, _, _, L.Wait.named{+cs, _}, +t, _, _, _, +f, +n, _, _}:
      %Equal.sym(Bool, L.Dict.has(~Unit, t, c), True{}, K.and.r(I.has(cs, c), L.Dict.has(~Unit, t, c), h)) : So(L.Us.are(Rd.Us.if(_, c, f)) || L.News.can_end(L.News.push(n, L.What.answer{}, c), False{}))
      R.or.l(True{}, L.News.can_end(L.News.push(n, L.What.answer{}, c), False{}), {==})
    case L.Side{_, _, _, _, _, L.Wait.any{}, _, _, _, _, _, +n, _, _}:
      can.answer(n, c)

def push.idle(s: L.Side, -b: Bool, -x: L.What, -c: U32, h: So(L.Side.is_idle(s))) -> So(L.Side.is_idle(L.Side.push(s, b, x, c))):
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, False{}}:
      {==}
    case L.Side{+a1, +a2, +a3, +a4, +a5, +a6, +a7, +a8, +a9, +b1, +b2, +b3, True{}, +d}:
      K.ff(So(L.Side.is_idle(L.Side.push(L.Side{a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, True{}, d}, b, x, c))), h)
    case L.Side{+a1, +a2, +a3, +a4, +a5, +a6, +a7, +a8, +a9, +b1, +b2, +b3, False{}, True{}}:
      K.ff(So(L.Side.is_idle(L.Side.push(L.Side{a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b2, b3, False{}, True{}}, b, x, c))), h)

def push.first(s: L.Side, +b: Bool, -x: L.What, +c: U32, h: So(Tt.so(b, L.Dict.has(~Unit, L.Side.awaits(s), c))), g: M.Each(L.Side.first(s), s)) -> M.Each(L.Side.first(L.Side.push(s, b, x, c)), L.Side.push(s, b, x, c)):
  match s:
    case L.Side{_, _, _, _, _, _, +t, _, _, _, +f, _, _, _}:
      pushed(b, c, f, t, h, g)

def push.hears(b: Bool, +s: L.Side, +f: Bool, +x: L.What, +c: U32, h: So(Tt.so(b, L.Side.hears(s)))) -> So(Tt.so(b, L.Side.hears(L.Side.push(s, f, x, c)))):
  match b:
    case True{}:
      hears.keep(s, f, x, c, h)
    case False{}:
      {==}

# LAW: more comes for main
def fine.push(+b: Bool, +s: L.Side, +f: Bool, +x: L.What, +c: U32, h: So(Tt.so(f, L.Dict.has(~Unit, L.Side.awaits(s), c))), a: Fine(b, s)) -> Fine(b, L.Side.push(s, f, x, c)):
  match a:
    case Tuple{a1, Tuple{a2, a3}}:
      Tuple{push.idle(s, f, x, c, a1), Tuple{push.hears(b, s, f, x, c, a2), push.first(s, f, x, c, h, a3)}}

# LAW: the answer to an offer that main waits for
def fine.new(+s: L.Side, +c: U32, w: So(waits(s, c)), a: Fine(False{}, s)) -> Fine(True{}, L.Side.push(s, L.Dict.has(~Unit, L.Side.awaits(s), c), L.What.answer{}, c)):
  match a:
    case Tuple{a1, Tuple{_, a3}}:
      Tuple{push.idle(s, L.Dict.has(~Unit, L.Side.awaits(s), c), L.What.answer{}, c, a1), Tuple{hears.new(s, c, w), push.first(s, L.Dict.has(~Unit, L.Side.awaits(s), c), L.What.answer{}, c, At.so.refl(L.Dict.has(~Unit, L.Side.awaits(s), c)), a3)}}

# The link
# --------

def near.idle(s: L.Side, -x: L.Marks()) -> {L.Side.is_idle(L.Side.with_near(s, x)) == L.Side.is_idle(s) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, True{}, True{}}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, True{}, False{}}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, True{}}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, False{}}:
      {==}

def near.hears(s: L.Side, -x: L.Marks()) -> {L.Side.hears(L.Side.with_near(s, x)) == L.Side.hears(s) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, L.Wait.none{}, _, _, _, _, _, _, _, _}:
      {==}
    case L.Side{_, _, _, _, _, L.Wait.user{}, _, _, _, _, _, _, _, _}:
      {==}
    case L.Side{_, _, _, _, _, L.Wait.named{_, _}, _, _, _, _, _, _, _, _}:
      {==}
    case L.Side{_, _, _, _, _, L.Wait.any{}, _, _, _, _, _, _, _, _}:
      {==}

def near.first(s: L.Side, -x: L.Marks(), h: M.Each(L.Side.first(s), s)) -> M.Each(L.Side.first(L.Side.with_near(s, x)), L.Side.with_near(s, x)):
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      h

def near.fine(+s: L.Side, +x: L.Marks(), +b: Bool, h: Fine(b, s)) -> Fine(b, L.Side.with_near(s, x)):
  match h:
    case Tuple{a1, Tuple{a2, a3}}:
      Tuple{(%Equal.sym(Bool, L.Side.is_idle(L.Side.with_near(s, x)), L.Side.is_idle(s), near.idle(s, x)) : So(_); a1),
        Tuple{(%Equal.sym(Bool, L.Side.hears(L.Side.with_near(s, x)), L.Side.hears(s), near.hears(s, x)) : So(Tt.so(b, _)); a2), near.first(s, x, a3)}}

def gone.idle(s: L.Side, -c: U32) -> {L.Side.is_idle(L.Side.del_work.if(True{}, s, c)) == L.Side.is_idle(s) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, True{}, True{}}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, True{}, False{}}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, True{}}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, False{}}:
      {==}

def gone.hears(s: L.Side, -c: U32) -> {L.Side.hears(L.Side.del_work.if(True{}, s, c)) == L.Side.hears(s) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, L.Wait.none{}, _, _, _, _, _, _, _, _}:
      {==}
    case L.Side{_, _, _, _, _, L.Wait.user{}, _, _, _, _, _, _, _, _}:
      {==}
    case L.Side{_, _, _, _, _, L.Wait.named{_, _}, _, _, _, _, _, _, _, _}:
      {==}
    case L.Side{_, _, _, _, _, L.Wait.any{}, _, _, _, _, _, _, _, _}:
      {==}

def gone.first(s: L.Side, -c: U32, h: M.Each(L.Side.first(s), s)) -> M.Each(L.Side.first(L.Side.del_work.if(True{}, s, c)), L.Side.del_work.if(True{}, s, c)):
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      h

def gone.fine(+s: L.Side, +c: U32, +b: Bool, h: Fine(b, s)) -> Fine(b, L.Side.del_work.if(True{}, s, c)):
  match h:
    case Tuple{a1, Tuple{a2, a3}}:
      Tuple{(%Equal.sym(Bool, L.Side.is_idle(L.Side.del_work.if(True{}, s, c)), L.Side.is_idle(s), gone.idle(s, c)) : So(_); a1),
        Tuple{(%Equal.sym(Bool, L.Side.hears(L.Side.del_work.if(True{}, s, c)), L.Side.hears(s), gone.hears(s, c)) : So(Tt.so(b, _)); a2), gone.first(s, c, a3)}}

def work.fine(k: Bool, +s: L.Side, +c: U32, +b: Bool, h: Fine(b, s)) -> Fine(b, L.Side.del_work.if(k, s, c)):
  match k:
    case True{}:
      gone.fine(s, c, b, h)
    case False{}:
      h

# m has the calls of l
type Ln is Data:
  Ln{l: L.Link, m: L.Link}

def same.know(q: Ln) -> Data:
  match q:
    case Ln{l, m}:
      K.P2({L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}, S.NoNew(l, L.Who.one{}))

def same.goal(q: Ln, +c: U32) -> Data:
  match q:
    case Ln{_, +m}:
      So(Bool.not(I.c.new(m, c, L.Who.one{})))

def same.each(+q: Ln, +hs: same.know(q), +c: U32) -> same.goal(q, c):
  match q hs:
    case Ln{+l, +m} Tuple{e, +h}:
      %At.of.eq(l, m, c, x => L.Runs.is_new(L.Call.runs(x), L.Who.one{}), e) : So(Bool.not(_))
      Ev.out(j => So(Bool.not(I.c.new(l, j, L.Who.one{}))), h, c)

def same.new(+l: L.Link, +m: L.Link, +e: {L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}, +h: S.NoNew(l, L.Who.one{})) -> S.NoNew(m, L.Who.one{}):
  Ev.in(~Ln, ~same.know, ~same.goal, ~same.each, Ln{l, m}, Tuple{e, h})

# for the side w: what main must keep when it is w
def Keeps(w: L.Who, +b: Bool, -l: L.Link, +s: L.Side) -> Data:
  match w:
    case L.Who.one{}:
      Fine(b, s)
    case _:
      Unit

def set.one(l: L.Link, w: L.Who, -s: L.Side, -b: Bool, h: Fine(b, G.one(l)), k: Keeps(w, b, l, s)) -> Fine(b, G.one(L.Link.set(l, w, s))):
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      k
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      h
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      h

def set(+b: Bool, +l: L.Link, +w: L.Who, +s: L.Side, a: Loud(b, l), k: Keeps(w, b, l, s)) -> Loud(b, L.Link.set(l, w, s)):
  match a:
    case Tuple{a1, Tuple{a2, +a3}}:
      Tuple{(%Equal.sym(Bool, L.Link.main(L.Link.set(l, w, s)), L.Link.main(l), At.set.main(l, w, s)) : {_ == True{} : Bool}; a1), Tuple{set.one(l, w, s, b, a2, k), same.new(l, L.Link.set(l, w, s), At.set.calls(l, w, s), a3)}}

def loud.fine(-b: Bool, -l: L.Link, a: Loud(b, l)) -> Fine(b, G.one(l)):
  match a:
    case Tuple{_, Tuple{f, _}}:
      f

def far.keeps(w: L.Who, +l: L.Link, +x: L.Marks(), +b: Bool, h: Fine(b, G.one(l))) -> Keeps(w, b, l, L.Side.with_near(L.Link.side(l, w), x)):
  match w:
    case L.Who.one{}:
      near.fine(G.one(l), x, b, h)
    case L.Who.two{}:
      Unit{}
    case L.Who.out{}:
      Unit{}

def far(+b: Bool, +l: L.Link, +w: L.Who, +c: U32, +a: Loud(b, l)) -> Loud(b, L.Link.far(l, w, c)):
  +t = {Tr.Tree.del(~Unit, L.Side.near(L.Link.side(l, w)), c) : L.Marks()}
  set(b, l, w, L.Side.with_near(L.Link.side(l, w), t), a, far.keeps(w, l, t, b, loud.fine(b, l, a)))

def work.keeps(w: L.Who, +l: L.Link, +c: U32, +b: Bool, h: Fine(b, G.one(l))) -> Keeps(w, b, l, L.Side.del_work(L.Link.side(l, w), c)):
  match w:
    case L.Who.one{}:
      work.fine(L.Dict.has(~Unit, L.Side.work(G.one(l)), c), G.one(l), c, b, h)
    case L.Who.two{}:
      Unit{}
    case L.Who.out{}:
      Unit{}

def del_work(+b: Bool, +l: L.Link, +w: L.Who, +c: U32, +a: Loud(b, l)) -> Loud(b, L.Link.del_work(l, w, c)):
  set(b, l, w, L.Side.del_work(L.Link.side(l, w), c), a, work.keeps(w, l, c, b, loud.fine(b, l, a)))

def push.keeps(w: L.Who, +l: L.Link, +f: Bool, +x: L.What, +c: U32, +b: Bool, h: So(Tt.so(f, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(l, w)), c))), g: Fine(b, G.one(l))) -> Keeps(w, b, l, L.Side.push(L.Link.side(l, w), f, x, c)):
  match w:
    case L.Who.one{}:
      fine.push(b, G.one(l), f, x, c, h, g)
    case L.Who.two{}:
      Unit{}
    case L.Who.out{}:
      Unit{}

def push.if(k: Bool, +b: Bool, +l: L.Link, +w: L.Who, +s: L.Side, a: Loud(b, l), h: Keeps(w, b, l, s)) -> Loud(b, L.Link.push.if(k, l, w, s)):
  match k:
    case True{}:
      a
    case False{}:
      set(b, l, w, s, a, h)

def push(+b: Bool, +l: L.Link, +w: L.Who, +f: Bool, +x: L.What, +c: U32, +a: Loud(b, l), h: So(Tt.so(f, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(l, w)), c)))) -> Loud(b, L.Link.push(l, w, f, x, c)):
  push.if(L.Side.is_dead(L.Link.side(l, w)), b, l, w, L.Side.push(L.Link.side(l, w), f, x, c), a, push.keeps(w, l, f, x, c, b, h, loud.fine(b, l, a)))

# Calls
# -----

type Pu is Data:
  Pu{l: L.Link, c: U32, y: L.Call}

def put.know(q: Pu) -> Data:
  match q:
    case Pu{l, _, y}:
      K.P2({L.Runs.is_new(L.Call.runs(y), L.Who.one{}) == False{} : Bool}, S.NoNew(l, L.Who.one{}))

def put.goal(q: Pu, +k: U32) -> Data:
  match q:
    case Pu{l, c, y}:
      So(Bool.not(I.c.new(L.Link.put(l, c, y), k, L.Who.one{})))

def put.pick(b: Bool, -x: Bool, -y: Bool, h: No(x), g: So(Bool.not(y))) -> So(Bool.not(Tt.pick(b, x, y))):
  match b:
    case True{}:
      %Equal.sym(Bool, x, False{}, h) : So(Bool.not(_))
      {==}
    case False{}:
      g

def put.each(+q: Pu, +hs: put.know(q), +k: U32) -> put.goal(q, k):
  match q hs:
    case Pu{+l, +c, +y} Tuple{h, +g}:
      %Equal.sym(Bool, I.c.new(L.Link.put(l, c, y), k, L.Who.one{}), Tt.pick(U32.is_eq(c, k), L.Runs.is_new(L.Call.runs(y), L.Who.one{}), I.c.new(l, k, L.Who.one{})), At.of.put(l, c, y, k, x => L.Runs.is_new(L.Call.runs(x), L.Who.one{}))) : So(Bool.not(_))
      put.pick(U32.is_eq(c, k), L.Runs.is_new(L.Call.runs(y), L.Who.one{}), I.c.new(l, k, L.Who.one{}), h, Ev.out(j => So(Bool.not(I.c.new(l, j, L.Who.one{}))), g, k))

def put(+b: Bool, +l: L.Link, +c: U32, +y: L.Call, a: Loud(b, l), h: No(L.Runs.is_new(L.Call.runs(y), L.Who.one{}))) -> Loud(b, L.Link.put(l, c, y)):
  match a:
    case Tuple{a1, Tuple{a2, +a3}}:
      Tuple{(%Equal.sym(Bool, L.Link.main(L.Link.put(l, c, y)), L.Link.main(l), At.put.main(l, c, y)) : {_ == True{} : Bool}; a1),
        Tuple{(%Equal.sym(L.Side, G.one(L.Link.put(l, c, y)), G.one(l), At.put.side(l, c, y, L.Who.one{})) : Fine(b, _); a2), Ev.in(~Pu, ~put.know, ~put.goal, ~put.each, Pu{l, c, y}, Tuple{h, a3})}}

def runs.new(x: L.Call, -r: L.Runs) -> {L.Call.runs(L.Call.with_runs(x, r)) == r : L.Runs}:
  match x:
    case L.Call{_, _, _, _, _, _, _, _, _, _}:
      {==}

def runs.same(x: L.Call, -a: L.Answer) -> {L.Call.runs(L.Call.with_answer(x, a)) == L.Call.runs(x) : L.Runs}:
  match x:
    case L.Call{_, _, _, _, _, _, _, _, _, _}:
      {==}

def old.new(+b: Bool, +l: L.Link, +c: U32, a: Loud(b, l)) -> No(L.Runs.is_new(L.Call.runs(L.Link.call(l, c)), L.Who.one{})):
  match a:
    case Tuple{_, Tuple{_, h}}:
      S.not.new(I.call(l, c), L.Who.one{}, Ev.out(j => So(Bool.not(I.c.new(l, j, L.Who.one{}))), h, c))

# the link while a call gets its answer
def answering(+l: L.Link, +c: U32, +x: L.Call) -> L.Link:
  L.Link.far(L.Link.put(l, c, L.Call.with_answer(x, L.Answer.local{})), L.Call.from(x), c)

def answering.loud(+b: Bool, +l: L.Link, +c: U32, +x: L.Call, +a: Loud(b, l), e: {x == L.Link.call(l, c) : L.Call}) -> Loud(b, answering(l, c, x)):
  +y = {L.Call.with_answer(x, L.Answer.local{}) : L.Call}
  far(b, L.Link.put(l, c, y), L.Call.from(x), c, put(b, l, c, y, a, (%Equal.sym(L.Runs, L.Call.runs(y), L.Call.runs(x), runs.same(x, L.Answer.local{})) : No(L.Runs.is_new(_, L.Who.one{})); %Equal.sym(L.Call, x, L.Link.call(l, c), e) : No(L.Runs.is_new(L.Call.runs(_), L.Who.one{})); old.new(b, l, c, a))))

def answer.if(k: Bool, +b: Bool, +l: L.Link, +c: U32, +x: L.Call, +a: Loud(b, l), e: {x == L.Link.call(l, c) : L.Call}) -> Loud(b, L.Link.answer.if(k, l, c, x, L.Answer.local{})):
  match k:
    case False{}:
      a
    case True{}:
      +m = {answering(l, c, x) : L.Link}
      +t = {L.Dict.has(~Unit, L.Side.awaits(L.Link.side(m, L.Call.from(x))), c) : Bool}
      push(b, m, L.Call.from(x), t, L.What.answer{}, c, answering.loud(b, l, c, x, a, e), At.so.refl(t))

def answer(+b: Bool, +l: L.Link, +c: U32, +a: Loud(b, l)) -> Loud(b, L.Link.answer(l, c, L.Answer.local{})):
  +x = L.Link.call(l, c)
  answer.if(L.Call.is_open(x) && L.Answer.is_none(L.Call.answer(x)), b, l, c, x, a, {==})

def with.new(x: L.Call, +r: L.Runs, h: No(L.Runs.is_new(r, L.Who.one{}))) -> No(L.Runs.is_new(L.Call.runs(L.Call.with_runs(x, r)), L.Who.one{})):
  %Equal.sym(L.Runs, L.Call.runs(L.Call.with_runs(x, r)), r, runs.new(x, r)) : No(L.Runs.is_new(_, L.Who.one{}))
  h

def Stop.link(s: L.Stop) -> L.Link:
  match s:
    case L.Stop{l, _}:
      l

def stop_by(r: L.Runs, +b: Bool, +l: L.Link, +c: U32, +x: L.Call, +a: Loud(b, l)) -> Loud(b, Stop.link(L.Runs.stop_by(r, l, c, x))):
  match r:
    case L.Runs.new{+w}:
      +y = {L.Call.with_runs(x, L.Runs.none{}) : L.Call}
      del_work(b, L.Link.put(l, c, y), w, c, put(b, l, c, y, a, with.new(x, L.Runs.none{}, {==})))
    case L.Runs.at{+w}:
      +y = {L.Call.with_runs(x, L.Runs.stop{w}) : L.Call}
      push(b, L.Link.put(l, c, y), w, False{}, L.What.cancel{}, c, put(b, l, c, y, a, with.new(x, L.Runs.stop{w}, {==})), {==})
    case L.Runs.stop{_}:
      a
    case L.Runs.none{}:
      a

def stop.then(s: L.Stop, +rest: L.Us(), -next: L.Us() -> L.Link -> L.Link, +b: Bool, a: Loud(b, Stop.link(s)), ih: @+cs: L.Us() -> @+k: L.Link -> Loud(b, k) -> Loud(b, next(cs)(k))) -> Loud(b, L.Stop.then(s, rest, next)):
  match s:
    case L.Stop{+m, +more}:
      ih(List.append(&2, U32, more, rest))(m)(a)

# all that is stopped takes nothing from main
def stops(n: Nat, cs: L.Us(), +b: Bool, +l: L.Link, +a: Loud(b, l)) -> Loud(b, L.Link.stops(n, cs, l)):
  match n cs:
    case 0n _:
      a
    case 1n+_ Nil{}:
      a
    case 1n+(+m) Con{+c, +rest}:
      +k = {L.Link.answer(l, c, L.Answer.local{}) : L.Link}
      +x = {L.Link.call(k, c) : L.Call}
      stop.then(L.Link.stop(k, c), rest, more => j => L.Link.stops(m, more, j), b, stop_by(L.Call.runs(x), b, k, c, x, answer(b, l, c, a)), +more => +j => i => stops(m, more, b, j, i))

# The first answer
# ----------------

def set.new(+l: L.Link, +s: L.Side, a: Loud(False{}, l), k: Fine(True{}, s)) -> Loud(True{}, L.Link.set(l, L.Who.one{}, s)):
  match a:
    case Tuple{a1, Tuple{_, +a3}}:
      Tuple{(%Equal.sym(Bool, L.Link.main(L.Link.set(l, L.Who.one{}, s)), L.Link.main(l), At.set.main(l, L.Who.one{}, s)) : {_ == True{} : Bool}; a1),
        Tuple{(%Equal.sym(L.Side, G.one(L.Link.set(l, L.Who.one{}, s)), s, M.one.set(l, s)) : Fine(True{}, _); k), same.new(l, L.Link.set(l, L.Who.one{}, s), At.set.calls(l, L.Who.one{}, s), a3)}}

def idle.lives(s: L.Side, h: So(L.Side.is_idle(s))) -> No(L.Side.is_dead(s)):
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, False{}}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, True{}}:
      K.ff(No(True{}), h)
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, True{}, True{}}:
      K.ff(No(True{}), h)

def fine.idle(-b: Bool, -s: L.Side, h: Fine(b, s)) -> So(L.Side.is_idle(s)):
  match h:
    case Tuple{a, _}:
      a

def push.new(+m: L.Link, +c: U32, +a: Loud(False{}, m), w: So(waits(G.one(m), c))) -> Loud(True{}, L.Link.push(m, L.Who.one{}, L.Dict.has(~Unit, L.Side.awaits(G.one(m)), c), L.What.answer{}, c)):
  +t = {L.Dict.has(~Unit, L.Side.awaits(G.one(m)), c) : Bool}
  %Equal.sym(Bool, L.Side.is_dead(G.one(m)), False{}, idle.lives(G.one(m), fine.idle(False{}, G.one(m), loud.fine(False{}, m, a)))) : Loud(True{}, L.Link.push.if(_, m, L.Who.one{}, L.Side.push(G.one(m), t, L.What.answer{}, c)))
  set.new(m, L.Side.push(G.one(m), t, L.What.answer{}, c), a, fine.new(G.one(m), c, w, loud.fine(False{}, m, a)))

def near.waits(s: L.Side, -x: L.Marks(), -c: U32) -> {waits(L.Side.with_near(s, x), c) == waits(s, c) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

# the link when the offer of main has its answer, before main hears of it
def turned(+l: L.Link, +c: U32, +x: L.Call) -> L.Link:
  L.Link.far(L.Link.put(l, c, L.Call.with_answer(x, L.Answer.local{})), L.Who.one{}, c)

def turned.waits(+l: L.Link, +c: U32, +x: L.Call, h: So(waits(G.one(l), c))) -> So(waits(G.one(turned(l, c, x)), c)):
  +k = {L.Link.put(l, c, L.Call.with_answer(x, L.Answer.local{})) : L.Link}
  +t = {Tr.Tree.del(~Unit, L.Side.near(G.one(k)), c) : L.Marks()}
  %Equal.sym(L.Side, G.one(L.Link.set(k, L.Who.one{}, L.Side.with_near(G.one(k), t))), L.Side.with_near(G.one(k), t), M.one.set(k, L.Side.with_near(G.one(k), t))) : So(waits(_, c))
  %Equal.sym(Bool, waits(L.Side.with_near(G.one(k), t), c), waits(G.one(k), c), near.waits(G.one(k), t, c)) : So(_)
  %Equal.sym(L.Side, G.one(k), G.one(l), At.put.side(l, c, L.Call.with_answer(x, L.Answer.local{}), L.Who.one{})) : So(waits(_, c))
  h

def who.one(w: L.Who, h: So(L.Who.is_same(w, L.Who.one{}))) -> {L.Who.one{} == w : L.Who}:
  match w:
    case L.Who.one{}:
      {==}
    case L.Who.two{}:
      K.ff({L.Who.one{} == L.Who.two{} : L.Who}, h)
    case L.Who.out{}:
      K.ff({L.Who.one{} == L.Who.out{} : L.Who}, h)

def first.on(+l: L.Link, +c: U32, +x: L.Call, +e: {x == L.Link.call(l, c) : L.Call}, +a: Loud(False{}, l), w: So(waits(G.one(l), c)), f: So(L.Who.is_same(L.Call.from(x), L.Who.one{}))) -> Loud(True{}, L.Link.answer.if(True{}, l, c, x, L.Answer.local{})):
  +q = {who.one(L.Call.from(x), f) : {L.Who.one{} == L.Call.from(x) : L.Who}}
  +y = {L.Link.put(l, c, L.Call.with_answer(x, L.Answer.local{})) : L.Link}
  %q : Loud(True{}, L.Link.push(L.Link.far(y, _, c), _, L.Dict.has(~Unit, L.Side.awaits(L.Link.side(L.Link.far(y, _, c), _)), c), L.What.answer{}, c))
  push.new(turned(l, c, x), c, (%Equal.sym(L.Who, L.Who.one{}, L.Call.from(x), q) : Loud(False{}, L.Link.far(y, _, c)); answering.loud(False{}, l, c, x, a, e)), turned.waits(l, c, x, w))

def three(a: Bool, b: Bool, c: Bool, h: So(a && (b && c))) -> K.P2(So(a && c), So(b)):
  match a b c:
    case True{} True{} True{}:
      Tuple{{==}, {==}}
    case True{} True{} False{}:
      K.ff(K.P2(So(True{} && False{}), So(True{})), h)
    case True{} False{} +c0:
      K.ff(K.P2(So(True{} && c0), So(False{})), h)
    case False{} +b0 +c0:
      K.ff(K.P2(So(False{} && c0), So(b0)), h)

def there(m: Maybe<&2, L.Call>, h: So(I.there(L.Call, m, x => L.Call.is_open(x)) && (I.there(L.Call, m, x => L.Who.is_same(L.Call.from(x), L.Who.one{})) && I.there(L.Call, m, x => L.Answer.is_none(L.Call.answer(x)))))) ->
  K.P2(So(L.Call.is_open(Maybe.default(&2, L.Call, m, L.Call.none())) && L.Answer.is_none(L.Call.answer(Maybe.default(&2, L.Call, m, L.Call.none())))), So(L.Who.is_same(L.Call.from(Maybe.default(&2, L.Call, m, L.Call.none())), L.Who.one{}))):
  match m:
    case Some{+x}:
      three(L.Call.is_open(x), L.Who.is_same(L.Call.from(x), L.Who.one{}), L.Answer.is_none(L.Call.answer(x)), h)
    case None{}:
      K.ff(K.P2(So(False{}), So(False{})), h)

def first.answer(+l: L.Link, +c: U32, +a: Loud(False{}, l), w: So(waits(G.one(l), c)), h: K.P2(So(L.Call.is_open(L.Link.call(l, c)) && L.Answer.is_none(L.Call.answer(L.Link.call(l, c)))), So(L.Who.is_same(L.Call.from(L.Link.call(l, c)), L.Who.one{})))) ->
  Loud(True{}, L.Link.answer(l, c, L.Answer.local{})):
  match h:
    case Tuple{h1, h2}:
      +x = L.Link.call(l, c)
      %Equal.sym(Bool, L.Call.is_open(x) && L.Answer.is_none(L.Call.answer(x)), True{}, h1) : Loud(True{}, L.Link.answer.if(_, l, c, x, L.Answer.local{}))
      first.on(l, c, x, {==}, a, w, h2)

# Main runs
# ---------

def woken(+l: L.Link, +c: U32, a: Loud(False{}, l), +h: G.Awaited(l, c)) -> Loud(True{}, L.Link.wake(l, c)):
  +k = {L.Link.answer(l, c, L.Answer.local{}) : L.Link}
  +n = U32.to_nat(L.Supply.top(L.Link.names(l)))
  +x = L.Link.call(k, c)
  stop.then(L.Link.stop(k, c), Nil{}, more => j => L.Link.stops(n, more, j), True{},
    stop_by(L.Call.runs(x), True{}, k, c, x, first.answer(l, c, a, K.p2.snd(So(I.c.open(l, c) && (I.c.from(l, c, L.Who.one{}) && I.c.silent(l, c))), So(waits(G.one(l), c)), h), there(I.call(l, c), K.p2.fst(So(I.c.open(l, c) && (I.c.from(l, c, L.Who.one{}) && I.c.silent(l, c))), So(waits(G.one(l), c)), h)))),
    +more => +j => i => stops(n, more, True{}, j, i))

