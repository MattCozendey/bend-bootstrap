# After a wake main starts in the same step
# =========================================
#
# Between the wake and the start of main come the cells that the pair gives up, a clean, and the start of role two (Both.say of nest.bend). Nothing of it takes the answer away.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../link.bend as L
import ./inv.bend as I
import ./atoms.bend as At
import ./every.bend as Ev
import ./marks.bend as Ma
import ./marks_end.bend as Me
import ./goes.bend as G
import ./goes_wake.bend as Wk
import ./goes_due.bend as Gd
import ./due.bend as D
import ./due_end.bend as De
import ./due_row.bend as Dr

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# Statement
# ---------

type Cell is Data:
  Cell{w: L.Who, k: U32}

def give_ups(cs: List<&2, Cell>, l: L.Link) -> L.Link:
  match cs:
    case Nil{}:
      l
    case Con{Cell{w, k}, rest}:
      give_ups(rest, L.Link.give_up(l, w, k))

# the link when main can start
def before(cs: List<&2, Cell>, l: L.Link) -> L.Link:
  G.Launch.link(L.Link.launch(L.Link.clean(give_ups(cs, l)), L.Who.two{}))

# LAW: main waits for c, and c is a part of no call (clauses under and parent of inv.bend: main runs no call)
def On.law(+l: L.Link, +c: U32, +cs: List<&2, Cell>) -> Type:
  G.Mine(l) -> So(L.Side.is_idle(G.one(l))) -> G.Awaited(l, c) -> D.Tab(c, L.Link.calls(l)) ->
    So(L.Side.runs(G.one(G.Launch.link(L.Link.launch(before(cs, L.Link.wake(l, c)), L.Who.one{})))))

# The wake
# --------

def answer.tab(b: Bool, +l: L.Link, +c: U32, +x: L.Call, h: D.Tab(c, L.Link.calls(l)), a: D.Calm(c, x)) -> D.Tab(c, L.Link.calls(L.Link.answer.if(b, l, c, x, L.Answer.local{}))):
  match b:
    case False{}:
      h
    case True{}:
      +y = {L.Call.with_answer(x, L.Answer.local{}) : L.Call}
      +p = {L.Link.put(l, c, y) : L.Link}
      +m = {L.Link.far(p, L.Call.from(x), c) : L.Link}
      +f = {L.Dict.has(~Unit, L.Side.awaits(L.Link.side(m, L.Call.from(x))), c) : Bool}
      %Equal.sym(Ma.Calls(), L.Link.calls(L.Link.push(m, L.Call.from(x), f, L.What.answer{}, c)), L.Link.calls(m), At.push.calls(m, L.Call.from(x), f, L.What.answer{}, c)) : D.Tab(c, _)
      %Equal.sym(Ma.Calls(), L.Link.calls(m), L.Link.calls(p), At.set.calls(p, L.Call.from(x), L.Side.with_near(L.Link.side(p, L.Call.from(x)), Tr.Tree.del(~Unit, L.Side.near(L.Link.side(p, L.Call.from(x))), c)))) : D.Tab(c, _)
      %Equal.sym(Ma.Calls(), L.Link.calls(p), Tr.Tree.add(~L.Call, L.Link.calls(l), c, y), At.put.calls(l, c, y)) : D.Tab(c, _)
      D.tab.put(c, L.Link.calls(l), c, y, h, De.answer.calm(x, L.Answer.local{}, c, a))

def answered(+l: L.Link, +c: U32, +a: Wk.Loud(False{}, l), h: G.Awaited(l, c), +t: D.Tab(c, L.Link.calls(l))) -> D.Due(c, L.Link.answer(l, c, L.Answer.local{})):
  match h:
    case Tuple{h1, +w}:
      +x = L.Link.call(l, c)
      +o = {Wk.there(I.call(l, c), h1) : K.P2(So(L.Call.is_open(x) && L.Answer.is_none(L.Call.answer(x))), So(L.Who.is_same(L.Call.from(x), L.Who.one{})))}
      Tuple{Wk.first.answer(l, c, a, w, o), Tuple{Gd.first.answer(l, c, a, w, o), answer.tab(L.Call.is_open(x) && L.Answer.is_none(L.Call.answer(x)), l, c, x, t, D.there(c, I.call(l, c), Ev.out(k => D.Opt(c, Tr.Tree.get(~L.Call, L.Link.calls(l), k)), t, c)))}}

# LAW: a wake makes that main can go on
def woken(+l: L.Link, +c: U32, a: Wk.Loud(False{}, l), h: G.Awaited(l, c), t: D.Tab(c, L.Link.calls(l))) -> D.Due(c, L.Link.wake(l, c)):
  +k = {L.Link.answer(l, c, L.Answer.local{}) : L.Link}
  +n = U32.to_nat(L.Supply.top(L.Link.names(l)))
  +x = L.Link.call(k, c)
  De.stop.then(L.Link.stop(k, c), Nil{}, more => j => L.Link.stops(n, more, j), c, De.stop_by(L.Call.runs(x), c, k, c, x, answered(l, c, a, h, t), {==}), +more => +j => i => De.stops(n, more, c, j, i))

def gives(cs: List<&2, Cell>, +c: U32, +l: L.Link, h: D.Due(c, l)) -> D.Due(c, give_ups(cs, l)):
  match cs:
    case Nil{}:
      h
    case Con{Cell{+w, +k}, +rest}:
      gives(rest, c, L.Link.give_up(l, w, k), Dr.give_up(c, l, w, k, h))

def launched(x: L.Launch, -c: U32, h: D.Due(c, Dr.Launch.link(x))) -> D.Due(c, G.Launch.link(x)):
  match x:
    case L.Launch{_, _}:
      h

def held(+cs: List<&2, Cell>, +c: U32, +l: L.Link, h: D.Due(c, l)) -> D.Due(c, before(cs, l)):
  +m = {L.Link.clean(give_ups(cs, l)) : L.Link}
  launched(L.Link.launch(m, L.Who.two{}), c, Dr.launch(c, m, Dr.clean(c, give_ups(cs, l), gives(cs, c, l, h))))

# LAW
def on(+l: L.Link, +c: U32, +cs: List<&2, Cell>) -> On.law(l, c, cs):
  h => i => w => t => D.runs(c, before(cs, L.Link.wake(l, c)), held(cs, c, L.Link.wake(l, c), woken(l, c, Gd.first.loud(l, h, i), w, t)))
