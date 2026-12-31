# After a wake main starts in the same step
# =========================================
#
# Between the wake and the start of main come other takes, the cells that the pair gives up, a clean, and the start of role two (Both.say of nest.bend). Nothing of it takes the answer away.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../role.bend as Ro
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
import ./due_told.bend as Dt
import ./marks_step.bend as Ms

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

# what a later take of the same step does: role two was taken in, or it ended, or its wait was ended. w: who is looked at first
type Take is Data:
  Take.told{w: L.Who, ps: List<&2, L.Part>, ns: List<&2, Ro.Note>, last: Ro.Last, q: Maybe<&2, L.Body>}
  Take.died{w: L.Who}
  Take.lost{}
  Take.wake{w: L.Who, c: U32}
  Take.idle{w: L.Who}

def looked(+l: L.Link, +w: L.Who) -> L.Link:
  Ms.Acting.link(L.Link.act(l, w))

def take(t: Take, +l: L.Link) -> L.Link:
  match t:
    case Take.told{+w, +ps, +ns, +x, +q}:
      L.Link.told(L.Link.taken(looked(l, w), L.Who.two{}), L.Who.two{}, ps, ns, x, q)
    case Take.died{+w}:
      L.Link.died(L.Link.taken(looked(l, w), L.Who.two{}), L.Who.two{})
    case Take.lost{}:
      L.Link.died(l, L.Who.two{})
    case Take.wake{+w, +c}:
      L.Link.wake(looked(l, w), c)
    case Take.idle{+w}:
      looked(l, w)

def takes(ts: List<&2, Take>, l: L.Link) -> L.Link:
  match ts:
    case Nil{}:
      l
    case Con{+t, +rest}:
      takes(rest, take(t, l))

# the pair has two roles, and each new call gets a free number (Supplies of whole.bend)
def Real.one(t: Take, +l: L.Link) -> Data:
  match t:
    case Take.told{+w, +ps, +ns, _, _}:
      K.P2(So(Bool.not(L.Who.is_same(w, L.Who.out{}))), Dt.Frees(ns, L.Who.two{}, L.Link.parts(ps, L.Who.two{}, L.Link.taken(looked(l, w), L.Who.two{}))))
    case Take.died{+w}:
      So(Bool.not(L.Who.is_same(w, L.Who.out{})))
    case Take.lost{}:
      Unit
    case Take.wake{+w, _}:
      So(Bool.not(L.Who.is_same(w, L.Who.out{})))
    case Take.idle{+w}:
      So(Bool.not(L.Who.is_same(w, L.Who.out{})))

def Real(ts: List<&2, Take>, +l: L.Link) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{+t, +rest}:
      K.P2(Real.one(t, l), Real(rest, take(t, l)))

# LAW: main waits for c. c is a part of no call (clauses under and parent of inv.bend: main runs no call), and is no offer of role two (clause names)
def On.law(+l: L.Link, +c: U32, +ts: List<&2, Take>, +cs: List<&2, Cell>) -> Type:
  G.Mine(l) -> So(L.Side.is_idle(G.one(l))) -> G.Awaited(l, c) -> D.Tab(c, L.Link.calls(l)) -> D.Opens(c, D.open2(l)) -> Real(ts, L.Link.wake(l, c)) ->
    So(L.Side.runs(G.one(G.Launch.link(L.Link.launch(before(cs, takes(ts, L.Link.wake(l, c))), L.Who.one{})))))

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

def answer.open(b: Bool, +l: L.Link, +c: U32, +x: L.Call) -> {D.open2(L.Link.answer.if(b, l, c, x, L.Answer.local{})) == D.open2(l) : L.Dict(U32)}:
  match b:
    case False{}:
      {==}
    case True{}:
      +w = {L.Call.from(x) : L.Who}
      +p = {L.Link.put(l, c, L.Call.with_answer(x, L.Answer.local{})) : L.Link}
      +t = {Tr.Tree.del(~Unit, L.Side.near(L.Link.side(p, w)), c) : L.Marks()}
      +m = {L.Link.far(p, w, c) : L.Link}
      +s = {L.Link.side(m, w) : L.Side}
      +f = {L.Dict.has(~Unit, L.Side.awaits(s), c) : Bool}
      +e1 = {Equal.cong(L.Side, L.Dict(U32), z => L.Side.open(z), L.Link.side(p, L.Who.two{}), L.Link.side(l, L.Who.two{}), At.put.side(l, c, L.Call.with_answer(x, L.Answer.local{}), L.Who.two{})) : {D.open2(p) == D.open2(l) : L.Dict(U32)}}
      +e2 = {D.open.set(p, w, L.Side.with_near(L.Link.side(p, w), t), D.near.open(L.Link.side(p, w), t)) : {D.open2(m) == D.open2(p) : L.Dict(U32)}}
      +n = {L.Link.push(m, w, f, L.What.answer{}, c) : L.Link}
      +e3 = {D.push.open(L.Side.is_dead(s), m, w, L.Side.push(s, f, L.What.answer{}, c), D.pushed.open(s, f, L.What.answer{}, c)) : {D.open2(n) == D.open2(m) : L.Dict(U32)}}
      Equal.trans(L.Dict(U32), D.open2(n), D.open2(m), D.open2(l), e3, Equal.trans(L.Dict(U32), D.open2(m), D.open2(p), D.open2(l), e2, e1))

def answered(+l: L.Link, +c: U32, +a: Wk.Loud(False{}, l), h: G.Awaited(l, c), +t: D.Tab(c, L.Link.calls(l)), p: D.Opens(c, D.open2(l))) -> D.Due(c, L.Link.answer(l, c, L.Answer.local{})):
  match h:
    case Tuple{h1, +w}:
      +x = L.Link.call(l, c)
      +o = {Wk.there(I.call(l, c), h1) : K.P2(So(L.Call.is_open(x) && L.Answer.is_none(L.Call.answer(x))), So(L.Who.is_same(L.Call.from(x), L.Who.one{})))}
      Tuple{Wk.first.answer(l, c, a, w, o), Tuple{Gd.first.answer(l, c, a, w, o), Tuple{answer.tab(L.Call.is_open(x) && L.Answer.is_none(L.Call.answer(x)), l, c, x, t, D.there(c, I.call(l, c), Ev.out(k => D.Opt(c, Tr.Tree.get(~L.Call, L.Link.calls(l), k)), t, c))),
        (%Equal.sym(L.Dict(U32), D.open2(L.Link.answer(l, c, L.Answer.local{})), D.open2(l), answer.open(L.Call.is_open(x) && L.Answer.is_none(L.Call.answer(x)), l, c, x)) : D.Opens(c, _); p)}}}

# LAW: a wake makes that main can go on
def woken(+l: L.Link, +c: U32, a: Wk.Loud(False{}, l), h: G.Awaited(l, c), t: D.Tab(c, L.Link.calls(l)), p: D.Opens(c, D.open2(l))) -> D.Due(c, L.Link.wake(l, c)):
  +k = {L.Link.answer(l, c, L.Answer.local{}) : L.Link}
  +n = U32.to_nat(L.Supply.top(L.Link.names(l)))
  +x = L.Link.call(k, c)
  De.stop.then(L.Link.stop(k, c), Nil{}, more => j => L.Link.stops(n, more, j), c, De.stop_by(L.Call.runs(x), c, k, c, x, answered(l, c, a, h, t, p), {==}), +more => +j => i => De.stops(n, more, c, j, i))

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

def looked.due(+c: U32, +l: L.Link, +w: L.Who, h: D.Due(c, l), g: So(Bool.not(L.Who.is_same(w, L.Who.out{})))) -> D.Due(c, looked(l, w)):
  Dt.act(c, l, w, h, K.not.t(L.Who.is_same(w, L.Who.out{}), g))

def took(t: Take, +c: U32, +l: L.Link, h: D.Due(c, l), g: Real.one(t, l)) -> D.Due(c, take(t, l)):
  match t g:
    case Take.told{+w, +ps, +ns, +x, +q} Tuple{a, f}:
      Dt.told(c, L.Link.taken(looked(l, w), L.Who.two{}), ps, ns, x, q, Dt.taken(c, looked(l, w), looked.due(c, l, w, h, a)), f)
    case Take.died{+w} a:
      Dt.died(c, L.Link.taken(looked(l, w), L.Who.two{}), Dt.taken(c, looked(l, w), looked.due(c, l, w, h, a)))
    case Take.lost{} _:
      Dt.died(c, l, h)
    case Take.wake{+w, +d} a:
      Dt.wake(c, looked(l, w), d, looked.due(c, l, w, h, a))
    case Take.idle{+w} a:
      looked.due(c, l, w, h, a)

def tooks(ts: List<&2, Take>, +c: U32, +l: L.Link, h: D.Due(c, l), g: Real(ts, l)) -> D.Due(c, takes(ts, l)):
  match ts g:
    case Nil{} _:
      h
    case Con{+t, +rest} Tuple{a, b}:
      tooks(rest, c, take(t, l), took(t, c, l, h, a), b)

# LAW
def on(+l: L.Link, +c: U32, +ts: List<&2, Take>, +cs: List<&2, Cell>) -> On.law(l, c, ts, cs):
  h => i => w => t => p => r =>
    D.runs(c, before(cs, takes(ts, L.Link.wake(l, c))), held(cs, c, takes(ts, L.Link.wake(l, c)), tooks(ts, c, L.Link.wake(l, c), woken(l, c, Gd.first.loud(l, h, i), w, t, p), r)))
