# What the state of a link means
# ==============================
#
# Three talks go on: that of role one, that of role two, and that of the outside. Here is what each field of the link says of them, and what
# holds inside of the link. Inv is all of it. There is no proof here, so a run can test it.
#
# d: the item of each node. g: how deep each call is in the calls that it is a part of. A talk of a role is the one after its last message, and after the row of the step that runs.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../partner.bend as Pa
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../link.bend as L
import ./every.bend as Ev

def Items() -> Data:
  L.Dict(Bo.Item)

def by(-A: Data, -B: Data, m: Maybe<&2, A>, f: A -> Maybe<&2, B>) -> Maybe<&2, B>:
  match m:
    case Some{x}:
      f(x)
    case None{}:
      None{}

# it is there, and is right
def there(-A: Data, m: Maybe<&2, A>, f: A -> Bool) -> Bool:
  match m:
    case Some{x}:
      f(x)
    case None{}:
      False{}

def is_at(m: Maybe<&2, U32>, +k: U32) -> Bool:
  there(U32, m, n => U32.is_eq(n, k))

def has(ks: L.Us(), +k: U32) -> Bool:
  match ks:
    case Nil{}:
      False{}
    case Con{j, rest}:
      U32.is_eq(j, k) || has(rest, k)

def in_queue(q: L.Queue, +k: U32) -> Bool:
  match q:
    case L.Queue{todo, late}:
      has(todo, k) || has(late, k)

def answers(n: L.News) -> L.Queue:
  match n:
    case L.News{a, _, _}:
      a

def submits(n: L.News) -> L.Queue:
  match n:
    case L.News{_, s, _}:
      s

def cancels(n: L.News) -> L.Queue:
  match n:
    case L.News{_, _, c}:
      c

def item(d: Items(), n: U32) -> Maybe<&2, Bo.Item>:
  Tr.Tree.get(~Bo.Item, d, n)

def call(l: L.Link, c: U32) -> Maybe<&2, L.Call>:
  Tr.Tree.get(~L.Call, L.Link.calls(l), c)

def offer(d: Items(), x: L.Call) -> Maybe<&2, Pa.Offer>:
  Ro.Item.offer(item(d, L.Call.node(x)))

# What a call c has
# -----------------

def of(l: L.Link, c: U32, p: L.Call -> Bool) -> Bool:
  there(L.Call, call(l, c), p)

def c.has(l: L.Link, c: U32) -> Bool:
  L.Dict.has(~L.Call, L.Link.calls(l), c)

def c.open(l: L.Link, c: U32) -> Bool:
  of(l, c, x => L.Call.is_open(x))

def c.from(l: L.Link, c: U32, +w: L.Who) -> Bool:
  of(l, c, x => L.Who.is_same(L.Call.from(x), w))

def c.ticket(l: L.Link, c: U32, +t: U32) -> Bool:
  of(l, c, x => U32.is_eq(L.Call.t(x), t))

def c.under(l: L.Link, c: U32, +k: U32) -> Bool:
  of(l, c, x => is_at(L.Call.under(x), k))

def c.is_part(l: L.Link, c: U32) -> Bool:
  of(l, c, x => Maybe.is_some(&2, U32, L.Call.under(x)))

def c.root(l: L.Link, c: U32, +r: U32) -> Bool:
  of(l, c, x => is_at(L.Call.root(x), r))

def c.is_rooted(l: L.Link, c: U32) -> Bool:
  of(l, c, x => Maybe.is_some(&2, U32, L.Call.root(x)))

# w did not hear of it yet
def c.new(l: L.Link, c: U32, +w: L.Who) -> Bool:
  of(l, c, x => L.Runs.is_new(L.Call.runs(x), w))

# w has it: its row brought it
def c.at(l: L.Link, c: U32, +w: L.Who) -> Bool:
  of(l, c, x => L.Runs.is_at(L.Call.runs(x), w))

# w has it, and did not hear yet that nobody needs it
def c.stop(l: L.Link, c: U32, +w: L.Who) -> Bool:
  of(l, c, x => L.Runs.is_stop(L.Call.runs(x), w))

def c.idle(l: L.Link, c: U32) -> Bool:
  of(l, c, x => L.Runs.is_none(L.Call.runs(x)))

def Runs.goes(r: L.Runs) -> Bool:
  match r:
    case L.Runs.new{_}:
      True{}
    case L.Runs.at{_}:
      True{}
    case L.Runs.stop{_}:
      False{}
    case L.Runs.none{}:
      False{}

def c.goes(l: L.Link, c: U32) -> Bool:
  of(l, c, x => Runs.goes(L.Call.runs(x)))

def Runs.stops(r: L.Runs) -> Bool:
  match r:
    case L.Runs.stop{_}:
      True{}
    case L.Runs.new{_}:
      False{}
    case L.Runs.at{_}:
      False{}
    case L.Runs.none{}:
      False{}

def c.stops(l: L.Link, c: U32) -> Bool:
  of(l, c, x => Runs.stops(L.Call.runs(x)))

def c.near(l: L.Link, c: U32) -> Bool:
  of(l, c, x => L.Runs.is_near(L.Call.runs(x)))

# it has no answer yet
def c.silent(l: L.Link, c: U32) -> Bool:
  of(l, c, x => L.Answer.is_none(L.Call.answer(x)))

def Answer.at(a: L.Answer, +n: U32) -> Bool:
  match a:
    case L.Answer.value{v}:
      U32.is_eq(v, n)
    case L.Answer.none{}:
      False{}
    case L.Answer.local{}:
      False{}

def c.value(l: L.Link, c: U32, +n: U32) -> Bool:
  of(l, c, x => Answer.at(L.Call.answer(x), n))

def c.node(l: L.Link, c: U32, +n: U32) -> Bool:
  of(l, c, x => U32.is_eq(L.Call.node(x), n))

def c.part(l: L.Link, c: U32, +e: U32) -> Bool:
  of(l, c, x => L.Dict.has(~Unit, L.Call.parts(x), e))

def c.away(l: L.Link, c: U32, +e: U32) -> Bool:
  of(l, c, x => L.Dict.has(~Unit, L.Call.away(x), e))

# What a side w has
# -----------------

def s.open(l: L.Link, w: L.Who, t: U32, +c: U32) -> Bool:
  is_at(Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, w)), t), c)

def s.work(l: L.Link, w: L.Who, c: U32) -> Bool:
  L.Dict.has(~Unit, L.Side.work(L.Link.side(l, w)), c)

def s.near(l: L.Link, w: L.Who, c: U32) -> Bool:
  L.Dict.has(~Unit, L.Side.near(L.Link.side(l, w)), c)

def s.awaits(l: L.Link, w: L.Who, c: U32) -> Bool:
  L.Dict.has(~Unit, L.Side.awaits(L.Link.side(l, w)), c)

def s.first(l: L.Link, w: L.Who, +c: U32) -> Bool:
  has(L.Side.first(L.Link.side(l, w)), c)

def s.answers(l: L.Link, w: L.Who, +c: U32) -> Bool:
  in_queue(answers(L.Side.news(L.Link.side(l, w))), c)

def s.submits(l: L.Link, w: L.Who, +c: U32) -> Bool:
  in_queue(submits(L.Side.news(L.Link.side(l, w))), c)

def s.cancels(l: L.Link, w: L.Who, +c: U32) -> Bool:
  in_queue(cancels(L.Side.news(L.Link.side(l, w))), c)

def s.dead(l: L.Link, w: L.Who) -> Bool:
  L.Side.is_dead(L.Link.side(l, w))

def s.runs(l: L.Link, w: L.Who) -> Bool:
  L.Side.runs(L.Link.side(l, w))

def Wait.names(x: L.Wait) -> L.Us():
  match x:
    case L.Wait.named{cs, _}:
      cs
    case _:
      Nil{}

def Wait.wakes(x: L.Wait) -> L.Us():
  match x:
    case L.Wait.named{_, wake}:
      wake
    case _:
      Nil{}

def s.named(l: L.Link, w: L.Who, +c: U32) -> Bool:
  has(Wait.names(L.Side.wait(L.Link.side(l, w))), c)

# it waits for c, and did not look yet whether the other role has it
def s.wakes(l: L.Link, w: L.Who, +c: U32) -> Bool:
  has(Wait.wakes(L.Side.wait(L.Link.side(l, w))), c)

def is_user(x: L.Wait) -> Bool:
  match x:
    case L.Wait.user{}:
      True{}
    case _:
      False{}

def s.waits_user(l: L.Link, w: L.Who) -> Bool:
  is_user(L.Side.wait(L.Link.side(l, w)))

# it has a word of the user
def s.word(l: L.Link, w: L.Who) -> Bool:
  Maybe.is_some(&2, Ro.Say<L.Body>, L.Side.user(L.Link.side(l, w)))

def s.cell(l: L.Link, w: L.Who, k: U32, +n: U32) -> Bool:
  is_at(Tr.Tree.get(~U32, L.View.cells(L.Side.view(L.Link.side(l, w))), k), n)

def s.has(l: L.Link, w: L.Who, n: U32, +k: U32) -> Bool:
  is_at(Tr.Tree.get(~U32, L.View.has(L.Side.view(L.Link.side(l, w))), n), k)

def s.key(l: L.Link, w: L.Who, k: U32, +n: U32) -> Bool:
  is_at(Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, w)), k), n)

# Nodes and what they say
# -----------------------

def shape(l: L.Link, n: U32) -> Maybe<&2, L.Shape>:
  Tr.Tree.get(~L.Shape, L.Link.shapes(l), n)

def l.node(l: L.Link, n: U32) -> Bool:
  Maybe.is_some(&2, L.Shape, shape(l, n))

def l.kid(l: L.Link, n: U32, +k: U32) -> Bool:
  there(L.Shape, shape(l, n), x => has(L.Shape.kids(x), k))

def d.item(d: Items(), n: U32) -> Bool:
  Maybe.is_some(&2, Bo.Item, item(d, n))

def d.value(d: Items(), n: U32) -> Bool:
  Maybe.is_some(&2, Fl.Val, Ro.Item.value(item(d, n)))

def d.offer(l: L.Link, +d: Items(), c: U32) -> Bool:
  of(l, c, x => Maybe.is_some(&2, Pa.Offer, offer(d, x)))

def Answer.says(a: L.Answer, d: Items()) -> Bool:
  match a:
    case L.Answer.value{v}:
      d.value(d, v)
    case L.Answer.none{}:
      True{}
    case L.Answer.local{}:
      True{}

def d.answer(l: L.Link, +d: Items(), c: U32) -> Bool:
  of(l, c, x => Answer.says(L.Call.answer(x), d))

# How deep a call is
# ------------------

def Ranks() -> Data:
  L.Dict(Nat)

def rank(g: Ranks(), c: U32) -> Nat:
  Maybe.default(&2, Nat, Tr.Tree.get(~Nat, g, c), 0n)

def g.less(+g: Ranks(), a: U32, b: U32) -> Bool:
  Nat.is_lt(rank(g, a), rank(g, b))

# What may be wrong for a while
# -----------------------------
#
# In the middle of a step. stops: calls that nobody needs, still to be stopped. tidies: calls that are over, still to be taken out. freed: roots
# whose calls outside are gone, still to be stopped. outs: calls outside, still to be freed. parts: calls whose parent does not list them any longer, still to be closed. bares: calls
# whose parts are gone. over: a side whose wait ends with the row that is made now. dies: a side that is ending. row: the side that gets a row now, and
# what was in its queues before (answers, new calls, calls that nobody needs, and answers that it waits for by their names)

type Row is Data:
  Row{w: L.Who, as: L.Us(), ss: L.Us(), cs: L.Us(), fs: L.Us()}

type Due is Data:
  Due{dies: Maybe<&2, L.Who>, row: Maybe<&2, Row>}

type X is Data:
  X{stops: L.Us(), tidies: L.Us(), freed: L.Us(), outs: L.Us(), parts: L.Us(), bares: L.Us(), over: Maybe<&2, L.Who>, due: Due}

def X.none() -> X:
  X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, Due{None{}, None{}}}

def is_who(m: Maybe<&2, L.Who>, +w: L.Who) -> Bool:
  there(L.Who, m, v => L.Who.is_same(v, w))

def x.stops(x: X, +c: U32) -> Bool:
  match x:
    case X{cs, _, _, _, _, _, _, _}:
      has(cs, c)

def x.tidies(x: X, +c: U32) -> Bool:
  match x:
    case X{_, cs, _, _, _, _, _, _}:
      has(cs, c)

def x.is_freed(x: X, +c: U32) -> Bool:
  match x:
    case X{_, _, cs, _, _, _, _, _}:
      has(cs, c)

def x.freed(l: L.Link, +x: X, c: U32) -> Bool:
  of(l, c, y => there(U32, L.Call.root(y), (+r) => x.is_freed(x, r)))

def x.outs(x: X, +c: U32) -> Bool:
  match x:
    case X{_, _, _, cs, _, _, _, _}:
      has(cs, c)

def x.parts(x: X, +c: U32) -> Bool:
  match x:
    case X{_, _, _, _, cs, _, _, _}:
      has(cs, c)

def x.bares(x: X, +c: U32) -> Bool:
  match x:
    case X{_, _, _, _, _, cs, _, _}:
      has(cs, c)

def x.over(x: X, +w: L.Who) -> Bool:
  match x:
    case X{_, _, _, _, _, _, m, _}:
      is_who(m, w)

def x.due(x: X) -> Due:
  match x:
    case X{_, _, _, _, _, _, _, u}:
      u

def Due.dies(u: Due) -> Maybe<&2, L.Who>:
  match u:
    case Due{m, _}:
      m

def Due.row(u: Due) -> Maybe<&2, Row>:
  match u:
    case Due{_, m}:
      m

def x.dies(x: X, +w: L.Who) -> Bool:
  is_who(Due.dies(x.due(x)), w)

def row_a(m: Maybe<&2, Row>, +w: L.Who, +c: U32) -> Bool:
  match m:
    case Some{Row{v, q, _, _, _}}:
      L.Who.is_same(v, w) && has(q, c)
    case None{}:
      False{}

def x.row_a(x: X, +w: L.Who, +c: U32) -> Bool:
  row_a(Due.row(x.due(x)), w, c)

def row_s(m: Maybe<&2, Row>, +w: L.Who, +c: U32) -> Bool:
  match m:
    case Some{Row{v, _, q, _, _}}:
      L.Who.is_same(v, w) && has(q, c)
    case None{}:
      False{}

def x.row_s(x: X, +w: L.Who, +c: U32) -> Bool:
  row_s(Due.row(x.due(x)), w, c)

def row_c(m: Maybe<&2, Row>, +w: L.Who, +c: U32) -> Bool:
  match m:
    case Some{Row{v, _, _, q, _}}:
      L.Who.is_same(v, w) && has(q, c)
    case None{}:
      False{}

def x.row_c(x: X, +w: L.Who, +c: U32) -> Bool:
  row_c(Due.row(x.due(x)), w, c)

def row_f(m: Maybe<&2, Row>, +w: L.Who, +c: U32) -> Bool:
  match m:
    case Some{Row{v, _, _, _, q}}:
      L.Who.is_same(v, w) && has(q, c)
    case None{}:
      False{}

def x.row_f(x: X, +w: L.Who, +c: U32) -> Bool:
  row_f(Due.row(x.due(x)), w, c)

# What holds for a side v and the numbers c, k and r
# --------------------------------------------------

type Spots is Data:
  Spots{v: L.Who, c: U32, k: U32, r: U32}

# a call stays while somebody counts on it, or runs it
def is.lives(+l: L.Link, -d: Items(), -g: Ranks(), +x: X, -v: L.Who, +c: U32, -k: U32, -r: U32) -> Bool:
  Tt.so(c.has(l, c), (c.open(l, c) || (Bool.not(c.idle(l, c)) || x.tidies(x, c))))

# nobody runs a call of his own
def is.own(+l: L.Link, -d: Items(), -g: Ranks(), -x: X, +v: L.Who, +c: U32, -k: U32, -r: U32) -> Bool:
  Tt.so(c.from(l, c, v), Bool.not((c.new(l, c, v) || (c.at(l, c, v) || c.stop(l, c, v)))))

# a call of the outside is a part of nothing, and only a helper gets one
def is.top(+l: L.Link, -d: Items(), -g: Ranks(), -x: X, -v: L.Who, +c: U32, -k: U32, -r: U32) -> Bool:
  Tt.so(c.from(l, c, L.Who.out{}), (Bool.not(L.Link.main(l)) && (Bool.not(c.is_part(l, c)) && Bool.not(c.is_rooted(l, c)))))

# only main has offers that are a part of no call of the outside
def is.rooted(+l: L.Link, -d: Items(), -g: Ranks(), -x: X, -v: L.Who, +c: U32, -k: U32, -r: U32) -> Bool:
  Tt.so((c.has(l, c) && Bool.not(c.from(l, c, L.Who.out{}))), Tt.same(c.is_rooted(l, c), Bool.not(L.Link.main(l))))

# only main has offers that are a part of nothing
def is.parent(+l: L.Link, -d: Items(), -g: Ranks(), -x: X, -v: L.Who, +c: U32, -k: U32, -r: U32) -> Bool:
  Tt.so((c.has(l, c) && Bool.not(c.from(l, c, L.Who.out{}))), Tt.same(c.is_part(l, c), Bool.not((L.Link.main(l) && c.from(l, c, L.Who.one{})))))

# main runs no call
def is.main(+l: L.Link, -d: Items(), -g: Ranks(), -x: X, -v: L.Who, +c: U32, -k: U32, -r: U32) -> Bool:
  Tt.so(L.Link.main(l), Bool.not((c.new(l, c, L.Who.one{}) || (c.at(l, c, L.Who.one{}) || c.stop(l, c, L.Who.one{})))))

# the ticket k of an open call names it
def is.ticket(+l: L.Link, -d: Items(), -g: Ranks(), -x: X, +v: L.Who, +c: U32, +k: U32, -r: U32) -> Bool:
  Tt.so((c.open(l, c) && (c.from(l, c, v) && c.ticket(l, c, k))), s.open(l, v, k, c))

# a ticket names an open call
def is.names(+l: L.Link, -d: Items(), -g: Ranks(), -x: X, +v: L.Who, +c: U32, +k: U32, -r: U32) -> Bool:
  Tt.so(s.open(l, v, k, c), (c.open(l, c) && (c.from(l, c, v) && c.ticket(l, c, k))))

# the work of a side is the calls that it runs
def is.work(+l: L.Link, -d: Items(), -g: Ranks(), -x: X, +v: L.Who, +c: U32, -k: U32, -r: U32) -> Bool:
  Tt.same(s.work(l, v, c), (c.new(l, c, v) || (c.at(l, c, v) || c.stop(l, c, v))))

# the call k that c is a part of is still with the one who offered c
def is.under(+l: L.Link, -d: Items(), -g: Ranks(), -x: X, +v: L.Who, +c: U32, +k: U32, -r: U32) -> Bool:
  Tt.so((c.open(l, c) && (c.under(l, c, k) && c.from(l, c, v))), (c.at(l, k, v) || c.stop(l, k, v)))

# and it lists c
def is.listed(+l: L.Link, -d: Items(), -g: Ranks(), +x: X, -v: L.Who, +c: U32, +k: U32, -r: U32) -> Bool:
  Tt.so((c.open(l, c) && c.under(l, c, k)), (c.part(l, k, c) || x.parts(x, c)))

# and both have one root
def is.from_root(+l: L.Link, -d: Items(), -g: Ranks(), -x: X, -v: L.Who, +c: U32, +k: U32, +r: U32) -> Bool:
  Tt.so((c.open(l, c) && c.under(l, c, k)), Tt.same(c.root(l, c, r), Tt.pick(c.from(l, k, L.Who.out{}), U32.is_eq(k, r), c.root(l, k, r))))

# the parts have an order, so there are no rings
def is.rank(+l: L.Link, -d: Items(), +g: Ranks(), -x: X, -v: L.Who, +c: U32, +k: U32, -r: U32) -> Bool:
  Tt.so((c.open(l, c) && c.under(l, c, k)), g.less(g, k, c))

# what a call lists is open, and a part of it
def is.parts(+l: L.Link, -d: Items(), -g: Ranks(), -x: X, -v: L.Who, +c: U32, +k: U32, -r: U32) -> Bool:
  Tt.so(c.part(l, c, k), (c.open(l, k) && c.under(l, k, c)))

# a root lists the calls that the outside has
def is.away(+l: L.Link, -d: Items(), -g: Ranks(), -x: X, -v: L.Who, +c: U32, +k: U32, -r: U32) -> Bool:
  Tt.so(c.has(l, c), Tt.same(c.away(l, c, k), (c.root(l, k, c) && (c.at(l, k, L.Who.out{}) || c.stop(l, k, L.Who.out{})))))

# the outside has parts only of its open calls
def is.root(+l: L.Link, -d: Items(), -g: Ranks(), -x: X, -v: L.Who, +c: U32, +k: U32, -r: U32) -> Bool:
  Tt.so((c.root(l, c, k) && (c.at(l, c, L.Who.out{}) || c.stop(l, c, L.Who.out{}))), (c.open(l, k) && c.from(l, k, L.Who.out{})))

# v will hear of a new call
def is.submit(+l: L.Link, -d: Items(), -g: Ranks(), +x: X, +v: L.Who, +c: U32, -k: U32, -r: U32) -> Bool:
  Tt.so((c.new(l, c, v) && Bool.not(x.dies(x, v))), (s.submits(l, v, c) || x.row_s(x, v, c)))

# v will hear that nobody needs the call
def is.cancel(+l: L.Link, -d: Items(), -g: Ranks(), +x: X, +v: L.Who, +c: U32, -k: U32, -r: U32) -> Bool:
  Tt.so((c.stop(l, c, v) && Bool.not(x.dies(x, v))), (s.cancels(l, v, c) || x.row_c(x, v, c)))

# v will hear the answer
def is.heard(+l: L.Link, -d: Items(), -g: Ranks(), +x: X, +v: L.Who, +c: U32, -k: U32, -r: U32) -> Bool:
  Tt.so((c.open(l, c) && (c.from(l, c, v) && (Bool.not(c.silent(l, c)) && Bool.not(x.dies(x, v))))), (s.answers(l, v, c) || x.row_a(x, v, c)))

# an answer that v waits for by its name comes first
def is.first(+l: L.Link, -d: Items(), -g: Ranks(), +x: X, +v: L.Who, +c: U32, -k: U32, -r: U32) -> Bool:
  Tt.so((Bool.not(s.runs(l, v)) && (Bool.not(x.over(x, v)) && (Bool.not(x.dies(x, v)) && (c.open(l, c) && (c.from(l, c, v) && (Bool.not(c.silent(l, c)) && s.awaits(l, v, c))))))), (s.first(l, v, c) || x.row_f(x, v, c)))

# an answer that comes first is one that v waits for
def is.firsts(+l: L.Link, -d: Items(), -g: Ranks(), +x: X, +v: L.Who, +c: U32, -k: U32, -r: U32) -> Bool:
  Tt.so((s.first(l, v, c) || x.row_f(x, v, c)), s.awaits(l, v, c))

# an offer that the other role has is near
def is.near(+l: L.Link, -d: Items(), -g: Ranks(), +x: X, +v: L.Who, +c: U32, -k: U32, -r: U32) -> Bool:
  Tt.so((Bool.not(L.Who.is_same(v, L.Who.out{})) && (Bool.not(x.dies(x, v)) && (c.open(l, c) && (c.from(l, c, v) && (c.silent(l, c) && c.near(l, c)))))), s.near(l, v, c))

# an open offer without an answer is with somebody
def is.goes(+l: L.Link, -d: Items(), -g: Ranks(), +x: X, -v: L.Who, +c: U32, -k: U32, -r: U32) -> Bool:
  Tt.so((c.open(l, c) && c.silent(l, c)), (c.goes(l, c) || (x.tidies(x, c) || x.freed(l, x, c))))

# a part of a call that nobody needs has its answer
def is.stopped(+l: L.Link, -d: Items(), -g: Ranks(), +x: X, -v: L.Who, +c: U32, +k: U32, -r: U32) -> Bool:
  Tt.so((c.open(l, c) && (c.under(l, c, k) && c.stops(l, k))), (Bool.not(c.silent(l, c)) || (x.stops(x, c) || x.parts(x, c))))

# somebody needs the answer of a call that goes on
def is.silent(+l: L.Link, -d: Items(), -g: Ranks(), +x: X, -v: L.Who, +c: U32, -k: U32, -r: U32) -> Bool:
  Tt.so(c.goes(l, c), ((c.open(l, c) && c.silent(l, c)) || x.stops(x, c)))

# the calls that a role waits for are open, and it looks at those that the other role has
def is.named(+l: L.Link, -d: Items(), -g: Ranks(), +x: X, +v: L.Who, +c: U32, -k: U32, -r: U32) -> Bool:
  Tt.so((Bool.not(s.runs(l, v)) && (Bool.not(x.over(x, v)) && s.named(l, v, c))), (s.awaits(l, v, c) && (c.open(l, c) && (c.from(l, c, v) && Tt.so((c.silent(l, c) && c.near(l, c)), s.wakes(l, v, c))))))

# v awaits only what it named
def is.awaits(+l: L.Link, -d: Items(), -g: Ranks(), -x: X, +v: L.Who, +c: U32, -k: U32, -r: U32) -> Bool:
  Tt.so(s.awaits(l, v, c), s.named(l, v, c))

# a role that ended has nothing more
def is.dead(+l: L.Link, -d: Items(), -g: Ranks(), +x: X, +v: L.Who, +c: U32, +k: U32, -r: U32) -> Bool:
  Tt.so((s.dead(l, v) && Bool.not(x.dies(x, v))), (Bool.not(s.cell(l, v, c, k)) && (Bool.not(s.key(l, v, c, k)) && (Bool.not(s.open(l, v, c, k)) && (Bool.not(s.work(l, v, c)) && Bool.not(s.runs(l, v)))))))

# only main hears the user, and only while it waits for that
def is.word(+l: L.Link, -d: Items(), -g: Ranks(), -x: X, +v: L.Who, -c: U32, -k: U32, -r: U32) -> Bool:
  Tt.so((s.word(l, v) || (s.waits_user(l, v) && Bool.not(s.runs(l, v)))), (L.Link.main(l) && (L.Who.is_same(v, L.Who.one{}) && s.waits_user(l, v))))

# the block of a key is there
def is.key_node(+l: L.Link, -d: Items(), -g: Ranks(), -x: X, +v: L.Who, +c: U32, +k: U32, -r: U32) -> Bool:
  Tt.so(s.key(l, v, c, k), l.node(l, k))

# so is that of a cell, which knows its cell. The outside has the number of the block for a cell
def is.cell_node(+l: L.Link, -d: Items(), -g: Ranks(), -x: X, +v: L.Who, +c: U32, +k: U32, -r: U32) -> Bool:
  Tt.so(s.cell(l, v, c, k), (l.node(l, k) && (s.has(l, v, k, c) && Tt.so(L.Who.is_same(v, L.Who.out{}), U32.is_eq(k, c)))))

# a block has no cell but its own
def is.node_cell(+l: L.Link, -d: Items(), -g: Ranks(), -x: X, +v: L.Who, +c: U32, +k: U32, -r: U32) -> Bool:
  Tt.so(s.has(l, v, k, c), s.cell(l, v, c, k))

# the block of a call is there
def is.call_node(+l: L.Link, -d: Items(), -g: Ranks(), -x: X, -v: L.Who, +c: U32, +k: U32, -r: U32) -> Bool:
  Tt.so(c.node(l, c, k), l.node(l, k))

# and that of an answer
def is.answer_node(+l: L.Link, -d: Items(), -g: Ranks(), -x: X, -v: L.Who, +c: U32, +k: U32, -r: U32) -> Bool:
  Tt.so(c.value(l, c, k), l.node(l, k))

# the block of a call says a call
def is.offer(+l: L.Link, +d: Items(), -g: Ranks(), -x: X, -v: L.Who, +c: U32, -k: U32, -r: U32) -> Bool:
  Tt.so(c.has(l, c), d.offer(l, d, c))

# that of an answer says a value
def is.value(+l: L.Link, +d: Items(), -g: Ranks(), -x: X, -v: L.Who, +c: U32, -k: U32, -r: U32) -> Bool:
  Tt.so(c.has(l, c), d.answer(l, d, c))

# each block says something
def is.item(+l: L.Link, +d: Items(), -g: Ranks(), -x: X, -v: L.Who, +c: U32, -k: U32, -r: U32) -> Bool:
  Tt.so(l.node(l, c), d.item(d, c))

# the children of a block are there, and are values
def is.kids(+l: L.Link, +d: Items(), -g: Ranks(), -x: X, -v: L.Who, +c: U32, +k: U32, -r: U32) -> Bool:
  Tt.so(l.kid(l, c, k), (l.node(l, k) && d.value(d, k)))

# what is to be stopped is open, or is to be taken out
def is.ends(+l: L.Link, -d: Items(), -g: Ranks(), +x: X, -v: L.Who, +c: U32, -k: U32, -r: U32) -> Bool:
  Tt.so(x.stops(x, c), (c.open(l, c) || (x.tidies(x, c) || Bool.not(c.has(l, c)))))

# who offered a call that is to be closed does not wait for it by its name
def is.offs(+l: L.Link, -d: Items(), -g: Ranks(), +x: X, +v: L.Who, +c: U32, -k: U32, -r: U32) -> Bool:
  Tt.so((x.parts(x, c) && (c.from(l, c, v) && s.named(l, v, c))), (s.runs(l, v) || x.over(x, v)))

# the calls outside of a root that is freed are still to be freed
def is.outs(+l: L.Link, -d: Items(), -g: Ranks(), +x: X, -v: L.Who, +c: U32, +k: U32, -r: U32) -> Bool:
  Tt.so((x.is_freed(x, c) && c.away(l, c, k)), x.outs(x, k))

# what is still to be freed is outside, and its root is freed
def is.outed(+l: L.Link, -d: Items(), -g: Ranks(), +x: X, -v: L.Who, +c: U32, -k: U32, -r: U32) -> Bool:
  Tt.so((x.outs(x, c) && c.has(l, c)), (x.freed(l, x, c) && (c.idle(l, c) || (c.new(l, c, L.Who.out{}) || (c.at(l, c, L.Who.out{}) || c.stop(l, c, L.Who.out{}))))))

# the outside waits for nothing by its name
def is.alone(+l: L.Link, -d: Items(), -g: Ranks(), -x: X, -v: L.Who, +c: U32, -k: U32, -r: U32) -> Bool:
  Bool.not(s.named(l, L.Who.out{}, c))

# a call that is over lists nothing
def is.bares(+l: L.Link, -d: Items(), -g: Ranks(), +x: X, -v: L.Who, +c: U32, +k: U32, -r: U32) -> Bool:
  Tt.so(x.bares(x, c), Bool.not(c.part(l, c, k)))

def no(b: Bool, n: U32, rest: L.Us()) -> L.Us():
  match b:
    case True{}:
      rest
    case False{}:
      Con{n, rest}

# each of them, so that a run can say which one fails
def fails.at(+l: L.Link, +d: Items(), +g: Ranks(), +x: X, y: Spots) -> L.Us():
  match y:
    case Spots{+v, +c, +k, +r}:
      no(is.lives(l, d, g, x, v, c, k, r), 0, no(is.own(l, d, g, x, v, c, k, r), 1, no(is.top(l, d, g, x, v, c, k, r), 2, no(is.rooted(l, d, g, x, v, c, k, r), 3, no(is.parent(l, d, g, x, v, c, k, r), 4, no(is.main(l, d, g, x, v, c, k, r), 5, no(is.ticket(l, d, g, x, v, c, k, r), 6, no(is.names(l, d, g, x, v, c, k, r), 7, no(is.work(l, d, g, x, v, c, k, r), 8, no(is.under(l, d, g, x, v, c, k, r), 9, no(is.listed(l, d, g, x, v, c, k, r), 10, no(is.from_root(l, d, g, x, v, c, k, r), 11, no(is.rank(l, d, g, x, v, c, k, r), 12, no(is.parts(l, d, g, x, v, c, k, r), 13, no(is.away(l, d, g, x, v, c, k, r), 14, no(is.root(l, d, g, x, v, c, k, r), 15, no(is.submit(l, d, g, x, v, c, k, r), 16, no(is.cancel(l, d, g, x, v, c, k, r), 17, no(is.heard(l, d, g, x, v, c, k, r), 18, no(is.first(l, d, g, x, v, c, k, r), 19, no(is.firsts(l, d, g, x, v, c, k, r), 20, no(is.near(l, d, g, x, v, c, k, r), 21, no(is.goes(l, d, g, x, v, c, k, r), 22, no(is.stopped(l, d, g, x, v, c, k, r), 23, no(is.silent(l, d, g, x, v, c, k, r), 24, no(is.named(l, d, g, x, v, c, k, r), 25, no(is.awaits(l, d, g, x, v, c, k, r), 26, no(is.dead(l, d, g, x, v, c, k, r), 27, no(is.word(l, d, g, x, v, c, k, r), 28, no(is.key_node(l, d, g, x, v, c, k, r), 29, no(is.cell_node(l, d, g, x, v, c, k, r), 30, no(is.node_cell(l, d, g, x, v, c, k, r), 31, no(is.call_node(l, d, g, x, v, c, k, r), 32, no(is.answer_node(l, d, g, x, v, c, k, r), 33, no(is.offer(l, d, g, x, v, c, k, r), 34, no(is.value(l, d, g, x, v, c, k, r), 35, no(is.item(l, d, g, x, v, c, k, r), 36, no(is.kids(l, d, g, x, v, c, k, r), 37, no(is.ends(l, d, g, x, v, c, k, r), 38, no(is.offs(l, d, g, x, v, c, k, r), 39, no(is.outs(l, d, g, x, v, c, k, r), 40, no(is.outed(l, d, g, x, v, c, k, r), 41, no(is.alone(l, d, g, x, v, c, k, r), 42, no(is.bares(l, d, g, x, v, c, k, r), 43, Nil{}))))))))))))))))))))))))))))))))))))))))))))

def Local(-l: L.Link, -d: Items(), -g: Ranks(), -x: X, y: Spots) -> Data:
  match y:
    case Spots{+v, +c, +k, +r}:
      K.P2({is.lives(l, d, g, x, v, c, k, r) == True{} : Bool}, K.P2({is.own(l, d, g, x, v, c, k, r) == True{} : Bool}, K.P2({is.top(l, d, g, x, v, c, k, r) == True{} : Bool}, K.P2({is.rooted(l, d, g, x, v, c, k, r) == True{} : Bool}, K.P2({is.parent(l, d, g, x, v, c, k, r) == True{} : Bool}, K.P2({is.main(l, d, g, x, v, c, k, r) == True{} : Bool}, K.P2({is.ticket(l, d, g, x, v, c, k, r) == True{} : Bool}, K.P2({is.names(l, d, g, x, v, c, k, r) == True{} : Bool}, K.P2({is.work(l, d, g, x, v, c, k, r) == True{} : Bool}, K.P2({is.under(l, d, g, x, v, c, k, r) == True{} : Bool}, K.P2({is.listed(l, d, g, x, v, c, k, r) == True{} : Bool}, K.P2({is.from_root(l, d, g, x, v, c, k, r) == True{} : Bool}, K.P2({is.rank(l, d, g, x, v, c, k, r) == True{} : Bool}, K.P2({is.parts(l, d, g, x, v, c, k, r) == True{} : Bool}, K.P2({is.away(l, d, g, x, v, c, k, r) == True{} : Bool}, K.P2({is.root(l, d, g, x, v, c, k, r) == True{} : Bool}, K.P2({is.submit(l, d, g, x, v, c, k, r) == True{} : Bool}, K.P2({is.cancel(l, d, g, x, v, c, k, r) == True{} : Bool}, K.P2({is.heard(l, d, g, x, v, c, k, r) == True{} : Bool}, K.P2({is.first(l, d, g, x, v, c, k, r) == True{} : Bool}, K.P2({is.firsts(l, d, g, x, v, c, k, r) == True{} : Bool}, K.P2({is.near(l, d, g, x, v, c, k, r) == True{} : Bool}, K.P2({is.goes(l, d, g, x, v, c, k, r) == True{} : Bool}, K.P2({is.stopped(l, d, g, x, v, c, k, r) == True{} : Bool}, K.P2({is.silent(l, d, g, x, v, c, k, r) == True{} : Bool}, K.P2({is.named(l, d, g, x, v, c, k, r) == True{} : Bool}, K.P2({is.awaits(l, d, g, x, v, c, k, r) == True{} : Bool}, K.P2({is.dead(l, d, g, x, v, c, k, r) == True{} : Bool}, K.P2({is.word(l, d, g, x, v, c, k, r) == True{} : Bool}, K.P2({is.key_node(l, d, g, x, v, c, k, r) == True{} : Bool}, K.P2({is.cell_node(l, d, g, x, v, c, k, r) == True{} : Bool}, K.P2({is.node_cell(l, d, g, x, v, c, k, r) == True{} : Bool}, K.P2({is.call_node(l, d, g, x, v, c, k, r) == True{} : Bool}, K.P2({is.answer_node(l, d, g, x, v, c, k, r) == True{} : Bool}, K.P2({is.offer(l, d, g, x, v, c, k, r) == True{} : Bool}, K.P2({is.value(l, d, g, x, v, c, k, r) == True{} : Bool}, K.P2({is.item(l, d, g, x, v, c, k, r) == True{} : Bool}, K.P2({is.kids(l, d, g, x, v, c, k, r) == True{} : Bool}, K.P2({is.ends(l, d, g, x, v, c, k, r) == True{} : Bool}, K.P2({is.offs(l, d, g, x, v, c, k, r) == True{} : Bool}, K.P2({is.outs(l, d, g, x, v, c, k, r) == True{} : Bool}, K.P2({is.outed(l, d, g, x, v, c, k, r) == True{} : Bool}, K.P2({is.alone(l, d, g, x, v, c, k, r) == True{} : Bool}, K.P2({is.bares(l, d, g, x, v, c, k, r) == True{} : Bool}, Unit))))))))))))))))))))))))))))))))))))))))))))

# The tables of the talk of a role w
# ----------------------------------

# w has the call: its row brought it, and w did not hear yet that nobody needs it
def is_with(r: L.Runs, +w: L.Who) -> Bool:
  match r:
    case L.Runs.at{v}:
      L.Who.is_same(v, w)
    case L.Runs.stop{v}:
      L.Who.is_same(v, w)
    case _:
      False{}

def role.got(d: Items(), l: L.Link, w: L.Who, k: U32) -> Maybe<&2, Bo.Item>:
  by(U32, Bo.Item, Tr.Tree.get(~U32, L.View.cells(L.Side.view(L.Link.side(l, w))), k), n => item(d, n))

def role.sent(d: Items(), l: L.Link, w: L.Who, k: U32) -> Maybe<&2, Bo.Item>:
  by(U32, Bo.Item, Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, w)), k), n => item(d, n))

def opened(p: Maybe<&2, U32>, o: Maybe<&2, Pa.Offer>) -> Maybe<&2, Ro.Open>:
  by(Pa.Offer, Ro.Open, o, t => Some{Ro.Open{p, t}})

def role.open(d: Items(), +l: L.Link, w: L.Who, t: U32) -> Maybe<&2, Ro.Open>:
  by(U32, Ro.Open, Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, w)), t), c => by(L.Call, Ro.Open, call(l, c), (+x) => opened(L.Call.under(x), offer(d, x))))

def role.work(d: Items(), l: L.Link, w: L.Who, c: U32) -> Maybe<&2, Pa.Offer>:
  by(L.Call, Pa.Offer, call(l, c), (+x) => Bool.pick(Maybe<&2, Pa.Offer>, is_with(L.Call.runs(x), w), offer(d, x), None{}))

# The tables of the talk of the outside, for which the pair is the role
# ---------------------------------------------------------------------

def out.got(d: Items(), l: L.Link, k: U32) -> Maybe<&2, Bo.Item>:
  role.sent(d, l, L.Who.out{}, k)

def out.sent(d: Items(), l: L.Link, k: U32) -> Maybe<&2, Bo.Item>:
  role.got(d, l, L.Who.out{}, k)

def ticket(l: L.Link, root: Maybe<&2, U32>) -> Maybe<&2, U32>:
  by(U32, U32, root, r => by(L.Call, U32, call(l, r), x => Some{L.Call.t(x)}))

def out.open(d: Items(), +l: L.Link, c: U32) -> Maybe<&2, Ro.Open>:
  by(L.Call, Ro.Open, call(l, c), (+x) => Bool.pick(Maybe<&2, Ro.Open>, is_with(L.Call.runs(x), L.Who.out{}), opened(ticket(l, L.Call.root(x)), offer(d, x)), None{}))

def out.work(d: Items(), +l: L.Link, t: U32) -> Maybe<&2, Pa.Offer>:
  by(U32, Pa.Offer, Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, L.Who.out{})), t), c => by(L.Call, Pa.Offer, call(l, c), x => offer(d, x)))

# What a role waits for
# ---------------------

def tickets(cs: L.Us(), +l: L.Link, ts: L.Us()) -> L.Us():
  match cs:
    case Nil{}:
      ts
    case Con{c, rest}:
      tickets(rest, l, Con{Maybe.default(&2, U32, by(L.Call, U32, call(l, c), x => Some{L.Call.t(x)}), 0), ts})

# The users of a node
# -------------------

def times(ns: L.Us(), +n: U32) -> Nat:
  match ns:
    case Nil{}:
      0n
    case Con{k, rest}:
      Nat.add(Bool.pick(Nat, U32.is_eq(k, n), 1n, 0n), times(rest, n))

def sum(~A: Data, ~f: U32 -> A -> Nat, t: L.Dict(A), +n: U32) -> Nat:
  match t:
    case Tr.Tree.none{}:
      0n
    case Tr.Tree.node{None{}, lo, hi}:
      Nat.add(sum(~A, ~f, lo, n), sum(~A, ~f, hi, n))
    case Tr.Tree.node{Some{x}, lo, hi}:
      Nat.add(f(n, x), Nat.add(sum(~A, ~f, lo, n), sum(~A, ~f, hi, n)))

def one_if(b: Bool) -> Nat:
  Bool.pick(Nat, b, 1n, 0n)

def key.uses(n: U32, k: U32) -> Nat:
  one_if(U32.is_eq(k, n))

def shape.uses(n: U32, x: L.Shape) -> Nat:
  times(L.Shape.kids(x), n)

def answer.uses(a: L.Answer, n: U32) -> Nat:
  match a:
    case L.Answer.value{v}:
      one_if(U32.is_eq(v, n))
    case _:
      0n

def call.uses(+n: U32, +x: L.Call) -> Nat:
  Nat.add(one_if(U32.is_eq(L.Call.node(x), n)), answer.uses(L.Call.answer(x), n))

def keys.uses(l: L.Link, w: L.Who, n: U32) -> Nat:
  sum(~U32, ~key.uses, L.Side.keys(L.Link.side(l, w)), n)

# the count of a node is what uses it, and what was lost and is not counted yet
def uses(+l: L.Link, +n: U32) -> Nat:
  Nat.add(keys.uses(l, L.Who.one{}, n), Nat.add(keys.uses(l, L.Who.two{}, n), Nat.add(keys.uses(l, L.Who.out{}, n),
    Nat.add(sum(~L.Shape, ~shape.uses, L.Link.shapes(l), n), Nat.add(sum(~L.Call, ~call.uses, L.Link.calls(l), n), times(L.Link.loose(l), n))))))

# The numbers of bodies
# ---------------------

def user.body(s: Maybe<&2, Ro.Say<L.Body>>) -> L.Us():
  match s:
    case Some{x}:
      L.Say.body(x)
    case None{}:
      Nil{}

def asked(l: L.Link) -> L.Us():
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, asked, _, _}:
      asked

# how often a body is in use: as a node, as a word of the user, or as a request
def body.uses(+l: L.Link, +n: U32) -> Nat:
  Nat.add(one_if(l.node(l, n)), Nat.add(times(user.body(L.Side.user(L.Link.side(l, L.Who.one{}))), n), Nat.add(times(L.Body.name(L.Link.ask(l)), n), Nat.add(times(asked(l), n), times(L.Link.gone(l), n)))))

# What a role waits for, by its talk and by the link
# --------------------------------------------------

def Us.are_one(a: L.Us(), b: L.Us()) -> Bool:
  match a b:
    case Nil{} Nil{}:
      True{}
    case Con{x, xs} Con{y, ys}:
      U32.is_eq(x, y) && Us.are_one(xs, ys)
    case _ _:
      False{}

# u: the talk of the role. A role that runs waits for nothing
def is.waiting(runs: Bool, x: L.Wait, y: Ro.Wait, open: Ro.Table(Ro.Open), l: L.Link) -> Bool:
  match runs x y:
    case True{} _ Ro.Wait.none{}:
      True{}
    case False{} L.Wait.none{} Ro.Wait.none{}:
      True{}
    case False{} L.Wait.user{} Ro.Wait.begin{}:
      True{}
    case False{} L.Wait.user{} Ro.Wait.response{}:
      True{}
    case False{} L.Wait.named{+cs, _} Ro.Wait.any{ts}:
      L.Us.are(cs) && Us.are_one(tickets(cs, l, Nil{}), ts)
    case False{} L.Wait.any{} Ro.Wait.any{+ts}:
      L.Us.are(ts) && Us.are_one(Ro.Opens.names(open), ts)
    case _ _ _:
      False{}

def Wait.is_asking(w: Ro.Wait) -> Bool:
  match w:
    case Ro.Wait.begin{}:
      True{}
    case Ro.Wait.response{}:
      True{}
    case _:
      False{}

def Wait.is_begin(w: Ro.Wait) -> Bool:
  match w:
    case Ro.Wait.begin{}:
      True{}
    case _:
      False{}

def Bs() -> Data:
  List<&2, Word(8n)>

# the pair waits for the user when its main does, and has not got the word
def is.asked(+l: L.Link, aw: Ro.Wait, +tw: Ro.Wait) -> Bool:
  +s = L.Link.side(l, L.Who.one{})
  Tt.same(is_user(L.Side.wait(s)) && Bool.not(L.Side.runs(s)) && Bool.not(s.word(l, L.Who.one{})), Wait.is_asking(tw)) && Tt.so(Wait.is_asking(tw), Tt.same(Wait.is_begin(aw), Wait.is_begin(tw)))
