# What the state of a link means
# ==============================
#
# Three talks go on: that of role one, that of role two, and that of the outside. Here is what each field of the link says of them, and what
# holds inside of the link. All of it is asked by one key, and there is no proof here. So a run can test it.
#
# d: the item of each node. A talk of a role is the one after its last message, and after the row of the step that runs.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../partner.bend as Pa
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../link.bend as L

def Items() -> Data:
  L.Dict(Bo.Item)

def by(-A: Data, -B: Data, m: Maybe<&2, A>, f: A -> Maybe<&2, B>) -> Maybe<&2, B>:
  match m:
    case Some{x}:
      f(x)
    case None{}:
      None{}

# whether what is there is right
def when(-A: Data, m: Maybe<&2, A>, f: A -> Bool) -> Bool:
  match m:
    case Some{x}:
      f(x)
    case None{}:
      True{}

# it is there, and is right
def there(-A: Data, m: Maybe<&2, A>, f: A -> Bool) -> Bool:
  match m:
    case Some{x}:
      f(x)
    case None{}:
      False{}

def so(a: Bool, b: Bool) -> Bool:
  match a:
    case True{}:
      b
    case False{}:
      True{}

def same(a: Bool, b: Bool) -> Bool:
  match a:
    case True{}:
      b
    case False{}:
      Bool.not(b)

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

# w has the call: its row brought it, and w did not hear yet that nobody needs it
def is_with(r: L.Runs, +w: L.Who) -> Bool:
  match r:
    case L.Runs.at{v}:
      L.Who.is_same(v, w)
    case L.Runs.stop{v}:
      L.Who.is_same(v, w)
    case _:
      False{}

def is_for(r: L.Runs, +w: L.Who) -> Bool:
  match r:
    case L.Runs.new{v}:
      L.Who.is_same(v, w)
    case L.Runs.at{v}:
      L.Who.is_same(v, w)
    case L.Runs.stop{v}:
      L.Who.is_same(v, w)
    case L.Runs.none{}:
      False{}

def is_new_or_at(r: L.Runs) -> Bool:
  match r:
    case L.Runs.new{_}:
      True{}
    case L.Runs.at{_}:
      True{}
    case _:
      False{}

# The tables of the talk of a role w
# ----------------------------------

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

# What holds for a call c
# -----------------------

def is_out(w: L.Who) -> Bool:
  L.Who.is_same(w, L.Who.out{})

def is_one(w: L.Who) -> Bool:
  L.Who.is_same(w, L.Who.one{})

# its node has a call, and that of its answer a value
def call.node(d: Items(), l: L.Link, c: U32) -> Bool:
  when(L.Call, call(l, c), x => Maybe.is_some(&2, Pa.Offer, offer(d, x)))

def answer.node(d: Items(), a: L.Answer) -> Bool:
  match a:
    case L.Answer.value{v}:
      Maybe.is_some(&2, Fl.Val, Ro.Item.value(item(d, v)))
    case _:
      True{}

def call.answer(d: Items(), l: L.Link, c: U32) -> Bool:
  when(L.Call, call(l, c), x => answer.node(d, L.Call.answer(x)))

# somebody counts on it, or runs it. Nobody runs a call of his own
def call.lives(l: L.Link, c: U32) -> Bool:
  when(L.Call, call(l, c), (+x) => (L.Call.is_open(x) || Bool.not(L.Runs.is_none(L.Call.runs(x)))) && Bool.not(is_for(L.Call.runs(x), L.Call.from(x))))

# only main has offers that are a part of nothing
def call.parent(+l: L.Link, c: U32) -> Bool:
  +main = L.Link.main(l)
  when(L.Call, call(l, c), (+x) => Bool.pick(Bool, is_out(L.Call.from(x)),
    Bool.not(main) && Bool.not(Maybe.is_some(&2, U32, L.Call.under(x))) && Bool.not(Maybe.is_some(&2, U32, L.Call.root(x))),
    same(Maybe.is_some(&2, U32, L.Call.root(x)), Bool.not(main)) && same(Maybe.is_some(&2, U32, L.Call.under(x)), Bool.not(main && is_one(L.Call.from(x))))))

# main runs no call
def call.main(+l: L.Link, c: U32) -> Bool:
  when(L.Call, call(l, c), x => Bool.not(L.Link.main(l) && is_for(L.Call.runs(x), L.Who.one{})))

# its ticket names it
def call.ticket(+l: L.Link, +c: U32) -> Bool:
  when(L.Call, call(l, c), (+x) => so(L.Call.is_open(x), is_at(Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, L.Call.from(x))), L.Call.t(x)), c)))

# a ticket names a call that is open
def ticket.call(+l: L.Link, +w: L.Who, +t: U32) -> Bool:
  when(U32, Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, w)), t), c =>
    there(L.Call, call(l, c), (+x) => L.Call.is_open(x) && L.Who.is_same(L.Call.from(x), w) && U32.is_eq(L.Call.t(x), t)))

def work.call(+l: L.Link, +w: L.Who, +c: U32) -> Bool:
  same(L.Dict.has(~Unit, L.Side.work(L.Link.side(l, w)), c), there(L.Call, call(l, c), x => is_for(L.Call.runs(x), w)))

def root.is(a: Maybe<&2, U32>, b: Maybe<&2, U32>) -> Bool:
  match a b:
    case Some{x} Some{y}:
      U32.is_eq(x, y)
    case None{} None{}:
      True{}
    case _ _:
      False{}

# the call that it is a part of is still with the one who offered this one
def call.under(+l: L.Link, +c: U32) -> Bool:
  when(L.Call, call(l, c), (+x) => so(L.Call.is_open(x), when(U32, L.Call.under(x), (+k) =>
    there(L.Call, call(l, k), (+y) => is_with(L.Call.runs(y), L.Call.from(x)) && L.Dict.has(~Unit, L.Call.parts(y), c) && root.is(L.Call.root(x), L.Call.root_of(y, k))))))

# e: a part of c
def call.parts(+l: L.Link, +c: U32, +e: U32) -> Bool:
  when(L.Call, call(l, c), x => so(L.Dict.has(~Unit, L.Call.parts(x), e),
    there(L.Call, call(l, e), (+y) => L.Call.is_open(y) && is_at(L.Call.under(y), c))))

# e: a call of the root c that the outside has
def call.away(+l: L.Link, +c: U32, +e: U32) -> Bool:
  when(L.Call, call(l, c), x => same(L.Dict.has(~Unit, L.Call.away(x), e),
    there(L.Call, call(l, e), (+y) => is_at(L.Call.root(y), c) && is_with(L.Call.runs(y), L.Who.out{}))))

# the outside has parts only of its open calls
def call.root(+l: L.Link, +c: U32) -> Bool:
  when(L.Call, call(l, c), (+x) => so(is_with(L.Call.runs(x), L.Who.out{}), when(U32, L.Call.root(x), (+r) =>
    there(L.Call, call(l, r), (+y) => L.Call.is_open(y) && is_out(L.Call.from(y))))))

# Queues
# ------

# w is alive, and so it hears of the call
def call.submit(+l: L.Link, +w: L.Who, +c: U32) -> Bool:
  when(L.Call, call(l, c), x => so(L.Runs.is_new(L.Call.runs(x), w), in_queue(submits(L.Side.news(L.Link.side(l, w))), c)))

def call.cancel(+l: L.Link, +w: L.Who, +c: U32) -> Bool:
  when(L.Call, call(l, c), x => so(L.Runs.is_stop(L.Call.runs(x), w), in_queue(cancels(L.Side.news(L.Link.side(l, w))), c)))

def is_due(x: L.Call, +w: L.Who) -> Bool:
  match x:
    case L.Call{_, from, _, _, _, is_open, _, answer, _, _}:
      is_open && L.Who.is_same(from, w) && Bool.not(L.Answer.is_none(answer))

def call.heard(+l: L.Link, +w: L.Who, +c: U32) -> Bool:
  when(L.Call, call(l, c), x => so(is_due(x, w), in_queue(answers(L.Side.news(L.Link.side(l, w))), c)))

# w waits for the call by its name. A step that runs waits for nothing
def call.first(+l: L.Link, +w: L.Who, +c: U32) -> Bool:
  +s = L.Link.side(l, w)
  when(L.Call, call(l, c), x => so(Bool.not(L.Side.runs(s)) && is_due(x, w) && L.Dict.has(~Unit, L.Side.awaits(s), c), has(L.Side.first(s), c)))

def is_near(x: L.Call, +w: L.Who) -> Bool:
  match x:
    case L.Call{_, from, _, _, _, is_open, runs, answer, _, _}:
      is_open && L.Who.is_same(from, w) && L.Answer.is_none(answer) && L.Runs.is_near(runs)

def call.near(+l: L.Link, +w: L.Who, +c: U32) -> Bool:
  when(L.Call, call(l, c), x => so(is_near(x, w), L.Dict.has(~Unit, L.Side.near(L.Link.side(l, w)), c)))

# an open offer without an answer is with somebody
def call.runs(+l: L.Link, +c: U32) -> Bool:
  when(L.Call, call(l, c), (+x) => so(L.Call.is_open(x) && L.Answer.is_none(L.Call.answer(x)), is_new_or_at(L.Call.runs(x))))

# What a role waits for by names
# ------------------------------

def named.all(cs: L.Us(), +wake: L.Us(), +l: L.Link, +w: L.Who) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{+c, rest}:
      L.Dict.has(~Unit, L.Side.awaits(L.Link.side(l, w)), c) && there(L.Call, call(l, c), (+x) => L.Call.is_open(x) && L.Who.is_same(L.Call.from(x), w) && so(is_near(x, w), has(wake, c))) &&
        named.all(rest, wake, l, w)

# the calls that it names are open, and those that the other role has are looked at
def wait.named(x: L.Wait, l: L.Link, w: L.Who) -> Bool:
  match x:
    case L.Wait.named{+cs, wake}:
      L.Us.are(cs) && named.all(cs, wake, l, w)
    case _:
      True{}

def named.has(x: L.Wait, c: U32) -> Bool:
  match x:
    case L.Wait.named{cs, _}:
      has(cs, c)
    case _:
      False{}

def is_user(x: L.Wait) -> Bool:
  match x:
    case L.Wait.user{}:
      True{}
    case _:
      False{}

# c: a call that it waits for is among the names
def wait.awaits(+l: L.Link, +w: L.Who, +c: U32) -> Bool:
  +s = L.Link.side(l, w)
  so(L.Dict.has(~Unit, L.Side.awaits(s), c), named.has(L.Side.wait(s), c))

# Nodes and cells
# ---------------

def shape(l: L.Link, n: U32) -> Maybe<&2, L.Shape>:
  Tr.Tree.get(~L.Shape, L.Link.shapes(l), n)

def is_node(l: L.Link, n: U32) -> Bool:
  Maybe.is_some(&2, L.Shape, shape(l, n))

def key.node(+l: L.Link, w: L.Who, k: U32) -> Bool:
  when(U32, Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, w)), k), n => is_node(l, n))

# a cell has a node, and the node has this cell
def cell.node(+l: L.Link, +w: L.Who, +k: U32) -> Bool:
  +v = L.Side.view(L.Link.side(l, w))
  when(U32, Tr.Tree.get(~U32, L.View.cells(v), k), (+n) => is_node(l, n) && is_at(Tr.Tree.get(~U32, L.View.has(v), n), k) && so(is_out(w), U32.is_eq(n, k)))

def node.cell(+l: L.Link, +w: L.Who, +n: U32) -> Bool:
  +v = L.Side.view(L.Link.side(l, w))
  when(U32, Tr.Tree.get(~U32, L.View.has(v), n), k => is_at(Tr.Tree.get(~U32, L.View.cells(v), k), n))

def answer.is_node(a: L.Answer, l: L.Link) -> Bool:
  match a:
    case L.Answer.value{v}:
      is_node(l, v)
    case _:
      True{}

def call.is_node(+l: L.Link, c: U32) -> Bool:
  when(L.Call, call(l, c), (+x) => is_node(l, L.Call.node(x)) && answer.is_node(L.Call.answer(x), l))

def kids.are(ks: L.Us(), +l: L.Link, +d: Items()) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{+k, rest}:
      is_node(l, k) && Maybe.is_some(&2, Fl.Val, Ro.Item.value(item(d, k))) && kids.are(rest, l, d)

def node.kids(d: Items(), +l: L.Link, n: U32) -> Bool:
  when(L.Shape, shape(l, n), x => kids.are(L.Shape.kids(x), l, d))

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

def node.users(+l: L.Link, +n: U32) -> Bool:
  when(L.Shape, shape(l, n), x => Nat.is_eq(L.Shape.users(x), uses(l, n)))

# The numbers of bodies
# ---------------------

def Body.at(b: Maybe<&2, L.Body>) -> L.Us():
  L.Body.name(b)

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
  Nat.add(one_if(is_node(l, n)), Nat.add(times(user.body(L.Side.user(L.Link.side(l, L.Who.one{}))), n), Nat.add(times(Body.at(L.Link.ask(l)), n), Nat.add(times(asked(l), n), times(L.Link.gone(l), n)))))

# A role that ended has nothing more
# ----------------------------------

def is_none(~A: Data, t: L.Dict(A), k: U32) -> Bool:
  Bool.not(L.Dict.has(~A, t, k))

def dead.at(+l: L.Link, +w: L.Who, +k: U32) -> Bool:
  +s = L.Link.side(l, w)
  so(L.Side.is_dead(s), is_none(~U32, L.View.cells(L.Side.view(s)), k) && is_none(~U32, L.Side.keys(s), k) && is_none(~U32, L.Side.open(s), k) && is_none(~Unit, L.Side.work(s), k) && Bool.not(L.Side.runs(s)))

# only role one hears the user, and only while it waits for that
def user.ok(+l: L.Link, +w: L.Who) -> Bool:
  +s = L.Link.side(l, w)
  so(Maybe.is_some(&2, Ro.Say<L.Body>, L.Side.user(s)) || is_user(L.Side.wait(s)) && Bool.not(L.Side.runs(s)), L.Link.main(l) && is_one(w) && is_user(L.Side.wait(s)))
