# The link of a pair
# ==================
#
# It joins three sides: the two roles and the outside, which gives calls and runs calls just as a role does. A side has blocks, offers
# calls and runs calls. What it must hear waits in its queue, and one row takes all that has room. So no side waits for a turn of its own, and one step can end any number
# of calls. The link never sees a body: a body is a number and a size here. So the same link serves bytes and ranges of memory.
# Each look-up is in a tree.

import Base
import ../../Shared/tree.bend as Tr
import ./role.bend as Ro
import ./read.bend as Rd

def Dict(-A: Data) -> Data:
  Tr.Tree<Maybe<&2, A>>

def Dict.has(~A: Data, t: Dict(A), k: U32) -> Bool:
  Maybe.is_some(&2, A, Tr.Tree.get(~A, t, k))

def Dict.del.if(~A: Data, has: Bool, t: Dict(A), k: U32) -> Dict(A):
  match has:
    case True{}: Tr.Tree.drop(~A, t, k)
    case False{}: t

def Dict.del(~A: Data, +t: Dict(A), +k: U32) -> Dict(A):
  Dict.del.if(~A, Dict.has(~A, t, k), t, k)

def Marks() -> Data:
  Dict(Unit)

def Marks.add(s: Marks(), k: U32) -> Marks():
  Tr.Tree.add(~Unit, s, k, Unit{})

def Us() -> Data:
  Rd.Us()

# The state
# ---------

# the body with this number, of size bytes
type Body is Data:
  Body{n: U32, size: Nat}

# A node is a block that somebody published. It has the number of its body, never changes, and its children came before it
type Shape is Data:
  Shape{kids: Us(), size: Nat}

type Who is Data:
  Who.one{}
  Who.two{}
  Who.out{}

def Who.is_same(a: Who, b: Who) -> Bool:
  match a b:
    case Who.one{} Who.one{}: True{}
    case Who.two{} Who.two{}: True{}
    case Who.out{} Who.out{}: True{}
    case _ _: False{}

def Who.other(w: Who) -> Who:
  match w:
    case Who.one{}: Who.two{}
    case _: Who.one{}

# who runs a call. new: w did not hear of it yet. stop: w has it, and did not hear yet that nobody needs it
type Runs is Data:
  Runs.none{}
  Runs.new{w: Who}
  Runs.at{w: Who}
  Runs.stop{w: Who}

type Answer is Data:
  Answer.none{}
  Answer.local{}
  Answer.value{v: U32}

# the offer in the block node. from, t: who offered it, and its ticket there. is_open: from still counts on an answer. under: the call that it is
# a part of. root: the call of the outside that it is a part of. parts: the open offers under it. away: the calls of the root that the outside has.
# The number of a call is its ticket for the one who runs it. It is used again when both are done with it
type Call is Data:
  Call{node: U32, from: Who, t: U32, under: Maybe<&2, U32>, root: Maybe<&2, U32>, is_open: Bool, runs: Runs, answer: Answer, parts: Marks(), away: Marks()}

# late: the last one first
type Queue is Data:
  Queue{todo: Us(), late: Us()}

# The calls that a side must hear of. An entry counts only when the call still needs it at that time. So nothing is searched and taken out
type News is Data:
  News{answers: Queue, submits: Queue, cancels: Queue}

# has: node to cell. cells: cell to node. free, top: the cells to use next
type View is Data:
  View{has: Dict(U32), cells: Dict(U32), free: Us(), top: U32}

# wake: those of cs that nobody looked at yet
type Wait is Data:
  Wait.none{}
  Wait.user{}
  Wait.named{cs: Us(), wake: Us()}
  Wait.any{}

# keys: what it published, to node. open: its tickets, to call. work, count: the calls that it runs. awaits: the calls of its wait.
# near: its offers that went to the other role, the last one first. user: a word of the user. first: answers that it waits for. They are in the news too.
# row: the commands of the step that runs now
type Side is Data:
  Side{view: View, keys: Dict(U32), open: Dict(U32), work: Marks(), count: Nat, wait: Wait, awaits: Marks(), near: Us(), user: Maybe<&2, Ro.Say<Body>>, first: Us(), news: News, row: Maybe<&2, List<&2, Ro.Say<Body>>>, is_dead: Bool}

# top, spare: the numbers for new calls. places: who gets the calls that come in this step. ask: the request of main, for the next message.
# cap: how many bytes may go to a side at once, about
type Link is Data:
  Link{main: Bool, cap: Nat, top: U32, spare: Us(), shapes: Dict(Shape), calls: Dict(Call), one: Side, two: Side, out: Side, places: List<&2, Who>, ask: Maybe<&2, Body>}

def Queue.none() -> Queue:
  Queue{Nil{}, Nil{}}

def News.none() -> News:
  News{Queue.none(), Queue.none(), Queue.none()}

def Side.new(wait: Wait) -> Side:
  Side{View{Tr.Tree.none{}, Tr.Tree.none{}, Nil{}, 0}, Tr.Tree.none{}, Tr.Tree.none{}, Tr.Tree.none{}, 0n, wait, Tr.Tree.none{}, Nil{}, None{}, Nil{}, News.none(), None{}, False{}}

def Link.new(+main: Bool, cap: Nat) -> Link:
  Link{main, cap, 0, Nil{}, Tr.Tree.none{}, Tr.Tree.none{}, Side.new(Bool.pick(Wait, main, Wait.user{}, Wait.none{})), Side.new(Wait.none{}), Side.new(Wait.none{}), Nil{}, None{}}

# Parts of the state
# ------------------

def Side.view(s: Side) -> View:
  match s:
    case Side{view, _, _, _, _, _, _, _, _, _, _, _, _}: view

def Side.keys(s: Side) -> Dict(U32):
  match s:
    case Side{_, keys, _, _, _, _, _, _, _, _, _, _, _}: keys

def Side.open(s: Side) -> Dict(U32):
  match s:
    case Side{_, _, open, _, _, _, _, _, _, _, _, _, _}: open

def Side.work(s: Side) -> Marks():
  match s:
    case Side{_, _, _, work, _, _, _, _, _, _, _, _, _}: work

def Side.count(s: Side) -> Nat:
  match s:
    case Side{_, _, _, _, count, _, _, _, _, _, _, _, _}: count

def Side.wait(s: Side) -> Wait:
  match s:
    case Side{_, _, _, _, _, wait, _, _, _, _, _, _, _}: wait

def Side.awaits(s: Side) -> Marks():
  match s:
    case Side{_, _, _, _, _, _, awaits, _, _, _, _, _, _}: awaits

def Side.near(s: Side) -> Us():
  match s:
    case Side{_, _, _, _, _, _, _, near, _, _, _, _, _}: near

def Side.user(s: Side) -> Maybe<&2, Ro.Say<Body>>:
  match s:
    case Side{_, _, _, _, _, _, _, _, user, _, _, _, _}: user

def Side.first(s: Side) -> Us():
  match s:
    case Side{_, _, _, _, _, _, _, _, _, first, _, _, _}: first

def Side.news(s: Side) -> News:
  match s:
    case Side{_, _, _, _, _, _, _, _, _, _, news, _, _}: news

def Side.row(s: Side) -> Maybe<&2, List<&2, Ro.Say<Body>>>:
  match s:
    case Side{_, _, _, _, _, _, _, _, _, _, _, row, _}: row

def Side.is_dead(s: Side) -> Bool:
  match s:
    case Side{_, _, _, _, _, _, _, _, _, _, _, _, is_dead}: is_dead

def Side.with_view(s: Side, view: View) -> Side:
  match s:
    case Side{_, keys, open, work, count, wait, awaits, near, user, first, news, row, is_dead}: Side{view, keys, open, work, count, wait, awaits, near, user, first, news, row, is_dead}

def Side.with_keys(s: Side, keys: Dict(U32)) -> Side:
  match s:
    case Side{view, _, open, work, count, wait, awaits, near, user, first, news, row, is_dead}: Side{view, keys, open, work, count, wait, awaits, near, user, first, news, row, is_dead}

def Side.with_open(s: Side, open: Dict(U32)) -> Side:
  match s:
    case Side{view, keys, _, work, count, wait, awaits, near, user, first, news, row, is_dead}: Side{view, keys, open, work, count, wait, awaits, near, user, first, news, row, is_dead}

def Side.with_near(s: Side, near: Us()) -> Side:
  match s:
    case Side{view, keys, open, work, count, wait, awaits, _, user, first, news, row, is_dead}: Side{view, keys, open, work, count, wait, awaits, near, user, first, news, row, is_dead}

def Side.with_first(s: Side, first: Us()) -> Side:
  match s:
    case Side{view, keys, open, work, count, wait, awaits, near, user, _, news, row, is_dead}: Side{view, keys, open, work, count, wait, awaits, near, user, first, news, row, is_dead}

def Side.with_news(s: Side, news: News) -> Side:
  match s:
    case Side{view, keys, open, work, count, wait, awaits, near, user, first, _, row, is_dead}: Side{view, keys, open, work, count, wait, awaits, near, user, first, news, row, is_dead}

def Side.with_row(s: Side, row: Maybe<&2, List<&2, Ro.Say<Body>>>) -> Side:
  match s:
    case Side{view, keys, open, work, count, wait, awaits, near, user, first, news, _, is_dead}: Side{view, keys, open, work, count, wait, awaits, near, user, first, news, row, is_dead}

def Link.main(l: Link) -> Bool:
  match l:
    case Link{main, _, _, _, _, _, _, _, _, _, _}: main

def Link.cap(l: Link) -> Nat:
  match l:
    case Link{_, cap, _, _, _, _, _, _, _, _, _}: cap

def Link.top(l: Link) -> U32:
  match l:
    case Link{_, _, top, _, _, _, _, _, _, _, _}: top

def Link.shapes(l: Link) -> Dict(Shape):
  match l:
    case Link{_, _, _, _, shapes, _, _, _, _, _, _}: shapes

def Link.calls(l: Link) -> Dict(Call):
  match l:
    case Link{_, _, _, _, _, calls, _, _, _, _, _}: calls

def Link.places(l: Link) -> List<&2, Who>:
  match l:
    case Link{_, _, _, _, _, _, _, _, _, places, _}: places

def Link.ask(l: Link) -> Maybe<&2, Body>:
  match l:
    case Link{_, _, _, _, _, _, _, _, _, _, ask}: ask

def Link.with_shapes(l: Link, shapes: Dict(Shape)) -> Link:
  match l:
    case Link{main, cap, top, spare, _, calls, one, two, out, places, ask}: Link{main, cap, top, spare, shapes, calls, one, two, out, places, ask}

def Link.with_calls(l: Link, calls: Dict(Call)) -> Link:
  match l:
    case Link{main, cap, top, spare, shapes, _, one, two, out, places, ask}: Link{main, cap, top, spare, shapes, calls, one, two, out, places, ask}

def Link.with_places(l: Link, places: List<&2, Who>) -> Link:
  match l:
    case Link{main, cap, top, spare, shapes, calls, one, two, out, _, ask}: Link{main, cap, top, spare, shapes, calls, one, two, out, places, ask}

def Link.with_ask(l: Link, ask: Maybe<&2, Body>) -> Link:
  match l:
    case Link{main, cap, top, spare, shapes, calls, one, two, out, places, _}: Link{main, cap, top, spare, shapes, calls, one, two, out, places, ask}

def Call.node(x: Call) -> U32:
  match x:
    case Call{node, _, _, _, _, _, _, _, _, _}: node

def Call.from(x: Call) -> Who:
  match x:
    case Call{_, from, _, _, _, _, _, _, _, _}: from

def Call.t(x: Call) -> U32:
  match x:
    case Call{_, _, t, _, _, _, _, _, _, _}: t

def Call.under(x: Call) -> Maybe<&2, U32>:
  match x:
    case Call{_, _, _, under, _, _, _, _, _, _}: under

def Call.root(x: Call) -> Maybe<&2, U32>:
  match x:
    case Call{_, _, _, _, root, _, _, _, _, _}: root

def Call.is_open(x: Call) -> Bool:
  match x:
    case Call{_, _, _, _, _, is_open, _, _, _, _}: is_open

def Call.runs(x: Call) -> Runs:
  match x:
    case Call{_, _, _, _, _, _, runs, _, _, _}: runs

def Call.answer(x: Call) -> Answer:
  match x:
    case Call{_, _, _, _, _, _, _, answer, _, _}: answer

def Call.parts(x: Call) -> Marks():
  match x:
    case Call{_, _, _, _, _, _, _, _, parts, _}: parts

def Call.away(x: Call) -> Marks():
  match x:
    case Call{_, _, _, _, _, _, _, _, _, away}: away

def Call.with_runs(x: Call, runs: Runs) -> Call:
  match x:
    case Call{node, from, t, under, root, is_open, _, answer, parts, away}: Call{node, from, t, under, root, is_open, runs, answer, parts, away}

def Call.with_answer(x: Call, answer: Answer) -> Call:
  match x:
    case Call{node, from, t, under, root, is_open, runs, _, parts, away}: Call{node, from, t, under, root, is_open, runs, answer, parts, away}

def Call.with_parts(x: Call, parts: Marks()) -> Call:
  match x:
    case Call{node, from, t, under, root, is_open, runs, answer, _, away}: Call{node, from, t, under, root, is_open, runs, answer, parts, away}

def Call.with_away(x: Call, away: Marks()) -> Call:
  match x:
    case Call{node, from, t, under, root, is_open, runs, answer, parts, _}: Call{node, from, t, under, root, is_open, runs, answer, parts, away}

def Link.side(l: Link, w: Who) -> Side:
  match l w:
    case Link{_, _, _, _, _, _, one, _, _, _, _} Who.one{}: one
    case Link{_, _, _, _, _, _, _, two, _, _, _} Who.two{}: two
    case Link{_, _, _, _, _, _, _, _, out, _, _} Who.out{}: out

def Link.set(l: Link, w: Who, s: Side) -> Link:
  match l w:
    case Link{main, cap, top, spare, shapes, calls, _, two, out, places, ask} Who.one{}: Link{main, cap, top, spare, shapes, calls, s, two, out, places, ask}
    case Link{main, cap, top, spare, shapes, calls, one, _, out, places, ask} Who.two{}: Link{main, cap, top, spare, shapes, calls, one, s, out, places, ask}
    case Link{main, cap, top, spare, shapes, calls, one, two, _, places, ask} Who.out{}: Link{main, cap, top, spare, shapes, calls, one, two, s, places, ask}

def Call.none() -> Call:
  Call{0, Who.out{}, 0, None{}, None{}, False{}, Runs.none{}, Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}

# a call that is gone is not open, and nobody runs it
def Link.call(l: Link, c: U32) -> Call:
  Maybe.default(&2, Call, Tr.Tree.get(~Call, Link.calls(l), c), Call.none())

def Link.put(+l: Link, c: U32, x: Call) -> Link:
  Link.with_calls(l, Tr.Tree.add(~Call, Link.calls(l), c, x))

# the call with this number, when it is there
def Link.edit.if(has: Bool, l: Link, c: U32, x: Call) -> Link:
  match has:
    case True{}: Link.put(l, c, x)
    case False{}: l

def Link.edit(+l: Link, +c: U32, f: Call -> Call) -> Link:
  Link.edit.if(Dict.has(~Call, Link.calls(l), c), l, c, f(Link.call(l, c)))

def Link.is_full(l: Link) -> Bool:
  U32.is_eq(Link.top(l), 4294967295)

def Runs.is_none(r: Runs) -> Bool:
  match r:
    case Runs.none{}: True{}
    case _: False{}

def Runs.is_new(r: Runs, w: Who) -> Bool:
  match r:
    case Runs.new{v}: Who.is_same(v, w)
    case _: False{}

def Runs.is_at(r: Runs, w: Who) -> Bool:
  match r:
    case Runs.at{v}: Who.is_same(v, w)
    case _: False{}

def Runs.is_stop(r: Runs, w: Who) -> Bool:
  match r:
    case Runs.stop{v}: Who.is_same(v, w)
    case _: False{}

def Answer.is_none(a: Answer) -> Bool:
  match a:
    case Answer.none{}: True{}
    case _: False{}

def Call.root_of(x: Call, c: U32) -> Maybe<&2, U32>:
  match x:
    case Call{_, Who.out{}, _, _, _, _, _, _, _, _}: Some{c}
    case Call{_, _, _, _, root, _, _, _, _, _}: root

# Queues and answers
# ------------------

def Us.are(cs: Us()) -> Bool:
  match cs:
    case Nil{}: False{}
    case Con{_, _}: True{}

def Queue.push(q: Queue, c: U32) -> Queue:
  match q:
    case Queue{todo, late}: Queue{todo, Con{c, late}}

type What is Data:
  What.answer{}
  What.submit{}
  What.cancel{}

def News.push(n: News, x: What, c: U32) -> News:
  match n x:
    case News{answers, submits, cancels} What.answer{}: News{Queue.push(answers, c), submits, cancels}
    case News{answers, submits, cancels} What.submit{}: News{answers, Queue.push(submits, c), cancels}
    case News{answers, submits, cancels} What.cancel{}: News{answers, submits, Queue.push(cancels, c)}

def Side.push(+s: Side, is_first: Bool, x: What, +c: U32) -> Side:
  Side.with_first(Side.with_news(s, News.push(Side.news(s), x, c)), Rd.Us.if(is_first, c, Side.first(s)))

# a role that ended hears nothing more
def Link.push.if(is_dead: Bool, l: Link, w: Who, s: Side) -> Link:
  match is_dead:
    case True{}: l
    case False{}: Link.set(l, w, s)

def Link.push(+l: Link, +w: Who, is_first: Bool, x: What, c: U32) -> Link:
  +s = Link.side(l, w)
  Link.push.if(Side.is_dead(s), l, w, Side.push(s, is_first, x, c))

def Link.answer.if(is_due: Bool, l: Link, +c: U32, +x: Call, a: Answer) -> Link:
  match is_due:
    case True{}:
      +m = Link.put(l, c, Call.with_answer(x, a))
      Link.push(m, Call.from(x), Dict.has(~Unit, Side.awaits(Link.side(m, Call.from(x))), c), What.answer{}, c)
    case False{}: l

# the first answer of a call counts, and only when somebody still counts on it
def Link.answer(+l: Link, +c: U32, a: Answer) -> Link:
  +x = Link.call(l, c)
  Link.answer.if(Call.is_open(x) && Answer.is_none(Call.answer(x)), l, c, x, a)

# The end of a call
# -----------------

def Side.add_work(s: Side, c: U32) -> Side:
  match s:
    case Side{view, keys, open, work, count, wait, awaits, near, user, first, news, row, is_dead}: Side{view, keys, open, Marks.add(work, c), 1n+count, wait, awaits, near, user, first, news, row, is_dead}

def Side.del_work.if(has: Bool, s: Side, c: U32) -> Side:
  match has s:
    case True{} Side{view, keys, open, work, count, wait, awaits, near, user, first, news, row, is_dead}: Side{view, keys, open, Tr.Tree.drop(~Unit, work, c), Nat.sub(count, 1n), wait, awaits, near, user, first, news, row, is_dead}
    case False{} same: same

def Side.del_work(+s: Side, +c: U32) -> Side:
  Side.del_work.if(Dict.has(~Unit, Side.work(s), c), s, c)

def Link.del_work(+l: Link, +w: Who, c: U32) -> Link:
  Link.set(l, w, Side.del_work(Link.side(l, w), c))

type Stop is Data:
  Stop{l: Link, more: Us()}

# nobody needs the call. The one who runs it hears that, and what it offered for it ends too
def Runs.stop_by(r: Runs, +l: Link, +c: U32, +x: Call) -> Stop:
  match r:
    case Runs.new{+w}: Stop{Link.del_work(Link.put(l, c, Call.with_runs(x, Runs.none{})), w, c), Nil{}}
    case Runs.at{+w}: Stop{Link.push(Link.put(l, c, Call.with_runs(x, Runs.stop{w})), w, False{}, What.cancel{}, c), Tr.Tree.keys(~Unit, Call.parts(x))}
    case _: Stop{l, Nil{}}

def Link.stop(+l: Link, +c: U32) -> Stop:
  +x = Link.call(l, c)
  Runs.stop_by(Call.runs(x), l, c, x)

def Stop.then(s: Stop, rest: Us(), next: Us() -> Link -> Link) -> Link:
  match s:
    case Stop{l, more}: next(List.append(&2, U32, more, rest))(l)

# steps: at least the number of the calls. Each one is stopped once
def Link.stops(steps: Nat, cs: Us(), l: Link) -> Link:
  match steps cs:
    case 0n _: l
    case 1n+_ Nil{}: l
    case 1n+m Con{+c, rest}: Stop.then(Link.stop(Link.answer(l, c, Answer.local{}), c), rest, more => k => Link.stops(m, more, k))

def Link.stop_all(+l: Link, cs: Us()) -> Link:
  Link.stops(1n+U32.to_nat(Link.top(l)), cs, l)

def Link.tidy.if(is_over: Bool, l: Link, +c: U32) -> Link:
  match is_over l:
    case True{} Link{main, cap, top, spare, shapes, calls, one, two, out, places, ask}: Link{main, cap, top, Con{c, spare}, shapes, Tr.Tree.drop(~Call, calls, c), one, two, out, places, ask}
    case False{} same: same

# the number is free when nobody counts on the call and nobody runs it
def Link.tidy(+l: Link, +c: U32) -> Link:
  +x = Link.call(l, c)
  Link.tidy.if(Dict.has(~Call, Link.calls(l), c) && Bool.not(Call.is_open(x)) && Runs.is_none(Call.runs(x)), l, c)

def Link.back(l: Link, w: Who, root: Maybe<&2, U32>, +c: U32) -> Link:
  match w root:
    case Who.out{} Some{r}: Link.edit(l, r, (+x) => Call.with_away(x, Dict.del(~Unit, Call.away(x), c)))
    case _ _: l

def Runs.free(r: Runs, l: Link, +c: U32, +x: Call) -> Link:
  match r:
    case Runs.none{}: l
    case Runs.new{+w}: Link.back(Link.del_work(Link.put(l, c, Call.with_runs(x, Runs.none{})), w, c), w, Call.root(x), c)
    case Runs.at{+w}: Link.back(Link.del_work(Link.put(l, c, Call.with_runs(x, Runs.none{})), w, c), w, Call.root(x), c)
    case Runs.stop{+w}: Link.back(Link.del_work(Link.put(l, c, Call.with_runs(x, Runs.none{})), w, c), w, Call.root(x), c)

# nobody runs the call any longer
def Link.free(+l: Link, +c: U32) -> Link:
  +x = Link.call(l, c)
  Runs.free(Call.runs(x), l, c, x)

def Link.free_all(cs: Us(), l: Link) -> Link:
  match cs:
    case Nil{}: l
    case Con{+c, rest}: Link.free_all(rest, Link.tidy(Link.free(l, c), c))

def Link.unpart(l: Link, under: Maybe<&2, U32>, +c: U32) -> Link:
  match under:
    case Some{k}: Link.edit(l, k, (+x) => Call.with_parts(x, Dict.del(~Unit, Call.parts(x), c)))
    case None{}: l

def Link.unopen(+l: Link, +w: Who, t: U32) -> Link:
  +s = Link.side(l, w)
  Link.set(l, w, Side.with_open(s, Dict.del(~U32, Side.open(s), t)))

def Call.closed(x: Call) -> Call:
  match x:
    case Call{node, from, t, under, root, _, runs, answer, parts, _}: Call{node, from, t, under, root, False{}, runs, answer, parts, Tr.Tree.none{}}

def Link.close.if(is_open: Bool, l: Link, +c: U32, +x: Call) -> Link:
  match is_open:
    case False{}: l
    case True{}:
      +m = Link.free_all(Tr.Tree.keys(~Unit, Call.away(x)), l)
      Link.tidy(Link.stop_all(Link.unpart(Link.unopen(Link.put(m, c, Call.closed(x)), Call.from(x), Call.t(x)), Call.under(x), c), [c]), c)

# the one who offered the call does not count on it any longer: it has the answer, or does not need one. When the outside ends a call, it ends
# all that it has of it
def Link.close(+l: Link, +c: U32) -> Link:
  +x = Link.call(l, c)
  Link.close.if(Call.is_open(x), l, c, x)

def Link.close_all(cs: Us(), l: Link) -> Link:
  match cs:
    case Nil{}: l
    case Con{c, rest}: Link.close_all(rest, Link.close(l, c))

# the one who ran the call is done with it, and with all that it offered for it
def Link.over(+l: Link, +c: U32) -> Link:
  +x = Link.call(l, c)
  Link.free(Link.close_all(Tr.Tree.keys(~Unit, Call.parts(x)), Link.edit(l, c, y => Call.with_parts(y, Tr.Tree.none{}))), c)

def Link.ended(l: Link, +c: U32, a: Answer) -> Link:
  Link.tidy(Link.answer(Link.over(l, c), c, a), c)

# New calls
# ---------

type Named is Data:
  Named{l: Link, c: U32}

def Link.add(l: Link, x: Call) -> Named:
  match l:
    case Link{main, cap, top, Con{+c, spare}, shapes, calls, one, two, out, places, ask}: Named{Link{main, cap, top, spare, shapes, Tr.Tree.add(~Call, calls, c, x), one, two, out, places, ask}, c}
    case Link{main, cap, +top, Nil{}, shapes, calls, one, two, out, places, ask}: Named{Link{main, cap, U32.inc(top), Nil{}, shapes, Tr.Tree.add(~Call, calls, top, x), one, two, out, places, ask}, top}

def Link.open(+l: Link, +w: Who, t: U32, c: U32) -> Link:
  +s = Link.side(l, w)
  Link.set(l, w, Side.with_open(s, Tr.Tree.add(~U32, Side.open(s), t, c)))

def Link.is_helper(+l: Link, +w: Who) -> Bool:
  match w:
    case Who.out{}: False{}
    case Who.one{}: Bool.not(Link.main(l)) && Bool.not(Side.is_dead(Link.side(l, Who.one{})))
    case Who.two{}: Bool.not(Side.is_dead(Link.side(l, Who.two{})))

def Link.nears(is_in: Bool, l: Link, +v: Who, c: U32) -> Link:
  match is_in l:
    case True{} +m:
      +s = Link.side(m, v)
      Link.set(m, v, Side.with_near(s, Con{c, Side.near(s)}))
    case False{} same: same

# the only place where a call goes to somebody. Who gets it is a free choice
def Link.send(is_ok: Bool, l: Link, +c: U32, +w: Who, other: Link -> Link) -> Link:
  match is_ok:
    case True{}:
      +m = Link.edit(l, c, x => Call.with_runs(x, Runs.new{w}))
      Link.push(Link.set(m, w, Side.add_work(Link.side(m, w), c)), w, False{}, What.submit{}, c)
    case False{}: other(l)

def Place.take(l: Link, next: Who -> Link -> Link, none: Link -> Link) -> Link:
  match l:
    case Link{main, cap, top, spare, shapes, calls, one, two, out, Con{w, places}, ask}: next(w)(Link{main, cap, top, spare, shapes, calls, one, two, out, places, ask})
    case other: none(other)

def Link.no(l: Link, c: U32) -> Link:
  Link.answer(l, c, Answer.local{})

# an offer of the role v goes to the other role, or to the outside, or back
def Link.offer(is_ok: Bool, l: Link, +c: U32, +v: Who) -> Link:
  match is_ok:
    case False{}: Link.no(l, c)
    case True{}:
      Place.take(l, (+w) => (+m) => Link.send(Bool.not(Who.is_same(v, w)) && (Who.is_same(w, Who.out{}) || Link.is_helper(m, w)), Link.nears(Link.is_helper(m, w), m, v, c), c, w, k => Link.no(k, c)),
        m => Link.no(m, c))

# a call of the outside goes to a helper that lives
def Link.serve(+c: U32, +w: Who, +l: Link) -> Link:
  Link.send(Link.is_helper(l, w), l, c, w, (+m) => Link.send(Link.is_helper(m, Who.two{}), m, c, Who.two{}, (+k) =>
    Link.send(Link.is_helper(k, Who.one{}), k, c, Who.one{}, j => Link.no(j, c))))

def Under.is_ok(p: Maybe<&2, U32>, l: Link, w: Who) -> Bool:
  match p:
    case None{}: True{}
    case Some{k}: Runs.is_at(Call.runs(Link.call(l, k)), w)

def Under.root(p: Maybe<&2, U32>, l: Link) -> Maybe<&2, U32>:
  match p:
    case None{}: None{}
    case Some{+k}: Call.root_of(Link.call(l, k), k)

def Link.part(l: Link, p: Maybe<&2, U32>, c: U32) -> Link:
  match p:
    case Some{k}: Link.edit(l, k, (+x) => Call.with_parts(x, Marks.add(Call.parts(x), c)))
    case None{}: l

def Named.fork(n: Named, +w: Who, t: U32, p: Maybe<&2, U32>, is_ok: Bool) -> Link:
  match n:
    case Named{l, +c}: Link.offer(is_ok, Link.part(Link.open(l, w, t, c), p, c), c, w)

def Link.node(l: Link, w: Who, k: U32) -> U32:
  Maybe.default(&2, U32, Tr.Tree.get(~U32, Side.keys(Link.side(l, w)), k), 0)

def Link.fork(+l: Link, +w: Who, +p: Maybe<&2, U32>, +t: U32, at: U32) -> Link:
  Named.fork(Link.add(l, Call{Link.node(l, w, at), w, t, p, Under.root(p, l), True{}, Runs.none{}, Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), w, t, p, Under.is_ok(p, l, w))

def Named.serve(n: Named, t: U32) -> Link:
  match n:
    case Named{l, +c}: Place.take(Link.open(l, Who.out{}, t, c), w => m => Link.serve(c, w, m), m => Link.serve(c, Who.two{}, m))

def Link.submit(+l: Link, +t: U32, root: U32) -> Link:
  Named.serve(Link.add(l, Call{Link.node(l, Who.out{}, root), Who.out{}, t, None{}, None{}, True{}, Runs.none{}, Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}), t)

# What a side says
# ----------------

# a block, or a key that is given up
type Part is Data:
  Part.block{s: Ro.Slice<Body>}
  Part.retire{k: U32}

def Us.map(ks: Us(), +t: Dict(U32)) -> Us():
  match ks:
    case Nil{}: Nil{}
    case Con{k, rest}: Con{Maybe.default(&2, U32, Tr.Tree.get(~U32, t, k), 0), Us.map(rest, t)}

def Side.key(+s: Side, k: U32, n: U32) -> Side:
  Side.with_keys(s, Tr.Tree.add(~U32, Side.keys(s), k, n))

def Side.unkey(+s: Side, k: U32) -> Side:
  Side.with_keys(s, Dict.del(~U32, Side.keys(s), k))

def Link.block(+l: Link, +w: Who, s: Ro.Slice<Body>) -> Link:
  match s:
    case Ro.Slice{k, kids, Body{+n, size}}:
      +v = Link.side(l, w)
      Link.set(Link.with_shapes(l, Tr.Tree.add(~Shape, Link.shapes(l), n, Shape{Us.map(kids, Side.keys(v)), size})), w, Side.key(v, k, n))

def Link.blocks(ss: List<&2, Ro.Slice<Body>>, +w: Who, l: Link) -> Link:
  match ss:
    case Nil{}: l
    case Con{s, rest}: Link.blocks(rest, w, Link.block(l, w, s))

def Link.unkeys(ks: Us(), +w: Who, +l: Link) -> Link:
  match ks:
    case Nil{}: l
    case Con{k, rest}: Link.unkeys(rest, w, Link.set(l, w, Side.unkey(Link.side(l, w), k)))

def Link.parts(ps: List<&2, Part>, +w: Who, +l: Link) -> Link:
  match ps:
    case Nil{}: l
    case Con{Part.block{s}, rest}: Link.parts(rest, w, Link.block(l, w, s))
    case Con{Part.retire{k}, rest}: Link.parts(rest, w, Link.unkeys([k], w, l))

def Link.by_ticket(l: Link, w: Who, t: U32) -> Maybe<&2, U32>:
  Tr.Tree.get(~U32, Side.open(Link.side(l, w)), t)

def Link.drop(l: Link, c: Maybe<&2, U32>) -> Link:
  match c:
    case Some{k}: Link.close(l, k)
    case None{}: l

def Link.note(n: Ro.Note, +w: Who, +l: Link) -> Link:
  match n:
    case Ro.Note.fork{p, t, at}: Link.fork(l, w, p, t, at)
    case Ro.Note.ready{c, at}: Link.ended(l, c, Answer.value{Link.node(l, w, at)})
    case Ro.Note.none{c}: Link.ended(l, c, Answer.local{})
    case Ro.Note.drop{t}: Link.drop(l, Link.by_ticket(l, w, t))

def Link.notes(ns: List<&2, Ro.Note>, +w: Who, l: Link) -> Link:
  match ns:
    case Nil{}: l
    case Con{n, rest}: Link.notes(rest, w, Link.note(n, w, l))

type Waits is Data:
  Waits{cs: Us(), awaits: Marks(), first: Us()}

def Waits.add(w: Waits, +c: U32, is_here: Bool) -> Waits:
  match w:
    case Waits{cs, awaits, first}: Waits{Con{c, cs}, Marks.add(awaits, c), Rd.Us.if(is_here, c, first)}

def Waits.of(ts: Us(), +l: Link, +w: Who, x: Waits) -> Waits:
  match ts:
    case Nil{}: x
    case Con{t, rest}:
      +c = Maybe.default(&2, U32, Link.by_ticket(l, w, t), 0)
      Waits.of(rest, l, w, Waits.add(x, c, Bool.not(Answer.is_none(Call.answer(Link.call(l, c))))))

def Side.rests(s: Side, wait: Wait, awaits: Marks(), first: Us()) -> Side:
  match s:
    case Side{view, keys, open, work, count, _, _, near, user, _, news, row, is_dead}: Side{view, keys, open, work, count, wait, awaits, near, user, first, news, row, is_dead}

def Side.waits(s: Side, w: Waits) -> Side:
  match w:
    case Waits{+cs, awaits, first}: Side.rests(s, Wait.named{cs, cs}, awaits, first)

# q: the body of the request
def Link.last(x: Ro.Last, +w: Who, +l: Link, q: Maybe<&2, Body>) -> Link:
  match x:
    case Ro.Last.go{}: Link.set(l, w, Side.rests(Link.side(l, w), Wait.none{}, Tr.Tree.none{}, Nil{}))
    case Ro.Last.ask{_}: Link.with_ask(Link.set(l, w, Side.rests(Link.side(l, w), Wait.user{}, Tr.Tree.none{}, Nil{})), q)
    case Ro.Last.wait{Nil{}}: Link.set(l, w, Side.rests(Link.side(l, w), Wait.any{}, Tr.Tree.none{}, Nil{}))
    case Ro.Last.wait{Con{t, ts}}: Link.set(l, w, Side.waits(Link.side(l, w), Waits.of(Con{t, ts}, l, w, Waits{Nil{}, Tr.Tree.none{}, Nil{}})))

# all that a role said in one step
def Link.told(l: Link, +w: Who, ps: List<&2, Part>, ns: List<&2, Ro.Note>, last: Ro.Last, q: Maybe<&2, Body>) -> Link:
  Link.last(last, w, Link.notes(ns, w, Link.parts(ps, w, l)), q)

# main hears the user
def Side.with_user(s: Side, x: Maybe<&2, Ro.Say<Body>>) -> Side:
  match s:
    case Side{view, keys, open, work, count, wait, awaits, near, _, first, news, row, is_dead}: Side{view, keys, open, work, count, wait, awaits, near, x, first, news, row, is_dead}

def Link.user(+l: Link, s: Ro.Say<Body>) -> Link:
  Link.set(l, Who.one{}, Side.with_user(Link.side(l, Who.one{}), Some{s}))

def Link.say(s: Ro.Say<Body>, +l: Link) -> Link:
  match s:
    case Ro.Say.begin{i}: Link.user(l, Ro.Say.begin{i})
    case Ro.Say.response{r}: Link.user(l, Ro.Say.response{r})
    case Ro.Say.submit{t, Ro.Handle{root, ss}}: Link.submit(Link.blocks(ss, Who.out{}, l), t, root)
    case Ro.Say.cancel{t}: Link.drop(l, Link.by_ticket(l, Who.out{}, t))
    case Ro.Say.local{c}: Link.ended(l, c, Answer.local{})
    case Ro.Say.value{+c, Ro.Handle{root, ss}}:
      +m = Link.blocks(ss, Who.out{}, l)
      Link.ended(m, c, Answer.value{Link.node(m, Who.out{}, root)})
    case Ro.Say.evict{cells}: Link.unkeys(cells, Who.out{}, l)
    # a hint, and places is free
    case Ro.Say.welcome{_}: l

# all that the outside said
def Link.says(ss: List<&2, Ro.Say<Body>>, l: Link) -> Link:
  match ss:
    case Nil{}: l
    case Con{s, rest}: Link.says(rest, Link.say(s, l))

# Blocks that a side does not have
# --------------------------------

def View.take(v: View, is_out: Bool, +n: U32) -> View:
  match v is_out:
    case View{has, cells, free, top} True{}: View{Tr.Tree.add(~U32, has, n, n), Tr.Tree.add(~U32, cells, n, n), free, top}
    case View{has, cells, Con{+k, free}, top} False{}: View{Tr.Tree.add(~U32, has, n, k), Tr.Tree.add(~U32, cells, k, n), free, top}
    case View{has, cells, Nil{}, +top} False{}: View{Tr.Tree.add(~U32, has, n, top), Tr.Tree.add(~U32, cells, top, n), Nil{}, U32.inc(top)}

def View.has(v: View) -> Dict(U32):
  match v:
    case View{has, _, _, _}: has

def View.cells(v: View) -> Dict(U32):
  match v:
    case View{_, cells, _, _}: cells

def View.cell(v: View, n: U32) -> U32:
  Maybe.default(&2, U32, Tr.Tree.get(~U32, View.has(v), n), 0)

type Job is Data:
  Job.visit{n: U32}
  Job.emit{n: U32, x: Shape}

type Cut is Data:
  Cut{view: View, rev: List<&2, Ro.Slice<Body>>, room: Nat}

type Cutting is Data:
  Cutting{jobs: List<&2, Job>, c: Cut}

def Jobs.visit(ns: Us(), rest: List<&2, Job>) -> List<&2, Job>:
  match ns:
    case Nil{}: rest
    case Con{n, more}: Con{Job.visit{n}, Jobs.visit(more, rest)}

def Shape.weight(x: Shape) -> Nat:
  match x:
    case Shape{kids, size}: Nat.add(size, Nat.add(32n, Nat.mul(5n, List.length(&2, U32, kids))))

def Shape.kids(x: Shape) -> Us():
  match x:
    case Shape{kids, _}: kids

def Cut.weigh(fits: Bool, w: Nat, n: U32, +x: Shape, rest: List<&2, Job>, c: Cut) -> Maybe<&2, Cutting>:
  match fits c:
    case True{} Cut{view, rev, room}: Some{Cutting{Jobs.visit(Shape.kids(x), Con{Job.emit{n, x}, rest}), Cut{view, rev, Nat.sub(room, w)}}}
    case False{} _: None{}

def Cut.room(c: Cut) -> Nat:
  match c:
    case Cut{_, _, room}: room

def Cut.visit(has: Bool, x: Maybe<&2, Shape>, n: U32, rest: List<&2, Job>, +c: Cut) -> Maybe<&2, Cutting>:
  match has x:
    case False{} Some{+y}:
      +w = Shape.weight(y)
      Cut.weigh(Nat.is_le(w, Cut.room(c)), w, n, y, rest, c)
    case _ _: Some{Cutting{rest, c}}

def Cut.view(c: Cut) -> View:
  match c:
    case Cut{view, _, _}: view

def Cut.emit(c: Cut, is_out: Bool, +n: U32, x: Shape) -> Cut:
  match c x:
    case Cut{view, rev, room} Shape{kids, size}:
      +v = View.take(view, is_out, n)
      Cut{v, Con{Ro.Slice{View.cell(v, n), Us.map(kids, View.has(v)), Body{n, size}}, rev}, room}

def Cut.step(j: Job, rest: List<&2, Job>, +shapes: Dict(Shape), is_out: Bool, +c: Cut) -> Maybe<&2, Cutting>:
  match j:
    case Job.visit{+n}: Cut.visit(Dict.has(~U32, View.has(Cut.view(c)), n), Tr.Tree.get(~Shape, shapes, n), n, rest, c)
    case Job.emit{n, x}: Some{Cutting{rest, Cut.emit(c, is_out, n, x)}}

def Cutting.then(x: Maybe<&2, Cutting>, next: List<&2, Job> -> Cut -> Maybe<&2, Cut>) -> Maybe<&2, Cut>:
  match x:
    case Some{Cutting{jobs, c}}: next(jobs)(c)
    case None{}: None{}

# children first. None: more than the room. So a look at a large value costs no more than the room. steps: the room and two more
def Cut.go(steps: Nat, jobs: List<&2, Job>, +shapes: Dict(Shape), +is_out: Bool, c: Cut) -> Maybe<&2, Cut>:
  match steps jobs:
    case _ Nil{}: Some{c}
    case 0n Con{_, _}: None{}
    case 1n+m Con{j, rest}: Cutting.then(Cut.step(j, rest, shapes, is_out, c), more => d => Cut.go(m, more, shapes, is_out, d))

def Link.cut(+l: Link, +w: Who, n: U32, +room: Nat) -> Maybe<&2, Cut>:
  Cut.go(2n+room, [Job.visit{n}], Link.shapes(l), Who.is_same(w, Who.out{}), Cut{Side.view(Link.side(l, w)), Nil{}, room})

# The next row of a side
# ----------------------

# a command for a role, or a note for the outside. cell: where the block is there
type Put is Data:
  Put.say{s: Ro.Say<Body>}
  Put.call{parent: Maybe<&2, U32>, c: U32, cell: U32, ss: List<&2, Ro.Slice<Body>>}
  Put.stop{c: U32}
  Put.value{t: U32, cell: U32, ss: List<&2, Ro.Slice<Body>>}
  Put.local{t: U32}
  Put.evict{cells: Us()}

type Line is Data:
  Line{l: Link, rev: List<&2, Put>, room: Nat}

def Line.link(x: Line) -> Link:
  match x:
    case Line{l, _, _}: l

def Line.room(x: Line) -> Nat:
  match x:
    case Line{_, _, room}: room

def Line.is_empty(x: Line) -> Bool:
  match x:
    case Line{_, Nil{}, _}: True{}
    case _: False{}

def Line.with_link(x: Line, l: Link) -> Line:
  match x:
    case Line{_, rev, room}: Line{l, rev, room}

# a short command. It always has room in an empty row, so a row that must bring something does
def Line.short.if(fits: Bool, x: Line, f: Link -> Link, p: Put) -> Maybe<&2, Line>:
  match fits x:
    case True{} Line{l, rev, room}: Some{Line{f(l), Con{p, rev}, Nat.sub(room, 16n)}}
    case False{} _: None{}

def Line.short(+x: Line, f: Link -> Link, p: Put) -> Maybe<&2, Line>:
  Line.short.if(Line.is_empty(x) || Nat.is_le(16n, Line.room(x)), x, f, p)

# with the blocks for a node. none: when the row has no room for them, and is empty
def Line.long(c: Maybe<&2, Cut>, is_empty: Bool, x: Line, +w: Who, +n: U32, f: Link -> Link, p: U32 -> List<&2, Ro.Slice<Body>> -> Put, none: Line -> Maybe<&2, Line>) -> Maybe<&2, Line>:
  match c is_empty x:
    case Some{Cut{+view, ss, room}} _ Line{+l, rev, _}:
      Some{Line{f(Link.set(l, w, Side.with_view(Link.side(l, w), view))), Con{p(View.cell(view, n))(List.reverse(&2, Ro.Slice<Body>, ss)), rev}, Nat.sub(room, 16n)}}
    case None{} True{} other: none(other)
    case None{} False{} _: None{}

def Line.block(+x: Line, +w: Who, +n: U32, f: Link -> Link, p: U32 -> List<&2, Ro.Slice<Body>> -> Put, none: Line -> Maybe<&2, Line>) -> Maybe<&2, Line>:
  Line.long(Link.cut(Line.link(x), w, n, Line.room(x)), Line.is_empty(x), x, w, n, f, p, none)

def Root.ticket(r: Maybe<&2, U32>, l: Link) -> Maybe<&2, U32>:
  match r:
    case Some{c}: Some{Call.t(Link.call(l, c))}
    case None{}: None{}

def Link.away(l: Link, w: Who, root: Maybe<&2, U32>, c: U32) -> Link:
  match w root:
    case Who.out{} Some{r}: Link.edit(l, r, (+x) => Call.with_away(x, Marks.add(Call.away(x), c)))
    case _ _: l

def Line.submit(is_due: Bool, +x: Line, +w: Who, +c: U32, +y: Call) -> Maybe<&2, Line>:
  match is_due:
    case False{}: Some{x}
    case True{}:
      Line.block(x, w, Call.node(y), l => Link.away(Link.edit(l, c, z => Call.with_runs(z, Runs.at{w})), w, Call.root(y), c),
        cell => ss => Put.call{Root.ticket(Call.root(y), Line.link(x)), c, cell, ss}, z => Some{Line.with_link(z, Link.no(Link.free(Line.link(x), c), c))})

def Line.cancel(is_due: Bool, x: Line, +c: U32) -> Maybe<&2, Line>:
  match is_due:
    case False{}: Some{x}
    case True{}: Line.short(x, l => Link.tidy(Link.over(l, c), c), Put.stop{c})

def Line.answer(is_due: Bool, a: Answer, x: Line, +w: Who, +c: U32, +t: U32) -> Maybe<&2, Line>:
  match is_due a:
    case False{} _: Some{x}
    case True{} Answer.none{}: Some{x}
    case True{} Answer.local{}: Line.short(x, l => Link.close(l, c), Put.local{t})
    case True{} Answer.value{n}: Line.block(x, w, n, l => Link.close(l, c), cell => ss => Put.value{t, cell, ss}, z => Line.short(z, l => Link.close(l, c), Put.local{t}))

# None: the row has no room
def Line.one.of(d: What, +w: Who, +x: Line, +c: U32, +y: Call) -> Maybe<&2, Line>:
  match d:
    case What.submit{}: Line.submit(Runs.is_new(Call.runs(y), w), x, w, c, y)
    case What.cancel{}: Line.cancel(Runs.is_stop(Call.runs(y), w), x, c)
    case What.answer{}: Line.answer(Call.is_open(y) && Who.is_same(Call.from(y), w), Call.answer(y), x, w, c, Call.t(y))

def Line.one(d: What, +w: Who, +x: Line, +c: U32) -> Maybe<&2, Line>:
  Line.one.of(d, w, x, c, Link.call(Line.link(x), c))

type Went is Data:
  Went{x: Line, rest: Us()}

def Went.next(y: Maybe<&2, Line>, x: Line, all: Us(), more: Line -> Went) -> Went:
  match y:
    case Some{z}: more(z)
    case None{}: Went{x, all}

def Line.go(cs: Us(), +d: What, +w: Who, +x: Line) -> Went:
  match cs:
    case Nil{}: Went{x, Nil{}}
    case Con{+c, +rest}: Went.next(Line.one(d, w, x, c), x, Con{c, rest}, y => Line.go(rest, d, w, y))

# what is left of a queue
type Taken is Data:
  Taken{x: Line, q: Queue}

def Went.done(g: Went) -> Taken:
  match g:
    case Went{x, rest}: Taken{x, Queue{rest, Nil{}}}

def Went.late(g: Went, late: Us(), d: What, w: Who) -> Taken:
  match g:
    case Went{x, Nil{}}: Went.done(Line.go(List.reverse(&2, U32, late), d, w, x))
    case Went{x, Con{c, rest}}: Taken{x, Queue{Con{c, rest}, late}}

def Line.queue(q: Queue, x: Line, +d: What, +w: Who) -> Taken:
  match q:
    case Queue{todo, late}: Went.late(Line.go(todo, d, w, x), late, d, w)

# what came for this side while its row was made stays for the next one
def Queue.join(q: Queue, new: Queue) -> Queue:
  match q new:
    case Queue{todo, late} Queue{_, more}: Queue{todo, List.append(&2, U32, more, late)}

def News.join(n: News, new: News) -> News:
  match n new:
    case News{a, s, c} News{a2, s2, c2}: News{Queue.join(a, a2), Queue.join(s, s2), Queue.join(c, c2)}

def Line.keep(x: Line, +w: Who, n: News) -> Line:
  match x:
    case Line{+l, rev, room}:
      +s = Link.side(l, w)
      Line{Link.set(l, w, Side.with_news(s, News.join(n, Side.news(s)))), rev, room}

def Taken.cancels(t: Taken, w: Who, a: Queue, s: Queue) -> Line:
  match t:
    case Taken{x, c}: Line.keep(x, w, News{a, s, c})

# a helper that waits hears no cancel alone. can: it does not wait, or something ends its wait
def Line.cancels(can: Bool, x: Line, +w: Who, a: Queue, s: Queue, c: Queue) -> Line:
  match can:
    case True{}: Taken.cancels(Line.queue(c, x, What.cancel{}, w), w, a, s)
    case False{}: Line.keep(x, w, News{a, s, c})

def Taken.submits(t: Taken, +w: Who, a: Queue, c: Queue, waits: Bool) -> Line:
  match t:
    case Taken{+x, s}: Line.cancels(Bool.not(waits && Line.is_empty(x)), x, w, a, s, c)

def Taken.answers(t: Taken, +w: Who, s: Queue, c: Queue, waits: Bool) -> Line:
  match t:
    case Taken{x, a}: Taken.submits(Line.queue(s, x, What.submit{}, w), w, a, c, waits)

def Went.first(g: Went, +w: Who, n: News, waits: Bool) -> Line:
  match g n:
    case Went{x, Nil{}} News{a, s, c}: Taken.answers(Line.queue(a, x, What.answer{}, w), w, s, c, waits)
    case Went{x, Con{_, _}} all: Line.keep(x, w, all)

type Evicted is Data:
  Evicted{view: View, cells: Us()}

def Evicted.view(x: Evicted) -> View:
  match x:
    case Evicted{view, _}: view

def Evicted.cells(x: Evicted) -> Us():
  match x:
    case Evicted{_, cells}: cells

def View.evict.if(n: Maybe<&2, U32>, v: View, is_out: Bool, +k: U32, cells: Us()) -> Evicted:
  match n v is_out:
    case None{} same _: Evicted{same, cells}
    case Some{n} View{has, cs, free, top} False{}: Evicted{View{Tr.Tree.drop(~U32, has, n), Tr.Tree.drop(~U32, cs, k), Con{k, free}, top}, Con{k, cells}}
    case Some{n} View{has, cs, free, top} True{}: Evicted{View{Tr.Tree.drop(~U32, has, n), Tr.Tree.drop(~U32, cs, k), free, top}, Con{k, cells}}

def View.evict(ks: Us(), +is_out: Bool, x: Evicted) -> Evicted:
  match ks x:
    case Nil{} same: same
    case Con{+k, rest} Evicted{+v, cells}: View.evict(rest, is_out, View.evict.if(Tr.Tree.get(~U32, View.cells(v), k), v, is_out, k, cells))

def Line.evict.if(is_ok: Bool, x: Line, +w: Who, view: View, cells: Us()) -> Line:
  match is_ok x:
    case True{} Line{+l, rev, room}: Line{Link.set(l, w, Side.with_view(Link.side(l, w), view)), Con{Put.evict{cells}, rev}, room}
    case False{} same: same

# as many cells as have room, else none
def Line.evict(+x: Line, +w: Who, ks: Us()) -> Line:
  +e = View.evict(ks, Who.is_same(w, Who.out{}), Evicted{Side.view(Link.side(Line.link(x), w)), Nil{}})
  Line.evict.if(Us.are(Evicted.cells(e)) && Nat.is_le(Nat.mul(5n, 2n+List.length(&2, U32, Evicted.cells(e))), Line.room(x)), x, w, Evicted.view(e), Evicted.cells(e))

def Side.unheard(+s: Side) -> Side:
  Side.with_news(Side.with_first(Side.with_user(s, None{}), Nil{}), News.none())

def Line.user(x: Line, s: Maybe<&2, Ro.Say<Body>>) -> Line:
  match x s:
    case Line{l, rev, room} Some{u}: Line{l, Con{Put.say{u}, rev}, room}
    case same None{}: same

def Wait.is_none(w: Wait) -> Bool:
  match w:
    case Wait.none{}: True{}
    case _: False{}

# All that the side must hear, as far as there is room: the user, the answers that it waits for, the other answers, new calls, cancels
def Link.line(+l: Link, +w: Who, x: Line) -> Line:
  +s = Link.side(l, w)
  Went.first(Line.go(Side.first(s), What.answer{}, w, Line.user(Line.with_link(x, Link.set(l, w, Side.unheard(s))), Side.user(s))), w, Side.news(s), Bool.not(Wait.is_none(Side.wait(s))))

def Put.say(p: Put) -> Ro.Say<Body>:
  match p:
    case Put.say{s}: s
    case Put.call{_, c, cell, ss}: Ro.Say.submit{c, Ro.Handle{cell, ss}}
    case Put.stop{c}: Ro.Say.cancel{c}
    case Put.value{t, cell, ss}: Ro.Say.value{t, Ro.Handle{cell, ss}}
    case Put.local{t}: Ro.Say.local{t}
    case Put.evict{cells}: Ro.Say.evict{cells}

def Puts.says(ps: List<&2, Put>, rows: List<&2, Ro.Say<Body>>) -> List<&2, Ro.Say<Body>>:
  match ps:
    case Nil{}: rows
    case Con{p, rest}: Puts.says(rest, Con{Put.say(p), rows})

def Queue.is_some(q: Queue) -> Bool:
  match q:
    case Queue{todo, late}: Us.are(todo) || Us.are(late)

def News.is_some(n: News) -> Bool:
  match n:
    case News{a, s, c}: Queue.is_some(a) || Queue.is_some(s) || Queue.is_some(c)

def News.can_end(n: News, is_any: Bool) -> Bool:
  match n:
    case News{a, s, _}: (is_any && Queue.is_some(a)) || Queue.is_some(s)

# whether the side has something that can end its wait
def Side.hears.of(w: Wait, +s: Side) -> Bool:
  match w:
    case Wait.none{}: News.is_some(Side.news(s))
    case Wait.user{}: Maybe.is_some(&2, Ro.Say<Body>, Side.user(s))
    case Wait.named{_, _}: Us.are(Side.first(s)) || News.can_end(Side.news(s), False{})
    case Wait.any{}: News.can_end(Side.news(s), True{})

def Side.hears(+s: Side) -> Bool:
  Side.hears.of(Side.wait(s), s)

def Side.is_idle(s: Side) -> Bool:
  match s:
    case Side{_, _, _, _, _, _, _, _, _, _, _, None{}, False{}}: True{}
    case _: False{}

# main always goes on when it can. A helper runs when it has a call or hears something
def Link.is_ready(+l: Link, +w: Who) -> Bool:
  +s = Link.side(l, w)
  Side.is_idle(s) && (Side.hears(s) || (Wait.is_none(Side.wait(s)) && ((Link.main(l) && Who.is_same(w, Who.one{})) || Nat.is_lt(0n, Side.count(s)))))

def Line.last(can: Bool, x: Line, +w: Who, ks: Us()) -> Line:
  match can x:
    case True{} +y: Line.evict(y, w, ks)
    case False{} same: same

def Line.start.if(is_ok: Bool, x: Line, +w: Who) -> Link:
  match is_ok x:
    case True{} Line{+l, rev, _}: Link.set(l, w, Side.with_row(Link.side(l, w), Some{Puts.says(rev, Nil{})}))
    case False{} Line{l, _, _}: l

# A role that waits gets no empty row: then all that it could hear was gone or too long
def Line.start(+x: Line, +w: Who, ks: Us()) -> Link:
  +can = Wait.is_none(Side.wait(Link.side(Line.link(x), w))) || Bool.not(Line.is_empty(x))
  Line.start.if(can, Line.last(can, x, w, ks), w)

def Link.launch.if(is_ready: Bool, +l: Link, +w: Who, ks: Us()) -> Link:
  match is_ready:
    case True{}: Line.start(Link.line(l, w, Line{l, Nil{}, Link.cap(l)}), w, ks)
    case False{}: l

def Link.launch(+l: Link, +w: Who, ks: Us()) -> Link:
  Link.launch.if(Link.is_ready(l, w), l, w, ks)

# What the outside hears
# ----------------------

type Said is Data:
  Said{es: List<&2, Ro.Entry>, ns: List<&2, Ro.Note>}

def Slices.entries(ss: List<&2, Ro.Slice<Body>>, es: List<&2, Ro.Entry>) -> List<&2, Ro.Entry>:
  match ss:
    case Nil{}: es
    case Con{Ro.Slice{k, kids, Body{n, size}}, rest}: Con{Ro.Entry.block{Ro.Spot{U32.to_nat(n), size}, k, kids}, Slices.entries(rest, es)}

def Us.retire(ks: Us(), es: List<&2, Ro.Entry>) -> List<&2, Ro.Entry>:
  match ks:
    case Nil{}: es
    case Con{k, rest}: Con{Ro.Entry.retire{k}, Us.retire(rest, es)}

def Put.tell(p: Put, x: Said) -> Said:
  match p x:
    case Put.call{parent, c, cell, ss} Said{es, ns}: Said{Slices.entries(ss, es), Con{Ro.Note.fork{parent, c, cell}, ns}}
    case Put.stop{c} Said{es, ns}: Said{es, Con{Ro.Note.drop{c}, ns}}
    case Put.value{t, cell, ss} Said{es, ns}: Said{Slices.entries(ss, es), Con{Ro.Note.ready{t, cell}, ns}}
    case Put.local{t} Said{es, ns}: Said{es, Con{Ro.Note.none{t}, ns}}
    case Put.evict{ks} Said{es, ns}: Said{Us.retire(ks, es), ns}
    # only main hears the user
    case Put.say{_} same: same

def Puts.tell(ps: List<&2, Put>, x: Said) -> Said:
  match ps:
    case Nil{}: x
    case Con{p, rest}: Puts.tell(rest, Put.tell(p, x))

# The offers of a role that did not go to the outside
# --------------------------------------------------

def Runs.is_near(r: Runs) -> Bool:
  match r:
    case Runs.new{Who.out{}}: False{}
    case Runs.at{Who.out{}}: False{}
    case Runs.new{_}: True{}
    case Runs.at{_}: True{}
    case _: False{}

def Us.from(is_it: Bool, c: U32, rest: Us(), more: Unit -> Us()) -> Us():
  match is_it:
    case True{}: Con{c, rest}
    case False{}: more(Unit{})

# An offer that went outside, or has its answer, never comes back to the other role. So what is taken off here is never looked at again
def Calls.near(cs: Us(), +l: Link, +w: Who) -> Us():
  match cs:
    case Nil{}: Nil{}
    case Con{+c, +rest}:
      +x = Link.call(l, c)
      Us.from(Call.is_open(x) && Who.is_same(Call.from(x), w) && Answer.is_none(Call.answer(x)) && Runs.is_near(Call.runs(x)), c, rest, _ => Calls.near(rest, l, w))

type Woken is Data:
  Woken{l: Link, c: Maybe<&2, U32>}

def Us.head(cs: Us()) -> Maybe<&2, U32>:
  match cs:
    case Nil{}: None{}
    case Con{c, _}: Some{c}

def Side.with_wait(s: Side, wait: Wait) -> Side:
  match s:
    case Side{view, keys, open, work, count, _, awaits, near, user, first, news, row, is_dead}: Side{view, keys, open, work, count, wait, awaits, near, user, first, news, row, is_dead}

def Wait.near(x: Wait, +l: Link, +w: Who) -> Woken:
  match x:
    case Wait.named{cs, wake}:
      +more = Calls.near(wake, l, w)
      Woken{Link.set(l, w, Side.with_wait(Link.side(l, w), Wait.named{cs, more})), Us.head(more)}
    case Wait.any{}:
      +more = Calls.near(Side.near(Link.side(l, w)), l, w)
      Woken{Link.set(l, w, Side.with_near(Link.side(l, w), more)), Us.head(more)}
    case _: Woken{l, None{}}

def Woken.if(is_stuck: Bool, +l: Link, +w: Who) -> Woken:
  match is_stuck:
    case True{}: Wait.near(Side.wait(Link.side(l, w)), l, w)
    case False{}: Woken{l, None{}}

# an offer that w waits for, and that the other role has. None: w does not wait, or only for the outside
def Link.near(+l: Link, +w: Who) -> Woken:
  +s = Link.side(l, w)
  Woken.if(Side.is_idle(s) && Bool.not(Side.hears(s)), l, w)

def Side.runs(s: Side) -> Bool:
  Maybe.is_some(&2, List<&2, Ro.Say<Body>>, Side.row(s))

def Link.runs(+l: Link) -> Bool:
  Side.runs(Link.side(l, Who.one{})) || Side.runs(Link.side(l, Who.two{}))

def Wait.on(x: Wait) -> Maybe<&2, Us()>:
  match x:
    case Wait.named{cs, _}: Some{cs}
    case Wait.any{}: Some{Nil{}}
    case _: None{}

# what the role waits for, when it can only come from the outside
def Side.stuck(+s: Side, near: Maybe<&2, U32>) -> Maybe<&2, Us()>:
  match near:
    case Some{_}: None{}
    case None{}: Bool.pick(Maybe<&2, Us()>, Side.is_idle(s) && Bool.not(Side.hears(s)), Wait.on(Side.wait(s)), None{})

type Rest is Data:
  Rest{l: Link, on: Maybe<&2, Us()>}

def Woken.rest(x: Woken, +w: Who) -> Rest:
  match x:
    case Woken{+l, near}: Rest{l, Side.stuck(Link.side(l, w), near)}

# when one role waits, a helper waits for any offer. So it looks again after each answer
def Rest.or(x: Rest, more: Link -> Rest) -> Rest:
  match x:
    case Rest{l, Some{_}}: Rest{l, Some{Nil{}}}
    case Rest{l, None{}}: more(l)

def Rest.all(x: Rest, is_free: Bool) -> Rest:
  match x is_free:
    case Rest{l, on} True{}: Rest{l, on}
    case Rest{l, _} False{}: Rest{l, None{}}

# What the pair itself waits for. is_last: there are no more choices, so main must go on
def Link.rest(main: Bool, +l: Link, is_last: Bool) -> Rest:
  match main:
    case True{}: Rest.all(Woken.rest(Link.near(l, Who.one{}), Who.one{}), is_last || Bool.not(Link.runs(l)))
    case False{}:
      Rest.all(Rest.or(Woken.rest(Link.near(l, Who.one{}), Who.one{}), (+m) => Rest.or(Woken.rest(Link.near(m, Who.two{}), Who.two{}), k => Rest{k, None{}})),
        Bool.not(Link.runs(l)) && Nat.is_lt(0n, Side.count(Link.side(l, Who.out{}))))

def Last.of(ask: Maybe<&2, Body>, on: Maybe<&2, Us()>) -> Ro.Last:
  match ask on:
    case Some{Body{n, size}} _: Ro.Last.ask{Ro.Spot{U32.to_nat(n), size}}
    case None{} Some{cs}: Ro.Last.wait{cs}
    case None{} None{}: Ro.Last.go{}

type Out is Data:
  Out{l: Link, w: Ro.Tell}

def Said.end(x: Said, y: Rest) -> Out:
  match x y:
    case Said{es, ns} Rest{+l, on}: Out{Link.with_ask(l, None{}), Ro.Tell{es, ns, Last.of(Link.ask(l), on)}}

# the pair waits only when the outside heard all
def Line.out(x: Line, is_last: Bool) -> Out:
  match x:
    case Line{+l, rev, _}:
      Said.end(Puts.tell(rev, Said{Nil{}, Nil{}}), Rest.all(Link.rest(Link.main(l), l, is_last), Bool.not(News.is_some(Side.news(Link.side(l, Who.out{}))))))

# all that the outside must hear, in one message. ks: keys to give up
def Link.out_of(+l: Link, ks: Us(), is_last: Bool) -> Out:
  Line.out(Link.line(l, Who.out{}, Line.evict(Line{l, Nil{}, Link.cap(l)}, Who.out{}, ks)), is_last)

# What the link does next
# -----------------------

def Side.end(s: Side) -> Side:
  match s:
    case Side{view, keys, open, work, count, _, _, _, _, _, _, _, _}: Side{view, keys, open, work, count, Wait.none{}, Tr.Tree.none{}, Nil{}, None{}, Nil{}, News.none(), None{}, True{}}

def Link.end_all(cs: Us(), l: Link) -> Link:
  match cs:
    case Nil{}: l
    case Con{c, rest}: Link.end_all(rest, Link.ended(l, c, Answer.local{}))

def Tickets.calls(ts: Us(), +t: Dict(U32)) -> Us():
  Us.map(ts, t)

# the role w ended. Nobody runs its calls, and nobody counts on those that it offered
def Link.died(+l: Link, +w: Who) -> Link:
  +s = Link.side(l, w)
  +m = Link.end_all(Tr.Tree.keys(~Unit, Side.work(s)), Link.set(l, w, Side.end(s)))
  +open = Side.open(Link.side(m, w))
  Link.close_all(Tickets.calls(Tr.Tree.keys(~U32, open), open), m)

type Act is Data:
  # take in the step of w
  Act.take{w: Who, row: List<&2, Ro.Say<Body>>}
  # nobody waits for this call any longer: the one who offered it runs it
  Act.wake{c: U32}
  Act.idle{}

type Acting is Data:
  Acting{l: Link, act: Act}

def Woken.act(x: Woken, other: Link -> Acting) -> Acting:
  match x:
    case Woken{l, Some{c}}: Acting{l, Act.wake{c}}
    case Woken{l, None{}}: other(l)

def Row.act(row: Maybe<&2, List<&2, Ro.Say<Body>>>, +l: Link, +w: Who, other: Link -> Acting) -> Acting:
  match row:
    case Some{ss}: Acting{l, Act.take{w, ss}}
    case None{}: Woken.act(Link.near(l, w), other)

def Link.act_of(+l: Link, +w: Who, other: Link -> Acting) -> Acting:
  Row.act(Side.row(Link.side(l, w)), l, w, other)

# the choice is free, but something is always done when it can be
def Link.act(l: Link, +w: Who) -> Acting:
  Link.act_of(l, w, m => Link.act_of(m, Who.other(w), k => Acting{k, Act.idle{}}))

def Link.taken(+l: Link, +w: Who) -> Link:
  Link.set(l, w, Side.with_row(Link.side(l, w), None{}))

def Link.wake(l: Link, c: U32) -> Link:
  Link.stop_all(l, [c])
