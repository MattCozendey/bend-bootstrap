# The coordinator of a pair
# =========================
#
# The pair as a whole program: main in slot 0, one helper in slot 1, and the user as the outside of the link (link.bend). A body of the link is
# a range of memory here, so no value ever passes through this program. Each step takes in one role, starts the next step of both, and hands
# a request to the user. low.bend does the requests.

import Base
import ../shared/target.bend as T
import ../../Shared/tree.bend as Tr
import ./Model/host.bend as H
import ./Model/impl.bend as F
import ./role.bend as Ro
import ./read.bend as Rd
import ./link.bend as L
import ./nest.bend as N

def Heap() -> Data:
  N.Heap<H.Range>

# What a role hears
# -----------------

def Put.bytes(bs: T.Bytes(), tail: H.Input) -> H.Input:
  match bs:
    case Nil{}: tail
    case Con{b, rest}: H.Input.byte{b, Put.bytes(rest, tail)}

def Put.num(n: Nat, tail: H.Input) -> H.Input:
  Put.bytes(F.Field.put(n, Nil{}), tail)

def Put.name(n: U32, tail: H.Input) -> H.Input:
  Put.num(U32.to_nat(n), tail)

def Put.names(ns: L.Us(), tail: H.Input) -> H.Input:
  match ns:
    case Nil{}: tail
    case Con{n, rest}: Put.name(n, Put.names(rest, tail))

def Put.list(+ns: L.Us(), tail: H.Input) -> H.Input:
  Put.num(List.length(&2, U32, ns), Put.names(ns, tail))

# the range is in the heap, as the link names no body that it freed. The empty range is refused by the host
def Put.body(b: L.Body, h: Heap(), tail: H.Input) -> H.Input:
  match b:
    case L.Body{n, size}: Put.num(size, H.Input.copy{Maybe.default(&2, H.Range, N.Heap.get(~H.Range, h, n), H.Range{0n, 0n, 0n, 0n}), tail})

def Put.slices(ss: List<&2, Ro.Slice<L.Body>>, +h: Heap(), tail: H.Input) -> H.Input:
  match ss:
    case Nil{}: tail
    case Con{Ro.Slice{cell, kids, b}, rest}: Put.name(cell, Put.list(kids, Put.body(b, h, Put.slices(rest, h, tail))))

def Put.handle(x: Ro.Handle<L.Body>, h: Heap(), tail: H.Input) -> H.Input:
  match x:
    case Ro.Handle{root, +ss}: Put.name(root, Put.num(List.length(&2, Ro.Slice<L.Body>, ss), Put.slices(ss, h, tail)))

def Put.say(s: Ro.Say<L.Body>, h: Heap(), tail: H.Input) -> H.Input:
  match s:
    case Ro.Say.begin{i}: Put.num(1n, Put.body(i, h, tail))
    case Ro.Say.response{r}: Put.num(2n, Put.body(r, h, tail))
    case Ro.Say.submit{t, x}: Put.num(3n, Put.name(t, Put.handle(x, h, tail)))
    case Ro.Say.cancel{t}: Put.num(4n, Put.name(t, tail))
    case Ro.Say.local{t}: Put.num(6n, Put.name(t, tail))
    case Ro.Say.value{t, x}: Put.num(7n, Put.name(t, Put.handle(x, h, tail)))
    case Ro.Say.evict{cells}: Put.num(9n, Put.list(cells, tail))
    case Ro.Say.welcome{yes}: Put.num(Bool.pick(Nat, yes, 11n, 12n), tail)

# as Ro.Says.bytes, with a range for each body
def Put.row(ss: List<&2, Ro.Say<L.Body>>, +h: Heap()) -> H.Input:
  match ss:
    case Nil{}: Put.num(0n, H.Input.end{})
    case Con{s, rest}: Put.say(s, h, Put.row(rest, h))

# What a role said
# ----------------

# a message whose bodies have their numbers
type Heard is Data:
  Heard{h: Heap(), ps: List<&2, L.Part>, ns: List<&2, Ro.Note>, last: Ro.Last, q: Maybe<&2, L.Body>}

def Size.of(r: H.Range) -> Nat:
  match r:
    case H.Range{_, _, _, n}: n

type Parsed is Data:
  Parsed{h: Heap(), ps: List<&2, L.Part>}

def Parsed.add(k: N.Kept<H.Range>, key: U32, kids: L.Us(), n: Nat, rev: List<&2, L.Part>) -> Parsed:
  match k:
    case N.Kept{h, at}: Parsed{h, Con{L.Part.block{Ro.Slice{key, kids, L.Body{at, n}}}, rev}}

def Parsed.next(names: Maybe<&2, L.Us()>, +r: H.Range, h: Heap(), rev: List<&2, L.Part>) -> Maybe<&2, Parsed>:
  match names:
    case Some{Con{k, Nil{}}}: Some{Parsed{h, Con{L.Part.retire{k}, rev}}}
    case Some{Con{k, Con{_, kids}}}: Some{Parsed.add(N.Heap.add(~H.Range, h, r), k, kids, Size.of(r), rev)}
    case _: None{}

def Names.of(+bs: T.Bytes()) -> Maybe<&2, L.Us()>:
  Rd.Names.all(Ro.size(bs), L.Us(), bs, xs => Some{xs})

def Parsed.all(parts: List<&2, H.Part>, x: Maybe<&2, Parsed>) -> Maybe<&2, Parsed>:
  match parts x:
    case _ None{}: None{}
    case Nil{} Some{Parsed{h, rev}}: Some{Parsed{h, List.reverse(&2, L.Part, rev)}}
    case Con{H.Part{r, head}, rest} Some{Parsed{h, rev}}: Parsed.all(rest, Parsed.next(Names.of(head), r, h, rev))

def Heard.of(x: Maybe<&2, Parsed>, ns: Maybe<&2, List<&2, Ro.Note>>, last: Ro.Last, q: Maybe<&2, L.Body>) -> Maybe<&2, Heard>:
  match x ns:
    case Some{Parsed{h, ps}} Some{ns}: Some{Heard{h, ps, ns, last, q}}
    case _ _: None{}

def Heard.asks(k: N.Kept<H.Range>, +n: Nat, parts: List<&2, H.Part>, ns: Maybe<&2, List<&2, Ro.Note>>) -> Maybe<&2, Heard>:
  match k:
    case N.Kept{h, at}: Heard.of(Parsed.all(parts, Some{Parsed{h, Nil{}}}), ns, Ro.Last.ask{Ro.Spot{0n, n}}, Some{L.Body{at, n}})

def Notes.all(+bs: T.Bytes()) -> Maybe<&2, List<&2, Ro.Note>>:
  Rd.Notes.read(Ro.size(bs), bs, Nil{})

def Heard.next(k: Nat, bs: T.Bytes(), parts: List<&2, H.Part>, h: Heap()) -> Maybe<&2, Heard>:
  match k parts:
    case 0n Con{H.Part{+r, _}, +rest}: Heard.asks(N.Heap.add(~H.Range, h, r), Size.of(r), rest, Notes.all(bs))
    case 7n +ps: Heard.of(Parsed.all(ps, Some{Parsed{h, Nil{}}}), Notes.all(bs), Ro.Last.go{}, None{})
    case 3n +ps: Rd.Names.list(Heard, bs, ts => rest => Heard.of(Parsed.all(ps, Some{Parsed{h, Nil{}}}), Notes.all(rest), Ro.Last.wait{ts}, None{}))
    case _ _: None{}

# as Rd.Tell.read, where the host has cut the entries
def Heard.read(head: T.Bytes(), +parts: List<&2, H.Part>, +h: Heap()) -> Maybe<&2, Heard>:
  Rd.Num.read(Heard, head, k => bs => Heard.next(k, bs, parts, h))

def Notes.forks(ns: List<&2, Ro.Note>) -> List<&2, L.Who>:
  match ns:
    case Nil{}: Nil{}
    case Con{Ro.Note.fork{_, _, _}, rest}: Con{L.Who.two{}, Notes.forks(rest)}
    case Con{_, rest}: Notes.forks(rest)

# The state
# ---------

# which request the next answer is for
type At is Data:
  At.input{}
  At.main{}
  At.helper{}
  # a step of the role began
  At.begun{w: L.Who}
  # main runs a call itself that it waited for
  At.woken{}
  # the bodies that nobody needs are free
  At.freed{last: Ro.Last}
  At.asked{}
  # whether the helper has ended its step: when main waits, and when it goes on
  At.waits{}
  At.looks{}
  At.takes{w: L.Who}
  # whether the helper gets the calls of this message of main
  At.offers{x: Heard}
  # the helper is gone, and its memory
  At.left{}
  # main has no end that counts: first the memory goes, then the ordinary program runs
  At.closed{w: L.Who}
  At.cleared{}
  At.replays{}

type Top is Data:
  Top{at: At, l: L.Link, h: Heap()}

def Act() -> Data:
  H.Action<Top>

def Top.send(at: At, l: L.Link, h: Heap(), q: H.Request) -> Act():
  H.Action.send{Top{at, l, h}, q}

def Top.bad() -> Act():
  H.Action.done{H.Answer.unsupported{}}

def Who.slot(w: L.Who) -> Nat:
  match w:
    case L.Who.two{}: 1n
    case _: 0n

# The ordinary program
# --------------------

def Ranges.add(r: Maybe<&2, H.Range>, rs: List<&2, H.Range>) -> List<&2, H.Range>:
  match r:
    case Some{x}: Con{x, rs}
    case None{}: rs

def Heap.ranges(ns: L.Us(), +h: Heap()) -> List<&2, H.Range>:
  match ns:
    case Nil{}: Nil{}
    case Con{n, rest}: Ranges.add(N.Heap.get(~H.Range, h, n), Heap.ranges(rest, h))

def Heap.all(+h: Heap()) -> List<&2, H.Range>:
  match h:
    case N.Heap{_, bodies}: Heap.ranges(Tr.Tree.keys(~H.Range, bodies), h)

def Top.clear(l: L.Link, +h: Heap()) -> Act():
  Top.send(At.cleared{}, l, h, H.Request.change{H.Change{Nil{}, Heap.all(h)}})

# a step that runs can not be stopped, so its memory stays
def Top.close(runs: Bool, +w: L.Who, l: L.Link, h: Heap(), next: L.Link -> Heap() -> Act()) -> Act():
  match runs:
    case True{}: next(l)(h)
    case False{}: Top.send(At.closed{w}, l, h, H.Request.stop{Who.slot(w)})

def Top.close_two(+l: L.Link, h: Heap()) -> Act():
  Top.close(L.Side.runs(L.Link.side(l, L.Who.two{})), L.Who.two{}, l, h, m => k => Top.clear(m, k))

# main has no end that counts. The ordinary program goes on from the requests that the user has seen
def Top.replay(+l: L.Link, h: Heap()) -> Act():
  Top.close(L.Side.runs(L.Link.side(l, L.Who.one{})), L.Who.one{}, l, h, m => k => Top.close_two(m, k))

# One step of the pair
# --------------------

# take in a step of w. The host waits for its end
def Top.take(w: L.Who, l: L.Link, h: Heap()) -> Act():
  match w:
    case L.Who.two{}: Top.send(At.takes{L.Who.two{}}, l, h, H.Request.collect{1n})
    case _: Top.send(At.takes{L.Who.one{}}, l, h, H.Request.collect{0n})

def Top.acts(x: L.Acting, h: Heap()) -> Act():
  match x:
    case L.Acting{l, L.Act.take{w}}: Top.take(w, l, h)
    # the request asks for nothing. With it each step of the coordinator ends by itself
    case L.Acting{l, L.Act.wake{c}}: Top.send(At.woken{}, L.Link.wake(l, c), h, H.Request.change{H.Change{Nil{}, Nil{}}})
    # nobody runs, and nobody waits for the other one: no role that keeps its law comes here
    case L.Acting{_, L.Act.idle{}}: Top.bad()

# main first. When it waits, the helper gets as much time as main ran since the offer. Then main runs the call itself
def Top.picks(one: Bool, two: Bool, l: L.Link, h: Heap()) -> Act():
  match one two:
    case True{} _: Top.take(L.Who.one{}, l, h)
    case False{} True{}: Top.send(At.waits{}, l, h, H.Request.decision{0n, H.Decision.wait{}})
    case False{} False{}: Top.acts(L.Link.act(l, L.Who.one{}), h)

def Top.ask(r: Maybe<&2, H.Range>, l: L.Link, h: Heap()) -> Act():
  match r:
    case Some{r}: Top.send(At.asked{}, l, h, H.Request.ask{r})
    case None{}: Top.bad()

def Top.last(last: Ro.Last, +l: L.Link, +h: Heap()) -> Act():
  match last:
    case Ro.Last.ask{Ro.Spot{n, _}}: Top.ask(N.Heap.get(~H.Range, h, U32.from_nat(n)), l, h)
    case _: Top.picks(L.Side.runs(L.Link.side(l, L.Who.one{})), L.Side.runs(L.Link.side(l, L.Who.two{})), l, h)

def Top.frees(ns: L.Us(), last: Ro.Last, l: L.Link, +h: Heap()) -> Act():
  match ns:
    case Nil{}: Top.last(last, l, h)
    case Con{n, rest}:
      +all: L.Us() = Con{n, rest}
      Top.send(At.freed{last}, L.Link.with_gone(l, Nil{}), N.Heap.free(~H.Range, all, h), H.Request.change{H.Change{Nil{}, Heap.ranges(all, h)}})

# The outside of main is the user, who gets requests only
def Top.outs(x: L.Out, h: Heap()) -> Act():
  match x:
    case L.Out{+l, Ro.Tell{_, _, last}}: Top.frees(L.Link.gone(l), last, l, h)

def Top.out(l: L.Link, h: Heap()) -> Act():
  Top.outs(L.Link.out_of(l, False{}), h)

def Top.launch(x: L.Launch, +w: L.Who, +h: Heap(), none: L.Link -> Heap() -> Act()) -> Act():
  match x:
    case L.Launch{l, Some{ss}}: Top.send(At.begun{w}, l, h, H.Request.step{Who.slot(w), H.Change{Nil{}, Nil{}}, Put.row(ss, h)})
    case L.Launch{l, None{}}: none(l)(h)

def Top.one(l: L.Link, h: Heap()) -> Act():
  Top.launch(L.Link.launch(l, L.Who.one{}), L.Who.one{}, h, m => k => Top.out(m, k))

# both roles start before a request goes out, so they run while the user works. A pair without a number left starts nothing: two bodies could have
# the same one. The start and the message take no number, so one look is enough
def Top.starts(is_full: Bool, +l: L.Link, h: Heap()) -> Act():
  match is_full:
    case True{}: Top.replay(l, h)
    case False{}: Top.launch(L.Link.launch(L.Link.clean(l), L.Who.two{}), L.Who.two{}, h, m => k => Top.one(m, k))

def Top.say(+l: L.Link, +h: Heap()) -> Act():
  Top.starts(L.Link.is_full(l) || N.Heap.is_full(H.Range, h), l, h)

def Heard.told(x: Heard, w: L.Who, places: List<&2, L.Who>, l: L.Link, next: L.Link -> Heap() -> Act()) -> Act():
  match x:
    case Heard{h, ps, ns, last, q}: next(L.Link.told(L.Link.with_places(l, places), w, ps, ns, last, q))(h)

# a helper that still runs may have ended by now
def Top.look(+l: L.Link, h: Heap()) -> Act():
  Bool.pick(L.Link -> Heap() -> Act(), L.Side.runs(L.Link.side(l, L.Who.two{})), m => k => Top.send(At.looks{}, m, k, H.Request.decision{0n, H.Decision.order{}}),
    m => k => Top.say(m, k))(l)(h)

def Heard.forks(x: Heard) -> List<&2, L.Who>:
  match x:
    case Heard{_, _, ns, _, _}: Notes.forks(ns)

# main spoke. The host decides once for all calls of the message
def Top.offer(places: List<&2, L.Who>, is_dead: Bool, x: Heard, l: L.Link, h: Heap()) -> Act():
  match places is_dead:
    case Con{_, _} False{}: Top.send(At.offers{x}, l, h, H.Request.decision{0n, H.Decision.choice{}})
    case _ _: Heard.told(x, L.Who.one{}, Nil{}, l, m => k => Top.look(m, k))

def Top.heard(x: Maybe<&2, Heard>, w: L.Who, +l: L.Link, h: Heap()) -> Act():
  match x w:
    case None{} _: Top.bad()
    # an offer of the helper goes back to it
    case Some{x} L.Who.two{}: Heard.told(x, L.Who.two{}, Nil{}, l, m => k => Top.say(m, k))
    case Some{+x} _: Top.offer(Heard.forks(x), L.Side.is_dead(L.Link.side(l, L.Who.two{})), x, l, h)

# the pair ends with its main, and lives on without a helper
def Top.ended(w: L.Who, a: H.Answer, +l: L.Link, h: Heap()) -> Act():
  match w a:
    case L.Who.two{} _: Top.send(At.left{}, L.Link.died(l, L.Who.two{}), h, H.Request.stop{1n})
    case _ H.Answer.halt{r}: H.Action.done{H.Answer.halt{r}}
    case _ _: Top.replay(l, h)

def Top.taken(w: L.Who, a: H.Answer, +l: L.Link, +h: Heap()) -> Act():
  match a:
    case H.Answer.output{head, parts}: Top.heard(Heard.read(head, parts, h), w, l, h)
    case other: Top.ended(w, other, l, h)

def Top.places(yes: Bool, ws: List<&2, L.Who>) -> List<&2, L.Who>:
  match yes:
    case True{}: ws
    case False{}: Nil{}

def Top.body(k: N.Kept<H.Range>, n: Nat, l: L.Link, say: L.Body -> Ro.Say<L.Body>) -> Act():
  match k:
    case N.Kept{h, at}: Top.say(L.Link.says([say(L.Body{at, n})], L.Link.next(l, Nil{})), h)

# the last request gets its answer
def Top.input(k: N.Kept<H.Range>, n: Nat, l: L.Link) -> Act():
  match k:
    case N.Kept{h, at}: Top.send(At.main{}, L.Link.says([Ro.Say.begin{L.Body{at, n}}], l), h, H.Request.start{0n})

def Top.next(s: Top, a: H.Answer) -> Act():
  match s:
    case Top{at, +l, +h}:
      match at a:
        case At.input{} H.Answer.region{+r}: Top.input(N.Heap.add(~H.Range, h, r), Size.of(r), l)
        case At.main{} H.Answer.ok{}: Top.send(At.helper{}, l, h, H.Request.start{1n})
        case At.main{} H.Answer.lost{}: Top.clear(l, h)
        case At.helper{} H.Answer.ok{}: Top.say(l, h)
        case At.helper{} H.Answer.lost{}: Top.say(L.Link.died(l, L.Who.two{}), h)
        case At.begun{L.Who.two{}} H.Answer.ok{}: Top.one(l, h)
        case At.begun{L.Who.one{}} H.Answer.ok{}: Top.out(l, h)
        case At.woken{} H.Answer.ok{}: Top.say(l, h)
        case At.freed{last} H.Answer.ok{}: Top.last(last, l, h)
        case At.asked{} H.Answer.region{+r}: Top.body(N.Heap.add(~H.Range, h, r), Size.of(r), l, b => Ro.Say.response{b})
        case At.asked{} H.Answer.yield{}: H.Action.done{H.Answer.yield{}}
        case At.waits{} H.Answer.bit{True{}}: Top.take(L.Who.two{}, l, h)
        case At.waits{} H.Answer.bit{False{}}: Top.acts(L.Link.act(l, L.Who.one{}), h)
        case At.looks{} H.Answer.bit{True{}}: Top.take(L.Who.two{}, l, h)
        case At.looks{} H.Answer.bit{False{}}: Top.say(l, h)
        case At.takes{+w} a: Top.taken(w, a, L.Link.taken(l, w), h)
        case At.offers{+x} H.Answer.bit{yes}: Heard.told(x, L.Who.one{}, Top.places(yes, Heard.forks(x)), l, m => k => Top.look(m, k))
        case At.left{} H.Answer.ok{}: Top.say(l, h)
        case At.closed{L.Who.one{}} H.Answer.ok{}: Top.close_two(l, h)
        case At.closed{L.Who.two{}} H.Answer.ok{}: Top.clear(l, h)
        case At.cleared{} H.Answer.ok{}: Top.send(At.replays{}, l, h, H.Request.restore{0n})
        case At.replays{} a: H.Action.done{a}
        case _ _: Top.bad()

# cap: about the most bytes that go to a role at once. slots: how many calls and blocks the helper has room for
def Top.start(cap: Nat, slots: U32) -> Act():
  Top.send(At.input{}, L.Link.new(True{}, cap, slots), N.Heap{L.Supply.new(), Tr.Tree.none{}}, H.Request.initial{})
