# What the link owes to the coordinator, for right roles
# ======================================================
#
# The laws of the link (link/) prove Facts. main.bend does not reach this file yet.

import Base
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../../shared/reach.bend as R
import ../Model/host.bend as H
import ../instances.bend as I
import ../role.bend as Ro
import ../read.bend as Rd
import ../link.bend as L
import ../nest.bend as N
import ../steps.bend as St
import ../top.bend as To
import ../../../Shared/tree.bend as Tr
import ./top_text.bend as X
import ./top_heap.bend as He

# the bodies in a row are in the heap
def Body.is_there(b: L.Body, h: N.Heap<T.Bytes()>) -> Type:
  match b:
    case L.Body{+n, +size}: Sigma<T.Bytes(), bs => {N.Heap.get(~T.Bytes(), h, n) == Some{bs} : Maybe<&2, T.Bytes()>} & {Ro.size(bs) == size : Nat}>

def Slices.are_there(ss: List<&2, Ro.Slice<L.Body>>, +h: N.Heap<T.Bytes()>) -> Type:
  match ss:
    case Nil{}: Unit
    case Con{Ro.Slice{_, _, b}, rest}: Body.is_there(b, h) & Slices.are_there(rest, h)

def Say.is_there(s: Ro.Say<L.Body>, h: N.Heap<T.Bytes()>) -> Type:
  match s:
    case Ro.Say.begin{b}: Body.is_there(b, h)
    case Ro.Say.response{b}: Body.is_there(b, h)
    case Ro.Say.submit{_, Ro.Handle{_, ss}}: Slices.are_there(ss, h)
    case Ro.Say.value{_, Ro.Handle{_, ss}}: Slices.are_there(ss, h)
    case _: Unit

def Says.are_there(ss: List<&2, Ro.Say<L.Body>>, +h: N.Heap<T.Bytes()>) -> Type:
  match ss:
    case Nil{}: Unit
    case Con{s, rest}: Say.is_there(s, h) & Says.are_there(rest, h)

def Launch.is_there(x: L.Launch, h: N.Heap<T.Bytes()>) -> Type:
  match x:
    case L.Launch{_, Some{ss}}: Says.are_there(ss, h)
    case L.Launch{_, None{}}: Unit

# the memory of the role has each spot of its message, and no spot is empty
def Spot.is_there(x: I.X, s: Ro.Spot) -> Type:
  match s:
    case Ro.Spot{+a, +n}: {Nat.is_lt(0n, n) == True{} : Bool} & Sigma<T.Bytes(), bs => {I.read(x, a, n) == Some{bs} : Maybe<&2, T.Bytes()>} & {Ro.size(bs) == n : Nat}>

def Entries.are_there(+x: I.X, es: List<&2, Ro.Entry>) -> Type:
  match es:
    case Nil{}: Unit
    case Con{Ro.Entry.block{s, _, _}, rest}: Spot.is_there(x, s) & Entries.are_there(x, rest)
    case Con{Ro.Entry.retire{_}, rest}: Entries.are_there(x, rest)

# a request can be empty
def Last.is_there(x: I.X, l: Ro.Last) -> Type:
  match l:
    case Ro.Last.ask{Ro.Spot{+a, +n}}: Sigma<T.Bytes(), bs => {I.read(x, a, n) == Some{bs} : Maybe<&2, T.Bytes()>} & {Ro.size(bs) == n : Nat}>
    case _: Unit

def Tell.is_there(+x: I.X, t: Ro.Tell) -> Type:
  match t:
    case Ro.Tell{es, _, last}: Entries.are_there(x, es) & Last.is_there(x, last)

# main offers no part of another call
def Notes.are_own(w: L.Who, ns: List<&2, Ro.Note>) -> Type:
  match w ns:
    case L.Who.one{} Con{Ro.Note.fork{Some{_}, _, _}, _}: Empty
    case L.Who.one{} Con{_, rest}: Notes.are_own(L.Who.one{}, rest)
    case _ _: Unit

def Tell.is_own(w: L.Who, t: Ro.Tell) -> Type:
  match t:
    case Ro.Tell{_, ns, _}: Notes.are_own(w, ns)

def Outcome.is_fair(o: Oc.Outcome) -> Type:
  match o:
    case Oc.Outcome.unsupported{}: Empty
    case Oc.Outcome.yield{_}: Empty
    case _: Unit

def Pulse.is_fair(+w: L.Who, m: Maybe<&2, H.Pulse<I.X>>) -> Type:
  match m:
    case None{}: Empty
    case Some{H.Pulse.reply{+y, bs}}: Sigma<Ro.Tell, t => {bs == Ro.Tell.bytes(t) : T.Bytes()} & Tell.is_there(y, t) & Tell.is_own(w, t)>
    case Some{H.Pulse.end{_, o}}: Outcome.is_fair(o)

# no machine lends memory, so nothing is protected
def live(w: L.Who) -> H.Live:
  H.Live{To.Who.slot(w), Tr.Tree.none{}, Tr.Tree.none{}}

# the step of w that runs now
def step(x: X.P(), w: L.Who) -> Maybe<&2, H.Pulse<I.X>>:
  match x w:
    case N.Both{a, _, _, _, N.Held{_, row}, _, _} L.Who.one{}: I.step(live(L.Who.one{}), False{}, a, row)
    case N.Both{_, b, _, _, _, N.Held{_, row}, _} _: I.step(live(L.Who.two{}), False{}, b, row)

def link(x: X.P()) -> L.Link:
  N.Both.link(~I.X, ~I.X, x)

# x takes in what w can give now, and starts nothing
def take(+x: X.P(), +w: L.Who, is_lost: Bool) -> Maybe<&2, H.Pulse<X.P()>>:
  N.Both.take(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)),
    ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, N.Take{w, live(w), False{}, is_lost}, 0n, x, y => Some{H.Pulse.reply{y, Nil{}}})

def Took.keeps(F: X.P() -> Type, m: Maybe<&2, H.Pulse<X.P()>>) -> Type:
  match m:
    case Some{H.Pulse.reply{x, _}}: F(x)
    case Some{H.Pulse.end{_, _}}: Unit
    case None{}: Empty

def twos(n: Nat) -> List<&2, L.Who>:
  match n:
    case 0n: Nil{}
    case 1n+m: Con{L.Who.two{}, twos(m)}

def heard(+x: X.P(), row: List<&2, Ro.Say<T.Bytes()>>, places: Nat, rest: List<&2, N.Choice>) -> X.P():
  N.Row.heard(~I.X, ~I.X, N.Says.name(~T.Bytes(), ~Ro.size, row, N.Says{N.Both.heap(~I.X, ~I.X, x), Nil{}}), x, twos(places), rest)

def cleaned(+x: X.P()) -> X.P():
  N.Both.with_link(~I.X, ~I.X, x, L.Link.clean(link(x)))

# the pair after it started its roles
def started(+x: X.P()) -> X.P():
  N.Both.one(~I.X, ~I.X, N.Both.two(~I.X, ~I.X, cleaned(x)))

# main goes on: it runs, or a call wakes it that it waits for, and it runs when the pair y started its roles after that
def Act.goes_on(+y: X.P(), a: L.Acting) -> Type:
  match a:
    case L.Acting{_, L.Act.take{L.Who.one{}}}: Unit
    case L.Acting{+l, L.Act.wake{+c}}: {L.Side.runs(L.Link.side(link(started(N.Both.with_link(~I.X, ~I.X, y, L.Link.wake(l, c)))), L.Who.one{})) == True{} : Bool}
    case _: Empty

# what the pair says when nobody but the user is outside: a request, or that it goes on. It has no note, since only the user is outside, and never waits
def Told.goes_on(+y: X.P(), t: Maybe<&2, Ro.Tell>) -> Type:
  match t:
    case Some{Ro.Tell{_, Nil{}, Ro.Last.ask{Ro.Spot{+a, +n}}}}: Sigma<T.Bytes(), bs => {N.Both.read(~I.X, ~I.X, y, a, n) == Some{bs} : Maybe<&2, T.Bytes()>}>
    case Some{Ro.Tell{_, Nil{}, Ro.Last.go{}}}: Act.goes_on(y, L.Link.act(link(y), L.Who.one{}))
    case _: Empty

# the pair y goes on with the next response, or with an empty row. rs: the responses that are left
def Told.next(F: List<&2, T.Bytes()> -> X.P() -> Type, +y: X.P(), t: Maybe<&2, Ro.Tell>, rs: List<&2, T.Bytes()>) -> Type:
  match t rs:
    case Some{Ro.Tell{_, _, Ro.Last.ask{_}}} Con{+r, +rest}: @+n: Nat -> @+cs: List<&2, N.Choice> -> F(rest)(heard(y, [Ro.Say.response{r}], n, cs))
    case Some{Ro.Tell{_, _, Ro.Last.ask{_}}} Nil{}: Unit
    case Some{_} +same: @+n: Nat -> @+cs: List<&2, N.Choice> -> F(same)(heard(y, Nil{}, n, cs))
    case None{} _: Empty

def Out.gone(o: L.Out) -> L.Us():
  match o:
    case L.Out{l, _}: L.Link.gone(l)

# the bodies that nobody needs after the pair spoke
def gone(+x: X.P()) -> L.Us():
  Out.gone(L.Link.out_of(link(N.Both.one(~I.X, ~I.X, N.Both.two(~I.X, ~I.X, cleaned(x)))), False{}))

def Said.goes_on(F: List<&2, T.Bytes()> -> X.P() -> Type, rs: List<&2, T.Bytes()>, m: Maybe<&2, H.Pulse<X.P()>>) -> Type:
  match m:
    case Some{H.Pulse.reply{+y, +bs}}: Told.goes_on(y, Rd.Tell.read(bs)) & Told.next(F, y, Rd.Tell.read(bs), rs)
    case Some{H.Pulse.end{_, _}}: Unit
    case None{}: Empty

# a role that runs does not write where it may not
def Runs.fine(+x: X.P(), +w: L.Who) -> Data:
  {Bool.not(L.Side.runs(L.Link.side(link(x), w))) || Maybe.is_some(&2, H.Pulse<I.X>, step(x, w)) == True{} : Bool}

# no number is left for a call or a body
def is_full(+x: X.P()) -> Bool:
  L.Link.is_full(link(x)) || N.Heap.is_full(T.Bytes(), N.Both.heap(~I.X, ~I.X, x))

# F: what holds of the pair each time before it starts its roles, with the responses that are left. places: only the helper gets calls.
# A proof uses F(rs)(x) once: for a take or for the start
def Facts(-F: List<&2, T.Bytes()> -> X.P() -> Type) -> Type:
  # (1) the step of a role that runs is fair: its message has a meaning, and its spots can be read (D3, D4, D5). After the take F holds again
  (@+rs: List<&2, T.Bytes()> -> @+x: X.P() -> @+w: L.Who -> @+is_lost: Bool -> F(rs)(x) ->
    ({L.Side.runs(L.Link.side(link(x), w)) == True{} : Bool} -> Pulse.is_fair(w, step(x, w))) & Took.keeps(F(rs), take(x, w, is_lost))) &
  # (2) each body of a row that starts is in the heap (D5), the steps that start are fine, and the pair gives each body up once.
  # x is not full: else the coordinator starts nothing. (3) After the message the asked body is in the heap, or main goes on (D6), and F holds after the next row. is_last: no choice is left
  (@+rs: List<&2, T.Bytes()> -> @+x: X.P() -> {is_full(x) == False{} : Bool} -> F(rs)(x) ->
    Launch.is_there(L.Link.launch(link(cleaned(x)), L.Who.two{}), N.Both.heap(~I.X, ~I.X, x)) &
    Launch.is_there(L.Link.launch(link(N.Both.two(~I.X, ~I.X, cleaned(x))), L.Who.one{}), N.Both.heap(~I.X, ~I.X, x)) &
    Runs.fine(started(x), L.Who.one{}) & Runs.fine(started(x), L.Who.two{}) & He.Once(gone(x)) &
    (@+is_last: Bool -> Said.goes_on(F, rs, N.Both.say(~I.X, ~I.X, x, Nil{}, is_last))))

# the pair at its begin has F
def Begins(F: List<&2, T.Bytes()> -> X.P() -> Type, +a: I.X, +b: I.X, +i: T.Bytes(), +rs: List<&2, T.Bytes()>) -> Type:
  @+cs: List<&2, N.Choice> -> F(rs)(heard(N.Both.new(~I.X, ~I.X, a, b, True{}, Nil{}, St.cap(), St.slots()), [Ro.Say.begin{i}], 0n, cs))
