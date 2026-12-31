# Facts (2) of top_facts.bend, for F
# ==================================
#
# F has one use, and Facts (2) gives many things. So each of them is a test (sound, complete): when the test fails, F gives the fact, against the test. When all tests say yes, F is kept for
# what comes after the next row.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/shared.bend as Sd
import ../../shared/target.bend as T
import ../Model/host.bend as H
import ../instances.bend as I
import ../role.bend as Ro
import ../read.bend as Rd
import ../link.bend as L
import ../nest.bend as N
import ./top_text.bend as X
import ./top_heap.bend as He
import ./top_facts.bend as Fa
import ./top_goes.bend as Go
import ./top_test.bend as Te
import ./top_take.bend as Tk
import ./top_state.bend as S
import ./top_next.bend as Nx
import ./top_start.bend as Ta
import ./link/roles.bend as Rk

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def Bs() -> Data:
  List<&2, T.Bytes()>

def Heap() -> Data:
  N.Heap<T.Bytes()>

# The bodies of a row
# -------------------

def body(b: L.Body, h: Heap()) -> Bool:
  match b:
    case L.Body{n, size}: Te.reads(N.Heap.get(~T.Bytes(), h, n), size)

def body.sound(b: L.Body, +h: Heap(), e: So(body(b, h))) -> Fa.Body.is_there(b, h):
  match b e:
    case L.Body{+n, +size} e1: Te.reads.sound(N.Heap.get(~T.Bytes(), h, n), size, e1)

def body.complete(b: L.Body, +h: Heap(), e: Fa.Body.is_there(b, h)) -> So(body(b, h)):
  match b e:
    case L.Body{+n, +size} e1: Te.reads.complete(N.Heap.get(~T.Bytes(), h, n), size, e1)

def slices(ss: List<&2, Ro.Slice<L.Body>>, +h: Heap()) -> Bool:
  match ss:
    case Nil{}: True{}
    case Con{Ro.Slice{_, _, b}, rest}: body(b, h) && slices(rest, h)

def slices.sound(ss: List<&2, Ro.Slice<L.Body>>, +h: Heap(), +e: So(slices(ss, h))) -> Fa.Slices.are_there(ss, h):
  match ss e:
    case Nil{} _: Unit{}
    case Con{Ro.Slice{_, _, +b}, +rest} +e1: (body.sound(b, h, K.and.l(body(b, h), slices(rest, h), e1)), slices.sound(rest, h, K.and.r(body(b, h), slices(rest, h), e1)))

def slices.complete(ss: List<&2, Ro.Slice<L.Body>>, +h: Heap(), e: Fa.Slices.are_there(ss, h)) -> So(slices(ss, h)):
  match ss e:
    case Nil{} _: {==}
    case Con{Ro.Slice{_, _, +b}, +rest} Tuple{x, y}: K.and.i(body(b, h), slices(rest, h), body.complete(b, h, x), slices.complete(rest, h, y))

def say(s: Ro.Say<L.Body>, h: Heap()) -> Bool:
  match s:
    case Ro.Say.begin{b}: body(b, h)
    case Ro.Say.response{b}: body(b, h)
    case Ro.Say.submit{_, Ro.Handle{_, ss}}: slices(ss, h)
    case Ro.Say.value{_, Ro.Handle{_, ss}}: slices(ss, h)
    case _: True{}

def say.sound(s: Ro.Say<L.Body>, +h: Heap(), e: So(say(s, h))) -> Fa.Say.is_there(s, h):
  match s e:
    case Ro.Say.begin{+b} e1: body.sound(b, h, e1)
    case Ro.Say.response{+b} e1: body.sound(b, h, e1)
    case Ro.Say.submit{_, Ro.Handle{_, +ss}} e1: slices.sound(ss, h, e1)
    case Ro.Say.value{_, Ro.Handle{_, +ss}} e1: slices.sound(ss, h, e1)
    case Ro.Say.cancel{_} _: Unit{}
    case Ro.Say.local{_} _: Unit{}
    case Ro.Say.evict{_} _: Unit{}
    case Ro.Say.welcome{_} _: Unit{}

def say.complete(s: Ro.Say<L.Body>, +h: Heap(), e: Fa.Say.is_there(s, h)) -> So(say(s, h)):
  match s e:
    case Ro.Say.begin{+b} e1: body.complete(b, h, e1)
    case Ro.Say.response{+b} e1: body.complete(b, h, e1)
    case Ro.Say.submit{_, Ro.Handle{_, +ss}} e1: slices.complete(ss, h, e1)
    case Ro.Say.value{_, Ro.Handle{_, +ss}} e1: slices.complete(ss, h, e1)
    case Ro.Say.cancel{_} _: {==}
    case Ro.Say.local{_} _: {==}
    case Ro.Say.evict{_} _: {==}
    case Ro.Say.welcome{_} _: {==}

def says(ss: List<&2, Ro.Say<L.Body>>, +h: Heap()) -> Bool:
  match ss:
    case Nil{}: True{}
    case Con{s, rest}: say(s, h) && says(rest, h)

def says.sound(ss: List<&2, Ro.Say<L.Body>>, +h: Heap(), +e: So(says(ss, h))) -> Fa.Says.are_there(ss, h):
  match ss e:
    case Nil{} _: Unit{}
    case Con{+s, +rest} +e1: (say.sound(s, h, K.and.l(say(s, h), says(rest, h), e1)), says.sound(rest, h, K.and.r(say(s, h), says(rest, h), e1)))

def says.complete(ss: List<&2, Ro.Say<L.Body>>, +h: Heap(), e: Fa.Says.are_there(ss, h)) -> So(says(ss, h)):
  match ss e:
    case Nil{} _: {==}
    case Con{+s, +rest} Tuple{x, y}: K.and.i(say(s, h), says(rest, h), say.complete(s, h, x), says.complete(rest, h, y))

def launch(x: L.Launch, h: Heap()) -> Bool:
  match x:
    case L.Launch{_, Some{ss}}: says(ss, h)
    case L.Launch{_, None{}}: True{}

def launch.sound(x: L.Launch, +h: Heap(), e: So(launch(x, h))) -> Fa.Launch.is_there(x, h):
  match x e:
    case L.Launch{_, Some{+ss}} e1: says.sound(ss, h, e1)
    case L.Launch{_, None{}} _: Unit{}

def launch.complete(x: L.Launch, +h: Heap(), e: Fa.Launch.is_there(x, h)) -> So(launch(x, h)):
  match x e:
    case L.Launch{_, Some{+ss}} e1: says.complete(ss, h, e1)
    case L.Launch{_, None{}} _: {==}

# The bodies that go
# ------------------

def once(ns: L.Us()) -> Bool:
  match ns:
    case Nil{}: True{}
    case Con{+n, +rest}: Bool.not(He.In(rest, n)) && once(rest)

def not.false(b: Bool, h: So(Bool.not(b))) -> {b == False{} : Bool}:
  match b h:
    case False{} _: {==}
    case True{} no: K.ff({True{} == False{} : Bool}, no)

def once.sound(ns: L.Us(), +e: So(once(ns))) -> He.Once(ns):
  match ns e:
    case Nil{} _: Unit{}
    case Con{+n, +rest} +e1: (not.false(He.In(rest, n), K.and.l(Bool.not(He.In(rest, n)), once(rest), e1)), once.sound(rest, K.and.r(Bool.not(He.In(rest, n)), once(rest), e1)))

def once.complete(ns: L.Us(), e: He.Once(ns)) -> So(once(ns)):
  match ns e:
    case Nil{} _: {==}
    case Con{+n, +rest} Tuple{+a, b}: K.and.i(Bool.not(He.In(rest, n)), once(rest), (%Equal.sym(Bool, He.In(rest, n), False{}, a) : So(Bool.not(_)); {==}), once.complete(rest, b))

# The outside goes on
# -------------------

def act(+y: X.P(), a: L.Acting) -> Bool:
  match a:
    case L.Acting{_, L.Act.take{L.Who.one{}}}: True{}
    case L.Acting{+l, L.Act.wake{+c}}: L.Side.runs(L.Link.side(Fa.link(Fa.started(N.Both.with_link(~I.X, ~I.X, y, L.Link.wake(l, c)))), L.Who.one{}))
    case _: False{}

def act.sound(+y: X.P(), a: L.Acting, h: So(act(y, a))) -> Fa.Act.goes_on(y, a):
  match a h:
    case L.Acting{_, L.Act.take{L.Who.one{}}} _: Unit{}
    case L.Acting{_, L.Act.take{L.Who.two{}}} no: K.ff(Empty, no)
    case L.Acting{_, L.Act.take{L.Who.out{}}} no: K.ff(Empty, no)
    case L.Acting{+l, L.Act.wake{+c}} h1: h1
    case L.Acting{_, L.Act.idle{}} no: K.ff(Empty, no)

def act.complete(+y: X.P(), a: L.Acting, h: Fa.Act.goes_on(y, a)) -> So(act(y, a)):
  match a h:
    case L.Acting{_, L.Act.take{L.Who.one{}}} _: {==}
    case L.Acting{_, L.Act.take{L.Who.two{}}} no: Empty.absurd(So(False{}), no)
    case L.Acting{_, L.Act.take{L.Who.out{}}} no: Empty.absurd(So(False{}), no)
    case L.Acting{+l, L.Act.wake{+c}} h1: h1
    case L.Acting{_, L.Act.idle{}} no: Empty.absurd(So(False{}), no)

def Some.bytes(-m: Te.MB()) -> Type:
  Sigma<T.Bytes(), bs => {m == Some{bs} : Te.MB()}>

def some.sound(m: Te.MB(), h: So(Maybe.is_some(&2, T.Bytes(), m))) -> Some.bytes(m):
  match m h:
    case Some{+bs} _: (bs, {==})
    case None{} no: K.ff(Some.bytes(None{}), no)

def some.complete(+m: Te.MB(), h: Some.bytes(m)) -> So(Maybe.is_some(&2, T.Bytes(), m)):
  match h:
    case Tuple{+bs, +e}:
      %Equal.sym(Te.MB(), m, Some{bs}, e) : So(Maybe.is_some(&2, T.Bytes(), _))
      {==}

def told(+y: X.P(), t: Maybe<&2, Ro.Tell>) -> Bool:
  match t:
    case Some{Ro.Tell{_, Nil{}, Ro.Last.ask{Ro.Spot{+a, +n}}}}: Maybe.is_some(&2, T.Bytes(), N.Both.read(~I.X, ~I.X, y, a, n))
    case Some{Ro.Tell{_, Nil{}, Ro.Last.go{}}}: act(y, L.Link.act(Fa.link(y), L.Who.one{}))
    case _: False{}

def told.sound(+y: X.P(), t: Maybe<&2, Ro.Tell>, h: So(told(y, t))) -> Fa.Told.goes_on(y, t):
  match t h:
    case Some{Ro.Tell{_, Nil{}, Ro.Last.ask{Ro.Spot{+a, +n}}}} h1: some.sound(N.Both.read(~I.X, ~I.X, y, a, n), h1)
    case Some{Ro.Tell{_, Nil{}, Ro.Last.go{}}} h1: act.sound(y, L.Link.act(Fa.link(y), L.Who.one{}), h1)
    case Some{Ro.Tell{_, Nil{}, Ro.Last.wait{_}}} no: K.ff(Empty, no)
    case Some{Ro.Tell{_, Con{_, _}, _}} no: K.ff(Empty, no)
    case None{} no: K.ff(Empty, no)

def told.complete(+y: X.P(), t: Maybe<&2, Ro.Tell>, h: Fa.Told.goes_on(y, t)) -> So(told(y, t)):
  match t h:
    case Some{Ro.Tell{_, Nil{}, Ro.Last.ask{Ro.Spot{+a, +n}}}} h1: some.complete(N.Both.read(~I.X, ~I.X, y, a, n), h1)
    case Some{Ro.Tell{_, Nil{}, Ro.Last.go{}}} h1: act.complete(y, L.Link.act(Fa.link(y), L.Who.one{}), h1)
    case Some{Ro.Tell{_, Nil{}, Ro.Last.wait{_}}} no: Empty.absurd(So(False{}), no)
    case Some{Ro.Tell{_, Con{_, _}, _}} no: Empty.absurd(So(False{}), no)
    case None{} no: Empty.absurd(So(False{}), no)

def said(m: Tk.Pulses()) -> Bool:
  match m:
    case Some{H.Pulse.reply{+y, +bs}}: told(y, Rd.Tell.read(bs))
    case Some{H.Pulse.end{_, _}}: True{}
    case None{}: False{}

def said.sound(m: Tk.Pulses(), h: So(said(m))) -> Nx.Goes(m):
  match m h:
    case Some{H.Pulse.reply{+y, +bs}} h1: told.sound(y, Rd.Tell.read(bs), h1)
    case Some{H.Pulse.end{_, _}} _: Unit{}
    case None{} no: K.ff(Empty, no)

def said.complete(m: Tk.Pulses(), h: Nx.Goes(m)) -> So(said(m)):
  match m h:
    case Some{H.Pulse.reply{+y, +bs}} h1: told.complete(y, Rd.Tell.read(bs), h1)
    case Some{H.Pulse.end{_, _}} _: {==}
    case None{} no: Empty.absurd(So(False{}), no)
