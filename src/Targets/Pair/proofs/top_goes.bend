# The pair goes on when only the user is outside
# ==============================================
#
# Told.goes_on and Act.goes_on, word for word as top_facts.bend asks for them (8f6cce31), from the facts of the link: link/solo_goes.bend. When that top_facts.bend
# is here, the two defs below go.

import Base
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../Model/host.bend as H
import ../instances.bend as I
import ../role.bend as Ro
import ../read.bend as Rd
import ../link.bend as L
import ../nest.bend as N
import ./top_text.bend as X
import ./top_facts.bend as Fa
import ./link/message.bend as Me
import ./link/goes.bend as G
import ./link/solo.bend as So0
import ./link/solo_goes.bend as Sg

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# Statement
# ---------

# main goes on: it runs, or a call wakes it that it waits for, and it runs when the pair y started its roles after that
def Act.goes_on(+y: X.P(), a: L.Acting) -> Type:
  match a:
    case L.Acting{_, L.Act.take{L.Who.one{}}}: Unit
    case L.Acting{+l, L.Act.wake{+c}}: {L.Side.runs(L.Link.side(Fa.link(Fa.started(N.Both.with_link(~I.X, ~I.X, y, L.Link.wake(l, c)))), L.Who.one{})) == True{} : Bool}
    case _: Empty

# what the pair says when nobody but the user is outside: a request, or that it goes on. It has no note, since only the user is outside, and never waits
def Told.goes_on(+y: X.P(), t: Maybe<&2, Ro.Tell>) -> Type:
  match t:
    case Some{Ro.Tell{_, Nil{}, Ro.Last.ask{Ro.Spot{+a, +n}}}}: Sigma<T.Bytes(), bs => {N.Both.read(~I.X, ~I.X, y, a, n) == Some{bs} : Maybe<&2, T.Bytes()>}>
    case Some{Ro.Tell{_, Nil{}, Ro.Last.go{}}}: Act.goes_on(y, L.Link.act(Fa.link(y), L.Who.one{}))
    case _: Empty

# the asked body is in the heap when the bodies that nobody needs are gone
def Asks(o: L.Out, +h: N.Heap<T.Bytes()>) -> Type:
  match o:
    case L.Out{+l, Ro.Tell{_, _, Ro.Last.ask{Ro.Spot{+a, +n}}}}:
      Sigma<T.Bytes(), bs => {Ro.Bytes.exact(N.Heap.get(~T.Bytes(), N.Heap.free(~T.Bytes(), L.Link.gone(l), h), U32.from_nat(a)), n) == Some{bs} : Maybe<&2, T.Bytes()>}>
    case _:
      Unit

def Said(m: Maybe<&2, H.Pulse<X.P()>>) -> Type:
  match m:
    case Some{H.Pulse.reply{+y, +bs}}: Told.goes_on(y, Rd.Tell.read(bs))
    case Some{H.Pulse.end{_, _}}: Unit
    case None{}: Empty

# LAW: x: the pair before it starts its roles
def Said.law(+x: X.P(), +is_last: Bool) -> Type:
  So0.Solo(Fa.link(Fa.started(x))) -> So(L.Link.main(Fa.link(Fa.started(x)))) -> G.Alt<So(L.Side.runs(G.one(Fa.link(Fa.started(x))))), Sg.Ready(Fa.link(Fa.started(x)))> ->
    Asks(L.Link.out_of(Fa.link(Fa.started(x)), is_last), N.Both.heap(~I.X, ~I.X, Fa.started(x))) -> Said(N.Both.say(~I.X, ~I.X, x, Nil{}, is_last))

# The link of a pair
# ------------------

def link.with(y: X.P(), +l: L.Link) -> {Fa.link(N.Both.with_link(~I.X, ~I.X, y, l)) == l : L.Link}:
  match y:
    case N.Both{_, _, _, _, _, _, _}:
      {==}

def link.launched.two(x: L.Launch, y: X.P()) -> {Fa.link(N.Launch.two(~I.X, ~I.X, x, y)) == G.Launch.link(x) : L.Link}:
  match x y:
    case L.Launch{_, _} N.Both{_, _, _, _, _, _, _}:
      {==}

def link.launched.one(x: L.Launch, y: X.P()) -> {Fa.link(N.Launch.one(~I.X, ~I.X, x, y)) == G.Launch.link(x) : L.Link}:
  match x y:
    case L.Launch{_, _} N.Both{_, _, _, _, _, _, _}:
      {==}

def after(+l: L.Link) -> L.Link:
  G.Launch.link(L.Link.launch(G.Launch.link(L.Link.launch(L.Link.clean(l), L.Who.two{})), L.Who.one{}))

def link.two(+z: X.P()) -> {Fa.link(N.Both.two(~I.X, ~I.X, z)) == G.Launch.link(L.Link.launch(Fa.link(z), L.Who.two{})) : L.Link}:
  link.launched.two(L.Link.launch(Fa.link(z), L.Who.two{}), z)

def link.one(+z: X.P()) -> {Fa.link(N.Both.one(~I.X, ~I.X, z)) == G.Launch.link(L.Link.launch(Fa.link(z), L.Who.one{})) : L.Link}:
  link.launched.one(L.Link.launch(Fa.link(z), L.Who.one{}), z)

def link.started(+z: X.P()) -> {Fa.link(Fa.started(z)) == after(Fa.link(z)) : L.Link}:
  Equal.trans(L.Link, Fa.link(Fa.started(z)), G.Launch.link(L.Link.launch(Fa.link(N.Both.two(~I.X, ~I.X, Fa.cleaned(z))), L.Who.one{})), after(Fa.link(z)), link.one(N.Both.two(~I.X, ~I.X, Fa.cleaned(z))),
    Equal.cong(L.Link, L.Link, k => G.Launch.link(L.Link.launch(k, L.Who.one{})), Fa.link(N.Both.two(~I.X, ~I.X, Fa.cleaned(z))), G.Launch.link(L.Link.launch(L.Link.clean(Fa.link(z)), L.Who.two{})),
      Equal.trans(L.Link, Fa.link(N.Both.two(~I.X, ~I.X, Fa.cleaned(z))), G.Launch.link(L.Link.launch(Fa.link(Fa.cleaned(z)), L.Who.two{})), G.Launch.link(L.Link.launch(L.Link.clean(Fa.link(z)), L.Who.two{})), link.two(Fa.cleaned(z)),
        Equal.cong(L.Link, L.Link, k => G.Launch.link(L.Link.launch(k, L.Who.two{})), Fa.link(Fa.cleaned(z)), L.Link.clean(Fa.link(z)), link.with(z, L.Link.clean(Fa.link(z)))))))

def link.woken(+y: X.P(), +l: L.Link) -> {Fa.link(Fa.started(N.Both.with_link(~I.X, ~I.X, y, l))) == after(l) : L.Link}:
  Equal.trans(L.Link, Fa.link(Fa.started(N.Both.with_link(~I.X, ~I.X, y, l))), after(Fa.link(N.Both.with_link(~I.X, ~I.X, y, l))), after(l), link.started(N.Both.with_link(~I.X, ~I.X, y, l)),
    Equal.cong(L.Link, L.Link, k => after(k), Fa.link(N.Both.with_link(~I.X, ~I.X, y, l)), l, link.with(y, l)))

# The proof
# ---------

# LAW: Act.goes_on from what the link says
def acts(+y: X.P(), a: L.Acting, h: Sg.Goes.act(a)) -> Act.goes_on(y, a):
  match a:
    case L.Acting{_, L.Act.take{L.Who.one{}}}:
      Unit{}
    case L.Acting{+l, L.Act.wake{+c}}:
      %Equal.sym(L.Link, Fa.link(Fa.started(N.Both.with_link(~I.X, ~I.X, y, L.Link.wake(l, c)))), after(L.Link.wake(l, c)), link.woken(y, L.Link.wake(l, c))) : {L.Side.runs(L.Link.side(_, L.Who.one{})) == True{} : Bool}
      h
    case L.Acting{_, L.Act.take{L.Who.two{}}}:
      h
    case L.Acting{_, L.Act.take{L.Who.out{}}}:
      h
    case L.Acting{_, L.Act.idle{}}:
      h

def after.said(+l: L.Link, +a: I.X, +b: I.X, +h: N.Heap<T.Bytes()>, +xa: N.Held, +xb: N.Held, +cs: List<&2, N.Choice>) -> X.P():
  N.Both{a, b, L.Link.with_gone(l, Nil{}), N.Heap.free(~T.Bytes(), L.Link.gone(l), h), xa, xb, cs}

def Kept(o: L.Out, +a: I.X, +b: I.X, +h: N.Heap<T.Bytes()>, +xa: N.Held, +xb: N.Held, +cs: List<&2, N.Choice>) -> Type:
  match o:
    case L.Out{+l, +w}:
      Told.goes_on(after.said(l, a, b, h, xa, xb, cs), Some{w})

def told(o: L.Out, +a: I.X, +b: I.X, +h: N.Heap<T.Bytes()>, +xa: N.Held, +xb: N.Held, +cs: List<&2, N.Choice>, g: Sg.Goes(o), r: Asks(o, h)) -> Kept(o, a, b, h, xa, xb, cs):
  match o:
    case L.Out{_, Ro.Tell{_, Nil{}, Ro.Last.ask{Ro.Spot{_, _}}}}:
      r
    case L.Out{+l, Ro.Tell{_, Nil{}, Ro.Last.go{}}}:
      acts(N.Both{a, b, L.Link.with_gone(l, Nil{}), N.Heap.free(~T.Bytes(), L.Link.gone(l), h), xa, xb, cs}, L.Link.act(L.Link.with_gone(l, Nil{}), L.Who.one{}), g)
    case L.Out{_, Ro.Tell{_, Nil{}, Ro.Last.wait{_}}}:
      g
    case L.Out{_, Ro.Tell{_, Con{_, _}, _}}:
      g

def picked(c: Bool, +y: X.P(), +w: Ro.Tell, h: Told.goes_on(y, Some{w})) -> Said(Some{Bool.pick(H.Pulse<X.P()>, c, H.Pulse.end{y, Oc.Outcome.out_of_memory{}}, H.Pulse.reply{y, Ro.Tell.bytes(w)})}):
  match c:
    case True{}:
      Unit{}
    case False{}:
      %Equal.sym(Maybe<&2, Ro.Tell>, Rd.Tell.read(Ro.Tell.bytes(w)), Some{w}, Me.tell.back(w)) : Told.goes_on(y, _)
      h

def kept(o: L.Out, +a: I.X, +b: I.X, +h: N.Heap<T.Bytes()>, +xa: N.Held, +xb: N.Held, +cs: List<&2, N.Choice>, g: Kept(o, a, b, h, xa, xb, cs), -l0: L.Link) -> Said(N.Out.pulse(~I.X, ~I.X, o, N.Both{a, b, l0, h, xa, xb, cs})):
  match o:
    case L.Out{+l, +w}:
      picked(L.Link.is_full(l) || N.Heap.is_full(T.Bytes(), N.Heap.free(~T.Bytes(), L.Link.gone(l), h)), after.said(l, a, b, h, xa, xb, cs), w, g)

def pulse(+o: L.Out, x: X.P(), g: Sg.Goes(o), r: Asks(o, N.Both.heap(~I.X, ~I.X, x))) -> Said(N.Out.pulse(~I.X, ~I.X, o, x)):
  match x:
    case N.Both{+a, +b, +l0, +h, +xa, +xb, +cs}:
      kept(o, a, b, h, xa, xb, cs, told(o, a, b, h, xa, xb, cs, g, r), l0)

# LAW
def said(+x: X.P(), +is_last: Bool) -> Said.law(x, is_last):
  s => m => r => k => pulse(L.Link.out_of(Fa.link(Fa.started(x)), is_last), Fa.started(x), Sg.told(Fa.link(Fa.started(x)), is_last)(s)(m)(r), k)
