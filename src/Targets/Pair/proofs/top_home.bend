# Only the user is outside
# ========================
#
# Homed (Home of link/homes.bend) is kept by a take, by the message and by the next row of the user. It needs nothing of the roles, so F of the coordinator has it beside the state.

import Base
import ../../../Shared/tree.bend as Tr
import ../../../Shared/proofs/kit.bend as K
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../../shared/reach.bend as R
import ../Model/host.bend as H
import ../instances.bend as I
import ../role.bend as Ro
import ../read.bend as Rd
import ../link.bend as L
import ../nest.bend as N
import ./top_text.bend as X
import ./top_facts.bend as Fa
import ./top_goes.bend as Go
import ./top_take.bend as Tk
import ./link/inv.bend as In
import ./link/every.bend as Ev
import ./link/solo.bend as So0
import ./link/goes.bend as G
import ./link/falls.bend as F0
import ./link/marks_step.bend as Ms
import ./link/homes.bend as Ho
import ./link/homes_step.bend as Hs
import ./link/homes_row.bend as Hr

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def Homes(+l: L.Link) -> Data:
  Ho.Home(L.Who.one{}, l)

def Homed(+x: X.P()) -> Data:
  Homes(Fa.link(x))

def Role(+w: L.Who) -> Data:
  So(Bool.not(L.Who.is_same(w, L.Who.out{})))

# what a pulse leaves
def Left(m: Tk.Pulses()) -> Data:
  match m:
    case Some{H.Pulse.reply{+y, _}}: Homed(y)
    case Some{H.Pulse.end{_, _}}: Unit
    case None{}: Unit

def with(+x: X.P(), +l: L.Link, h: Homes(l)) -> Homed(N.Both.with_link(~I.X, ~I.X, x, l)):
  %Equal.sym(L.Link, Fa.link(N.Both.with_link(~I.X, ~I.X, x, l)), l, Go.link.with(x, l)) : Homes(_)
  h

# A take
# ------

def next(+y: X.P()) -> Tk.Pulses():
  Some{H.Pulse.reply{y, Nil{}}}

def died(+l: L.Link, +w: L.Who, +r: Role(w), h: Homes(l)) -> Homes(L.Link.died(l, w)):
  Ho.by_role(w, L.Link.died(l, w), L.Who.one{}, {==}, Hs.died(w, l, Ho.by_role(L.Who.one{}, l, w, r, h)))

def ended(over: Bool, +x: X.P(), +w: L.Who, +r: Role(w), +o: Oc.Outcome, h: Homed(x)) -> Left(N.Both.end.if(~I.X, ~I.X, over, x, w, o, y => next(y))):
  match over:
    case True{}: Unit{}
    case False{}: with(x, L.Link.died(Fa.link(x), w), died(Fa.link(x), w, r, h))

def over(+x: X.P(), +w: L.Who, +r: Role(w), +o: Oc.Outcome, h: Homed(x)) -> Left(N.Both.end(~I.X, ~I.X, x, w, o, y => next(y))):
  ended(N.Both.is_main(~I.X, ~I.X, x, w) || N.Outcome.is_short(o), x, w, r, o, h)

def by(x: X.P(), w: L.Who, +l: L.Link, +h: N.Heap<T.Bytes()>, +es: List<&2, Ro.Entry>) -> {Fa.link(N.Both.told_by(~I.X, ~I.X, x, w, l, h, es)) == l : L.Link}:
  match x w:
    case N.Both{_, _, _, _, _, _, _} L.Who.one{}: {==}
    case N.Both{_, _, _, _, _, _, _} L.Who.two{}: {==}
    case N.Both{_, _, _, _, _, _, _} L.Who.out{}: {==}

def said(+l: L.Link, +w: L.Who, +r: Role(w), +ps: List<&2, L.Part>, +ns: List<&2, Ro.Note>, +last: Ro.Last, +q: Maybe<&2, L.Body>, h: Homes(l)) -> Homes(L.Link.told(l, w, ps, ns, last, q)):
  Ho.by_role(w, L.Link.told(l, w, ps, ns, last, q), L.Who.one{}, {==}, Ho.told(w, l, ps, ns, last, q, Ho.by_role(L.Who.one{}, l, w, r, h)))

def told.parts(p: N.Parts<T.Bytes()>, +x: X.P(), +w: L.Who, +r: Role(w), +es: List<&2, Ro.Entry>, +ns: List<&2, Ro.Note>, +last: Ro.Last, +q: Maybe<&2, L.Body>, h: Homed(x)) -> Homed(N.Parts.told(~I.X, ~I.X, p, x, w, es, ns, last, q)):
  match p:
    case N.Parts{+hp, +ps}:
      +l = {L.Link.told(Fa.link(x), w, ps, ns, last, q) : L.Link}
      %Equal.sym(L.Link, Fa.link(N.Both.told_by(~I.X, ~I.X, x, w, l, hp, es)), l, by(x, w, l, hp, es)) : Homes(_)
      said(Fa.link(x), w, r, ps, ns, last, q, h)

def told.asked(k: N.Asked<T.Bytes()>, +y: I.X, +x: X.P(), +w: L.Who, +r: Role(w), +es: List<&2, Ro.Entry>, +ns: List<&2, Ro.Note>, +last: Ro.Last, h: Homed(x)) -> Homed(N.Asked.told(~I.X, ~I.X, ~I.X, ~I.read, k, y, x, w, es, ns, last)):
  match k:
    case N.Asked{+hp, +q}: told.parts(N.Parts.name(~T.Bytes(), ~I.X, ~I.read, ~Nil{}, es, y, N.Parts{hp, Nil{}}), x, w, r, es, ns, last, q, h)

def told(t: Ro.Tell, +y: I.X, +x: X.P(), +w: L.Who, +r: Role(w), h: Homed(x)) -> Homed(N.Both.told(~I.X, ~I.X, ~I.X, ~I.read, t, y, x, w)):
  match t:
    case Ro.Tell{+es, +ns, +last}: told.asked(N.Last.name(~T.Bytes(), ~I.X, ~I.read, ~Nil{}, last, y, N.Both.heap(~I.X, ~I.X, x)), y, x, w, r, es, ns, last, h)

def heard(t: Maybe<&2, Ro.Tell>, +y: I.X, +x: X.P(), +w: L.Who, +r: Role(w), h: Homed(x)) -> Left(N.Tell.heard(~I.X, ~I.X, ~I.X, ~I.read, t, y, x, w, z => next(z))):
  match t:
    case Some{+m}: told(m, y, x, w, r, h)
    case None{}: Unit{}

def taken(p: Maybe<&2, H.Pulse<I.X>>, put: I.X -> X.P(), +w: L.Who, +r: Role(w), h: @+y: I.X -> Homed(put(y))) -> Left(N.Both.taken(~I.X, ~I.X, ~I.X, ~I.read, p, put, w, z => next(z))):
  match p:
    case None{}: Unit{}
    case Some{H.Pulse.reply{+y, +bs}}: heard(Rd.Tell.read(bs), y, put(y), w, r, h(y))
    case Some{H.Pulse.end{+y, +o}}: over(put(y), w, r, o, h(y))

def Did(a: L.Act, +x: X.P(), +live: H.Live) -> Tk.Pulses():
  N.Both.act(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, a, x, 0n, live, False{}, y => next(y))

def act.one(x: X.P(), +live: H.Live, h: Homed(x)) -> Left(Did(L.Act.take{L.Who.one{}}, x, live)):
  match x h:
    case N.Both{+a, +b, +l, +hh, N.Held{+la, +ra}, N.Held{+lb, +rb}, +cs} +h1:
      taken(I.step(N.Live.of(live, Nil{}), False{}, a, ra), y => N.Both{y, b, L.Link.taken(l, L.Who.one{}), hh, N.Held{la, Nil{}}, N.Held{lb, rb}, cs}, L.Who.one{}, {==}, +y => Ho.taken(L.Who.one{}, l, L.Who.one{}, h1))

def act.two(x: X.P(), +live: H.Live, h: Homed(x)) -> Left(Did(L.Act.take{L.Who.two{}}, x, live)):
  match x h:
    case N.Both{+a, +b, +l, +hh, +xa, N.Held{+lb, +rb}, +cs} +h1:
      taken(I.step(N.Live.of(live, Nil{}), False{}, b, rb), y => N.Both{a, y, L.Link.taken(l, L.Who.two{}), hh, xa, N.Held{lb, Nil{}}, cs}, L.Who.two{}, {==}, +y => Ho.taken(L.Who.one{}, l, L.Who.two{}, h1))

def act.out(x: X.P(), +live: H.Live, h: Homed(x)) -> Left(Did(L.Act.take{L.Who.out{}}, x, live)):
  match x h:
    case N.Both{+a, +b, +l, +hh, +xa, N.Held{+lb, +rb}, +cs} +h1:
      taken(I.step(N.Live.of(live, Nil{}), False{}, b, rb), y => N.Both{a, y, L.Link.taken(l, L.Who.two{}), hh, xa, N.Held{lb, Nil{}}, cs}, L.Who.two{}, {==}, +y => Ho.taken(L.Who.one{}, l, L.Who.two{}, h1))

def act.wake(x: X.P(), +c: U32, +live: H.Live, h: Homed(x)) -> Left(Did(L.Act.wake{c}, x, live)):
  match x h:
    case N.Both{_, _, +l, _, _, _, _} h1: Hs.wake(L.Who.one{}, l, c, h1)

def act.idle(x: X.P(), +live: H.Live, h: Homed(x)) -> Left(Did(L.Act.idle{}, x, live)):
  match x h:
    case N.Both{_, _, _, _, _, _, _} h1: h1

def act(a: L.Act, +x: X.P(), +live: H.Live, h: Homed(x)) -> Left(Did(a, x, live)):
  match a:
    case L.Act.take{L.Who.one{}}: act.one(x, live, h)
    case L.Act.take{L.Who.two{}}: act.two(x, live, h)
    case L.Act.take{L.Who.out{}}: act.out(x, live, h)
    case L.Act.wake{+c}: act.wake(x, c, live, h)
    case L.Act.idle{}: act.idle(x, live, h)

def acting(y: L.Acting, +x: X.P(), +live: H.Live, h: Homes(Ms.Acting.link(y))) ->
  Left(N.Both.acting(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, y, x, 0n, live, False{}, z => next(z))):
  match y h:
    case L.Acting{+l, +a} h1: act(a, N.Both.with_link(~I.X, ~I.X, x, l), live, with(x, l, h1))

# LAW: a take
def take(+x: X.P(), +w: L.Who, is_lost: Bool, h: Homed(x)) -> Left(Fa.take(x, w, is_lost)):
  match w is_lost:
    case L.Who.one{} True{}: ended(N.Both.is_main(~I.X, ~I.X, x, L.Who.one{}) || False{}, x, L.Who.one{}, {==}, Oc.Outcome.no_result{}, h)
    case L.Who.two{} True{}: ended(N.Both.is_main(~I.X, ~I.X, x, L.Who.two{}) || False{}, x, L.Who.two{}, {==}, Oc.Outcome.no_result{}, h)
    case L.Who.one{} False{}: acting(L.Link.act(Fa.link(x), L.Who.one{}), x, Fa.live(L.Who.one{}), Hs.act(L.Who.one{}, Fa.link(x), L.Who.one{}, h))
    case L.Who.two{} False{}: acting(L.Link.act(Fa.link(x), L.Who.two{}), x, Fa.live(L.Who.two{}), Hs.act(L.Who.one{}, Fa.link(x), L.Who.two{}, h))
    case L.Who.out{} True{}: acting(L.Link.act(Fa.link(x), L.Who.out{}), x, Fa.live(L.Who.out{}), Hs.act(L.Who.one{}, Fa.link(x), L.Who.out{}, h))
    case L.Who.out{} False{}: acting(L.Link.act(Fa.link(x), L.Who.out{}), x, Fa.live(L.Who.out{}), Hs.act(L.Who.one{}, Fa.link(x), L.Who.out{}, h))

# The message
# -----------

def launch.is(x: L.Launch) -> {Hr.Launch.link(x) == G.Launch.link(x) : L.Link}:
  match x:
    case L.Launch{_, _}: {==}

def launch(+l: L.Link, +w: L.Who, +r: Role(w), h: Homes(l)) -> Homes(G.Launch.link(L.Link.launch(l, w))):
  %launch.is(L.Link.launch(l, w)) : Homes(_)
  Ho.by_role(w, Hr.Launch.link(L.Link.launch(l, w)), L.Who.one{}, {==}, Hr.launch(w, l, Ho.by_role(L.Who.one{}, l, w, r, h)))

# LAW: the pair started its roles
def started(+x: X.P(), h: Homed(x)) -> Homed(Fa.started(x)):
  +l = {Fa.link(x) : L.Link}
  +m = {G.Launch.link(L.Link.launch(L.Link.clean(l), L.Who.two{})) : L.Link}
  %Equal.sym(L.Link, Fa.link(Fa.started(x)), Go.after(l), Go.link.started(x)) : Homes(_)
  launch(m, L.Who.one{}, {==}, launch(L.Link.clean(l), L.Who.two{}, {==}, Hs.clean(L.Who.one{}, l, h)))

def picked(c: Bool, +y: X.P(), -bs: T.Bytes(), h: Homed(y)) -> Left(Some{Bool.pick(H.Pulse<X.P()>, c, H.Pulse.end{y, Oc.Outcome.out_of_memory{}}, H.Pulse.reply{y, bs})}):
  match c:
    case True{}: Unit{}
    case False{}: h

def out(o: L.Out, x: X.P(), h: Homes(Hr.Out.link(o))) -> Left(N.Out.pulse(~I.X, ~I.X, o, x)):
  match o x h:
    case L.Out{+l, +w} N.Both{+a, +b, _, +hh, +xa, +xb, +cs} h1:
      +k = {N.Heap.free(~T.Bytes(), L.Link.gone(l), hh) : N.Heap<T.Bytes()>}
      picked(L.Link.is_full(l) || N.Heap.is_full(T.Bytes(), k), N.Both{a, b, L.Link.with_gone(l, Nil{}), k, xa, xb, cs}, Ro.Tell.bytes(w), Ho.same(L.Who.one{}, l, L.Link.with_gone(l, Nil{}), h1, Ho.gone.same(l, Nil{})))

# LAW: the message of the pair
def say(+x: X.P(), +is_last: Bool, h: Homed(x)) -> Left(N.Both.say(~I.X, ~I.X, x, Nil{}, is_last)):
  +z = {Fa.link(Fa.started(x)) : L.Link}
  out(L.Link.out_of(z, is_last), Fa.started(x), Hr.out_of(L.Who.one{}, z, is_last, started(x, h)))

# The next row
# ------------

def Quiet(s: N.Says<T.Bytes()>) -> Data:
  match s:
    case N.Says{_, ss}: F0.NoSubmits(ss)

def twos(n: Nat) -> Ho.NoOut(Fa.twos(n)):
  match n:
    case 0n: Unit{}
    case 1n+(+m): ({==}, twos(m))

def rowed(s: N.Says<T.Bytes()>, x: X.P(), +n: Nat, +cs: List<&2, N.Choice>, q: Quiet(s), h: Homed(x)) -> Homed(N.Row.heard(~I.X, ~I.X, s, x, Fa.twos(n), cs)):
  match s x q h:
    case N.Says{_, +ss} N.Both{_, _, +l, _, _, _, _} q1 h1: Ho.says(ss, L.Who.one{}, L.Link.next(l, Fa.twos(n)), Ho.next(L.Who.one{}, l, Fa.twos(n), h1, twos(n)), q1)

def one.response(k: N.Kept<T.Bytes()>, +n: Nat) -> Quiet(N.Says.name(~T.Bytes(), ~Ro.size, Nil{}, N.Says.body(T.Bytes(), k, n, Nil{}, b => Ro.Say.response{b}))):
  match k:
    case N.Kept{_, _}: ({==}, Unit{})

def one.begin(k: N.Kept<T.Bytes()>, +n: Nat) -> Quiet(N.Says.name(~T.Bytes(), ~Ro.size, Nil{}, N.Says.body(T.Bytes(), k, n, Nil{}, b => Ro.Say.begin{b}))):
  match k:
    case N.Kept{_, _}: ({==}, Unit{})

# LAW
def heard.none(+x: X.P(), +n: Nat, +cs: List<&2, N.Choice>, h: Homed(x)) -> Homed(Fa.heard(x, Nil{}, n, cs)):
  rowed(N.Says.name(~T.Bytes(), ~Ro.size, Nil{}, N.Says{N.Both.heap(~I.X, ~I.X, x), Nil{}}), x, n, cs, Unit{}, h)

# LAW
def heard.response(+x: X.P(), +r: T.Bytes(), +n: Nat, +cs: List<&2, N.Choice>, h: Homed(x)) -> Homed(Fa.heard(x, [Ro.Say.response{r}], n, cs)):
  rowed(N.Says.name(~T.Bytes(), ~Ro.size, [Ro.Say.response{r}], N.Says{N.Both.heap(~I.X, ~I.X, x), Nil{}}), x, n, cs, one.response(N.Heap.add(~T.Bytes(), N.Both.heap(~I.X, ~I.X, x), r), Ro.size(r)), h)

# LAW
def heard.begin(+x: X.P(), +r: T.Bytes(), +n: Nat, +cs: List<&2, N.Choice>, h: Homed(x)) -> Homed(Fa.heard(x, [Ro.Say.begin{r}], n, cs)):
  rowed(N.Says.name(~T.Bytes(), ~Ro.size, [Ro.Say.begin{r}], N.Says{N.Both.heap(~I.X, ~I.X, x), Nil{}}), x, n, cs, one.begin(N.Heap.add(~T.Bytes(), N.Both.heap(~I.X, ~I.X, x), r), Ro.size(r)), h)

def nothing(-u: Unit) -> Data:
  Unit

def no.goal(-u: Unit, +k: U32) -> Data:
  So(Bool.not(In.there(L.Call, Tr.Tree.get(~L.Call, Tr.Tree.none{}, k), So0.far)))

def no.each(+u: Unit, +h: nothing(u), +k: U32) -> no.goal(u, k):
  {==}

# LAW: the first link
def new(+main: Bool, +cap: Nat, +slots: U32) -> Homes(L.Link.new(main, cap, slots)):
  ({==}, (Ev.in(~Unit, ~nothing, ~no.goal, ~no.each, Unit{}, Unit{}), ({==}, ({==}, ({==}, Unit{})))))
