# What a take leaves of a pair
# ============================
#
# LAW take: a pair that is known (Known of link/pair_step.bend) is known after it takes in a step of a role, or it ends. pair_step.bend says it of a pair that speaks after the take. The bytes
# that it says do not matter: here it says that it goes on, and Fa.take of top_facts.bend says nothing.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../shared/target.bend as T
import ../../shared/outcome.bend as Oc
import ../../shared/reach.bend as R
import ../Model/host.bend as H
import ../body.bend as B
import ../instances.bend as I
import ../role.bend as Ro
import ../read.bend as Rd
import ../link.bend as L
import ../nest.bend as N
import ./top_text.bend as X
import ./top_facts.bend as Fa
import ./link/pair_state.bend as Ps
import ./link/pair_law.bend as Pl
import ./link/pair_parts.bend as Pp
import ./link/pair_step.bend as St
import ./link/pair_talk.bend as Pt

def Parts() -> Type:
  St.Parts(~I.X, ~I.X, ~I.read, ~I.read)

def Pulses() -> Data:
  Maybe<&2, H.Pulse<X.P()>>

# The bytes do not matter
# -----------------------

def says(bs: T.Bytes()) -> X.P() -> Pulses():
  y => Some{H.Pulse.reply{y, bs}}

# what holds with the bytes bs holds with none
def ended(over: Bool, -P: X.P() -> Type, -bs: T.Bytes(), -x: X.P(), -w: L.Who, -o: Oc.Outcome, h: Fa.Took.keeps(P, N.Both.end.if(~I.X, ~I.X, over, x, w, o, says(bs)))) -> Fa.Took.keeps(P, N.Both.end.if(~I.X, ~I.X, over, x, w, o, says(Nil{}))):
  match over:
    case True{}: Unit{}
    case False{}: h

def heard(t: Maybe<&2, Ro.Tell>, -P: X.P() -> Type, -bs: T.Bytes(), -y: I.X, -x: X.P(), -w: L.Who, h: Fa.Took.keeps(P, N.Tell.heard(~I.X, ~I.X, ~I.X, ~I.read, t, y, x, w, says(bs)))) -> Fa.Took.keeps(P, N.Tell.heard(~I.X, ~I.X, ~I.X, ~I.read, t, y, x, w, says(Nil{}))):
  match t:
    case Some{_}: h
    case None{}: Unit{}

def taken(p: Maybe<&2, H.Pulse<I.X>>, -P: X.P() -> Type, +bs: T.Bytes(), put: I.X -> X.P(), +w: L.Who, h: Fa.Took.keeps(P, N.Both.taken(~I.X, ~I.X, ~I.X, ~I.read, p, put, w, says(bs)))) -> Fa.Took.keeps(P, N.Both.taken(~I.X, ~I.X, ~I.X, ~I.read, p, put, w, says(Nil{}))):
  match p:
    case None{}: h
    case Some{H.Pulse.reply{+y, +b1}}: heard(Rd.Tell.read(b1), P, bs, y, put(y), w, h)
    case Some{H.Pulse.end{+y, +o}}: ended(N.Both.is_main(~I.X, ~I.X, put(y), w) || N.Outcome.is_short(o), P, bs, put(y), w, o, h)

def act.one(x: X.P(), -P: X.P() -> Type, +bs: T.Bytes(), +live: H.Live, h: Fa.Took.keeps(P, N.Both.act(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, L.Act.take{L.Who.one{}}, x, 0n, live, False{}, says(bs)))) -> Fa.Took.keeps(P, N.Both.act(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, L.Act.take{L.Who.one{}}, x, 0n, live, False{}, says(Nil{}))):
  match x h:
    case N.Both{+a1, +b1, +l, +hh, N.Held{+la, +ra}, N.Held{+lb, +rb}, +cs} h1:
      taken(I.step(N.Live.of(live, Nil{}), False{}, a1, ra), P, bs, y => N.Both{y, b1, L.Link.taken(l, L.Who.one{}), hh, N.Held{la, Nil{}}, N.Held{lb, rb}, cs}, L.Who.one{}, h1)

def act.two(x: X.P(), -P: X.P() -> Type, +bs: T.Bytes(), +live: H.Live, h: Fa.Took.keeps(P, N.Both.act(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, L.Act.take{L.Who.two{}}, x, 0n, live, False{}, says(bs)))) -> Fa.Took.keeps(P, N.Both.act(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, L.Act.take{L.Who.two{}}, x, 0n, live, False{}, says(Nil{}))):
  match x h:
    case N.Both{+a1, +b1, +l, +hh, +xa, N.Held{+lb, +rb}, +cs} h1:
      taken(I.step(N.Live.of(live, Nil{}), False{}, b1, rb), P, bs, y => N.Both{a1, y, L.Link.taken(l, L.Who.two{}), hh, xa, N.Held{lb, Nil{}}, cs}, L.Who.two{}, h1)

def act.out(x: X.P(), -P: X.P() -> Type, +bs: T.Bytes(), +live: H.Live, h: Fa.Took.keeps(P, N.Both.act(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, L.Act.take{L.Who.out{}}, x, 0n, live, False{}, says(bs)))) -> Fa.Took.keeps(P, N.Both.act(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, L.Act.take{L.Who.out{}}, x, 0n, live, False{}, says(Nil{}))):
  match x h:
    case N.Both{+a1, +b1, +l, +hh, +xa, N.Held{+lb, +rb}, +cs} h1:
      taken(I.step(N.Live.of(live, Nil{}), False{}, b1, rb), P, bs, y => N.Both{a1, y, L.Link.taken(l, L.Who.two{}), hh, xa, N.Held{lb, Nil{}}, cs}, L.Who.two{}, h1)

def act.wake(x: X.P(), +c: U32, -P: X.P() -> Type, +bs: T.Bytes(), +live: H.Live, h: Fa.Took.keeps(P, N.Both.act(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, L.Act.wake{c}, x, 0n, live, False{}, says(bs)))) -> Fa.Took.keeps(P, N.Both.act(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, L.Act.wake{c}, x, 0n, live, False{}, says(Nil{}))):
  match x h:
    case N.Both{_, _, _, _, _, _, _} h1: h1

def act.idle(x: X.P(), -P: X.P() -> Type, +bs: T.Bytes(), +live: H.Live, h: Fa.Took.keeps(P, N.Both.act(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, L.Act.idle{}, x, 0n, live, False{}, says(bs)))) -> Fa.Took.keeps(P, N.Both.act(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, L.Act.idle{}, x, 0n, live, False{}, says(Nil{}))):
  match x h:
    case N.Both{_, _, _, _, _, _, _} h1: h1

def act(a: L.Act, x: X.P(), -P: X.P() -> Type, +bs: T.Bytes(), +live: H.Live, h: Fa.Took.keeps(P, N.Both.act(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, a, x, 0n, live, False{}, says(bs)))) -> Fa.Took.keeps(P, N.Both.act(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, a, x, 0n, live, False{}, says(Nil{}))):
  match a h:
    case L.Act.take{L.Who.one{}} h1: act.one(x, P, bs, live, h1)
    case L.Act.take{L.Who.two{}} h1: act.two(x, P, bs, live, h1)
    case L.Act.take{L.Who.out{}} h1: act.out(x, P, bs, live, h1)
    case L.Act.wake{+c} h1: act.wake(x, c, P, bs, live, h1)
    case L.Act.idle{} h1: act.idle(x, P, bs, live, h1)

def acting(y: L.Acting, +x: X.P(), -P: X.P() -> Type, +bs: T.Bytes(), +live: H.Live, h: Fa.Took.keeps(P, N.Both.acting(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, y, x, 0n, live, False{}, says(bs)))) -> Fa.Took.keeps(P, N.Both.acting(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, y, x, 0n, live, False{}, says(Nil{}))):
  match y h:
    case L.Acting{+l, +a} h1: act(a, N.Both.with_link(~I.X, ~I.X, x, l), P, bs, live, h1)

def take.with(w: L.Who, is_lost: Bool, +bs: T.Bytes(), +live: H.Live, +x: X.P()) -> Pulses():
  N.Both.take(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, N.Take{w, live, False{}, is_lost}, 0n, x, says(bs))

def none(w: L.Who, is_lost: Bool, -P: X.P() -> Type, +bs: T.Bytes(), +live: H.Live, +x: X.P(), h: Fa.Took.keeps(P, take.with(w, is_lost, bs, live, x))) -> Fa.Took.keeps(P, take.with(w, is_lost, Nil{}, live, x)):
  match w is_lost h:
    case L.Who.one{} True{} h1: ended(N.Both.is_main(~I.X, ~I.X, x, L.Who.one{}) || False{}, P, bs, x, L.Who.one{}, Oc.Outcome.no_result{}, h1)
    case L.Who.two{} True{} h1: ended(N.Both.is_main(~I.X, ~I.X, x, L.Who.two{}) || False{}, P, bs, x, L.Who.two{}, Oc.Outcome.no_result{}, h1)
    case L.Who.one{} False{} h1: acting(L.Link.act(Fa.link(x), L.Who.one{}), x, P, bs, live, h1)
    case L.Who.two{} False{} h1: acting(L.Link.act(Fa.link(x), L.Who.two{}), x, P, bs, live, h1)
    case L.Who.out{} True{} h1: acting(L.Link.act(Fa.link(x), L.Who.out{}), x, P, bs, live, h1)
    case L.Who.out{} False{} h1: acting(L.Link.act(Fa.link(x), L.Who.out{}), x, P, bs, live, h1)

# A message that says nothing new
# -------------------------------

def go() -> Ro.Tell:
  Ro.Tell{Nil{}, Nil{}, Ro.Last.go{}}

def Right(m: Pulses(), +r: Ro.Run, +ns: B.Names, +t: Ro.Talk, P: X.P() -> Type) -> Type:
  Ro.Pulse.is_right(~X.P(), ~N.Both.read(~I.X, ~I.X), m, r, True{}, Pl.free(), ns, t, y => _ => P(y))

def goes(+r: Ro.Run, +ns: B.Names, t: Ro.Talk, +y: X.P(), -P: X.P() -> Type, h: P(y)) -> Right(says(Ro.Tell.bytes(go()))(y), r, ns, t, P):
  match t:
    case Ro.Talk{_, +sent, +lent, _, _, _, _, _}: (go(), ({==}, ({==}, (Ro.Sent{sent, lent}, ({==}, h)))))

def left(-P: Type, -xs: List<&2, Ro.Spot>, h: Pt.Next(_ => P, xs)) -> P:
  (_, (a, _)) = h
  a

def back(m: Pulses(), +r: Ro.Run, +ns: B.Names, +t: Ro.Talk, -P: X.P() -> Type, h: Right(m, r, ns, t, P)) -> Fa.Took.keeps(P, m):
  match m h:
    case None{} no: no
    case Some{H.Pulse.end{_, _}} _: Unit{}
    case Some{H.Pulse.reply{+y, _}} Tuple{+w, Tuple{_, Tuple{_, z}}}:
      left(P(y), N.Entries.lend(Pp.entries(w), Ro.Talk.lent(t)), Pt.message(~X.P(), ~N.Both.read(~I.X, ~I.X), r, True{}, ns, w, y, t, _ => P(y), z))

# The law
# -------

# the pair is main, and no role must come to its end in time
def env(+r: Ro.Run, +ns: B.Names, +cap: Nat) -> Pp.Env:
  Pp.Env{r, True{}, ns, Pl.free.all(cap)}

# known, for n steps of each role. cs: the choices, which nothing here uses
def Known(+n: Nat, +r: Ro.Run, +ns: B.Names, +cap: Nat, +cs: List<&2, N.Choice>, +t: Ro.Talk, x: X.P()) -> Type:
  St.Known(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, 1n+n, n, None{}, cs, env(r, ns, cap), t, x)

# no count of the steps begins
def Same(-tq: Maybe<&2, Nat>, -m: L.Link) -> Data:
  {tq == None{} : Maybe<&2, Nat>}

def went.act(y: L.Acting, -tq: Maybe<&2, Nat>, -m: L.Link, h: St.Went.act(y, None{}, tq, m)) -> Same(tq, m):
  match y h:
    case L.Acting{_, L.Act.take{L.Who.one{}}} e: Equal.sym(Maybe<&2, Nat>, None{}, tq, e)
    case L.Acting{_, L.Act.take{L.Who.two{}}} Tuple{e, _}: Equal.sym(Maybe<&2, Nat>, None{}, tq, e)
    case L.Acting{_, L.Act.take{L.Who.out{}}} no: Empty.absurd(Same(tq, m), no)
    case L.Acting{_, L.Act.wake{_}} Tuple{e, _}: Equal.sym(Maybe<&2, Nat>, None{}, tq, e)
    case L.Acting{_, L.Act.idle{}} Tuple{e, _}: Equal.sym(Maybe<&2, Nat>, None{}, tq, e)

def went(w: L.Who, is_lost: Bool, +live: H.Live, +l: L.Link, -tq: Maybe<&2, Nat>, -m: L.Link, h: St.Went.take(N.Take{w, live, False{}, is_lost}, l, None{}, tq, m)) -> Same(tq, m):
  match w is_lost h:
    case L.Who.one{} True{} e: Equal.sym(Maybe<&2, Nat>, None{}, tq, e)
    case L.Who.two{} True{} e: Equal.sym(Maybe<&2, Nat>, None{}, tq, e)
    case L.Who.one{} False{} g: went.act(L.Link.act(l, L.Who.one{}), tq, m, g)
    case L.Who.two{} False{} g: went.act(L.Link.act(l, L.Who.two{}), tq, m, g)
    case L.Who.out{} True{} g: went.act(L.Link.act(l, L.Who.out{}), tq, m, g)
    case L.Who.out{} False{} g: went.act(L.Link.act(l, L.Who.out{}), tq, m, g)

def after(+n: Nat, +r: Ro.Run, +ns: B.Names, +cap: Nat, +cs: List<&2, N.Choice>, +t: Ro.Talk, +tq: Maybe<&2, Nat>, +y: X.P(), +e: {tq == None{} : Maybe<&2, Nat>}, h: St.Known(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, 1n+n, n, tq, cs, env(r, ns, cap), t, y)) -> Right(says(Ro.Tell.bytes(go()))(y), r, ns, t, z => Known(n, r, ns, cap, cs, t, z)):
  goes(r, ns, t, y, z => Known(n, r, ns, cap, cs, t, z), (%e : St.Known(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, 1n+n, n, _, cs, env(r, ns, cap), t, y); h))

# LAW
def take(~ps: Parts(), +n: Nat, +r: Ro.Run, +ns: B.Names, +cap: Nat, +cs: List<&2, N.Choice>, +t: Ro.Talk, +x: X.P(), +w: L.Who, +is_lost: Bool, h: Known(n, r, ns, cap, cs, t, x)) -> Fa.Took.keeps(y => Known(n, r, ns, cap, cs, t, y), Fa.take(x, w, is_lost)):
  +bs = {Ro.Tell.bytes(go()) : T.Bytes()}
  +tk = {N.Take{w, Fa.live(w), False{}, is_lost} : N.Take}
  none(w, is_lost, y => Known(n, r, ns, cap, cs, t, y), bs, Fa.live(w), x, back(take.with(w, is_lost, bs, Fa.live(w), x), r, ns, t, y => Known(n, r, ns, cap, cs, t, y),
    St.take(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~ps, tk, 0n, 0n, x, n, None{}, tq => m => Same(tq, m), y => _ => Known(n, r, ns, cap, cs, t, y), cs, env(r, ns, cap), Unit{}, t, says(bs),
      +tq => +y => +e => s => after(n, r, ns, cap, cs, t, tq, y, e, s), +tq => +m => g => went(w, is_lost, Fa.live(w), Fa.link(x), tq, m, g), h)))
