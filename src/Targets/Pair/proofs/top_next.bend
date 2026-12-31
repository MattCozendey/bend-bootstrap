# The pair after the next row
# ===========================
#
# FACT next: when the pair of F spoke (N.Both.say) and the outside goes on (Told.goes_on of top_facts.bend), F holds after the next row (Told.next there). The words of the state are those of
# link/pair_step.bend: says and heard.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../shared/target.bend as T
import ../../shared/reach.bend as R
import ../Model/host.bend as H
import ../body.bend as B
import ../instances.bend as I
import ../partner.bend as Pa
import ../role.bend as Ro
import ../read.bend as Rd
import ../link.bend as L
import ../nest.bend as N
import ./top_text.bend as X
import ./top_facts.bend as Fa
import ./top_take.bend as Tk
import ./top_state.bend as S
import ./link/message.bend as Me
import ./link/whole.bend as W
import ./link/pair_state.bend as Ps
import ./link/pair_law.bend as Pl
import ./link/pair_parts.bend as Pp
import ./link/pair_step.bend as St

def Bs() -> Data:
  List<&2, T.Bytes()>

# The pair spoke
# --------------

# between two steps
def Between(+n: Nat, +r: Ro.Run, +ns: B.Names, +cap: Nat, +y: X.P(), +v: Ro.Talk) -> Type:
  St.After(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, n, r, True{}, Pl.free.all(cap), ns, y, v)

def Right(m: Tk.Pulses(), +n: Nat, +r: Ro.Run, +ns: B.Names, +cap: Nat, +t: Ro.Talk) -> Type:
  Ro.Pulse.is_right(~X.P(), ~N.Both.read(~I.X, ~I.X), m, r, True{}, Pl.free(), ns, t, y => v => Between(n, r, ns, cap, y, v))

def spoke(+n: Nat, +r: Ro.Run, +ns: B.Names, +cap: Nat, +cs: List<&2, N.Choice>, +t: Ro.Talk, +x: X.P(), +is_last: Bool, h: Tk.Known(n, r, ns, cap, cs, t, x)) -> Right(N.Both.say(~I.X, ~I.X, x, Nil{}, is_last), n, r, ns, cap, t):
  St.say.last(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, Nil{}, is_last, n, None{}, y => v => Between(n, r, ns, cap, y, v), cs, Unit, Tk.env(r, ns, cap), t, x, _ => +y => +v => _ => _ => s => s, h)

# The next row
# ------------

# the responses that the pair hears next
def comes(+n: Nat, +r: Ro.Run, +ns: B.Names, +cap: Nat, +rs: Bs(), +x: X.P(), +u: Ro.Talk, +cs: List<&2, N.Choice>, o: S.Out(u, rs), h: Tk.Known(n, r, ns, cap, cs, u, x)) -> S.State(n, S.Ctx{r, ns, cap}, rs, x):
  (u, (cs, (o, h)))

# what the step remembers of the row is not needed
def forget.right(b: Bool, -M: Data, +e: Pp.Env, +t: Ro.Talk, +l: L.Link, +h: Pp.Heap(), +a: Ro.Talk, +b1: Ro.Talk, g: St.Unless(b, St.Right(M, e, t, l, h, a, b1))) -> St.Unless(b, St.Right(Unit, e, t, l, h, a, b1)):
  match b g:
    case True{} g1: g1
    case False{} Tuple{x, Tuple{y, _}}: (x, (y, Unit{}))

def forget(+k: Nat, +n: Nat, +cs: List<&2, N.Choice>, -M: Data, +r: Ro.Run, +ns: B.Names, +cap: Nat, +t: Ro.Talk, x: X.P(), h: St.Known(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, k, n, None{}, cs, M, Tk.env(r, ns, cap), t, x)) -> St.Known(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, k, n, None{}, cs, Unit, Tk.env(r, ns, cap), t, x):
  match x h:
    case N.Both{+a, +b, +l, +hh, +ha, +hb, +cz} Tuple{+ta, Tuple{+tb, Tuple{g, z}}}: (ta, (tb, (forget.right(St.full(l, hh), M, Tk.env(r, ns, cap), t, l, hh, ta, tb, g), z)))

def hears(+n: Nat, +r: Ro.Run, +ns: B.Names, +cap: Nat, +y: X.P(), +v: Ro.Talk, +row: List<&2, Ro.Say<T.Bytes()>>, +u: Ro.Talk, +cl: List<&2, Ro.Claim>, +places: Nat, +cs: List<&2, N.Choice>,
  +he: {Ro.Says.hear(row, True{}, ns, v) == Some{Ro.Heard{u, cl}} : Maybe<&2, Ro.Heard>}, hc: Ro.Claims.hold(r, cl), h: Between(1n+n, r, ns, cap, y, v)) -> Tk.Known(n, r, ns, cap, cs, u, Fa.heard(y, row, places, cs)):
  +z = {Fa.heard(y, row, places, cs) : X.P()}
  forget(1n+n, n, cs, St.Memo(Tk.env(r, ns, cap), u, N.Both.link(~I.X, ~I.X, z), N.Both.heap(~I.X, ~I.X, z)), r, ns, cap, u, z,
    St.heard(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, n, None{}, r, True{}, Pl.free.all(cap), ns, v, u, row, cl, y, cs, Fa.twos(places), h, (Unit{}, (Unit{}, Unit{})), Unit{}, he, hc))

def hold.same(r: Ro.Run, +a: T.Bytes()) -> Ro.Claims.hold(r, [Ro.Claim.same{a, a}]):
  match r:
    case Ro.Run{_, _, _, _}: ({==}, Unit{})

def answered(+n: Nat, +r: Ro.Run, +ns: B.Names, +cap: Nat, +y: X.P(), +a: T.Bytes(), +rest: Bs(), +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +open: Ro.Table(Ro.Open), +work: Ro.Table(Pa.Offer), +asked: Bs(), +places: Nat, +cs: List<&2, N.Choice>,
  h: Between(1n+n, r, ns, cap, y, Ro.Talk{got, sent, lent, Ro.Wait.response{}, open, work, Con{a, rest}, asked})) -> S.State(n, S.Ctx{r, ns, cap}, rest, Fa.heard(y, [Ro.Say.response{a}], places, cs)):
  +u = {Ro.Talk{got, sent, lent, Ro.Wait.none{}, open, work, rest, asked} : Ro.Talk}
  comes(n, r, ns, cap, rest, Fa.heard(y, [Ro.Say.response{a}], places, cs), u, cs, ({==}, {==}), hears(n, r, ns, cap, y, Ro.Talk{got, sent, lent, Ro.Wait.response{}, open, work, Con{a, rest}, asked}, [Ro.Say.response{a}], u, [Ro.Claim.same{a, a}], places, cs, {==}, hold.same(r, a), h))

def wakes(+n: Nat, +r: Ro.Run, +ns: B.Names, +cap: Nat, +y: X.P(), +rs: Bs(), +got: Ro.Blocks(), +sent: Ro.Blocks(), +lent: List<&2, Ro.Spot>, +open: Ro.Table(Ro.Open), +work: Ro.Table(Pa.Offer), +asked: Bs(), +places: Nat, +cs: List<&2, N.Choice>,
  h: Between(1n+n, r, ns, cap, y, Ro.Talk{got, sent, lent, Ro.Wait.none{}, open, work, rs, asked})) -> S.State(n, S.Ctx{r, ns, cap}, rs, Fa.heard(y, Nil{}, places, cs)):
  +u = {Ro.Talk{got, sent, lent, Ro.Wait.none{}, open, work, rs, asked} : Ro.Talk}
  comes(n, r, ns, cap, rs, Fa.heard(y, Nil{}, places, cs), u, cs, ({==}, {==}), hears(n, r, ns, cap, y, u, Nil{}, u, Nil{}, places, cs, {==}, Unit{}, h))

# The message
# -----------

# what the message leaves. v: the talk before it, with the blocks of the message
def Last(l: Ro.Last, +n: Nat, +r: Ro.Run, +ns: B.Names, +cap: Nat, +y: X.P(), +v: Ro.Talk) -> Type:
  Ro.Last.is_right(~X.P(), ~N.Both.read(~I.X, ~I.X), l, r, True{}, y, v, z => Between(n, r, ns, cap, y, z))

def Next(+n: Nat, +r: Ro.Run, +ns: B.Names, +cap: Nat, +y: X.P(), +t: Maybe<&2, Ro.Tell>, +rs: Bs()) -> Type:
  Fa.Told.next(q => z => S.State(n, S.Ctx{r, ns, cap}, q, z), y, t, rs)

def Rs(-rs: Bs(), -qs: Bs()) -> Data:
  {rs == qs : Bs()}

def asks(+n: Nat, r: Ro.Run, +ns: B.Names, +cap: Nat, +y: X.P(), +es: List<&2, Ro.Entry>, +a: Nat, +m: Nat, v: Ro.Talk, rs: Bs(), +o: S.Out(v, rs), h: Last(Ro.Last.ask{Ro.Spot{a, m}}, 1n+n, r, ns, cap, y, v)) ->
  Next(n, r, ns, cap, y, Some{Ro.Tell{es, Nil{}, Ro.Last.ask{Ro.Spot{a, m}}}}, rs):
  match r v rs o h:
    case Ro.Run{+q, +p, +i, +qs} Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} Nil{} _ _: Unit{}
    case Ro.Run{+q, +p, +i, +qs} Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} Con{+b, +more} Tuple{+er, _} Tuple{_, Tuple{+bs, Tuple{_, Tuple{_, Tuple{_, k}}}}}:
      +places => +cs => answered(n, Ro.Run{q, p, i, qs}, ns, cap, y, b, more, got, sent, lent, open, work, List.append(&2, T.Bytes(), asked, [bs]), places, cs,
        (%er : Between(1n+n, Ro.Run{q, p, i, qs}, ns, cap, y, Ro.Talk{got, sent, lent, Ro.Wait.response{}, open, work, _, List.append(&2, T.Bytes(), asked, [bs])}); k))

def goes(+n: Nat, +r: Ro.Run, +ns: B.Names, +cap: Nat, +y: X.P(), +es: List<&2, Ro.Entry>, v: Ro.Talk, +rs: Bs(), +o: S.Out(v, rs), h: Between(1n+n, r, ns, cap, y, v)) -> Next(n, r, ns, cap, y, Some{Ro.Tell{es, Nil{}, Ro.Last.go{}}}, rs):
  match v o h:
    case Ro.Talk{+got, +sent, +lent, +wait, +open, +work, +rest, +asked} Tuple{+er, +ew} k:
      +places => +cs => wakes(n, r, ns, cap, y, rs, got, sent, lent, open, work, asked, places, cs,
        (%er : Between(1n+n, r, ns, cap, y, Ro.Talk{got, sent, lent, Ro.Wait.none{}, open, work, _, asked}); (%ew : Between(1n+n, r, ns, cap, y, Ro.Talk{got, sent, lent, _, open, work, rest, asked}); k)))

# goes: the outside goes on after the message
def last(+n: Nat, +r: Ro.Run, +ns: B.Names, +cap: Nat, +y: X.P(), +es: List<&2, Ro.Entry>, l: Ro.Last, +v: Ro.Talk, +rs: Bs(), +o: S.Out(v, rs), go: Fa.Told.goes_on(y, Some{Ro.Tell{es, Nil{}, l}}), h: Last(l, 1n+n, r, ns, cap, y, v)) ->
  Next(n, r, ns, cap, y, Some{Ro.Tell{es, Nil{}, l}}, rs):
  match l go h:
    case Ro.Last.ask{Ro.Spot{+a, +m}} _ k: asks(n, r, ns, cap, y, es, a, m, v, rs, o, k)
    case Ro.Last.go{} _ k: goes(n, r, ns, cap, y, es, v, rs, o, k)
    case Ro.Last.wait{+ts} no _: Empty.absurd(Next(n, r, ns, cap, y, Some{Ro.Tell{es, Nil{}, Ro.Last.wait{ts}}}, rs), no)

def sent.on(+n: Nat, +r: Ro.Run, +ns: B.Names, +cap: Nat, +y: X.P(), +es: List<&2, Ro.Entry>, +l: Ro.Last, s: Ro.Sent, t: Ro.Talk, +rs: Bs(), +o: S.Out(t, rs), go: Fa.Told.goes_on(y, Some{Ro.Tell{es, Nil{}, l}}), h: Ro.Sent.next(t, s, v => Last(l, 1n+n, r, ns, cap, y, v))) ->
  Next(n, r, ns, cap, y, Some{Ro.Tell{es, Nil{}, l}}, rs):
  match s t o h:
    case Ro.Sent{+sent, +lent} Ro.Talk{+got, _, _, +wait, +open, +work, +rest, +asked} +o1 k: last(n, r, ns, cap, y, es, l, Ro.Talk{got, sent, lent, wait, open, work, rest, asked}, rs, o1, go, k)

def none.told(-y: X.P(), -es: List<&2, Ro.Entry>, -c: Ro.Note, -more: List<&2, Ro.Note>, l: Ro.Last, h: Fa.Told.goes_on(y, Some{Ro.Tell{es, Con{c, more}, l}})) -> Empty:
  match l h:
    case Ro.Last.ask{Ro.Spot{_, _}} no: no
    case Ro.Last.go{} no: no
    case Ro.Last.wait{_} no: no

def told(+n: Nat, +r: Ro.Run, +ns: B.Names, +cap: Nat, +y: X.P(), w: Ro.Tell, +t: Ro.Talk, +rs: Bs(), +o: S.Out(t, rs), go: Fa.Told.goes_on(y, Some{w}), h: Ro.Tell.is_right(~X.P(), ~N.Both.read(~I.X, ~I.X), w, r, True{}, ns, y, t, z => Between(1n+n, r, ns, cap, y, z))) ->
  Next(n, r, ns, cap, y, Some{w}, rs):
  match w go h:
    case Ro.Tell{+es, Nil{}, +l} g Tuple{+s, Tuple{_, k}}: sent.on(n, r, ns, cap, y, es, l, s, t, rs, o, g, k)
    case Ro.Tell{+es, Con{+c, +more}, +l} no _: Empty.absurd(Next(n, r, ns, cap, y, Some{Ro.Tell{es, Con{c, more}, l}}, rs), none.told(y, es, c, more, l, no))

# The law
# -------

# a pulse that goes on, and what comes after it
def Goes(m: Tk.Pulses()) -> Type:
  match m:
    case Some{H.Pulse.reply{+y, +bs}}: Fa.Told.goes_on(y, Rd.Tell.read(bs))
    case Some{H.Pulse.end{_, _}}: Unit
    case None{}: Empty

def Comes(F: Bs() -> X.P() -> Type, +rs: Bs(), m: Tk.Pulses()) -> Type:
  match m:
    case Some{H.Pulse.reply{+y, +bs}}: Fa.Told.next(F, y, Rd.Tell.read(bs), rs)
    case Some{H.Pulse.end{_, _}}: Unit
    case None{}: Empty

def pulse(m: Tk.Pulses(), +n: Nat, +r: Ro.Run, +ns: B.Names, +cap: Nat, +t: Ro.Talk, +rs: Bs(), +o: S.Out(t, rs), go: Goes(m), h: Right(m, 1n+n, r, ns, cap, t)) -> Comes(q => z => S.State(n, S.Ctx{r, ns, cap}, q, z), rs, m):
  match m go h:
    case None{} no _: no
    case Some{H.Pulse.end{_, _}} _ _: Unit{}
    case Some{H.Pulse.reply{+y, +bs}} g Tuple{+w, Tuple{+eb, Tuple{_, k}}}:
      +e = {(%Equal.sym(T.Bytes(), bs, Ro.Tell.bytes(w), eb) : {Rd.Tell.read(_) == Some{w} : Maybe<&2, Ro.Tell>}; Me.tell.back(w)) : {Rd.Tell.read(bs) == Some{w} : Maybe<&2, Ro.Tell>}}
      %Equal.sym(Maybe<&2, Ro.Tell>, Rd.Tell.read(bs), Some{w}, e) : Next(n, r, ns, cap, y, _, rs)
      told(n, r, ns, cap, y, w, t, rs, o, (%e : Fa.Told.goes_on(y, _); g), k)

def state.next(+n: Nat, c: S.Ctx, +rs: Bs(), +x: X.P(), +is_last: Bool, go: Goes(N.Both.say(~I.X, ~I.X, x, Nil{}, is_last)), h: S.State(1n+n, c, rs, x)) -> Comes(q => z => S.State(n, c, q, z), rs, N.Both.say(~I.X, ~I.X, x, Nil{}, is_last)):
  match c h:
    case S.Ctx{+r, +ns, +cap} Tuple{+t, Tuple{+cs, Tuple{+o, k}}}: pulse(N.Both.say(~I.X, ~I.X, x, Nil{}, is_last), n, r, ns, cap, t, rs, o, go, spoke(1n+n, r, ns, cap, cs, t, x, is_last, k))
