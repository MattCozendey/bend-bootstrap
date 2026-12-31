# The premises of the coordinator's law, for a pair of two right roles
# ====================================================================
#
# F: for each number of steps the pair is known (top_state.bend), and only the user is outside (top_home.bend). LAW facts: Facts of top_facts.bend.
# F has one use. So a proof cuts on a test of each fact: when the test fails, F gives the fact, against the test; else F is kept for the rest.

import Base
import ../../../Shared/proofs/kit.bend as K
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
import ./top_test.bend as Te
import ./top_two.bend as To
import ./top_take.bend as Tk
import ./top_state.bend as S
import ./top_next.bend as Nx
import ./top_start.bend as Ta
import ./top_home.bend as Hm
import ./top_moves_on.bend as Mo
import ./link/roles.bend as Rk

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def Bs() -> Data:
  List<&2, T.Bytes()>

def Full(+n: Nat, +c: S.Ctx, +rs: Bs(), +x: X.P()) -> Type:
  S.State(n, c, rs, x) & Hm.Homed(x)

def F(+c: S.Ctx) -> Bs() -> X.P() -> Type:
  +rs => +x => @+n: Nat -> Full(n, c, rs, x)

def cut(b: Bool, -Fx: Type, -G: Type, -a: Bool, +e: {a == b : Bool}, fact: Fx -> So(a), yes: @+q: So(a) -> Fx -> G, h: Fx) -> G:
  match b:
    case True{}: yes(e)(h)
    case False{}: K.ft(G, Equal.trans(Bool, True{}, a, False{}, Equal.sym(Bool, a, True{}, fact(h)), e))

# A take: Facts (1)
# -----------------

def both(m: Tk.Pulses(), -P: X.P() -> Type, h: Fa.Took.keeps(P, m), o: Hm.Left(m)) -> Fa.Took.keeps(y => P(y) & Hm.Homed(y), m):
  match m h o:
    case Some{H.Pulse.reply{_, _}} h1 +o1: (h1, o1)
    case Some{H.Pulse.end{_, _}} _ _: Unit{}
    case None{} no _: no

def keeps.at(~ps: Tk.Parts(), +n: Nat, +c: S.Ctx, +rs: Bs(), +x: X.P(), +w: L.Who, +is_lost: Bool, h: Full(n, c, rs, x)) -> Fa.Took.keeps(y => Full(n, c, rs, y), Fa.take(x, w, is_lost)):
  match h:
    case Tuple{s, +o}: both(Fa.take(x, w, is_lost), y => S.State(n, c, rs, y), S.keeps.at(~ps, n, c, rs, x, w, is_lost, s), Hm.take(x, w, is_lost, o))

def for.all(+c: S.Ctx, +rs: Bs(), m: Tk.Pulses(), h: @+n: Nat -> Fa.Took.keeps(y => Full(n, c, rs, y), m)) -> Fa.Took.keeps(F(c)(rs), m):
  match m:
    case Some{H.Pulse.reply{_, _}}: h
    case Some{H.Pulse.end{_, _}}: Unit{}
    case None{}: h(0n)

def keeps(~ps: Tk.Parts(), +c: S.Ctx, +rs: Bs(), +x: X.P(), +w: L.Who, +is_lost: Bool, h: F(c)(rs)(x)) -> Fa.Took.keeps(F(c)(rs), Fa.take(x, w, is_lost)):
  for.all(c, rs, Fa.take(x, w, is_lost), +n => keeps.at(~ps, n, c, rs, x, w, is_lost, h(n)))

def state.of(-n: Nat, -c: S.Ctx, -rs: Bs(), -x: X.P(), h: Full(n, c, rs, x)) -> S.State(n, c, rs, x):
  (s, _) = h
  s

def One(+c: S.Ctx, +rs: Bs(), +x: X.P(), +w: L.Who, +is_lost: Bool) -> Type:
  ({S.runs(x, w) == True{} : Bool} -> Fa.Pulse.is_fair(w, Fa.step(x, w))) & Fa.Took.keeps(F(c)(rs), Fa.take(x, w, is_lost))

def idle(-x: X.P(), -w: L.Who, -G: Type, e: {S.runs(x, w) == False{} : Bool}, hp: {S.runs(x, w) == True{} : Bool}) -> G:
  K.ft(G, Equal.trans(Bool, True{}, S.runs(x, w), False{}, Equal.sym(Bool, S.runs(x, w), True{}, hp), e))

def one.if(~ps: Tk.Parts(), a: Bool, +c: S.Ctx, +rs: Bs(), +x: X.P(), +w: L.Who, +is_lost: Bool, +e: {S.runs(x, w) == a : Bool}, h: F(c)(rs)(x)) -> One(c, rs, x, w, is_lost):
  match a:
    case False{}: (hp => idle(x, w, Fa.Pulse.is_fair(w, Fa.step(x, w)), e, hp), keeps(~ps, c, rs, x, w, is_lost, h))
    case True{}:
      cut(Te.test(w, Fa.step(x, w)), F(c)(rs)(x), One(c, rs, x, w, is_lost), Te.test(w, Fa.step(x, w)), {==}, f => Te.complete(w, Fa.step(x, w), S.fair.of(c, rs, x, w, state.of(0n, c, rs, x, f(0n)), e)),
        +q => f => (_ => Te.sound(w, Fa.step(x, w), q), keeps(~ps, c, rs, x, w, is_lost, f)), h)

# The start: Facts (2)
# --------------------

def Row.two(+x: X.P()) -> L.Launch:
  L.Link.launch(Fa.link(Fa.cleaned(x)), L.Who.two{})

def Row.one(+x: X.P()) -> L.Launch:
  L.Link.launch(Fa.link(N.Both.two(~I.X, ~I.X, Fa.cleaned(x))), L.Who.one{})

def heap(+x: X.P()) -> N.Heap<T.Bytes()>:
  N.Both.heap(~I.X, ~I.X, x)

def text.two(x: X.P(), h: Ta.There.two(x)) -> Fa.Launch.is_there(Row.two(x), heap(x)):
  match x h:
    case N.Both{_, _, _, _, _, _, _} h1: h1

def text.one(x: X.P(), h: Ta.There.one(x)) -> Fa.Launch.is_there(Row.one(x), heap(x)):
  match x h:
    case N.Both{_, _, _, _, _, _, _} h1: h1

def there.two(~ps: Tk.Parts(), c: S.Ctx, +rs: Bs(), +x: X.P(), +hf: Ta.Has.room(x), h: S.State(1n, c, rs, x)) -> So(To.launch(Row.two(x), heap(x))):
  match c h:
    case S.Ctx{+r, +ns, +cap} Tuple{+t, Tuple{+cs, Tuple{_, k}}}: To.launch.complete(Row.two(x), heap(x), text.two(x, Ta.there.two(~ps, r, ns, cap, cs, t, x, hf, k)))

def there.one(~ps: Tk.Parts(), c: S.Ctx, +rs: Bs(), +x: X.P(), +hf: Ta.Has.room(x), h: S.State(1n, c, rs, x)) -> So(To.launch(Row.one(x), heap(x))):
  match c h:
    case S.Ctx{+r, +ns, +cap} Tuple{+t, Tuple{+cs, Tuple{_, k}}}: To.launch.complete(Row.one(x), heap(x), text.one(x, Ta.there.one(~ps, r, ns, cap, cs, t, x, hf, k)))

def fine(~ps: Tk.Parts(), c: S.Ctx, +rs: Bs(), +x: X.P(), +hf: Ta.Has.room(x), +w: L.Who, +hw: Rk.is.role(w), h: S.State(1n, c, rs, x)) -> Fa.Runs.fine(Fa.started(x), w):
  match c h:
    case S.Ctx{+r, +ns, +cap} Tuple{+t, Tuple{+cs, Tuple{_, k}}}: Ta.fine(~ps, w, hw, r, ns, cap, cs, t, x, hf, k)

def once(~ps: Tk.Parts(), c: S.Ctx, +rs: Bs(), +x: X.P(), +hf: Ta.Has.room(x), h: S.State(1n, c, rs, x)) -> So(To.once(Fa.gone(x))):
  match c h:
    case S.Ctx{+r, +ns, +cap} Tuple{+t, Tuple{+cs, Tuple{_, k}}}: To.once.complete(Fa.gone(x), Ta.once(~ps, r, ns, cap, cs, t, x, hf, k))

# the message of the pair
def Msg(+x: X.P(), +il: Bool) -> Tk.Pulses():
  N.Both.say(~I.X, ~I.X, x, Nil{}, il)

def goes(~ps: Tk.Parts(), ~si: Mo.Sight.law(), c: S.Ctx, +rs: Bs(), +x: X.P(), +hf: Ta.Has.room(x), +il: Bool, h: Full(1n, c, rs, x)) -> So(To.said(Msg(x, il))):
  match c h:
    case S.Ctx{+r, +ns, +cap} Tuple{Tuple{+t, Tuple{+cs, Tuple{_, k}}}, +o}: To.said.complete(Msg(x, il), Mo.goes(~ps, ~si, r, ns, cap, cs, t, x, il, hf, o, k))

# After the next row
# ------------------

def Next(+n: Nat, +c: S.Ctx, +y: X.P(), t: Maybe<&2, Ro.Tell>, rs: Bs()) -> Type:
  Fa.Told.next(q => z => Full(n, c, q, z), y, t, rs)

def told.home(t: Maybe<&2, Ro.Tell>, rs: Bs(), +n: Nat, +c: S.Ctx, +y: X.P(), +o: Hm.Homed(y), h: Fa.Told.next(q => z => S.State(n, c, q, z), y, t, rs)) -> Next(n, c, y, t, rs):
  match t rs h:
    case Some{Ro.Tell{_, _, Ro.Last.ask{_}}} Con{+r, +rest} h1: +k => +cs => (h1(k)(cs), Hm.heard.response(y, r, k, cs, o))
    case Some{Ro.Tell{_, _, Ro.Last.ask{_}}} Nil{} _: Unit{}
    case Some{Ro.Tell{_, _, Ro.Last.go{}}} +same h1: +k => +cs => (h1(k)(cs), Hm.heard.none(y, k, cs, o))
    case Some{Ro.Tell{_, _, Ro.Last.wait{_}}} +same h1: +k => +cs => (h1(k)(cs), Hm.heard.none(y, k, cs, o))
    case None{} _ no: no

def comes.home(m: Tk.Pulses(), +n: Nat, +c: S.Ctx, +rs: Bs(), o: Hm.Left(m), h: Nx.Comes(q => z => S.State(n, c, q, z), rs, m)) -> Nx.Comes(q => z => Full(n, c, q, z), rs, m):
  match m o h:
    case Some{H.Pulse.reply{+y, +bs}} +o1 h1: told.home(Rd.Tell.read(bs), rs, n, c, y, o1, h1)
    case Some{H.Pulse.end{_, _}} _ _: Unit{}
    case None{} _ no: no

def told.all(t: Maybe<&2, Ro.Tell>, rs: Bs(), +c: S.Ctx, +y: X.P(), h: @+n: Nat -> Next(n, c, y, t, rs)) -> Fa.Told.next(F(c), y, t, rs):
  match t rs:
    case Some{Ro.Tell{_, _, Ro.Last.ask{_}}} Con{_, _}: +k => +cs => +n => h(n)(k)(cs)
    case Some{Ro.Tell{_, _, Ro.Last.ask{_}}} Nil{}: Unit{}
    case Some{Ro.Tell{_, _, Ro.Last.go{}}} _: +k => +cs => +n => h(n)(k)(cs)
    case Some{Ro.Tell{_, _, Ro.Last.wait{_}}} _: +k => +cs => +n => h(n)(k)(cs)
    case None{} _: h(0n)

def comes.all(m: Tk.Pulses(), +c: S.Ctx, +rs: Bs(), h: @+n: Nat -> Nx.Comes(q => z => Full(n, c, q, z), rs, m)) -> Nx.Comes(F(c), rs, m):
  match m:
    case Some{H.Pulse.reply{+y, +bs}}: told.all(Rd.Tell.read(bs), rs, c, y, h)
    case Some{H.Pulse.end{_, _}}: Unit{}
    case None{}: h(0n)

def comes(~ps: Tk.Parts(), +n: Nat, +c: S.Ctx, +rs: Bs(), +x: X.P(), +il: Bool, +g: So(To.said(Msg(x, il))), h: Full(1n+n, c, rs, x)) -> Nx.Comes(q => z => Full(n, c, q, z), rs, Msg(x, il)):
  match h:
    case Tuple{s, +o}: comes.home(Msg(x, il), n, c, rs, Hm.say(x, il, o), Nx.state.next(~ps, n, c, rs, x, il, To.said.sound(Msg(x, il), g), s))

def joined(m: Tk.Pulses(), +c: S.Ctx, +rs: Bs(), a: Nx.Goes(m), b: Nx.Comes(F(c), rs, m)) -> Fa.Said.goes_on(F(c), rs, m):
  match m a b:
    case Some{H.Pulse.reply{_, _}} a1 b1: (a1, b1)
    case Some{H.Pulse.end{_, _}} _ _: Unit{}
    case None{} no _: no

def says(~ps: Tk.Parts(), +c: S.Ctx, +rs: Bs(), +x: X.P(), +il: Bool, +g: So(To.said(Msg(x, il))), h: F(c)(rs)(x)) -> Fa.Said.goes_on(F(c), rs, Msg(x, il)):
  joined(Msg(x, il), c, rs, To.said.sound(Msg(x, il), g), comes.all(Msg(x, il), c, rs, +n => comes(~ps, n, c, rs, x, il, g, h(1n+n))))

def says.if(~ps: Tk.Parts(), +c: S.Ctx, +rs: Bs(), +x: X.P(), il: Bool, +gt: So(To.said(Msg(x, True{}))), +gf: So(To.said(Msg(x, False{}))), h: F(c)(rs)(x)) -> Fa.Said.goes_on(F(c), rs, Msg(x, il)):
  match il:
    case True{}: says(~ps, c, rs, x, True{}, gt, h)
    case False{}: says(~ps, c, rs, x, False{}, gf, h)

# All of it
# ---------

def Two(+c: S.Ctx, +rs: Bs(), +x: X.P()) -> Type:
  Fa.Launch.is_there(Row.two(x), heap(x)) & Fa.Launch.is_there(Row.one(x), heap(x)) & Fa.Runs.fine(Fa.started(x), L.Who.one{}) & Fa.Runs.fine(Fa.started(x), L.Who.two{}) & He.Once(Fa.gone(x)) &
    (@+il: Bool -> Fa.Said.goes_on(F(c), rs, Msg(x, il)))

def is_fine(+x: X.P(), +w: L.Who) -> Bool:
  Bool.not(L.Side.runs(L.Link.side(Fa.link(Fa.started(x)), w))) || Maybe.is_some(&2, H.Pulse<I.X>, Fa.step(Fa.started(x), w))

def two.of(~ps: Tk.Parts(), ~si: Mo.Sight.law(), +c: S.Ctx, +rs: Bs(), +x: X.P(), +hf: Ta.Has.room(x), h: F(c)(rs)(x)) -> Two(c, rs, x):
  cut(To.launch(Row.two(x), heap(x)), F(c)(rs)(x), Two(c, rs, x), To.launch(Row.two(x), heap(x)), {==}, f => there.two(~ps, c, rs, x, hf, state.of(1n, c, rs, x, f(1n))), +a => f1 =>
    cut(To.launch(Row.one(x), heap(x)), F(c)(rs)(x), Two(c, rs, x), To.launch(Row.one(x), heap(x)), {==}, f => there.one(~ps, c, rs, x, hf, state.of(1n, c, rs, x, f(1n))), +b => f2 =>
      cut(is_fine(x, L.Who.one{}), F(c)(rs)(x), Two(c, rs, x), is_fine(x, L.Who.one{}), {==}, f => fine(~ps, c, rs, x, hf, L.Who.one{}, Unit{}, state.of(1n, c, rs, x, f(1n))), +d => f3 =>
        cut(is_fine(x, L.Who.two{}), F(c)(rs)(x), Two(c, rs, x), is_fine(x, L.Who.two{}), {==}, f => fine(~ps, c, rs, x, hf, L.Who.two{}, Unit{}, state.of(1n, c, rs, x, f(1n))), +e => f4 =>
          cut(To.once(Fa.gone(x)), F(c)(rs)(x), Two(c, rs, x), To.once(Fa.gone(x)), {==}, f => once(~ps, c, rs, x, hf, state.of(1n, c, rs, x, f(1n))), +o => f5 =>
            cut(To.said(Msg(x, True{})), F(c)(rs)(x), Two(c, rs, x), To.said(Msg(x, True{})), {==}, f => goes(~ps, ~si, c, rs, x, hf, True{}, f(1n)), +gt => f6 =>
              cut(To.said(Msg(x, False{})), F(c)(rs)(x), Two(c, rs, x), To.said(Msg(x, False{})), {==}, f => goes(~ps, ~si, c, rs, x, hf, False{}, f(1n)), +gf => f7 =>
                (To.launch.sound(Row.two(x), heap(x), a), (To.launch.sound(Row.one(x), heap(x), b), (d, (e, (To.once.sound(Fa.gone(x), o), +il => says.if(~ps, c, rs, x, il, gt, gf, f7)))))), f6), f5), f4), f3), f2), f1), h)

# LAW
def facts(~ps: Tk.Parts(), ~si: Mo.Sight.law(), +c: S.Ctx) -> Fa.Facts(F(c)):
  (+rs => +x => +w => +is_lost => h => one.if(~ps, S.runs(x, w), c, rs, x, w, is_lost, {==}, h), +rs => +x => +hf => h => two.of(~ps, ~si, c, rs, x, hf, h))
