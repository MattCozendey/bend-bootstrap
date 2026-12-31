# The state of a pair before it starts its roles
# ==============================================
#
# F is what the coordinator needs of a pair of two right roles (top_facts.bend): for each number of steps the pair is known (Known of link/pair_step.bend). FACTS fair and keeps are the two halves
# of Facts (1).

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../shared/target.bend as T
import ../../shared/reach.bend as R
import ../Model/host.bend as H
import ../body.bend as B
import ../instances.bend as I
import ../role.bend as Ro
import ../link.bend as L
import ../nest.bend as N
import ./top_text.bend as X
import ./top_facts.bend as Fa
import ./top_fair.bend as Fr
import ./top_test.bend as Te
import ./top_take.bend as Tk
import ./link/inv.bend as In
import ./link/whole.bend as W
import ./link/pair_state.bend as Ps
import ./link/pair_law.bend as Pl
import ./link/pair_parts.bend as Pp
import ./link/pair_step.bend as St

# the run, the names of its blocks, and how many bytes the link says at once
type Ctx is Data:
  Ctx{r: Ro.Run, ns: B.Names, cap: Nat}

# the pair is main, and no role must come to its end in time
def env(c: Ctx) -> Pp.Env:
  match c:
    case Ctx{r, ns, cap}: Pp.Env{r, True{}, ns, Pl.free.all(cap)}

# The state
# ---------

def Known(+n: Nat, +c: Ctx, +t: Ro.Talk, x: X.P()) -> Type:
  St.Known(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, 1n+n, n, env(c), t, x)

# rs: the responses that are left
def State(+n: Nat, +c: Ctx, +rs: List<&2, T.Bytes()>, +x: X.P()) -> Type:
  Sigma<Ro.Talk, t => {W.rest(t) == rs : List<&2, T.Bytes()>} & Known(n, c, t, x)>

def F(+c: Ctx) -> List<&2, T.Bytes()> -> X.P() -> Type:
  +rs => +x => @+n: Nat -> State(n, c, rs, x)

def Parts() -> Type:
  St.Parts(~I.X, ~I.X, ~I.read, ~I.read)

# A take
# ------

def then.state(+n: Nat, +c: Ctx, +rs: List<&2, T.Bytes()>, +t: Ro.Talk, m: Maybe<&2, H.Pulse<X.P()>>, e: {W.rest(t) == rs : List<&2, T.Bytes()>}, h: Tk.Then(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, n, env(c), t, m)) -> Fa.Took.keeps(y => State(n, c, rs, y), m):
  match m h:
    case Some{H.Pulse.reply{+y, _}} k: (t, (e, k))
    case Some{H.Pulse.end{_, _}} _: Unit{}
    case None{} no: no

def met(c: Ctx) -> Ps.Met(Pp.Env.all(env(c)), 0n, 0n):
  match c:
    case Ctx{_, _, _}: Unit{}

def keeps.at(~ps: Parts(), +n: Nat, +c: Ctx, +rs: List<&2, T.Bytes()>, +x: X.P(), +w: L.Who, +is_lost: Bool, h: State(n, c, rs, x)) -> Fa.Took.keeps(y => State(n, c, rs, y), Fa.take(x, w, is_lost)):
  match h:
    case Tuple{+t, Tuple{e, k}}:
      then.state(n, c, rs, t, Fa.take(x, w, is_lost), e, Tk.take(~I.X, ~I.X, ~I.read, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~R.Reach.never{}, ~ps, N.Take{w, Fa.live(w), False{}, is_lost}, 0n, 0n, x, n, env(c), met(c), t, y => Some{H.Pulse.reply{y, Nil{}}}, +y => s => s, k))

def for.all(+c: Ctx, +rs: List<&2, T.Bytes()>, m: Maybe<&2, H.Pulse<X.P()>>, h: @+n: Nat -> Fa.Took.keeps(y => State(n, c, rs, y), m)) -> Fa.Took.keeps(F(c)(rs), m):
  match m:
    case Some{H.Pulse.reply{_, _}}: h
    case Some{H.Pulse.end{_, _}}: Unit{}
    case None{}: h(0n)

# FACT: F holds again after a take
def keeps(~ps: Parts(), +c: Ctx, +rs: List<&2, T.Bytes()>, +x: X.P(), +w: L.Who, +is_lost: Bool, h: F(c)(rs)(x)) -> Fa.Took.keeps(F(c)(rs), Fa.take(x, w, is_lost)):
  for.all(c, rs, Fa.take(x, w, is_lost), +n => keeps.at(~ps, n, c, rs, x, w, is_lost, h(n)))

# The step of a role that runs
# ----------------------------

def Goes(+j: Nat, +r: Ro.Run, +main: Bool, +ns: B.Names, +y: I.X, +v: Ro.Talk) -> Type:
  Ro.Role.goes(~I.X, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, j, r, main, Pl.free(), ns, y, v)

def pulse.fair(+w: L.Who, m: Maybe<&2, H.Pulse<I.X>>, +r: Ro.Run, +ns: B.Names, +t: Ro.Talk, h: Sigma<Nat, j => {Nat.is_le(0n, j) == True{} : Bool} & Ro.Pulse.is_right(~I.X, ~I.read, m, r, Fr.leads(w), Pl.free(), ns, t, y => v => Goes(j, r, Fr.leads(w), ns, y, v))>) -> Fa.Pulse.is_fair(w, m):
  match h:
    case Tuple{+j, Tuple{_, z}}: Fr.right(w, m, r, Pl.free(), ns, t, y => v => Goes(j, r, Fr.leads(w), ns, y, v), z)

def busy.fair(+w: L.Who, +r: Ro.Run, +ns: B.Names, +cap: Nat, +a: I.X, +lent: List<&2, Ro.Spot>, +row: T.Bytes(), +u: Ro.Talk, h: {lent == Ro.Talk.lent(u) : List<&2, Ro.Spot>} & Pl.Busy(~I.X, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, 1n, r, Fr.leads(w), Pl.free(), ns, a, row, u)) -> Fa.Pulse.is_fair(w, I.step(Fa.live(w), False{}, a, row)):
  match h:
    case Tuple{+el, b}: pulse.fair(w, I.step(Fa.live(w), False{}, a, row), r, ns, u, St.busy.step(~I.X, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, 0n, r, Fr.leads(w), Pl.free(), ns, a, row, u, 0n, Fa.live(w), False{}, lent, el, Pl.free(), cap, 0n, Unit{}, Unit{}, b))

def runs(+x: X.P(), +w: L.Who) -> Bool:
  L.Side.runs(L.Link.side(Fa.link(x), w))

def fair.known(w: L.Who, c: Ctx, +t: Ro.Talk, x: X.P(), +hp: {runs(x, w) == True{} : Bool}, h: Known(0n, c, t, x)) -> Fa.Pulse.is_fair(w, Fa.step(x, w)):
  match w c x hp h:
    case L.Who.one{} Ctx{+r, +ns, +cap} N.Both{+a, +b, +l, +hh, N.Held{+la, +ra}, N.Held{+lb, +rb}, _} +e1 Tuple{+ta, Tuple{+tb, Tuple{_, Tuple{+q, Tuple{sa, _}}}}}:
      busy.fair(L.Who.one{}, r, ns, cap, a, la, ra, ta, St.does.busy(~I.X, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, In.s.dead(l, L.Who.one{}), In.s.runs(l, L.Who.one{}), 1n, 0n, r, True{}, Pl.free(), ns, a, la, ra, ta, e1, St.facts.alive.one(env(Ctx{r, ns, cap}), l, ta, t, q), sa))
    case L.Who.two{} Ctx{+r, +ns, +cap} N.Both{+a, +b, +l, +hh, N.Held{+la, +ra}, N.Held{+lb, +rb}, _} +e1 Tuple{+ta, Tuple{+tb, Tuple{_, Tuple{+q, Tuple{_, sb}}}}}:
      busy.fair(L.Who.two{}, r, ns, cap, b, lb, rb, tb, St.does.busy(~I.X, ~I.read, ~(l => m => f => x => bs => I.step(l, m, x, bs)), ~R.Reach.never{}, ~R.Reach.never{}, In.s.dead(l, L.Who.two{}), In.s.runs(l, L.Who.two{}), 1n, 0n, r, False{}, Pl.free(), ns, b, lb, rb, tb, e1, St.facts.alive.two(env(Ctx{r, ns, cap}), l, ta, t, q), sb))
    case L.Who.out{} Ctx{+r, +ns, +cap} N.Both{+a, +b, +l, +hh, N.Held{+la, +ra}, N.Held{+lb, +rb}, +cs} +e1 Tuple{+ta, Tuple{+tb, Tuple{_, Tuple{+q, _}}}}:
      K.ft(Fa.Pulse.is_fair(L.Who.out{}, Fa.step(N.Both{a, b, l, hh, N.Held{la, ra}, N.Held{lb, rb}, cs}, L.Who.out{})), Equal.trans(Bool, True{}, In.s.runs(l, L.Who.out{}), False{}, Equal.sym(Bool, In.s.runs(l, L.Who.out{}), True{}, e1), St.facts.out(env(Ctx{r, ns, cap}), l, ta, t, q)))

def fair.of(+c: Ctx, -rs: List<&2, T.Bytes()>, +x: X.P(), +w: L.Who, h: State(0n, c, rs, x), +hp: {runs(x, w) == True{} : Bool}) -> Fa.Pulse.is_fair(w, Fa.step(x, w)):
  match h:
    case Tuple{+t, Tuple{_, k}}: fair.known(w, c, t, x, hp, k)

# FACT: the step of a role that runs is fair
def fair(+c: Ctx, +rs: List<&2, T.Bytes()>, +x: X.P(), +w: L.Who, h: F(c)(rs)(x), +hp: {runs(x, w) == True{} : Bool}) -> Fa.Pulse.is_fair(w, Fa.step(x, w)):
  fair.of(c, rs, x, w, h(0n), hp)

# Facts (1)
# ---------

def Fact(+c: Ctx, +rs: List<&2, T.Bytes()>, +x: X.P(), +w: L.Who, +is_lost: Bool) -> Type:
  ({runs(x, w) == True{} : Bool} -> Fa.Pulse.is_fair(w, Fa.step(x, w))) & Fa.Took.keeps(F(c)(rs), Fa.take(x, w, is_lost))

# F has one use: for the take, when the test says that the step is fair. Else F gives the fair step, against the test
def fact.with(~ps: Parts(), a: Bool, b: Bool, +c: Ctx, +rs: List<&2, T.Bytes()>, +x: X.P(), +w: L.Who, +is_lost: Bool, +ea: {runs(x, w) == a : Bool}, +eb: {Te.test(w, Fa.step(x, w)) == b : Bool}, h: F(c)(rs)(x)) -> Fact(c, rs, x, w, is_lost):
  match a b:
    case _ True{}: (_ => Te.sound(w, Fa.step(x, w), eb), keeps(~ps, c, rs, x, w, is_lost, h))
    case False{} False{}: (hp => K.ft(Fa.Pulse.is_fair(w, Fa.step(x, w)), Equal.trans(Bool, True{}, runs(x, w), False{}, Equal.sym(Bool, runs(x, w), True{}, hp), ea)), keeps(~ps, c, rs, x, w, is_lost, h))
    case True{} False{}: K.ft(Fact(c, rs, x, w, is_lost), Equal.trans(Bool, True{}, Te.test(w, Fa.step(x, w)), False{}, Equal.sym(Bool, Te.test(w, Fa.step(x, w)), True{}, Te.complete(w, Fa.step(x, w), fair(c, rs, x, w, h, ea))), eb))

# LAW: Facts (1) of top_facts.bend, for F
def one(~ps: Parts(), +c: Ctx) -> @+rs: List<&2, T.Bytes()> -> @+x: X.P() -> @+w: L.Who -> @+is_lost: Bool -> F(c)(rs)(x) -> Fact(c, rs, x, w, is_lost):
  +rs => +x => +w => +is_lost => h => fact.with(~ps, runs(x, w), Te.test(w, Fa.step(x, w)), c, rs, x, w, is_lost, {==}, {==}, h)
