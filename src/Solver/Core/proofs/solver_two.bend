import Base
import ../../../Book/impl.bend as Bk
import ../../../Shared/proofs/kit.bend as K
import ../../spec.bend as S
import ../solver_laws.bend as Sl
import ../proposal.bend as Pr
import ../solver.bend as V
import ../turns.bend as T
import ../search.bend as F
import ./solver_fuel.bend as Fu
import ./solver_search.bend as Se
import ./solver_halves.bend as H
import ./solver_unseen.bend as U
import ../../../Shared/proofs/split.bend as By
import ./maker.bend as Mk
import ./solver_split.bend as Sol
import ../../../Shared/proofs/nat.bend as Nat2
import ./top_nums.bend as Top
import ./solver_seen.bend as Sol2
import ../../../Shared/proofs/num.bend as Num
import ./terms.bend as Te

# The search over a page break, and the looks of the first page
# =============================================================
#
#   master    what the search leaves with the units k, it leaves with f of them, and then with the g others when it goes
#             on from any instance that differs in the looks only
#
# A value of the proposer can be used one time only. So this is not an equality: it says that Q holds of both runs, when
# it holds of all that they can come to.

def Asks() -> Data:
  List<&2, List<&2, List<&2, Word(8n)>>>



def Held(X: Type) -> Type:
  Maybe<&1, F.Held<X>>

# One step of two runs
# --------------------

def To(-X: Type, +c: V.Compiled, +d: V.Compiled, +qs: List<&2, S.Question>, -Q: Se.Two(X)) -> Type:
  @c2: V.Compiled -> @d2: V.Compiled -> @held2: Held(X) -> Se.Keeps(c, c2, qs) -> U.Kin(c, c2) -> U.Kin(d, d2) -> U.Near(c2, d2) -> Q(u => _ => Se.Made(X, c2, held2, u), u => _ => Se.Made(X, d2, held2, u))

def ask(~X: Type, ~ma: Mk.Maker<X>, o: T.Order, held: Held(X), +c: V.Compiled, +d: V.Compiled, -qs: List<&2, S.Question>, -Q: Se.Two(X), hg: @+ps: List<&2, Pr.Proposal> -> U.Near(T.Compiled.give(c, Se.Order.ks(o), ps), T.Compiled.give(d, Se.Order.ks(o), ps)), k: To(X, c, d, qs, Q)) ->
  Q(u => y => H.Of(~X, ~ma, T.Next.ask{c, u, o}, c, held, y), u => y => H.Of(~X, ~ma, T.Next.ask{d, u, o}, d, held, y)):
  match o:
    case T.Order{+ks, +filled, holes, n, ds}:
      {\{Tuple: x => +ps2 => (+tc = T.Turn.give(T.Turn.is_kept(Te.get.turns(c, ks)), Te.get.turns(c, ks), ps2); +td = T.Turn.give(T.Turn.is_kept(Te.get.turns(d, ks)), Te.get.turns(d, ks), ps2); k(T.Compiled.give(c, ks, ps2), T.Compiled.give(d, ks, ps2), Some{F.Held{x, ks, filled}}, Se.keeps_with(c, tc, qs), U.kin_with(c, tc), U.kin_with(d, td), hg(ps2))); \{}} : @r2: X & List<&2, Pr.Proposal> -> Q(u3 => _ => F.Step.asked(X, r2, c, ks, filled, u3), u3 => _ => F.Step.asked(X, r2, d, ks, filled, u3))}(Mk.propose(X, ma)(Mk.held(~X, ~ma, held, ks, filled, ds), holes, n))

def took(+x: T.Trial, +c: V.Compiled, +t: V.Turn, +cs: List<&2, Sl.Choice>, +goals: List<&2, Bk.Def>, +step: Nat, -rest: List<&2, V.Try>, +i: S.Instance) -> U.Kin(c, T.Compiled.tried(x, c, t, cs, goals, step, rest, i)):
  U.kin_judged(T.Trial.judge(x, T.Turn.ks(t), i, T.Turn.stay(t), T.Turn.split(t)), c, T.Turn.rest(t, rest), cs, goals, step)

# the turn t of c and the turn t2 of d come to the same
def goes(~X: Type, ~ma: Mk.Maker<X>, left: List<&2, V.Try>, +t: V.Turn, +t2: V.Turn, +c: V.Compiled, +d: V.Compiled, held: Held(X), -qs: List<&2, S.Question>, -Q: Se.Two(X),
  hv: @+cs: List<&2, Sl.Choice> -> @+goals: List<&2, Bk.Def> -> @+step: Nat -> @+rest: List<&2, V.Try> -> U.Near(U.Tries(t, c, cs, goals, step, rest), U.Tries(t2, d, cs, goals, step, rest)),
  ho: {T.Turn.order(t2, d) == T.Turn.order(t, c) : T.Order}, hg: @+ps: List<&2, Pr.Proposal> -> U.Near(T.Compiled.give(c, T.Turn.ks(t), ps), T.Compiled.give(d, T.Turn.ks(t), ps)), k: To(X, c, d, qs, Q)) ->
  Q(u => y => H.Of(~X, ~ma, Se.Goes(left, t, c, u), c, held, y), u => y => H.Of(~X, ~ma, Se.Goes(left, t2, d, u), d, held, y)):
  match left:
    case Con{V.Try{+cs, +goals, +step}, +rest}:
      +x = Te.trial.Try(c, cs, goals, step, t)
      +y = Te.trial.Try(d, cs, goals, step, t2)
      k(U.Tries(t, c, cs, goals, step, rest), U.Tries(t2, d, cs, goals, step, rest), held, Se.keeps_judged(T.Trial.judge(x, T.Turn.ks(t), V.Compiled.i(c), T.Turn.stay(t), T.Turn.split(t)), c, T.Turn.rest(t, rest), cs, goals, step, qs),
        took(x, c, t, cs, goals, step, rest, V.Compiled.i(c)), took(y, d, t2, cs, goals, step, rest, V.Compiled.i(d)), hv(cs, goals, step, rest))
    case Nil{}:
      +o = T.Turn.order(t, c)
      %Equal.sym(T.Order, T.Turn.order(t2, d), o, ho) : Q(u => y => H.Of(~X, ~ma, T.Next.ask{c, u, o}, c, held, y), u => y => H.Of(~X, ~ma, T.Next.ask{d, u, _}, d, held, y))
      ask(~X, ~ma, o, held, c, d, qs, Q, +ps => (%Equal.sym(List<&2, List<&2, Word(8n)>>, Se.Order.ks(o), T.Turn.ks(t), Se.order_ks(t, c)) : U.Near(T.Compiled.give(c, _, ps), T.Compiled.give(d, _, ps)); hg(ps)), k)

# the same turn of both
def goes_same(~X: Type, ~ma: Mk.Maker<X>, +t: V.Turn, +c: V.Compiled, +d: V.Compiled, held: Held(X), -qs: List<&2, S.Question>, -Q: Se.Two(X), +n: U.Near(c, d), k: To(X, c, d, qs, Q)) ->
  Q(u => y => H.Of(~X, ~ma, Se.Goes(T.Turn.left(t), t, c, u), c, held, y), u => y => H.Of(~X, ~ma, Se.Goes(T.Turn.left(t), t, d, u), d, held, y)):
  goes(~X, ~ma, T.Turn.left(t), t, t, c, d, held, qs, Q, cs => goals => step => rest => U.near_tries(t, c, d, cs, goals, step, rest, n), U.near_order(t, d, c, Equal.sym(V.Compiled, U.bare(c), U.bare(d), n)),
    ps => U.near_give(c, d, T.Turn.ks(t), ps, n), k)

def near_left(-c: V.Compiled, -e: V.Compiled, -d: V.Compiled, q: {e == c : V.Compiled}, n: U.Near(e, d)) -> U.Near(c, d):
  %q : U.Near(_, d)
  n

# the turn t of c, and of d after f units for it
def goes_later(~X: Type, ~ma: Mk.Maker<X>, +t: V.Turn, +c: V.Compiled, +d: V.Compiled, held: Held(X), +f: U32, -qs: List<&2, S.Question>, -Q: Se.Two(X), +e: {T.Turns.get(T.Compiled.turns(c), T.Turn.ks(t)) == t : V.Turn}, +n: U.Near(H.Later(c, t, f), d), k: To(X, c, d, qs, Q)) ->
  Q(u => y => H.Of(~X, ~ma, Se.Goes(T.Turn.left(t), t, c, u), c, held, y), u => y => H.Of(~X, ~ma, Se.Goes(T.Turn.left(t), T.Turn.pay(t, f), d, u), d, held, y)):
  +t7 = V.Compiled.i(c)
  +t4 = T.Turn.is_kept(t)
  +t1 = T.Turn.pay(t, f)
  -t5 = T.Compiled.with(c, t1)
  +l = H.Later(c, t, f)
  +u = t1
  goes(~X, ~ma, T.Turn.left(t), t, u, c, d, held, qs, Q,
    +cs => +goals => +step => +rest => near_left(U.Tries(t, c, cs, goals, step, rest), U.Tries(u, l, cs, goals, step, rest), U.Tries(u, d, cs, goals, step, rest), (+x = Te.trial.Try(c, cs, goals, step, t); -t9 = T.Compiled.tried(x, c, t, cs, goals, step, rest, t7); %Equal.sym(T.Trial, T.Compiled.trial(t5, V.Try{cs, goals, step}, T.Turn.filled(t1), T.Turn.ks(t1)), x, Se.trial_paid(c, V.Try{cs, goals, step}, t, t1, f)) : {T.Compiled.tried(_, t5, t1, cs, goals, step, rest, V.Compiled.i(t5)) == t9 : V.Compiled}; %Equal.sym(S.Instance, V.Compiled.i(t5), t7, {\{V.Compiled: _ => _ => _ => _ => _ => _ => _ => _ => {==}; \{}} : @c2: V.Compiled -> {V.Compiled.i(T.Compiled.with(c2, t1)) == V.Compiled.i(c2) : S.Instance}}(c)) : {T.Compiled.tried(x, t5, t1, cs, goals, step, rest, _) == t9 : V.Compiled}; {\{V.Turn: +ks => filled => n => m => left => hints => paid => +stay => +split => Se.judged_paid(T.Trial.judge(x, ks, t7, stay, split), c, V.Turn{ks, filled, n, m, left, hints, paid, stay, split}, f, cs, goals, step, rest); \{}} : @t2: V.Turn -> {T.Compiled.tried(x, T.Compiled.with(c, T.Turn.pay(t2, f)), T.Turn.pay(t2, f), cs, goals, step, rest, t7) == T.Compiled.tried(x, c, t2, cs, goals, step, rest, t7) : V.Compiled}}(t)), U.near_tries(u, l, d, cs, goals, step, rest, n)),
    (%Se.order_paid(t, c, u, f) : {T.Turn.order(u, d) == _ : T.Order}; U.near_order(u, d, l, Equal.sym(V.Compiled, U.bare(l), U.bare(d), n))),
    +ps => (-t8 = T.Turn.give(t4, t, ps); near_left(T.Compiled.give(c, T.Turn.ks(t), ps), T.Compiled.give(l, T.Turn.ks(t), ps), T.Compiled.give(d, T.Turn.ks(t), ps), (+ks = T.Turn.ks(t); +u = t1; -t6 = T.Compiled.with(c, u); %Equal.sym(V.Turn, T.Turns.get(T.Compiled.turns(t6), ks), u, {\{V.Compiled: _ => _ => _ => _ => _ => _ => _ => turns => Sol.get_put_same(turns, u, ks, (%Equal.sym(Se.Names(), T.Turn.ks(u), ks, Sol.pay_ks(t, f)) : K.Yes(V.Names.same(_, ks)); Sol2.same_refl(ks))); \{}} : @c2: V.Compiled -> {T.Turns.get(T.Compiled.turns(T.Compiled.with(c2, u)), ks) == u : V.Turn}}(c)) : {T.Compiled.with(t6, T.Turn.give(T.Turn.is_kept(_), _, ps)) == T.Compiled.give(c, ks, ps) : V.Compiled}; %Equal.sym(V.Turn, Te.get.turns(c, ks), t, e) : {T.Compiled.with(t6, T.Turn.give(T.Turn.is_kept(u), u, ps)) == T.Compiled.with(c, T.Turn.give(T.Turn.is_kept(_), _, ps)) : V.Compiled}; %Equal.sym(Bool, T.Turn.is_kept(u), t4, Se.kept_paid(t, f)) : {T.Compiled.with(t6, T.Turn.give(_, u, ps)) == T.Compiled.with(c, t8) : V.Compiled}; %Equal.sym(V.Turn, T.Turn.give(t4, u, ps), t8, {\{True: \{V.Turn: _ => _ => _ => _ => _ => _ => _ => _ => _ => {==}; \{}}; \{False: \{V.Turn: _ => _ => _ => _ => _ => _ => _ => _ => _ => {==}; \{}}; \{}}} : @kept2: Bool -> @t2: V.Turn -> {T.Turn.give(kept2, T.Turn.pay(t2, f), ps) == T.Turn.give(kept2, t2, ps) : V.Turn}}(t4, t)) : {T.Compiled.with(t6, _) == T.Compiled.with(c, t8) : V.Compiled}; Se.with_with(c, ks, u, t8, Sol.pay_ks(t, f), {\{True: \{V.Turn: _ => _ => _ => _ => _ => _ => _ => _ => _ => {==}; \{}}; \{False: \{V.Turn: _ => _ => _ => _ => _ => _ => _ => _ => _ => {==}; \{}}; \{}}} : @kept3: Bool -> @t3: V.Turn -> {T.Turn.ks(T.Turn.give(kept3, t3, ps)) == T.Turn.ks(t3) : Se.Names()}}(t4, t))), U.near_give(l, d, T.Turn.ks(t), ps, n))), k)

# Two runs with the same fuel
# ---------------------------

# what two runs come to
def Fin(-X: Type, -c: V.Compiled, -d: V.Compiled, -R: F.Step<X> -> F.Step<X> -> Type) -> Type:
  @c2: V.Compiled -> @d2: V.Compiled -> @held2: Held(X) -> U.Kin(c, c2) -> U.Kin(d, d2) -> U.Near(c2, d2) -> @-u: U32 -> @-v: U32 -> R(F.Step{c2, held2, u, False{}}, F.Step{d2, held2, v, False{}})

# a step went on with less fuel, or it is the last one
type Left<-u: U32, -u2: U32, -more: Bool> is Data:
  Left.goes{em: {U32.is_lt(0, u2) == more : Bool}, le: K.Yes(Nat.is_le(1n+U32.to_nat(u2), U32.to_nat(u)))}
  Left.stops{h: K.No(more)}

def Goes(-X: Type, -c: V.Compiled, -d: V.Compiled, -u: U32, -R: F.Step<X> -> F.Step<X> -> Type) -> Type:
  @c2: V.Compiled -> @d2: V.Compiled -> @held2: Held(X) -> @u2: U32 -> @more: Bool -> U.Kin(c, c2) -> U.Kin(d, d2) -> U.Near(c2, d2) -> Left<u, u2, more> -> R(F.Step{c2, held2, u2, more}, F.Step{d2, held2, u2, more})

def each_if(~X: Type, ~ma: Mk.Maker<X>, b: Bool, +need: U32, +t: V.Turn, +c: V.Compiled, +d: V.Compiled, held: Held(X), +u: U32, -R: F.Step<X> -> F.Step<X> -> Type, eb: {U32.is_le(need, u) == b : Bool}, h1: K.Yes(Nat.is_le(1n, U32.to_nat(need))), +n: U.Near(c, d), k: Goes(X, c, d, u, R)) ->
  R(H.Of(~X, ~ma, Se.Act(b, t, c, need, u), c, held, u), H.Of(~X, ~ma, Se.Act(b, t, d, need, u), d, held, u)):
  match b:
    case True{}:
      goes_same(~X, ~ma, t, c, d, held, Nil{}, A => B => R(A(U32.sub(u, need), u), B(U32.sub(u, need), u)), n, c2 => d2 => held2 => _ => kc => kd => n2 => k(c2, d2, held2, U32.sub(u, need), U32.is_lt(0, U32.sub(u, need)), kc, kd, n2, Left.goes{{==}, H.less(need, u, h1, eb)}))
    case False{}:
      k(T.Compiled.with(c, T.Turn.pay(t, u)), T.Compiled.with(d, T.Turn.pay(t, u)), held, 0, b, U.kin_with(c, T.Turn.pay(t, u)), U.kin_with(d, T.Turn.pay(t, u)), U.near_with(c, d, T.Turn.pay(t, u), n), Left.stops{{==}})

def each_at(~X: Type, ~ma: Mk.Maker<X>, m: Maybe<&2, V.Turn>, +making: U32, +c: V.Compiled, +d: V.Compiled, held: Held(X), +asks: Asks(), +u: U32, -R: F.Step<X> -> F.Step<X> -> Type, +n: U.Near(c, d), +e: {T.Turns.pick(asks, T.Compiled.turns(c)) == m : Maybe<&2, V.Turn>}, k: Goes(X, c, d, u, R)) ->
  R(H.Of(~X, ~ma, H.Next(~Mk.steps(X, ma), making, c, asks, u), c, held, u), H.Of(~X, ~ma, H.Next(~Mk.steps(X, ma), making, d, asks, u), d, held, u)):
  match m:
    case None{}:
      -t1 = H.Next(~Mk.steps(X, ma), making, d, asks, u)
      +e2 : {T.Turns.pick(asks, T.Compiled.turns(d)) == m : Maybe<&2, V.Turn>} = (%U.near_turns(c, d, n) : {T.Turns.pick(asks, _) == m : Maybe<&2, V.Turn>}; e)
      %Equal.sym(T.Next, H.Next(~Mk.steps(X, ma), making, c, asks, u), T.Next.done{}, H.next_none(~Mk.steps(X, ma), making, c, asks, u, e)) : R(H.Of(~X, ~ma, _, c, held, u), H.Of(~X, ~ma, t1, d, held, u))
      %Equal.sym(T.Next, t1, T.Next.done{}, H.next_none(~Mk.steps(X, ma), making, d, asks, u, e2)) : R(F.Step{c, held, u, False{}}, H.Of(~X, ~ma, _, d, held, u))
      k(c, d, held, u, False{}, {==}, {==}, n, Left.stops{{==}})
    case Some{+t}:
      -t3 = H.Next(~Mk.steps(X, ma), making, d, asks, u)
      +a = H.Need(~Mk.steps(X, ma), making, t, c)
      -t2 = Se.Act(U32.is_le(a, u), t, c, a, u)
      +e2 : {T.Turns.pick(asks, T.Compiled.turns(d)) == m : Maybe<&2, V.Turn>} = (%U.near_turns(c, d, n) : {T.Turns.pick(asks, _) == m : Maybe<&2, V.Turn>}; e)
      %Equal.sym(T.Next, H.Next(~Mk.steps(X, ma), making, c, asks, u), t2, H.next_some(~Mk.steps(X, ma), making, c, asks, u, t, e)) : R(H.Of(~X, ~ma, _, c, held, u), H.Of(~X, ~ma, t3, d, held, u))
      %Equal.sym(T.Next, t3, Se.Act(U32.is_le(H.Need(~Mk.steps(X, ma), making, t, d), u), t, d, H.Need(~Mk.steps(X, ma), making, t, d), u), H.next_some(~Mk.steps(X, ma), making, d, asks, u, t, e2)) : R(H.Of(~X, ~ma, t2, c, held, u), H.Of(~X, ~ma, _, d, held, u))
      %U.near_need(~Mk.steps(X, ma), making, t, c, d, n) : R(H.Of(~X, ~ma, t2, c, held, u), H.Of(~X, ~ma, Se.Act(U32.is_le(_, u), t, d, _, u), d, held, u))
      each_if(~X, ~ma, U32.is_le(a, u), a, t, c, d, held, u, R, {==}, H.need_one(~Mk.steps(X, ma), making, t, c), n, k)

# R holds of a step of both, when it holds of each one that they can come to
def each(~X: Type, ~ma: Mk.Maker<X>, +c: V.Compiled, +d: V.Compiled, held: Held(X), +asks: Asks(), +u: U32, -R: F.Step<X> -> F.Step<X> -> Type, +n: U.Near(c, d), k: Goes(X, c, d, u, R)) ->
  R(Mk.step(~X, ~ma, c, held, asks, u), Mk.step(~X, ~ma, d, held, asks, u)):
  match held:
    case None{}:
      %U.near_count(c, d, n) : R(H.Of(~X, ~ma, H.Next(~Mk.steps(X, ma), F.Compiled.count(c), c, asks, u), c, held, u), H.Of(~X, ~ma, H.Next(~Mk.steps(X, ma), _, d, asks, u), d, held, u))
      each_at(~X, ~ma, T.Turns.pick(asks, T.Compiled.turns(c)), F.Compiled.count(c), c, d, held, asks, u, R, n, {==}, k)
    case Some{_}:
      each_at(~X, ~ma, T.Turns.pick(asks, T.Compiled.turns(c)), 0, c, d, held, asks, u, R, n, {==}, k)

def both_stop(~X: Type, ~ma: Mk.Maker<X>, m1: Nat, m2: Nat, -b: Bool, -qs: List<&2, S.Question>, -asks: Asks(), -n: Nat, c: V.Compiled, d: V.Compiled, held: Held(X), -u: U32, +h: K.No(b), -R: F.Step<X> -> F.Step<X> -> Type, kc: U.Near(c, d), fin: Fin(X, c, d, R)) ->
  R(H.Go(~X, ~ma, m1, qs, asks, n, F.Step{c, held, u, b}), H.Go(~X, ~ma, m2, qs, asks, n, F.Step{d, held, u, b})):
  -t1 = H.Go(~X, ~ma, m2, qs, asks, n, F.Step{d, held, u, False{}})
  %Equal.sym(Bool, b, False{}, h) : R(H.Go(~X, ~ma, m1, qs, asks, n, F.Step{c, held, u, _}), H.Go(~X, ~ma, m2, qs, asks, n, F.Step{d, held, u, _}))
  %Equal.sym(F.Step<X>, H.Go(~X, ~ma, m1, qs, asks, n, F.Step{c, held, u, False{}}), F.Step{c, held, u, False{}}, H.go_stop(~X, ~ma, m1, qs, asks, n, c, held, u)) : R(_, t1)
  %Equal.sym(F.Step<X>, t1, F.Step{d, held, u, False{}}, H.go_stop(~X, ~ma, m2, qs, asks, n, d, held, u)) : R(F.Step{c, held, u, False{}}, _)
  fin(c, d, held, {==}, {==}, kc, u, u)

def fin_then(-X: Type, -c: V.Compiled, -d: V.Compiled, -c2: V.Compiled, -d2: V.Compiled, -R: F.Step<X> -> F.Step<X> -> Type, kc: U.Kin(c, c2), kd: U.Kin(d, d2), fin: Fin(X, c, d, R)) -> Fin(X, c2, d2, R):
  c3 => d3 => held3 => kc3 => kd3 => n3 => u => v => fin(c3, d3, held3, U.kin_then(c, c2, c3, kc, kc3), U.kin_then(d, d2, d3, kd, kd3), n3, u, v)

# there are steps for all the fuel, or the last step is done
type Room<-u: U32, -more: Bool, -m1: Nat, -m2: Nat> is Data:
  Room.goes{em: {U32.is_lt(0, u) == more : Bool}, h1: K.Yes(Nat.is_le(U32.to_nat(u), m1)), h2: K.Yes(Nat.is_le(U32.to_nat(u), m2))}
  Room.stops{h: K.No(more)}

# the steps of c and of d come to the same, with any number of steps that the fuel can pay
def near_run(~X: Type, ~ma: Mk.Maker<X>, m1: Nat, m2: Nat, more: Bool, +qs: List<&2, S.Question>, +asks: Asks(), +n: Nat, +c: V.Compiled, +d: V.Compiled, held: Held(X), +u: U32, -R: F.Step<X> -> F.Step<X> -> Type, room: Room<u, more, m1, m2>, +nr: U.Near(c, d), fin: Fin(X, c, d, R)) ->
  R(H.Go(~X, ~ma, m1, qs, asks, n, F.Step{c, held, u, more}), H.Go(~X, ~ma, m2, qs, asks, n, F.Step{d, held, u, more})):
  match m1 m2 more room:
    case +m1 +m2 more Room.stops{h}:
      both_stop(~X, ~ma, m1, m2, more, qs, asks, n, c, d, held, u, h, R, nr, fin)
    case 0n +m2 more Room.goes{+em, +h1, _}:
      both_stop(~X, ~ma, 0n, m2, more, qs, asks, n, c, d, held, u, (%em : K.No(_); H.no_fuel(u, h1)), R, nr, fin)
    case 1n++m1 0n more Room.goes{+em, _, +h2}:
      both_stop(~X, ~ma, 1n+m1, 0n, more, qs, asks, n, c, d, held, u, (%em : K.No(_); H.no_fuel(u, h2)), R, nr, fin)
    case 1n++m1 1n++m2 False{} Room.goes{_, _, _}:
      both_stop(~X, ~ma, 1n+m1, 1n+m2, more, qs, asks, n, c, d, held, u, {==}, R, nr, fin)
    case 1n++m1 1n++m2 True{} Room.goes{_, +h1, +h2}:
      +now = F.Compiled.found(c)
      +asks2 = F.Asks.now(Nat.is_eq(n, now), asks, c, qs)
      -t1 = H.Go(~X, ~ma, m1, qs, asks2, now, Mk.step(~X, ~ma, c, held, asks2, u))
      %U.near_found(c, d, nr) :
        R(t1, H.Go(~X, ~ma, m2, qs, F.Asks.now(Nat.is_eq(n, _), asks, d, qs), _, Mk.step(~X, ~ma, d, held, F.Asks.now(Nat.is_eq(n, _), asks, d, qs), u)))
      %By.bool(Nat.is_eq(n, now), b => {F.Asks.now(b, asks, c, qs) == F.Asks.now(b, asks, d, qs) : Asks()}, {==}, U.near_asks(c, d, qs, nr)) :
        R(t1, H.Go(~X, ~ma, m2, qs, _, now, Mk.step(~X, ~ma, d, held, _, u)))
      each(~X, ~ma, c, d, held, asks2, u, x => y => R(H.Go(~X, ~ma, m1, qs, asks2, now, x), H.Go(~X, ~ma, m2, qs, asks2, now, y)), nr,
        +c2 => +d2 => held2 => +u2 => more2 => kc => kd => n2 => l => near_run(~X, ~ma, m1, m2, more2, qs, asks2, now, c2, d2, held2, u2, R, {\{Left.goes: em2 => +le => Room.goes{em2, K.le.trans(1n+U32.to_nat(u2), U32.to_nat(u), 1n+m1, le, h1), K.le.trans(1n+U32.to_nat(u2), U32.to_nat(u), 1n+m2, le, h2)}; \{Left.stops: h3 => Room.stops{h3}; \{}}} : @l2: Left<u, u2, more2> -> Room<u2, more2, m1, m2>}(l), n2, fin_then(X, c, d, c2, d2, R, kc, kd, fin)))

# What is left for the second part
# --------------------------------

# with the units g from any d that is near c2, the search comes to what the run x came to
def Tail(~X: Type, ~ma: Mk.Maker<X>, +qs: List<&2, S.Question>, +g: U32, x: F.Step<X>, +c2: V.Compiled, held2: Held(X)) -> Type:
  @+mg: Nat -> K.Yes(Nat.is_le(U32.to_nat(g), mg)) -> @+d: V.Compiled -> U.Near(c2, d) -> @-R: (F.Step<X> -> F.Step<X> -> Type) -> Fin(X, c2, d, R) -> R(x, H.Run(~X, ~ma, mg, d, held2, qs, g))

# the second part begins where the first one does
def tail_all(~X: Type, ~ma: Mk.Maker<X>, +mk: Nat, +qs: List<&2, S.Question>, +g: U32, +c: V.Compiled, held: Held(X), +hk: K.Yes(Nat.is_le(U32.to_nat(g), mk))) -> Tail(~X, ~ma, qs, g, H.Run(~X, ~ma, mk, c, held, qs, g), c, held):
  +mg => hg => +d => +n => R => fin =>
    (%U.near_asks(c, d, qs, n) : R(H.Run(~X, ~ma, mk, c, held, qs, g), H.Go(~X, ~ma, mg, qs, _, F.Compiled.found(d), Se.Made(X, d, held, g)));
     %U.near_found(c, d, n) : R(H.Run(~X, ~ma, mk, c, held, qs, g), H.Go(~X, ~ma, mg, qs, T.Compiled.asks(c, qs), _, Se.Made(X, d, held, g)));
     near_run(~X, ~ma, mk, mg, U32.is_lt(0, g), qs, T.Compiled.asks(c, qs), F.Compiled.found(c), c, d, held, g, R, Room.goes{{==}, hk, hg}, n, fin))

def near_pick(+c: V.Compiled, +d: V.Compiled, +qs: List<&2, S.Question>, -m: Maybe<&2, V.Turn>, +n: U.Near(c, d), e: {Te.pick.asks(c, qs) == m : Maybe<&2, V.Turn>}) -> {Te.pick.asks(d, qs) == m : Maybe<&2, V.Turn>}:
  %U.near_asks(c, d, qs, n) : {T.Turns.pick(_, T.Compiled.turns(d)) == m : Maybe<&2, V.Turn>}
  %U.near_turns(c, d, n) : {T.Turns.pick(T.Compiled.asks(c, qs), _) == m : Maybe<&2, V.Turn>}
  e

# the first part does not pay for the step
def Waits(~X: Type, ~ma: Mk.Maker<X>, +mk: Nat, +making: U32, +t: V.Turn, +c: V.Compiled, held: Held(X), +qs: List<&2, S.Question>, +k: U32) -> F.Step<X>:
  H.Go(~X, ~ma, mk, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), H.Of(~X, ~ma, Se.Act(U32.is_le(H.Need(~Mk.steps(X, ma), making, t, c), k), t, c, H.Need(~Mk.steps(X, ma), making, t, c), k), c, held, k))

def later_need(~steps: U32 -> U32, +making: U32, +t: V.Turn, +c: V.Compiled, +d: V.Compiled, +f: U32, n: U.Near(H.Later(c, t, f), d)) -> {H.Need(~steps, making, T.Turn.pay(t, f), d) == T.U32.less(H.PriceOf(~steps, making, t, c), U32.add(T.Turn.paid(t), f)) : U32}:
  %U.near_need(~steps, making, T.Turn.pay(t, f), H.Later(c, t, f), d, n) : {_ == T.U32.less(H.PriceOf(~steps, making, t, c), U32.add(T.Turn.paid(t), f)) : U32}
  Se.need_paid(t, c, T.Turn.pay(t, f), f, n => F.Turn.price(~steps, making, n))

def paid_second(~X: Type, ~ma: Mk.Maker<X>, b: Bool, +mg: Nat, +mk: Nat, +making: U32, +t: V.Turn, +c: V.Compiled, +d: V.Compiled, held: Held(X), +qs: List<&2, S.Question>, +f: U32, +g: U32, +k: U32, +ek: Fu.Sum(k, f, g), +hf: K.No(U32.is_le(H.Need(~Mk.steps(X, ma), making, t, c), f)), +eb: {U32.is_le(H.Need(~Mk.steps(X, ma), making, t, c), k) == b : Bool},
  +e: {T.Turns.get(T.Compiled.turns(c), T.Turn.ks(t)) == t : V.Turn}, +hg: K.Yes(Nat.is_le(U32.to_nat(g), 1n+mg)), +hk: K.Yes(Nat.is_le(U32.to_nat(k), 1n+mk)), +n: U.Near(H.Later(c, t, f), d), -R: F.Step<X> -> F.Step<X> -> Type, fin: Fin(X, H.Later(c, t, f), d, R)) ->
  R(H.Go(~X, ~ma, mk, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), H.Of(~X, ~ma, Se.Act(b, t, c, H.Need(~Mk.steps(X, ma), making, t, c), k), c, held, k)),
    H.Go(~X, ~ma, mg, qs, T.Compiled.asks(d, qs), F.Compiled.found(d), H.Of(~X, ~ma, Se.Act(b, T.Turn.pay(t, f), d, H.Need(~Mk.steps(X, ma), making, T.Turn.pay(t, f), d), g), d, held, g))):
  match b:
    case True{}:
      -t8 = Nat.add(Fu.n(f), Fu.n(g))
      -t4 = T.Compiled.asks(d, qs)
      +t3 = T.Turn.pay(t, f)
      +t2 = T.Compiled.asks(c, qs)
      +p = H.PriceOf(~Mk.steps(X, ma), making, t, c)
      +q = T.Turn.paid(t)
      +t6 = T.U32.less(p, U32.add(q, f))
      +a = H.Need(~Mk.steps(X, ma), making, t, c)
      -t7 = H.Of(~X, ~ma, Se.Goes(T.Turn.left(t), t3, d, U32.sub(k, a)), d, held, g)
      -t1 = H.Go(~X, ~ma, mk, qs, t2, F.Compiled.found(c), H.Of(~X, ~ma, Se.Goes(T.Turn.left(t), t, c, U32.sub(k, a)), c, held, k))
      +l = H.Later(c, t, f)
      +a2 = H.Need(~Mk.steps(X, ma), making, t3, d)
      +es : {U32.sub(g, a2) == U32.sub(k, a) : U32} = (%Equal.sym(U32, a2, t6, later_need(~Mk.steps(X, ma), making, t, c, d, f, n)) : {U32.sub(g, _) == U32.sub(k, a) : U32}; (+a = T.U32.less(p, q); +b = t6; -t5 = Nat.sub(Fu.n(g), Fu.n(b)); Top.to_inj(U32.sub(g, b), U32.sub(k, a), (%Equal.sym(Nat, Fu.n(U32.sub(g, b)), t5, Fu.sub_is(g, b, (%Equal.sym(Bool, U32.is_le(b, g), U32.is_le(a, k), Fu.enough_after(p, q, f, g, k, ek, hf)) : K.Yes(_); eb))) : {_ == Fu.n(U32.sub(k, a)) : Nat}; %Equal.sym(Nat, Fu.n(U32.sub(k, a)), Nat.sub(Fu.n(k), Fu.n(a)), Fu.sub_is(k, a, eb)) : {t5 == _ : Nat}; %Equal.sym(Nat, Fu.n(k), t8, ek) : {t5 == Nat.sub(_, Fu.n(a)) : Nat}; %Equal.sym(Nat, Fu.n(a), Nat.add(Fu.n(f), Fu.n(b)), Fu.need_after(p, q, f, hf)) : {t5 == Nat.sub(t8, _) : Nat}; Equal.sym(Nat, Nat.sub(t8, Nat.add(Fu.n(f), Fu.n(b))), t5, Fu.take_add(Fu.n(f), Fu.n(g), Fu.n(b)))))))
      +e2 : K.Yes(U32.is_le(a2, g)) = (%Equal.sym(U32, a2, t6, later_need(~Mk.steps(X, ma), making, t, c, d, f, n)) : K.Yes(U32.is_le(_, g)); %Equal.sym(Bool, U32.is_le(t6, g), U32.is_le(a, k), Fu.enough_after(p, q, f, g, k, ek, hf)) : K.Yes(_); eb)
      +ea : {t4 == t2 : Asks()} = Equal.trans(Asks(), t4, T.Compiled.asks(l, qs), t2, Equal.sym(Asks(), T.Compiled.asks(l, qs), t4, U.near_asks(l, d, qs, n)), H.with_asks(c, t3, qs))
      +en : {F.Compiled.found(d) == F.Compiled.found(c) : Nat} = Equal.trans(Nat, F.Compiled.found(d), F.Compiled.found(l), F.Compiled.found(c), Equal.sym(Nat, F.Compiled.found(l), F.Compiled.found(d), U.near_found(l, d, n)), H.with_found(c, t3))
      %Equal.sym(U32, U32.sub(g, a2), U32.sub(k, a), es) :
        R(t1,
          H.Go(~X, ~ma, mg, qs, t4, F.Compiled.found(d), H.Of(~X, ~ma, Se.Goes(T.Turn.left(t3), t3, d, _), d, held, g)))
      %Equal.sym(List<&2, V.Try>, T.Turn.left(t3), T.Turn.left(t), Se.left_paid(t, f)) :
        R(t1,
          H.Go(~X, ~ma, mg, qs, t4, F.Compiled.found(d), H.Of(~X, ~ma, Se.Goes(_, t3, d, U32.sub(k, a)), d, held, g)))
      %Equal.sym(Asks(), t4, t2, ea) :
        R(t1,
          H.Go(~X, ~ma, mg, qs, _, F.Compiled.found(d), t7))
      %Equal.sym(Nat, F.Compiled.found(d), F.Compiled.found(c), en) :
        R(t1,
          H.Go(~X, ~ma, mg, qs, t2, _, t7))
      goes_later(~X, ~ma, t, c, d, held, f, qs,
        A => B => R(H.Go(~X, ~ma, mk, qs, t2, F.Compiled.found(c), A(U32.sub(k, a), k)), H.Go(~X, ~ma, mg, qs, t2, F.Compiled.found(c), B(U32.sub(k, a), g))), e, n,
        +c2 => +d2 => held2 => _ => kc => kd => +n2 =>
          near_run(~X, ~ma, mk, mg, U32.is_lt(0, U32.sub(k, a)), qs, t2, F.Compiled.found(c), c2, d2, held2, U32.sub(k, a), R,
            Room.goes{{==}, Fu.step_less(a, k, mk, eb, H.need_one(~Mk.steps(X, ma), making, t, c), hk), (%es : K.Yes(Nat.is_le(U32.to_nat(_), mg)); Fu.step_less(a2, g, mg, e2, H.need_one(~Mk.steps(X, ma), making, t3, d), hg))}, n2,
            fin_then(X, l, d, c2, d2, R, U.kin_then(l, c, c2, Equal.sym(V.Compiled, U.core(c), U.core(l), U.kin_with(c, t3)), kc), kd, fin)))
    case False{}:
      -t11 = H.Later(c, t, k)
      +t10 = T.Turn.pay(t, f)
      +l = H.Later(c, t, f)
      +u = t10
      -t9 = H.Go(~X, ~ma, mg, qs, T.Compiled.asks(d, qs), F.Compiled.found(d), H.Of(~X, ~ma, Se.Act(b, u, d, H.Need(~Mk.steps(X, ma), making, u, d), g), d, held, g))
      +v = T.Turn.pay(u, g)
      %Equal.sym(F.Step<X>, H.Go(~X, ~ma, mk, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), H.Of(~X, ~ma, Se.Act(b, t, c, H.Need(~Mk.steps(X, ma), making, t, c), k), c, held, k)), F.Step{t11, held, 0, b},
          H.wait_stops(~X, ~ma, mk, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), t, c, H.Need(~Mk.steps(X, ma), making, t, c), held, k, b, {==})) :
        R(_, t9)
      %Equal.sym(F.Step<X>, t9, F.Step{H.Later(d, u, g), held, 0, b},
          H.wait_stops(~X, ~ma, mg, qs, T.Compiled.asks(d, qs), F.Compiled.found(d), u, d, H.Need(~Mk.steps(X, ma), making, u, d), held, g, b, {==})) :
        R(F.Step{t11, held, 0, b}, _)
      %{(%Equal.sym(V.Turn, T.Turn.pay(t10, g), T.Turn.pay(t, k), Se.pay_twice(t, f, g, k, Fu.paid_after(H.PriceOf(~Mk.steps(X, ma), making, t, c), T.Turn.paid(t), f, g, k, ek, hf, eb))) : {T.Compiled.with(H.Later(c, t, f), _) == t11 : V.Compiled}; Se.with_with(c, T.Turn.ks(t), t10, T.Turn.pay(t, k), Sol.pay_ks(t, f), Sol.pay_ks(t, k))) : {H.Later(H.Later(c, t, f), t10, g) == t11 : V.Compiled}} : R(F.Step{_, held, 0, b}, F.Step{H.Later(d, u, g), held, 0, b})
      fin(T.Compiled.with(l, v), T.Compiled.with(d, v), held, U.kin_with(l, v), U.kin_with(d, v), U.near_with(l, d, v, n), 0, 0)

def second(~X: Type, ~ma: Mk.Maker<X>, mg: Nat, more: Bool, +mk: Nat, +making: U32, +t: V.Turn, +c: V.Compiled, +d: V.Compiled, held: Held(X), +qs: List<&2, S.Question>, +f: U32, +g: U32, +k: U32, +ek: Fu.Sum(k, f, g), +hf: K.No(U32.is_le(H.Need(~Mk.steps(X, ma), making, t, c), f)), +em: {U32.is_lt(0, g) == more : Bool},
  +e: {Te.pick.asks(c, qs) == Some{t} : Maybe<&2, V.Turn>}, +hg: K.Yes(Nat.is_le(U32.to_nat(g), mg)), +hk: K.Yes(Nat.is_le(U32.to_nat(k), 1n+mk)), st: H.Steps(~X, ~ma, making, c, held), +n: U.Near(H.Later(c, t, f), d), -R: F.Step<X> -> F.Step<X> -> Type, fin: Fin(X, H.Later(c, t, f), d, R)) ->
  R(Waits(~X, ~ma, mk, making, t, c, held, qs, k), H.Run(~X, ~ma, mg, d, held, qs, g)):
  match mg more:
    case +mg False{}:
      %Equal.sym(F.Step<X>, H.Run(~X, ~ma, mg, d, held, qs, g), F.Step{d, held, g, more}, H.run_stop(~X, ~ma, mg, d, held, qs, g, em)) : R(Waits(~X, ~ma, mk, making, t, c, held, qs, k), _)
      %Top.to_inj(f, k, Equal.sym(Nat, U32.to_nat(k), U32.to_nat(f), (%H.add_zero(U32.to_nat(f), U32.to_nat(g), H.is_zero(g, em)) : {U32.to_nat(k) == _ : Nat}; ek))) : R(Waits(~X, ~ma, mk, making, t, c, held, qs, _), F.Step{d, held, g, more})
      %Equal.sym(F.Step<X>, Waits(~X, ~ma, mk, making, t, c, held, qs, f), F.Step{H.Later(c, t, f), held, 0, more}, H.wait_stops(~X, ~ma, mk, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), t, c, H.Need(~Mk.steps(X, ma), making, t, c), held, f, U32.is_le(H.Need(~Mk.steps(X, ma), making, t, c), f), hf)) :
        R(_, F.Step{d, held, g, more})
      fin(H.Later(c, t, f), d, held, {==}, {==}, n, 0, g)
    case 0n True{}:
      H.clash(R(Waits(~X, ~ma, mk, making, t, c, held, qs, k), H.Run(~X, ~ma, 0n, d, held, qs, g)), U32.is_lt(0, g), H.no_fuel(g, hg), em)
    case 1n++mg True{}:
      +t6 = H.Later(c, t, f)
      +t4 = T.Compiled.turns(c)
      +t3 = T.Compiled.asks(c, qs)
      +t2 = T.Turn.pay(t, f)
      -t1 = Waits(~X, ~ma, mk, making, t, c, held, qs, k)
      +l = t6
      +u = t2
      +asks = T.Compiled.asks(d, qs)
      -t5 = H.Next(~Mk.steps(X, ma), making, d, asks, g)
      +a = H.Need(~Mk.steps(X, ma), making, t, c)
      +a2 = H.Need(~Mk.steps(X, ma), making, u, d)
      %Equal.sym(F.Step<X>, H.Run(~X, ~ma, 1n+mg, d, held, qs, g), H.Go(~X, ~ma, mg, qs, asks, F.Compiled.found(d), Mk.step(~X, ~ma, d, held, asks, g)), H.run_step(~X, ~ma, mg, d, held, qs, g, em)) :
        R(t1, _)
      %Equal.sym(F.Step<X>, Mk.step(~X, ~ma, d, held, asks, g), H.Of(~X, ~ma, t5, d, held, g),
          st(d, (%U.near_count(l, d, n) : {_ == F.Compiled.count(c) : U32}; H.with_count(c, u)), asks, g)) :
        R(t1, H.Go(~X, ~ma, mg, qs, asks, F.Compiled.found(d), _))
      %Equal.sym(T.Next, t5, Se.Act(U32.is_le(a2, g), u, d, a2, g), H.next_some(~Mk.steps(X, ma), making, d, asks, g, u, near_pick(l, d, qs, Some{u}, n, (%Equal.sym(H.Asks(), T.Compiled.asks(t6, qs), t3, H.with_asks(c, t2, qs)) : {T.Turns.pick(_, T.Compiled.turns(t6)) == Some{t2} : Maybe<&2, V.Turn>}; %Equal.sym(List<&2, V.Turn>, T.Compiled.turns(t6), T.Turns.put(t4, t2), {\{V.Compiled: _ => _ => _ => _ => _ => _ => _ => _ => {==}; \{}} : @c2: V.Compiled -> {T.Compiled.turns(T.Compiled.with(c2, t2)) == T.Turns.put(T.Compiled.turns(c2), t2) : List<&2, V.Turn>}}(c)) : {T.Turns.pick(t3, _) == Some{t2} : Maybe<&2, V.Turn>}; (-t2 = T.Turn.pay(t, f); +js = T.Turn.ks(t); -t1 = Sol.Paid.maybe(T.Turns.pick(t3, t4), js, f); +hg : {T.Turns.get(t4, js) == t : V.Turn} = (%e : Sol.Kept(_, t4); Sol.pick_kept(t3, t4)); +p = Sol.pick_paid(t3, t4, js, f); +q : {T.Turns.pick(t3, T.Turns.put(t4, t2)) == t1 : Maybe<&2, V.Turn>} = (%hg : {T.Turns.pick(t3, T.Turns.put(t4, T.Turn.pay(_, f))) == t1 : Maybe<&2, V.Turn>}; p); %Equal.sym(Maybe<&2, V.Turn>, T.Turns.pick(t3, T.Turns.put(t4, t2)), t1, q) : {_ == Some{t2} : Maybe<&2, V.Turn>}; %Equal.sym(Maybe<&2, V.Turn>, T.Turns.pick(t3, t4), Some{t}, e) : {Sol.Paid.maybe(_, js, f) == Some{t2} : Maybe<&2, V.Turn>}; %Equal.sym(Bool, V.Names.same(js, js), True{}, Sol2.same_refl(js)) : {Some{Sol.Pay(_, t, f)} == Some{t2} : Maybe<&2, V.Turn>}; {==}))))) :
        R(t1, H.Go(~X, ~ma, mg, qs, asks, F.Compiled.found(d), H.Of(~X, ~ma, _, d, held, g)))
      %Equal.sym(Bool, U32.is_le(a2, g), U32.is_le(a, k),
          (%Equal.sym(U32, a2, T.U32.less(H.PriceOf(~Mk.steps(X, ma), making, t, c), U32.add(T.Turn.paid(t), f)), later_need(~Mk.steps(X, ma), making, t, c, d, f, n)) : {U32.is_le(_, g) == U32.is_le(a, k) : Bool}; Fu.enough_after(H.PriceOf(~Mk.steps(X, ma), making, t, c), T.Turn.paid(t), f, g, k, ek, hf))) :
        R(t1, H.Go(~X, ~ma, mg, qs, asks, F.Compiled.found(d), H.Of(~X, ~ma, Se.Act(_, u, d, a2, g), d, held, g)))
      paid_second(~X, ~ma, U32.is_le(a, k), mg, mk, making, t, c, d, held, qs, f, g, k, ek, hf, {==}, (%e : Sol.Kept(_, t4); Sol.pick_kept(t3, t4)), hg, hk, n, R, fin)

# Any two parts
# -------------

# P holds of the run with all units and of the one with the first part, when it holds of all that they can come to
def Parts(~X: Type, ~ma: Mk.Maker<X>, +qs: List<&2, S.Question>, +g: U32, -c: V.Compiled, -P: F.Step<X> -> F.Step<X> -> Type) -> Type:
  @c2: V.Compiled -> @-held2: Held(X) -> @-v: U32 -> @-x: F.Step<X> -> U.Kin(c, c2) -> Tail(~X, ~ma, qs, g, x, c2, held2) -> P(x, F.Step{c2, held2, v, False{}})

def parts_then(~X: Type, ~ma: Mk.Maker<X>, -qs: List<&2, S.Question>, -g: U32, -c: V.Compiled, -c2: V.Compiled, -P: F.Step<X> -> F.Step<X> -> Type, kc: U.Kin(c, c2), fin: Parts(~X, ~ma, qs, g, c, P)) -> Parts(~X, ~ma, qs, g, c2, P):
  c3 => held3 => v => x => kc3 => tail => fin(c3, held3, v, x, U.kin_then(c, c2, c3, kc, kc3), tail)

def Again(~X: Type, ~ma: Mk.Maker<X>, +m: Nat, +mk: Nat, +qs: List<&2, S.Question>, +g: U32, -c: V.Compiled, -P: F.Step<X> -> F.Step<X> -> Type) -> Type:
  @c2: V.Compiled -> @held2: Held(X) -> @f2: U32 -> @k2: U32 -> U.Kin(c, c2) -> Fu.Sum(k2, f2, g) -> K.Yes(Nat.is_le(U32.to_nat(f2), m)) -> K.Yes(Nat.is_le(U32.to_nat(k2), mk)) -> Parts(~X, ~ma, qs, g, c, P) -> P(H.Run(~X, ~ma, mk, c2, held2, qs, k2), H.Run(~X, ~ma, m, c2, held2, qs, f2))

def none_first(~X: Type, ~ma: Mk.Maker<X>, +m: Nat, +mk: Nat, +c: V.Compiled, held: Held(X), +qs: List<&2, S.Question>, +f: U32, +g: U32, +k: U32, ek: Fu.Sum(k, f, g), +h: K.No(U32.is_lt(0, f)), hk: K.Yes(Nat.is_le(U32.to_nat(k), mk)), -P: F.Step<X> -> F.Step<X> -> Type, fin: Parts(~X, ~ma, qs, g, c, P)) ->
  P(H.Run(~X, ~ma, mk, c, held, qs, k), H.Run(~X, ~ma, m, c, held, qs, f)):
  +e = Top.to_inj(g, k, Equal.sym(Nat, U32.to_nat(k), U32.to_nat(g), (%H.is_zero(f, h) : {U32.to_nat(k) == Nat.add(_, U32.to_nat(g)) : Nat}; ek)))
  %Equal.sym(F.Step<X>, H.Run(~X, ~ma, m, c, held, qs, f), F.Step{c, held, f, False{}}, H.run_stop(~X, ~ma, m, c, held, qs, f, h)) : P(H.Run(~X, ~ma, mk, c, held, qs, k), _)
  %e : P(H.Run(~X, ~ma, mk, c, held, qs, _), F.Step{c, held, f, False{}})
  fin(c, held, f, H.Run(~X, ~ma, mk, c, held, qs, g), {==}, tail_all(~X, ~ma, mk, qs, g, c, held, (%Equal.sym(U32, g, k, e) : K.Yes(Nat.is_le(U32.to_nat(_), mk)); hk)))

def turn(~X: Type, ~ma: Mk.Maker<X>, b: Bool, +m: Nat, +mk: Nat, +making: U32, +t: V.Turn, +c: V.Compiled, held: Held(X), +qs: List<&2, S.Question>, +f: U32, +g: U32, +k: U32, +ek: Fu.Sum(k, f, g), +eb: {U32.is_le(H.Need(~Mk.steps(X, ma), making, t, c), f) == b : Bool},
  +e: {Te.pick.asks(c, qs) == Some{t} : Maybe<&2, V.Turn>}, +hm: K.Yes(Nat.is_le(U32.to_nat(f), 1n+m)), +hk: K.Yes(Nat.is_le(U32.to_nat(k), 1n+mk)), st: H.Steps(~X, ~ma, making, c, held), -P: F.Step<X> -> F.Step<X> -> Type, ih: Again(~X, ~ma, m, mk, qs, g, c, P), fin: Parts(~X, ~ma, qs, g, c, P)) ->
  P(H.Go(~X, ~ma, mk, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), H.Of(~X, ~ma, Se.Act(U32.is_le(H.Need(~Mk.steps(X, ma), making, t, c), k), t, c, H.Need(~Mk.steps(X, ma), making, t, c), k), c, held, k)), H.Go(~X, ~ma, m, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), H.Of(~X, ~ma, Se.Act(b, t, c, H.Need(~Mk.steps(X, ma), making, t, c), f), c, held, f))):
  match b:
    case True{}:
      +a = H.Need(~Mk.steps(X, ma), making, t, c)
      +asks = T.Compiled.asks(c, qs)
      +n = F.Compiled.found(c)
      %Equal.sym(Bool, U32.is_le(a, k), b, Fu.enough_more(a, f, g, k, ek, eb)) : P(H.Go(~X, ~ma, mk, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), H.Of(~X, ~ma, Se.Act(_, t, c, a, k), c, held, k)), H.Go(~X, ~ma, m, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), H.Of(~X, ~ma, Se.Act(b, t, c, a, f), c, held, f)))
      # A comes twice, and is no Data: so only below an arrow
      goes_same(~X, ~ma, t, c, c, held, qs, A => _ => (@-o: Unit -> P(H.Go(~X, ~ma, mk, qs, asks, n, A(U32.sub(k, a), k)), H.Go(~X, ~ma, m, qs, asks, n, A(U32.sub(f, a), f)))), {==},
        +c2 => _ => held2 => +kp => kc => _ => _ => _ =>
          (%Equal.sym(F.Step<X>, H.Go(~X, ~ma, mk, qs, asks, n, Se.Made(X, c2, held2, U32.sub(k, a))), H.Run(~X, ~ma, mk, c2, held2, qs, U32.sub(k, a)), H.go_keeps(~X, ~ma, mk, c, c2, held2, qs, U32.sub(k, a), kp)) :
            P(_, H.Go(~X, ~ma, m, qs, asks, n, Se.Made(X, c2, held2, U32.sub(f, a))));
           %Equal.sym(F.Step<X>, H.Go(~X, ~ma, m, qs, asks, n, Se.Made(X, c2, held2, U32.sub(f, a))), H.Run(~X, ~ma, m, c2, held2, qs, U32.sub(f, a)), H.go_keeps(~X, ~ma, m, c, c2, held2, qs, U32.sub(f, a), kp)) :
            P(H.Run(~X, ~ma, mk, c2, held2, qs, U32.sub(k, a)), _);
           ih(c2, held2, U32.sub(f, a), U32.sub(k, a), kc, (%Equal.sym(Nat, Fu.n(U32.sub(k, a)), Nat.sub(Fu.n(k), Fu.n(a)), Fu.sub_is(k, a, Fu.enough_more(a, f, g, k, ek, eb))) : {_ == Nat.add(Fu.n(U32.sub(f, a)), Fu.n(g)) : Nat}; %Equal.sym(Nat, Fu.n(U32.sub(f, a)), Nat.sub(Fu.n(f), Fu.n(a)), Fu.sub_is(f, a, eb)) : {Nat.sub(Fu.n(k), Fu.n(a)) == Nat.add(_, Fu.n(g)) : Nat}; %Equal.sym(Nat, Fu.n(k), Nat.add(Fu.n(f), Fu.n(g)), ek) : {Nat.sub(_, Fu.n(a)) == Nat.add(Nat.sub(Fu.n(f), Fu.n(a)), Fu.n(g)) : Nat}; Fu.sub_more(Fu.n(a), Fu.n(f), Fu.n(g), (%Nat2.le.to(a, f) : K.Yes(_); eb))), Fu.step_less(a, f, m, eb, H.need_one(~Mk.steps(X, ma), making, t, c), hm), Fu.step_less(a, k, mk, Fu.enough_more(a, f, g, k, ek, eb), H.need_one(~Mk.steps(X, ma), making, t, c), hk), fin)))(Unit{})
    case False{}:
      +t1 = H.Later(c, t, f)
      %Equal.sym(F.Step<X>, H.Go(~X, ~ma, m, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), F.Step{t1, held, 0, b}), F.Step{t1, held, 0, b}, H.go_stop(~X, ~ma, m, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), t1, held, 0)) :
        P(Waits(~X, ~ma, mk, making, t, c, held, qs, k), _)
      fin(t1, held, 0, Waits(~X, ~ma, mk, making, t, c, held, qs, k), U.kin_with(c, T.Turn.pay(t, f)), mg => hg => d => n => R => fin => second(~X, ~ma, mg, U32.is_lt(0, g), mk, making, t, c, d, held, qs, f, g, k, ek, eb, {==}, e, hg, hk, st, n, R, fin))

def pick(~X: Type, ~ma: Mk.Maker<X>, pm: Maybe<&2, V.Turn>, +m: Nat, +mk: Nat, +making: U32, +c: V.Compiled, held: Held(X), +qs: List<&2, S.Question>, +f: U32, +g: U32, +k: U32, +ek: Fu.Sum(k, f, g),
  +e: {Te.pick.asks(c, qs) == pm : Maybe<&2, V.Turn>}, +hm: K.Yes(Nat.is_le(U32.to_nat(f), 1n+m)), +hk: K.Yes(Nat.is_le(U32.to_nat(k), 1n+mk)), st: H.Steps(~X, ~ma, making, c, held), -P: F.Step<X> -> F.Step<X> -> Type, ih: Again(~X, ~ma, m, mk, qs, g, c, P), fin: Parts(~X, ~ma, qs, g, c, P)) ->
  P(H.Go(~X, ~ma, mk, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), H.Of(~X, ~ma, H.Next(~Mk.steps(X, ma), making, c, T.Compiled.asks(c, qs), k), c, held, k)), H.Go(~X, ~ma, m, qs, T.Compiled.asks(c, qs), F.Compiled.found(c), H.Of(~X, ~ma, H.Next(~Mk.steps(X, ma), making, c, T.Compiled.asks(c, qs), f), c, held, f))):
  match pm:
    case None{}:
      +t1 = T.Compiled.asks(c, qs)
      +asks = t1
      -t3 = H.Next(~Mk.steps(X, ma), making, c, asks, f)
      +n = F.Compiled.found(c)
      -t2 = H.Go(~X, ~ma, mk, qs, asks, n, F.Step{c, held, k, False{}})
      %Equal.sym(T.Next, H.Next(~Mk.steps(X, ma), making, c, asks, k), T.Next.done{}, H.next_none(~Mk.steps(X, ma), making, c, asks, k, e)) : P(H.Go(~X, ~ma, mk, qs, t1, F.Compiled.found(c), H.Of(~X, ~ma, _, c, held, k)), H.Go(~X, ~ma, m, qs, t1, F.Compiled.found(c), H.Of(~X, ~ma, t3, c, held, f)))
      %Equal.sym(T.Next, t3, T.Next.done{}, H.next_none(~Mk.steps(X, ma), making, c, asks, f, e)) : P(H.Go(~X, ~ma, mk, qs, t1, F.Compiled.found(c), H.Of(~X, ~ma, T.Next.done{}, c, held, k)), H.Go(~X, ~ma, m, qs, t1, F.Compiled.found(c), H.Of(~X, ~ma, _, c, held, f)))
      %Equal.sym(F.Step<X>, H.Go(~X, ~ma, m, qs, asks, n, F.Step{c, held, f, False{}}), F.Step{c, held, f, False{}}, H.go_stop(~X, ~ma, m, qs, asks, n, c, held, f)) : P(t2, _)
      %Equal.sym(F.Step<X>, t2, F.Step{c, held, k, False{}}, H.go_stop(~X, ~ma, mk, qs, asks, n, c, held, k)) : P(_, F.Step{c, held, f, False{}})
      fin(c, held, f, F.Step{c, held, k, False{}}, {==}, +mg => hg => +d => +n => R => fin => (%Equal.sym(F.Step<X>, H.Run(~X, ~ma, mg, d, held, qs, g), F.Step{d, held, g, False{}}, H.run_done(~X, ~ma, mg, U32.is_lt(0, g), making, d, held, qs, g, {==}, near_pick(c, d, qs, None{}, n, e), hg, +x => ex => asks => u => st(x, (%Equal.sym(U32, F.Compiled.count(c), F.Compiled.count(d), U.near_count(c, d, n)) : {F.Compiled.count(x) == _ : U32}; ex), asks, u))) : R(F.Step{c, held, k, False{}}, _); fin(c, d, held, {==}, {==}, n, k, g)))
    case Some{+t}:
      +t4 = T.Compiled.asks(c, qs)
      +asks = t4
      -t5 = H.Next(~Mk.steps(X, ma), making, c, asks, f)
      +a = H.Need(~Mk.steps(X, ma), making, t, c)
      %Equal.sym(T.Next, H.Next(~Mk.steps(X, ma), making, c, asks, k), Se.Act(U32.is_le(a, k), t, c, a, k), H.next_some(~Mk.steps(X, ma), making, c, asks, k, t, e)) : P(H.Go(~X, ~ma, mk, qs, t4, F.Compiled.found(c), H.Of(~X, ~ma, _, c, held, k)), H.Go(~X, ~ma, m, qs, t4, F.Compiled.found(c), H.Of(~X, ~ma, t5, c, held, f)))
      %Equal.sym(T.Next, t5, Se.Act(U32.is_le(a, f), t, c, a, f), H.next_some(~Mk.steps(X, ma), making, c, asks, f, t, e)) : P(H.Go(~X, ~ma, mk, qs, t4, F.Compiled.found(c), H.Of(~X, ~ma, Se.Act(U32.is_le(a, k), t, c, a, k), c, held, k)), H.Go(~X, ~ma, m, qs, t4, F.Compiled.found(c), H.Of(~X, ~ma, _, c, held, f)))
      turn(~X, ~ma, U32.is_le(a, f), m, mk, making, t, c, held, qs, f, g, k, ek, {==}, e, hm, hk, st, P, ih, fin)

def master(~X: Type, ~ma: Mk.Maker<X>, m: Nat, mk: Nat, more: Bool, +c: V.Compiled, held: Held(X), +qs: List<&2, S.Question>, +f: U32, +g: U32, +k: U32, +ek: Fu.Sum(k, f, g), +em: {U32.is_lt(0, f) == more : Bool},
  +hm: K.Yes(Nat.is_le(U32.to_nat(f), m)), +hk: K.Yes(Nat.is_le(U32.to_nat(k), mk)), -P: F.Step<X> -> F.Step<X> -> Type, fin: Parts(~X, ~ma, qs, g, c, P)) -> P(H.Run(~X, ~ma, mk, c, held, qs, k), H.Run(~X, ~ma, m, c, held, qs, f)):
  match m mk more held:
    case 0n +mk _ held:
      none_first(~X, ~ma, 0n, mk, c, held, qs, f, g, k, ek, H.no_fuel(f, hm), hk, P, fin)
    case 1n++m +mk False{} held:
      none_first(~X, ~ma, 1n+m, mk, c, held, qs, f, g, k, ek, em, hk, P, fin)
    case 1n++m 0n True{} held:
      H.clash(P(H.Run(~X, ~ma, 0n, c, held, qs, k), H.Run(~X, ~ma, 1n+m, c, held, qs, f)), U32.is_lt(0, k), H.no_fuel(k, hk), H.first_lt(f, g, k, ek, em))
    case 1n++m 1n++mk True{} None{}:
      -t2 = T.Compiled.asks(c, qs)
      -t1 = H.Go(~X, ~ma, mk, qs, t2, F.Compiled.found(c), Mk.step(~X, ~ma, c, held, t2, k))
      %Equal.sym(F.Step<X>, H.Run(~X, ~ma, 1n+mk, c, held, qs, k), t1, H.run_step(~X, ~ma, mk, c, held, qs, k, H.first_lt(f, g, k, ek, em))) :
        P(_, H.Run(~X, ~ma, 1n+m, c, held, qs, f))
      %Equal.sym(F.Step<X>, H.Run(~X, ~ma, 1n+m, c, held, qs, f), H.Go(~X, ~ma, m, qs, t2, F.Compiled.found(c), Mk.step(~X, ~ma, c, held, t2, f)), H.run_step(~X, ~ma, m, c, held, qs, f, em)) :
        P(t1, _)
      pick(~X, ~ma, Te.pick.asks(c, qs), m, mk, F.Compiled.count(c), c, held, qs, f, g, k, ek, {==}, hm, hk, +d => ed => asks => u => (%Equal.sym(U32, F.Compiled.count(d), F.Compiled.count(c), ed) : {H.Of(~X, ~ma, H.Next(~Mk.steps(X, ma), _, d, asks, u), d, None{}, u) == H.Of(~X, ~ma, H.Next(~Mk.steps(X, ma), F.Compiled.count(c), d, asks, u), d, None{}, u) : F.Step<X>}; {==}), P,
        +c2 => held2 => +f2 => k2 => kc => ek2 => hm2 => hk2 => fin2 => master(~X, ~ma, m, mk, U32.is_lt(0, f2), c2, held2, qs, f2, g, k2, ek2, {==}, hm2, hk2, P, parts_then(~X, ~ma, qs, g, c, c2, P, kc, fin2)), fin)
    case 1n++m 1n++mk True{} Some{h}:
      -t4 = T.Compiled.asks(c, qs)
      -t3 = H.Go(~X, ~ma, mk, qs, t4, F.Compiled.found(c), Mk.step(~X, ~ma, c, held, t4, k))
      %Equal.sym(F.Step<X>, H.Run(~X, ~ma, 1n+mk, c, held, qs, k), t3, H.run_step(~X, ~ma, mk, c, held, qs, k, H.first_lt(f, g, k, ek, em))) :
        P(_, H.Run(~X, ~ma, 1n+m, c, held, qs, f))
      %Equal.sym(F.Step<X>, H.Run(~X, ~ma, 1n+m, c, held, qs, f), H.Go(~X, ~ma, m, qs, t4, F.Compiled.found(c), Mk.step(~X, ~ma, c, held, t4, f)), H.run_step(~X, ~ma, m, c, held, qs, f, em)) :
        P(t3, _)
      pick(~X, ~ma, Te.pick.asks(c, qs), m, mk, 0, c, held, qs, f, g, k, ek, {==}, hm, hk, d => ed => asks => u => {==}, P,
        +c2 => held2 => +f2 => k2 => kc => ek2 => hm2 => hk2 => fin2 => master(~X, ~ma, m, mk, U32.is_lt(0, f2), c2, held2, qs, f2, g, k2, ek2, {==}, hm2, hk2, P, parts_then(~X, ~ma, qs, g, c, c2, P, kc, fin2)), fin)
